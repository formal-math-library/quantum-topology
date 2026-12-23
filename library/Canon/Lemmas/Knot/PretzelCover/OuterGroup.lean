/-
Abelian invariants of the loops of the outer piece of the double cover of a pretzel knot.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.SolidTori
import Canon.Lemmas.Knot.PretzelCover.Stereographic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Abelian invariants of the outer piece

A homomorphism from the fundamental group of the plane less two points times the circle to a
commutative group is the product of powers of three values, the exponents being the two winding
numbers and the degree along the circle, and every three values occur.

## Main results

* `Knot.PretzelCover.eq_one_of_killsLoop`: it is trivial when the three values are.
* `Knot.PretzelCover.planeHom`, `Knot.PretzelCover.exists_eq_planeHom`: the formula.
-/

open Real Metric Set Topology FundamentalGroup

noncomputable section

namespace Knot.PretzelCover

/-- A homomorphism killing a loop kills the image of every element of the circle under it. -/
theorem apply_map_eq_one {X : Type*} [TopologicalSpace X] {x₀ : X} {G : Type*} [Group G]
    {χ : FundamentalGroup X x₀ →* G} {f : C(Circle, X)} (h : KillsLoop χ f) (c : Path (f 1) x₀)
    (β : FundamentalGroup Circle 1) :
    χ (fundamentalGroupMulEquivOfPath c (map f 1 β)) = 1 := by
  let cc : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hβ : β = cc ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1 β) := by
    refine (Circle.fundamentalGroupEquiv 1).injective (Eq.trans ?_ (map_zpow _ _ _).symm)
    refine Eq.trans ?_ (congrArg (· ^ _) Circle.fundamentalGroupEquiv_circleClass_id).symm
    simp [← ofAdd_zsmul]
  let ξ : FundamentalGroup Circle 1 →* G :=
    χ.comp ((fundamentalGroupMulEquivOfPath c).toMonoidHom.comp (map f 1))
  have h1 : ξ cc = 1 :=
    h _ ((representsLoop_mulEquivOfPath_iff c).2 (representsLoop_circleClass f))
  show ξ β = 1
  rw [hβ, map_zpow, h1, one_zpow]

/-- The radius of the unit circle shrunk into the unit ball. -/
def shrunkRadius : ℝ := (√2)⁻¹

theorem shrunkRadius_mem : shrunkRadius ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold shrunkRadius; positivity, inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by norm_num))⟩

theorem unitBall_circle (u : Circle) :
    (Homeomorph.unitBall (u : ℂ) : ℂ) = shrunkRadius * u := by
  simp [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe,
    shrunkRadius, Complex.real_smul, one_add_one_eq_two]

theorem isOpen_planeSet : IsOpen planeSet := by
  simp only [planeSet, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_ne.preimage continuous_fst

theorem im_centre (k : Fin 2) : (centre k).im = 0 := by simp [centre, proj]

/-- The point over the pole of the sphere. -/
def planeBase : planeSet := ⟨(Complex.I, 1), fun k h => by
  have := congrArg Complex.im h
  simp [im_centre] at this⟩

/-- The circle over the pole of the sphere. -/
def planeFibre : C(Circle, planeSet) :=
  ⟨fun u => ⟨(Complex.I, u), fun k h => by
    have := congrArg Complex.im h
    simp [im_centre] at this⟩, by fun_prop⟩

theorem planeFibre_one : planeFibre 1 = planeBase := rfl

instance : PathConnectedSpace planeSet := by
  have h : planeSet = ((range centre)ᶜ : Set ℂ) ×ˢ univ := by
    ext x
    simp [planeSet, eq_comm]
  rw [h]
  exact isPathConnected_iff_pathConnectedSpace.1
    (((finite_range centre).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).prod isPathConnected_univ)

/-- The degree along the circle. -/
def planeTurn : C(planeSet, Circle) := ⟨fun x => x.1.2, by fun_prop⟩

theorem degree_winding_planeFibre (k : Fin 2) :
    Circle.degree ((winding k).comp planeFibre) = 0 := by
  have h : (winding k).comp planeFibre = ContinuousMap.const Circle (winding k planeBase) := by
    ext u
    rfl
  rw [h, Circle.degree_const]

theorem degree_planeTurn_planeFibre : Circle.degree (planeTurn.comp planeFibre) = 1 :=
  Circle.degree_id

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

theorem degree_planeTurn_planeCircle (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n m : ℤ) :
    Circle.degree (planeTurn.comp (planeCircle hσ hσ1 i hr n m)) = m :=
  Circle.degree_zpow m

/-- The open disc at a centre, read in the plane. -/
def planeDisc (i : Fin 2) (v : ℂ) : ℂ := proj (disc σ i.castSucc (Homeomorph.unitBall v : ℂ))

omit hσ hσ1 in
theorem norm_unitBall_lt (v : ℂ) : ‖(Homeomorph.unitBall v : ℂ)‖ < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall v).2

theorem re_disc_lt (i : Fin 2) {w : ℂ} (hw : ‖w‖ < 1) :
    ((disc σ i.castSucc w).1 * starRingEnd ℂ (bandDirection 2 : ℂ)).re < 1 := by
  refine re_mul_conj_lt (disc_mem_sphereTwo hσ hσ1 _ hw.le) fun h => ?_
  rcases eq_or_ne w 0 with rfl | h0
  · refine (re_bandDirection_lt i).ne ?_
    rw [disc_zero] at h
    have h' : (bandDirection i.castSucc : ℂ) = (bandDirection 2 : ℂ) := congrArg Prod.fst h
    rw [h', ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one,
      Complex.one_re]
  · exact disc_ne_of_ne_zero hσ hσ1 hw h0 2 h

theorem unproj_planeDisc (i : Fin 2) (v : ℂ) :
    unproj (planeDisc (σ := σ) i v) = disc σ i.castSucc (Homeomorph.unitBall v : ℂ) :=
  unproj_proj (disc_mem_sphereTwo hσ hσ1 _ (norm_unitBall_lt v).le)
    (re_disc_lt hσ hσ1 i (norm_unitBall_lt v))

theorem continuous_planeDisc (i : Fin 2) : Continuous (planeDisc (σ := σ) i) := by
  have hD : Continuous fun w : ℂ => disc σ i.castSucc w := by
    unfold disc discLongitude
    fun_prop
  have hB : Continuous fun v : ℂ => (Homeomorph.unitBall v : ℂ) :=
    continuous_subtype_val.comp Homeomorph.unitBall.continuous
  exact continuous_iff_continuousAt.2 fun v =>
    (continuousAt_proj (re_disc_lt hσ hσ1 i (norm_unitBall_lt v)).ne).comp
      (f := fun v : ℂ => disc σ i.castSucc (Homeomorph.unitBall v : ℂ)) (hD.comp hB).continuousAt

theorem isOpenEmbedding_planeDisc (i : Fin 2) : IsOpenEmbedding (planeDisc (σ := σ) i) := by
  have hc := continuous_planeDisc hσ hσ1 i
  let V : Set sphereTwo := {q | discRadius σ i.castSucc q < 1}
  have hV : IsOpen V := isOpen_lt (continuous_discRadius hσ hσ1 _) continuous_const
  let W : Set ℂ := (fun w => (⟨unproj w, unproj_mem_sphereTwo w⟩ : sphereTwo)) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_unproj.subtype_mk _)
  have hmem : ∀ v, planeDisc (σ := σ) i v ∈ W := fun v => by
    show discRadius σ _ (unproj _) < 1
    rw [unproj_planeDisc hσ hσ1, discRadius_disc hσ hσ1 _ (norm_unitBall_lt v).le]
    exact norm_unitBall_lt v
  let back : W → ℂ := fun w => Homeomorph.unitBall.symm
    ⟨discCoord σ i.castSucc (unproj w), mem_ball_zero_iff.2
      ((norm_discCoord hσ hσ1 (unproj_mem_sphereTwo _) w.2).trans_lt w.2)⟩
  have hback : Continuous back := Homeomorph.unitBall.symm.continuous.comp
    (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun w : W =>
      (continuousAt_discCoord hσ hσ1 i.castSucc (q := ⟨unproj w, unproj_mem_sphereTwo _⟩)
        w.2).comp (f := fun w : W => (⟨unproj w, unproj_mem_sphereTwo _⟩ : sphereTwo))
        ((continuous_unproj.comp continuous_subtype_val).subtype_mk _).continuousAt) _)
  have hleft : ∀ v, back ⟨planeDisc i v, hmem v⟩ = v := fun v => by
    simp only [back, unproj_planeDisc hσ hσ1, discCoord_disc hσ hσ1 _ (norm_unitBall_lt v).le]
    exact Homeomorph.unitBall.symm_apply_apply v
  have hemb : IsEmbedding fun v => (⟨planeDisc i v, hmem v⟩ : W) :=
    IsEmbedding.of_comp (hc.subtype_mk _) hback (by
      convert IsEmbedding.id using 1
      exact funext hleft)
  refine ⟨IsEmbedding.subtypeVal.comp hemb, ?_⟩
  convert hW using 1
  refine Subset.antisymm (range_subset_iff.2 hmem) fun w hw => ⟨back ⟨w, hw⟩, ?_⟩
  show proj (disc σ i.castSucc (Homeomorph.unitBall (back ⟨w, hw⟩) : ℂ)) = w
  rw [show (Homeomorph.unitBall (back ⟨w, hw⟩) : ℂ) = discCoord σ i.castSucc (unproj w) from
    congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply _),
    disc_discCoord hσ (unproj_mem_sphereTwo w), proj_unproj]

theorem planeDisc_mem_iff (i : Fin 2) (v : ℂ) (u : Circle) :
    (planeDisc (σ := σ) i v, u) ∈ planeSet ↔ v ≠ 0 := by
  have hb : ∀ k : Fin 2, unproj (centre k) = disc σ k.castSucc 0 := fun k => by
    rw [disc_zero, centre, unproj_proj ?_ (re_bandDirection_lt k)]
    show ‖(bandDirection k.castSucc : ℂ)‖ ^ 2 + (0 : ℝ) ^ 2 = 1
    simp [Circle.norm_coe]
  constructor
  · rintro h rfl
    refine h i ?_
    rw [planeDisc, show (Homeomorph.unitBall (0 : ℂ) : ℂ) = 0 by simp, disc_zero]
    rfl
  · intro hv k h
    have hne : (Homeomorph.unitBall v : ℂ) ≠ 0 := fun h0 => hv (Homeomorph.unitBall.injective
      (Subtype.ext (h0.trans (by simp))))
    refine disc_ne_of_ne_zero hσ hσ1 (i := i.castSucc) (norm_unitBall_lt v) hne k.castSucc ?_
    rw [← unproj_planeDisc hσ hσ1, show planeDisc i v = centre k from h, hb, disc_zero]

/-- **An abelian invariant of the outer piece killing the three loops is trivial.** -/
theorem eq_one_of_killsLoop {A : Type*} [Group A] (χ : FundamentalGroup planeSet planeBase →* A)
    (hc : ∀ k : Fin 2, KillsLoop χ (planeCircle hσ hσ1 k.castSucc shrunkRadius_mem 1 0))
    (hf : KillsLoop χ planeFibre) : χ = 1 := by
  let φ : Fin 2 → ℂ × Circle → ℂ × Circle := fun k x => (planeDisc (σ := σ) k x.1, x.2)
  have hφ : ∀ k, IsOpenEmbedding (φ k) := fun k =>
    (isOpenEmbedding_planeDisc hσ hσ1 k).prodMap IsOpenEmbedding.id
  have hoff : ∀ k a, φ k a ∈ planeSet ↔ a.1 ≠ 0 := fun k a => planeDisc_mem_iff hσ hσ1 k a.1 a.2
  have hdisj : Pairwise fun j k => range (φ j) ∩ range (φ k) ⊆ planeSet := by
    rintro j k hjk _ ⟨⟨a, rfl⟩, b, hb⟩
    refine (hoff j a).2 fun h0 => hjk ?_
    have h1 : planeDisc (σ := σ) k b.1 = planeDisc j a.1 := congrArg Prod.fst hb
    have h2 := congrArg unproj h1
    rw [unproj_planeDisc hσ hσ1, unproj_planeDisc hσ hσ1, h0,
      show (Homeomorph.unitBall (0 : ℂ) : ℂ) = 0 by simp, disc_zero] at h2
    by_contra hne
    rcases eq_or_ne (Homeomorph.unitBall b.1 : ℂ) 0 with e | e
    · rw [e, disc_zero] at h2
      have h3 := congrArg (discRadius σ k.castSucc) (h2.trans (disc_zero σ j.castSucc).symm)
      rw [← disc_zero σ, discRadius_disc hσ hσ1 _ (by simp), norm_zero,
        discRadius_eq_one_of_lt hσ hσ1 (i := j.castSucc) (fun h => hne (Fin.castSucc_injective _ h))
          (disc_mem_sphereTwo hσ hσ1 _ (by simp)) (by simp [discRadius_disc hσ hσ1])] at h3
      exact zero_ne_one h3
    · exact disc_ne_of_ne_zero hσ hσ1 (norm_unitBall_lt _) e _ h2
  have hcov : planeSet ∪ ⋃ k, range (φ k) = univ := eq_univ_of_forall fun x => by
    by_cases h : x ∈ planeSet
    · exact Or.inl h
    · simp only [planeSet, Set.mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨k, hk⟩ := h
      refine Or.inr (mem_iUnion.2 ⟨k, (0, x.2), Prod.ext ?_ rfl⟩)
      show planeDisc k 0 = x.1
      rw [hk, planeDisc, show (Homeomorph.unitBall (0 : ℂ) : ℂ) = 0 by simp, disc_zero]
      rfl
  have hmer : ∀ k, meridianIn (hφ k).continuous (hoff k) =
      planeCircle hσ hσ1 k.castSucc shrunkRadius_mem 1 0 := fun k =>
    ContinuousMap.ext fun u => Subtype.ext (by simp [meridianIn, φ, planeDisc, planeCircle,
      unitBall_circle])
  obtain ⟨Ψ, hΨ⟩ := (surjective_and_exists_monoidHom_of_solidTori isOpen_planeSet hφ hoff hdisj
    hcov planeBase).2 χ (fun k => PathConnectedSpace.somePath _ _) fun k β =>
      apply_map_eq_one (show KillsLoop χ _ from (hmer k).symm ▸ hc k) _ β
  refine MonoidHom.ext fun a => ?_
  rw [← hΨ a]
  set b := map (⟨Subtype.val, continuous_subtype_val⟩ : C(planeSet, ℂ × Circle)) planeBase a
  let β := map ContinuousMap.snd ((Complex.I, 1) : ℂ × Circle) b
  have hb : b = map (sliceRight Complex.I) 1 β := by
    refine (prodMulEquiv Complex.I (1 : Circle)).injective (Eq.trans ?_
      (prodMulEquiv_map_inr _ _ _).symm)
    exact Prod.ext (Subsingleton.elim _ _) rfl
  have hslice : map (sliceRight Complex.I) 1 β =
      map (⟨Subtype.val, continuous_subtype_val⟩ : C(planeSet, ℂ × Circle)) planeBase
        (map planeFibre 1 β) :=
    map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(planeSet, ℂ × Circle)) planeFibre 1 β
  rw [hb]
  refine ((congrArg Ψ hslice).trans (hΨ _)).trans ?_
  exact (congrArg χ (fundamentalGroupMulEquivOfPath_refl _).symm).trans
    (apply_map_eq_one hf (Path.refl planeBase) β)

omit hσ hσ1

variable {A : Type*} [CommGroup A]

/-- The homomorphism with the given values on the three loops. -/
def planeHom (α : Fin 2 → A) (η : A) : FundamentalGroup planeSet planeBase →* A :=
  let turns (f : C(planeSet, Circle)) (a : A) : FundamentalGroup planeSet planeBase →* A :=
    (zpowersHom A a).comp
      ((Circle.fundamentalGroupEquiv (f planeBase)).toMonoidHom.comp (map f planeBase))
  turns (winding 0) (α 0) * turns (winding 1) (α 1) * turns planeTurn η

/-- The value on an element representing a loop. -/
theorem planeHom_apply (α : Fin 2 → A) (η : A) {g : FundamentalGroup planeSet planeBase}
    {γ : C(Circle, planeSet)} (h : RepresentsLoop g γ) :
    planeHom α η g = α 0 ^ Circle.degree ((winding 0).comp γ) *
      α 1 ^ Circle.degree ((winding 1).comp γ) * η ^ Circle.degree (planeTurn.comp γ) := by
  have key : ∀ (f : C(planeSet, Circle)) (a : A),
      zpowersHom A a (Circle.fundamentalGroupEquiv (f planeBase) (map f planeBase g)) =
        a ^ Circle.degree (f.comp γ) := fun f a => by
    rw [(Circle.representsLoop_iff (f.comp γ) _).1 (h.map f), zpowersHom_apply, toAdd_ofAdd]
  simp only [planeHom, MonoidHom.mul_apply, MonoidHom.coe_comp, Function.comp_apply,
    MulEquiv.coe_toMonoidHom, key]

include hσ hσ1

/-- **Every abelian invariant of the outer piece is given by the formula.** -/
theorem exists_eq_planeHom (χ : FundamentalGroup planeSet planeBase →* A) :
    ∃ α η, χ = planeHom α η := by
  choose g hg using fun k : Fin 2 => exists_representsLoop planeBase
    (planeCircle hσ hσ1 k.castSucc shrunkRadius_mem 1 0)
  obtain ⟨h, hh⟩ := exists_representsLoop planeBase planeFibre
  refine ⟨fun k => χ (g k), χ h, ?_⟩
  have key : χ * (planeHom (fun k => χ (g k)) (χ h))⁻¹ = 1 := by
    refine eq_one_of_killsLoop hσ hσ1 _ (fun k => KillsLoop.of_representsLoop (hg k) ?_)
      (KillsLoop.of_representsLoop hh ?_)
    · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, planeHom_apply _ _ (hg k),
        degree_winding, degree_winding, degree_planeTurn_planeCircle]
      fin_cases k <;> simp [windingNumber]
    · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, planeHom_apply _ _ hh,
        degree_winding_planeFibre, degree_winding_planeFibre, degree_planeTurn_planeFibre]
      simp
  exact mul_inv_eq_one.1 key

end Knot.PretzelCover
