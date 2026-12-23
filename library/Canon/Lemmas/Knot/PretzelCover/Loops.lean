/-
The loops of the double cover of a pretzel knot and its abelian invariants.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.PretzelCover.OuterGroup

/-!
# The loops of the glued space

In the glued space `centreLoop i` is the circle of radius one half in the disc coordinate at the
`i`-th centre, positively, over `u = 1`, and `fibreLoop` is the circle over the pole of the
sphere.  For a commutative group `A` a homomorphism of the fundamental group to `A` is the same
as values `α i`, `η` on these loops with `α i ^ p i * η = 1` and `α 0 * α 1 * α 2 = 1`: a
meridian of the `i`-th solid torus goes `p i` times round the centre and once along the fibre.

For a pretzel knot of parameters `q` on the branch set the parameters here are `mirrored q`.

## Main results

* `Knot.PretzelCover.pathConnectedSpace_space`.
* `Knot.PretzelCover.zpow_mul_eq_one`, `Knot.PretzelCover.mul_mul_eq_one`: the relations.
* `Knot.PretzelCover.monoidHom_ext`: the loops generate up to commutators.
* `Knot.PretzelCover.exists_monoidHom`: there are no other relations.
-/

open Real Metric Set Topology FundamentalGroup

noncomputable section

namespace Knot.PretzelCover

universe v

theorem half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
include hσ hσ1

/-- The outer piece, read in the plane, as a part of the glued space. -/
def outerPlane (p : Fin 3 → ℤ) : C(planeSet, space σ p) :=
  ⟨fun x => outerChart σ p (planeHomeo hσ hσ1 x),
    (isOpenEmbedding_outerChart hσ hσ1).continuous.comp (planeHomeo hσ hσ1).continuous⟩

theorem isOpenEmbedding_outerPlane : IsOpenEmbedding (outerPlane hσ hσ1 p) :=
  (isOpenEmbedding_outerChart hσ hσ1).comp (planeHomeo hσ hσ1).isOpenEmbedding

/-- The circle of radius one half round the `i`-th centre, at the point one of the fibre. -/
def centreLoop (p : Fin 3 → ℤ) (i : Fin 3) : C(Circle, space σ p) :=
  (outerPlane hσ hσ1 p).comp
    (planeCircle hσ hσ1 i half_mem 1 0)

/-- The fibre over the pole of the sphere. -/
def fibreLoop (p : Fin 3 → ℤ) : C(Circle, space σ p) :=
  (outerPlane hσ hσ1 p).comp planeFibre

/-- A power of a circle round a centre over a power of the circle, as a point of the outer
piece. -/
theorem planeHomeo_planeCircle (i : Fin 3) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (n m : ℤ) (u : Circle) :
    ((planeHomeo hσ hσ1 (planeCircle hσ hσ1 i hr n m u)).1.1 : ℂ × ℝ) =
        disc σ i (r * (u : ℂ) ^ n) ∧
      (planeHomeo hσ hσ1 (planeCircle hσ hσ1 i hr n m u)).1.2 = u ^ m := by
  have hw : ‖(r : ℂ) * (u : ℂ) ^ n‖ < 1 := by
    simpa [norm_zpow, Circle.norm_coe, abs_of_pos hr.1] using hr.2
  have hne : (r : ℂ) * (u : ℂ) ^ n ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.1.ne') (zpow_ne_zero _ (Circle.coe_ne_zero u))
  exact ⟨unproj_proj (disc_mem_sphereTwo hσ hσ1 i hw.le)
    (re_mul_conj_lt (disc_mem_sphereTwo hσ hσ1 i hw.le) (disc_ne_of_ne_zero hσ hσ1 hw hne 2)),
    rfl⟩

theorem coe_centreLoop (i : Fin 3) (u : Circle) :
    (centreLoop hσ hσ1 p i u : Ambient) = outerEmb σ p
      (⟨disc σ i ((u : ℂ) / 2), disc_mem_sphereTwo hσ hσ1 i (by
        simp [Circle.norm_coe]; norm_num)⟩, 1) := by
  obtain ⟨h1, h2⟩ := planeHomeo_planeCircle hσ hσ1 i half_mem 1 0 u
  refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext (h1.trans ?_)) (h2.trans (zpow_zero u)))
  congr 1
  push_cast
  rw [zpow_one]
  ring

theorem coe_fibreLoop (u : Circle) :
    (fibreLoop hσ hσ1 p u : Ambient) =
      outerEmb σ p (⟨(0, 1), by simp [sphereTwo]⟩, u) := by
  refine congrArg (outerEmb σ p) (Prod.ext (Subtype.ext ?_) rfl)
  show unproj Complex.I = (0, 1)
  simp [unproj]
  norm_num
  exact Complex.ext rfl rfl

/-- A solid torus on the whole plane. -/
def tubeModel (p : Fin 3 → ℤ) (i : Fin 3) (x : ℂ × Circle) : space σ p :=
  tubeChart σ p i ⟨((Homeomorph.unitBall x.1 : ℂ), x.2), norm_unitBall_lt x.1⟩

theorem isOpenEmbedding_tubeModel (i : Fin 3) :
    IsOpenEmbedding (tubeModel (σ := σ) p i) := by
  have ho : IsOpen tubeSet := isOpen_lt (by fun_prop) continuous_const
  refine (isOpenEmbedding_tubeChart hσ hσ1 i).comp (IsOpenEmbedding.of_comp _
    ho.isOpenEmbedding_subtypeVal ?_)
  exact (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding).prodMap
    IsOpenEmbedding.id

theorem range_outerPlane :
    range (outerPlane hσ hσ1 p) = {e : space σ p | (e : Ambient).1.2.2.2 ≠ 0} := by
  refine Subset.antisymm ?_ fun e he => ?_
  · rintro _ ⟨x, rfl⟩
    exact (outerScale_pos (planeHomeo hσ hσ1 x).2).ne'
  · obtain ⟨y, hy, h⟩ := exists_outerEmb_eq hσ hσ1 e.2 he
    refine ⟨(planeHomeo hσ hσ1).symm ⟨y, hy⟩, Subtype.ext ?_⟩
    show outerEmb σ p (planeHomeo hσ hσ1 ((planeHomeo hσ hσ1).symm ⟨y, hy⟩)).1 = _
    rw [Homeomorph.apply_symm_apply]
    exact h

theorem tubeModel_mem_iff (i : Fin 3) (x : ℂ × Circle) :
    tubeModel (σ := σ) p i x ∈ range (outerPlane hσ hσ1 p) ↔ x.1 ≠ 0 := by
  rw [range_outerPlane]
  show (outerBlock σ p i ((Homeomorph.unitBall x.1 : ℂ), x.2)).2.2.2 ≠ 0 ↔ _
  refine ⟨fun h h0 => h ?_, fun h => (cutoff_pos (norm_pos_iff.2 fun h0 => h ?_)).ne'⟩
  · simp [outerBlock, h0, cutoff_zero]
  · exact Homeomorph.unitBall.injective (Subtype.ext (h0.trans (by simp)))

theorem range_tubeModel_inter (p : Fin 3 → ℤ) :
    Pairwise fun i j => range (tubeModel (σ := σ) p i) ∩ range (tubeModel (σ := σ) p j) ⊆
      range (outerPlane hσ hσ1 p) := by
  rintro i j hij _ ⟨⟨x, rfl⟩, y, hy⟩
  refine absurd (congrArg (fun e : space σ p => ((e : Ambient).2 i).2.2) hy) ?_
  simp [tubeModel, tubeChart, tubeEmb, hij,
    (cutoff_pos (sub_pos.2 (norm_unitBall_lt x.1))).ne]

theorem range_union_tubeModel :
    range (outerPlane hσ hσ1 p) ∪ ⋃ i, range (tubeModel (σ := σ) p i) = univ := by
  refine eq_univ_of_forall fun e => ?_
  rcases e.2 with ⟨x, hx, h⟩ | he
  · refine Or.inl ?_
    rw [range_outerPlane]
    show (e : Ambient).1.2.2.2 ≠ 0
    rw [← h]
    exact (outerScale_pos hx).ne'
  · obtain ⟨i, y, hy, h⟩ := mem_iUnion.1 he
    refine Or.inr (mem_iUnion.2 ⟨i, (Homeomorph.unitBall.symm ⟨y.1, mem_ball_zero_iff.2 hy⟩, y.2),
      Subtype.ext ?_⟩)
    show tubeEmb σ p i (_, _) = _
    rw [← h, Homeomorph.apply_symm_apply]

/-- The glued space is path connected. -/
theorem pathConnectedSpace_space : PathConnectedSpace (space σ p) := by
  refine pathConnectedSpace_iff_univ.2 ⟨outerPlane hσ hσ1 p planeBase, mem_univ _, fun {e} _ => ?_⟩
  have hU : IsPathConnected (range (outerPlane hσ hσ1 p)) :=
    isPathConnected_range (outerPlane hσ hσ1 p).continuous
  rcases (range_union_tubeModel hσ hσ1 (p := p)).symm.subset (mem_univ e) with h | h
  · exact (hU.joinedIn _ (mem_range_self _) e h).mono (subset_univ _)
  · obtain ⟨i, h⟩ := mem_iUnion.1 h
    have h1 : tubeModel (σ := σ) p i (1, 1) ∈ range (outerPlane hσ hσ1 p) :=
      (tubeModel_mem_iff hσ hσ1 i _).2 one_ne_zero
    exact ((hU.joinedIn _ (mem_range_self _) _ h1).mono (subset_univ _)).trans
      (((isPathConnected_range (isOpenEmbedding_tubeModel hσ hσ1 i).continuous).joinedIn _
        (mem_range_self _) e h).mono (subset_univ _))

/-- A meridian of a solid torus on the outer piece. -/
theorem tubeModel_circle (i : Fin 3) (u : Circle) :
    tubeModel (σ := σ) p i ((u : ℂ), 1) =
      outerPlane hσ hσ1 p (planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1 u) := by
  have h0 : (Homeomorph.unitBall (u : ℂ) : ℂ) ≠ 0 := by
    rw [unitBall_circle]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 shrunkRadius_mem.1.ne') (Circle.coe_ne_zero u)
  have hdir : (Homeomorph.unitBall (u : ℂ) : ℂ) / ‖(Homeomorph.unitBall (u : ℂ) : ℂ)‖ = u := by
    rw [unitBall_circle, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg shrunkRadius_mem.1.le,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 shrunkRadius_mem.1.ne')]
  refine Subtype.ext ((outerEmb_gluePoint hσ hσ1
    (x := ((Homeomorph.unitBall (u : ℂ) : ℂ), 1)) (norm_unitBall_lt _) h0).symm.trans
    (congrArg (outerEmb σ p) ?_))
  obtain ⟨h1, h2⟩ := planeHomeo_planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1 u
  refine Prod.ext (Subtype.ext (Eq.trans ?_ h1.symm)) (Eq.trans (Circle.ext hdir) ?_)
  · show disc σ i (glueCoord (p i) _ _) = _
    rw [glueCoord, hdir, Circle.coe_one, one_mul, unitBall_circle, norm_mul, Circle.norm_coe,
      mul_one, Complex.norm_real, Real.norm_of_nonneg shrunkRadius_mem.1.le]
  · exact (zpow_one u).symm.trans h2.symm

/-- A meridian of a solid torus is nullhomotopic in the glued space. -/
theorem nullhomotopic_meridian (i : Fin 3) : ((outerPlane hσ hσ1 p).comp
    (planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1)).Nullhomotopic := by
  let s : C(ℂ, space σ p) := ⟨fun v => tubeModel (σ := σ) p i (v, 1),
    (isOpenEmbedding_tubeModel hσ hσ1 i).continuous.comp (by fun_prop)⟩
  have hs : (outerPlane hσ hσ1 p).comp (planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1) =
      (s.comp (ContinuousMap.id ℂ)).comp ⟨fun u : Circle => (u : ℂ), by fun_prop⟩ :=
    ContinuousMap.ext fun u => (tubeModel_circle hσ hσ1 i u).symm
  rw [hs]
  exact ((id_nullhomotopic ℂ).comp_right s).comp_left _

theorem surjective_and_extension :
    Function.Surjective (map (outerPlane hσ hσ1 p) planeBase) ∧
      ∀ {A : Type v} [CommGroup A] (α : Fin 2 → A) (η : A),
        (∀ i : Fin 3, (α 0 ^ windingNumber 0 i * α 1 ^ windingNumber 1 i) ^ p i * η = 1) →
          ∃ Ψ : FundamentalGroup (space σ p) (outerPlane hσ hσ1 p planeBase) →* A,
            Ψ.comp (map (outerPlane hσ hσ1 p) planeBase) = planeHom α η := by
  let U := range (outerPlane hσ hσ1 p)
  let e : planeSet ≃ₜ U := (isOpenEmbedding_outerPlane hσ hσ1).toIsEmbedding.toHomeomorph
  let E := MulEquiv.ofBijective (map (e : C(planeSet, U)) planeBase)
    (map_homeomorph_bijective e planeBase)
  have : PathConnectedSpace U :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_range (outerPlane hσ hσ1 p).continuous)
  have hcomp : ∀ a, map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, space σ p)) (e planeBase)
      (E a) = map (outerPlane hσ hσ1 p) planeBase a := fun a =>
    (map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(U, space σ p))
      (e : C(planeSet, U)) planeBase a).symm
  obtain ⟨hsurj, hext⟩ := surjective_and_exists_monoidHom_of_solidTori
    (isOpenEmbedding_outerPlane hσ hσ1).isOpen_range (isOpenEmbedding_tubeModel hσ hσ1)
    (tubeModel_mem_iff hσ hσ1) (range_tubeModel_inter hσ hσ1 p) (range_union_tubeModel hσ hσ1)
    (e planeBase)
  refine ⟨fun b => ?_, fun α η hrel => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨E.symm a, (hcomp _).symm.trans (congrArg _ (E.apply_symm_apply a))⟩
  · let ψ : FundamentalGroup U (e planeBase) →* _ := (planeHom α η).comp E.symm.toMonoidHom
    obtain ⟨Ψ, hΨ⟩ := hext ψ (fun i => PathConnectedSpace.somePath _ _) fun i β => by
      refine apply_map_eq_one ?_ _ β
      obtain ⟨g, hg⟩ := exists_representsLoop planeBase
        (planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1)
      have hmer : meridianIn (isOpenEmbedding_tubeModel hσ hσ1 i).continuous
          (tubeModel_mem_iff hσ hσ1 (p := p) i) =
          (e : C(planeSet, U)).comp (planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1) :=
        ContinuousMap.ext fun u => Subtype.ext (tubeModel_circle hσ hσ1 i u)
      rw [hmer]
      refine KillsLoop.of_representsLoop (g₀ := E g) (hg.map _) ?_
      show planeHom α η (E.symm (E g)) = 1
      rw [E.symm_apply_apply, planeHom_apply _ _ hg, degree_winding, degree_winding,
        degree_planeTurn_planeCircle, zpow_one, ← hrel i, mul_zpow, ← zpow_mul, ← zpow_mul,
        mul_comm (p i), mul_comm (p i)]
    refine ⟨Ψ, MonoidHom.ext fun a => ?_⟩
    refine ((congrArg Ψ (hcomp a).symm).trans (hΨ _)).trans ?_
    exact congrArg (planeHom α η) (E.symm_apply_apply a)

section

variable {A : Type*} [CommGroup A]

/-- The values of an invariant on the loops of the outer piece follow from two values on circles
round centres and the value on the fibre. -/
theorem exists_values (χ : FundamentalGroup (space σ p) (outerPlane hσ hσ1 p planeBase) →* A) :
    ∃ (α : Fin 2 → A) (η : A),
      χ.comp (map (outerPlane hσ hσ1 p) planeBase) = planeHom α η ∧
      ∀ {g : FundamentalGroup (space σ p) (outerPlane hσ hσ1 p planeBase)}
        (γ : C(Circle, planeSet)), RepresentsLoop g ((outerPlane hσ hσ1 p).comp γ) →
        χ g = α 0 ^ Circle.degree ((winding 0).comp γ) *
          α 1 ^ Circle.degree ((winding 1).comp γ) * η ^ Circle.degree (planeTurn.comp γ) := by
  obtain ⟨α, η, h⟩ := exists_eq_planeHom hσ hσ1 (χ.comp (map (outerPlane hσ hσ1 p) planeBase))
  refine ⟨α, η, h, fun {g} γ hg => ?_⟩
  obtain ⟨g₀, hg₀⟩ := exists_representsLoop planeBase γ
  rw [← planeHom_apply α η hg₀, ← h]
  exact RepresentsLoop.map_eq χ hg (hg₀.map _)

theorem values_centreLoop {χ : FundamentalGroup (space σ p) (outerPlane hσ hσ1 p planeBase) →* A}
    {α : Fin 2 → A} {η : A}
    (h : ∀ {g : FundamentalGroup (space σ p) (outerPlane hσ hσ1 p planeBase)}
      (γ : C(Circle, planeSet)), RepresentsLoop g ((outerPlane hσ hσ1 p).comp γ) →
      χ g = α 0 ^ Circle.degree ((winding 0).comp γ) *
        α 1 ^ Circle.degree ((winding 1).comp γ) * η ^ Circle.degree (planeTurn.comp γ)) :
    (∀ {g} (i : Fin 3), RepresentsLoop g (centreLoop hσ hσ1 p i) →
      χ g = α 0 ^ windingNumber 0 i * α 1 ^ windingNumber 1 i) ∧
    ∀ {g}, RepresentsLoop g (fibreLoop hσ hσ1 p) → χ g = η := by
  refine ⟨fun {g} i hg => ?_, fun {g} hg => ?_⟩
  · rw [h _ hg, degree_winding, degree_winding, degree_planeTurn_planeCircle]
    simp
  · rw [h _ hg, degree_winding_planeFibre, degree_winding_planeFibre, degree_planeTurn_planeFibre]
    simp

variable {x₀ : space σ p}

/-- **The relations of the solid tori**: `p i` times a circle round the `i`-th centre and the
fibre. -/
theorem zpow_mul_eq_one (χ : FundamentalGroup (space σ p) x₀ →* A) (i : Fin 3)
    {g k : FundamentalGroup (space σ p) x₀} (hg : RepresentsLoop g (centreLoop hσ hσ1 p i))
    (hk : RepresentsLoop k (fibreLoop hσ hσ1 p)) : χ g ^ p i * χ k = 1 := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  let c := PathConnectedSpace.somePath x₀ (outerPlane hσ hσ1 p planeBase)
  let E := fundamentalGroupMulEquivOfPath c
  let χ' := χ.comp E.symm.toMonoidHom
  have hval : ∀ a, χ a = χ' (E a) := fun a => congrArg χ (E.symm_apply_apply a).symm
  obtain ⟨α, η, -, h⟩ := exists_values hσ hσ1 χ'
  obtain ⟨hc, hf⟩ := values_centreLoop hσ hσ1 h
  rw [hval, hval, hc i ((representsLoop_mulEquivOfPath_iff c).2 hg),
    hf ((representsLoop_mulEquivOfPath_iff c).2 hk)]
  let γ := planeCircle hσ hσ1 i shrunkRadius_mem (p i) 1
  obtain ⟨m, hm⟩ := exists_representsLoop (outerPlane hσ hσ1 p planeBase)
    ((outerPlane hσ hσ1 p).comp γ)
  have h1 := killsLoop_of_nullhomotopic χ' (nullhomotopic_meridian hσ hσ1 i) m hm
  rw [h γ hm, degree_winding, degree_winding, degree_planeTurn_planeCircle, zpow_one] at h1
  rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm _ (p i), mul_comm _ (p i)]
  exact h1

/-- **The relation of the sphere**: the three circles round the centres. -/
theorem mul_mul_eq_one (χ : FundamentalGroup (space σ p) x₀ →* A)
    {g : Fin 3 → FundamentalGroup (space σ p) x₀}
    (hg : ∀ i, RepresentsLoop (g i) (centreLoop hσ hσ1 p i)) :
    χ (g 0) * χ (g 1) * χ (g 2) = 1 := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  let c := PathConnectedSpace.somePath x₀ (outerPlane hσ hσ1 p planeBase)
  let E := fundamentalGroupMulEquivOfPath c
  let χ' := χ.comp E.symm.toMonoidHom
  have hval : ∀ a, χ a = χ' (E a) := fun a => congrArg χ (E.symm_apply_apply a).symm
  obtain ⟨α, η, -, h⟩ := exists_values hσ hσ1 χ'
  have hc := fun i => (values_centreLoop hσ hσ1 h).1 i
    ((representsLoop_mulEquivOfPath_iff c).2 (hg i))
  rw [hval, hval, hval, hc, hc, hc]
  simp [windingNumber, mul_comm, mul_assoc, mul_left_comm]

/-- **The loops generate up to commutators**: two invariants agreeing on them are equal. -/
theorem monoidHom_ext {χ χ' : FundamentalGroup (space σ p) x₀ →* A}
    (hc : ∀ (i : Fin 3) g, RepresentsLoop g (centreLoop hσ hσ1 p i) → χ g = χ' g)
    (hf : ∀ g, RepresentsLoop g (fibreLoop hσ hσ1 p) → χ g = χ' g) : χ = χ' := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  let c := PathConnectedSpace.somePath x₀ (outerPlane hσ hσ1 p planeBase)
  let E := fundamentalGroupMulEquivOfPath c
  let θ := (χ * χ'⁻¹).comp E.symm.toMonoidHom
  suffices hθ : θ = 1 from mul_inv_eq_one.1 (MonoidHom.ext fun a => by
    have := DFunLike.congr_fun hθ (E a)
    simpa [θ] using this)
  obtain ⟨α, η, hθ, h⟩ := exists_values hσ hσ1 θ
  obtain ⟨hcv, hfv⟩ := values_centreLoop hσ hσ1 h
  have key : ∀ g, (χ (E.symm g) = χ' (E.symm g)) → θ g = 1 := fun g hg => by
    simp [θ, hg]
  have hα : ∀ k : Fin 2, α k = 1 := fun k => by
    obtain ⟨g, hg⟩ := exists_representsLoop x₀ (centreLoop hσ hσ1 p k.castSucc)
    have h1 := (hcv k.castSucc ((representsLoop_mulEquivOfPath_iff c).2 hg)).symm.trans
      (key _ (by simpa [E] using hc _ g hg))
    fin_cases k <;> simpa [windingNumber] using h1
  have hη : η = 1 := by
    obtain ⟨g, hg⟩ := exists_representsLoop x₀ (fibreLoop hσ hσ1 p)
    exact (hfv ((representsLoop_mulEquivOfPath_iff c).2 hg)).symm.trans
      (key _ (by simpa [E] using hf g hg))
  refine MonoidHom.ext fun b => ?_
  obtain ⟨a, rfl⟩ := (surjective_and_extension.{0} hσ hσ1).1 b
  rw [← MonoidHom.comp_apply, hθ, planeHom]
  simp [hα, hη]

/-- **There are no other relations.** -/
theorem exists_monoidHom (x₀ : space σ p) (α : Fin 3 → A) (η : A) (hsum : α 0 * α 1 * α 2 = 1)
    (hrel : ∀ i, α i ^ p i * η = 1) :
    ∃ χ : FundamentalGroup (space σ p) x₀ →* A,
      (∀ i g, RepresentsLoop g (centreLoop hσ hσ1 p i) → χ g = α i) ∧
        ∀ g, RepresentsLoop g (fibreLoop hσ hσ1 p) → χ g = η := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  let c := PathConnectedSpace.somePath x₀ (outerPlane hσ hσ1 p planeBase)
  let E := fundamentalGroupMulEquivOfPath c
  have hα : ∀ i, α 0 ^ windingNumber 0 i * α 1 ^ windingNumber 1 i = α i := fun i => by
    fin_cases i
    · simp [windingNumber]
    · simp [windingNumber]
    · simp [windingNumber, ← mul_inv, ← eq_inv_of_mul_eq_one_right hsum]
  obtain ⟨Ψ, hΨ⟩ := (surjective_and_extension hσ hσ1).2 (fun k => α k.castSucc) η fun i => by
    show (α 0 ^ windingNumber 0 i * α 1 ^ windingNumber 1 i) ^ p i * η = 1
    rw [hα i, hrel i]
  have hval : ∀ {g : FundamentalGroup (space σ p) (outerPlane hσ hσ1 p planeBase)}
      (γ : C(Circle, planeSet)), RepresentsLoop g ((outerPlane hσ hσ1 p).comp γ) →
      Ψ g = α 0 ^ Circle.degree ((winding 0).comp γ) *
        α 1 ^ Circle.degree ((winding 1).comp γ) * η ^ Circle.degree (planeTurn.comp γ) :=
    fun {g} γ hg => by
      obtain ⟨g₀, hg₀⟩ := exists_representsLoop planeBase γ
      refine (RepresentsLoop.map_eq Ψ hg (hg₀.map _)).trans ?_
      rw [← MonoidHom.comp_apply, hΨ, planeHom_apply _ _ hg₀]
      rfl
  obtain ⟨hc, hf⟩ := values_centreLoop hσ hσ1 (α := fun k => α k.castSucc) hval
  refine ⟨Ψ.comp E.toMonoidHom, fun i g hg => ?_, fun g hg => ?_⟩
  · exact (hc i ((representsLoop_mulEquivOfPath_iff c).2 hg)).trans (hα i)
  · exact hf ((representsLoop_mulEquivOfPath_iff c).2 hg)

end

end Knot.PretzelCover
