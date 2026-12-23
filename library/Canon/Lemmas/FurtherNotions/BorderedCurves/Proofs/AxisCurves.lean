/-
Pairs of closed curves that parametrise the boundary torus of a three-manifold.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.TorusCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.TorusAxes
import Canon.Lemmas.FurtherNotions.BorderedCurves.Proofs.Parametrisations

/-!
# Bordered three-manifolds as manifolds with two curves

A bordered three-manifold with torus boundary may be given by two oriented simple closed curves of
the boundary that cross once.  Such curves are the axes of a parametrisation of the boundary by the
plane modulo the lattice, and parametrisations with the same axes are carried to each other by a
homeomorphism of the manifold.

## Main results

* `FurtherNotions.BorderedCurves.exists_isBorderedStructure_iff`: the curves that are the axes of a
  parametrisation.
* `FurtherNotions.BorderedCurves.exists_isBorderedStructure_homotopic_iff`: the curves that are
  homotopic to the axes of a parametrisation.
* `FurtherNotions.BorderedCurves.exists_homeomorph_of_eqOn_axes`: the curves determine the bordered
  three-manifold.
-/

open Set Function Topology BorderedFloer

noncomputable section

namespace FurtherNotions.BorderedCurves

/-- The torus as the plane modulo the lattice. -/
private def cover (p : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2))

private theorem exp_eq_exp_iff (s t : ℝ) :
    Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) ↔ ∃ i : ℤ, s = t + i := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun i => ⟨fun h => ?_, fun h => by rw [h]; ring⟩
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)

private theorem cover_eq_cover_iff (p p' : ℝ × ℝ) :
    cover p = cover p' ↔ ∃ i j : ℤ, p = p' + ((i : ℝ), (j : ℝ)) := by
  simp only [cover, exp_eq_exp_iff, Prod.ext_iff, Prod.fst_add, Prod.snd_add, exists_and_left,
    exists_and_right]

private theorem surjective_exp : Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) := fun z => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨t / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ _ Real.two_pi_pos.ne')⟩

private theorem isOpenQuotientMap_cover : IsOpenQuotientMap cover := by
  have h : IsOpenQuotientMap fun t : ℝ => Circle.exp (2 * Real.pi * t) :=
    { surjective := surjective_exp
      continuous := by fun_prop
      isOpenMap := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
        (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap }
  exact h.prodMap h

/-- The two axes of the torus cross once. -/
private theorem crossOnce_axes :
    Surface.CrossOnce (range Torus.loopFst) (range Torus.loopSnd) := by
  have hs := Surface.isOpenEmbedding_planeShrink (one_half_pos (α := ℝ))
  have hs' : ∀ p, |(Surface.planeShrink (1 / 2) p).1| < 1 / 2 ∧
      |(Surface.planeShrink (1 / 2) p).2| < 1 / 2 := fun p => by
    simpa [Prod.norm_def] using Surface.planeShrink_mem_ball (one_half_pos (α := ℝ)) p
  have key : ∀ {a b : ℝ}, |a| < 1 / 2 → |b| < 1 / 2 →
      Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) → a = b := fun {a b} ha hb h => by
    obtain ⟨i, rfl⟩ := (exp_eq_exp_iff a b).1 h
    have h1 : |(i : ℝ)| < 1 := by
      rw [abs_lt] at ha hb ⊢
      constructor <;> linarith
    have h2 : i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    simp [h2]
  have h0 : ∀ {a : ℝ}, |a| < 1 / 2 → (Circle.exp (2 * Real.pi * a) = 1 ↔ a = 0) := fun {a} ha =>
    ⟨fun h => key ha (by norm_num) (h.trans (by simp)), fun h => by simp [h]⟩
  have ha : ∀ x : Circle × Circle, x ∈ range Torus.loopFst ↔ x.2 = 1 :=
    fun x => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨x.1, Prod.ext rfl h.symm⟩⟩
  have hb : ∀ x : Circle × Circle, x ∈ range Torus.loopSnd ↔ x.1 = 1 :=
    fun x => ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨x.2, Prod.ext h.symm rfl⟩⟩
  refine ⟨cover ∘ Surface.planeShrink (1 / 2), .of_continuous_injective_isOpenMap
    (isOpenQuotientMap_cover.continuous.comp hs.continuous) (fun p p' h => hs.injective ?_)
    (isOpenQuotientMap_cover.isOpenMap.comp hs.isOpenMap), ?_, ?_, ?_⟩
  · exact Prod.ext (key (hs' p).1 (hs' p').1 (congrArg Prod.fst h))
      (key (hs' p).2 (hs' p').2 (congrArg Prod.snd h))
  · rw [comp_apply, Prod.mk_zero_zero, Surface.planeShrink_zero]
    exact Subset.antisymm (fun x hx => Prod.ext (((hb x).1 hx.2).trans (by simp [cover]))
      (((ha x).1 hx.1).trans (by simp [cover]))) (singleton_subset_iff.2
        ⟨(ha _).2 (by simp [cover]), (hb _).2 (by simp [cover])⟩)
  · exact Set.ext fun p => (ha _).trans ((h0 (hs' p).2).trans
      (Surface.planeShrink_snd_eq_zero one_half_pos p))
  · exact Set.ext fun p => (hb _).trans ((h0 (hs' p).1).trans
      (Surface.planeShrink_fst_eq_zero one_half_pos p))

/-- A homeomorphism takes curves that cross once to such curves. -/
private theorem crossOnce_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (H : X ≃ₜ Y)
    {f g : C(Circle, X)} (h : Surface.CrossOnce (range f) (range g)) :
    Surface.CrossOnce (range ((H : C(X, Y)).comp f)) (range ((H : C(X, Y)).comp g)) := by
  have := (Surface.crossOnce_image_homeomorph H).2 h
  rwa [← range_comp, ← range_comp] at this

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M}

/-- A parametrisation identifies the torus with the boundary. -/
private theorem exists_homeomorph_cover {φ : ℝ × ℝ → M} (hφ : IsBorderedStructure bd φ) :
    ∃ H : Circle × Circle ≃ₜ bd, ∀ p, (H (cover p) : M) = φ p := by
  let q : C(ℝ × ℝ, Circle × Circle) := ⟨cover, isOpenQuotientMap_cover.continuous⟩
  have hq : IsQuotientMap q := isOpenQuotientMap_cover.isQuotientMap
  let F : C(ℝ × ℝ, bd) :=
    ⟨fun p => ⟨φ p, hφ.range_eq ▸ mem_range_self p⟩, hφ.continuous.subtype_mk _⟩
  have hF : ∀ p p' : ℝ × ℝ, F p = F p' ↔ cover p = cover p' := fun p p' => by
    rw [cover_eq_cover_iff, ← hφ.apply_eq_iff]
    exact Subtype.ext_iff
  have hF' : FactorsThrough F q := fun p p' h => (hF p p').2 h
  have hG : ∀ p, hq.lift F hF' (cover p) = F p := DFunLike.congr_fun (hq.lift_comp F hF')
  have hb : Bijective (hq.lift F hF') := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · obtain ⟨p, rfl⟩ := hq.surjective a
      obtain ⟨p', rfl⟩ := hq.surjective b
      exact (hF p p').1 ((hG p).symm.trans (h.trans (hG p')))
    · obtain ⟨p, hp⟩ := hφ.range_eq.symm.subset y.2
      exact ⟨cover p, (hG p).trans (Subtype.ext hp)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
    (hq.lift F hF').continuous, fun p => congrArg Subtype.val (hG p)⟩

/-- **Two curves on the boundary torus are the axes of a parametrisation iff they are simple and
cross once**, where they begin.  So a bordered three-manifold is a compact connected orientable
three-manifold with torus boundary and two such curves. -/
theorem exists_isBorderedStructure_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hc : CompactSpace M) (hc' : ConnectedSpace M) (ho : Nonempty (TopManifold.Orientation 3 M))
    (hbd : TopManifold.boundary 3 M = bd) (e : bd ≃ₜ Circle × Circle) {α β : C(Circle, bd)} :
    (∃ φ, IsBorderedStructure bd φ ∧ (∀ t, φ (0, t) = α (Circle.exp (2 * Real.pi * t))) ∧
        ∀ t, φ (t, 0) = β (Circle.exp (2 * Real.pi * t))) ↔
      Injective α ∧ Injective β ∧ α 1 = β 1 ∧ Surface.CrossOnce (range β) (range α) := by
  constructor
  · rintro ⟨φ, hφ, h0, h1⟩
    obtain ⟨H, hH⟩ := exists_homeomorph_cover hφ
    have hα : α = (H : C(Circle × Circle, bd)).comp Torus.loopSnd := ContinuousMap.ext fun w => by
      obtain ⟨t, rfl⟩ := surjective_exp w
      exact Subtype.ext ((h0 t).symm.trans ((hH _).symm.trans (by simp [cover, Torus.loopSnd])))
    have hβ : β = (H : C(Circle × Circle, bd)).comp Torus.loopFst := ContinuousMap.ext fun w => by
      obtain ⟨t, rfl⟩ := surjective_exp w
      exact Subtype.ext ((h1 t).symm.trans ((hH _).symm.trans (by simp [cover, Torus.loopFst])))
    refine ⟨hα ▸ H.injective.comp (Prod.mk_right_injective 1),
      hβ ▸ H.injective.comp (Prod.mk_left_injective 1), by rw [hα, hβ]; rfl, ?_⟩
    rw [hα, hβ]
    exact crossOnce_comp H crossOnce_axes
  · rintro ⟨hα, hβ, h1, h⟩
    obtain ⟨H, hH, hH'⟩ := FloerTheory.BorderedUniqueness.exists_homeomorph_axes e hα hβ h h1
    refine ⟨fun p => H (cover p), ⟨hM, hc, hc', ho, hbd, ?_, ?_, fun x y => ?_⟩,
      fun t => by simp [cover, hH], fun t => by simp [cover, hH']⟩
    · exact continuous_subtype_val.comp (H.continuous.comp isOpenQuotientMap_cover.continuous)
    · refine (range_subset_iff.2 fun p => Subtype.prop _).antisymm fun y hy => ?_
      obtain ⟨p, hp⟩ := (H.surjective.comp isOpenQuotientMap_cover.surjective) ⟨y, hy⟩
      exact ⟨p, congrArg Subtype.val hp⟩
    · rw [Subtype.coe_inj, H.injective.eq_iff, cover_eq_cover_iff]

/-- **Two closed curves on the boundary torus are homotopic to the axes of a parametrisation iff
their intersection number is `1` or `-1`**.  In coordinates of the torus this number is the
determinant of the classes of the curves. -/
theorem exists_isBorderedStructure_homotopic_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (hc : CompactSpace M) (hc' : ConnectedSpace M) (ho : Nonempty (TopManifold.Orientation 3 M))
    (hbd : TopManifold.boundary 3 M = bd) (e : bd ≃ₜ Circle × Circle) {α β : C(Circle, bd)} :
    (∃ φ, ∃ α' β' : C(Circle, bd), IsBorderedStructure bd φ ∧
        (∀ t, φ (0, t) = α' (Circle.exp (2 * Real.pi * t))) ∧
        (∀ t, φ (t, 0) = β' (Circle.exp (2 * Real.pi * t))) ∧ α'.Homotopic α ∧ β'.Homotopic β) ↔
      IsUnit (Matrix.of ![Torus.loopClass ((e : C(bd, Circle × Circle)).comp β),
        Torus.loopClass ((e : C(bd, Circle × Circle)).comp α)]).det := by
  have hdet : ∀ a b : Fin 2 → ℤ, (Matrix.of ![b, a]).det = b 0 * a 1 - b 1 * a 0 := fun a b => by
    simp [Matrix.det_fin_two]
  constructor
  · rintro ⟨φ, α', β', hφ, h0, h1, hα, hβ⟩
    obtain ⟨hα', hβ', -, h⟩ := (exists_isBorderedStructure_iff hM hc hc' ho hbd e).1 ⟨φ, hφ, h0, h1⟩
    have key := BordismPresentation.Markings.TorusCurves.wedge_eq_one_or_neg_one_of_crossOnce
      (γ := (e : C(bd, Circle × Circle)).comp β') (δ := (e : C(bd, Circle × Circle)).comp α')
      (e.injective.comp hβ') (e.injective.comp hα') (crossOnce_comp e h)
    rw [Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hα),
      Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl _).comp hβ)] at key
    rwa [hdet, Int.isUnit_iff]
  · intro h
    rw [← Matrix.det_transpose] at h
    obtain ⟨A, hA⟩ := (Matrix.isUnit_iff_isUnit_det _).2 h
    let H := (Torus.monomialHomeo A).trans e.symm
    have key : ∀ {γ : C(Circle, bd)} {δ : C(Circle, Circle × Circle)},
        (A : Matrix (Fin 2) (Fin 2) ℤ).mulVec (Torus.loopClass δ) =
          Torus.loopClass ((e : C(bd, Circle × Circle)).comp γ) →
        ((H : C(Circle × Circle, bd)).comp δ).Homotopic γ := fun {γ δ} hγ => by
      have h1 := BordismPresentation.Markings.TorusCurves.homotopic_of_loopClass_eq
        ((Torus.loopClass_monomialMap_comp A.1 δ).trans hγ)
      have h2 := (ContinuousMap.Homotopic.refl (e.symm : C(Circle × Circle, bd))).comp h1
      rwa [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc,
        Homeomorph.symm_comp_toContinuousMap, ContinuousMap.id_comp] at h2
    have hα := key (γ := α) (δ := Torus.loopSnd) (by
      rw [hA, Torus.loopClass_loopSnd]
      ext i
      simp [Matrix.mulVec, dotProduct])
    have hβ := key (γ := β) (δ := Torus.loopFst) (by
      rw [hA, Torus.loopClass_loopFst]
      ext i
      simp [Matrix.mulVec, dotProduct])
    obtain ⟨φ, hφ, h0, h1⟩ := (exists_isBorderedStructure_iff hM hc hc' ho hbd e
      (α := (H : C(Circle × Circle, bd)).comp Torus.loopSnd)
      (β := (H : C(Circle × Circle, bd)).comp Torus.loopFst)).2
        ⟨H.injective.comp (Prod.mk_right_injective 1), H.injective.comp (Prod.mk_left_injective 1),
          rfl, crossOnce_comp H crossOnce_axes⟩
    exact ⟨φ, _, _, hφ, h0, h1, hα, hβ⟩

/-- **The two curves determine the bordered three-manifold**: parametrisations with the same axes
are carried to each other by a homeomorphism of the manifold. -/
theorem exists_homeomorph_of_eqOn_axes {φ φ' : ℝ × ℝ → M} (hφ : IsBorderedStructure bd φ)
    (hφ' : IsBorderedStructure bd φ') (h0 : ∀ t, φ (0, t) = φ' (0, t))
    (h1 : ∀ t, φ (t, 0) = φ' (t, 0)) : ∃ Ψ : M ≃ₜ M, ∀ x, Ψ (φ x) = φ' x := by
  obtain ⟨H, hH0, hH, hq⟩ := exists_homeomorph_comp_eq hφ hφ' (h0 0)
  have hcomm := commute_of_eqOn_axes hφ hH0 hH hq fun s t _ => by
    unfold axisPoint
    split_ifs
    exacts [(h0 t).symm, (h1 t).symm]
  obtain ⟨-, Ψ, hΨ⟩ := exists_homeomorph_comp_torusChange (φ₀ := φ) (H := .refl _) (H' := H) hφ
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
    ⟨hH0, 1, 0, 0, 1, by norm_num, fun x i j => by simp [hcomm]⟩
    fun q => by simpa [hH0] using (hcomm 0 q).symm
  exact ⟨Ψ, fun x => (hΨ x).trans (hH x)⟩

end FurtherNotions.BorderedCurves
