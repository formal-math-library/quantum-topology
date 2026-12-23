/-
Contact forms near one-forms with a non-negative contact volume on closed three-manifolds.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Manifold3.Contact
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Perturbing a non-negative contact volume

Let `β` be a one-form on a closed oriented three-manifold with `β ∧ dβ ≥ 0`. If at every zero
`z` of `β ∧ dβ` there are functions `G` and `H`, the first vanishing at all zeros, with
`β ∧ dG ∧ dH ≠ 0` at `z`, then `β + ε η` is a contact form for a sum `η` of multiples of the
forms `G dH` and every small `ε > 0`.  The pull-back of a contact form along a branched covering
is of this kind.

## Main definitions

* `GaugeAnalysis.ContactExistence.contactVolume β`: the form `β ∧ dβ`.
* `GaugeAnalysis.ContactExistence.crossTerm β η`: the first order term of `(β + ε η) ∧ d (β + ε η)`.

## Main results

* `GaugeAnalysis.ContactExistence.isPositiveAt_contactVolume_pullback`: pull-backs of contact forms
  are contact where the map preserves orientation.
* `GaugeAnalysis.ContactExistence.exists_isContactForm_of_nonneg`: the perturbation.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.ContactExistence

/-- Euclidean three-space, the model of three-manifolds. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- A basis of a tangent space, numbered by `Fin 3`. -/
def frame {x : M} (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)) :
    Fin 3 → TangentSpace (𝓡 3) x :=
  fun i => b (finCongr finrank_euclideanSpace_fin.symm i)

variable (o) in
/-- A three-form is positive at `x`: it is so on every positive frame there. -/
def IsPositiveAt (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) (x : M) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
    b.orientation = o.toFun x → 0 < Ω x (frame b)

variable (o) in
/-- A three-form is non-negative at `x`: it is so on every positive frame there. -/
def IsNonnegAt (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) (x : M) : Prop :=
  ∀ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
    b.orientation = o.toFun x → 0 ≤ Ω x (frame b)

/-- The three-form `β ∧ dβ` of a one-form. -/
def contactVolume (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β (Manifold.extDeriv (𝓡 3) β)

/-- The first order term `β ∧ dη + η ∧ dβ` of the contact volume of `β + ε η`. -/
def crossTerm (β η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
  Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β (Manifold.extDeriv (𝓡 3) η) +
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) η (Manifold.extDeriv (𝓡 3) β)

/-- The contact volume of a smooth form is smooth. -/
theorem isSmoothForm_contactVolume {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) : Manifold.IsSmoothForm (𝓡 3) (contactVolume β) :=
  Manifold.IsSmoothForm.wedgeOne _ hβ hβ.extDeriv

/-- The cross term of smooth forms is smooth. -/
theorem isSmoothForm_crossTerm {β η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hη : Manifold.IsSmoothForm (𝓡 3) η) :
    Manifold.IsSmoothForm (𝓡 3) (crossTerm β η) :=
  (Manifold.IsSmoothForm.wedgeOne _ hβ hη.extDeriv).add
    (Manifold.IsSmoothForm.wedgeOne _ hη hβ.extDeriv)

/-- Contact forms are the smooth forms with everywhere positive contact volume. -/
theorem isContactForm_iff {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} :
    Manifold3.IsContactForm o β ↔
      Manifold.IsSmoothForm (𝓡 3) β ∧ ∀ x, IsPositiveAt o (contactVolume β) x :=
  Iff.rfl

/-- A positive frame exists at every point. -/
theorem exists_positive_basis (o : Manifold.Orientation (𝓡 3) M) (x : M) :
    ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x), b.orientation = o.toFun x := by
  have : Nonempty (Fin (finrank ℝ Space3)) := ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  exact ⟨_, Basis.orientation_adjustToOrientation
    ((Module.finBasis ℝ Space3) : Basis _ ℝ (TangentSpace (𝓡 3) x)) _⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values of a three-form on two frames differ by the determinant. -/
theorem apply_frame_eq (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) {x : M}
    (b b₀ : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)) :
    Ω x (frame b) = b₀.det b * Ω x (frame b₀) := by
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have h1 := DFunLike.congr_fun
    ((Ω x).toAlternatingMap.eq_smul_basis_det (b₀.reindex e)) (frame b)
  have hd : (b₀.reindex e).det (frame b) = b₀.det b := by
    rw [Basis.det_reindex]
    refine congrArg b₀.det (funext fun i => ?_)
    simp [frame, e]
  have hf : (⇑(b₀.reindex e) : Fin 3 → TangentSpace (𝓡 3) x) = frame b₀ :=
    funext fun i => by simp [frame, e]
  rw [AlternatingMap.smul_apply, hd, smul_eq_mul, hf] at h1
  exact h1.trans (mul_comm _ _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values of a three-form on two frames of one orientation differ by a positive factor. -/
theorem exists_pos_apply_frame (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) {x : M}
    {b b₀ : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)}
    (h : b.orientation = b₀.orientation) :
    ∃ c : ℝ, 0 < c ∧ Ω x (frame b) = c * Ω x (frame b₀) :=
  ⟨b₀.det b, (Basis.orientation_eq_iff_det_pos b₀ b).1 h.symm, apply_frame_eq Ω b b₀⟩

/-- A form is positive at a point when it is so on one positive frame. -/
theorem isPositiveAt_iff (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) {x : M}
    {b₀ : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)}
    (h₀ : b₀.orientation = o.toFun x) : IsPositiveAt o Ω x ↔ 0 < Ω x (frame b₀) := by
  refine ⟨fun h => h b₀ h₀, fun h b hb => ?_⟩
  obtain ⟨c, hc, he⟩ := exists_pos_apply_frame Ω (hb.trans h₀.symm)
  exact he ▸ mul_pos hc h

/-- A form is non-negative at a point when it is so on one positive frame. -/
theorem isNonnegAt_iff (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) {x : M}
    {b₀ : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)}
    (h₀ : b₀.orientation = o.toFun x) : IsNonnegAt o Ω x ↔ 0 ≤ Ω x (frame b₀) := by
  refine ⟨fun h => h b₀ h₀, fun h b hb => ?_⟩
  obtain ⟨c, hc, he⟩ := exists_pos_apply_frame Ω (hb.trans h₀.symm)
  exact he ▸ mul_nonneg hc.le h

/-- Near a point a positive frame is carried to positive frames by the changes of coordinates. -/
theorem eventually_exists_positive_frame (x₀ : M)
    {b₀ : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x₀)}
    (h₀ : b₀.orientation = o.toFun x₀) :
    ∀ᶠ x in 𝓝 x₀, ∃ b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x),
      b.orientation = o.toFun x ∧
        ∀ i, frame b i = tangentCoordChange (𝓡 3) x₀ x x (frame b₀ i) := by
  filter_upwards [o.locally_const x₀, extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hA hxs
  obtain ⟨A, hA, hAo⟩ := hA
  refine ⟨b₀.map A.symm, ?_, fun i => ?_⟩
  · rw [Basis.orientation_map, h₀, ← hAo, ← Orientation.map_symm, Equiv.symm_apply_apply]
  · refine (LinearEquiv.symm_apply_eq A).2 ?_
    exact ((tangentCoordChange_comp ⟨⟨hxs, mem_extChartAt_source x⟩, hxs⟩).trans
      (tangentCoordChange_self hxs)).symm.trans (hA _).symm

/-- A smooth three-form, on a frame moved by the changes of coordinates, is continuous. -/
theorem continuousAt_apply_frame {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) (x₀ : M) (v : Fin 3 → Space3) :
    ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 3) x₀ x x (v i)) x₀ := by
  have h2 : ContinuousAt (fun x =>
      Manifold.formInChartB (𝓡 3) x₀ Ω (extChartAt (𝓡 3) x₀ x) v) x₀ :=
    ((ContinuousAlternatingMap.apply ℝ Space3 ℝ v).continuous.continuousAt).comp
      (((hΩ x₀).continuousOn.continuousAt ((isOpen_extChartAt_target x₀).mem_nhds
        (mem_extChartAt_target x₀))).comp (continuousAt_extChartAt x₀))
  refine h2.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) x₀] with x hx
  rw [Manifold.formInChart_apply, (extChartAt (𝓡 3) x₀).left_inv hx]

/-- The value at the centre of a moved frame is the value on the frame. -/
theorem apply_frame_self (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) (x₀ : M)
    (v : Fin 3 → TangentSpace (𝓡 3) x₀) :
    (Ω x₀ fun i => tangentCoordChange (𝓡 3) x₀ x₀ x₀ (v i)) = Ω x₀ v :=
  congrArg (Ω x₀) (funext fun _ => tangentCoordChange_self (mem_extChartAt_source x₀))

/-- Positivity of a smooth three-form is open. -/
theorem isOpen_setOf_isPositiveAt {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) : IsOpen {x | IsPositiveAt o Ω x} := by
  refine isOpen_iff_mem_nhds.2 fun x₀ h => ?_
  obtain ⟨b₀, h₀⟩ := exists_positive_basis o x₀
  filter_upwards [eventually_exists_positive_frame x₀ h₀,
    (continuousAt_apply_frame hΩ x₀ (frame b₀)).eventually
      (lt_mem_nhds ((apply_frame_self Ω x₀ (frame b₀)).symm ▸ h b₀ h₀))] with x hx hpos
  obtain ⟨b, hb, hbe⟩ := hx
  refine (isPositiveAt_iff Ω hb).2 ?_
  rwa [funext hbe]

/-- A smooth three-form that is non-negative on a dense set is non-negative. -/
theorem isNonnegAt_of_mem_closure {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) {S : Set M} (hS : ∀ x ∈ S, IsNonnegAt o Ω x) {x₀ : M}
    (hx₀ : x₀ ∈ closure S) : IsNonnegAt o Ω x₀ := by
  obtain ⟨b₀, h₀⟩ := exists_positive_basis o x₀
  refine (isNonnegAt_iff Ω h₀).2 (le_of_not_gt fun hneg => ?_)
  have hev := (eventually_exists_positive_frame x₀ h₀).and
    ((continuousAt_apply_frame hΩ x₀ (frame b₀)).eventually
      (gt_mem_nhds ((apply_frame_self Ω x₀ (frame b₀)).symm ▸ hneg)))
  obtain ⟨x, ⟨⟨b, hb, hbe⟩, hx⟩, hxS⟩ := mem_closure_iff_nhds.1 hx₀ _ hev
  have := hS x hxS b hb
  rw [funext hbe] at this
  exact hx.not_ge this

section Pullback

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space3 N] [IsManifold (𝓡 3) ∞ N]
  {o' : Manifold.Orientation (𝓡 3) N}

/-- The pull-back of a contact form along a smooth map has positive contact volume where the map
preserves orientation. -/
theorem isPositiveAt_contactVolume_pullback {α : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsContactForm o' α) {f : M → N} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) {x : M}
    (hx : o.PreservesAt o' f x) :
    IsPositiveAt o (contactVolume (Manifold.pullback (𝓡 3) (𝓡 3) f α)) x := by
  obtain ⟨A, hA, hAo⟩ := hx
  intro b hb
  rw [contactVolume, Manifold.extDeriv_pullback hα.1 hf, ← Manifold.pullback_wedgeOne,
    Manifold.pullback_apply]
  have hb' : (b.map A).orientation = o'.toFun (f x) := by
    rw [Basis.orientation_map, hb]
    refine Eq.trans ?_ hAo
    generalize Orientation.map (Fin (finrank ℝ Space3)) A (o.toFun x) = w
    induction w using Module.Ray.ind with | _ u hu => ?_
    rfl
  refine lt_of_lt_of_eq (hα.2 (f x) (b.map A) hb') (congrArg _ (funext fun i => ?_))
  exact hA _

/-- The pull-back of a contact form along an orientation preserving diffeomorphism is one. -/
theorem isContactForm_pullback {α : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold3.IsContactForm o' α) {f : M → N} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (h : o.Preserves o' f) : Manifold3.IsContactForm o (Manifold.pullback (𝓡 3) (𝓡 3) f α) :=
  isContactForm_iff.2 ⟨hα.1.pullback hf, fun x => isPositiveAt_contactVolume_pullback hα hf (h x)⟩

end Pullback

/-- The cross term is additive in the perturbation. -/
theorem crossTerm_add (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    {η η' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (hη' : Manifold.IsSmoothForm (𝓡 3) η') (x : M)
    (v : Fin 3 → TangentSpace (𝓡 3) x) :
    crossTerm β (η + η') x v = crossTerm β η x v + crossTerm β η' x v := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv, crossTerm, crossTerm, crossTerm, Manifold.extDeriv_add hη hη']
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, Manifold.wedgeOne_apply_two,
    ContinuousLinearMap.mul_apply']
  ring

/-- The contact volume of `β + ε η`. -/
theorem contactVolume_add_smul {β η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hη : Manifold.IsSmoothForm (𝓡 3) η) (ε : ℝ) (x : M)
    (v : Fin 3 → TangentSpace (𝓡 3) x) :
    contactVolume (β + ε • η) x v =
      contactVolume β x v + ε * crossTerm β η x v + ε ^ 2 * contactVolume η x v := by
  have hv : v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [hv, contactVolume, contactVolume, contactVolume, crossTerm,
    Manifold.extDeriv_add hβ (hη.const_smul ε), Manifold.extDeriv_smul]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_two,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  ring

variable [CompactSpace M]

/-- Where the contact volume of `β` is zero its cross term with `η` is positive: then `β + ε η` is
a contact form for small positive `ε`. -/
theorem exists_isContactForm_of_crossTerm {β η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (h0 : ∀ x, IsNonnegAt o (contactVolume β) x)
    (h : ∀ x, IsPositiveAt o (contactVolume β) x ∨ IsPositiveAt o (crossTerm β η) x) :
    ∃ α, Manifold3.IsContactForm o α := by
  have key : ∀ y ∈ (univ : Set M), ∀ᶠ p : ℝ × M in 𝓝 (0, y),
      0 < p.1 → IsPositiveAt o (contactVolume (β + p.1 • η)) p.2 := by
    intro x₀ _
    obtain ⟨b₀, h₀⟩ := exists_positive_basis o x₀
    let P : ℝ × M → ℝ := fun p => contactVolume β p.2 fun i =>
      tangentCoordChange (𝓡 3) x₀ p.2 p.2 (frame b₀ i)
    let Q : ℝ × M → ℝ := fun p => crossTerm β η p.2 fun i =>
      tangentCoordChange (𝓡 3) x₀ p.2 p.2 (frame b₀ i)
    let R : ℝ × M → ℝ := fun p => contactVolume η p.2 fun i =>
      tangentCoordChange (𝓡 3) x₀ p.2 p.2 (frame b₀ i)
    have hsnd : ContinuousAt (Prod.snd : ℝ × M → M) (0, x₀) := continuousAt_snd
    have hP : ContinuousAt P (0, x₀) :=
      (continuousAt_apply_frame (isSmoothForm_contactVolume hβ) x₀ (frame b₀)).comp' hsnd
    have hQ : ContinuousAt Q (0, x₀) :=
      (continuousAt_apply_frame (isSmoothForm_crossTerm hβ hη) x₀ (frame b₀)).comp' hsnd
    have hR : ContinuousAt R (0, x₀) :=
      (continuousAt_apply_frame (isSmoothForm_contactVolume hη) x₀ (frame b₀)).comp' hsnd
    have hpos : ∀ᶠ p : ℝ × M in 𝓝 (0, x₀),
        0 < P p + p.1 * Q p + p.1 ^ 2 * R p ∨ 0 < Q p + p.1 * R p := by
      rcases h x₀ with h' | h'
      · have hc : ContinuousAt (fun p : ℝ × M => P p + p.1 * Q p + p.1 ^ 2 * R p) (0, x₀) :=
          (hP.add (continuousAt_fst.mul hQ)).add ((continuousAt_fst.pow 2).mul hR)
        refine (hc.eventually (lt_mem_nhds (a := (0 : ℝ)) ?_)).mono fun _ => Or.inl
        simpa [show P (0, x₀) = contactVolume β x₀ (frame b₀) from apply_frame_self _ x₀ _]
          using h' b₀ h₀
      · have hc : ContinuousAt (fun p : ℝ × M => Q p + p.1 * R p) (0, x₀) :=
          hQ.add (continuousAt_fst.mul hR)
        refine (hc.eventually (lt_mem_nhds (a := (0 : ℝ)) ?_)).mono fun _ => Or.inr
        simpa [show Q (0, x₀) = crossTerm β η x₀ (frame b₀) from apply_frame_self _ x₀ _]
          using h' b₀ h₀
    filter_upwards [hpos, hsnd.eventually (eventually_exists_positive_frame x₀ h₀)] with p hp hb hε
    obtain ⟨b, hb, hbe⟩ := hb
    refine (isPositiveAt_iff _ hb).2 ?_
    rw [contactVolume_add_smul hβ hη]
    have hP0 : 0 ≤ contactVolume β p.2 (frame b) := h0 p.2 b hb
    rw [funext hbe] at hP0 ⊢
    change 0 ≤ P p at hP0
    change 0 < P p + p.1 * Q p + p.1 ^ 2 * R p
    rcases hp with hp | hp
    · exact hp
    · nlinarith [mul_pos hε hp]
  obtain ⟨ε, hε, hεp⟩ := Filter.Eventually.exists
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
      (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun ε x => 0 < ε → IsPositiveAt o (contactVolume (β + ε • η)) x) key)))
  exact ⟨β + ε • η, isContactForm_iff.2 ⟨hβ.add (hη.const_smul ε), fun x => hεp x (mem_univ x) hε⟩⟩

variable [T2Space M]

/-- **The perturbation.** A form with non-negative contact volume, near whose zeros suitable pairs
of functions exist, is close to a contact form. -/
theorem exists_isContactForm_of_nonneg {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (h0 : ∀ x, IsNonnegAt o (contactVolume β) x)
    (hfold : ∀ z, ¬ IsPositiveAt o (contactVolume β) z →
      ∃ G H : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
        (∀ x, ¬ IsPositiveAt o (contactVolume β) x → G x = 0) ∧
        ∃ v, Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β
          (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
            (Manifold.differential (𝓡 3) G) (Manifold.differential (𝓡 3) H)) z v ≠ 0) :
    ∃ α, Manifold3.IsContactForm o α := by
  set Z : Set M := {x | ¬ IsPositiveAt o (contactVolume β) x} with hZdef
  have hZ : IsCompact Z :=
    ((isOpen_setOf_isPositiveAt (isSmoothForm_contactVolume hβ)).isClosed_compl).isCompact
  obtain ⟨η, hη, hηZ⟩ : ∃ η, Manifold.IsSmoothForm (𝓡 3) η ∧ ∀ z ∈ Z,
      IsNonnegAt o (crossTerm β η) z ∧ (z ∈ Z → IsPositiveAt o (crossTerm β η) z) := by
    refine hZ.induction_on (p := fun s => ∃ η, Manifold.IsSmoothForm (𝓡 3) η ∧ ∀ z ∈ Z,
      IsNonnegAt o (crossTerm β η) z ∧ (z ∈ s → IsPositiveAt o (crossTerm β η) z)) ?_ ?_ ?_ ?_
    · refine ⟨0, Manifold.isSmoothForm_zero, fun z _ => ⟨fun b _ => le_of_eq ?_, fun h => h.elim⟩⟩
      have := crossTerm_add β (Manifold.isSmoothForm_zero (I := 𝓡 3) (M := M) (V := ℝ))
        Manifold.isSmoothForm_zero z (frame b)
      rw [add_zero] at this
      linarith
    · rintro s t hst ⟨η, hη, h⟩
      exact ⟨η, hη, fun z hz => ⟨(h z hz).1, fun hzs => (h z hz).2 (hst hzs)⟩⟩
    · rintro s t ⟨η, hη, h⟩ ⟨η', hη', h'⟩
      refine ⟨η + η', hη.add hη', fun z hz => ⟨fun b hb => ?_, fun hzs b hb => ?_⟩⟩ <;>
        rw [crossTerm_add β hη hη']
      · exact add_nonneg ((h z hz).1 b hb) ((h' z hz).1 b hb)
      · rcases hzs with hzs | hzs
        · exact add_pos_of_pos_of_nonneg ((h z hz).2 hzs b hb) ((h' z hz).1 b hb)
        · exact add_pos_of_nonneg_of_pos ((h z hz).1 b hb) ((h' z hz).2 hzs b hb)
    · intro z hz
      obtain ⟨G, H, hG, hH, hG0, v, hv⟩ := hfold z hz
      set Ω := Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β
          (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
            (Manifold.differential (𝓡 3) G) (Manifold.differential (𝓡 3) H)) with hΩdef
      have hΩs : Manifold.IsSmoothForm (𝓡 3) Ω :=
        Manifold.IsSmoothForm.wedgeOne _ hβ
          ((Manifold.isSmoothForm_differential hH).differential_wedge hG)
      -- a sign that makes the form positive at `z`
      obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, IsPositiveAt o (σ • Ω) z := by
        obtain ⟨b₀, h₀⟩ := exists_positive_basis o z
        have hne : Ω z (frame b₀) ≠ 0 := fun h => hv <| by
          let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
          have h1 := DFunLike.congr_fun
            ((Ω z).toAlternatingMap.eq_smul_basis_det (b₀.reindex e)) v
          rw [show (⇑(b₀.reindex e) : Fin 3 → TangentSpace (𝓡 3) z) = frame b₀ from
            funext fun i => by simp [frame, e]] at h1
          simpa [h] using h1
        exact ⟨Ω z (frame b₀), (isPositiveAt_iff _ h₀).2 (mul_self_pos.2 hne)⟩
      obtain ⟨f, -, hfV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 3) z).mem_iff.1
        ((isOpen_setOf_isPositiveAt (hΩs.const_smul σ)).mem_nhds hσ)
      have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => σ * f x * G x) :=
        (contMDiff_const.mul f.contMDiff).mul hG
      refine ⟨{x | 0 < f x}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
        f.continuous).mem_nhds (by simp)),
        fun x => (σ * f x * G x) • Manifold.differential (𝓡 3) H x,
        (Manifold.isSmoothForm_differential hH).fun_smul hF, fun y hy => ?_⟩
      -- at the zeros the cross term is `σ f` times the form
      have hB : ∀ u, crossTerm β (fun x => (σ * f x * G x) • Manifold.differential (𝓡 3) H x) y u =
          f y * (σ • Ω) y u := by
        intro u
        have hu : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
        have hGy : G y = 0 := hG0 y hy
        have hd : Manifold.differential (𝓡 3) (fun x => σ * f x * G x) y =
            (σ * f y) • Manifold.differential (𝓡 3) G y := by
          have hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => σ * f x) :=
            contMDiff_const.mul f.contMDiff
          rw [Manifold.differential_mul (hm.mdifferentiable (by simp))
            (hG.mdifferentiable (by simp))]
          simp only [Pi.add_apply, hGy, zero_smul, add_zero]
        rw [hu, crossTerm, Manifold.extDeriv_fun_smul hF (Manifold.isSmoothForm_differential hH)]
        simp only [hΩdef, Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_two,
          Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply', smul_eq_mul, hd, hGy]
        ring
      have hsupp : f y ≠ 0 → IsPositiveAt o (σ • Ω) y := fun hne =>
        hfV (subset_tsupport _ hne)
      refine ⟨fun b hb => ?_, fun hfy b hb => ?_⟩ <;> rw [hB]
      · rcases eq_or_ne (f y) 0 with h | h
        · simp [h]
        · exact mul_nonneg f.nonneg (hsupp h b hb).le
      · have hfy' : 0 < f y := hfy
        exact mul_pos hfy' (hsupp hfy'.ne' b hb)
  exact exists_isContactForm_of_crossTerm hβ hη h0 fun x =>
    or_iff_not_imp_left.2 fun hx => (hηZ x hx).2 hx

end GaugeAnalysis.ContactExistence
