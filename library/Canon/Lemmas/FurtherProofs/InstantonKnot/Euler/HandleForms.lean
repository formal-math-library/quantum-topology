/-
Closed differential forms on the union of two open sets.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.LocalCohomology.Contraction
import Canon.Lemmas.Manifold.LocalCohomology.MayerVietoris
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Polar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.DetectForms

/-!
# Closed forms on the union of two open sets

A closed form is exact if it has primitives on two open sets which cover the manifold and their
difference on the intersection is exact.  So a map into one of the sets which detects the closed
forms there may detect those on the manifold too.  This is done for a handle: the second set is the
product of two planes and meets the first one in the complement of a plane.

## Main definition

* `FurtherProofs.InstantonKnot.IsHandle I U b`: the handle `b` is attached to the open set `U`.

## Main results

* `FurtherProofs.InstantonKnot.mem_exactForms_of_cover`: primitives on two open sets.
* `FurtherProofs.InstantonKnot.DetectsForms.of_cover`: detection on two open sets.
* `FurtherProofs.InstantonKnot.IsHandle.detectsForms_one`,
  `FurtherProofs.InstantonKnot.IsHandle.detectsForms_two`: detection off a handle.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module TopologicalSpace Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The first cohomology of the circle has dimension one. -/
theorem finrank_deRhamCohomology_circle : finrank ℝ (deRhamCohomology (𝓡 1) Circle 1) = 1 := by
  obtain ⟨α, -⟩ := AlgebraicTopology.exists_addEquiv_isWindingHom_circle
  rw [(finite_finrank_deRhamCohomology_one (𝓡 1) Circle).2]
  refine (LinearEquiv.finrank_eq ((AddEquiv.addMonoidHomCongrLeft α).trans
    (zmultiplesAddHom ℤ).symm).toIntLinearEquiv).trans (finrank_self ℤ)

/-- Any two one-forms on the circle are proportional modulo exact forms. -/
theorem exists_sub_smul_mem_exactForms
    {θ θ' : (a : Circle) → TangentSpace (𝓡 1) a [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 1) θ)
    (hθ' : IsSmoothForm (𝓡 1) θ') (h : θ' ∉ exactForms (𝓡 1) Circle 1) :
    ∃ c : ℝ, θ - c • θ' ∈ exactForms (𝓡 1) Circle 1 := by
  have hd (θ : (a : Circle) → TangentSpace (𝓡 1) a [⋀^Fin 1]→L[ℝ] ℝ) :
      Manifold.extDeriv (𝓡 1) θ = 0 := eq_zero_of_finrank_lt (by simp) _
  have h0 : (Submodule.Quotient.mk ⟨⟨θ', hθ'⟩, LinearMap.mem_ker.2 (hd θ')⟩ :
      deRhamCohomology (𝓡 1) Circle 1) ≠ 0 := fun h1 => h
    (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h1))
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 finrank_deRhamCohomology_circle
    (Submodule.Quotient.mk ⟨⟨θ, hθ⟩, LinearMap.mem_ker.2 (hd θ)⟩)
  exact ⟨c, Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 hc.symm)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {q : ℕ}

/-- A smooth form on an open set extends to the manifold, smoothly at the points of the set. -/
theorem exists_extension {U : Opens M} {α : (x : U) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm I α) : ∃ α' ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U q,
      pullback I I (Subtype.val : U → M) α' = α := by
  classical
  let α' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ := fun x =>
    if h : x ∈ U then (show E [⋀^Fin q]→L[ℝ] ℝ from α ⟨x, h⟩) else 0
  have h1 : pullback I I (Subtype.val : U → M) α' = α := funext fun x =>
    (pullback_subtypeVal_apply U α' x).trans (dif_pos x.2)
  refine ⟨α', fun x hx => ⟨?_, trivial⟩, h1⟩
  have h2 := formInChartB_pullback_subtypeVal_eventuallyEq U α' ⟨x, hx⟩
  rw [h1] at h2
  exact (hα.contDiffWithinAt ⟨x, hx⟩).congr_of_eventuallyEq h2.symm
    (h2.symm.self_of_nhdsWithin (mem_range_self _))

/-- The exterior derivative of a form which is smooth on an open set. -/
theorem extDeriv_apply_of_pullback {U : Opens M} {α' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : α' ∈ smoothFormsOn (unrestricted (I := I) (M := M)) U q) (x : U) :
    Manifold.extDeriv I α' x = (show E [⋀^Fin (q + 1)]→L[ℝ] ℝ from
      Manifold.extDeriv I (pullback I I (Subtype.val : U → M) α') x) := by
  have h1 := extDeriv_pullback_apply (I := I) (I' := I) (f := (Subtype.val : U → M)) (x := x)
    (Filter.Eventually.of_forall fun y => contMDiff_subtype_val y)
    (differentiableWithinAt_of_mem hα x.2)
  rw [pullback_subtypeVal_apply] at h1
  exact h1.symm

/-- A form whose restriction to an open set is exact. -/
theorem mem_coboundariesOn_of_pullback {U : Opens M}
    {θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : pullback I I (Subtype.val : U → M) θ ∈ exactForms I U q) :
    θ ∈ coboundariesOn (unrestricted (I := I) (M := M)) U q := by
  cases q with
  | zero =>
    exact fun x hx => (pullback_subtypeVal_apply U θ ⟨x, hx⟩).symm.trans
      (congrFun ((Submodule.mem_bot ℝ).1 h) ⟨x, hx⟩)
  | succ q =>
    obtain ⟨⟨α, hα⟩, hαθ⟩ := h
    obtain ⟨α', hα', rfl⟩ := exists_extension hα
    exact ⟨α', hα', fun x hx => (extDeriv_apply_of_pullback hα' ⟨x, hx⟩).trans
      ((congrFun hαθ ⟨x, hx⟩).trans (pullback_subtypeVal_apply U θ ⟨x, hx⟩))⟩

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **Primitives on two open sets** whose difference on the intersection is exact. -/
theorem mem_exactForms_of_cover {U B : Opens M} (hUB : ∀ x, x ∈ U ∨ x ∈ B)
    {θ : (x : M) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {α : (x : U) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hα : IsSmoothForm I α)
    (hαθ : Manifold.extDeriv I α = pullback I I (Subtype.val : U → M) θ)
    {β : (x : B) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hβ : IsSmoothForm I β)
    (hβθ : Manifold.extDeriv I β = pullback I I (Subtype.val : B → M) θ)
    (h : restrictForm (inf_le_left : U ⊓ B ≤ U) α - restrictForm (inf_le_right : U ⊓ B ≤ B) β ∈
      exactForms I (U ⊓ B : Opens M) q) : θ ∈ exactForms I M (q + 1) := by
  obtain ⟨α', hα', rfl⟩ := exists_extension hα
  obtain ⟨β', hβ', rfl⟩ := exists_extension hβ
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have := Manifold.metrizableSpace I M
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    B.2.isClosed_compl U.2.isClosed_compl
    (disjoint_left.2 fun x hx hx' => (hUB x).elim hx' hx)
  suffices h1 : θ ∈ coboundariesOn (unrestricted (I := I) (M := M)) (U ∪ B) (q + 1) by
    obtain ⟨γ, hγ, hγθ⟩ := h1
    exact ⟨⟨γ, isSmoothForm_of_forall_contDiffWithinAt fun x => (hγ x (hUB x)).1⟩,
      funext fun x => hγθ x (hUB x)⟩
  refine exists_glued_primitive isStableUnderExtDeriv_unrestricted U.2 B.2 (U ⊓ B).2 f.contMDiff
    (fun x hx => ?_) (fun x hx => ?_) subset_rfl hα' (fun x hx => ?_) hβ' (fun x hx => ?_)
    (mem_coboundariesOn_of_pullback (U := U ⊓ B) ?_)
  · exact or_iff_not_imp_right.2 fun h =>
      (subset_interior_iff_mem_nhdsSet.2 hf0) fun h' => h ⟨hx, h'⟩
  · exact or_iff_not_imp_right.2 fun h =>
      (subset_interior_iff_mem_nhdsSet.2 hf1) fun h' => h ⟨h', hx⟩
  · exact (extDeriv_apply_of_pullback hα' ⟨x, hx⟩).trans ((congrFun hαθ ⟨x, hx⟩).trans
      (pullback_subtypeVal_apply U θ ⟨x, hx⟩))
  · exact (extDeriv_apply_of_pullback hβ' ⟨x, hx⟩).trans ((congrFun hβθ ⟨x, hx⟩).trans
      (pullback_subtypeVal_apply B θ ⟨x, hx⟩))
  · convert h using 1
    exact funext fun x => (pullback_subtypeVal_apply (U ⊓ B) (α' - β') x).trans
      (congrArg₂ (fun a b : E [⋀^Fin q]→L[ℝ] ℝ => a - b)
        (pullback_subtypeVal_apply U α' ⟨x, x.2.1⟩)
        (pullback_subtypeVal_apply B β' ⟨x, x.2.2⟩)).symm

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The difference of closed forms on two open sets is closed on the smaller one. -/
theorem extDeriv_sub_restrictForm {W U : Opens M} (h : W ≤ U)
    {μ : (x : W) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hμ : IsSmoothForm I μ)
    (hdμ : Manifold.extDeriv I μ = 0) {α : (x : U) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (hα : IsSmoothForm I α) (hdα : Manifold.extDeriv I α = 0) :
    Manifold.extDeriv I (μ - restrictForm h α) = 0 := by
  refine (map_sub (extDerivLinear I W q) ⟨μ, hμ⟩ ⟨_, hα.restrictForm h⟩).trans ?_
  refine (congrArg₂ (· - ·) hdμ ((extDeriv_restrictForm h hα).trans ?_)).trans (sub_zero _)
  rw [hdα]
  rfl

/-- **Detection on the union of two open sets** `U` and `B`, if closed forms on `B` are exact and
those on the intersection come from `U` up to exact ones. -/
theorem DetectsForms.of_cover {U B : Opens M} (hUB : ∀ x, x ∈ U ∨ x ∈ B) {s : N → U}
    (hs : ContMDiff J I ∞ s) (hU : DetectsForms J I s (q + 1))
    (hB : ∀ β : (x : B) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ, IsSmoothForm I β →
      Manifold.extDeriv I β = 0 → β ∈ exactForms I B (q + 1))
    (h : ∀ μ : (x : (U ⊓ B : Opens M)) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ, IsSmoothForm I μ →
      Manifold.extDeriv I μ = 0 → ∃ α : (x : U) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ,
        IsSmoothForm I α ∧ Manifold.extDeriv I α = 0 ∧
          μ - restrictForm (inf_le_left : U ⊓ B ≤ U) α ∈ exactForms I (U ⊓ B : Opens M) q) :
    DetectsForms J I (fun y => (s y : M)) (q + 1) := fun θ hθ hd hs' => by
  have hv (W : Opens M) : ContMDiff I I ∞ (Subtype.val : W → M) := contMDiff_subtype_val
  have hdW (W : Opens M) : Manifold.extDeriv I (pullback I I (Subtype.val : W → M) θ) = 0 := by
    rw [extDeriv_pullback hθ (hv W), hd, pullback_zero]
  obtain ⟨⟨α, hα⟩, hαθ⟩ := hU (hθ.pullback (hv U)) (hdW U) (by
    rw [← pullback_comp ((hv U).mdifferentiable (by simp)) (hs.mdifferentiable (by simp))]
    exact hs')
  obtain ⟨⟨β, hβ⟩, hβθ⟩ := hB _ (hθ.pullback (hv B)) (hdW B)
  have hα' := hα.restrictForm (inf_le_left : U ⊓ B ≤ U)
  have hβ' := hβ.restrictForm (inf_le_right : U ⊓ B ≤ B)
  obtain ⟨α₀, hα₀, hd₀, h₀⟩ := h _ (hα'.sub hβ') (by
    refine (map_sub (extDerivLinear I (U ⊓ B : Opens M) q) ⟨_, hα'⟩ ⟨_, hβ'⟩).trans
      (sub_eq_zero.2 ?_)
    refine (extDeriv_restrictForm inf_le_left hα).trans (Eq.trans ?_
      (extDeriv_restrictForm inf_le_right hβ).symm)
    rw [show Manifold.extDeriv I α = _ from hαθ, show Manifold.extDeriv I β = _ from hβθ]
    exact funext fun x => (pullback_subtypeVal_apply U θ ⟨x, x.2.1⟩).trans
      (pullback_subtypeVal_apply B θ ⟨x, x.2.2⟩).symm)
  refine mem_exactForms_of_cover hUB (hα.sub hα₀) ?_ hβ hβθ ?_
  · refine (map_sub (extDerivLinear I U q) ⟨α, hα⟩ ⟨α₀, hα₀⟩).trans ?_
    exact (congrArg₂ (· - ·) hαθ hd₀).trans (sub_zero _)
  · convert h₀ using 1
    exact sub_right_comm (restrictForm inf_le_left α) _ _

omit [IsManifold I ∞ M] [IsManifold J ∞ N] [FiniteDimensional ℝ E] [T2Space M]
  [SigmaCompactSpace M] in
/-- An injective local diffeomorphism is a diffeomorphism onto an open set. -/
theorem exists_diffeomorph_of_injective {f : N → M} (hf : IsLocalDiffeomorph J I ∞ f)
    (hi : Function.Injective f) {W : Opens M} (hW : (W : Set M) = range f) :
    ∃ Φ : N ≃ₘ^∞⟮J, I⟯ W, ∀ x, (Φ x : M) = f x :=
  ⟨(isLocalDiffeomorph_codRestrict_opens hf W fun x => hW.ge (mem_range_self x))
    |>.diffeomorphOfBijective ⟨fun x y h => hi (congrArg Subtype.val h), fun x => by
      obtain ⟨y, hy⟩ := hW.le x.2
      exact ⟨y, Subtype.ext hy⟩⟩, fun _ => rfl⟩

/-- The circle in the product of a line, a circle and a plane detects closed forms. -/
theorem detectsForms_circle : DetectsForms (𝓡 1) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
    (fun a : Circle => ((0 : ℝ), (a, (0 : ℂ)))) q := by
  refine detectsForms_of_homotopy (r := fun p => p.2.1) (h := fun p : (ℝ × (Circle × ℂ)) × ℝ =>
    (p.2 • p.1.1, (p.1.2.1, p.2 • p.1.2.2))) (contMDiff_fst.comp contMDiff_snd)
    (contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)) ?_ (fun p => ?_) fun p => ?_
  · have h1 := contMDiff_fst.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
      (M := ℝ × (Circle × ℂ)) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞))
    have h2 := contMDiff_snd.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ)))
      (M := ℝ × (Circle × ℂ)) (J := 𝓘(ℝ, ℝ)) (N := ℝ) (n := ∞))
    exact (contMDiff_snd.smul h1).prodMk ((contMDiff_fst.comp h2).prodMk
      (contMDiff_snd.smul (contMDiff_snd.comp h2)))
  · simp
  · simp

/-- The product `b` of two planes is attached to the open set `U` along the points off the
plane `z = 0`. -/
structure IsHandle (I : ModelWithCorners ℝ E H) (U : Opens M) (b : ℂ × ℂ → M) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ b
  injective : Function.Injective b
  mem_or (x : M) : x ∈ U ∨ x ∈ range b
  apply_mem_iff (q : ℂ × ℂ) : b q ∈ U ↔ q.1 ≠ 0

namespace IsHandle

variable {U : Opens M} {b : ℂ × ℂ → M} (h : IsHandle I U b)
include h

omit [T2Space M] [SigmaCompactSpace M] in
/-- Closed forms on the handle are exact. -/
theorem mem_exactForms [I.Boundaryless] {B : Opens M} (hB : (B : Set M) = range b)
    {β : (x : B) → TangentSpace I x [⋀^Fin (q + 1)]→L[ℝ] ℝ} (hβ : IsSmoothForm I β)
    (hd : Manifold.extDeriv I β = 0) : β ∈ exactForms I B (q + 1) := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_injective h.isLocalDiffeomorph h.injective hB
  have h1 : ContMDiff (I.prod 𝓘(ℝ)) I ∞ fun p : B × ℝ => Φ (p.2 • Φ.symm p.1) :=
    Φ.contMDiff.comp (contMDiff_snd.smul (Φ.symm.contMDiff.comp contMDiff_fst))
  have h2 := pullback_mem_exactForms_of_nullHomotopy (f := id) (a := 0) (b := 1) (c := Φ 0) h1
    (fun x => by simp) (fun x => by simp) hβ hd
  rwa [pullback_id] at h2

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The circle in the overlap detects closed forms. -/
theorem exists_circle {B : Opens M} (hB : (B : Set M) = range b) :
    ∃ k : Circle → (U ⊓ B : Opens M), ContMDiff (𝓡 1) I ∞ k ∧ (∀ a, (k a : M) = b (a, 0)) ∧
      ∀ q, DetectsForms (𝓡 1) I k q := by
  have h1 (p : ℝ × (Circle × ℂ)) : p ∈ polar.target := mem_univ p
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_injective (f := fun p => b (polar.symm p))
    (W := U ⊓ B) (fun p => (polar.symm.isLocalDiffeomorphAt _ _ _ (h1 p)).comp _ _
      (h.isLocalDiffeomorph _))
    (fun p p' hp => polar.symm.injOn (h1 p) (h1 p') (h.injective hp)) (by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨p, rfl⟩ := hB.le hx'
      exact ⟨polar p, congrArg b (polar.left_inv ((h.apply_mem_iff p).1 hx))⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(h.apply_mem_iff _).2 (polar.map_target (h1 p)), hB.ge (mem_range_self _)⟩)
  have h2 : ContMDiff (𝓡 1) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞
      fun a : Circle => ((0 : ℝ), (a, (0 : ℂ))) :=
    contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)
  refine ⟨fun a => Φ (0, (a, 0)), Φ.contMDiff.comp h2, fun a => ?_, fun q => ?_⟩
  · refine (hΦ _).trans (congrArg b ?_)
    simp [polar]
  · refine DetectsForms.of_comp Φ.symm.contMDiff Φ.contMDiff Φ.apply_symm_apply
      (Φ.contMDiff.comp h2) ?_
    rw [show Φ.symm ∘ (fun a : Circle => Φ (0, (a, 0))) = fun a => (0, (a, 0)) from
      funext fun a => Φ.symm_apply_apply _]
    exact detectsForms_circle

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The circle of the handle is smooth. -/
theorem contMDiff_circle : ContMDiff (𝓡 1) I ∞ fun a : Circle => b (a, 0) := by
  obtain ⟨k, hk, hkb, -⟩ := h.exists_circle (B := ⟨_, h.isLocalDiffeomorph.isOpen_range⟩) rfl
  simp only [← hkb]
  exact contMDiff_opens_iff.1 hk

/-- **Closed one-forms** are detected by maps which detect them off the handle. -/
theorem detectsForms_one [I.Boundaryless] {s : N → U} (hs : ContMDiff J I ∞ s)
    (hU : DetectsForms J I s 1) : DetectsForms J I (fun y => (s y : M)) 1 := by
  let B : Opens M := ⟨range b, h.isLocalDiffeomorph.isOpen_range⟩
  obtain ⟨k, hk, -, hkd⟩ := h.exists_circle (B := B) rfl
  refine DetectsForms.of_cover (U := U) (B := B) h.mem_or hs hU
    (fun β hβ hd => h.mem_exactForms rfl hβ hd) fun μ hμ hd => ?_
  have h1 := isSmoothForm_constOfIsEmpty_const (I := I) (M := U) (μ (k 1) ![])
  have h2 := extDeriv_constOfIsEmpty_const (I := I) (M := U) (μ (k 1) ![])
  have h3 := h1.restrictForm (inf_le_left : U ⊓ B ≤ U)
  refine ⟨_, h1, h2, hkd 0 (hμ.sub h3) (extDeriv_sub_restrictForm _ hμ hd h1 h2) ?_⟩
  refine (Submodule.mem_bot ℝ).2 (funext fun a => ContinuousAlternatingMap.ext fun v => ?_)
  have h4 := eq_of_extDeriv_eq_zero (hμ.pullback hk)
    (by rw [extDeriv_pullback hμ hk, hd, pullback_zero]) a 1
  exact sub_eq_zero.2 ((congrArg (μ (k a)) (Subsingleton.elim _ _)).trans
    (h4.trans (congrArg (μ (k 1)) (Subsingleton.elim _ _))))

/-- **Closed two-forms** are detected by maps which detect them off the handle, if a closed one-form
is not exact on the circle of the handle. -/
theorem detectsForms_two [I.Boundaryless] {s : N → U} (hs : ContMDiff J I ∞ s)
    (hU : DetectsForms J I s 2) {α : (x : U) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm I α) (hdα : Manifold.extDeriv I α = 0) {k : Circle → U}
    (hk : ∀ a, (k a : M) = b (a, 0)) (hk' : pullback (𝓡 1) I k α ∉ exactForms (𝓡 1) Circle 1) :
    DetectsForms J I (fun y => (s y : M)) 2 := by
  let B : Opens M := ⟨range b, h.isLocalDiffeomorph.isOpen_range⟩
  obtain ⟨k₀, hk₀, hkb, hkd⟩ := h.exists_circle (B := B) rfl
  refine DetectsForms.of_cover (U := U) (B := B) h.mem_or hs hU
    (fun β hβ hd => h.mem_exactForms rfl hβ hd) fun μ hμ hd => ?_
  have hks : ContMDiff (𝓡 1) I ∞ k := contMDiff_opens_iff.2 (by
    simp only [hk]
    exact h.contMDiff_circle)
  obtain ⟨c, hc⟩ := exists_sub_smul_mem_exactForms (hμ.pullback hk₀) (hα.pullback hks) hk'
  have h3 := (hα.const_smul c).restrictForm (inf_le_left : U ⊓ B ≤ U)
  have h4 : Manifold.extDeriv I (c • α) = 0 := by rw [Manifold.extDeriv_smul, hdα, smul_zero]
  refine ⟨c • α, hα.const_smul c, h4, hkd 1 (hμ.sub h3)
    (extDeriv_sub_restrictForm _ hμ hd (hα.const_smul c) h4) ?_⟩
  have h5 : pullback (𝓡 1) I k₀ (restrictForm (inf_le_left : U ⊓ B ≤ U) α) =
      pullback (𝓡 1) I k α := by
    rw [← pullback_inclusion, ← pullback_comp (mdifferentiable_inclusion _)
      (hk₀.mdifferentiable (by simp))]
    exact congrArg (pullback (𝓡 1) I · α) (funext fun a => Subtype.ext ((hkb a).trans (hk a).symm))
  rw [← h5] at hc
  exact hc

end IsHandle

end FurtherProofs.InstantonKnot
