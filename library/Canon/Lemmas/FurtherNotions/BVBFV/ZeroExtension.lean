/-
Classes of a piece of a glued polarised manifold, extended by zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Identification
import Canon.Lemmas.Manifold.LocalCohomology.NormalRepresentative

/-!
# Extension by zero from a piece of a glued manifold

A relative class of a polarised manifold has a representative which vanishes near the part of the
boundary.  In a glued manifold such a form of one piece continues by zero over the other piece, so
extension by zero is defined on every class of `H(M₂, ∂₁M₂)` and of `H(M₁, ∂₂M₁)`.  It is the
adjoint of restriction, its image is the kernel of restriction to the other piece, and the image of
restriction is what is orthogonal on the seam.

## Main results

* `FurtherNotions.BVBFV.exists_extension_by_zeroA`, `exists_extension_by_zeroB`: every class of a piece
  has a representative which continues by zero.
* `FurtherNotions.BVBFV.exists_extensionA`, `exists_extensionB`: the linear map of classes.
* `FurtherNotions.BVBFV.exists_inl_eq_zero`, `exists_inr_eq_zero`: a class which restricts to zero on a
  piece has a representative which vanishes there.
* `FurtherNotions.BVBFV.exists_restriction_eq_iffA`, `exists_restriction_eq_iffB`: the classes of a
  piece which extend.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

/-- The adjoint of a linear map for two pairings, the first of them perfect on one side. -/
theorem exists_adjoint {A A' B B' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A']
    [Module ℝ A'] [AddCommGroup B] [Module ℝ B] [AddCommGroup B'] [Module ℝ B'] (r : B →ₗ[ℝ] B')
    (Q : B →ₗ[ℝ] A →ₗ[ℝ] ℝ) (Q' : B' →ₗ[ℝ] A' →ₗ[ℝ] ℝ) (hQ : Surjective Q.flip) :
    ∃ κ : A' →ₗ[ℝ] A, ∀ x b, Q b (κ x) = Q' (r b) x := by
  obtain ⟨s, hs⟩ := Q.flip.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hQ)
  exact ⟨s ∘ₗ r.dualMap ∘ₗ Q'.flip, fun x b =>
    LinearMap.congr_fun (LinearMap.congr_fun hs (r.dualMap (Q'.flip x))) b⟩

section Cut

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [CompactSpace M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'} {q : ℕ}

/-- **A form on the cut manifold which vanishes near the copies of the hypersurface** is the
pull-back of a smooth form. -/
theorem exists_pullback_eq_of_eventually_eq_zero
    (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) (he : IsClosed (range e))
    {θ' : (x : M') → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hθ' : IsSmoothForm (𝓡∂ (k + 1)) θ')
    (h0 : ∀ x ∈ range jp ∪ range jm, ∀ᶠ y in 𝓝 x, θ' y = 0) :
    ∃ θ : (y : M) → TangentSpace (𝓡∂ (k + 1)) y [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (k + 1)) θ ∧ pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π θ = θ' := by
  have hπ : Continuous π := h.2.2.2.2.2.1.1.continuous
  have hpre := h.2.2.2.2.2.2.1.2.2.1
  have hC : IsClosed {x | ∀ᶠ y in 𝓝 x, θ' y = 0}ᶜ :=
    isOpen_setOfPred_eventually_nhds.isClosed_compl
  obtain ⟨θ, hθ, hθπ, -⟩ := h.exists_pullback_eq (U := (π '' {x | ∀ᶠ y in 𝓝 x, θ' y = 0}ᶜ)ᶜ)
    (α := 0) he hθ' (hC.isCompact.image hπ).isClosed.isOpen_compl
    (by
      rintro y hy ⟨x, hx, rfl⟩
      exact hx (h0 x ((Set.ext_iff.1 hpre x).1 hy)))
    (fun y _ => isSmoothForm_zero.contDiffWithinAt y)
    (fun x hx => by
      rw [pullback_zero]
      by_contra hc
      exact hx ⟨x, fun hx' => hc hx'.self_of_nhds, rfl⟩)
  exact ⟨θ, hθ, hθπ⟩

end Cut

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- **A relative class has a representative which vanishes near the part of the boundary.** -/
theorem exists_class_eq_eventually_eq_zero (P : PolarisedManifold n) {s : Set P.N}
    (hs : IsClopen s) {q : ℕ}
    (y : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)) :
    ∃ y' : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q),
      P.dirichletClass ⟨s, hs.isOpen⟩ q y' =
        P.dirichletClass ⟨s, hs.isOpen⟩ q y ∧
      ∀ x ∈ P.incl '' s, ∀ᶠ z in 𝓝 x, y'.1.1 z = 0 := by
  obtain ⟨hRc, hR', hd, hb⟩ := isClosed_image_and_boundary_eq P.incl_spec.2.1 P.incl_spec.1 s hs
  have hRb : P.incl '' s ⊆ (𝓡∂ (n + 1)).boundary P.M := hb ▸ subset_union_left
  have hRo := eventually_mem_of_boundary_eq_union hR' hd hb
  have hy : y.1.1 ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' s)) univ q :=
    ⟨(mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).1 y.1.2,
      fun x _ => congrFun (P.extDeriv_eq_zero y) x⟩
  cases q with
  | zero => exact ⟨y, rfl, eventually_eq_zero_of_closed_zero hRc hRb hRo hy⟩
  | succ q =>
    obtain ⟨ν, hν, hν0, hνy⟩ := exists_extDeriv_eventually_eq hRc hRb hRo hy
    have hνm : ν ∈ smoothFormsOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' s)) univ q :=
      fun x _ => ⟨hν.contDiffWithinAt x, hν0 x⟩
    have hdm : Manifold.extDeriv (𝓡∂ (n + 1)) ν ∈
        relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (q + 1) :=
      (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 s).2
        fun x _ => ⟨hν.extDeriv.contDiffWithinAt x,
          isStableUnderExtDeriv_tangentialZero hRb hRo q univ isOpen_univ ν hνm x trivial⟩
    refine ⟨y - ⟨⟨_, hdm⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hν)⟩, ?_, fun x hx => ?_⟩
    · rw [map_sub, sub_eq_self]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨ν, (mem_relativeForms_iff P.smooth_incl
        P.incl_spec.2.1.subset P.incl_spec.2.2 s).2 hνm⟩, rfl⟩
    · filter_upwards [hνy x hx] with z hz
      exact sub_eq_zero.2 hz.symm

variable (G : BoundaryGluing P₁ P₂ P) {p q : ℕ}

/-- **Closed forms on the pieces which vanish near the seam** make a closed form on the glued
manifold. -/
theorem exists_glue_of_eventually_eq_zero {t : Set P.N} (ht : IsClopen t) {s₁ : Set P₁.N}
    {s₂ : Set P₂.N} (hs₁ : ∀ z w, G.outer w = Sum.inl z → w ∈ t → z ∈ s₁)
    (hs₂ : ∀ z w, G.outer w = Sum.inr z → w ∈ t → z ∈ s₂)
    (η : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₁.M (𝓡 n) P₁.incl s₁ q))
    (ζ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P₂.M (𝓡 n) P₂.incl s₂ q))
    (hη : ∀ s, ∀ᶠ z in 𝓝 (P₁.incl (G.seam₁ s)), η.1.1 z = 0)
    (hζ : ∀ s, ∀ᶠ z in 𝓝 (P₂.incl (G.seam₂ s)), ζ.1.1 z = 0) :
    ∃ θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q),
      η.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 ∧
      ζ.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 := by
  have hS : ∀ s, η.1.1 (P₁.incl (G.seam₁ s)) = 0 := fun s => (hη s).self_of_nhds
  have hS' : ∀ s, ζ.1.1 (P₂.incl (G.seam₂ s)) = 0 := fun s => (hζ s).self_of_nhds
  obtain ⟨θ', hθ', hl, hr, -⟩ := G.exists_sum_cocycle ht hs₁ hs₂ η ζ (funext fun s => by
    ext v
    rw [pullback_apply, pullback_apply, comp_apply, comp_apply, hS, hS']
    rfl)
  have hs : IsSmoothForm (𝓡∂ (n + 1)) θ' :=
    isSmoothForm_of_forall_contDiffWithinAt fun x => (hθ'.1 x trivial).1
  have h0 : ∀ x ∈ range (Sum.inl ∘ P₁.incl ∘ G.seam₁) ∪ range (Sum.inr ∘ P₂.incl ∘ G.seam₂),
      ∀ᶠ y in 𝓝 x, θ' y = 0 := by
    rintro x (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [comp_apply, nhds_inl, eventually_map]
      filter_upwards [hη s] with z hz
      ext v
      refine (pullback_inl_apply θ' z v).symm.trans ?_
      rw [hl, hz]
      rfl
    · rw [comp_apply, nhds_inr, eventually_map]
      filter_upwards [hζ s] with z hz
      ext v
      refine (pullback_inr_apply θ' z v).symm.trans ?_
      rw [hr, hz]
      rfl
  obtain ⟨θ, hθ, rfl⟩ := exists_pullback_eq_of_eventually_eq_zero G.isCutAlong
    (isCompact_range G.isCutAlong.2.1.1.continuous).isClosed hs h0
  rw [(G.pullback_fold_sum θ).1] at hl
  rw [(G.pullback_fold_sum θ).2] at hr
  refine ⟨⟨⟨θ, (mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 t).2
    fun y _ => ⟨hθ.contDiffWithinAt y, ?_⟩⟩, LinearMap.mem_ker.2
      (G.isCutAlong.pullback_injective (η' := 0) ?_)⟩, hl.symm, hr.symm⟩
  · obtain ⟨x, rfl⟩ := G.isCutAlong.2.2.2.2.2.1.2.2.1 y
    exact G.isCutAlong.mem_tangentialZero_of_pullback
      ((image_subset_range _ _).trans P.incl_spec.2.1.subset) (hθ'.1 x trivial).2
  · refine (extDeriv_pullback hθ G.contMDiff_fold).symm.trans ?_
    rw [pullback_zero]
    exact funext fun x => hθ'.2 x trivial

/-- **Extension by zero over the first piece.**  Every class of `H(M₂, ∂₁M₂)` has a representative
which, continued by zero, is a closed form of `M` relative to `∂₁M`. -/
theorem exists_extension_by_zeroA (y : P₂.closedA p) :
    ∃ (θ : P.closedA p) (y' : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 = 0 ∧
      y'.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 ∧
      P₂.classA p y' = P₂.classA p y := by
  obtain ⟨y', hy', h0⟩ := exists_class_eq_eventually_eq_zero P₂ P₂.isClopen_aPart y
  obtain ⟨θ, hθ₁, hθ₂⟩ := exists_glue_of_eventually_eq_zero G P.isClopen_aPart
    G.mem_aPart_of_outer.1 G.mem_aPart_of_outer.2 0 y' (fun s => Eventually.of_forall fun _ => rfl)
    fun s => h0 _ (mem_image_of_mem _ (G.seam₂_spec.2.2.2.2 (mem_range_self s)))
  exact ⟨θ, y', hθ₁.symm, hθ₂, hy'⟩

/-- **Extension by zero over the second piece.**  Every class of `H(M₁, ∂₂M₁)` has a representative
which, continued by zero, is a closed form of `M` relative to `∂₂M`. -/
theorem exists_extension_by_zeroB (y : P₁.closedB q) :
    ∃ (θ : P.closedB q) (y' : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 = 0 ∧
      y'.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 ∧
      P₁.classB q y' = P₁.classB q y := by
  have hs₁ : ∀ z w, G.outer w = Sum.inl z → w ∈ P.bPart → z ∈ P₁.bPart := fun z w hw hwb hz =>
    hwb (by rw [G.outer_spec.2.2.2.2, mem_preimage, hw]; exact Or.inl (mem_image_of_mem _ hz))
  have hs₂ : ∀ z w, G.outer w = Sum.inr z → w ∈ P.bPart → z ∈ P₂.bPart := fun z w hw hwb hz =>
    hwb (by rw [G.outer_spec.2.2.2.2, mem_preimage, hw]; exact Or.inr (mem_image_of_mem _ hz))
  obtain ⟨y', hy', h0⟩ :=
    exists_class_eq_eventually_eq_zero P₁ (s := P₁.bPart) P₁.isClopen_aPart.compl y
  obtain ⟨θ, hθ₁, hθ₂⟩ := exists_glue_of_eventually_eq_zero G P.isClopen_aPart.compl hs₁ hs₂ y' 0
    (fun s => h0 _ (mem_image_of_mem _ (G.seam₁_spec.2.2.2.2 (mem_range_self s))))
    fun s => Eventually.of_forall fun _ => rfl
  exact ⟨θ, y', hθ₂.symm, hθ₁, hy'⟩

/-- The integral against a form which vanishes on the first piece is one over the second. -/
theorem wedgeIntegral_eq_of_inl_eq_zero (β : P.closedB q) {θ : P.closedA p}
    (hθ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 = 0) :
    P.wedgeIntegral β.1.1 θ.1.1 =
      P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1) := by
  rw [G.wedgeIntegral_eq_add β.1.2.1 θ.1.2.1, P₁.wedgeIntegral_eq_zero_right _ hθ, zero_add]

/-- The integral against a form which vanishes on the second piece is one over the first. -/
theorem wedgeIntegral_eq_of_inr_eq_zero {θ : P.closedB q} (α : P.closedA p)
    (hθ : pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 = 0) :
    P.wedgeIntegral θ.1.1 α.1.1 =
      P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1)
        (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) := by
  rw [G.wedgeIntegral_eq_add θ.1.2.1 α.1.2.1, P₂.wedgeIntegral_eq_zero_left _ hθ, add_zero]

/-- **Extension by zero of classes** from `H(M₂, ∂₁M₂)` to `H(M, ∂₁M)` is a linear map, the adjoint
of restriction. -/
theorem exists_extensionA {r : P.cohomologyB q →ₗ[ℝ] P₂.cohomologyB q}
    (hr : ∀ (β : P.closedB q) (β₂ : P₂.closedB q),
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
      r (P.classB q β) = P₂.classB q β₂) (hpq : q + p = n + 1) :
    ∃ κ : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p,
      (∀ (θ : P.closedA p) (y : P₂.closedA p),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 = 0 →
        y.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 →
        κ (P₂.classA p y) = P.classA p θ) ∧
      ∀ x b, classPairing P p q b (κ x) = classPairing P₂ p q (r b) x := by
  obtain ⟨κ, hκ⟩ := exists_adjoint r (classPairing P p q) (classPairing P₂ p q)
    (surjective_classPairing_flip P hpq)
  refine ⟨κ, fun θ y hθ hy => ?_, hκ⟩
  refine sub_eq_zero.1 (eq_zero_of_classPairing_left P hpq _ fun b => ?_)
  obtain ⟨β, rfl⟩ := classB_surjective P _ b
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionB q
  refine (map_sub _ _ _).trans (sub_eq_zero.2 ((hκ _ _).trans ?_))
  rw [hr β (res β) (hres β), classPairing_apply, classPairing_apply,
    wedgeIntegral_eq_of_inl_eq_zero G β hθ, hres, hy]

/-- **Exactness at the glued manifold.**  A class of `H(M, ∂₁M)` which restricts to zero on the
first piece has a representative which vanishes there. -/
theorem exists_inl_eq_zero {α : P.closedA p} {α₁ : P₁.closedA p}
    (hα : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1)
    (h0 : P₁.classA p α₁ = 0) :
    ∃ θ : P.closedA p, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 = 0 ∧
      P.classA p θ = P.classA p α := by
  by_cases hp : p ≤ n + 1
  swap
  · refine ⟨0, pullback_zero _, ?_⟩
    rw [P.cohomologyA_eq_zero (by omega) (P.classA p α), map_zero]
  obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionB (n + 1 - p)
  obtain ⟨κ, hκθ, hκ⟩ := exists_extensionA G (p := p) (r := r) (fun β β₂ hβ => by
    rw [hr, Subtype.ext (Subtype.ext (hβ.trans (hres β).symm))]) (by omega)
  suffices h : P.classA p α ∈ LinearMap.range κ by
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, rfl⟩ := classA_surjective P₂ p x
    obtain ⟨θ, y', hθ, hy', hy⟩ := exists_extension_by_zeroA G y
    exact ⟨θ, hθ, by rw [← hx, ← hy, hκθ θ y' hθ hy']⟩
  by_contra hc
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  obtain ⟨b, rfl⟩ := surjective_classPairing P (p := p) (q := n + 1 - p) (by omega) f
  obtain ⟨β, rfl⟩ := classB_surjective P _ b
  have hβ : P₂.classB _ (res β) = 0 :=
    eq_zero_of_classPairing_right P₂ (p := p) (by omega) _ fun x => by
      rw [← hr, ← hκ]
      exact (Submodule.mem_bot ℝ).1 (hf0 ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self κ x))
  refine hf ((classPairing_apply P β α).trans
    (G.wedgeIntegral_eq_zero_of_exact (by omega) β α ?_ ?_))
  · rw [← hres]
    exact (Submodule.Quotient.mk_eq_zero _ (x := res β)).1 hβ
  · rw [← hα]
    exact (Submodule.Quotient.mk_eq_zero _ (x := α₁)).1 h0

/-- **Extension by zero of classes** from `H(M₁, ∂₂M₁)` to `H(M, ∂₂M)` is a linear map, the adjoint
of restriction. -/
theorem exists_extensionB {r : P.cohomologyA p →ₗ[ℝ] P₁.cohomologyA p}
    (hr : ∀ (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
      r (P.classA p α) = P₁.classA p α₁) (hpq : q + p = n + 1) :
    ∃ κ : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q,
      (∀ (θ : P.closedB q) (y : P₁.closedB q),
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 = 0 →
        y.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) θ.1.1 →
        κ (P₁.classB q y) = P.classB q θ) ∧
      ∀ y a, classPairing P p q (κ y) a = classPairing P₁ p q y (r a) := by
  obtain ⟨κ, hκ⟩ := exists_adjoint r (classPairing P p q).flip (classPairing P₁ p q).flip
    (surjective_classPairing P hpq)
  refine ⟨κ, fun θ y hθ hy => ?_, hκ⟩
  refine sub_eq_zero.1 (eq_zero_of_classPairing_right P hpq _ fun a => ?_)
  obtain ⟨α, rfl⟩ := classA_surjective P _ a
  obtain ⟨res, -, hres, -⟩ := G.exists_restrictionA p
  refine (LinearMap.map_sub₂ _ _ _ _).trans (sub_eq_zero.2 ((hκ _ _).trans ?_))
  rw [hr α (res α) (hres α), LinearMap.flip_apply, classPairing_apply, classPairing_apply,
    wedgeIntegral_eq_of_inr_eq_zero G α hθ, hres, hy]

/-- **Exactness at the glued manifold.**  A class of `H(M, ∂₂M)` which restricts to zero on the
second piece has a representative which vanishes there. -/
theorem exists_inr_eq_zero {β : P.closedB q} {β₂ : P₂.closedB q}
    (hβ : β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1)
    (h0 : P₂.classB q β₂ = 0) :
    ∃ θ : P.closedB q, pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) θ.1.1 = 0 ∧
      P.classB q θ = P.classB q β := by
  by_cases hq : q ≤ n + 1
  swap
  · refine ⟨0, pullback_zero _, ?_⟩
    rw [P.cohomologyB_eq_zero (by omega) (P.classB q β), map_zero]
  obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionA (n + 1 - q)
  obtain ⟨κ, hκθ, hκ⟩ := exists_extensionB G (q := q) (r := r) (fun α α₁ hα => by
    rw [hr, Subtype.ext (Subtype.ext (hα.trans (hres α).symm))]) (by omega)
  suffices h : P.classB q β ∈ LinearMap.range κ by
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, rfl⟩ := classB_surjective P₁ q x
    obtain ⟨θ, y', hθ, hy', hy⟩ := exists_extension_by_zeroB G y
    exact ⟨θ, hθ, by rw [← hx, ← hy, hκθ θ y' hθ hy']⟩
  by_contra hc
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  obtain ⟨a, rfl⟩ := surjective_classPairing_flip P (p := n + 1 - q) (q := q) (by omega) f
  obtain ⟨α, rfl⟩ := classA_surjective P _ a
  have hα : P₁.classA _ (res α) = 0 :=
    eq_zero_of_classPairing_left P₁ (q := q) (by omega) _ fun y => by
      rw [← hr, ← hκ]
      exact (Submodule.mem_bot ℝ).1 (hf0 ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self κ y))
  refine hf ((classPairing_apply P β α).trans
    (G.wedgeIntegral_eq_zero_of_exact (by omega) β α ?_ ?_))
  · rw [← hβ]
    exact (Submodule.Quotient.mk_eq_zero _ (x := β₂)).1 h0
  · rw [← hres]
    exact (Submodule.Quotient.mk_eq_zero _ (x := res α)).1 hα

/-- **The classes which extend.**  A class of `H(M₁, ∂₁M₁)` is the restriction of one of
`H(M, ∂₁M)` exactly when it is orthogonal on the seam to the classes of `H(M₂, ∂₂M₂)`. -/
theorem exists_restriction_eq_iffA (x : P₁.closedA p) :
    (∃ (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 ∧
      P₁.classA p α₁ = P₁.classA p x) ↔
    ∀ l, l + p = n → ∀ β₂ : P₂.closedB l, integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) β₂.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) x.1.1)) = 0 := by
  obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionA p
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨α, α₁, hα, hx⟩ l hl β₂
    obtain ⟨Q, hQ⟩ := G.exists_seamPairing p l
    rw [← hQ, ← hx, hQ, hα, G.pullback_seam₁]
    exact G.seam_eq_zero_of_restriction₁ hl β₂ α
  · suffices hx : P₁.classA p x ∈ LinearMap.range r by
      obtain ⟨a, ha⟩ := hx
      obtain ⟨α, rfl⟩ := classA_surjective P p a
      exact ⟨α, res α, hres α, (hr α).symm.trans ha⟩
    by_cases hp : p ≤ n + 1
    · by_contra hc
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
      obtain ⟨b, rfl⟩ := surjective_classPairing P₁ (p := p) (q := n + 1 - p) (by omega) f
      obtain ⟨β, rfl⟩ := classB_surjective P₁ _ b
      refine hf ((classPairing_apply P₁ β x).trans (G.orthogonal_of_seam₁ β x (by omega)
        (fun α => ?_) h))
      have h0 := (Submodule.mem_bot ℝ).1 (hf0 ▸ Submodule.mem_map_of_mem (f := classPairing P₁ p
        (n + 1 - p) (P₁.classB _ β)) (LinearMap.mem_range_self r (P.classA p α)))
      rwa [hr, classPairing_apply, hres] at h0
    · rw [P₁.cohomologyA_eq_zero (by omega) (P₁.classA p x)]
      exact Submodule.zero_mem _

/-- **The classes which extend.**  A class of `H(M₂, ∂₂M₂)` is the restriction of one of
`H(M, ∂₂M)` exactly when it is orthogonal on the seam to the classes of `H(M₁, ∂₁M₁)`. -/
theorem exists_restriction_eq_iffB (y : P₂.closedB q) :
    (∃ (β : P.closedB q) (β₂ : P₂.closedB q),
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 ∧
      P₂.classB q β₂ = P₂.classB q y) ↔
    ∀ l, q + l = n → ∀ α₁ : P₁.closedA l, integral (𝓡 n) G.seamOrientation
      (wedgeForms (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₂.incl ∘ G.seam₂) y.1.1)
        (pullback (𝓡 n) (𝓡∂ (n + 1)) (P₁.incl ∘ G.seam₁) α₁.1.1)) = 0 := by
  obtain ⟨res, r, hres, hr⟩ := G.exists_restrictionB q
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨β, β₂, hβ, hy⟩ l hl α₁
    obtain ⟨Q, hQ⟩ := G.exists_seamPairing l q
    rw [← hQ, ← hy, hQ, hβ, G.pullback_seam₂]
    exact G.seam_eq_zero_of_restriction₂ hl β α₁
  · suffices hy : P₂.classB q y ∈ LinearMap.range r by
      obtain ⟨b, hb⟩ := hy
      obtain ⟨β, rfl⟩ := classB_surjective P q b
      exact ⟨β, res β, hres β, (hr β).symm.trans hb⟩
    by_cases hq : q ≤ n + 1
    · by_contra hc
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
      obtain ⟨a, rfl⟩ := surjective_classPairing_flip P₂ (p := n + 1 - q) (q := q) (by omega) f
      obtain ⟨α, rfl⟩ := classA_surjective P₂ _ a
      refine hf ((classPairing_apply P₂ y α).trans (G.orthogonal_of_seam₂ y α (by omega)
        (fun β => ?_) h))
      have h0 := (Submodule.mem_bot ℝ).1 (hf0 ▸ Submodule.mem_map_of_mem (f := (classPairing P₂
        (n + 1 - q) q).flip (P₂.classA _ α)) (LinearMap.mem_range_self r (P.classB q β)))
      rwa [hr, LinearMap.flip_apply, classPairing_apply, hres] at h0
    · rw [P₂.cohomologyB_eq_zero (by omega) (P₂.classB q y)]
      exact Submodule.zero_mem _

end FurtherNotions.BVBFV
