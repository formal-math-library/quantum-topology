/-
Invariance of the boundary: half-spaces of a normed space and the intrinsic boundary.
-/
import Canon.Lemmas.Links2.Proofs.InvarianceOfDomain.Domain
import Canon.Lemmas.TopManifold.Boundary

/-!
# Invariance of the boundary

The proofs state invariance of the boundary for the half-spaces `{x | 0 ≤ ℓ x}` of the normed spaces
of dimension `n`, where `ℓ` is a nonzero linear form, with the boundary points `ℓ x = 0`, and for
maps that are given on the whole normed space.  The official property is about two spaces, whose
boundary is the intrinsic one.  No invariance theorem for maps is used here.

## Main results

* `Published2.Links.InvarianceOfDomain.boundary_halfSpace`: the boundary of a half-space.
* `Published2.Links.InvarianceOfDomain.hasInvarianceOfBoundary_halfSpace_iff`: the official property
  for two half-spaces, in the proofs' words.
* `Published2.Links.InvarianceOfDomain.halfSpaceInterior_iff`: `HalfSpaceInterior n` says that
  invariance of the boundary holds for the half-space of `ℝⁿ`.
-/

open Set TopologicalSpace Published2.InvarianceOfDomain

namespace Published2.Links.InvarianceOfDomain

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A nonzero linear form is the first coordinate for a suitable linear isomorphism with `ℝⁿ`. -/
theorem exists_continuousLinearEquiv_apply_zero {n : ℕ} [NeZero n] (hE : Module.finrank ℝ E = n)
    {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ x, L x 0 = ℓ x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  have hv : ℓ ((ℓ w)⁻¹ • w) = 1 := by simp [hw]
  set v := (ℓ w)⁻¹ • w
  have hk : Module.finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = m := by
    have h₁ := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
    have h₂ : LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨c • v, by simp [hv]⟩
    rw [h₂, finrank_top, Module.finrank_self, hE] at h₁
    omega
  let b := Module.finBasisOfFinrankEq ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) hk
  let B : Module.Basis (Fin (m + 1)) ℝ E := Module.Basis.mkFinCons v b
    (fun c x hx h => by
      have := congrArg ℓ h
      simpa [hv, show ℓ x = 0 from hx] using this)
    (fun z => ⟨-ℓ z, by simp [hv]⟩)
  let L := B.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
  refine ⟨L.toContinuousLinearEquiv, fun x => ?_⟩
  have hB : (LinearMap.proj 0).comp (B.equivFun : E →ₗ[ℝ] Fin (m + 1) → ℝ) = (ℓ : E →ₗ[ℝ] ℝ) := by
    refine B.ext fun i => ?_
    have hBi : B i = Fin.cons (α := fun _ => E) v ((↑) ∘ b) i :=
      congrFun (Module.Basis.coe_mkFinCons ..) i
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe,
      Module.Basis.equivFun_self, ContinuousLinearMap.coe_coe]
    rw [hBi]
    induction i using Fin.cases with
    | zero => simp [hv]
    | succ j => simp
  exact LinearMap.congr_fun hB x

/-- The half-space `0 ≤ ℓ x` of a normed space of dimension `n` is homeomorphic to the half-space of
`ℝⁿ`, and the value of `ℓ` is the first coordinate. -/
theorem exists_halfSpace_homeomorph {n : ℕ} [NeZero n] (hE : Module.finrank ℝ E = n)
    {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ e : {x : E // 0 ≤ ℓ x} ≃ₜ EuclideanHalfSpace n, ∀ x, (e x).1 0 = ℓ x := by
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_apply_zero hE hℓ
  exact ⟨L.toHomeomorph.subtype fun x => by simp [hL], fun x => hL x⟩

/-- The boundary of the half-space `0 ≤ ℓ x`, as a manifold of dimension `n`, is the hyperplane
`ℓ x = 0`. -/
theorem boundary_halfSpace {n : ℕ} [NeZero n] (hE : Module.finrank ℝ E = n) {ℓ : E →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) :
    TopManifold.boundary n {x : E // 0 ≤ ℓ x} = {x : {x : E // 0 ≤ ℓ x} | ℓ x = 0} := by
  obtain ⟨e, he⟩ := exists_halfSpace_homeomorph hE hℓ
  rw [← TopManifold.preimage_boundary e, TopManifold.boundary_halfSpace]
  ext x
  simp [he]

/-- Invariance of the boundary for two half-spaces of normed spaces of dimension `n`, in the words
of the proofs: a map `f` of the normed spaces that is continuous and injective on the part of an
open set `U` in the first half-space, and sends it to the second one, respects the inner points, and
the image is open in the half-space if `f` sends the hyperplane to the hyperplane. -/
theorem hasInvarianceOfBoundary_halfSpace_iff {n : ℕ} [NeZero n] (hE : Module.finrank ℝ E = n)
    (hF : Module.finrank ℝ F = n) {ℓ : E →L[ℝ] ℝ} {μ : F →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hμ : μ ≠ 0) :
    HasInvarianceOfBoundary n {x : E // 0 ≤ ℓ x} {y : F // 0 ≤ μ y} ↔
      ∀ (U : Set E) (f : E → F), IsOpen U → ContinuousOn f (U ∩ {x | 0 ≤ ℓ x}) →
        InjOn f (U ∩ {x | 0 ≤ ℓ x}) → MapsTo f (U ∩ {x | 0 ≤ ℓ x}) {y | 0 ≤ μ y} →
        (∀ x ∈ U, 0 < ℓ x → 0 < μ (f x)) ∧
        (MapsTo f (U ∩ {x | ℓ x = 0}) {y | μ y = 0} →
          ∃ V : Set F, IsOpen V ∧ f '' (U ∩ {x | 0 ≤ ℓ x}) = V ∩ {y | 0 ≤ μ y}) := by
  rw [HasInvarianceOfBoundary, boundary_halfSpace hE hℓ, boundary_halfSpace hF hμ]
  constructor
  · intro H U f hU hc hi hm
    let U' : Opens {x : E // 0 ≤ ℓ x} := ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val⟩
    let h : C(U', {y : F // 0 ≤ μ y}) := ⟨fun x => ⟨f x.1.1, hm ⟨x.2, x.1.2⟩⟩,
      (hc.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun x => ⟨x.2, x.1.2⟩).subtype_mk _⟩
    obtain ⟨h₁, h₂⟩ := H U' h fun x y e => Subtype.ext (Subtype.ext
      (hi ⟨x.2, x.1.2⟩ ⟨y.2, y.1.2⟩ (congrArg Subtype.val e)))
    refine ⟨fun x hx hp => ?_, fun h₃ => ?_⟩
    · exact (hm ⟨hx, hp.le⟩).lt_of_ne fun e => h₁ ⟨⟨x, hp.le⟩, hx⟩ hp.ne' e.symm
    · obtain ⟨V, hV, e⟩ := isOpen_induced_iff.1 (h₂ fun x hx => h₃ ⟨x.2, hx⟩)
      refine ⟨V, hV, ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(e.symm ▸ ⟨⟨⟨x, hx.2⟩, hx.1⟩, rfl⟩ :
          (⟨f x, hm hx⟩ : {y : F // 0 ≤ μ y}) ∈ Subtype.val ⁻¹' V), hm hx⟩
      · rintro ⟨hy, hy'⟩
        obtain ⟨x, hx⟩ : (⟨y, hy'⟩ : {y : F // 0 ≤ μ y}) ∈ range h := e ▸ hy
        exact ⟨x.1.1, ⟨x.2, x.1.2⟩, congrArg Subtype.val hx⟩
  · intro H U' h hi
    obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 U'.isOpen
    have hm : ∀ x : (U ∩ {x | 0 ≤ ℓ x} : Set E), (⟨x, x.2.2⟩ : {x : E // 0 ≤ ℓ x}) ∈ U' := fun x =>
      e.le x.2.1
    obtain ⟨f, hc, hf⟩ := exists_restrict_eq (U := U ∩ {x | 0 ≤ ℓ x})
      ⟨fun x => (h ⟨⟨x, x.2.2⟩, hm x⟩).1, continuous_subtype_val.comp (h.continuous.comp
        ((continuous_subtype_val.subtype_mk _).subtype_mk _))⟩
    have hf' : ∀ x : U', f x.1.1 = (h x).1 := fun x => hf ⟨x.1.1, e.ge x.2, x.1.2⟩
    obtain ⟨h₁, h₂⟩ := H U f hU hc
      (fun x hx y hy exy => by
        rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at exy
        exact congrArg (fun z : U' => z.1.1) (hi (Subtype.ext exy)))
      (fun x hx => by
        rw [hf ⟨x, hx⟩]
        exact (h _).2)
    refine ⟨fun x hx hx' => ?_, fun h₃ => ?_⟩
    · have := h₁ x.1.1 (e.ge x.2) (x.1.2.lt_of_ne fun e => hx e.symm)
      rw [hf'] at this
      exact this.ne' hx'
    · obtain ⟨V, hV, eV⟩ := h₂ fun x hx => by
        have := h₃ ⟨⟨x, hx.2.ge⟩, e.le hx.1⟩ hx.2
        rwa [mem_ofPred_eq, ← hf'] at this
      refine isOpen_induced_iff.2 ⟨V, hV, ?_⟩
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := eV.ge ⟨hy, y.2⟩
        exact ⟨⟨⟨x, hx.2⟩, hm ⟨x, hx⟩⟩, Subtype.ext ((hf' _).symm.trans hxy)⟩
      · rintro ⟨x, rfl⟩
        rw [mem_preimage, ← hf']
        exact (eV.le ⟨x.1.1, ⟨e.ge x.2, x.1.2⟩, rfl⟩).1

/-- Invariance of the boundary is a topological property of the two spaces. -/
theorem hasInvarianceOfBoundary_of_homeomorph {X Y X' Y' : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] {n : ℕ} [NeZero n]
    (e : X ≃ₜ X') (e' : Y ≃ₜ Y') (H : HasInvarianceOfBoundary n X Y) :
    HasInvarianceOfBoundary n X' Y' := fun U h hi => by
  have hX : ∀ x, e.symm x ∈ TopManifold.boundary n X ↔ x ∈ TopManifold.boundary n X' := fun x => by
    rw [← TopManifold.preimage_boundary e.symm, mem_preimage]
  have hY : ∀ y, e'.symm y ∈ TopManifold.boundary n Y ↔ y ∈ TopManifold.boundary n Y' := fun y => by
    rw [← TopManifold.preimage_boundary e'.symm, mem_preimage]
  have hU : IsOpen (e ⁻¹' U) := U.isOpen.preimage e.continuous
  obtain ⟨h₁, h₂⟩ := H ⟨e ⁻¹' U, hU⟩ ⟨fun x => e'.symm (h ⟨e x, x.2⟩), e'.symm.continuous.comp
    (h.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _))⟩
    fun x y hxy => Subtype.ext (e.injective (congrArg Subtype.val (hi (e'.symm.injective hxy))))
  have hs : ∀ x : U, ∃ y : e ⁻¹' (U : Set X'), e.symm x = y ∧ (⟨e y, y.2⟩ : U) = x := fun x =>
    ⟨⟨e.symm x, by simp⟩, rfl, Subtype.ext (by simp)⟩
  refine ⟨fun x hx => ?_, fun h₃ => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hs x
    have := h₁ y (by rwa [← hy, hX])
    rwa [ContinuousMap.coe_mk, hyx, hY] at this
  · have h₄ := h₂ fun y hy => (hY _).2 (h₃ _ ((hX _).1 (by simpa using hy)))
    have h' : range h = e'.symm ⁻¹' range fun x : e ⁻¹' (U : Set X') => e'.symm (h ⟨e x, x.2⟩) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨⟨e.symm x, by simp⟩, by simp⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨e x, x.2⟩, e'.symm.injective hx⟩
    rw [h']
    exact h₄.preimage e'.symm.continuous

/-- The proofs' statement of invariance of the boundary in dimension `n ≥ 1`, on the half-spaces of
the normed spaces of dimension `n`, says that the official property holds for the half-space of
`ℝⁿ`. -/
theorem halfSpaceInterior_iff {n : ℕ} [NeZero n] :
    _root_.InvarianceOfDomain.HalfSpaceInterior n ↔
      HasInvarianceOfBoundary n (EuclideanHalfSpace n) (EuclideanHalfSpace n) := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  constructor
  · intro H
    have h₀ : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ≠ 0 := fun h => by
      simpa using congrArg (fun ℓ => ℓ (EuclideanSpace.single 0 1)) h
    exact (hasInvarianceOfBoundary_halfSpace_iff hn hn h₀ h₀).2 fun U f =>
      H _ _ hn hn _ _ U f h₀ h₀
  · intro H E F _ _ _ _ _ _ hE hF ℓ μ U f hℓ hμ
    obtain ⟨e, -⟩ := exists_halfSpace_homeomorph hE hℓ
    obtain ⟨e', -⟩ := exists_halfSpace_homeomorph hF hμ
    exact (hasInvarianceOfBoundary_halfSpace_iff hE hF hℓ hμ).1
      (hasInvarianceOfBoundary_of_homeomorph e.symm e'.symm H) U f

/-- In dimension zero the proofs' statement of invariance of the boundary says nothing, since there
is no nonzero linear form; the official property is only defined for positive dimensions. -/
theorem halfSpaceInterior_zero : _root_.InvarianceOfDomain.HalfSpaceInterior 0 := by
  intro E F _ _ _ _ _ _ hE _ ℓ _ _ _ hℓ
  have : Subsingleton E := Module.finrank_zero_iff.1 hE
  exact absurd (Subsingleton.elim ℓ 0) hℓ

end Published2.Links.InvarianceOfDomain
