import Canon.Lemmas.Khovanov.ReidemeisterIIAssembly
import Canon.Lemmas.Homology.MatrixCancellation

/-!
# Splitting a differential module along a cancellation

Let `C` be a module with an endomorphism `d`, `d ∘ d = 0`, cut into three parts `U`, `V`, `W` by
complementary projections `pU`, `pV` and `1 - pU - pV`, and let `ψ` be an inverse of the block of
`d` from `U` to `V`: a map from `V` to `U` with `pV ∘ d ∘ ψ = pV` and `ψ ∘ d ∘ pU = pU`.  Gaussian
elimination then cancels `U` against `V`.  This file makes the cancellation explicit as a
splitting of `C` into subcomplexes, in the form in which Lee treats the third Reidemeister move:

* `X₁ = {w - ψ (d w) | w ∈ W}` is stable under `d`;
* for a projection `p₁` onto a part of `U`, the submodule `cone d p₁` of the `z + d y` with `z`,
  `y` in that part is stable under `d` and acyclic;
* when `U` is the sum of two parts with projections `p₁`, `p₂`, the module `C` is the internal
  direct sum of `X₁`, `cone d p₁` and `cone d p₂`;
* all of this is compatible with a grading for which `d` has degree one and `ψ` degree minus
  one;
* two such structures whose third parts are identified, compatibly with the differentials that
  `d` induces on them, have isomorphic `X₁`.
-/

namespace MatchingSplitting

universe u

variable {R : Type u} [CommRing R] {C : Type*} [AddCommGroup C] [Module R C]

section Defs

variable (d pU pV ψ : C →ₗ[R] C)

/-- The hypotheses of a cancellation: `d` squares to zero, `pU` and `pV` are orthogonal
projections, and `ψ`, a map from the part `V` to the part `U`, is inverse to the block of `d`
from `U` to `V`. -/
structure IsCancellation : Prop where
  /-- `d ∘ d = 0` -/
  sq : ∀ x, d (d x) = 0
  /-- `pU` is idempotent -/
  idemU : ∀ x, pU (pU x) = pU x
  /-- `pV` is idempotent -/
  idemV : ∀ x, pV (pV x) = pV x
  /-- the two projections are orthogonal -/
  pU_pV : ∀ x, pU (pV x) = 0
  /-- the two projections are orthogonal -/
  pV_pU : ∀ x, pV (pU x) = 0
  /-- `ψ` takes values in the part `U` -/
  ψ_mem : ∀ x, pU (ψ x) = ψ x
  /-- `ψ` only sees the component in the part `V` -/
  ψ_pV : ∀ x, ψ (pV x) = ψ x
  /-- `ψ` is a right inverse of the block of `d` from `U` to `V` -/
  d_ψ : ∀ x, pV (d (ψ x)) = pV x
  /-- `ψ` is a left inverse of the block of `d` from `U` to `V` -/
  ψ_d : ∀ x, ψ (d (pU x)) = pU x

/-- The projection onto the third part `W`. -/
def pW : C →ₗ[R] C := LinearMap.id - pU - pV

/-- The map `x ↦ w - ψ (d w)`, where `w` is the component of `x` in the third part. -/
def incl : C →ₗ[R] C := (LinearMap.id - ψ ∘ₗ d) ∘ₗ pW pU pV

/-- The submodule of the `w - ψ (d w)` with `w` in the third part. -/
def X₁ : Submodule R C := LinearMap.range (incl d pU pV ψ)

/-- The submodule of the `z + d y` with `z`, `y` in the image of the projection `p`. -/
def cone (p : C →ₗ[R] C) : Submodule R C := LinearMap.range p ⊔ (LinearMap.range p).map d

/-- The projection onto `X₁` along the part `U` and its image under `d`. -/
def proj₁ : C →ₗ[R] C := incl d pU pV ψ ∘ₗ (LinearMap.id - d ∘ₗ ψ)

/-- The component in the part `U` of the decomposition of an element: for
`c₁ = c - d (ψ c)`, the element `pU c₁ + ψ (d (pW c₁))`. -/
def compU : C →ₗ[R] C := (pU + ψ ∘ₗ d ∘ₗ pW pU pV) ∘ₗ (LinearMap.id - d ∘ₗ ψ)

/-- The projection onto `cone d p` for a projection `p` onto a part of `U`. -/
def projCone (p : C →ₗ[R] C) : C →ₗ[R] C := p ∘ₗ compU d pU pV ψ + d ∘ₗ p ∘ₗ ψ

end Defs

section Basic

variable {d pU pV ψ : C →ₗ[R] C}

theorem pW_apply (x : C) : pW pU pV x = x - pU x - pV x := rfl

theorem incl_apply (x : C) : incl d pU pV ψ x = pW pU pV x - ψ (d (pW pU pV x)) := rfl

theorem mem_cone {p : C →ₗ[R] C} {x : C} : x ∈ cone d p ↔ ∃ z y, x = p z + d (p y) := by
  constructor
  · intro hx
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨z, y, rfl⟩
  · rintro ⟨z, y, rfl⟩
    exact Submodule.add_mem_sup ⟨z, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩

theorem IsCancellation.pU_pW (h : IsCancellation d pU pV ψ) (x : C) : pU (pW pU pV x) = 0 := by
  rw [pW_apply, map_sub, map_sub, h.idemU, h.pU_pV, sub_self, sub_zero]

theorem IsCancellation.pV_pW (h : IsCancellation d pU pV ψ) (x : C) : pV (pW pU pV x) = 0 := by
  rw [pW_apply, map_sub, map_sub, h.idemV, h.pV_pU, sub_zero, sub_self]

theorem IsCancellation.pW_pU (h : IsCancellation d pU pV ψ) (x : C) : pW pU pV (pU x) = 0 := by
  rw [pW_apply, h.idemU, h.pV_pU, sub_self, sub_zero]

theorem IsCancellation.pW_pW (h : IsCancellation d pU pV ψ) (x : C) :
    pW pU pV (pW pU pV x) = pW pU pV x := by
  rw [pW_apply (pW pU pV x), h.pU_pW, h.pV_pW, sub_zero, sub_zero]

theorem IsCancellation.pV_ψ (h : IsCancellation d pU pV ψ) (x : C) : pV (ψ x) = 0 := by
  rw [← h.ψ_mem, h.pV_pU]

theorem IsCancellation.pW_ψ (h : IsCancellation d pU pV ψ) (x : C) : pW pU pV (ψ x) = 0 := by
  rw [← h.ψ_mem, h.pW_pU]

theorem IsCancellation.ψ_pU (h : IsCancellation d pU pV ψ) (x : C) : ψ (pU x) = 0 := by
  rw [← h.ψ_pV, h.pV_pU, map_zero]

theorem IsCancellation.pW_incl (h : IsCancellation d pU pV ψ) (x : C) :
    pW pU pV (incl d pU pV ψ x) = pW pU pV x := by
  rw [incl_apply, map_sub, h.pW_pW, h.pW_ψ, sub_zero]

theorem IsCancellation.pV_incl (h : IsCancellation d pU pV ψ) (x : C) :
    pV (incl d pU pV ψ x) = 0 := by
  rw [incl_apply, map_sub, h.pV_pW, h.pV_ψ, sub_zero]

theorem IsCancellation.ψ_incl (h : IsCancellation d pU pV ψ) (x : C) :
    ψ (incl d pU pV ψ x) = 0 := by
  rw [← h.ψ_pV, h.pV_incl, map_zero]

theorem IsCancellation.incl_pW (x : C) (h : IsCancellation d pU pV ψ) :
    incl d pU pV ψ (pW pU pV x) = incl d pU pV ψ x := by
  rw [incl_apply, h.pW_pW, incl_apply]

/-- The differential of an element of `X₁` has no component in the part `V`. -/
theorem IsCancellation.pV_d_incl (h : IsCancellation d pU pV ψ) (x : C) :
    pV (d (incl d pU pV ψ x)) = 0 := by
  rw [incl_apply, map_sub, map_sub, h.d_ψ, sub_self]

/-- An element without component in the part `V` whose differential vanishes is the image under
`incl` of its component in the third part. -/
theorem IsCancellation.eq_incl_of_d_eq_zero (h : IsCancellation d pU pV ψ) {y : C}
    (hV : pV y = 0) (hd : d y = 0) : y = incl d pU pV ψ y := by
  have h1 : y = pU y + pW pU pV y := by rw [pW_apply, hV]; abel
  have h2 : ψ (d (pU y)) + ψ (d (pW pU pV y)) = 0 := by
    rw [← map_add, ← map_add, ← h1, hd, map_zero]
  rw [h.ψ_d] at h2
  rw [incl_apply]
  nth_rewrite 1 [h1]
  rw [eq_neg_of_add_eq_zero_left h2]
  abel

/-- The differential of `incl x` is `incl` of itself: the reduced complex is a subcomplex. -/
theorem IsCancellation.d_incl (h : IsCancellation d pU pV ψ) (x : C) :
    d (incl d pU pV ψ x) = incl d pU pV ψ (d (incl d pU pV ψ x)) :=
  h.eq_incl_of_d_eq_zero (h.pV_d_incl x) (h.sq _)

theorem IsCancellation.d_mem_X₁ (h : IsCancellation d pU pV ψ) {x : C}
    (hx : x ∈ X₁ d pU pV ψ) : d x ∈ X₁ d pU pV ψ := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (h.d_incl y).symm⟩

theorem IsCancellation.d_mem_cone (h : IsCancellation d pU pV ψ) {p : C →ₗ[R] C} {x : C}
    (hx : x ∈ cone d p) : d x ∈ cone d p := by
  obtain ⟨z, y, rfl⟩ := mem_cone.1 hx
  rw [map_add, h.sq, add_zero]
  exact mem_cone.2 ⟨0, z, by rw [map_zero, zero_add]⟩

end Basic

section Parts

variable {d pU pV ψ p₁ p₂ : C →ₗ[R] C}

/-- The part `U` is cut into two parts by the projections `p₁` and `p₂`. -/
structure IsTwoParts (pU p₁ p₂ : C →ₗ[R] C) : Prop where
  /-- the two projections add up to `pU` -/
  sum : ∀ x, p₁ x + p₂ x = pU x
  /-- `p₁` is idempotent -/
  idem₁ : ∀ x, p₁ (p₁ x) = p₁ x
  /-- `p₂` is idempotent -/
  idem₂ : ∀ x, p₂ (p₂ x) = p₂ x
  /-- the two projections are orthogonal -/
  p₁_p₂ : ∀ x, p₁ (p₂ x) = 0
  /-- the two projections are orthogonal -/
  p₂_p₁ : ∀ x, p₂ (p₁ x) = 0

theorem IsTwoParts.pU_p₁ (hp : IsTwoParts pU p₁ p₂) (x : C) : pU (p₁ x) = p₁ x := by
  rw [← hp.sum, hp.idem₁, hp.p₂_p₁, add_zero]

theorem IsTwoParts.pU_p₂ (hp : IsTwoParts pU p₁ p₂) (x : C) : pU (p₂ x) = p₂ x := by
  rw [← hp.sum, hp.idem₂, hp.p₁_p₂, zero_add]

theorem IsTwoParts.symm (hp : IsTwoParts pU p₁ p₂) : IsTwoParts pU p₂ p₁ :=
  ⟨fun x => by rw [add_comm, hp.sum], hp.idem₂, hp.idem₁, hp.p₂_p₁, hp.p₁_p₂⟩

/-- On `cone d p₁`, the map `ψ` reads off the element whose differential is taken. -/
theorem IsCancellation.ψ_cone (h : IsCancellation d pU pV ψ) (hp : IsTwoParts pU p₁ p₂)
    (z y : C) : ψ (p₁ z + d (p₁ y)) = p₁ y := by
  rw [map_add, ← hp.pU_p₁ z, h.ψ_pU, zero_add, ← hp.pU_p₁ y, h.ψ_d]

/-- A cycle of `cone d p₁` is the differential of an element of the image of `p₁`. -/
theorem IsCancellation.acyclic_cone (h : IsCancellation d pU pV ψ) (hp : IsTwoParts pU p₁ p₂)
    {x : C} (hx : x ∈ cone d p₁) (hdx : d x = 0) :
    d (ψ x) = x ∧ ψ x ∈ LinearMap.range p₁ := by
  obtain ⟨z, y, rfl⟩ := mem_cone.1 hx
  rw [h.ψ_cone hp]
  rw [map_add, h.sq, add_zero] at hdx
  have hz : p₁ z = 0 := by
    rw [← hp.pU_p₁ z, ← h.ψ_d, hp.pU_p₁, hdx, map_zero]
  exact ⟨by rw [hz, zero_add], ⟨y, rfl⟩⟩

theorem proj₁_mem (c : C) : proj₁ d pU pV ψ c ∈ X₁ d pU pV ψ := ⟨_, rfl⟩

theorem IsCancellation.pU_compU (h : IsCancellation d pU pV ψ) (c : C) :
    pU (compU d pU pV ψ c) = compU d pU pV ψ c := by
  simp only [compU, LinearMap.comp_apply, LinearMap.add_apply, map_add, h.idemU, h.ψ_mem]

theorem projCone_mem (p : C →ₗ[R] C) (c : C) : projCone d pU pV ψ p c ∈ cone d p :=
  mem_cone.2 ⟨_, _, rfl⟩

/-- Every element is the sum of its three projections. -/
theorem IsCancellation.proj_add (h : IsCancellation d pU pV ψ) (hp : IsTwoParts pU p₁ p₂)
    (c : C) : proj₁ d pU pV ψ c + projCone d pU pV ψ p₁ c + projCone d pU pV ψ p₂ c = c := by
  have h1 : pV (c - d (ψ c)) = 0 := by rw [map_sub, h.d_ψ, sub_self]
  have h2 : p₁ (compU d pU pV ψ c) + p₂ (compU d pU pV ψ c) = compU d pU pV ψ c := by
    rw [hp.sum, h.pU_compU]
  have h3 : p₁ (ψ c) + p₂ (ψ c) = ψ c := by rw [hp.sum, h.ψ_mem]
  have h4 : proj₁ d pU pV ψ c + compU d pU pV ψ c = c - d (ψ c) := by
    simp only [proj₁, compU, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.id_apply, incl_apply]
    have h5 := pW_apply (pU := pU) (pV := pV) (c - d (ψ c))
    rw [h1, sub_zero] at h5
    rw [h5]
    abel
  simp only [projCone, LinearMap.add_apply, LinearMap.comp_apply]
  calc proj₁ d pU pV ψ c + (p₁ (compU d pU pV ψ c) + d (p₁ (ψ c))) +
        (p₂ (compU d pU pV ψ c) + d (p₂ (ψ c)))
      = proj₁ d pU pV ψ c + (p₁ (compU d pU pV ψ c) + p₂ (compU d pU pV ψ c)) +
        d (p₁ (ψ c) + p₂ (ψ c)) := by rw [map_add]; abel
    _ = c := by rw [h2, h3, add_assoc, ← add_assoc (proj₁ d pU pV ψ c), h4]; abel

theorem IsCancellation.exists_decomposition (h : IsCancellation d pU pV ψ)
    (hp : IsTwoParts pU p₁ p₂) (c : C) :
    ∃ x₁ ∈ X₁ d pU pV ψ, ∃ x₂ ∈ cone d p₁, ∃ x₃ ∈ cone d p₂, c = x₁ + x₂ + x₃ :=
  ⟨_, proj₁_mem c, _, projCone_mem p₁ c, _, projCone_mem p₂ c, (h.proj_add hp c).symm⟩

theorem IsCancellation.decomposition_unique (h : IsCancellation d pU pV ψ)
    (hp : IsTwoParts pU p₁ p₂) {x₁ x₂ x₃ : C} (h₁ : x₁ ∈ X₁ d pU pV ψ) (h₂ : x₂ ∈ cone d p₁)
    (h₃ : x₃ ∈ cone d p₂) (hsum : x₁ + x₂ + x₃ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨z, y, rfl⟩ := mem_cone.1 h₂
  obtain ⟨z', y', rfl⟩ := mem_cone.1 h₃
  have e1 := congrArg ψ hsum
  rw [map_add, map_add, h.ψ_incl, h.ψ_cone hp, h.ψ_cone hp.symm, zero_add, map_zero] at e1
  have hy : p₁ y = 0 := by
    have := congrArg p₁ e1
    rwa [map_add, hp.idem₁, hp.p₁_p₂, add_zero, map_zero] at this
  have hy' : p₂ y' = 0 := by rwa [hy, zero_add] at e1
  rw [hy, hy', map_zero, add_zero, add_zero] at hsum ⊢
  have e2 := congrArg (pW pU pV) hsum
  rw [map_add, map_add, h.pW_incl, ← hp.pU_p₁ z, ← hp.pU_p₂ z', h.pW_pU, h.pW_pU, add_zero,
    add_zero, map_zero] at e2
  have hx : incl d pU pV ψ x = 0 := by rw [incl_apply, e2, map_zero, map_zero, sub_zero]
  rw [hx, zero_add] at hsum
  have hz : p₁ z = 0 := by
    have := congrArg p₁ hsum
    rwa [map_add, hp.idem₁, hp.p₁_p₂, add_zero, map_zero] at this
  have hz' : p₂ z' = 0 := by rwa [hz, zero_add] at hsum
  exact ⟨hx, hz, hz'⟩

end Parts

section Splitting

variable {d pU pV ψ p₁ p₂ : C →ₗ[R] C}

/-- The module is the internal direct sum of `X₁` and the two cones. -/
theorem IsCancellation.isInternal (h : IsCancellation d pU pV ψ) (hp : IsTwoParts pU p₁ p₂) :
    DirectSum.IsInternal ![X₁ d pU pV ψ, cone d p₁, cone d p₂] :=
  ReidemeisterII.isInternal_of_three _ _ _ (fun x => h.exists_decomposition hp x)
    (fun _ h₁ _ h₂ _ h₃ hsum => h.decomposition_unique hp h₁ h₂ h₃ hsum)

/-- The first projection fixes the elements of `X₁`. -/
theorem IsCancellation.proj₁_eq_self (h : IsCancellation d pU pV ψ) (hp : IsTwoParts pU p₁ p₂)
    {x : C} (hx : x ∈ X₁ d pU pV ψ) : proj₁ d pU pV ψ x = x := by
  have hsum := h.proj_add hp x
  have key := h.decomposition_unique hp (Submodule.sub_mem _ (proj₁_mem x) hx)
    (projCone_mem p₁ x) (projCone_mem p₂ x) (by rw [← sub_eq_zero] at hsum; rw [← hsum]; abel)
  exact sub_eq_zero.1 key.1

/-- The projection onto the first cone fixes its elements. -/
theorem IsCancellation.projCone_eq_self (h : IsCancellation d pU pV ψ)
    (hp : IsTwoParts pU p₁ p₂) {x : C} (hx : x ∈ cone d p₁) : projCone d pU pV ψ p₁ x = x := by
  have hsum := h.proj_add hp x
  have key := h.decomposition_unique hp (proj₁_mem x)
    (Submodule.sub_mem _ (projCone_mem p₁ x) hx) (projCone_mem p₂ x)
    (by rw [← sub_eq_zero] at hsum; rw [← hsum]; abel)
  exact sub_eq_zero.1 key.2.1

/-- The projection onto the second cone fixes its elements. -/
theorem IsCancellation.projCone_eq_self' (h : IsCancellation d pU pV ψ)
    (hp : IsTwoParts pU p₁ p₂) {x : C} (hx : x ∈ cone d p₂) : projCone d pU pV ψ p₂ x = x := by
  have hsum := h.proj_add hp x
  have key := h.decomposition_unique hp (proj₁_mem x) (projCone_mem p₁ x)
    (Submodule.sub_mem _ (projCone_mem p₂ x) hx)
    (by rw [← sub_eq_zero] at hsum; rw [← hsum]; abel)
  exact sub_eq_zero.1 key.2.2

/-- The hypotheses on degrees: `P i` is the part of degree `i` of `C`; the projections keep the
degree, the differential raises it by one and `ψ` lowers it by one. -/
structure IsGraded (P : ℤ → Submodule R C) (d pU pV ψ p₁ p₂ : C →ₗ[R] C) : Prop where
  /-- the differential raises the degree by one -/
  d_mem : ∀ i, ∀ x ∈ P i, d x ∈ P (i + 1)
  /-- the projection onto `U` keeps the degree -/
  pU_mem : ∀ i, ∀ x ∈ P i, pU x ∈ P i
  /-- the projection onto `V` keeps the degree -/
  pV_mem : ∀ i, ∀ x ∈ P i, pV x ∈ P i
  /-- the projection onto the first part of `U` keeps the degree -/
  p₁_mem : ∀ i, ∀ x ∈ P i, p₁ x ∈ P i
  /-- the projection onto the second part of `U` keeps the degree -/
  p₂_mem : ∀ i, ∀ x ∈ P i, p₂ x ∈ P i
  /-- `ψ` lowers the degree by one -/
  ψ_mem : ∀ i, ∀ x ∈ P (i + 1), ψ x ∈ P i

variable {P : ℤ → Submodule R C}

theorem IsGraded.ψ_mem' (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    ψ c ∈ P (i - 1) := hg.ψ_mem (i - 1) c (by rwa [sub_add_cancel])

theorem IsGraded.d_ψ_mem (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    d (ψ c) ∈ P i := by
  have h2 := hg.d_mem (i - 1) _ (hg.ψ_mem' i hc)
  rwa [sub_add_cancel] at h2

theorem IsGraded.pW_mem (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    pW pU pV c ∈ P i :=
  Submodule.sub_mem _ (Submodule.sub_mem _ hc (hg.pU_mem i c hc)) (hg.pV_mem i c hc)

theorem IsGraded.incl_mem (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    incl d pU pV ψ c ∈ P i :=
  Submodule.sub_mem _ (hg.pW_mem i hc) (hg.ψ_mem i _ (hg.d_mem i _ (hg.pW_mem i hc)))

/-- The first projection keeps the degree. -/
theorem IsGraded.proj₁_mem (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    proj₁ d pU pV ψ c ∈ P i :=
  hg.incl_mem i (Submodule.sub_mem _ hc (hg.d_ψ_mem i hc))

theorem IsGraded.compU_mem (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    compU d pU pV ψ c ∈ P i := by
  have h1 : c - d (ψ c) ∈ P i := Submodule.sub_mem _ hc (hg.d_ψ_mem i hc)
  exact Submodule.add_mem _ (hg.pU_mem i _ h1)
    (hg.ψ_mem i _ (hg.d_mem i _ (hg.pW_mem i h1)))

/-- The projection onto the first cone keeps the degree. -/
theorem IsGraded.projCone_mem (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C} (hc : c ∈ P i) :
    projCone d pU pV ψ p₁ c ∈ P i := by
  have h2 := hg.d_mem (i - 1) _ (hg.p₁_mem (i - 1) _ (hg.ψ_mem' i hc))
  rw [sub_add_cancel] at h2
  exact Submodule.add_mem _ (hg.p₁_mem i _ (hg.compU_mem i hc)) h2

/-- The projection onto the second cone keeps the degree. -/
theorem IsGraded.projCone_mem' (hg : IsGraded P d pU pV ψ p₁ p₂) (i : ℤ) {c : C}
    (hc : c ∈ P i) : projCone d pU pV ψ p₂ c ∈ P i := by
  have h2 := hg.d_mem (i - 1) _ (hg.p₂_mem (i - 1) _ (hg.ψ_mem' i hc))
  rw [sub_add_cancel] at h2
  exact Submodule.add_mem _ (hg.p₂_mem i _ (hg.compU_mem i hc)) h2

/-- **Splitting along a cancellation, with a bigrading.**  Let `(d, pU, pV, ψ)` be a
cancellation on `C`, the part `U` being cut in two by `p₁` and `p₂`, and let `P i j` be
submodules spanning `C` for which `d` raises `i` by one, `ψ` lowers it by one, the projections
keep it, and `j` is kept.  Then `X₁` and the two cones are stable under `d` and spanned by their
homogeneous elements, `C` is their internal direct sum, and the two cones are acyclic degree by
degree. -/
theorem IsCancellation.splitting (h : IsCancellation d pU pV ψ) (hp : IsTwoParts pU p₁ p₂)
    (P : ℤ → ℤ → Submodule R C) (hP : ⨆ q : ℤ × ℤ, P q.1 q.2 = ⊤)
    (hg : ∀ j, IsGraded (fun i => P i j) d pU pV ψ p₁ p₂) :
    (∀ k : Fin 3, ![X₁ d pU pV ψ, cone d p₁, cone d p₂] k ≤
        (![X₁ d pU pV ψ, cone d p₁, cone d p₂] k).comap d ∧
      ![X₁ d pU pV ψ, cone d p₁, cone d p₂] k =
        ⨆ q : ℤ × ℤ, ![X₁ d pU pV ψ, cone d p₁, cone d p₂] k ⊓ P q.1 q.2) ∧
    DirectSum.IsInternal ![X₁ d pU pV ψ, cone d p₁, cone d p₂] ∧
    (∀ i j : ℤ, ∀ x ∈ cone d p₁ ⊓ P i j, d x = 0 → ∃ y ∈ cone d p₁ ⊓ P (i - 1) j, d y = x) ∧
    (∀ i j : ℤ, ∀ x ∈ cone d p₂ ⊓ P i j, d x = 0 → ∃ y ∈ cone d p₂ ⊓ P (i - 1) j, d y = x) := by
  refine ⟨?_, h.isInternal hp, ?_, ?_⟩
  · have e1 : X₁ d pU pV ψ ≤ (X₁ d pU pV ψ).comap d ∧
        X₁ d pU pV ψ = ⨆ q : ℤ × ℤ, X₁ d pU pV ψ ⊓ P q.1 q.2 :=
      ⟨fun x hx => h.d_mem_X₁ hx,
        ReidemeisterII.eq_iSup_inf_of_proj (fun q : ℤ × ℤ => P q.1 q.2) hP _ (proj₁ d pU pV ψ)
          (fun c => proj₁_mem c) (fun x hx => h.proj₁_eq_self hp hx)
          (fun q c hc => (hg q.2).proj₁_mem q.1 hc)⟩
    have e2 : cone d p₁ ≤ (cone d p₁).comap d ∧
        cone d p₁ = ⨆ q : ℤ × ℤ, cone d p₁ ⊓ P q.1 q.2 :=
      ⟨fun x hx => h.d_mem_cone hx,
        ReidemeisterII.eq_iSup_inf_of_proj (fun q : ℤ × ℤ => P q.1 q.2) hP _
          (projCone d pU pV ψ p₁) (fun c => projCone_mem p₁ c)
          (fun x hx => h.projCone_eq_self hp hx) (fun q c hc => (hg q.2).projCone_mem q.1 hc)⟩
    have e3 : cone d p₂ ≤ (cone d p₂).comap d ∧
        cone d p₂ = ⨆ q : ℤ × ℤ, cone d p₂ ⊓ P q.1 q.2 :=
      ⟨fun x hx => h.d_mem_cone hx,
        ReidemeisterII.eq_iSup_inf_of_proj (fun q : ℤ × ℤ => P q.1 q.2) hP _
          (projCone d pU pV ψ p₂) (fun c => projCone_mem p₂ c)
          (fun x hx => h.projCone_eq_self' hp hx)
          (fun q c hc => (hg q.2).projCone_mem' q.1 hc)⟩
    intro k
    fin_cases k
    · exact e1
    · exact e2
    · exact e3
  · rintro i j x ⟨hx, hxP⟩ hdx
    obtain ⟨h1, h2⟩ := h.acyclic_cone hp hx hdx
    exact ⟨ψ x, ⟨Submodule.mem_sup_left h2, (hg j).ψ_mem' i hxP⟩, h1⟩
  · rintro i j x ⟨hx, hxP⟩ hdx
    obtain ⟨h1, h2⟩ := h.acyclic_cone hp.symm hx hdx
    exact ⟨ψ x, ⟨Submodule.mem_sup_left h2, (hg j).ψ_mem' i hxP⟩, h1⟩

end Splitting

section Comparison

variable {C' : Type*} [AddCommGroup C'] [Module R C'] {d pU pV ψ : C →ₗ[R] C}
  {d' pU' pV' ψ' : C' →ₗ[R] C'}

/-- **Comparison of two cancellations by a map of the chains.**  Let `(d, pU, pV, ψ)` on `C` and
`(d', pU', pV', ψ')` on `C'` be cancellations and let `J : C → C'` be a linear map that depends
only on the component in the third part, has its values in the third part of `C'`, identifies
the two third parts, and carries the differential which `d` induces on the third part of `C` to
the one which `d'` induces on the third part of `C'`.  Then `incl' ∘ J` sends `incl v` to
`incl' (J v)`, maps `X₁` bijectively onto `X₁'` and commutes with the differentials on `X₁`. -/
theorem IsCancellation.map_X₁ (h : IsCancellation d pU pV ψ)
    (h' : IsCancellation d' pU' pV' ψ') (J : C →ₗ[R] C')
    (hJ : ∀ v, J (pW pU pV v) = J v) (hJW : ∀ v, pW pU' pV' (J v) = J v)
    (hinj : ∀ v, pW pU pV v = v → J v = 0 → v = 0)
    (hsurj : ∀ w, pW pU' pV' w = w → ∃ v, J v = w)
    (hcomm : ∀ v, J (pW pU pV (d (incl d pU pV ψ v))) =
      pW pU' pV' (d' (incl d' pU' pV' ψ' (J v)))) :
    (∀ v, incl d' pU' pV' ψ' (J (incl d pU pV ψ v)) = incl d' pU' pV' ψ' (J v)) ∧
    (X₁ d pU pV ψ).map (incl d' pU' pV' ψ' ∘ₗ J) = X₁ d' pU' pV' ψ' ∧
    (∀ v ∈ X₁ d pU pV ψ, incl d' pU' pV' ψ' (J v) = 0 → v = 0) ∧
    ∀ v ∈ X₁ d pU pV ψ, incl d' pU' pV' ψ' (J (d v)) = d' (incl d' pU' pV' ψ' (J v)) := by
  have h1 : ∀ v, incl d' pU' pV' ψ' (J (incl d pU pV ψ v)) = incl d' pU' pV' ψ' (J v) := by
    intro v
    rw [← hJ (incl d pU pV ψ v), h.pW_incl, hJ]
  refine ⟨h1, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨J v, (h1 v).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, hv⟩ := hsurj (pW pU' pV' w) (h'.pW_pW w)
      refine ⟨incl d pU pV ψ v, ⟨v, rfl⟩, ?_⟩
      rw [LinearMap.comp_apply, h1, hv, h'.incl_pW]
  · rintro _ ⟨v, rfl⟩ h0
    rw [h1] at h0
    have h2 := congrArg (pW pU' pV') h0
    rw [h'.pW_incl, hJW, map_zero, ← hJ] at h2
    rw [← h.incl_pW, hinj _ (h.pW_pW v) h2, map_zero]
  · rintro _ ⟨v, rfl⟩
    rw [h1, h.d_incl, ← hJ (incl d pU pV ψ (d (incl d pU pV ψ v))), h.pW_incl, hcomm,
      h'.incl_pW, ← h'.d_incl]

end Comparison

section Transfer

variable {C' : Type*} [AddCommGroup C'] [Module R C'] {d pU pV ψ ψ' p₁ p₂ : C →ₗ[R] C}

/-- The inverse of the block of `d` from `U` to `V` is unique. -/
theorem IsCancellation.ψ_unique (h : IsCancellation d pU pV ψ) (h' : IsCancellation d pU pV ψ') :
    ψ = ψ' := by
  refine LinearMap.ext fun x => ?_
  calc ψ x = ψ (pV x) := (h.ψ_pV x).symm
    _ = ψ (pV (d (ψ' x))) := by rw [h'.d_ψ]
    _ = ψ (d (ψ' x)) := h.ψ_pV _
    _ = ψ (d (pU (ψ' x))) := by rw [h'.ψ_mem]
    _ = pU (ψ' x) := h.ψ_d _
    _ = ψ' x := h'.ψ_mem x

/-- A cancellation is carried along a linear equivalence. -/
theorem IsCancellation.conj (Φ : C ≃ₗ[R] C') (h : IsCancellation d pU pV ψ) :
    IsCancellation (Φ.conj d) (Φ.conj pU) (Φ.conj pV) (Φ.conj ψ) where
  sq x := by simp [LinearEquiv.conj_apply, h.sq]
  idemU x := by simp [LinearEquiv.conj_apply, h.idemU]
  idemV x := by simp [LinearEquiv.conj_apply, h.idemV]
  pU_pV x := by simp [LinearEquiv.conj_apply, h.pU_pV]
  pV_pU x := by simp [LinearEquiv.conj_apply, h.pV_pU]
  ψ_mem x := by simp [LinearEquiv.conj_apply, h.ψ_mem]
  ψ_pV x := by simp [LinearEquiv.conj_apply, h.ψ_pV]
  d_ψ x := by simp [LinearEquiv.conj_apply, h.d_ψ]
  ψ_d x := by simp [LinearEquiv.conj_apply, h.ψ_d]

/-- A division of the part `U` into two parts is carried along a linear equivalence. -/
theorem IsTwoParts.conj (Φ : C ≃ₗ[R] C') (hp : IsTwoParts pU p₁ p₂) :
    IsTwoParts (Φ.conj pU) (Φ.conj p₁) (Φ.conj p₂) where
  sum x := by
    have h := congrArg Φ (hp.sum (Φ.symm x))
    simpa [LinearEquiv.conj_apply] using h
  idem₁ x := by simp [LinearEquiv.conj_apply, hp.idem₁]
  idem₂ x := by simp [LinearEquiv.conj_apply, hp.idem₂]
  p₁_p₂ x := by simp [LinearEquiv.conj_apply, hp.p₁_p₂]
  p₂_p₁ x := by simp [LinearEquiv.conj_apply, hp.p₂_p₁]

/-- The projection onto the rest part, carried along a linear equivalence. -/
theorem pW_conj_apply (Φ : C ≃ₗ[R] C') (x : C') :
    pW (Φ.conj pU) (Φ.conj pV) x = Φ (pW pU pV (Φ.symm x)) := by
  simp [pW_apply, LinearEquiv.conj_apply]

/-- The map `incl`, carried along a linear equivalence. -/
theorem incl_conj_apply (Φ : C ≃ₗ[R] C') (x : C') :
    incl (Φ.conj d) (Φ.conj pU) (Φ.conj pV) (Φ.conj ψ) x =
      Φ (incl d pU pV ψ (Φ.symm x)) := by
  simp [incl_apply, pW_apply, LinearEquiv.conj_apply]

/-- The differential induced on the rest part, carried along a linear equivalence. -/
theorem pW_d_incl_conj_apply (Φ : C ≃ₗ[R] C') (x : C') :
    pW (Φ.conj pU) (Φ.conj pV)
        (Φ.conj d (incl (Φ.conj d) (Φ.conj pU) (Φ.conj pV) (Φ.conj ψ) x)) =
      Φ (pW pU pV (d (incl d pU pV ψ (Φ.symm x)))) := by
  rw [incl_conj_apply, pW_conj_apply]
  simp [LinearEquiv.conj_apply]

end Transfer

section Matrix

variable {G K W : Type*}

/-- The functions on the generators `G` that vanish off the generators with the property `S`:
the projection that restricts a function to these generators. -/
def restr (R : Type u) [CommRing R] (S : G → Prop) [DecidablePred S] : (G → R) →ₗ[R] (G → R) where
  toFun f g := if S g then f g else 0
  map_add' f f' := by
    funext g
    by_cases h : S g
    · simp only [if_pos h, Pi.add_apply]
    · simp only [if_neg h, Pi.add_apply, add_zero]
  map_smul' r f := by
    funext g
    by_cases h : S g
    · simp only [if_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [if_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

theorem restr_apply (S : G → Prop) [DecidablePred S] (f : G → R) (g : G) :
    restr R S f g = if S g then f g else 0 := rfl

/-- The inverse of the diagonal block of a matching `e` with signs `z`: the value at the source
of a matched pair is `z` times the value at its target, and the other values are zero. -/
def matchInv (e : K ⊕ K ⊕ W ≃ G) (z : K → R) : (G → R) →ₗ[R] (G → R) where
  toFun f g := Sum.elim (fun k => z k * f (e (Sum.inr (Sum.inl k)))) (fun _ => 0) (e.symm g)
  map_add' f f' := by
    funext g
    rcases h : e.symm g with k | t
    · simp only [Pi.add_apply, h, Sum.elim_inl, mul_add]
    · simp only [Pi.add_apply, h, Sum.elim_inr, add_zero]
  map_smul' r f := by
    funext g
    rcases h : e.symm g with k | t
    · simp only [Pi.smul_apply, h, Sum.elim_inl, RingHom.id_apply, smul_eq_mul]
      ring
    · simp only [Pi.smul_apply, h, Sum.elim_inr, RingHom.id_apply, smul_zero]

theorem matchInv_apply_inl (e : K ⊕ K ⊕ W ≃ G) (z : K → R) (f : G → R) (k : K) :
    matchInv e z f (e (Sum.inl k)) = z k * f (e (Sum.inr (Sum.inl k))) := by
  show Sum.elim _ _ (e.symm (e (Sum.inl k))) = _
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

theorem matchInv_apply_inr (e : K ⊕ K ⊕ W ≃ G) (z : K → R) (f : G → R) (t : K ⊕ W) :
    matchInv e z f (e (Sum.inr t)) = 0 := by
  show Sum.elim _ _ (e.symm (e (Sum.inr t))) = _
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

/-- The generator is the source of a matched pair. -/
def IsSource (e : K ⊕ K ⊕ W ≃ G) (g : G) : Prop := ∃ k, e (Sum.inl k) = g

/-- The generator is the target of a matched pair. -/
def IsTarget (e : K ⊕ K ⊕ W ≃ G) (g : G) : Prop := ∃ k, e (Sum.inr (Sum.inl k)) = g

variable {e : K ⊕ K ⊕ W ≃ G}

theorem isSource_inl (k : K) : IsSource e (e (Sum.inl k)) := ⟨k, rfl⟩

theorem not_isSource_inr (t : K ⊕ W) : ¬ IsSource e (e (Sum.inr t)) := by
  rintro ⟨k, hk⟩
  exact Sum.inl_ne_inr (e.injective hk)

theorem isTarget_inr_inl (k : K) : IsTarget e (e (Sum.inr (Sum.inl k))) := ⟨k, rfl⟩

theorem not_isTarget_inl (k : K) : ¬ IsTarget e (e (Sum.inl k)) := by
  rintro ⟨k', hk⟩
  exact Sum.inr_ne_inl (e.injective hk)

theorem not_isTarget_inr_inr (w : W) : ¬ IsTarget e (e (Sum.inr (Sum.inr w))) := by
  rintro ⟨k', hk⟩
  exact Sum.inl_ne_inr (Sum.inr_injective (e.injective hk))

open Classical in
/-- **A matching gives a cancellation.**  Let `d` be the endomorphism of the functions on a
finite set `G` of generators with matrix `A`, with `d ∘ d = 0`, and let `e` divide the
generators into sources and targets of matched pairs and the rest, the coefficient of a source
on a target being a sign `z` for a matched pair and zero otherwise.  Then the restrictions to the
sources and to the targets, with the inverse `matchInv` of the diagonal block, form a
cancellation. -/
theorem isCancellation_of_matching [Fintype G] [Fintype K] [Fintype W] [DecidableEq K]
    (A : G → G → R) (d : (G → R) →ₗ[R] (G → R))
    (hd : ∀ f y, d f y = ∑ x, f x * A x y) (hsq : ∀ f, d (d f) = 0) (e : K ⊕ K ⊕ W ≃ G)
    (z : K → R) (hz : ∀ k, z k * z k = 1)
    (hA : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) = if k = k' then z k else 0) :
    IsCancellation d (restr R (IsSource e)) (restr R (IsTarget e)) (matchInv e z) where
  sq := hsq
  idemU x := by
    funext g
    by_cases h : IsSource e g
    · simp only [restr_apply, if_pos h]
    · simp only [restr_apply, if_neg h]
  idemV x := by
    funext g
    by_cases h : IsTarget e g
    · simp only [restr_apply, if_pos h]
    · simp only [restr_apply, if_neg h]
  pU_pV x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | t
    · simp only [restr_apply, if_pos (isSource_inl k), if_neg (not_isTarget_inl k),
        Pi.zero_apply]
    · simp only [restr_apply, if_neg (not_isSource_inr t), Pi.zero_apply]
  pV_pU x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | t
    · simp only [restr_apply, if_neg (not_isTarget_inl k), Pi.zero_apply]
    · simp only [restr_apply, if_neg (not_isSource_inr t), ite_self, Pi.zero_apply]
  ψ_mem x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | t
    · simp only [restr_apply, if_pos (isSource_inl k)]
    · simp only [restr_apply, if_neg (not_isSource_inr t), matchInv_apply_inr]
  ψ_pV x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | t
    · simp only [matchInv_apply_inl, restr_apply, if_pos (isTarget_inr_inl k)]
    · simp only [matchInv_apply_inr]
  d_ψ x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | k | w
    · simp only [restr_apply, if_neg (not_isTarget_inl k)]
    · simp only [restr_apply, if_pos (isTarget_inr_inl k)]
      rw [hd, Cancellation.sum_eq_sum_add e]
      simp only [matchInv_apply_inl, matchInv_apply_inr, zero_mul, Finset.sum_const_zero,
        add_zero, hA]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [if_neg hk', mul_zero])
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, mul_comm (z k), mul_assoc, hz,
        mul_one]
    · simp only [restr_apply, if_neg (not_isTarget_inr_inr w)]
  ψ_d x := by
    funext g
    obtain ⟨t, rfl⟩ := e.surjective g
    rcases t with k | t
    · simp only [matchInv_apply_inl, restr_apply, if_pos (isSource_inl k)]
      rw [hd, Cancellation.sum_eq_sum_add e]
      simp only [restr_apply, if_pos (isSource_inl _), if_neg (not_isSource_inr _), zero_mul,
        Finset.sum_const_zero, add_zero, hA]
      rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [if_neg hk', mul_zero])
        (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, mul_comm, mul_assoc, hz, mul_one]
    · simp only [matchInv_apply_inr, restr_apply, if_neg (not_isSource_inr t)]

open Classical in
/-- **The reduced matrix.**  In the setting of `isCancellation_of_matching`, the differential of
the element `w - ψ (d w)` of `X₁`, for the component `w` of `f` in the rest part, has the
coefficients of `w` multiplied by the matrix left after cancelling the matched pairs. -/
theorem d_incl_apply [Fintype G] [Fintype K] [Fintype W] (A : G → G → R)
    (d : (G → R) →ₗ[R] (G → R)) (hd : ∀ f y, d f y = ∑ x, f x * A x y) (e : K ⊕ K ⊕ W ≃ G)
    (z : K → R) (f : G → R) (y : G) :
    d (incl d (restr R (IsSource e)) (restr R (IsTarget e)) (matchInv e z) f) y =
      ∑ x, pW (restr R (IsSource e)) (restr R (IsTarget e)) f x *
        (A x y - ∑ k, A x (e (Sum.inr (Sum.inl k))) * z k * A (e (Sum.inl k)) y) := by
  rw [incl_apply, map_sub, Pi.sub_apply, hd, hd]
  rw [Cancellation.sum_eq_sum_add e (fun x => matchInv e z _ x * A x y)]
  simp only [matchInv_apply_inl, matchInv_apply_inr, zero_mul, Finset.sum_const_zero, add_zero,
    hd, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end Matrix

section Transport

variable {R : Type u} [CommRing R] {G G' : Type*} {A : G → Prop} {A' : G' → Prop}

open Classical in
/-- The functions on `G` that vanish off the elements with the property `A`, carried to
functions on `G'` that vanish off the elements with the property `A'` by a bijection between the
two sets of elements: the value at the image of an element is the value at the element, and the
other values are zero. -/
noncomputable def transport (R : Type u) [CommRing R] (β : {g // A g} ≃ {g' // A' g'}) :
    (G → R) →ₗ[R] (G' → R) where
  toFun f g' := if h : A' g' then f (β.symm ⟨g', h⟩).1 else 0
  map_add' f f' := by
    funext g'
    by_cases h : A' g'
    · simp only [dif_pos h, Pi.add_apply]
    · simp only [dif_neg h, Pi.add_apply, add_zero]
  map_smul' r f := by
    funext g'
    by_cases h : A' g'
    · simp only [dif_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [dif_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

variable (β : {g // A g} ≃ {g' // A' g'})

theorem transport_apply_coe (f : G → R) (w : {g // A g}) :
    transport R β f (β w).1 = f w.1 := by
  have e1 : transport R β f (β w).1 = f (β.symm ⟨(β w).1, (β w).2⟩).1 := dif_pos (β w).2
  rw [e1, Subtype.coe_eta, Equiv.symm_apply_apply]

theorem transport_apply_of_not (f : G → R) {g' : G'} (h : ¬ A' g') :
    transport R β f g' = 0 :=
  dif_neg h

/-- A value of the carried function that does not vanish is a value of the function at the
corresponding element. -/
theorem exists_of_transport_ne_zero {f : G → R} {g' : G'} (h : transport R β f g' ≠ 0) :
    ∃ w : {g // A g}, (β w).1 = g' ∧ f w.1 ≠ 0 := by
  by_cases hg : A' g'
  · refine ⟨β.symm ⟨g', hg⟩, by rw [Equiv.apply_symm_apply], ?_⟩
    have e1 : transport R β f g' = f (β.symm ⟨g', hg⟩).1 := dif_pos hg
    rwa [e1] at h
  · exact absurd (transport_apply_of_not β f hg) h

/-- The function that is `1` at an element and `0` elsewhere is carried to the function that is
`1` at the corresponding element and `0` elsewhere. -/
theorem transport_single [DecidableEq G] [DecidableEq G'] (w : {g // A g}) :
    transport R β (Pi.single w.1 1) = Pi.single (β w).1 1 := by
  funext g'
  by_cases hg : A' g'
  · obtain ⟨w', rfl⟩ : ∃ w', g' = (β w').1 := ⟨β.symm ⟨g', hg⟩, by rw [Equiv.apply_symm_apply]⟩
    rw [transport_apply_coe]
    by_cases hw : w' = w
    · rw [hw, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h => hw (Subtype.ext h)),
        Pi.single_eq_of_ne (fun h => hw (β.injective (Subtype.ext h)))]
  · rw [transport_apply_of_not β _ hg, Pi.single_eq_of_ne]
    rintro rfl
    exact hg (β w).2

/-- Carrying a function that vanishes off the first set to the second set and back gives the
function. -/
theorem transport_symm_transport {f : G → R} (hf : ∀ g, f g ≠ 0 → A g) :
    transport R β.symm (transport R β f) = f := by
  funext g
  by_cases hg : A g
  · have e1 := transport_apply_coe β.symm (transport R β f) (β ⟨g, hg⟩)
    rw [Equiv.symm_apply_apply] at e1
    rw [e1, transport_apply_coe]
  · rw [transport_apply_of_not β.symm _ hg]
    by_contra h
    exact hg (hf g (Ne.symm h))

end Transport

end MatchingSplitting
