/-
Density of the image of a unitary representation, read in a conjugate linear copy of its space.
-/
import Canon.Lemmas.JonesRep.Density
import Canon.Lemmas.JonesRep.Universal
import Canon.Other.Proofs.DiagramAlgebra.BraidingUniversal

/-!
# Density in the special unitary groups of the irreducible subspaces

Let a group act by isometries on a finite-dimensional Hilbert space `H`, and let a conjugate linear
bijection `H → V` carry the action to a representation on `V`. The closed image contains the
special unitary group of every irreducible subspace of `H` exactly when it contains that of every
irreducible subrepresentation of `V`.

## Main results

* `Published3.Links.ConjugateDensity.forall_isDense_iff`
-/

open JonesRep Matrix
open scoped InnerProductSpace

namespace Published3.Links.ConjugateDensity

section Conjugate

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- The image of a basis under a conjugate linear bijection. -/
noncomputable def conjBasis {m : ℕ} (b : Module.Basis (Fin m) ℂ V) (T : V ≃ₗ⋆[ℂ] V') :
    Module.Basis (Fin m) ℂ V' :=
  .ofEquivFun ((T.symm.trans b.equivFun).trans (starLinearEquiv ℂ))

/-- The coordinates in the image of a basis are the conjugates of the coordinates in the basis. -/
theorem conjBasis_repr {m : ℕ} (b : Module.Basis (Fin m) ℂ V) (T : V ≃ₗ⋆[ℂ] V') (x : V)
    (i : Fin m) : (conjBasis b T).repr (T x) i = star (b.repr x i) := by
  simp [conjBasis]

/-- The vectors of the image of a basis. -/
theorem conjBasis_apply {m : ℕ} (b : Module.Basis (Fin m) ℂ V) (T : V ≃ₗ⋆[ℂ] V') (i : Fin m) :
    conjBasis b T i = T (b i) :=
  (conjBasis b T).repr.injective <| Finsupp.ext fun j => by
    rw [conjBasis_repr, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp

/-- A conjugate linear bijection that carries one operator to another conjugates the matrix. -/
theorem toMatrix_conjBasis {m : ℕ} (b : Module.Basis (Fin m) ℂ V) (T : V ≃ₗ⋆[ℂ] V')
    {f : V →ₗ[ℂ] V} {f' : V' →ₗ[ℂ] V'} (h : ∀ x, T (f x) = f' (T x)) :
    LinearMap.toMatrix (conjBasis b T) (conjBasis b T) f' =
      (LinearMap.toMatrix b b f).map star := by
  ext i j
  rw [LinearMap.toMatrix_apply, conjBasis_apply, ← h, conjBasis_repr, Matrix.map_apply,
    LinearMap.toMatrix_apply]

/-- A conjugate linear bijection carries a representation whose closed image contains the special
unitary group to another one. -/
theorem closureContainsSU_of_conj {G G' : Type*} [Group G] [Group G']
    {ρ : Representation ℂ G V} {σ : Representation ℂ G' V'} (T : V ≃ₗ⋆[ℂ] V') (e : G' ≃* G)
    (h : ∀ g x, T (ρ (e g) x) = σ g (T x)) (hρ : ClosureContainsSU ρ) : ClosureContainsSU σ := by
  obtain ⟨m, b, hb, hcl⟩ := hρ
  refine ⟨m, conjBasis b T, fun g => ?_, fun u hu => ?_⟩
  · rw [toMatrix_conjBasis b T (h g)]
    exact map_star_mem_unitaryGroup_iff.2 (hb _)
  · have hu' : u.map star ∈ specialUnitaryGroup (Fin m) ℂ := by
      rw [mem_specialUnitaryGroup_iff] at hu ⊢
      refine ⟨map_star_mem_unitaryGroup_iff.2 hu.1, ?_⟩
      rw [← (starRingEnd ℂ).map_one, ← hu.2]
      exact ((starRingEnd ℂ).map_det u).symm
    have hc := map_mem_closure (f := fun M : Matrix (Fin m) (Fin m) ℂ => M.map star)
      (t := Set.range fun g => LinearMap.toMatrix (conjBasis b T) (conjBasis b T) (σ g))
      (continuous_id.matrix_map continuous_star) (hcl _ hu') (by
        rintro _ ⟨g, rfl⟩
        refine ⟨e.symm g, ?_⟩
        simp only
        rw [toMatrix_conjBasis b T (h _), e.apply_symm_apply])
    rwa [Matrix.map_map, star_involutive.comp_self, Matrix.map_id] at hc

/-- The closed images of two representations, one carried to the other by a conjugate linear
bijection, contain the special unitary groups together. -/
theorem closureContainsSU_conj_iff {G G' : Type*} [Group G] [Group G']
    {ρ : Representation ℂ G V} {σ : Representation ℂ G' V'} (T : V ≃ₗ⋆[ℂ] V') (e : G' ≃* G)
    (h : ∀ g x, T (ρ (e g) x) = σ g (T x)) : ClosureContainsSU ρ ↔ ClosureContainsSU σ :=
  ⟨closureContainsSU_of_conj T e h, closureContainsSU_of_conj T.symm e.symm fun g y => by
    have := h (e.symm g) (T.symm y)
    rw [e.apply_symm_apply, T.apply_symm_apply] at this
    rw [← this, T.symm_apply_apply]⟩

end Conjugate

/-- A subrepresentation is irreducible when it is not zero and its only invariant subspaces are
zero and the whole. -/
theorem isIrreducible_iff {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ G V} (W : Subrepresentation σ) :
    W.toRepresentation.IsIrreducible ↔ W.toSubmodule ≠ ⊥ ∧ ∀ U : Submodule ℂ V,
      U ≤ W.toSubmodule → (∀ g, ∀ x ∈ U, σ g x ∈ U) → U = ⊥ ∨ U = W.toSubmodule := by
  have hi := Submodule.map_injective_of_injective W.toSubmodule.subtype_injective
  have ht := W.toSubmodule.map_subtype_top
  constructor
  · intro h
    refine ⟨toSubmodule_ne_bot_of_isIrreducible W h, fun U hU hinv => ?_⟩
    let S : Subrepresentation W.toRepresentation :=
      ⟨U.comap W.toSubmodule.subtype, fun g x hx => hinv g _ hx⟩
    have hS : S.toSubmodule.map W.toSubmodule.subtype = U := by
      rw [Submodule.map_comap_subtype, inf_eq_right.2 hU]
    rcases h.eq_bot_or_eq_top S with h1 | h1
    · exact .inl (hS.symm.trans (h1 ▸ Submodule.map_bot _))
    · exact .inr (hS.symm.trans (h1 ▸ ht))
  · rintro ⟨h0, h⟩
    refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => h0 ?_⟩, eq_bot_or_eq_top := fun S => ?_ }
    · rw [← ht, ← Submodule.map_bot W.toSubmodule.subtype]
      exact congrArg (Submodule.map _) (congrArg Subrepresentation.toSubmodule hbt).symm
    · refine (h (S.toSubmodule.map W.toSubmodule.subtype) (Submodule.map_subtype_le _ _) ?_).imp
        (fun h1 => Subrepresentation.toSubmodule_injective (hi (h1.trans ?_)))
        (fun h1 => Subrepresentation.toSubmodule_injective (hi (h1.trans ht.symm)))
      · rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, S.apply_mem_toSubmodule g hx, rfl⟩
      · exact (Submodule.map_bot _).symm

section Restriction

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A unitary representation on an invariant subspace. -/
def restrict (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (W : Submodule ℂ H) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    Representation ℂ G W where
  toFun g := (ρ g).toLinearEquiv.toLinearMap.restrict (hW g)
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    ext x
    simp

variable [FiniteDimensional ℂ H] (ρ : G →* (H ≃ₗᵢ[ℂ] H))

/-- Density of the image of a unitary representation in the special unitary group of an invariant
subspace, for the representation on the subspace. -/
theorem isDense_iff (W : Submodule ℂ H) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) :
    Canon.IsDenseInSpecialUnitary ρ W ↔ ClosureContainsSU (restrict ρ W hW) := by
  have hr : ∀ g x y, ⟪restrict ρ W hW g x, restrict ρ W hW g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    fun g x y => (ρ g).inner_map_map x y
  rw [closureContainsSU_iff_inner _ hr]
  constructor
  · intro h u hu hdet
    let u' : W ≃ₗᵢ[ℂ] W := ((u : W →ₗ[ℂ] W).isometryOfInner hu).toLinearIsometryEquiv rfl
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨g, hg⟩ := h u' hdet (ε / 2) (by positivity)
    refine ⟨_, ⟨g, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (ContinuousLinearMap.opNorm_le_bound _ (by positivity) hg).trans_lt (by linarith)
  · intro h u hdet ε hε
    obtain ⟨_, ⟨g, rfl⟩, hg⟩ := Metric.mem_closure_iff.1
      (h (u.toLinearEquiv.toLinearMap.toContinuousLinearMap) u.inner_map_map hdet) ε hε
    rw [dist_comm, dist_eq_norm] at hg
    exact ⟨g, ContinuousLinearMap.le_of_opNorm_le _ hg.le⟩

variable {V G' : Type*} [AddCommGroup V] [Module ℂ V] [Group G']

/-- **Density on all irreducible subspaces** of a unitary representation is density on all
irreducible subrepresentations of a representation on a conjugate linear copy of its space. -/
theorem forall_isDense_iff (σ : Representation ℂ G' V) (T : H ≃ₗ⋆[ℂ] V) (e : G' ≃* G)
    (h : ∀ g x, T (ρ (e g) x) = σ g (T x)) :
    (∀ W, Canon.IsIrreducibleSubrep ρ W → Canon.IsDenseInSpecialUnitary ρ W) ↔
      ∀ W : Subrepresentation σ, W.toRepresentation.IsIrreducible →
        ClosureContainsSU W.toRepresentation := by
  let φ : Submodule ℂ H ≃o Submodule ℂ V := Submodule.orderIsoMapComap T
  have hmem : ∀ U x, T x ∈ φ U ↔ x ∈ U := fun U x => T.injective.mem_set_image
  have hinv : ∀ U, (∀ g, ∀ x ∈ φ U, σ g x ∈ φ U) ↔ ∀ g, ∀ x ∈ U, ρ g x ∈ U := fun U => by
    rw [← e.forall_congr_right]
    refine forall_congr' fun g => ?_
    rw [← T.toEquiv.forall_congr_right]
    refine forall_congr' fun x => imp_congr (hmem U x) ?_
    rw [← hmem]
    exact iff_of_eq (congrArg (· ∈ φ U) (h g x).symm)
  have hirr : ∀ W (hW : ∀ g, ∀ x ∈ φ W, σ g x ∈ φ W),
      (Subrepresentation.mk (φ W) hW).toRepresentation.IsIrreducible ↔
        Canon.IsIrreducibleSubrep ρ W := fun W hW => by
    rw [isIrreducible_iff, ← φ.toEquiv.forall_congr_right]
    refine and_congr (map_eq_bot_iff φ).not ((forall_congr' fun U => ?_).trans
      (and_iff_right ((hinv W).1 hW)).symm)
    exact imp_congr φ.le_iff_le (imp_congr (hinv U)
      (or_congr (map_eq_bot_iff φ) φ.injective.eq_iff))
  have hden : ∀ W (hW : ∀ g, ∀ x ∈ φ W, σ g x ∈ φ W),
      ClosureContainsSU (Subrepresentation.mk (φ W) hW).toRepresentation ↔
        Canon.IsDenseInSpecialUnitary ρ W := fun W hW => by
    rw [isDense_iff ρ W ((hinv W).1 hW)]
    refine (closureContainsSU_conj_iff (T.submoduleMap W) e fun g x => ?_).symm
    exact Subtype.ext (h g x)
  constructor
  · rintro hd ⟨S, hS⟩ hi
    obtain ⟨W, rfl⟩ := φ.surjective S
    exact (hden W hS).2 (hd W ((hirr W hS).1 hi))
  · intro hc W hW
    have hS := (hinv W).2 hW.2.1
    exact (hden W hS).1 (hc _ ((hirr W hS).2 hW))

end Restriction

end Published3.Links.ConjugateDensity
