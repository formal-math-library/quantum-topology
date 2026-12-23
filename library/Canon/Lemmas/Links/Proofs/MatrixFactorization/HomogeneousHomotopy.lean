import Canon.Algebra.Homology.MatrixFactorization.Category
import Canon.Algebra.Homology.MatrixFactorization.Graded
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Homotopies of graded factorizations may be taken homogeneous

Two maps of graded matrix factorizations over a graded ring are homotopic as maps of graded
factorizations, that is, by a homotopy of degree `-δ`, as soon as they are homotopic as maps of
factorizations without a grading: the component of degree `-δ` of any homotopy is a homotopy.

## Main results

* `Published.Links.Factorization.forget`: the functor that forgets the gradings.
* `Published.Links.Factorization.homotopic_forget_iff`: it does not change the homotopies.
-/

universe v u

noncomputable section

open CategoryTheory DirectSum

namespace Published.Links.Factorization

variable {R : Type u} [CommRing R] {S : Type*} [SetLike S R] [AddSubgroupClass S R] (𝒜 : ℤ → S)

section Component

variable {ι κ τ M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] (b : Module.Basis ι R M) (deg : ι → ℤ) (c : Module.Basis κ R N)
  (deg' : κ → ℤ) (e : Module.Basis τ R P) (deg'' : τ → ℤ)

section Element

variable [GradedRing 𝒜]

/-- The component of degree `m` of an element of a free graded module. -/
def component (m : ℤ) (x : M) : M :=
  b.repr.symm <| Finsupp.onFinset (b.repr x).support
    (fun i => (decompose 𝒜 (b.repr x i) (m - deg i) : R)) fun i h => by
      contrapose! h
      rw [Finsupp.notMem_support_iff.1 h, decompose_zero]
      rfl

/-- The coordinates of a component of an element. -/
theorem repr_component (m : ℤ) (x : M) (i : ι) :
    b.repr (component 𝒜 b deg m x) i = decompose 𝒜 (b.repr x i) (m - deg i) := by
  rw [component, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]

/-- The component of a sum. -/
theorem component_add (m : ℤ) (x y : M) :
    component 𝒜 b deg m (x + y) = component 𝒜 b deg m x + component 𝒜 b deg m y :=
  b.repr.injective <| Finsupp.ext fun i => by
    rw [map_add, Finsupp.add_apply, repr_component, repr_component, repr_component, map_add,
      Finsupp.add_apply, decompose_add]
    rfl

/-- The component of zero. -/
theorem component_zero (m : ℤ) : component 𝒜 b deg m (0 : M) = 0 := by
  have h := component_add 𝒜 b deg m (0 : M) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- A component is homogeneous. -/
theorem component_isHomogeneous (m : ℤ) (x : M) :
    b.IsHomogeneous 𝒜 deg m (component 𝒜 b deg m x) := fun i => by
  rw [repr_component]
  exact SetLike.coe_mem _

variable {b deg} in
/-- A homogeneous element is its own component. -/
theorem component_eq_self {m : ℤ} {x : M} (hx : b.IsHomogeneous 𝒜 deg m x) :
    component 𝒜 b deg m x = x :=
  b.repr.injective <| Finsupp.ext fun i => by
    rw [repr_component, decompose_of_mem_same 𝒜 (hx i)]

/-- The component of a homogeneous multiple of an element. -/
theorem component_smul_of_left_mem {k : ℤ} {a : R} (ha : a ∈ 𝒜 k) (m : ℤ) (x : M) :
    component 𝒜 b deg (k + m) (a • x) = a • component 𝒜 b deg m x :=
  b.repr.injective <| Finsupp.ext fun i => by
    rw [repr_component, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, repr_component,
      smul_eq_mul, smul_eq_mul, add_sub_assoc, coe_decompose_mul_add_of_left_mem 𝒜 ha]

variable {b deg} in
/-- The component of a multiple of a homogeneous element. -/
theorem component_smul_of_isHomogeneous {k : ℤ} {x : M} (hx : b.IsHomogeneous 𝒜 deg k x) (m : ℤ)
    (a : R) : component 𝒜 b deg (m + k) (a • x) = (decompose 𝒜 a m : R) • x :=
  b.repr.injective <| Finsupp.ext fun i => by
    rw [repr_component, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, add_sub_assoc, coe_decompose_mul_add_of_right_mem 𝒜 (hx i)]

/-- A basis vector is homogeneous. -/
theorem basis_isHomogeneous (i : ι) : b.IsHomogeneous 𝒜 deg (deg i) (b i) := fun j => by
  classical
  rw [b.repr_self, Finsupp.single_apply]
  split_ifs with h
  · rw [h, sub_self]
    exact SetLike.GradedOne.one_mem
  · exact zero_mem _

include b in
/-- Induction on the elements of a free module: sums, and multiples of the basis vectors. -/
theorem free_induction {p : M → Prop} (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : R) i, p (a • b i)) (x : M) : p x := by
  obtain ⟨v, rfl⟩ := b.repr.symm.surjective x
  induction v using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add v w hv hw => rw [map_add]; exact hadd _ _ hv hw
  | single i a => rw [b.repr_symm_single]; exact hsmul a i

/-- The component of a multiple of a basis vector. -/
theorem component_smul_basis (m : ℤ) (a : R) (i : ι) :
    component 𝒜 b deg m (a • b i) = (decompose 𝒜 a (m - deg i) : R) • b i := by
  have h := component_smul_of_isHomogeneous 𝒜 (basis_isHomogeneous 𝒜 b deg i) (m - deg i) a
  rwa [sub_add_cancel] at h

variable {b deg c deg'} in
/-- A homogeneous map carries the components of an element to those of its image. -/
theorem map_component {k : ℤ} {φ : M →ₗ[R] N} (hφ : φ.IsHomogeneous 𝒜 b deg c deg' k) (m : ℤ)
    (x : M) : φ (component 𝒜 b deg m x) = component 𝒜 c deg' (m + k) (φ x) := by
  induction x using free_induction b with
  | h0 => rw [component_zero, map_zero, component_zero]
  | hadd x y hx hy => rw [component_add, map_add, hx, hy, map_add, component_add]
  | hsmul a i =>
    have h := component_smul_of_isHomogeneous 𝒜 (hφ _ _ (basis_isHomogeneous 𝒜 b deg i))
      (m - deg i) a
    rw [component_smul_basis, map_smul, map_smul, ← h]
    congr 1
    ring

end Element

section Map

variable [GradedRing 𝒜]

/-- The component of degree `k` of a linear map of free graded modules. -/
def mapComponent (k : ℤ) (φ : M →ₗ[R] N) : M →ₗ[R] N :=
  b.constr R fun i => component 𝒜 c deg' (deg i + k) (φ (b i))

/-- The component of a linear map on a component of an element. -/
theorem mapComponent_component (k m : ℤ) (φ : M →ₗ[R] N) (x : M) :
    mapComponent 𝒜 b deg c deg' k φ (component 𝒜 b deg m x) =
      component 𝒜 c deg' (m + k) (φ (component 𝒜 b deg m x)) := by
  induction x using free_induction b with
  | h0 => rw [component_zero, map_zero, map_zero, component_zero]
  | hadd x y hx hy => rw [component_add, map_add, hx, hy, map_add, component_add]
  | hsmul a i =>
    rw [component_smul_basis, map_smul, map_smul, mapComponent, b.constr_basis,
      ← component_smul_of_left_mem 𝒜 c deg' (SetLike.coe_mem (decompose 𝒜 a (m - deg i)))]
    congr 1
    ring

variable {b deg} in
/-- The component of a linear map on a homogeneous element. -/
theorem mapComponent_apply {m : ℤ} {x : M} (hx : b.IsHomogeneous 𝒜 deg m x) (k : ℤ)
    (φ : M →ₗ[R] N) :
    mapComponent 𝒜 b deg c deg' k φ x = component 𝒜 c deg' (m + k) (φ x) := by
  have h := mapComponent_component 𝒜 b deg c deg' k m φ x
  rwa [component_eq_self 𝒜 hx] at h

/-- The component of degree `k` of a linear map is homogeneous of degree `k`. -/
theorem mapComponent_isHomogeneous (k : ℤ) (φ : M →ₗ[R] N) :
    (mapComponent 𝒜 b deg c deg' k φ).IsHomogeneous 𝒜 b deg c deg' k := fun m x hx => by
  rw [mapComponent_apply 𝒜 c deg' hx]
  exact component_isHomogeneous 𝒜 c deg' _ _

/-- The component of a sum of linear maps. -/
theorem mapComponent_add (k : ℤ) (φ ψ : M →ₗ[R] N) :
    mapComponent 𝒜 b deg c deg' k (φ + ψ) =
      mapComponent 𝒜 b deg c deg' k φ + mapComponent 𝒜 b deg c deg' k ψ :=
  b.ext fun i => by
    rw [LinearMap.add_apply, mapComponent, mapComponent, mapComponent, b.constr_basis,
      b.constr_basis, b.constr_basis, LinearMap.add_apply, component_add]

variable {b deg c deg'}

/-- A homogeneous linear map is its own component. -/
theorem mapComponent_eq_self {k : ℤ} {φ : M →ₗ[R] N} (hφ : φ.IsHomogeneous 𝒜 b deg c deg' k) :
    mapComponent 𝒜 b deg c deg' k φ = φ :=
  b.ext fun i => by
    rw [mapComponent, b.constr_basis,
      component_eq_self 𝒜 (hφ _ _ (basis_isHomogeneous 𝒜 b deg i))]

/-- A linear map is homogeneous when its matrix is. -/
theorem isHomogeneous_iff {k : ℤ} {φ : M →ₗ[R] N} : φ.IsHomogeneous 𝒜 b deg c deg' k ↔
    ∀ i j, c.repr (φ (b i)) j ∈ 𝒜 (deg i + k - deg' j) := by
  refine ⟨fun h i => h _ _ (basis_isHomogeneous 𝒜 b deg i), fun h => ?_⟩
  have hφ : mapComponent 𝒜 b deg c deg' k φ = φ := b.ext fun i => by
    rw [mapComponent, b.constr_basis, component_eq_self 𝒜 (h i)]
  exact hφ ▸ mapComponent_isHomogeneous 𝒜 b deg c deg' k φ

variable {e deg''}

/-- The component of a linear map followed by a homogeneous one. -/
theorem comp_mapComponent {k : ℤ} {ψ : N →ₗ[R] P} (hψ : ψ.IsHomogeneous 𝒜 c deg' e deg'' k) (l : ℤ)
    (φ : M →ₗ[R] N) : ψ ∘ₗ mapComponent 𝒜 b deg c deg' l φ =
      mapComponent 𝒜 b deg e deg'' (l + k) (ψ ∘ₗ φ) :=
  b.ext fun i => by
    rw [LinearMap.comp_apply, mapComponent, mapComponent, b.constr_basis, b.constr_basis,
      map_component 𝒜 hψ, LinearMap.comp_apply, add_assoc]

/-- The component of a linear map preceded by a homogeneous one. -/
theorem mapComponent_comp {k : ℤ} {φ : M →ₗ[R] N} (hφ : φ.IsHomogeneous 𝒜 b deg c deg' k) (l : ℤ)
    (ψ : N →ₗ[R] P) : mapComponent 𝒜 c deg' e deg'' l ψ ∘ₗ φ =
      mapComponent 𝒜 b deg e deg'' (k + l) (ψ ∘ₗ φ) :=
  b.ext fun i => by
    rw [LinearMap.comp_apply, mapComponent_apply 𝒜 e deg''
      (hφ _ _ (basis_isHomogeneous 𝒜 b deg i)), mapComponent, b.constr_basis, LinearMap.comp_apply,
      add_assoc]

end Map

end Component

variable {𝒜} {δ : ℤ} {w : R}

/-- The components of degree `-δ` of a homotopy between two maps of graded factorizations form a
homotopy. -/
theorem homotopic_of_homotopy [GradedRing 𝒜] {M N : GradedMatrixFactorization.{v} 𝒜 δ w}
    {f g : M ⟶ N} (h : Duplex.Homotopy f.1 g.1) : GradedMatrixFactorization.homotopic f g := by
  refine ⟨⟨mapComponent 𝒜 M.basis₀ M.deg₀ N.basis₁ N.deg₁ (-δ) h.h₀,
    mapComponent 𝒜 M.basis₁ M.deg₁ N.basis₀ N.deg₀ (-δ) h.h₁, ?_, ?_⟩,
    mapComponent_isHomogeneous 𝒜 _ _ _ _ _ _, mapComponent_isHomogeneous 𝒜 _ _ _ _ _ _⟩
  · have hfg : (f.1.f₀ - g.1.f₀).IsHomogeneous 𝒜 M.basis₀ M.deg₀ N.basis₀ N.deg₀ 0 := by
      rw [sub_eq_add_neg]
      exact (f + -g).2.1
    rw [mapComponent_comp 𝒜 M.d₀_isHomogeneous, comp_mapComponent 𝒜 N.d₁_isHomogeneous,
      add_neg_cancel, neg_add_cancel, ← mapComponent_add, ← h.eq₀, mapComponent_eq_self 𝒜 hfg]
  · have hfg : (f.1.f₁ - g.1.f₁).IsHomogeneous 𝒜 M.basis₁ M.deg₁ N.basis₁ N.deg₁ 0 := by
      rw [sub_eq_add_neg]
      exact (f + -g).2.2
    rw [mapComponent_comp 𝒜 M.d₁_isHomogeneous, comp_mapComponent 𝒜 N.d₀_isHomogeneous,
      add_neg_cancel, neg_add_cancel, ← mapComponent_add, ← h.eq₁, mapComponent_eq_self 𝒜 hfg]

variable (𝒜 δ w) in
/-- The functor from graded factorizations to factorizations that forgets the gradings. -/
def forget : GradedMatrixFactorization.{v} 𝒜 δ w ⥤ MatrixFactorization.{v} R w where
  obj M := ⟨M.toDuplex, Module.Free.of_basis M.basis₀, Module.Free.of_basis M.basis₁⟩
  map f := ObjectProperty.homMk f.1

/-- **Homotopies of graded factorizations.** Two maps of graded factorizations are homotopic, by a
homotopy of degree `-δ`, exactly when they are homotopic as maps of factorizations. -/
theorem homotopic_forget_iff [GradedRing 𝒜] {M N : GradedMatrixFactorization.{v} 𝒜 δ w}
    (f g : M ⟶ N) :
    MatrixFactorization.homotopic ((forget 𝒜 δ w).map f) ((forget 𝒜 δ w).map g) ↔
      GradedMatrixFactorization.homotopic f g :=
  ⟨fun ⟨h⟩ => homotopic_of_homotopy h, fun ⟨h, _⟩ => ⟨h⟩⟩

end Published.Links.Factorization
