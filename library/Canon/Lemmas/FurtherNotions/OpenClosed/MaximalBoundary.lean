/-
Maximal categories of boundary conditions.
-/
import Canon.Lemmas.Frobenius.OpenClosed.BoundaryKaroubi
import Canon.Lemmas.TensorCat.MatCompletion

/-!
# Maximal categories of boundary conditions

An open-closed theory has a maximal category of boundary conditions when every object of every
enlargement of this category is isomorphic to one of the category's own (Moore–Segal, §2.5). The predicate
`OpenClosed.BoundaryTheory.IsMaximal` asks besides for a zero object, finite direct sums and split
idempotents. These come for free: a theory extends to the formal direct sums of its boundary
conditions and to the images of idempotents, so a category without proper enlargement has them
already.

## Main statements

* `FurtherNotions.BoundaryMaximal.directSums`: the theory on formal direct sums.
* `FurtherNotions.BoundaryMaximal.hasFiniteBiproducts_of_extension`: without proper enlargement, finite
  direct sums exist.
* `FurtherNotions.BoundaryMaximal.isMaximal_iff`: a category of boundary conditions is maximal exactly
  when it has no proper enlargement.
-/

open CategoryTheory Limits Module OpenClosed

universe u v u₁ w

noncomputable section

namespace FurtherNotions.BoundaryMaximal

attribute [local instance] TensorCat.matCompletionLinear

variable {k : Type u₁} [Field k]

/-- The trace of an endomorphism of a finite product is the sum of the traces of its diagonal
blocks. -/
theorem trace_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (W : ι → Type*)
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (W i)]
    (f : (∀ i, W i) →ₗ[k] ∀ i, W i) :
    LinearMap.trace k _ f =
      ∑ i, LinearMap.trace k (W i) (LinearMap.proj i ∘ₗ f ∘ₗ LinearMap.single k W i) := by
  have h : f = ∑ i, (f ∘ₗ LinearMap.single k W i) ∘ₗ LinearMap.proj i := by
    refine LinearMap.ext fun x => ?_
    conv_lhs => rw [← Finset.univ_sum_single x]
    simp [LinearMap.sum_apply]
  conv_lhs => rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _

variable {C : CommFrobeniusAlgebra.{u₁, w} k} {B : Type u} [Category.{v} B] [Preadditive B]
  [Linear k B]

/-- Morphisms of formal direct sums are families of matrix entries. -/
def entries (M N : Mat_ B) : (M ⟶ N) ≃ₗ[k] ∀ (i : M.ι) (j : N.ι), M.X i ⟶ N.X j where
  toFun f := f
  invFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- One matrix entry of a morphism of formal direct sums. -/
def entry {M N : Mat_ B} (i : M.ι) (j : N.ι) : (M ⟶ N) →ₗ[k] (M.X i ⟶ N.X j) where
  toFun f := f i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (T : BoundaryTheory C B)

open scoped Classical in
/-- The trace of `η ↦ ψ ≫ η ≫ χ` on the morphisms of formal direct sums. -/
theorem trace_comp_comp (M N : Mat_ B) (ψ : M ⟶ M) (χ : N ⟶ N) :
    LinearMap.trace k (M ⟶ N) (Linear.leftComp k N ψ ∘ₗ Linear.rightComp k M χ) =
      C.form ((∑ j, T.adjoint (N.X j) (χ j j)) * ∑ i, T.adjoint (M.X i) (ψ i i)) := by
  have := T.finite
  rw [← LinearMap.trace_conj' _ (entries M N), trace_pi]
  simp_rw [trace_pi]
  rw [Finset.sum_mul_sum, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← T.boundaryHyp.trace_comp_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  let η : M ⟶ N := Pi.single i (Pi.single j x)
  change ∑ i', ψ i i' ≫ ∑ j', η i' j' ≫ χ j' j = ψ i i ≫ x ≫ χ j j
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [η]
  · intro j' _ hj
    simp [η, hj]
  · simp
  · intro i' _ hi
    simp [η, hi]
  · simp

/-- Given the other axioms, the Cardy condition follows from the formula for the trace of
`η ↦ ψ ≫ η ≫ χ`. -/
theorem cardy_of_trace {B' : Type*} [Category* B'] [Preadditive B'] [Linear k B']
    (θ : ∀ a : B', (a ⟶ a) →ₗ[k] k)
    (comm : ∀ (a b : B') (ψ : a ⟶ b) (φ : b ⟶ a), θ a (ψ ≫ φ) = θ b (φ ≫ ψ))
    (nondeg : ∀ (a b : B') (ψ : a ⟶ b), (∀ φ : b ⟶ a, θ a (ψ ≫ φ) = 0) → ψ = 0)
    (ι : ∀ a : B', C →ₐ[k] End a) (adj : ∀ a : B', (a ⟶ a) →ₗ[k] C)
    (spec : ∀ (a : B') (ψ : a ⟶ a) (c : C), C.form (adj a ψ * c) = θ a (ψ ≫ ι a c))
    (htr : ∀ (a b : B') (ψ : a ⟶ a) (χ : b ⟶ b),
      LinearMap.trace k (a ⟶ b) (Linear.leftComp k b ψ ∘ₗ Linear.rightComp k a χ) =
        C.form (adj b χ * adj a ψ))
    (a b : B') (n : ℕ) (e : Basis (Fin n) k (a ⟶ b)) (e' : Basis (Fin n) k (b ⟶ a))
    (h : ∀ μ ν, θ b (e' ν ≫ e μ) = if μ = ν then 1 else 0) (ψ : a ⟶ a) :
    ∑ μ, e' μ ≫ ψ ≫ e μ = ι b (adj a ψ) := by
  have hrepr : ∀ η μ, e.repr η μ = θ b (e' μ ≫ η) := fun η μ => by
    conv_rhs => rw [← e.sum_repr η, Preadditive.comp_sum, map_sum]
    simp [h]
  refine sub_eq_zero.1 (nondeg _ _ _ fun χ => ?_)
  rw [Preadditive.sub_comp, map_sub, sub_eq_zero, comm b b (ι b (adj a ψ)), ← spec, ← htr,
    LinearMap.trace_eq_matrix_trace k e, Matrix.trace, Preadditive.sum_comp, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [LinearMap.toMatrix_apply, hrepr]

open scoped Classical in
/-- The diagonal matrix of a family of endomorphisms. -/
def diagonal (M : Mat_ B) (f : ∀ i, M.X i ⟶ M.X i) : M ⟶ M :=
  fun i => Pi.single i (f i)

omit [Linear k B] in
/-- The diagonal entries of a diagonal matrix. -/
theorem diagonal_apply_self (M : Mat_ B) (f : ∀ i, M.X i ⟶ M.X i) (i : M.ι) :
    diagonal M f i i = f i := by
  simp [diagonal]

omit [Linear k B] in
/-- A diagonal matrix composes from the left row by row. -/
theorem diagonal_comp {M N : Mat_ B} (f : ∀ i, M.X i ⟶ M.X i) (g : M ⟶ N) (i : M.ι) (j : N.ι) :
    (diagonal M f ≫ g) i j = f i ≫ g i j := by
  classical
  change ∑ l, diagonal M f i l ≫ g l j = _
  rw [Finset.sum_eq_single i]
  · simp [diagonal]
  · intro l _ hl
    simp [diagonal, hl]
  · simp

omit [Linear k B] in
/-- A diagonal matrix composes from the right column by column. -/
theorem comp_diagonal {M N : Mat_ B} (g : M ⟶ N) (f : ∀ j, N.X j ⟶ N.X j) (i : M.ι) (j : N.ι) :
    (g ≫ diagonal N f) i j = g i j ≫ f j := by
  classical
  change ∑ l, g i l ≫ diagonal N f l j = _
  rw [Finset.sum_eq_single j]
  · simp [diagonal]
  · intro l _ hl
    simp [diagonal, hl.symm]
  · simp

omit [Linear k B] in
/-- The diagonal matrix of identities is the identity. -/
theorem diagonal_id (M : Mat_ B) : diagonal M (fun i => 𝟙 (M.X i)) = 𝟙 M := by
  ext i j
  have := diagonal_comp (fun i => 𝟙 (M.X i)) (𝟙 M) i j
  rwa [Category.comp_id, Category.id_comp] at this

omit [Linear k B] in
/-- Diagonal matrices add entry by entry. -/
theorem diagonal_add (M : Mat_ B) (f g : ∀ i, M.X i ⟶ M.X i) :
    diagonal M (fun i => f i + g i) = diagonal M f + diagonal M g := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact congrFun (Pi.single_add (f := fun j => M.X i ⟶ M.X j) i (f i) (g i)) j

/-- Scalars multiply the entries of a diagonal matrix. -/
theorem diagonal_smul (M : Mat_ B) (r : k) (f : ∀ i, M.X i ⟶ M.X i) :
    diagonal M (fun i => r • f i) = r • diagonal M f := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  exact congrFun (Pi.single_smul (f := fun j => M.X i ⟶ M.X j) i r (f i)) j

omit [Linear k B] in
/-- Diagonal matrices compose entry by entry. -/
theorem diagonal_comp_diagonal (M : Mat_ B) (f g : ∀ i, M.X i ⟶ M.X i) :
    diagonal M f ≫ diagonal M g = diagonal M fun i => f i ≫ g i := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  rw [diagonal_comp]
  by_cases h : i = j
  · subst h
    simp [diagonal]
  · simp [diagonal, Pi.single_eq_of_ne (Ne.symm h)]

/-- The closed-to-open map of a formal direct sum: the diagonal matrices. -/
def sumToEnd (M : Mat_ B) : C →ₐ[k] End M :=
  AlgHom.ofLinearMap
    { toFun := fun c => diagonal M fun i => T.toEnd (M.X i) c
      map_add' := fun c d => by
        simp only [map_add]
        exact diagonal_add M _ _
      map_smul' := fun r c => by
        simp only [map_smul]
        exact diagonal_smul M r _ }
    (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one]
      exact diagonal_id M)
    fun c d => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul]
      exact (diagonal_comp_diagonal M _ _).symm

/-- The closed-to-open map of a formal direct sum, evaluated. -/
theorem sumToEnd_apply (M : Mat_ B) (c : C) :
    sumToEnd T M c = diagonal M fun i => T.toEnd (M.X i) c := rfl

/-- A boundary theory extends to the formal direct sums of its boundary conditions: the trace of
a matrix of open states is the sum of the traces of its diagonal entries. -/
def directSums : BoundaryTheory C (Mat_ B) :=
  let θ : ∀ M : Mat_ B, (M ⟶ M) →ₗ[k] k := fun M => ∑ i, T.boundaryTrace (M.X i) ∘ₗ entry i i
  let adj : ∀ M : Mat_ B, (M ⟶ M) →ₗ[k] C := fun M => ∑ i, T.adjoint (M.X i) ∘ₗ entry i i
  have hθ : ∀ (M : Mat_ B) (f : M ⟶ M), θ M f = ∑ i, T.boundaryTrace (M.X i) (f i i) :=
    fun M f => LinearMap.sum_apply _ _ _
  have hadj : ∀ (M : Mat_ B) (f : M ⟶ M), adj M f = ∑ i, T.adjoint (M.X i) (f i i) :=
    fun M f => LinearMap.sum_apply _ _ _
  have comm : ∀ (M N : Mat_ B) (ψ : M ⟶ N) (φ : N ⟶ M), θ M (ψ ≫ φ) = θ N (φ ≫ ψ) :=
    fun M N ψ φ => by
      rw [hθ, hθ]
      change ∑ i, T.boundaryTrace (M.X i) (∑ j, ψ i j ≫ φ j i) =
        ∑ j, T.boundaryTrace (N.X j) (∑ i, φ j i ≫ ψ i j)
      simp_rw [map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        T.boundaryTrace_comm _ _ _ _
  have nondeg : ∀ (M N : Mat_ B) (ψ : M ⟶ N), (∀ φ : N ⟶ M, θ M (ψ ≫ φ) = 0) → ψ = 0 :=
    fun M N ψ h => by
      classical
      refine Mat_.hom_ext _ _ fun i j => ?_
      refine T.nondegenerate _ _ _ fun φ => ?_
      let η : N ⟶ M := Pi.single j (Pi.single i φ)
      have h0 := h η
      rw [hθ] at h0
      change ∑ l, T.boundaryTrace (M.X l) (∑ m, ψ l m ≫ η m l) = 0 at h0
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at h0
      · simpa [η] using h0
      · intro m _ hm
        simp [η, hm]
      · simp
      · intro l _ hl
        refine (congrArg _ (Finset.sum_eq_zero fun m _ => ?_)).trans (map_zero _)
        by_cases hm : m = j
        · subst hm
          simp [η, hl]
        · simp [η, hm]
      · simp
  have spec : ∀ (M : Mat_ B) (ψ : M ⟶ M) (c : C),
      C.form (adj M ψ * c) = θ M (ψ ≫ sumToEnd T M c) :=
    fun M ψ c => by
      rw [hadj, hθ, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [T.adjoint_spec, sumToEnd_apply, comp_diagonal]
  { finite := fun M N =>
      have := T.finite
      Module.Finite.equiv (entries M N).symm
    boundaryTrace := θ
    boundaryTrace_comm := comm
    nondegenerate := nondeg
    toEnd := sumToEnd T
    central := fun M N c ψ => by
      refine Mat_.hom_ext _ _ fun i j => ?_
      rw [sumToEnd_apply, sumToEnd_apply, diagonal_comp, comp_diagonal, T.central]
    adjoint := adj
    adjoint_spec := spec
    cardy := cardy_of_trace θ comm nondeg (sumToEnd T) adj spec fun M N ψ χ => by
      rw [trace_comp_comp T, hadj, hadj] }

/-- The trace of a matrix of open states is the sum of the traces of its diagonal entries. -/
theorem directSums_boundaryTrace (M : Mat_ B) (f : M ⟶ M) :
    (directSums T).boundaryTrace M f = ∑ i, T.boundaryTrace (M.X i) (f i i) :=
  LinearMap.sum_apply _ _ _

section Induced

variable {B' : Type*} [Category.{v} B'] [Preadditive B'] [Linear k B'] {D : Type u} (F : D → B')

/-- A boundary theory gives one on every family of its boundary conditions. -/
def induced (T' : BoundaryTheory C B') : BoundaryTheory C (InducedCategory B' F) where
  finite X Y :=
    have := T'.finite (F X) (F Y)
    Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := Y)).symm
  boundaryTrace X := T'.boundaryTrace (F X) ∘ₗ
    (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := X)).toLinearMap
  boundaryTrace_comm _ _ ψ φ := T'.boundaryTrace_comm _ _ ψ.hom φ.hom
  nondegenerate _ _ _ h := InducedCategory.hom_ext <|
    T'.nondegenerate _ _ _ fun φ => h (InducedCategory.homMk φ)
  toEnd X := AlgHom.ofLinearMap
    ((InducedCategory.homLinearEquiv (R := k) (X := X) (Y := X)).symm.toLinearMap ∘ₗ
      (T'.toEnd (F X)).toLinearMap)
    (InducedCategory.hom_ext (map_one (T'.toEnd (F X))))
    fun c d => InducedCategory.hom_ext (map_mul (T'.toEnd (F X)) c d)
  central _ _ c ψ := InducedCategory.hom_ext (T'.central _ _ c ψ.hom)
  adjoint X := T'.adjoint (F X) ∘ₗ
    (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := X)).toLinearMap
  adjoint_spec _ ψ c := T'.adjoint_spec _ ψ.hom c
  cardy _ Y n e e' h ψ := InducedCategory.hom_ext <|
    (map_sum (InducedCategory.homLinearEquiv (R := k) (X := Y) (Y := Y)) _ _).trans <|
      T'.cardy _ _ n (e.map InducedCategory.homLinearEquiv)
        (e'.map InducedCategory.homLinearEquiv) h ψ.hom

end Induced

/-- Finite families of boundary conditions, as a category of formal direct sums in the universe
of `B`. -/
abbrev Families (B : Type u) [Category.{v} B] : Type u :=
  InducedCategory (Mat_ B) fun s : Σ n : ℕ, Fin n → B => (⟨Fin s.1, s.2⟩ : Mat_ B)

/-- One boundary condition as a family. -/
def single (B : Type u) [Category.{v} B] [Preadditive B] : B ⥤ Families B where
  obj b := ⟨1, fun _ => b⟩
  map f := ⟨fun _ _ => f⟩
  map_id b := InducedCategory.hom_ext <| Mat_.hom_ext _ _ fun i j => by
    obtain rfl := Subsingleton.elim i j
    exact (Mat_.id_apply_self _ i).symm
  map_comp f g := InducedCategory.hom_ext <| Mat_.hom_ext _ _ fun i j =>
    (Fin.sum_univ_one fun _ : Fin 1 => f ≫ g).symm

instance : (single B).Faithful where
  map_injective h := congrFun (congrFun (congrArg (·.hom) h) (0 : Fin 1)) (0 : Fin 1)

instance : (single B).Full where
  map_surjective {X Y} f := ⟨f.hom (0 : Fin 1) (0 : Fin 1), InducedCategory.hom_ext <|
    Mat_.hom_ext _ _ fun i j => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl⟩

/-- If `T` has no proper enlargement, every finite family of boundary conditions has a direct
sum. -/
theorem hasFiniteBiproducts_of_extension
    (hext : ∀ (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B']
      (T' : BoundaryTheory C B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful],
      T.IsRestriction T' F → F.EssSurj) : HasFiniteBiproducts B := by
  have : (single B).Additive := ⟨rfl⟩
  have : (single B).Linear k := ⟨fun _ _ => rfl⟩
  have hF := hext (Families B) (induced _ (directSums T)) (single B) ⟨fun a ψ => ?_, fun a c => ?_⟩
  · refine ⟨fun n => ⟨fun f => ?_⟩⟩
    obtain ⟨Y, ⟨i⟩⟩ := hF.mem_essImage (⟨n, f⟩ : Families B)
    let p : ∀ j, Y ⟶ f j := fun j => i.hom.hom (0 : Fin 1) j
    let q : ∀ j, f j ⟶ Y := fun j => i.inv.hom j (0 : Fin 1)
    have hqp : ∀ j j', q j ≫ p j' = (𝟙 (⟨Fin n, f⟩ : Mat_ B) : _ ⟶ _) j j' := fun j j' =>
      (Fin.sum_univ_one fun _ : Fin 1 => q j ≫ p j').symm.trans
        (congrFun (congrFun (congrArg (·.hom) i.inv_hom_id) j) j')
    have hpq : ∑ j, p j ≫ q j = 𝟙 Y :=
      (congrFun (congrFun (congrArg (·.hom) i.hom_inv_id) (0 : Fin 1)) (0 : Fin 1)).trans
        (Mat_.id_apply_self (⟨Fin 1, fun _ => Y⟩ : Mat_ B) (0 : Fin 1))
    exact hasBiproduct_of_total { pt := Y, π := p, ι := q, ι_π := hqp } hpq
  · exact (directSums_boundaryTrace T ⟨Fin 1, fun _ => a⟩ fun _ _ => ψ).trans
      (Fin.sum_univ_one fun _ => T.boundaryTrace a ψ)
  · refine InducedCategory.hom_ext <| Mat_.hom_ext _ _ fun i j => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact diagonal_apply_self (⟨Fin 1, fun _ => a⟩ : Mat_ B) (fun _ => T.toEnd a c) (0 : Fin 1)

/-- A category of boundary conditions is maximal exactly when it has no proper enlargement. -/
theorem isMaximal_iff : T.IsMaximal ↔
    ∀ (B' : Type u) [Category.{v} B'] [Preadditive B'] [Linear k B']
      (T' : BoundaryTheory C B') (F : B ⥤ B') [F.Additive] [F.Linear k] [F.Full] [F.Faithful],
      T.IsRestriction T' F → F.EssSurj := by
  refine ⟨fun h => h.essSurj_of_isRestriction, fun hext => ?_⟩
  have := hasFiniteBiproducts_of_extension T hext
  exact ⟨inferInstance, this, T.isIdempotentComplete_of_extension hext, hext⟩

end FurtherNotions.BoundaryMaximal
