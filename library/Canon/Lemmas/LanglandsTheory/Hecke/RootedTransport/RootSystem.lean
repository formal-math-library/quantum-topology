import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootTable
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RootedPointFactor

/-!
# Chains with roots under given roots of all runs

Let every run of a chain have a square root of its relative determinant, and let some runs have
maps prescribed up to sign from the roots of a chain with roots.  The products of roots and the
prescribed maps form a table of squares, and solutions of the table are chains with roots under
these data.

## Main definitions

* `LanglandsTheory.Hecke.RunRoots`: square roots for all runs of a chain;
* `LanglandsTheory.Hecke.RootSolution`: a chain with roots under such data;
* `LanglandsTheory.Hecke.rootTable`: the table of squares;
* `LanglandsTheory.Hecke.solutionPoint`, `LanglandsTheory.Hecke.toTableSolution`: the two passages.
-/

noncomputable section



universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

section Semilinear

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {σ : R →+* S} {τ : S →+* T}
  {ν : R →+* T} {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module T P]

/-- A composite of semilinear maps over a composite of maps of rings. -/
def semilinearComp (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (h : ∀ r, ν r = τ (σ r)) : M →ₛₗ[ν] P where
  toFun x := g (f x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by rw [f.map_smulₛₗ, g.map_smulₛₗ, h]

@[simp]
theorem semilinearComp_apply (g : N →ₛₗ[τ] P) (f : M →ₛₗ[σ] N) (h : ∀ r, ν r = τ (σ r)) (x : M) :
    semilinearComp g f h x = g (f x) :=
  rfl

/-- A map of lines whose square is a spanning map spans. -/
theorem span_range_of_square {L : Type u} [AddCommGroup L] [Module R L] {L' : Type u}
    [AddCommGroup L'] [Module S L'] [Module.Invertible S N] [Module.Invertible S L']
    {s : M ⊗[R] M →ₗ[R] L} (hs : Function.Surjective s) {s' : N ⊗[S] N →ₗ[S] L'}
    (hs' : Function.Surjective s') {q : L →ₛₗ[σ] L'}
    (hq : Submodule.span S (Set.range q) = ⊤) {f : M →ₛₗ[σ] N}
    (h : ∀ x y, s' (f x ⊗ₜ f y) = q (s (x ⊗ₜ y))) :
    Submodule.span S (Set.range f) = ⊤ := by
  have hc : TensorProduct.lift (TensorProduct.curry s') = s' :=
    TensorProduct.ext' fun _ _ => rfl
  refine eq_top_of_pairing_mem_span (TensorProduct.curry s') (hc.symm ▸ hs') _ fun z => ?_
  refine Submodule.span_le.2 ?_ (hq ▸ Submodule.mem_top (x := z))
  rintro _ ⟨l, rfl⟩
  obtain ⟨t, rfl⟩ := hs l
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | tmul x y =>
    rw [← h]
    exact Submodule.apply_mem_map₂ _ (Submodule.subset_span ⟨x, rfl⟩)
      (Submodule.subset_span ⟨y, rfl⟩)

/-- Extended squares agree on squares of base changed elements. -/
theorem square_map_map {L : Type u} [AddCommGroup L] [Module R L] {L' : Type u}
    [AddCommGroup L'] [Module S L'] {f : M →ₛₗ[σ] N} {s : M ⊗[R] M →ₗ[R] L}
    {s' : N ⊗[S] N →ₗ[S] L'} {q : L →ₛₗ[σ] L'}
    (h : ∀ x y, s' (f x ⊗ₜ f y) = q (s (x ⊗ₜ y))) (z : M ⊗[R] M) :
    s' (TensorProduct.map f f z) = q (s z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add a b ha hb => simp only [LinearMap.map_add, ha, hb]
  | tmul x y => rw [TensorProduct.map_tmul, h]

end Semilinear

section RootSets

variable {ρ ρ' ρ'' : FactorisationOperation.{w}}

/-- Runs pull back functorially. -/
theorem comap_comap (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (D : RootSet ρ'') :
    RootSet.comap f (RootSet.comap g D) = RootSet.comap (f ≫ g) D :=
  RootSet.ext (Set.ext fun _ => FactorisationOperation.mem_inputsOver_comp.symm)

/-- Runs pull back to themselves along the identity. -/
theorem comap_id (D : RootSet ρ) : RootSet.comap (𝟙 ρ) D = D :=
  RootSet.isComap_id_iff.1 (RootSet.isComap_comap _ _)

/-- Along an isomorphism every run is the pull back of its pull back along the inverse. -/
theorem isComap_inv (o : ρ ⟶ ρ') [IsIso o] (D : RootSet ρ) :
    RootSet.IsComap o D (RootSet.comap (inv o) D) := by
  have h : D = RootSet.comap o (RootSet.comap (inv o) D) := by
    rw [comap_comap, IsIso.hom_inv_id, comap_id]
  exact congrArg RootSet.carrier h

/-- Along an isomorphism a run lies over one run. -/
theorem eq_of_isComap {o : ρ ⟶ ρ'} [IsIso o] {D : RootSet ρ} {E : RootSet ρ'}
    (h : RootSet.IsComap o D E) : E = RootSet.comap (inv o) D := by
  rw [h.eq_comap, comap_comap, IsIso.inv_hom_id, comap_id]

/-- An operation has finitely many runs. -/
theorem finite_rootSet (ρ : FactorisationOperation.{w}) : Finite (RootSet ρ) :=
  Finite.of_injective RootSet.carrier fun _ _ => RootSet.ext

end RootSets

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Square roots of the relative determinants of all runs of a chain. -/
structure RunRoots (c : ChainPoint.{u, w} X (hopfGroup k H)) : Type (max (u + 1) w) where
  /-- The line of a run. -/
  root (D : RootSet c.operation) : ModuleCat.{u} c.algebra
  invertible (D : RootSet c.operation) : Module.Invertible c.algebra (root D)
  /-- The identification of the square of a line. -/
  square (D : RootSet c.operation) : c.SquareMap D (root D)
  square_bijective (D : RootSet c.operation) : Function.Bijective (square D)

/-- The identification of the lines of equal runs. -/
def RunRoots.cast {c : ChainPoint.{u, w} X (hopfGroup k H)} (Q : RunRoots c)
    {D D' : RootSet c.operation} (e : D = D') : Q.root D →ₗ[c.algebra] Q.root D' :=
  (eqToHom (congrArg Q.root e)).hom

instance {c : ChainPoint.{u, w} X (hopfGroup k H)} (Q : RunRoots c) (D : RootSet c.operation) :
    Module.Invertible c.algebra (Q.root D) :=
  Q.invertible D

variable {c : ChainPoint.{u, w} X (hopfGroup k H)} (Q : RunRoots c)
  (v : RootedChainPoint.{u, w} k H X) {P : Type} (a : P → RootSet v.chain.operation)
  (b : P → RootSet c.operation) (σ₀ : v.chain.algebra ⟶ c.algebra)
  (θ₀ : ∀ p, v.chain.RunDet (a p) →ₛₗ[σ₀.hom.toRingHom] c.RunDet (b p))

/-- A chain with roots under the roots of the runs of a chain and under prescribed roots of some
of them. -/
structure RootSolution where
  /-- The chain with roots. -/
  point : RootedChainPoint.{u, w} k H X
  /-- The morphism of chains. -/
  hom : ChainPoint.Hom c point.chain
  isIso : IsIso hom.operation
  /-- The maps of the roots of runs. -/
  root {D : RootSet c.operation} {E : RootSet point.chain.operation}
    (h : RootSet.IsComap hom.operation D E) : Q.root D →ₛₗ[hom.map.hom.toRingHom] point.root E
  root_square {D : RootSet c.operation} {E : RootSet point.chain.operation}
    (h : RootSet.IsComap hom.operation D E) :
    ∀ x y, ChainPoint.IsRunPushed hom h (Q.square D (x ⊗ₜ y)) (point.square E (root h x ⊗ₜ root h y))
  /-- The maps of the prescribed roots. -/
  extra {p : P} {E : RootSet point.chain.operation}
    (h : RootSet.IsComap hom.operation (b p) E) :
    v.root (a p) →ₛₗ[(σ₀ ≫ hom.map).hom.toRingHom] point.root E
  extra_square {p : P} {E : RootSet point.chain.operation}
    (h : RootSet.IsComap hom.operation (b p) E) (x y : v.root (a p)) :
    ChainPoint.IsRunPushed hom h (θ₀ p (v.square (a p) (x ⊗ₜ y)))
      (point.square E (extra h x ⊗ₜ extra h y))
  extra_mul {p q r : P} {E₁ E₂ E₃ : RootSet point.chain.operation}
    (h₁ : RootSet.IsComap hom.operation (b p) E₁) (h₂ : RootSet.IsComap hom.operation (b q) E₂)
    (h₃ : RootSet.IsComap hom.operation (b r) E₃) (ha : RootSet.IsSplit (a p) (a q) (a r))
    (he : RootSet.IsSplit E₁ E₂ E₃) (x : v.root (a p)) (y : v.root (a q)) :
    extra h₃ (v.mul ha (x ⊗ₜ y)) = point.mul he (extra h₁ x ⊗ₜ extra h₂ y)

variable {Q v a b σ₀ θ₀}

/-- A morphism of chains with roots carries one solution to another. -/
def RootSolution.Carries (s s' : RootSolution Q v a b σ₀ θ₀) (χ : s.point ⟶ s'.point) : Prop :=
  ChainPoint.Hom.comp s.hom (RootedChainPoint.Hom.chain χ) = s'.hom ∧
    (∀ {D : RootSet c.operation} {E : RootSet s.point.chain.operation}
      {E' : RootSet s'.point.chain.operation} (h : RootSet.IsComap s.hom.operation D E)
      (h' : RootSet.IsComap s'.hom.operation D E')
      (g : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation E E') (x : Q.root D),
      χ.root g (s.root h x) = s'.root h' x) ∧
    ∀ {p : P} {E : RootSet s.point.chain.operation} {E' : RootSet s'.point.chain.operation}
      (h : RootSet.IsComap s.hom.operation (b p) E)
      (h' : RootSet.IsComap s'.hom.operation (b p) E')
      (g : RootSet.IsComap (RootedChainPoint.Hom.chain χ).operation E E') (x : v.root (a p)),
      χ.root g (s.extra h x) = s'.extra h' x

variable
  (hinv : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hmul : ∀ (A : ChainPoint.{u, w} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃),
    ∃ m : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃,
      Function.Bijective m ∧ ∀ x₁ x₂ x₃, A.IsRunComposite h x₁ x₂ x₃ ↔ x₃ = m (x₁ ⊗ₜ x₂))
  (hcomp : ∀ {A B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃},
    ChainPoint.IsRunPushed f h₁ x₁ y₁ → ChainPoint.IsRunPushed f h₂ x₂ y₂ →
      ChainPoint.IsRunPushed f h₃ x₃ y₃ → A.IsRunComposite h x₁ x₂ x₃ →
        B.IsRunComposite h' y₁ y₂ y₃)

section Table

variable (v a σ₀) in
/-- The base change of the prescribed root to the algebra of the chain. -/
def baseRoot (p : P) : ModuleCat.{u} c.algebra :=
  have := v.invertible (a p)
  (exists_baseChange_line σ₀.hom.toRingHom (v.root (a p))).choose

variable (v a σ₀) in
/-- The map to the base change of the prescribed root. -/
def baseRootMap (p : P) : v.root (a p) →ₛₗ[σ₀.hom.toRingHom] baseRoot v a σ₀ p :=
  have := v.invertible (a p)
  (exists_baseChange_line σ₀.hom.toRingHom (v.root (a p))).choose_spec.choose

theorem invertible_baseRoot (p : P) : Module.Invertible c.algebra (baseRoot v a σ₀ p) :=
  have := v.invertible (a p)
  (exists_baseChange_line σ₀.hom.toRingHom (v.root (a p))).choose_spec.choose_spec.1

theorem span_baseRootMap (p : P) :
    Submodule.span c.algebra (Set.range (baseRootMap v a σ₀ p)) = ⊤ :=
  have := v.invertible (a p)
  (exists_baseChange_line σ₀.hom.toRingHom (v.root (a p))).choose_spec.choose_spec.2

variable (θ₀) in
/-- The prescribed square on the base change. -/
theorem exists_baseSquare (p : P) :
    ∃ g : baseRoot v a σ₀ p ⊗[c.algebra] baseRoot v a σ₀ p →ₗ[c.algebra] c.RunDet (b p),
      ∀ x y, g (baseRootMap v a σ₀ p x ⊗ₜ baseRootMap v a σ₀ p y) =
        θ₀ p (v.square (a p) (x ⊗ₜ y)) :=
  have := v.invertible (a p)
  have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p
  exists_tensor_extension (span_baseRootMap p) (span_baseRootMap p) (v.square (a p)) (θ₀ p)

/-- The product of prescribed roots on the base changes. -/
theorem exists_baseMul {p q r : P} (ha : RootSet.IsSplit (a p) (a q) (a r)) :
    ∃ g : baseRoot v a σ₀ p ⊗[c.algebra] baseRoot v a σ₀ q →ₗ[c.algebra] baseRoot v a σ₀ r,
      ∀ x y, g (baseRootMap v a σ₀ p x ⊗ₜ baseRootMap v a σ₀ q y) =
        baseRootMap v a σ₀ r (v.mul ha (x ⊗ₜ y)) :=
  have := v.invertible (a p)
  have := v.invertible (a q)
  have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) p
  have := invertible_baseRoot (σ₀ := σ₀) (v := v) (a := a) q
  exists_tensor_extension (span_baseRootMap p) (span_baseRootMap q) (v.mul ha)
    (baseRootMap v a σ₀ r)

variable (Q θ₀) in
/-- The squares of the products of roots and of the prescribed maps. -/
@[reducible] def rootTable [Finite P] : RootTable c.algebra where
  Index := RootSet c.operation
  finite := finite_rootSet _
  line := Q.root
  invertible := Q.invertible
  Split D₁ D₂ D₃ := RootSet.IsSplit D₁ D₂ D₃
  mulSquare {D₁ D₂ D₃} h :=
    ((LinearEquiv.ofBijective (Q.square D₃) (Q.square_bijective D₃)).symm.toLinearMap ∘ₗ
      (hmul c h).choose) ∘ₗ TensorProduct.map (Q.square D₁) (Q.square D₂) ∘ₗ
        (TensorProduct.tensorTensorTensorComm c.algebra _ _ _ _).toLinearMap
  Extra := P
  finiteExtra := inferInstance
  target := b
  source := baseRoot v a σ₀
  invertibleSource := invertible_baseRoot
  extraSquare p := (LinearEquiv.ofBijective (Q.square (b p))
    (Q.square_bijective (b p))).symm.toLinearMap ∘ₗ (exists_baseSquare θ₀ p).choose
  ExtraSplit p q r :=
    RootSet.IsSplit (a p) (a q) (a r) ∧ RootSet.IsSplit (b p) (b q) (b r)
  split_target h := h.2
  sourceMul h := (exists_baseMul h.1).choose

variable [Finite P]

/-- The square of the square of a product of roots. -/
theorem square_mulSquare {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (x₁ y₁ : Q.root D₁) (x₂ y₂ : Q.root D₂) :
    Q.square D₃ ((rootTable Q θ₀ hmul).mulSquare h ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂))) =
      (hmul c h).choose (Q.square D₁ (x₁ ⊗ₜ y₁) ⊗ₜ Q.square D₂ (x₂ ⊗ₜ y₂)) :=
  (LinearEquiv.ofBijective (Q.square D₃) (Q.square_bijective D₃)).apply_symm_apply _

/-- The square of the square of a prescribed map. -/
theorem square_extraSquare (p : P) (x y : v.root (a p)) :
    Q.square (b p) ((rootTable Q θ₀ hmul).extraSquare p
      (baseRootMap v a σ₀ p x ⊗ₜ baseRootMap v a σ₀ p y)) = θ₀ p (v.square (a p) (x ⊗ₜ y)) :=
  ((LinearEquiv.ofBijective (Q.square (b p)) (Q.square_bijective (b p))).apply_symm_apply _).trans
    ((exists_baseSquare θ₀ p).choose_spec x y)

/-- The product of prescribed roots in the table. -/
theorem sourceMul_baseRootMap {p q r : P} (h : (rootTable Q θ₀ hmul).ExtraSplit p q r)
    (x : v.root (a p)) (y : v.root (a q)) :
    (rootTable Q θ₀ hmul).sourceMul h (baseRootMap v a σ₀ p x ⊗ₜ baseRootMap v a σ₀ q y) =
      baseRootMap v a σ₀ r (v.mul h.1 (x ⊗ₜ y)) :=
  (exists_baseMul h.1).choose_spec x y

end Table

section OfSolution


/-- The chain pushed to an algebra, with the same operation. -/
abbrev pushed (c : ChainPoint.{u, w} X (hopfGroup k H)) {S : CommAlgCat.{u} k}
    (τ : c.algebra ⟶ S) : ChainPoint.{u, w} X (hopfGroup k H) :=
  LanglandsSpectral.ChainPoint.push c (𝟙 c.operation) τ


/-- The morphism to the chain pushed to an algebra, with the same operation. -/
abbrev pushHom (c : ChainPoint.{u, w} X (hopfGroup k H)) {S : CommAlgCat.{u} k}
    (τ : c.algebra ⟶ S) :
    ChainPoint.Hom c (pushed c τ) :=
  LanglandsSpectral.ChainPoint.toPush c (𝟙 c.operation) τ

variable [Finite P] {S : CommAlgCat.{u} k} {τ : c.algebra ⟶ S}
  (sol : (rootTable Q θ₀ hmul).Solution (S := (pushed c τ).algebra) (pushHom c τ).map)

include hpush in
/-- The squares of the lines of a solution. -/
theorem exists_solutionSquare (D : RootSet c.operation) :
    ∃ g : (pushed c τ).SquareMap D (sol.line D),
      ∀ x y, ChainPoint.IsRunPushed (pushHom c τ) (RootSet.isComap_id_iff.2 rfl)
        (Q.square D (x ⊗ₜ y)) (g (sol.base D x ⊗ₜ sol.base D y)) := by
  have := sol.invertible
  obtain ⟨p, -, hp⟩ := hpush (pushHom c τ) (D := D) (E := D) (RootSet.isComap_id_iff.2 rfl)
  obtain ⟨g, hg⟩ := exists_tensor_extension (sol.span_base D) (sol.span_base D) (Q.square D) p
  exact ⟨g, fun x y => (hp _ _).2 (hg x y)⟩

/-- The squares of the lines of a solution. -/
def solutionSquare (D : RootSet c.operation) :
    (pushed c τ).SquareMap D (sol.line D) :=
  (exists_solutionSquare hpush hmul sol D).choose

include hinv in
/-- The squares of the lines of a solution are bijective. -/
theorem bijective_solutionSquare (D : RootSet c.operation) :
    Function.Bijective (solutionSquare hpush hmul sol D) := by
  have := sol.invertible
  have : Module.Invertible (pushed c τ).algebra
      ((pushed c τ).RunDet D) :=
    hinv (pushed c τ) D
  obtain ⟨p, hp, hp'⟩ := hpush (pushHom c τ) (D := D) (E := D) (RootSet.isComap_id_iff.2 rfl)
  exact bijective_of_tensor_extension (Q.square_bijective D).surjective hp fun x y =>
    (hp' _ _).1 ((exists_solutionSquare hpush hmul sol D).choose_spec x y)

include hcomp in
/-- The squares of the products of a solution are composites. -/
theorem isRunComposite_solution {D₁ D₂ D₃ : RootSet c.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ y₁ : Q.root D₁) (x₂ y₂ : Q.root D₂) :
    (pushed c τ).IsRunComposite h
      (solutionSquare hpush hmul sol D₁ (sol.base D₁ x₁ ⊗ₜ sol.base D₁ y₁))
      (solutionSquare hpush hmul sol D₂ (sol.base D₂ x₂ ⊗ₜ sol.base D₂ y₂))
      (solutionSquare hpush hmul sol D₃ (sol.mul h (sol.base D₁ x₁ ⊗ₜ sol.base D₂ x₂) ⊗ₜ
        sol.mul h (sol.base D₁ y₁ ⊗ₜ sol.base D₂ y₂))) := by
  have hs := fun D => (exists_solutionSquare hpush hmul sol D).choose_spec
  refine hcomp (pushHom c τ) (RootSet.isComap_id_iff.2 rfl) (RootSet.isComap_id_iff.2 rfl)
    (RootSet.isComap_id_iff.2 rfl) h h (hs D₁ x₁ y₁) (hs D₂ x₂ y₂) ?_
    (((hmul c h).choose_spec.2 _ _ _).2 rfl)
  rw [← square_mulSquare (θ₀ := θ₀) hmul h x₁ y₁ x₂ y₂]
  obtain ⟨p, -, hp⟩ := hpush (pushHom c τ) (D := D₃) (E := D₃) (RootSet.isComap_id_iff.2 rfl)
  refine (hp _ _).2 ?_
  rw [show sol.mul h (sol.base D₁ x₁ ⊗ₜ sol.base D₂ x₂) ⊗ₜ[(pushed c τ).algebra]
      sol.mul h (sol.base D₁ y₁ ⊗ₜ sol.base D₂ y₂) = _ from
    sol.mul_square h (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂)]
  exact square_map_map (fun x y => (hp _ _).1 (hs D₃ x y)) _

include hcomp in
/-- The square of a product of a solution is the composite of the squares. -/
theorem square_mul_solution {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {cQ : (pushed c τ).RunDet D₁ ⊗[(pushed c τ).algebra]
      (pushed c τ).RunDet D₂ →ₗ[(pushed c τ).algebra]
      (pushed c τ).RunDet D₃}
    (hcQ : ∀ x₁ x₂ x₃, (pushed c τ).IsRunComposite h
      x₁ x₂ x₃ ↔ x₃ = cQ (x₁ ⊗ₜ x₂)) :
    (solutionSquare hpush hmul sol D₃).comp (TensorProduct.map (sol.mul h) (sol.mul h)) =
      cQ.comp ((TensorProduct.map (solutionSquare hpush hmul sol D₁)
        (solutionSquare hpush hmul sol D₂)).comp
          (TensorProduct.tensorTensorTensorComm (pushed c τ).algebra
          (sol.line D₁) (sol.line D₂) (sol.line D₁) (sol.line D₂)).toLinearMap) := by
  have := sol.invertible
  refine tensor_ext_of_span (span_range_tensorMap (sol.span_base D₁) (sol.span_base D₂))
    (span_range_tensorMap (sol.span_base D₁) (sol.span_base D₂)) fun u w => ?_
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul a₁ a₂ =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul b₁ b₂ =>
      exact (hcQ _ _ _).1 (isRunComposite_solution hpush hmul hcomp sol h a₁ b₁ a₂ b₂)

include hinv hpush hcomp in
/-- The products of a solution are bijective. -/
theorem bijective_solutionMul {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    Function.Bijective (sol.mul h) := by
  have := sol.invertible
  have : Module.Invertible (pushed c τ).algebra
      ((pushed c τ).RunDet D₃) :=
    hinv (pushed c τ) D₃
  obtain ⟨cQ, hcQb, hcQ⟩ := hmul (pushed c τ) h
  have key := square_mul_solution hpush hmul hcomp sol h hcQ
  have hb := fun D => bijective_solutionSquare hinv hpush hmul sol D
  have hsurj : Function.Surjective ((solutionSquare hpush hmul sol D₃).comp
      (TensorProduct.map (sol.mul h) (sol.mul h))) := by
    rw [key]
    exact hcQb.surjective.comp ((TensorProduct.map_surjective (hb D₁).surjective
      (hb D₂).surjective).comp (LinearEquiv.surjective _))
  refine Module.Invertible.bijective_of_surjective (R := (pushed c τ).algebra)
    (LinearMap.range_eq_top.1 ?_)
  refine eq_top_of_pairing_mem_span (TensorProduct.curry (solutionSquare hpush hmul sol D₃))
    ?_ _ fun z => ?_
  · rw [show TensorProduct.lift (TensorProduct.curry (solutionSquare hpush hmul sol D₃)) =
      solutionSquare hpush hmul sol D₃ from TensorProduct.ext' fun _ _ => rfl]
    exact (hb D₃).surjective
  obtain ⟨y, rfl⟩ := hsurj z
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact zero_mem _
  | add a b ha hb => simp only [map_add]; exact add_mem ha hb
  | tmul u w => exact Submodule.apply_mem_map₂ _ ⟨u, rfl⟩ ⟨w, rfl⟩

/-- The products of a solution are associative. -/
theorem isAssociativeMul_solution {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet c.operation}
    (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂) (h : RootSet.IsSplit D₁₂ D₃ D)
    (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃) (h' : RootSet.IsSplit D₁ D₂₃ D) :
    ChainPoint.IsAssociativeMul (sol.mul h₁₂) (sol.mul h) (sol.mul h₂₃) (sol.mul h') := by
  have := sol.invertible
  intro x y z
  have key : (sol.mul h).comp (TensorProduct.map (sol.mul h₁₂) LinearMap.id) =
      (sol.mul h').comp ((TensorProduct.map LinearMap.id (sol.mul h₂₃)).comp
        (TensorProduct.assoc (pushed c τ).algebra (sol.line D₁) (sol.line D₂)
          (sol.line D₃)).toLinearMap) := by
    refine tensor_ext_of_span (span_range_tensorMap (sol.span_base D₁) (sol.span_base D₂))
      (sol.span_base D₃) fun u c => ?_
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.zero_tmul]
    | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
    | tmul a b => exact sol.mul_assoc h₁₂ h h₂₃ h' a b c
  exact LinearMap.congr_fun key ((x ⊗ₜ y) ⊗ₜ z)

/-- The products of a solution are symmetric. -/
theorem isSwappedMul_solution {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit D₂ D₁ D₃) : ChainPoint.IsSwappedMul (sol.mul h) (sol.mul h') := by
  have := sol.invertible
  intro x y
  have key : (sol.mul h').comp (TensorProduct.comm (pushed c τ).algebra
      (sol.line D₁) (sol.line D₂)).toLinearMap =
      sol.mul h :=
    tensor_ext_of_span (sol.span_base D₁) (sol.span_base D₂) fun a b => sol.mul_comm h h' a b
  exact LinearMap.congr_fun key (x ⊗ₜ y)

include hcomp in
/-- The products of a solution square to composites. -/
theorem isSquareMul_solution {D₁ D₂ D₃ : RootSet c.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    (pushed c τ).IsSquareMul h
      (solutionSquare hpush hmul sol D₁) (solutionSquare hpush hmul sol D₂)
      (solutionSquare hpush hmul sol D₃) (sol.mul h) := by
  obtain ⟨cQ, -, hcQ⟩ := hmul (pushed c τ) h
  intro x₁ y₁ x₂ y₂
  exact (hcQ _ _ _).2 (LinearMap.congr_fun (square_mul_solution hpush hmul hcomp sol h hcQ)
    ((x₁ ⊗ₜ x₂) ⊗ₜ (y₁ ⊗ₜ y₂)))

/-- The chain with roots of a solution of the table. -/
def solutionPoint : RootedChainPoint.{u, w} k H X where
  chain := pushed c τ
  root := sol.line
  invertible := sol.invertible
  square := solutionSquare hpush hmul sol
  square_bijective := bijective_solutionSquare hinv hpush hmul sol
  mul h := sol.mul h
  mul_bijective h := bijective_solutionMul hinv hpush hmul hcomp sol h
  square_mul h := isSquareMul_solution hpush hmul hcomp sol h
  mul_mul h₁₂ h h₂₃ h' := isAssociativeMul_solution hmul sol h₁₂ h h₂₃ h'
  mul_swap h h' := isSwappedMul_solution hmul sol h h'

end OfSolution

end LanglandsTheory.Hecke
