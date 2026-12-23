import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRuns

/-!
# Chains with one line as their root

Over an operation without split runs, a line with its square identified with the algebra gives
roots of a chain whose relative determinants are identified with the algebra: the line itself at
every run.  A map of such chains keeping the scalars and a map of the lines keeping the pairing is
a morphism of chains with roots.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.1.

## Main definitions

* `LanglandsTheory.UnitSection.linedRooted`: the chain with that root.
* `LanglandsTheory.UnitSection.linedRootedMap`: its morphisms.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat HopfAlgebra TensorProduct

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (A : ChainPoint.{u, w} X (hopfGroup k H))
  (s : ∀ D : RootSet A.operation, A.RunDet D →ₗ[A.algebra] A.algebra)
  (hs : ∀ D, Function.Bijective (s D))
  {M : ModuleCat.{u} A.algebra} (q : M ⊗[A.algebra] M →ₗ[A.algebra] A.algebra)
  (hq : Function.Bijective q)

/-- The square of the line under identifications of relative determinants with the algebra. -/
def linedSquare (D : RootSet A.operation) : A.SquareMap D M :=
  (LinearEquiv.ofBijective (s D) (hs D)).symm.toLinearMap ∘ₗ q

/-- The scalar of a square. -/
theorem scalar_linedSquare (D : RootSet A.operation) (z : M ⊗[A.algebra] M) :
    s D (linedSquare A s hs q D z) = q z :=
  (LinearEquiv.ofBijective (s D) (hs D)).apply_symm_apply _

/-- Over an operation without split runs, the line as the root of every run. -/
def linedRooted (hM : Module.Invertible A.algebra M)
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := M
  invertible _ := hM
  square D := linedSquare A s hs q D
  square_bijective D :=
    (LinearEquiv.ofBijective (s D) (hs D)).symm.bijective.comp hq
  mul h := (hns _ _ _ h).elim
  mul_bijective h := (hns _ _ _ h).elim
  square_mul h := (hns _ _ _ h).elim
  mul_mul h _ _ _ := (hns _ _ _ h).elim
  mul_swap h _ := (hns _ _ _ h).elim

variable (B : ChainPoint.{u, w} X (hopfGroup k H))
  (s' : ∀ D : RootSet B.operation, B.RunDet D →ₗ[B.algebra] B.algebra)
  (hs' : ∀ D, Function.Bijective (s' D))
  {N : ModuleCat.{u} B.algebra} (q' : N ⊗[B.algebra] N →ₗ[B.algebra] B.algebra)
  (hq' : Function.Bijective q')

/-- Squares of the lines push to squares of the images. -/
theorem isRunPushed_linedSquare (f : ChainPoint.Hom A B) {D : RootSet A.operation}
    {D' : RootSet B.operation}
    (h : RootSet.IsComap f.operation D D') (hpush : ∀ ω, ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ ω ω', ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω))
    (r : M →ₛₗ[f.map.hom.toRingHom] N)
    (hr : ∀ x y, q' (r x ⊗ₜ r y) = f.map.hom (q (x ⊗ₜ y))) (x y : M) :
    ChainPoint.IsRunPushed f h (linedSquare A s hs q D (x ⊗ₜ y))
      (linedSquare B s' hs' q' D' (r x ⊗ₜ r y)) := by
  obtain ⟨c, hc⟩ := hpush (linedSquare A s hs q D (x ⊗ₜ y))
  have : s' D' c = s' D' (linedSquare B s' hs' q' D' (r x ⊗ₜ r y)) :=
    (hscalar _ _ hc).trans ((congrArg f.map.hom (scalar_linedSquare A s hs q D _)).trans
      ((hr x y).symm.trans (scalar_linedSquare B s' hs' q' D' _).symm))
  exact (hs' D').1 this ▸ hc

/-- The morphism of a map of chains keeping scalars and a map of lines keeping the pairing. -/
def linedRootedMap (hM : Module.Invertible A.algebra M)
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hN : Module.Invertible B.algebra N)
    (hns' : ∀ D₁ D₂ D₃ : RootSet B.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (f : ChainPoint.Hom A B)
    (hpush : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D),
      ∃ ω', ChainPoint.IsRunPushed f h ω ω')
    (hscalar : ∀ {D : RootSet A.operation} {D' : RootSet B.operation}
      (h : RootSet.IsComap f.operation D D') (ω : A.RunDet D) (ω' : B.RunDet D'),
      ChainPoint.IsRunPushed f h ω ω' → s' D' ω' = f.map.hom (s D ω))
    (r : M →ₛₗ[f.map.hom.toRingHom] N) (hr₀ : Submodule.span B.algebra (Set.range r) = ⊤)
    (hr : ∀ x y, q' (r x ⊗ₜ r y) = f.map.hom (q (x ⊗ₜ y))) :
    linedRooted A s hs q hq hM hns ⟶ linedRooted B s' hs' q' hq' hN hns' where
  chain := f
  root _ := r
  span_root _ := hr₀
  root_square h x y :=
    isRunPushed_linedSquare A s hs q B s' hs' q' f h (hpush h) (hscalar h) r hr x y
  root_mul _ _ _ h := (hns _ _ _ h).elim


/-- A map of chains with maps of the line to the roots keeping the squares is a morphism from the
chain with that line. -/
def linedHomTo (hM : Module.Invertible A.algebra M)
    (hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    {P : RootedChainPoint.{u, w} k H X} (f : ChainPoint.Hom A P.chain)
    (r : ∀ {D : RootSet A.operation} {E : RootSet P.chain.operation},
      RootSet.IsComap f.operation D E → (M →ₛₗ[f.map.hom.toRingHom] P.root E))
    (hr₀ : ∀ {D : RootSet A.operation} {E : RootSet P.chain.operation}
      (h : RootSet.IsComap f.operation D E),
      Submodule.span P.chain.algebra (Set.range (r h)) = ⊤)
    (hr : ∀ {D : RootSet A.operation} {E : RootSet P.chain.operation}
      (h : RootSet.IsComap f.operation D E) (x y : M),
      ChainPoint.IsRunPushed f h (linedSquare A s hs q D (x ⊗ₜ y))
        (P.square E (r h x ⊗ₜ r h y))) :
    linedRooted A s hs q hq hM hns ⟶ P where
  chain := f
  root h := r h
  span_root h := hr₀ h
  root_square h x y := hr h x y
  root_mul _ _ _ h := (hns _ _ _ h).elim

/-- A morphism of chains with lines keeping scalars keeps the pairings. -/
theorem lift_root_of_hom {hM : Module.Invertible A.algebra M}
    {hns : ∀ D₁ D₂ D₃ : RootSet A.operation, ¬ RootSet.IsSplit D₁ D₂ D₃}
    {hN : Module.Invertible B.algebra N}
    {hns' : ∀ D₁ D₂ D₃ : RootSet B.operation, ¬ RootSet.IsSplit D₁ D₂ D₃}
    (φ : linedRooted A s hs q hq hM hns ⟶ linedRooted B s' hs' q' hq' hN hns')
    {D : RootSet A.operation} {D' : RootSet B.operation}
    (h : RootSet.IsComap φ.chain.operation D D')
    (hscalar : ∀ ω ω', ChainPoint.IsRunPushed φ.chain h ω ω' →
      s' D' ω' = φ.chain.map.hom (s D ω)) (a b : M) :
    q' (φ.root h a ⊗ₜ φ.root h b) = φ.chain.map.hom (q (a ⊗ₜ b)) :=
  by
  have e' : s' D' (linedSquare B s' hs' q' D' (φ.root h a ⊗ₜ φ.root h b)) =
      q' (φ.root h a ⊗ₜ φ.root h b) := scalar_linedSquare B s' hs' q' D' _
  have e : s D (linedSquare A s hs q D (a ⊗ₜ b)) = q (a ⊗ₜ b) := scalar_linedSquare A s hs q D _
  have hω : ChainPoint.IsRunPushed φ.chain h (linedSquare A s hs q D (a ⊗ₜ b))
      (linedSquare B s' hs' q' D' (φ.root h a ⊗ₜ φ.root h b)) := φ.root_square h a b
  exact e'.symm.trans ((hscalar _ _ hω).trans (congrArg φ.chain.map.hom e))

section Trivial

variable [IsAlgClosed k] [CharZero k] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {R : CommAlgCat.{u} k} (ρ : FactorisationOperation.{w}) (x : Label ρ → (testScheme R ⟶ X))
  (hx : IsClusterDisjoint X (colour ρ) x) {M : ModuleCat.{u} (trivialChain H ρ x hx).algebra}
  (q : M ⊗[(trivialChain H ρ x hx).algebra] M →ₗ[(trivialChain H ρ x hx).algebra]
    (trivialChain H ρ x hx).algebra) (hq : Function.Bijective q)

/-- Over an operation without split runs, the trivial chain with a line of square the algebra as
root. -/
abbrev trivialLined (hM : Module.Invertible (trivialChain H ρ x hx).algebra M)
    (hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃) : RootedChainPoint.{u, w} k H X :=
  linedRooted (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D) q hq hM hns

variable {R' : CommAlgCat.{u} k} (ρ' : FactorisationOperation.{w})
  (x' : Label ρ' → (testScheme R' ⟶ X)) (hx' : IsClusterDisjoint X (colour ρ') x')
  {N : ModuleCat.{u} (trivialChain H ρ' x' hx').algebra}
  (q' : N ⊗[(trivialChain H ρ' x' hx').algebra] N →ₗ[(trivialChain H ρ' x' hx').algebra]
    (trivialChain H ρ' x' hx').algebra) (hq' : Function.Bijective q')

/-- The morphism of trivial chains with lines of a map of trivial chains and of lines. -/
def trivialLinedMap {hM : Module.Invertible (trivialChain H ρ x hx).algebra M}
    {hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃}
    {hN : Module.Invertible (trivialChain H ρ' x' hx').algebra N}
    {hns' : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ' x' hx').operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃}
    (f : ChainPoint.Hom (trivialChain H ρ x hx) (trivialChain H ρ' x' hx'))
    (hpush : ∀ {D : RootSet (trivialChain H ρ x hx).operation}
      {E : RootSet (trivialChain H ρ' x' hx').operation} (h : RootSet.IsComap f.operation D E)
      (a : (trivialChain H ρ x hx).RunDet D), ∃ b, ChainPoint.IsRunPushed f h a b)
    (r : M →ₛₗ[f.map.hom.toRingHom] N)
    (hr₀ : Submodule.span (trivialChain H ρ' x' hx').algebra (Set.range r) = ⊤)
    (hr : ∀ a b, q' (r a ⊗ₜ r b) = f.map.hom (q (a ⊗ₜ b))) :
    trivialLined hH ρ x hx q hq hM hns ⟶ trivialLined hH ρ' x' hx' q' hq' hN hns' :=
  linedRootedMap (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D) q hq
    (trivialChain H ρ' x' hx') (fun D => runScalar H ρ' x' hx' D)
    (fun D => runScalar_bijective hH ρ' x' hx' D) q' hq' hM hns hN hns' f hpush
    (fun h _ _ hω => runScalar_of_isRunPushed hH ρ x hx ρ' x' hx' f h hω) r hr₀ hr

/-- A morphism of trivial chains with lines keeps the pairings of the lines. -/
theorem pairing_of_hom {hM : Module.Invertible (trivialChain H ρ x hx).algebra M}
    {hns : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ x hx).operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃}
    {hN : Module.Invertible (trivialChain H ρ' x' hx').algebra N}
    {hns' : ∀ D₁ D₂ D₃ : RootSet (trivialChain H ρ' x' hx').operation,
      ¬ RootSet.IsSplit D₁ D₂ D₃}
    (φ : trivialLined hH ρ x hx q hq hM hns ⟶ trivialLined hH ρ' x' hx' q' hq' hN hns')
    {D : RootSet (trivialChain H ρ x hx).operation}
    {E : RootSet (trivialChain H ρ' x' hx').operation}
    (h : RootSet.IsComap φ.chain.operation D E) (a b : M) :
    q' (φ.root h a ⊗ₜ φ.root h b) = φ.chain.map.hom (q (a ⊗ₜ b)) :=
  lift_root_of_hom (trivialChain H ρ x hx) (fun D => runScalar H ρ x hx D)
    (fun D => runScalar_bijective hH ρ x hx D) q hq (trivialChain H ρ' x' hx')
    (fun D => runScalar H ρ' x' hx' D) (fun D => runScalar_bijective hH ρ' x' hx' D) q' hq' φ h
    (fun _ _ hω => runScalar_of_isRunPushed hH ρ x hx ρ' x' hx' φ.chain h hω) a b

end Trivial

end LanglandsTheory.UnitSection

end
