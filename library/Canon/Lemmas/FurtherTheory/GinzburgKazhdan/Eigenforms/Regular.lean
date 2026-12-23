/-
The fibres of the lattices of representations at the regular vectors of a torus.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.TorusKilling
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Family

/-!
# Regular vectors of a torus

At a vector `x` of the Lie algebra of a torus at which no root vanishes, the point of the Kostant
slice with the invariants of `x` is conjugate to `x`.  So the fibre at this point of the lattice of
a representation is the representation, on which the sections of the centralisers act through the
torus: the linear forms of weight `m` are eigenvectors for the character of `m`, and the values of
an eigenform for this character are linear forms of weight `m`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_adjoint_slicePoint_eq`: the conjugation.
* `FurtherTheory.GinzburgKazhdan.apply_pointAct_value_smul_of_weight`: the eigenvectors.
* `FurtherTheory.GinzburgKazhdan.eval_apply_const_pointAct_inv`: the values of eigenforms.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace KostantSection

variable {k V W : Type*} [Field k] [Infinite k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- The differential of the restriction of a polynomial function along a linear map. -/
theorem differential_comp_linear {P : V → k} (hP : P ∈ polynomialFunctions k V) (l : W →ₗ[k] V)
    (x w : W) : differential (fun x ↦ P (l x)) x w = differential P (l x) (l w) := by
  have h : IsDifferential (fun x ↦ P (l x)) fun x ↦ differential P (l x) ∘ₗ l := fun x w ↦ by
    obtain ⟨p, hp, hp1⟩ := isDifferential_differential hP (l x) (l w)
    exact ⟨p, fun c ↦ (hp c).trans (by rw [← map_smul, ← map_add]), hp1⟩
  rw [differential_eq h]
  rfl

end KostantSection

namespace GinzburgKazhdan

open KostantSection

/-- The derivation along a vector is the differential. -/
theorem FunctionRing.derivative_apply {K V : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : FunctionRing K V) (x v : V) :
    derivative K V v f x = differential f x v := by
  have hf : f ∈ Algebra.adjoin K (Set.range (linear K V)) :=
    adjoin_range_linear (K := K) (V := V) ▸ Algebra.mem_top
  suffices h : ∃ D, IsDifferential f D ∧ ∀ x v, D x v = derivative K V v f x by
    obtain ⟨D, hD, h⟩ := h
    rw [differential_eq hD, h]
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    exact ⟨_, isDifferential_linear l, fun x v ↦ by rw [derivative_linear, AlgHom.commutes]; rfl⟩
  | algebraMap r =>
    exact ⟨_, isDifferential_const r, fun x v ↦ by
      rw [Derivation.map_algebraMap, map_zero]; rfl⟩
  | add f f' _ _ hf hf' =>
    obtain ⟨D, hD, h⟩ := hf
    obtain ⟨D', hD', h'⟩ := hf'
    exact ⟨_, hD.add hD', fun x v ↦ by
      rw [map_add, map_add, Pi.add_apply, Pi.add_apply, LinearMap.add_apply, h, h']⟩
  | mul f f' _ _ hf hf' =>
    obtain ⟨D, hD, h⟩ := hf
    obtain ⟨D', hD', h'⟩ := hf'
    refine ⟨_, hD.mul hD', fun x v ↦ ?_⟩
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Pi.add_apply,
      Pi.mul_apply, Pi.mul_apply, ← h, ← h']
    rfl

variable {G : ComplexAlgebraicGroup} {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {e f : G.LieAlg}

/-- The values of a derivative. -/
theorem CartanRing.eval_derivative {h : G.LieAlg} {hehf : IsPrincipalSl2Triple e h f}
    (a : CartanRing hehf φ) (x v : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) :
    CartanRing.eval x (CartanRing.derivative hehf φ v a) =
      differential (fun x ↦ CartanRing.eval x a) x v :=
  FunctionRing.derivative_apply (K := ℂ) a x v

/-- The value of a derivative of the restriction of an invariant function to a torus. -/
theorem CartanRing.eval_derivative_restrict {h : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)
    (P : InvariantRing G) (x v : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) :
    CartanRing.eval x (CartanRing.derivative hehf φ v (CartanRing.restrict hehf φ P)) =
      differential P.1 (PointDerivation.map φ x) (PointDerivation.map φ v) :=
  (CartanRing.eval_derivative _ x v).trans
    (differential_comp_linear P.2.1 (PointDerivation.map φ).toLinearMap x v)

variable [IsSemisimple ℂ G.LieAlg] {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y}

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The gradients of the invariant functions at a regular vector of the torus lie in the torus. -/
theorem exists_map_eq_gradient [Finite ι] (F : RootDecomposition φ R)
    {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}
    (hx : ∀ i, characterDifferential (R.root i) x ≠ 0) (P : InvariantRing G) :
    ∃ z, PointDerivation.map φ z = gradient P.1 (PointDerivation.map φ x) :=
  F.isRootSpanned.mem_of_lie_eq_zero (h := ⟨PointDerivation.map φ x, x, rfl⟩)
    (fun l ↦ by rw [Function.comp_apply, F.rootForm_map]; exact hx _)
    (by rw [← lie_skew, lie_gradient_eq_zero P.2 (lie_self _), neg_zero])

/-- The value of a derivative of an invariant function along the vector of a weight. -/
theorem eval_derivative_weightVector {h : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)
    (F : RootDecomposition φ R) {x z : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}
    {P : InvariantRing G} (hz : PointDerivation.map φ z = gradient P.1 (PointDerivation.map φ x))
    (m : X) : CartanRing.eval x (CartanRing.derivative hehf φ (weightVector F m)
      (CartanRing.restrict hehf φ P)) = characterDifferential m z := by
  rw [CartanRing.eval_derivative_restrict, ← killingForm_gradient, ← hz,
    LieModule.traceForm_comm, ← torusKilling_weightVector F m]
  rfl

variable [ConnectedSpace (PrimeSpectrum G.functions)]

/-- At a regular vector of the torus the point of the slice is conjugate to it. -/
theorem exists_adjoint_slicePoint_eq [Finite ι] [R.IsReduced] {F : RootDecomposition φ R}
    {b : R.Base} {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} (hF : IsPrincipalFrame F b y e)
    (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
    {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}
    (hx : ∀ i, characterDifferential (R.root i) x ≠ 0) :
    ∃ g : WithConv (G.functions →ₐ[ℂ] ℂ), lieAdjointRepresentation ℂ _ g
      (killingVector (slicePoint hehf (PointDerivation.map φ x)).1) = PointDerivation.map φ x := by
  obtain ⟨n, -, -, hn⟩ := exists_torusFamily hF hehf
  obtain ⟨g, hg⟩ := hF.exists_map_add_eq hasExponentials_adjointRepresentation hx
    (weightPiece_le_lowerPart _ le_rfl (f_mem_weightPiece hehf.1.symm))
  refine ⟨g * n x, ?_⟩
  rw [map_mul, Module.End.mul_apply, hn, add_comm, hg]

/-- **The fibre at a regular vector.**  A linear form on a representation that has the weight `m`
for the torus gives an eigenvector of the centraliser algebra for the character of `m`. -/
theorem apply_pointAct_value_smul_of_weight [Finite ι] {h : G.LieAlg}
    (hehf : IsPrincipalSl2Triple e h f) (F : RootDecomposition φ R)
    (hS : HasAbelianCentralisers (kostantSlice hehf))
    {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)}
    (hx : ∀ i, characterDifferential (R.root i) x ≠ 0) {g : WithConv (G.functions →ₐ[ℂ] ℂ)}
    (hg : lieAdjointRepresentation ℂ _ g (killingVector (slicePoint hehf
      (PointDerivation.map φ x)).1) = PointDerivation.map φ x) {V : FDComod ℂ G.functions}
    {ψ : V →ₗ[ℂ] ℂ} {m : X} (hψ : ∀ z v, ψ (V.lieAction (PointDerivation.map φ z) v) =
      characterDifferential m z * ψ v)
    (ξ : CentraliserAlgebra (kostantSlice hehf)) (c : Lattice hS V) :
    ψ (pointAct V g (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x)) (ξ • c))) =
      CartanRing.eval x (character hehf φ (weightVector F m) ξ) *
        ψ (pointAct V g (Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x)) c)) := by
  refine apply_pointAct_value_smul hehf hS (fun P u ↦ ?_) ξ c
  obtain ⟨z, hz⟩ := exists_map_eq_gradient F hx P
  rw [hg, eval_derivative_weightVector hehf F hz, ← hz, hψ]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The value at a vector of the torus of a form on the lattice of a representation only depends on
the value of its argument at the point of the slice. -/
theorem eval_apply_const_value {h : G.LieAlg} {hehf : IsPrincipalSl2Triple e h f}
    {hS : HasAbelianCentralisers (kostantSlice hehf)} {V : FDComod ℂ G.functions}
    (α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ)
    (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) (c : Lattice hS V) :
    CartanRing.eval x (α (Lattice.const hS V (Lattice.value hS V
      (slicePoint hehf (PointDerivation.map φ x)) c))) = CartanRing.eval x (α c) := by
  induction c using Lattice.induction with
  | zero => simp only [map_zero]
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | smul_const r v =>
    rw [Lattice.value_smul, Lattice.value_const, (Lattice.const hS V).map_smul,
      ← algebraMap_smul (SliceRing (kostantSlice hehf)), α.map_smul, α.map_smul,
      CartanRing.eval_smul_slice, CartanRing.eval_smul_slice, AlgHom.commutes,
      Algebra.algebraMap_self_apply]

/-- **Eigenforms at a regular vector.**  The value at a regular vector of an eigenform for the
character of a weight is, up to conjugation, a linear form of this weight. -/
theorem eval_apply_const_pointAct_inv {h : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f)
    (F : RootDecomposition φ R) (hS : HasAbelianCentralisers (kostantSlice hehf))
    {x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {g : WithConv (G.functions →ₐ[ℂ] ℂ)}
    (hg : lieAdjointRepresentation ℂ _ g (killingVector (slicePoint hehf
      (PointDerivation.map φ x)).1) = PointDerivation.map φ x) {V : FDComod ℂ G.functions} {m : X}
    {α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ}
    (hα : α ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)))
    (z : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) (v : V) :
    CartanRing.eval x (α (Lattice.const hS V
      (pointAct V g⁻¹ (V.lieAction (PointDerivation.map φ z) v)))) = characterDifferential m z *
        CartanRing.eval x (α (Lattice.const hS V (pointAct V g⁻¹ v))) := by
  obtain ⟨s, hs, h1⟩ := exists_killingVector_eq hehf (slicePoint hehf (PointDerivation.map φ x)).2
  have hg' : e + s = lieAdjointRepresentation ℂ _ g⁻¹ (PointDerivation.map φ x) := by
    rw [← hg, Representation.inv_self_apply, h1]
  have hlie : ⁅e + s, lieAdjointRepresentation ℂ _ g⁻¹ (PointDerivation.map φ z)⁆ = 0 := by
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    obtain ⟨l', rfl⟩ := exists_torusVector_eq z
    rw [hg', lieAdjointRepresentation_apply, lieAdjointRepresentation_apply,
      ← PointDerivation.adjoint_bracket, map_torusVector, map_torusVector, lie_torusLie_torusLie,
      map_zero]
  have hy := eq_gradient_of_lie_eq_zero hehf.1 hehf.2 hs hlie
  generalize hP : sliceInvariant hehf.1 hehf.2 _ = P at hy
  obtain ⟨P, rfl⟩ : ∃ Q : InvariantRing G, Q.1 = P :=
    ⟨⟨P, hP ▸ sliceInvariant_mem hehf.1 hehf.2 _⟩, rfl⟩
  have hz : PointDerivation.map φ z = gradient P.1 (PointDerivation.map φ x) := by
    rw [← hg, gradient_adjoint P.2, h1, ← hy, Representation.self_inv_apply]
  have h2 : pointAct V g⁻¹ (V.lieAction (PointDerivation.map φ z) v) =
      Lattice.value hS V (slicePoint hehf (PointDerivation.map φ x))
        (SymmetricAlgebra.ι (SliceRing (kostantSlice hehf)) _ (gradientSection (kostantSlice hehf)
          P.2) • Lattice.const hS V (pointAct V g⁻¹ v)) := by
    rw [Lattice.value_ι_smul, Lattice.value_const, pointAct_lieAction, valueAt_gradientSection, h1,
      ← hy]
  rw [h2, eval_apply_const_value, hα, map_mul, character_gradientSection,
    eval_derivative_weightVector hehf F hz]

end GinzburgKazhdan

end FurtherTheory
