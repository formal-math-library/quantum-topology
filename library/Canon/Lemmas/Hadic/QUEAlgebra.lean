/-
Examples and a non-example of quantized universal enveloping algebras.
-/
import Canon.Hadic.QUEAlgebra
import Canon.Lemmas.Hadic.AbelianEnveloping
import Canon.Lemmas.Hadic.QuadLimit
import Canon.Lemmas.QuantumGroup.HadicPBW.PrimitiveModH

/-!
# QUE-algebras: examples

* `Hadic.IsTopologicalBasis.isTopologicallyFree`: a module with a topological basis, indexed
  in any way, is topologically free.
* `QuantumGroup.UhB.isQUEAlgebra`: the Drinfeld–Jimbo algebra `U_h(𝔤)` is a QUE-algebra.
* `Hadic.EnvelopingSeries.isQUEAlgebra`: for an abelian Lie algebra `𝔤`, the series `U(𝔤)[[h]]`
  with the constant structure are a QUE-algebra.
* `Hadic.isQUEAlgebra_powerSeries_iff`, `Hadic.isQUEAlgebra_ofId`: the power series ring is a
  QUE-algebra, with the zero Lie algebra as classical limit.
* `Hadic.QuadFun.not_isQUEAlgebra`: the functions on `ℤ/2 × ℤ/2` are not a QUE-algebra.
-/

open PowerSeries

universe u

namespace Hadic

/-- Over a nonzero ring a module with a topological basis, indexed in any way, is topologically
free: the members of the basis are pairwise distinct, so the basis may be indexed by the set of
its members. -/
theorem IsTopologicalBasis.isTopologicallyFree {k : Type*} [CommRing k] [Nontrivial k]
    {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*} {e : ι → V}
    (he : IsTopologicalBasis k e) : IsTopologicallyFree k V := by
  classical
  have hinj : Function.Injective e := fun i j hij => by
    by_contra hne
    obtain ⟨a, -, hu⟩ := he.existsUnique_coord (e i)
    have hi : HasSum k (fun l => (Pi.single i 1 : ι → k⟦X⟧) l • e l) (e i) := by
      have h := hasSum_of_eq_zero k {i} (x := fun l => (Pi.single i 1 : ι → k⟦X⟧) l • e l)
        fun l hl => by rw [Pi.single_eq_of_ne (by simpa using hl), zero_smul]
      simpa using h
    have hj : HasSum k (fun l => (Pi.single j 1 : ι → k⟦X⟧) l • e l) (e i) := by
      have h := hasSum_of_eq_zero k {j} (x := fun l => (Pi.single j 1 : ι → k⟦X⟧) l • e l)
        fun l hl => by rw [Pi.single_eq_of_ne (by simpa using hl), zero_smul]
      rw [hij]
      simpa using h
    have h1 := (hu _ ⟨isZeroConvergent_of_eq_zero k {i} fun l hl =>
      Pi.single_eq_of_ne (by simpa using hl) _, hi⟩).trans
      (hu _ ⟨isZeroConvergent_of_eq_zero k {j} fun l hl =>
        Pi.single_eq_of_ne (by simpa using hl) _, hj⟩).symm
    have h2 := congrFun h1 i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
    exact one_ne_zero h2
  let σ : ι ≃ Set.range e := Equiv.ofInjective e hinj
  have hσ : ∀ y : Set.range e, e (σ.symm y) = y := fun y =>
    Equiv.apply_ofInjective_symm hinj y
  refine ⟨Set.range e, he.isAdicComplete, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := he.existsUnique_coord x
  refine ⟨a ∘ σ.symm, ⟨ha.comp_injective k σ.symm.injective, ?_⟩, fun b hb => ?_⟩
  · have h := hs.comp_equiv k σ.symm
    have e' : (fun i => a i • e i) ∘ σ.symm =
        fun y : Set.range e => (a ∘ σ.symm) y • (y : V) := funext fun y => by
      simp only [Function.comp_apply, hσ]
    rwa [e'] at h
  · have h := hb.2.comp_equiv k σ
    have e' : (fun y : Set.range e => b y • (y : V)) ∘ σ = fun i => (b ∘ σ) i • e i :=
      funext fun i => rfl
    rw [e'] at h
    rw [← hu (b ∘ σ) ⟨hb.1.comp_injective k σ.injective, h⟩]
    funext y
    simp

end Hadic

namespace QuantumGroup.UhB

/-- **The Drinfeld–Jimbo algebra is a QUE-algebra.**  Let `𝔤` be a finite-dimensional Lie
algebra over a field `K` of characteristic zero with Chevalley generators whose matrix is that
of a Cartan datum `C` with a longest reduced word, and let `t` be a power series with nonzero
constant term.  The algebra `U_h(𝔤)` at `q = e^{t h}`, with its coproduct, its counit and its
antipode, is a QUE-algebra: its classical limit is `U(𝔤)`, the generators `E i`, `F i`, `H i`
reducing to the Chevalley generators. -/
theorem isQUEAlgebra {I : Type u} [DecidableEq I] [Fintype I] (K : Type u) [Field K]
    [CharZero K] [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type u} [LieRing g]
    [LieAlgebra K g] [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)
    (w : List I) (hw : C.IsLongestWord w) (ht : constantCoeff t ≠ 0)
    (hb : ∀ i j, b.A i j = C.cartan j i) :
    Hadic.IsQUEAlgebra K (comul K C t) (counit K C t) (antipode K C t) := by
  obtain ⟨π, -, -, -, hπ, hker, hprim⟩ :=
    exists_algHom_enveloping_isPrimitiveModH K C t b hw.isFiniteType w hw hb
  exact ⟨isAntipode_antipode K C t,
    ⟨g, inferInstance, inferInstance, π.toRingHom, fun c a => map_smul π c a, hπ, hker, hprim⟩,
    (isTopologicalBasis_pbwFamily_of_constantCoeff_ne_zero K C t hw.isFiniteType ht
      w hw).isTopologicallyFree⟩

end QuantumGroup.UhB

namespace Hadic

/-- **The undeformed example.**  For an abelian Lie algebra `𝔤` over a field, the series
`U(𝔤)[[h]]` over the enveloping algebra, with the constant coproduct `Δ x = x ⊗̂ 1 + 1 ⊗̂ x`,
counit `ε x = 0` and antipode `S x = -x` for `x` in `𝔤`, are a QUE-algebra: its classical limit
is `U(𝔤)`, the reduction being the constant coefficient. -/
theorem EnvelopingSeries.isQUEAlgebra {K : Type u} [Field K] {g : Type u} [LieRing g]
    [LieAlgebra K g] (hg : ∀ x y : g, ⁅x, y⁆ = 0) :
    IsQUEAlgebra K (comul K g) (counit K g) (antipodeHom hg).toLinearMap :=
  ⟨isAntipode hg, exists_classicalLimit hg,
    (FormalSeries.isTopologicalBasis_const
      (Module.Basis.ofVectorSpace K (UniversalEnvelopingAlgebra K g))).isTopologicallyFree⟩

section PowerSeries

variable (k : Type u) [Field k]

/-- For the power series ring itself the conditions on the module and on the classical limit
are empty: `k⟦X⟧` with a coproduct, a counit and a map `S` is a QUE-algebra exactly when these
make it a topological Hopf algebra.  Its classical limit is the zero Lie algebra. -/
theorem isQUEAlgebra_powerSeries_iff (Δ : k⟦X⟧ →ₐ[k⟦X⟧] completedTensor k k⟦X⟧ k⟦X⟧)
    (ε : k⟦X⟧ →ₐ[k⟦X⟧] k⟦X⟧) (S : k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧) :
    IsQUEAlgebra k Δ ε S ↔ IsAntipode k Δ ε S := by
  refine ⟨fun h => h.isAntipode, fun h => ⟨h, ?_,
    (isTopologicalBasis_of_linearEquiv k (LinearEquiv.refl k⟦X⟧ k⟦X⟧)).isTopologicallyFree⟩⟩
  obtain ⟨𝔤, i1, i2, π, hlin, hsurj, hker, hlift⟩ := exists_ringHom_enveloping_powerSeries k
  refine ⟨𝔤, i1, i2, π, hlin, hsurj, hker, fun x a ha => ?_⟩
  obtain ⟨b, rfl⟩ := hlift x a ha
  exact isPrimitiveModH_X_smul b

/-- The trivial QUE-algebra: the power series ring, with the unit map of the completed tensor
square as coproduct and the identity as counit and as antipode. -/
theorem isQUEAlgebra_ofId :
    IsQUEAlgebra k (Algebra.ofId k⟦X⟧ (completedTensor k k⟦X⟧ k⟦X⟧)) (AlgHom.id k⟦X⟧ k⟦X⟧)
      LinearMap.id :=
  (isQUEAlgebra_powerSeries_iff k _ _ _).mpr (isAntipode_ofId k)

end PowerSeries

namespace QuadFun

attribute [local instance] QuadFun.isAdicComplete

/-- The functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, `k` a field in which
`2 ≠ 0`, are not a QUE-algebra: modulo `h` this algebra has no primitive element but zero, so
it is not an enveloping algebra. -/
theorem not_isQUEAlgebra (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ¬ IsQUEAlgebra k (comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) LinearMap.id :=
  fun h => by
  obtain ⟨𝔤, _, _, π, hlin, hsurj, hker, hprim⟩ := h.exists_classicalLimit
  exact not_primitive_lifts h2 π hlin hsurj hker fun x a ha => (hprim x a ha).1

end QuadFun

end Hadic
