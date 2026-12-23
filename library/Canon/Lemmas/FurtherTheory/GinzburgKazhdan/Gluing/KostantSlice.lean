/-
Contractions of forms on the lattices over a Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.SliceSystem
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Lattice
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Contravariant.Top
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Assembly
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Involution

/-!
# Families of lattices over a Kostant slice

The irreducible representations of a connected semisimple group are distributed over the cosets of
the root lattice.  If the lattices of those in every coset are full, with one extremal form each,
then the contravariant forms make them a self-dual family, and the forms on tensor products of
lattices are sums of contractions.

## Main results

* `FurtherTheory.GinzburgKazhdan.hasContractions_of_forall_isFull`: the statement above.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module RootPairing TensorProduct

namespace FurtherTheory.GinzburgKazhdan

section

variable {R H O W L : Type*} [CommRing R] [CommRing H] [Algebra R H] [CommRing O] [Algebra R O]
  [Group W] [MulSemiringAction W H] [SMulCommClass W R H] [Fintype W] [LinearOrder L]
  [LocallyFiniteOrderBot L] [IsDomain H] [FaithfulSMul R H] [Algebra.IsInvariant R H W]
  {S : WeightSystem R H O W L} {N : L → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
  [∀ i, Module O (N i)] [∀ i, IsScalarTower R O (N i)]

/-- Full modules with perfect balanced forms and with one extremal form each are a self-dual
family. -/
theorem nonempty_selfDualFamily (hN : ∀ i, S.IsFull (N i))
    (hNi : ∀ i (z : N i →ₗ[R] R),
      extendForm H z ∈ weightForms (N i) (S.weights (Finset.Iic i)))
    (hp : ∀ i, ∃ (p : N i →ₗ[R] H) (v : N i), S.IsTopForm i p ∧ p v = 1 ∧
      ∀ q, S.IsTopForm i q → ∃ a : H, q = a • p)
    (hH : ∀ a : H, IsUnit a → ∃ r : R, IsUnit r ∧ algebraMap R H r = a)
    (hc : ∀ i, ∃ c : N i ⊗[O] N i →ₗ[R] R,
      Function.Bijective fun u : N i ↦ pullForm (TensorProduct.mk O (N i) (N i) u) c) :
    Nonempty (SelfDualFamily S N) := by
  choose p v hp hv hpi using hp
  choose c hc using hc
  choose c' hc' h' using fun i ↦
    WeightSystem.exists_perfect_hasTop (hN i) (hNi i) (hp i) (hv i) (hpi i) hH (hc i)
  exact ⟨⟨hN, hNi, p, hp, v, hv, hpi, c', hc', h'⟩⟩

end

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f) {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X}

/-- The units of the functions on the Lie algebra of a torus are constants. -/
theorem exists_isUnit_algebraMap_eq {a : CartanRing hehf φ} (ha : IsUnit a) :
    ∃ r : SliceRing (kostantSlice hehf), IsUnit r ∧ algebraMap _ (CartanRing hehf φ) r = a := by
  let E : CartanRing hehf φ ≃ₐ[ℂ] MvPolynomial _ ℂ := (FunctionRing.coordEquiv (finBasis ℂ _)).symm
  obtain ⟨c, hc, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 (ha.map E)
  refine ⟨algebraMap ℂ _ c, hc.map _, ?_⟩
  rw [← IsScalarTower.algebraMap_apply, ← E.symm_apply_apply a, h, ← MvPolynomial.algebraMap_eq,
    AlgEquiv.commutes]

variable {ι Y : Type*} [Finite ι] [AddCommGroup Y] {P : RootDatum ι X Y}
  (F : RootDecomposition φ P)

include F in
/-- Different vectors have different characters. -/
theorem character_injective [Fintype (torusWeylGroup φ)] :
    Function.Injective (character hehf φ) := fun v v' h ↦ by
  obtain ⟨s, hs⟩ := F.exists_isReflectionFamily
  refine (evalEquiv ℂ _).injective (eq_of_forall_derivation_eq
    FunctionRing.isPolynomialModel hs fun f hf ↦ ?_)
  obtain ⟨x, hx⟩ := exists_forall_character_eq hehf F (a := f) hf
  have h' := (hx v).symm.trans ((DFunLike.congr_fun h x).trans (hx v'))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact h'

variable [P.IsReduced] {b : P.Base}

/-- Weights with conjugate characters are conjugate under the Weyl group. -/
theorem exists_apply_eq_of_conjChar_eq [Fintype (torusWeylGroup φ)] {w : torusWeylGroup φ}
    {m m' : X} (h : conjChar w (character hehf φ (weightVector F m)) =
      character hehf φ (weightVector F m')) : ∃ v ∈ b.flip.coweightWeyl, v m = m' := by
  rw [conjChar_character] at h
  have h := character_injective hehf F h
  obtain ⟨v, hv, hvw⟩ := exists_differentialHom_comp_eq F b w
  refine ⟨v, hv, differentialHom_injective (k := ℂ) (LinearMap.ext fun y ↦ ?_)⟩
  have h1 := LinearMap.congr_fun (congrArg (torusKilling φ) h) y
  rw [← smul_inv_smul w y, torusKilling_smul_smul, torusKilling_weightVector, smul_inv_smul,
    torusKilling_weightVector] at h1
  exact (hvw m y).symm.trans h1

/-- The characters of the weights up to `i` are conjugate to those of the dominant ones. -/
theorem character_mem_weights [Fintype (torusWeylGroup φ)] {c : X}
    {S : WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
      (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c)}
    (hS : ∀ i, S.char i = character hehf φ (weightVector F i.1)) {i : DominantCoset b c} {x : X}
    (hx : x ∈ lowerWeights i) :
    character hehf φ (weightVector F x) ∈ S.weights (Finset.Iic i) := by
  obtain ⟨j, hj, v, hv, rfl⟩ := hx
  obtain ⟨w, hw⟩ := exists_smul_weightVector_eq F b hv
  exact mem_orbitChars.2 ⟨j, Finset.mem_Iic.2 hj, w, by rw [hS, conjChar_character, hw]⟩

/-- **Contractions over a Kostant slice**, from full lattices with one extremal form each. -/
theorem hasContractions_of_forall_isFull [Fintype (torusWeylGroup φ)] (T : TriangularFrame φ b)
    {S : ∀ c : X, WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
      (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c)}
    (hS : ∀ c i, (S c).char i = character hehf φ (weightVector F i.1))
    (hN : ∀ c (i : DominantCoset b c) (V : FDComod ℂ G.functions) [Simple V] (v : V),
      (T.weightRep V).IsSingular i.1 v → v ≠ 0 →
        (S c).IsFull (Lattice (hasAbelianCentralisers_kostantSlice hehf) V) ∧
        (∀ z : Lattice (hasAbelianCentralisers_kostantSlice hehf) V →ₗ[_]
          SliceRing (kostantSlice hehf),
            extendForm (CartanRing hehf φ) z ∈ weightForms _ ((S c).weights (Finset.Iic i))) ∧
        ∃ (p : Lattice (hasAbelianCentralisers_kostantSlice hehf) V →ₗ[_] CartanRing hehf φ)
          (u : Lattice (hasAbelianCentralisers_kostantSlice hehf) V), (S c).IsTopForm i p ∧
            p u = 1 ∧ ∀ q, (S c).IsTopForm i q → ∃ a : CartanRing hehf φ, q = a • p) :
    HasContractions (hasAbelianCentralisers_kostantSlice hehf) := by
  have := Fintype.ofFinite ι
  have := isReduced_flip (P := P)
  have := CartanRing.isInvariant hehf F
  have := CartanRing.faithfulSMul hehf F
  obtain ⟨θ, -, -, -, hθ, -, hθS⟩ := exists_groupInvolution hehf
  choose V hV v hv hv0 using fun (c : X) (i : DominantCoset b c) ↦ T.exists_simple_of_dominant i.2.1
  have D (c : X) : Nonempty (SelfDualFamily (S c) fun i ↦
      Lattice (hasAbelianCentralisers_kostantSlice hehf) (V c i)) := by
    refine nonempty_selfDualFamily (fun i ↦ (hN c i _ _ (hv c i) (hv0 c i)).1)
      (fun i ↦ (hN c i _ _ (hv c i) (hv0 c i)).2.1) (fun i ↦ (hN c i _ _ (hv c i) (hv0 c i)).2.2)
      (fun a ↦ exists_isUnit_algebraMap_eq hehf) fun i ↦ Lattice.exists_perfectForm T hθ
        (fun s hs y hy ↦ lie_eq_neg_of_mem_kostantSlice hehf hθ hθS hs hy) _ _
  refine hasContractions_of_family (C := X ⧸ P.rootSpan ℤ) (T := fun c ↦ S c.out)
    (fun c ↦ (D c.out).some) (fun c c' i i' w h ↦ ?_) fun Z _ ↦ ?_
  · rw [hS, hS] at h
    obtain ⟨v, hv, hvi⟩ := exists_apply_eq_of_conjChar_eq hehf F (b := b) h
    have h1 := mem_rootSpan_of_mem_corootCone (b.flip.sub_apply_mem_corootCone i.2.1 hv)
    have h2 := sub_mem (add_mem h1 i'.2.2) i.2.2
    rw [hvi, sub_add_sub_cancel, sub_sub_sub_cancel_left] at h2
    rw [← Quotient.out_eq' c, ← Quotient.out_eq' c']
    exact (Submodule.Quotient.eq _).2 h2
  · obtain ⟨μ, x, hx, hx0⟩ := (T.simple_iff_isSimple.1 ‹Simple Z›).exists_singular
    let c : X ⧸ P.rootSpan ℤ := Submodule.Quotient.mk μ
    let i : DominantCoset b c.out := ⟨μ, fun j hj ↦ hx.coroot'_nonneg hx0 hj,
      (Submodule.Quotient.eq _).1 (Quotient.out_eq' c).symm⟩
    exact ⟨c, i, TriangularFrame.nonempty_iso_of_isSingular hx hx0 (hv _ i) (hv0 _ i)⟩

end FurtherTheory.GinzburgKazhdan
