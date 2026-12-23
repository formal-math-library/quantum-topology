/-
Representations with the eigenvalues of an irreducible one on a maximal torus.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootSpanned
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Irreducible

/-!
# Characters of irreducible representations

A representation of a connected reductive group on which the Lie algebra of a maximal torus has the
characteristic polynomials of an irreducible representation is isomorphic to it.

## Main results

* `HopfAlgebra.TriangularFrame.exists_equiv_of_charpoly_eq`: the isomorphism.
-/

noncomputable section

open CategoryTheory HopfAlgebra RootPairing Base.WeightRep

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Representations with the same eigenvalues of the Lie algebra of a torus have the same
weights. -/
theorem FDComod.weightSpace_ne_bot_of_charpoly_eq {k : Type u} [Field k] [CharZero k] {H : Type v}
    [CommRing H] [HopfAlgebra k H] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {M N : FDComod k H}
    (h : ∀ l, (M.lieAction (torusLie φ l)).charpoly = (N.lieAction (torusLie φ l)).charpoly) {χ : X}
    (hχ : weightSpace φ M χ ≠ ⊥) : weightSpace φ N χ ≠ ⊥ := by
  intro hN
  have := (FDComod.finite_setOf_weightSpace_ne_bot φ N).to_subtype
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let f : {ψ | weightSpace φ N ψ ≠ ⊥} → Module.Dual k (X →+ k) := fun ψ ↦
    { toFun := fun l ↦ l (χ - ψ.1)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨l, hl⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f fun ψ ↦ by
    obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) (fun h ↦ ψ.2 (h ▸ hN) : χ ≠ ψ.1)
    exact ⟨l, (map_sub l χ ψ.1).trans_ne (sub_ne_zero.2 hl)⟩
  have hroot := isRoot_charpoly_action_map φ M hχ (torusVector k X l)
  rw [map_torusVector, characterDifferential_torusVector] at hroot
  obtain ⟨ψ, hψ, hψl⟩ := exists_characterDifferential_eq_of_isRoot φ N
    (x := torusVector k X l) ((map_torusVector φ l).symm ▸ h l ▸ hroot)
  rw [characterDifferential_torusVector] at hψl
  exact hl ⟨ψ, hψ⟩ ((map_sub l χ ψ).trans (sub_eq_zero.2 hψl.symm))

namespace HopfAlgebra.TriangularFrame

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} [CharZero k] [Module.Free ℤ X]
  [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Fintype ι] [P.IsReduced]

/-- **The character determines an irreducible representation.** -/
theorem exists_equiv_of_charpoly_eq (F : TriangularFrame φ b) {M N : FDComod k H} [Simple M]
    (h : ∀ l, (M.lieAction (torusLie φ l)).charpoly = (N.lieAction (torusLie φ l)).charpoly) :
    ∃ g : M ≃ₗ[k] N, ∀ ξ x, g (M.lieAction ξ x) = N.lieAction ξ (g x) := by
  have hM := (simple_iff_isSimple (F := F)).1 ‹Simple M›
  obtain ⟨μ, v, hv, hv0⟩ := hM.exists_singular
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (FDComod.weightSpace_ne_bot_of_charpoly_eq h
    ((Submodule.ne_bot_iff _).2 ⟨v, hv.mem, hv0⟩))
  have hxs : (F.weightRep N).IsSingular μ x := ⟨hx, fun i ↦ by
    by_contra h0
    have h1 := hM.height_lt hv hv0 (FDComod.weightSpace_ne_bot_of_charpoly_eq (fun l ↦ (h l).symm)
      ((Submodule.ne_bot_iff _).2 ⟨_, (F.weightRep N).e_mem i μ x hx, h0⟩))
      (by simpa using P.ne_zero i)
    rw [height_add_root] at h1
    omega⟩
  have hst := hxs.isStable_lowerSpan
  obtain ⟨g, hg⟩ := hM.exists_equiv (hxs.isSimple_lowerSpan hx0) hv hv0
    (x := ⟨x, (F.weightRep N).self_mem_lowerSpan x⟩) (l := μ)
    ⟨hx, fun i ↦ Subtype.ext (hxs.e_eq_zero i)⟩ fun h ↦ hx0 (congrArg Subtype.val h)
  have htop : (F.weightRep N).lowerSpan x = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← g.finrank_eq, ← LinearMap.charpoly_natDegree (M.lieAction (torusLie φ 0)), h,
      LinearMap.charpoly_natDegree])
  exact ⟨g.trans (LinearEquiv.ofTop _ htop), M.lieAction_comm_of_mem_homSubmodule N
    (mem_homSubmodule_iff.2 ⟨fun ν y hy ↦ hg.wt_mem ν y hy, fun i y ↦
      congrArg Subtype.val (hg.map_e i y), fun i y ↦ congrArg Subtype.val (hg.map_f i y)⟩)⟩

end HopfAlgebra.TriangularFrame
