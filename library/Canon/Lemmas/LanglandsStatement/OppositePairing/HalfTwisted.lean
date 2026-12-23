import Canon.Lemmas.DerivedGeometry.ChangedSheaf
import Canon.Lemmas.DerivedGeometry.NegatedSheavesZero
import Canon.Lemmas.LanglandsStatement.OppositePairing

/-!
# Half-twisted sheaves tell dg points apart

For two dg points of the gerbe of square roots of a line there is a half-twisted sheaf with
different modules at them.  A root over an algebra that is not zero differs from the root with the
opposite pairing, so this holds for a dg point and its image under the change of the pairing.

* `LanglandsStatement.exists_halfTwisted_ne`: different dg points.
* `LanglandsStatement.exists_halfTwisted_opposite_ne`: a dg point and the opposite one.
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} {L : StackLine X}

omit [Algebra ℚ k] in
/-- The edges of `-1` have equal ends. -/
theorem δ_zero_of_mem_negLoops
    {e : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋1⦌} (he : e ∈ negLoops L) :
    (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 0 e =
      (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}).δ 1 e := by
  obtain ⟨P, a, R, h, hR⟩ := he
  obtain ⟨⟨⟨⟨p, b⟩, hpb⟩, S⟩, hS⟩ := e
  obtain ⟨rfl, rfl⟩ : p = ComposableArrows.mk₁ ((gerbeNeg L).hom.app P) ∧
      b = (animatedAlgebras k).σ 0 a := Prod.ext_iff.1 h
  obtain rfl : S = (DGAlgebra k).σ 0 R := hR
  have hσ {K : SSet.{u + 1}} (x : K _⦋0⦌) : K.δ 0 (K.σ 0 x) = K.δ 1 (K.σ 0 x) :=
    (δ_comp_σ_self_apply (i := (0 : Fin 1)) x).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x).symm
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) (hσ a))) (hσ R))

/-- **Different dg points have different modules of some half-twisted sheaf.** -/
theorem exists_halfTwisted_ne
    {z z' : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌} (h : z' ≠ z) :
    ∃ F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
        (Prestack.sectionMap (squareRootGerbe L).deRham F).app _ z' ≠
          (Prestack.sectionMap (squareRootGerbe L).deRham F).app _ z := by
  have h₀ : Prestack.zeroSheaf (squareRootGerbe L).deRham ∈ (halfTwisted L).obj (op ⦋0⦌) :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun e he => by
      obtain ⟨P, a, R, -, hR⟩ := he
      exact Prestack.isNegatedBy_zeroSheaf e R hR
  by_cases hz : (Prestack.sectionMap (squareRootGerbe L).deRham (Prestack.zeroSheaf _)).app _ z' =
      (Prestack.sectionMap (squareRootGerbe L).deRham (Prestack.zeroSheaf _)).app _ z
  · obtain ⟨F, c, hc, hA, hF⟩ := Prestack.exists_changed_sheaf
      (Prestack.zeroSheaf (squareRootGerbe L).deRham) (A := Subcomplex.ofSimplex z) (w := z')
      fun h' => h (InfinityCat.eq_of_mem_ofSimplex_vertex z h' (Subcomplex.mem_ofSimplex_obj z))
    refine ⟨F, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun e he => ?_, fun h' => hF ?_⟩
    · exact Prestack.IsNegatedBy.of_isInvertibleEdge c hc (δ_zero_of_mem_negLoops he)
        ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h₀ e he)
    · have hA' := ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋0⦌))
        ⟨z, Subcomplex.mem_ofSimplex_obj z⟩
      exact h'.trans (hA'.trans hz.symm)
  · exact ⟨_, h₀, hz⟩

omit [Algebra ℚ k] in
/-- A square root over an algebra that is not zero and in which `2` is invertible is not the one
with the opposite pairing. -/
theorem SquareRootPoint.opposite_ne (P : SquareRootPoint L) [Nontrivial (X.p.obj P.point)]
    (h2 : IsUnit (2 : X.p.obj P.point)) : P.opposite ≠ P := by
  intro h
  have hsq : -P.square = P.square := eq_of_heq (SquareRootPoint.mk.inj h).2.2
  have h₀ (x y : P.root) : P.square x y = 0 := by
    have h' : -P.square x y = P.square x y := congrArg (fun q => q x y) hsq
    refine h2.smul_eq_zero.1 ?_
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.1 h'
  have hL (z : L.module P.point) : z = 0 := by
    obtain ⟨w, rfl⟩ := P.square_surjective z
    exact DFunLike.congr_fun (TensorProduct.ext' h₀ : TensorProduct.lift P.square = 0) w
  exact one_ne_zero (FaithfulSMul.eq_of_smul_eq_smul (M := X.p.obj P.point)
    fun z : L.module P.point => (hL _).trans (hL _).symm)

omit [Algebra ℚ k] in
variable (L) in
/-- The bundle and root of a dg point. -/
def dgPointRoot (z : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    SquareRootPoint L :=
  ComposableArrows.left (z.1.1.1.1 : ComposableArrows (SquareRootPoint L) 0)

/-- **A dg point and the one with the opposite pairing have different modules of some half-twisted
sheaf**, over every algebra that is not zero. -/
theorem exists_halfTwisted_opposite_ne
    (z : (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (hz : Nontrivial (X.p.obj (dgPointRoot L z).point)) :
    ∃ F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
        (Prestack.sectionMap (squareRootGerbe L).deRham F).app _ ((Prestack.dgPointsMap
          (ClassicalPrestack.deRhamMap (oppositePairing L))).app _ z) ≠
          (Prestack.sectionMap (squareRootGerbe L).deRham F).app _ z := by
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.2 two_ne_zero
  have h2' := (h2.map (algebraMap ℚ k)).map (algebraMap k (X.p.obj (dgPointRoot L z).point))
  rw [map_ofNat, map_ofNat] at h2'
  exact exists_halfTwisted_ne fun h =>
    (dgPointRoot L z).opposite_ne h2' (congrArg (dgPointRoot L) h)

end LanglandsStatement

end
