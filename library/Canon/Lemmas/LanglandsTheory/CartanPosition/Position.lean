import Canon.Lemmas.LanglandsTheory.CartanPosition.DoubleCoset
import Canon.Lemmas.LanglandsTheory.CartanPosition.Functions
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames

/-!
# Every rational point of the Grassmannian has exactly one dominant position

A point of the Grassmannian of one point over an algebra that is the algebraically closed field
gives a loop, the transition from the trivialisation to a section of the modified bundle, well
defined up to arcs on both sides. Its positions are the cocharacters whose double coset has it,
so by the Cartan decomposition exactly one dominant cocharacter is a position.

## Main results

* `LanglandsTheory.exists_loop_hasPosition_iff`: the positions are those of a loop.
* `LanglandsTheory.existsUnique_hasPosition`: exactly one dominant position.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open ClassicalLanglands (discRing pointDiscIdeal toPuncturedAt)
open LanglandsStatement
open scoped PowerSeries LaurentSeries MonObj

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- Two torsors on the disc with one restriction to the punctured disc, the first trivialised,
give a loop, and the trivialisations moved into sections of the second are its double coset. -/
theorem exists_loop_transition {R R' : CommAlgCat.{u} k} (φ : R ≃ₐ[k] k⟦X⟧)
    (ψ : R' ≃ₐ[k] k⸨X⸩) {f : R ⟶ R'}
    (hf : ∀ r, ψ (f.hom r) = LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    {Q : SchemeTorsor (hopfGroup k H) (testScheme R')}
    {P₀ P₁ : SchemeTorsor (hopfGroup k H) (testScheme R)}
    (e₀ : SchemeTorsor.MapOver (testHom f) Q P₀) (e₁ : SchemeTorsor.MapOver (testHom f) Q P₁)
    (frame : testScheme R ⟶ P₀.tot) (hframe : frame ≫ P₀.proj = 𝟙 _) :
    ∃ g : LoopGroup k H k, ∀ c : testScheme R' ⟶ hopfGroup k H,
      (∃ (s : testScheme R ⟶ P₁.tot) (F E : testScheme R' ⟶ Q.tot)
          (a : testScheme R ⟶ hopfGroup k H), s ≫ P₁.proj = 𝟙 _ ∧
          (F ≫ Q.proj = 𝟙 _ ∧ F ≫ e₀.hom = testHom f ≫ frame) ∧
          (E ≫ Q.proj = 𝟙 _ ∧ E ≫ e₁.hom = testHom f ≫ s) ∧
          lift (lift F (testHom f ≫ a) ≫ Q.act) c ≫ Q.act = E) ↔
        ∃ a b : ArcGroup k H k, g = ArcGroup.toLoopGroup k H k a * testPointsEquiv ψ c *
          ArcGroup.toLoopGroup k H k b := by
  obtain ⟨s₀, hs₀⟩ : ∃ s : testScheme R ⟶ P₁.tot, s ≫ P₁.proj = 𝟙 _ :=
    exists_torsor_section φ P₁
  obtain ⟨F₀, hF₀, uF⟩ := existsUnique_restricted_section e₀ frame hframe
  obtain ⟨E₀, hE₀, -⟩ := existsUnique_restricted_section e₁ s₀ hs₀
  obtain ⟨g₀, hg₀, ug⟩ := existsUnique_lift_act Q F₀ E₀ (hF₀.1.trans hE₀.1.symm)
  have arc : ∀ a : testScheme R ⟶ hopfGroup k H, testPointsEquiv ψ (testHom f ≫ a) =
      ArcGroup.toLoopGroup k H k (testPointsEquiv φ a) := testPointsEquiv_comp hf
  have move : ∀ x y, lift (lift F₀ x ≫ Q.act) y ≫ Q.act = lift F₀ (x * y) ≫ Q.act :=
    fun x y => (Q.action.act_mul F₀ x y).symm
  refine ⟨testPointsEquiv ψ g₀, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨s, F, E, a, hs, hF, hE, he⟩
    obtain rfl := uF F hF
    obtain ⟨c₁, rfl, -⟩ := existsUnique_lift_act P₁ s₀ s (hs₀.trans hs.symm)
    have h₁ : E = lift E₀ (testHom f ≫ c₁) ≫ Q.act :=
      (existsUnique_restricted_section e₁ _ hs).unique hE (lift_act_restricted e₁ c₁ hE₀)
    rw [h₁, ← hg₀, move, move] at he
    have := (existsUnique_lift_act Q F _ (by
      rw [Category.assoc, SchemeTorsor.act, Q.act_proj, lift_fst_assoc])).unique he rfl
    refine ⟨testPointsEquiv φ a, (testPointsEquiv φ c₁)⁻¹, ?_⟩
    rw [map_inv, ← arc, ← arc, ← map_mul, this, map_mul, mul_inv_cancel_right]
  · rintro ⟨a, b, he⟩
    let c₁ := (testPointsEquiv φ).symm b⁻¹
    have hc₁ := lift_act_restricted e₁ c₁ hE₀
    refine ⟨lift s₀ c₁ ≫ P₁.act, F₀, _, (testPointsEquiv φ).symm a, ?_, hF₀, hc₁, ?_⟩
    · rw [Category.assoc, SchemeTorsor.act, P₁.act_proj, lift_fst_assoc, hs₀]
    · rw [← hg₀, move, move]
      refine congrArg (lift F₀ · ≫ Q.act) ((testPointsEquiv ψ).injective ?_)
      rw [map_mul, map_mul, arc, arc, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, he,
        map_inv, mul_inv_cancel_right]

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The value of a cocharacter at a unit, read in an isomorphic algebra. -/
theorem testPointsEquiv_cocharacterPoint {R : CommAlgCat.{u} k} {L : Type u} [CommRing L]
    [Algebra k L] (φ : R ≃ₐ[k] L) (l : Λ →+ ℤ) (v : (R : Type u)ˣ) :
    testPointsEquiv φ (GrassmannianPoint.cocharacterPoint P l v) =
      torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)
        ((Units.coeHom L).comp (zpowersHom Lˣ (Units.map φ.toAlgHom v))) := by
  refine (testPointsEquiv_algHomEquivSpec φ _).trans ?_
  rw [torusPoint]
  refine congrArg (Points.ofAlgHom k H) ((AlgHom.comp_assoc _ _ _).symm.trans ?_)
  refine congrArg (AlgHom.comp · _) (algHom_ext_single fun n => ?_)
  change φ (AddMonoidAlgebra.lift k R ℤ _ (AddMonoidAlgebra.single n 1)) =
    AddMonoidAlgebra.lift k L ℤ _ (AddMonoidAlgebra.single n 1)
  simp only [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, Units.coeHom_apply,
    zpowersHom_apply, ← map_zpow]
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- The labels of a point of one label are at one point. -/
theorem exists_forall_points_eq (A : RootedGrassmannianPoint k H X 0) :
    ∃ i, ∀ j, A.point.chain.points j = A.point.chain.points i := by
  have h : ∀ ρ : FactorisationOperation.{u + 1},
      ρ = FactorisationOperation.identity (FactorisationColour.whole 0 true) →
        ∃ i : FactorisationOperation.Label ρ, ∀ j, j = i := by
    rintro ρ rfl
    exact ⟨(0 : Fin 1), fun j => Subsingleton.elim (α := Fin 1) j 0⟩
  obtain ⟨i, hi⟩ := h _ A.operation_eq
  exact ⟨i, fun j => congrArg _ (hi j)⟩

/-- **The positions of a rational point are those of a loop.** -/
theorem exists_loop_hasPosition_iff (A : RootedGrassmannianPoint k H X 0)
    (hA : Function.Bijective (algebraMap k A.point.chain.algebra)) :
    ∃ g : LoopGroup k H k, ∀ l : Λ →+ ℤ, A.HasPosition P l ↔
      ∃ a b : ArcGroup k H k,
        g = ArcGroup.toLoopGroup k H k a * P.loopPoint l * ArcGroup.toLoopGroup k H k b := by
  obtain ⟨i₀, hi₀⟩ := exists_forall_points_eq A
  let C := A.point.chain
  let e := ChainPoint.endNode A.isHecke
  have h₀ := A.startNode_le_offNode
  have hp : ChainNode.pointsAt C.points Set.univ = {C.points i₀} := by
    refine Finset.ext fun q => (ChainNode.mem_pointsAt _).trans
      ⟨fun ⟨j, _, hj⟩ => ?_, fun hq => ⟨i₀, trivial, (Finset.mem_singleton.1 hq).symm⟩⟩
    rw [← hj, hi₀ j]
    exact Finset.mem_singleton_self _
  have he : ChainNode.pointsAt C.points ∅ = ∅ :=
    Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact hi.elim
  obtain ⟨φ, ψ, hres, ⟨ϖ₀, hϖ₀, hv₀⟩, hunit⟩ := exists_algEquiv_functions hA
    ((C.discOn Set.univ).punctured_subset) ((e.offPoints Set.univ).disc C.points).punctured_subset
    he rfl hp
  obtain ⟨g, hg⟩ := exists_loop_transition φ ψ
    (hres (ChainNode.discHom C.disjoint (e.around_le_offPoints Set.univ)) rfl)
    (C.restrict h₀) (C.restrict (e.around_le_offPoints Set.univ)) A.frame A.frame_proj
  refine ⟨g, fun l => hasPosition_iff_shape.trans ⟨?_, ?_⟩⟩
  · rintro ⟨-, s, hs, a, ϖ, v, hϖ, hv, hb⟩
    obtain ⟨a₁, b₁, hg₁⟩ := (hg (GrassmannianPoint.cocharacterPoint P l v)).1
      ⟨s, _, _, a, hs, ⟨ChainMoves.sectionAt_proj h₀ _ A.frame_proj,
        (ChainMoves.sectionAt_restrict _ _ _).trans (congrArg (· ≫ A.frame) (discMap_start A))⟩,
        ⟨ChainMoves.sectionAt_proj (e.around_le_offPoints Set.univ) _ hs,
          ChainMoves.sectionAt_restrict _ _ _⟩,
        ((C.torsor _).action.act_mul _ _ _).symm.trans hb⟩
    obtain ⟨w, hw⟩ := hunit ϖ hϖ
    rw [testPointsEquiv_cocharacterPoint, torusPoint_uniformiser P l w
      ((congrArg ψ hv).trans hw)] at hg₁
    exact ⟨a₁, _, hg₁.trans (by rw [mul_assoc, mul_assoc, ← map_mul, ← mul_assoc])⟩
  · rintro ⟨a₁, b₁, hg₁⟩
    obtain ⟨w, hw⟩ := hunit ϖ₀ hϖ₀
    have hne : ψ ((toPuncturedAt ((e.offPoints Set.univ).disc C.points).tuple
        ((e.offPoints Set.univ).disc C.points).puncturedLabels).hom ϖ₀) ≠ 0 :=
      fun h => one_ne_zero (α := k) (HahnSeries.single_eq_zero_iff.1 (hv₀.symm.trans h))
    obtain ⟨v, hv'⟩ := (IsUnit.mk0 _ hne).map ψ.symm
    have hv := hv'.trans (ψ.symm_apply_apply _)
    let T := torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)
      ((Units.coeHom _).comp (zpowersHom (PowerSeries k)ˣ w))
    obtain ⟨s, F, E, a, hs, hF, hE, heq⟩ := (hg (GrassmannianPoint.cocharacterPoint P l v)).2
      ⟨a₁, T⁻¹ * b₁, by
        rw [testPointsEquiv_cocharacterPoint, torusPoint_uniformiser P l w
          ((congrArg ψ hv).trans hw), map_mul, map_inv, hg₁]
        simp only [T]
        group⟩
    refine ⟨⟨CommAlgCat.isoMk (AlgEquiv.ofBijective (Algebra.ofId k _) hA).symm⟩,
      s, hs, a, ϖ₀, v, hϖ₀, hv, ?_⟩
    obtain rfl := ChainMoves.eq_sectionAt h₀ _ A.frame_proj hF.1
      (hF.2.trans (congrArg (· ≫ A.frame) (discMap_start A).symm))
    obtain rfl := ChainMoves.eq_sectionAt (e.around_le_offPoints Set.univ) _ hs hE.1 hE.2
    exact ((C.torsor _).action.act_mul _ _ _).trans heq

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **A rational point of the Grassmannian of one point has exactly one dominant position.** -/
theorem existsUnique_hasPosition (hH : IsReductive k H) (A : RootedGrassmannianPoint k H X 0)
    (hA : Function.Bijective (algebraMap k A.point.chain.algebra)) :
    ∃! l : Λ →+ ℤ, P.IsDominant l ∧ A.HasPosition P l := by
  obtain ⟨g, hg⟩ := exists_loop_hasPosition_iff P A hA
  exact (existsUnique_congr fun l => and_congr_right fun _ => (hg l).symm).1
    (existsUnique_isDominant_doubleCoset P hH g)

end LanglandsTheory
