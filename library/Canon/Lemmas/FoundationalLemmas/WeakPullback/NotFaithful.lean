import Canon.Lemmas.FoundationalLemmas.WeakPullback.Isofibration
import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLift
import Canon.Lemmas.SSet.CofreeCochains
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.SSet.MappingSpacePoint
import Mathlib.Data.ZMod.Basic

/-!
# A weak homotopy pullback whose comparison functor is not faithful

Let `F` be the contractible simplicial set of cochains with values in `ℤ/2` and `q : F ⟶ B` its
Kan fibration onto `K(ℤ/2, 2) ⊗ F`, given by one coboundary.  The pullback of `q` along itself is
`K(ℤ/2, 1) ⊗ F`, a weak homotopy pullback.  The loop of the nonzero cocycle and the identity are
two different arrows of its homotopy category whose images in the two copies of `F` agree.  So a
weak homotopy pullback has comparison functors that are full and conservative, and need not be
faithful.

## Main result

* `FoundationalLemmas.WeakPullback.exists_not_faithful`.
-/

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits
  Simplicial Opposite SSet HomotopicalAlgebra
open SSet.Truncated (HomotopyCategory)

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas.WeakPullback

/-- A Kan fibration out of a Kan complex is an isofibration: every edge lifts, and every edge of a
Kan complex is invertible. -/
theorem isIsofibration_of_fibration {X Y : SSet.{0}} [KanComplex X] [Quasicategory Y] (f : X ⟶ Y)
    [Fibration f] : InfinityCat.IsIsofibration f := by
  refine ⟨inferInstance, inferInstance, ⟨MorphismProperty.antitone_rlp innerHornInclusions_le_J _
    ((fibration_iff f).1 inferInstance)⟩, fun x y e _ => ?_⟩
  obtain ⟨a, ha, hae⟩ := FusionFieldTheory.exists_edge_lift f e.edge x e.src_eq.symm
  exact ⟨_, Edge.mk a ha rfl,
    (InfinityCat.isInvertibleEdge_of_kanComplex (Edge.mk a ha rfl)).nonempty_invStruct, hae⟩

end ComplementaryLemmas.WeakPullback

namespace FoundationalLemmas.WeakPullback

/-- The 1-cochain on a standard simplex that is `1` on the edges from `0` to `1`. -/
def indicator (m : ℕ) (θ : (Δ[m] : SSet.{0}) _⦋1⦌) : ZMod 2 :=
  if (stdSimplex.asOrderHom θ 0).val = 0 ∧ (stdSimplex.asOrderHom θ 1).val = 1 then 1 else 0

/-- On the edge `Δ[1]` the indicator is a cocycle. -/
theorem coboundary_indicator_one : coboundary (indicator 1) = 0 := by
  funext θ
  have h₁ : stdSimplex.asOrderHom θ 0 ≤ stdSimplex.asOrderHom θ 1 :=
    (stdSimplex.asOrderHom θ).monotone (by decide)
  have h₂ : stdSimplex.asOrderHom θ 1 ≤ stdSimplex.asOrderHom θ 2 :=
    (stdSimplex.asOrderHom θ).monotone (by decide)
  let g : Fin 2 → Fin 2 → ZMod 2 := fun a b => if a.val = 0 ∧ b.val = 1 then 1 else 0
  have key : ∀ a b c : Fin 2, a ≤ b → b ≤ c → g b c + -g a c + g a b = 0 := by decide
  refine Eq.trans ?_ (key _ _ _ h₁ h₂)
  change ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • indicator 1 ((Δ[1] : SSet.{0}).δ j θ) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_one_pow,
    one_smul, neg_smul]
  rfl

/-- The cochains with values in `ℤ/2`, a contractible Kan complex. -/
abbrev Cochains : SSet.{0} := cofreeCochains.allDegrees (ZMod 2)

/-- The family of cochains on a standard simplex whose only nonzero member is a given 1-cochain,
in the copy `(1, 0)`. -/
def single {m : ℕ} (f : (Δ[m] : SSet.{0}) _⦋1⦌ → ZMod 2) : Δ[m] ⟶ Cochains :=
  cofreeCochains.lift (Function.update (fun _ => 0) ((1, 0) : ℕ × ℕ) f)

/-- A face of the family of one cochain is the family of the face of the cochain. -/
theorem comp_single {m k : ℕ} (g : (Δ[k] : SSet.{0}) ⟶ Δ[m])
    (f : (Δ[m] : SSet.{0}) _⦋1⦌ → ZMod 2) : g ≫ single f = single (pullCochain g f) := by
  refine cofreeCochains.hom_ext fun i => ?_
  rw [pullCochain_comp, single, single, cofreeCochains.pullCochain_lift,
    cofreeCochains.pullCochain_lift]
  obtain rfl | hi := eq_or_ne i ((1, 0) : ℕ × ℕ)
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, pullCochain_zero]

/-- The corner of the pullback of the fibration along itself. -/
abbrev Corner : SSet.{0} := cocycleSpace (ZMod 2) 1 ⊗ Cochains

/-- The loop of the nonzero cocycle, over the zero cochains. -/
def loopMap : (Δ[1] : SSet.{0}) ⟶ Corner :=
  CartesianMonoidalCategory.lift (cocycleSpace.lift (indicator 1) coboundary_indicator_one)
    (single 0)

/-- The vertex at which the loop is based. -/
def basePoint : Corner _⦋0⦌ := yonedaEquiv (stdSimplex.δ 1 ≫ loopMap)

/-- The indicator vanishes on a face that misses `0` or misses `1`. -/
theorem pullCochain_δ_indicator {m : ℕ} {j : Fin (m + 2)} (hj : j.val ≤ 1) :
    pullCochain (stdSimplex.δ j) (indicator (m + 1)) = 0 := by
  funext θ
  have e : ∀ k, stdSimplex.asOrderHom ((stdSimplex.δ j).app _ θ) k =
      j.succAbove (stdSimplex.asOrderHom θ k) := fun _ => rfl
  simp only [pullCochain_apply, indicator, e, Pi.zero_apply]
  refine if_neg fun ⟨h₀, h₁⟩ => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with h | h
  · obtain rfl : j = 0 := Fin.ext h
    simp at h₀
  · obtain rfl : j = 1 := Fin.ext h
    exact Fin.succAbove_ne _ _ (Fin.ext h₁)

/-- The two ends of the loop agree. -/
theorem δ_loopMap (j : Fin 2) :
    stdSimplex.δ j ≫ loopMap = CartesianMonoidalCategory.lift
      (cocycleSpace.lift 0 coboundary_zero) (single 0) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (cocycleSpace.hom_ext ?_) ?_
  · rw [Category.assoc, loopMap, lift_fst, lift_fst, pullCochain_comp,
      cocycleSpace.pullCochain_lift, cocycleSpace.pullCochain_lift,
      pullCochain_δ_indicator (Nat.lt_succ_iff.1 j.isLt)]
  · rw [Category.assoc, loopMap, lift_snd, lift_snd, comp_single, pullCochain_zero]

/-- The loop of the nonzero cocycle. -/
def loop : Edge basePoint basePoint :=
  Edge.mk (yonedaEquiv loopMap) (stdSimplex.yonedaEquiv_δ_comp _ _).symm
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (congrArg yonedaEquiv ((δ_loopMap 0).trans (δ_loopMap 1).symm)))

/-- The second image of the loop is degenerate. -/
theorem snd_loop : (snd _ _ : Corner ⟶ Cochains).app _ loop.edge =
    (Edge.id ((snd _ _ : Corner ⟶ Cochains).app _ basePoint)).edge := by
  change (snd _ _ : Corner ⟶ Cochains).app _ (yonedaEquiv loopMap) =
    Cochains.σ 0 ((snd _ _ : Corner ⟶ Cochains).app _ (yonedaEquiv (stdSimplex.δ 1 ≫ loopMap)))
  rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, loopMap, lift_snd, comp_single,
    pullCochain_zero, ← stdSimplex.yonedaEquiv_σ_comp, comp_single, pullCochain_zero]

/-- The first image of the loop is the edge of the indicator. -/
theorem addCocycle_loopMap :
    loopMap ≫ cofreeCochains.addCocycle (ZMod 2) 1 = single (indicator 1) := by
  refine cofreeCochains.hom_ext fun i => ?_
  rw [pullCochain_comp, cofreeCochains.addCocycle, cofreeCochains.pullCochain_lift, single,
    cofreeCochains.pullCochain_lift]
  obtain rfl | hi := eq_or_ne i ((1, 0) : ℕ × ℕ)
  · rw [Function.update_self, Function.update_self]
    funext θ
    have h₁ : pullCochain loopMap (pullCochain (fst _ _) cocycleSpace.gen) = indicator 1 := by
      rw [← pullCochain_comp, loopMap, lift_fst, cocycleSpace.pullCochain_lift]
    have h₂ : pullCochain loopMap (pullCochain (snd _ _) (cofreeCochains.gen ((1, 0) : ℕ × ℕ))) =
        0 := by
      rw [← pullCochain_comp, loopMap, lift_snd, single, cofreeCochains.pullCochain_lift,
        Function.update_self]
    exact (congrArg₂ (· + ·) (congrFun h₁ θ) (congrFun h₂ θ)).trans (add_zero _)
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, ← pullCochain_comp, loopMap, lift_snd,
      single, cofreeCochains.pullCochain_lift, Function.update_of_ne hi]

/-- A triangle of cochains that contracts the first image of the loop. -/
def triangle : Edge.CompStruct (loop.map (cofreeCochains.addCocycle (ZMod 2) 1))
    (Edge.id _) (Edge.id _) :=
  have zero₁ : (Edge.id ((cofreeCochains.addCocycle (ZMod 2) 1).app _ basePoint)).edge =
      yonedaEquiv (single (0 : (Δ[1] : SSet.{0}) _⦋1⦌ → ZMod 2)) := by
    change Cochains.σ 0 _ = _
    rw [basePoint, ← yonedaEquiv_comp, Category.assoc, addCocycle_loopMap, comp_single,
      pullCochain_δ_indicator le_rfl, ← stdSimplex.yonedaEquiv_σ_comp, comp_single,
      pullCochain_zero]
  Edge.CompStruct.mk (yonedaEquiv (single (indicator 2)))
    (by
      change _ = (cofreeCochains.addCocycle (ZMod 2) 1).app _ (yonedaEquiv loopMap)
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp, addCocycle_loopMap, comp_single]
      congr 2
      funext θ
      have e : ∀ (x : Fin 2), ((2 : Fin 3).succAbove x).val = x.val := by decide
      exact if_congr (by
        change ((2 : Fin 3).succAbove (stdSimplex.asOrderHom θ 0)).val = 0 ∧
          ((2 : Fin 3).succAbove (stdSimplex.asOrderHom θ 1)).val = 1 ↔ _
        rw [e, e]) rfl rfl)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, comp_single, pullCochain_δ_indicator (Nat.zero_le 1),
      zero₁])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, comp_single, pullCochain_δ_indicator le_rfl, zero₁])

/-- The loop is not homotopic to the identity. -/
theorem homMk_loop_ne :
    HomotopyCategory.homMk loop.toTruncated ≠
      𝟙 (HomotopyCategory.mk (V := (truncation 2).obj Corner) basePoint) := by
  intro h
  have := cocycleSpace.kanComplex (ZMod 2) 1
  have e := congrArg (fun t => (mapHo (fst _ _ : Corner ⟶ _)).map t) h
  rw [CategoryTheory.Functor.map_id] at e
  obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (loop.map (fst _ _))
    (Edge.id _) (Edge.id _)).2 ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans (e.trans (HomotopyCategory.homMk_id _).symm)))
  have hc : ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
      cocycleSpace.gen ((cocycleSpace (ZMod 2) 1).δ j t.simplex) = (0 : ZMod 2) :=
    congrFun (cocycleSpace.coboundary_gen (A := ZMod 2) (n := 1)) t.simplex
  rw [Fin.sum_univ_three, t.d₀, t.d₁, t.d₂] at hc
  have h₁ : cocycleSpace.gen (loop.map (fst _ _ : Corner ⟶ cocycleSpace (ZMod 2) 1)).edge =
      indicator 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
    change pullCochain (fst _ _) cocycleSpace.gen (yonedaEquiv loopMap) = _
    exact congrFun (cocycleSpace.pullCochain_lift (indicator 1) coboundary_indicator_one)
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  rw [h₁, show indicator 1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 1 from if_pos ⟨rfl, rfl⟩] at hc
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_one_pow,
    one_smul, neg_smul] at hc
  have key : ∀ x : ZMod 2, x + -x + 1 ≠ 0 := by decide
  exact key _ hc

/-- Mapping out of the point is natural in the target. -/
theorem sHomStdSimplexZeroIso_inv_naturality {X Y : SSet.{0}} (f : X ⟶ Y) :
    f ≫ (sHomStdSimplexZeroIso Y).inv =
      (sHomStdSimplexZeroIso X).inv ≫ eHomWhiskerLeft SSet Δ[0] f := by
  let i := (isTerminalTensorUnit (C := SSet.{0})).uniqueUpToIso stdSimplex.isTerminalObj₀
  let U : 𝟭 SSet.{0} ≅ ihom (𝟙_ SSet.{0}) := MonoidalClosed.unitNatIso
  change f ≫ U.hom.app Y ≫ eHomWhiskerRight SSet i.inv Y =
    (U.hom.app X ≫ eHomWhiskerRight SSet i.inv X) ≫ eHomWhiskerLeft SSet Δ[0] f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (U.hom.naturality f)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (U.hom.app X ≫ ·) (eHom_whisker_exchange SSet i.inv f)).trans
        (Category.assoc _ _ _).symm)))

/-- The functor of homotopy categories of a commuting square, on an arrow whose image is an
identity. -/
theorem map_map_eq_id {X X' Y Y' : SSet.{0}} (f : X ⟶ Y) (g : X ⟶ X') (h : Y ⟶ Y')
    (f' : X' ⟶ Y') (w : f ≫ h = g ≫ f') {x : X _⦋0⦌} (e : Edge x x)
    (he : (mapHo f).map (HomotopyCategory.homMk e.toTruncated) = 𝟙 _) :
    (mapHo f').map ((mapHo g).map (HomotopyCategory.homMk e.toTruncated)) = 𝟙 _ := by
  have hcomp : mapHo g ⋙ mapHo f' = mapHo f ⋙ mapHo h := by
    refine HomotopyCategory.functor_ext (fun a => ?_) fun a b d => ?_
    · exact congrArg (fun t : X ⟶ Y' =>
        HomotopyCategory.mk (V := (truncation 2).obj Y') (t.app (op ⦋0⦌) a)) w.symm
    · exact (InfinityCat.TwoCells.eqToHom_homMk_eqToHom _ _
        (congrArg (fun t : X ⟶ Y' => t.app (op ⦋1⦌) d.edge) w) _ _).symm
  refine (Functor.congr_hom hcomp (HomotopyCategory.homMk e.toTruncated)).trans ?_
  rw [Functor.comp_map, he, CategoryTheory.Functor.map_id]
  simp

/-- **A weak homotopy pullback whose comparison functor at the point is not faithful.** -/
theorem exists_not_faithful :
    ∃ (P E B : SSet.{0}) (q : E ⟶ B) (π₁ π₂ : P ⟶ E), IsWeakHomotopyPullback q q π₁ π₂ ∧
      ∃ (z : hoFunctor.obj (sHom Δ[0] P)) (w : z ⟶ z), w ≠ 𝟙 z ∧
        (hoEHomMap Δ[0] π₁).map w = 𝟙 _ ∧ (hoEHomMap Δ[0] π₂).map w = 𝟙 _ := by
  have := cofreeCochains.kanComplex (A := ZMod 2) (deg := (Prod.fst : ℕ × ℕ → ℕ))
  have := cocycleSpace.kanComplex (ZMod 2) 2
  have hB : Quasicategory (cocycleSpace (ZMod 2) (1 + 1) ⊗ Cochains) :=
    InfinityCat.quasicategory_tensorObj _ _
  have := cofreeCochains.fibration_nextStage (A := ZMod 2) (n := 1)
  refine ⟨Corner, Cochains, _, _, _, _, isWeakHomotopyPullback_of_isPullback
    (ComplementaryLemmas.WeakPullback.isIsofibration_of_fibration (cofreeCochains.nextStage (ZMod 2) 1))
    cofreeCochains.isPullback_nextStage,
    _, (mapHo (sHomStdSimplexZeroIso Corner).inv).map (HomotopyCategory.homMk loop.toTruncated),
    fun h => homMk_loop_ne ?_, ?_, ?_⟩
  · let Θ := Cat.equivOfIso (hoFunctor.mapIso (sHomStdSimplexZeroIso Corner))
    exact Θ.inverse.map_injective (h.trans (Θ.inverse.map_id _).symm)
  · refine map_map_eq_id (cofreeCochains.addCocycle (ZMod 2) 1) _
      (sHomStdSimplexZeroIso Cochains).inv _ (sHomStdSimplexZeroIso_inv_naturality _) loop ?_
    exact (Category.comp_id _).symm.trans
      (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).symm.trans
        (HomotopyCategory.homMk_comp_homMk triangle.toTruncated)).trans
        (HomotopyCategory.homMk_id _))
  · refine map_map_eq_id (snd (cocycleSpace (ZMod 2) 1) Cochains) _
      (sHomStdSimplexZeroIso Cochains).inv _
      (sHomStdSimplexZeroIso_inv_naturality _) loop ?_
    exact (congrArg (fun t : Edge _ _ => HomotopyCategory.homMk t.toTruncated)
      (Edge.ext snd_loop : loop.map (snd _ _) = Edge.id _)).trans (HomotopyCategory.homMk_id _)

end FoundationalLemmas.WeakPullback
