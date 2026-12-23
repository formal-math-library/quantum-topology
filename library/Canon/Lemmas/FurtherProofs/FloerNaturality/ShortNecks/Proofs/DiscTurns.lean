/-
Maps to the circle along the discs of short necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckDiscs

/-!
# Turns along the discs of a short neck

A map of the old surface to the circle that is one on the disc of the neck has a continuation to the
surface of the neck.  Where a disc is split the products of the continuation are those of the map
along the points outside.  Along a low disc they turn as along a disc of the class of the diagram
that gives the domain.

## Main definitions

* `FurtherProofs.FloerNaturality.ShortNeck.TurnsAs`: strips that turn as a disc of the diagram.

## Main results

* `FurtherProofs.FloerNaturality.ShortNeck.turnsAs_of_model`: discs that turn so on the model.
* `FurtherProofs.FloerNaturality.ShortNeck.LowDisc.turnsAs`: low discs.
-/

open Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab FloerAnalysis.SymFamily
open FloerAnalysis.PairBlend HeegaardFloer SymmetricProductSpace FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  {M : ShortNeck N A J U K b P} {x y : D.Generator}
  {g : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

variable (M x y g) in
/-- The strip `v` turns from `x` to `y` as the disc `g`, for all maps of the old surface to the
circle that are one on the disc of the neck. -/
def ShortNeck.TurnsAs (v : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1)) : Prop :=
  ∀ V : C(D.Surface, Circle),
    (∀ a ∈ (N.coord.coord 0).source, ‖N.coord.coord 0 a‖ ≤ 2 → V a = 1) →
    ∃ G : C(closedBall (0 : ℂ) 1, Circle),
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), v z ∈ M.split.target →
        stripForm G z = ClassExistence.productMap V (M.outerPoints (v z))) ∧
      (G StripPath.bottomPoint = ClassExistence.productMap V x.1 ∧
        G StripPath.topPoint = ClassExistence.productMap V y.1) ∧
      ∀ Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (Θ z) = G z) →
        (∀ z, Circle.exp (Θ' z) = ClassExistence.productMap V (g z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          Θ' StripPath.topPoint - Θ' StripPath.bottomPoint

/-- **A disc of the neck turns as a disc of the diagram** when it does so on the model for the maps
that are one on the torus. -/
theorem ShortNeck.turnsAs_of_model
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.marking.Carrier (D.d + 1))}
    {q r : AngleTorus} (hq : q ∉ (torusCoordinates.coord 0).source)
    (hr : r ∉ (torusCoordinates.coord 0).source)
    (hbot : u StripPath.bottomPoint = M.split (x.1, M.torusPart q))
    (htop : u StripPath.topPoint = M.split (y.1, M.torusPart r))
    (H : ∀ (V : C(D.Surface, Circle)) (W : C(ModelSurface M.small, Circle)),
      (∀ p ∈ (oldMap M.small).source, W (oldMap M.small p) = V p) →
      (∀ t ∈ (newMap M.small).source, W (newMap M.small t) = 1) →
      ∀ Θ Θ' : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (Θ z) =
        ClassExistence.productMap W (SymmetricProductSpace.map M.marking.map.symm (u z))) →
      (∀ z, Circle.exp (Θ' z) = ClassExistence.productMap V (g z)) →
        Θ StripPath.topPoint - Θ StripPath.bottomPoint =
          Θ' StripPath.topPoint - Θ' StripPath.bottomPoint) :
    M.TurnsAs x y g (stripForm u) := by
  intro V hV
  obtain ⟨h0, h1, h2, h3⟩ := M.sqrt_bounds
  obtain ⟨W, hWold, hWnew⟩ := exists_model_circleMap (D := D) (c := M.small) (W := V) fun a ha => by
    obtain ⟨h4, h5⟩ := (M.shrunk.mem_source a).1 ha
    exact hV a h4 (by linarith)
  let W' : C(M.marking.Carrier, Circle) :=
    W.comp ⟨M.marking.map.symm, M.marking.map.symm.continuous⟩
  have hW' : ∀ p, W' (M.marking.map p) = W p := fun p =>
    congrArg W (M.marking.map.symm_apply_apply p)
  have hsplit : ∀ p ∈ M.split.source, ClassExistence.productMap W' (M.split p) =
      ClassExistence.productMap V p.1 := fun p hp => by
    obtain ⟨hsrc, hin⟩ := (mem_splitChart_source _ _ _).1 hp
    refine productMap_gluePoint _ (fun a ha => (hW' _).trans (hWold a (M.outer_source_subset
      (hsrc a ha)))) ?_
    obtain ⟨a, ha | ⟨q, ⟨hq, hqs, hqb⟩, rfl⟩, hap⟩ := hin
    · refine (congrArg W' hap.symm).trans ((hW' a).trans ?_)
      rw [← (newMap M.small).right_inv ha]
      exact hWnew _ ((newMap M.small).map_target ha)
    · refine (congrArg W' hap.symm).trans ((hW' _).trans ((hWold q hq).trans (hV q hqs ?_)))
      linarith [mem_ball_zero_iff.1 hqb]
  have hmem : ∀ (z : D.Generator) {e : AngleTorus}, e ∉ (torusCoordinates.coord 0).source →
      (z.1, M.torusPart e) ∈ M.split.source := fun z _ =>
    M.mem_split_source fun a => N.notMem_of_mem_torus N.notMem_source.1 z.2.1
  refine ⟨(ClassExistence.productMap (d := D.d + 1) W').comp u, fun z hz hs => ?_,
    ⟨(congrArg _ hbot).trans (hsplit _ (hmem x hq)), (congrArg _ htop).trans
      (hsplit _ (hmem y hr))⟩, fun Θ Θ' hΘ => H V W hWold hWnew Θ Θ' fun z => (hΘ z).trans ?_⟩
  · have h4 : stripForm ((ClassExistence.productMap (d := D.d + 1) W').comp u) z =
        ClassExistence.productMap W' (stripForm u z) := by
      simp only [stripForm, diskExtension]
      split_ifs <;> rfl
    exact h4.trans ((congrArg _ (M.split.right_inv hs).symm).trans
      (hsplit _ (M.split.map_target hs)))
  · show ((points (u z)).map W').prod =
      ((points (SymmetricProductSpace.map M.marking.map.symm (u z))).map W).prod
    rw [points_map, Multiset.map_map]
    rfl

/-- **A low disc turns as a disc of the diagram** whose domain is its own up to a constant. -/
theorem ShortNeck.LowDisc.turnsAs (X : M.LowDisc x y)
    (hg : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 g)
    {f : D.Surface → ℤ} {m : ℤ} {h : M.marking.Carrier → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨g, hg⟩) f)
    (hh : IsDomain (range ∘ M.diagram.lower) (range ∘ M.diagram.upper) X.whitneyClass h)
    (hmod : IsModelDomain D M.small (fun p => f p + m) (h ∘ M.marking.map)) :
    M.TurnsAs x y g (stripForm X.disc) := by
  obtain ⟨-, hW, -, -⟩ := id X.mem
  exact M.turnsAs_of_model (mk_notMem_torusCoord_source 1).1 (mk_notMem_torusCoord_source 1).1
    ((hW.1 _ rfl).trans (M.coe_generator x)) ((hW.2.1 _ rfl).trans (M.coe_generator y))
    fun V W hWold hWnew Θ Θ' hΘ hΘ' => turn_eq_turn_of_model M.shrunk.target
      (disjoint_source_of_shrunk M.shrunk N.disjoint) hWold hWnew X.isWhitneyDisk_read
      (X.isDomain_read hh) hg hf hmod.old hΘ hΘ'

end FurtherProofs.FloerNaturality
