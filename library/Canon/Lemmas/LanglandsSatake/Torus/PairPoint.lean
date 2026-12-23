import Canon.LanglandsStatement.Satake.Fusion.Product
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.SectionValues

/-!
# Exchange of the two points of the curve

The involution `Δ(σ)` of the rational points of the Beilinson–Drinfeld Grassmannian of a torus over
`X²` is continuous and carries the values of a section over `X²` to those of its image.  So it
carries the points with `a` over the first and `b` over the second point of the curve to those with
`b` over the first and `a` over the second.

## Main results

* `LanglandsStatement.IsFusionSection.exchange`: the image of a section through two points.
* `LanglandsStatement.PairPoint.exchange_exchange`: it is an involution.
* `LanglandsStatement.PairPoint.exchange_mem_closure_iff`: it exchanges the closures of the strata.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Topology
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus

namespace LanglandsStatement

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))}

/-- The exchange of the square is an involution. -/
theorem exchangePair_comp_exchangePair :
    exchangePair X ≫ exchangePair X = 𝟙 (power X (ULift.{u} Bool)) := by
  rw [exchangePair, powerMap_comp]
  refine power_hom_ext fun i => ?_
  rw [powerMap, coord_tuple, Function.comp_apply]
  simp

variable [IsSeparated X.hom]
  {s : TrivialisedTorsor.Class (torusScheme k M)
    (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))} {a b : TorusGrassmannianPoints k M}

/-- The involution `Δ_σ` carries a section through `a` and `b` to one through `b` and `a`. -/
theorem IsFusionSection.exchange [IsAlgClosed k] (h : IsFusionSection a b s) :
    IsFusionSection b a (exchangeSection s) := by
  intro z hz
  let U := offGraphs (𝟙 (power X (ULift.{u} Bool)))
  let φ : X ⟶ X ⊗ power X (ULift.{u} Bool) := lift (𝟙 X) (toUnit X ≫ z)
  have hφ : φ ≫ X ◁ exchangePair X = lift (𝟙 X) (toUnit X ≫ z ≫ exchangePair X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [φ]
  have hU : (X ◁ exchangePair X).left ⁻¹ᵁ U = U := by
    refine le_antisymm (fun x hx => ?_) offGraphs_le_exchangePair
    have hx' := offGraphs_le_exchangePair hx
    change ((X ◁ exchangePair X).left ≫ (X ◁ exchangePair X).left) x ∈ U at hx'
    rwa [← Over.comp_left, ← MonoidalCategory.whiskerLeft_comp, exchangePair_comp_exchangePair,
      MonoidalCategory.whiskerLeft_id] at hx'
  have hz' : ∀ i, coord (z ≫ exchangePair X) i = coord z ⟨!i.down⟩ :=
    coord_comp_powerMap _ _
  obtain ⟨r, hr, ha, hb⟩ := h (z ≫ exchangePair X) (by simpa [hz'] using hz.symm)
  have key : ∀ V (hV : V = (lift (𝟙 X) (toUnit X ≫ z ≫ exchangePair X)).left ⁻¹ᵁ U),
      ∃ r' : TrivialisedTorsor (torusScheme k M) (openInclusion V),
        r'.toClass = s.pullbackOpen (lift (𝟙 X) (toUnit X ≫ z ≫ exchangePair X)) hV.le ∧
          HasLoopClassAt r' (coord z ⟨false⟩) b ∧ HasLoopClassAt r' (coord z ⟨true⟩) a := by
    rintro _ rfl
    exact ⟨r, hr, by simpa [hz'] using hb, by simpa [hz'] using ha⟩
  obtain ⟨r', hr', hab⟩ := key (φ.left ⁻¹ᵁ U) (by rw [← hφ]; exact congrArg (φ.left ⁻¹ᵁ ·) hU.symm)
  refine ⟨r', hr'.trans ?_, hab⟩
  exact (TrivialisedTorsor.Class.pullbackOpen_congr _ hφ.symm _).trans
    (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).symm

variable (s) in
/-- The image of a section under the involution is the diagonal map of the exchange, followed by the
change of base along the exchange. -/
theorem exchangeSection_eq_repeatCoordinates :
    (Point.mk (𝟙 (power X (ULift.{u} Bool))) (exchangeSection s) :
        Point X (torusScheme k M) (ULift.{u} Bool) _) =
      ((Point.mk (𝟙 (power X (ULift.{u} Bool))) s).repeatCoordinates exchangeIndex_surjective).map
        (exchangePair X) := by
  refine Point.ext_of_pullbackOpen ?_ ?_
  · dsimp only [Point.map, Point.repeatCoordinates]
    rw [Category.id_comp]
    exact exchangePair_comp_exchangePair.symm
  · dsimp only [Point.map, Point.repeatCoordinates, exchangeSection]
    refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen s _ _ _ _).trans ?_
    refine Eq.trans ?_ (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen s _ _ _ _).symm
    exact TrivialisedTorsor.Class.pullbackOpen_congr s (by simp) _

namespace PairPoint

/-- The pair of points of the curve under the exchange. -/
theorem x_exchange (y : PairPoint M X) : Point.x y.exchange = Point.x y ≫ exchangePair X :=
  rfl

/-- The exchange exchanges the points of the curve. -/
@[simp]
theorem coordinate_exchange (y : PairPoint M X) (i : Bool) :
    y.exchange.coordinate i = y.coordinate !i := by
  unfold coordinate
  rw [x_exchange, coord_comp, exchangePair, coord_comp_powerMap, coord_comp]

/-- Exchanging twice changes nothing. -/
@[simp]
theorem exchange_exchange (y : PairPoint M X) : y.exchange.exchange = y := by
  have hx : Point.x y.exchange.exchange = Point.x y := by
    rw [x_exchange, x_exchange, Category.assoc, exchangePair_comp_exchangePair, Category.comp_id]
  refine Point.ext_of_pullbackOpen hx ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  exact (TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _).trans
    (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

/-- The exchange is continuous. -/
theorem continuous_exchange : Continuous (exchange : PairPoint M X → PairPoint M X) :=
  continuous_zariskiTopologyPoints (k := k)
    (F := grassmannian X (torusScheme k M) (ULift.{u} Bool))
    (G := grassmannian X (torusScheme k M) (ULift.{u} Bool))
    (fun R => (diagonal X (torusScheme k M) (ULift.{u} Bool) exchangeIndex_surjective).app R)
    fun _ _ => Point.map_repeatCoordinates exchangeIndex_surjective _ _

/-- The exchange carries the values of a section to those of its image. -/
theorem exchange_sectionPoint (z : algSpecObj (CommAlgCat.of k k) ⟶ power X (ULift.{u} Bool)) :
    exchange (sectionPoint s z) = sectionPoint (exchangeSection s) (z ≫ exchangePair X) := by
  refine Eq.trans ?_ (congrArg (Point.map (z ≫ exchangePair X))
    (exchangeSection_eq_repeatCoordinates s)).symm
  rw [Point.map_map, Category.assoc, exchangePair_comp_exchangePair, Category.comp_id]
  exact Point.map_repeatCoordinates _ _ _

variable [IsAlgClosed k] {y : PairPoint M X}

/-- The exchange carries the points with `b` first and `a` second to those with `a` first. -/
theorem exchange_mem_pairStratum (h : y ∈ pairStratum b a) : y.exchange ∈ pairStratum a b := by
  obtain ⟨hne, s, hs, hy⟩ := h
  refine ⟨by simpa using hne.symm, _, hs.exchange, ?_⟩
  exact (exchange_sectionPoint (s := s) (Point.x y)).symm.trans (congrArg exchange hy)

/-- The exchange exchanges the strata. -/
theorem exchange_mem_pairStratum_iff : y.exchange ∈ pairStratum a b ↔ y ∈ pairStratum b a :=
  ⟨fun h => exchange_exchange y ▸ exchange_mem_pairStratum h, exchange_mem_pairStratum⟩

/-- **The exchange exchanges the closures of the strata.** -/
theorem exchange_mem_closure_iff :
    y.exchange ∈ closure (pairStratum a b) ↔ y ∈ closure (pairStratum b a) := by
  have h {a b : TorusGrassmannianPoints k M} {y : PairPoint M X}
      (hy : y ∈ closure (pairStratum b a)) : y.exchange ∈ closure (pairStratum a b) :=
    map_mem_closure continuous_exchange hy fun _ => exchange_mem_pairStratum
  exact ⟨fun hy => exchange_exchange y ▸ h hy, h⟩

end PairPoint

end LanglandsStatement

end
