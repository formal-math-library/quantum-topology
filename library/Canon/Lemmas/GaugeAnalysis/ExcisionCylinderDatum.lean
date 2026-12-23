/-
The product cobordism with two ends that have points, and mismatched data that have none.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.GaugeAnalysis.ExcisionCylinderDatum.CylinderParts
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample
import Canon.Lemmas.StatementNotions.ConicalBifold

/-!
# The cylinder as a cobordism with two ends

For auxiliary data `a` with a bifold in normal coordinates along the link, and a diffeomorphism
`e` of the line times the three-manifold with a manifold charted on four-space, the product bifold
with the classes along the projection and the invariant almost complex structure of the field is a
cobordism from `a` to `a`.  The group of a cobordism restricts into and onto those of both ends: on
the circle times the sphere the cylinder has data for equal groups and none when one end has no
class and the other all of them.  The almost complex structure has one field on each end.

## Main definitions

* `GaugeAnalysis.ExcisionCylinderDatum.cylinderDatum`: the product cobordism.

## Main results

* `GaugeAnalysis.ExcisionCylinderDatum.isEmpty_of_surjective_left`, `isEmpty_of_surjective_right`,
  `isEmpty_of_classes_left`, `isEmpty_of_classes_right`: groups that do not restrict.
* `GaugeAnalysis.ExcisionCylinderDatum.field_eq_of_hasField_left`, `field_eq_of_hasField_right`:
  the field is determined.
* `GaugeAnalysis.ExcisionCylinderDatum.exists_sphereCylinder`: the circle times the sphere.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionCylinderDatum

open scoped Manifold ContDiff Topology
open Set InstantonWeb FarTopology.Excision
open InstantonWeb.FlatModel (coord_ext)
open GaugeAnalysis.ExcisionDataExample (circleField negField)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [IsManifold (𝓡 4) ∞ W]

/-- The charts of a product are defined on convex sets when those of space are. -/
theorem convex_timedDomain {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A : BifoldAtlas 3 (𝓡 3) M S}
    (h : ∀ i, Convex ℝ (A.domain i)) (p : Option Bool × A.Index) : Convex ℝ (timedDomain A p) := by
  have hs : ∀ o, Convex ℝ (span o)
    | none => convex_univ
    | some false => convex_Iio _
    | some true => convex_Ioi _
  exact ((hs p.1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap).inter
    ((h p.2).linear_preimage CylinderModel.spaceProj.toLinearMap)

/-- **The product cobordism** of auxiliary data. -/
def cylinderDatum (a : TwistedFloerData L φ) (h : ∀ p ∈ L.link, a.atlas.IsConicalAt p)
    (hc : ∀ i, Convex ℝ (a.atlas.domain i))
    (e : (ℝ × L.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) :
    CobordismData a a e e (e '' (univ ×ˢ L.link)) (e '' (univ ×ˢ L.curve))
      (φ.map (cylinderClasses e)) where
  atlas := timedAtlas a.atlas e
  isConical := by
    rintro _ ⟨⟨t, p⟩, ⟨-, hp⟩, rfl⟩
    exact StatementNotions.ConicalBifold.isConicalAt_line (h p hp) (e.isLocalDiffeomorph _)
      fun i x hx _ => ⟨(none, i), rfl, ⟨trivial, hx⟩, .of_forall fun _ => rfl⟩
  isOriented := isOriented_timed a.bifold.isOriented
  isConvex := convex_timedDomain hc
  metric := timedMetric a.metric e
  leftEnd := timedEnd a.metric e false
  rightEnd := timedEnd a.metric e true
  isEndPair := ⟨disjoint_ends e, isCompact_between e, fun _ _ => isClosed_far e isClosed_Iic,
    fun _ _ => isClosed_far e isClosed_Ici⟩
  isSurface := isSurface_cylinder L e
  meetsInCurves := ⟨fun t _ y => mem_image_slice_iff e _ t y,
    fun t _ y => mem_image_slice_iff e _ t y⟩
  classes_left := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, cylinderClasses_apply e s (-2)⟩
  surjective_left s hs := ⟨_, ⟨s, hs, rfl⟩, cylinderClasses_apply e s (-2)⟩
  classes_right := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hs, cylinderClasses_apply e s 2⟩
  surjective_right s hs := ⟨_, ⟨s, hs, rfl⟩, cylinderClasses_apply e s 2⟩
  leftTerm := plainEndTerm a.atlas
  rightTerm := plainEndTerm a.atlas
  isInvariant_left _ _ _ _ := by simp [plainEndTerm, Perturbation.eval]
  isInvariant_right _ _ _ _ := by simp [plainEndTerm, Perturbation.eval]
  complexField := timedField a.bifold.isOriented a.field e
  hasField_left i t _ x _ := timedField_time a.bifold.isOriented a.field (some false) i t x
  hasField_right i t _ x _ := timedField_time a.bifold.isOriented a.field (some true) i t x

variable {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}

/-- A zero group of classes does not restrict onto a group at the first end that is not zero. -/
theorem isEmpty_of_surjective_left (hc : Continuous fun y => left (-2, y)) {s₀ : signClasses L.Y}
    (h : s₀ ∈ φ) (h0 : s₀ ≠ 0) : IsEmpty (CobordismData a b left right S₄ w₄ ⊥) := by
  refine ⟨fun X => h0 ?_⟩
  obtain ⟨s, hs, hr⟩ := X.surjective_left s₀ h
  obtain rfl : s = 0 := (AddSubgroup.mem_bot).1 hs
  exact Subtype.ext (funext fun x => funext fun γ => (hr x γ (γ.map hc) fun _ => rfl).symm)

/-- A zero group of classes does not restrict onto a group at the second end that is not zero. -/
theorem isEmpty_of_surjective_right (hc : Continuous fun y => right (2, y))
    {s₀ : signClasses L'.Y} (h : s₀ ∈ φ') (h0 : s₀ ≠ 0) :
    IsEmpty (CobordismData a b left right S₄ w₄ ⊥) := by
  refine ⟨fun X => h0 ?_⟩
  obtain ⟨s, hs, hr⟩ := X.surjective_right s₀ h
  obtain rfl : s = 0 := (AddSubgroup.mem_bot).1 hs
  exact Subtype.ext (funext fun x => funext fun γ => (hr x γ (γ.map hc) fun _ => rfl).symm)

/-- A class that is not zero on a loop of the first end is in no group of a cobordism from a zero
group. -/
theorem isEmpty_of_classes_left {a : TwistedFloerData L ⊥} (hc : Continuous fun y => left (-2, y))
    {s : signClasses W} (h : s ∈ φ₄) {x : L.Y} {γ : Path x x}
    (hγ : s.1 (left (-2, x)) (γ.map hc) ≠ 0) :
    IsEmpty (CobordismData a b left right S₄ w₄ φ₄) := by
  refine ⟨fun X => hγ ?_⟩
  obtain ⟨s₀, hs, hr⟩ := X.classes_left s h
  obtain rfl : s₀ = 0 := (AddSubgroup.mem_bot).1 hs
  exact hr x γ _ fun _ => rfl

/-- A class that is not zero on a loop of the second end is in no group of a cobordism to a zero
group. -/
theorem isEmpty_of_classes_right {b : TwistedFloerData L' ⊥}
    (hc : Continuous fun y => right (2, y)) {s : signClasses W} (h : s ∈ φ₄) {x : L'.Y}
    {γ : Path x x} (hγ : s.1 (right (2, x)) (γ.map hc) ≠ 0) :
    IsEmpty (CobordismData a b left right S₄ w₄ φ₄) := by
  refine ⟨fun X => hγ ?_⟩
  obtain ⟨s₀, hs, hr⟩ := X.classes_right s h
  obtain rfl : s₀ = 0 := (AddSubgroup.mem_bot).1 hs
  exact hr x γ _ fun _ => rfl

/-- The almost complex structure has on the first end only the field of the data. -/
theorem field_eq_of_hasField_left (X : CobordismData a b left right S₄ w₄ φ₄)
    {ξ : OrbifoldField a.metric} (h : X.leftEnd.HasField X.complexField ξ) {i : a.atlas.Index}
    {x : Coord 3} (hx : x ∈ a.atlas.domain i) : ξ.toFun i x = a.field.toFun i x :=
  coord_ext fun k => ((h i (-2) (show (-2 : ℝ) < -1 by norm_num) x hx).2 k).symm.trans
    ((X.hasField_left i (-2) (show (-2 : ℝ) < -1 by norm_num) x hx).2 k)

/-- The almost complex structure has on the second end only the field of the data. -/
theorem field_eq_of_hasField_right (X : CobordismData a b left right S₄ w₄ φ₄)
    {ξ : OrbifoldField b.metric} (h : X.rightEnd.HasField X.complexField ξ) {i : b.atlas.Index}
    {x : Coord 3} (hx : x ∈ b.atlas.domain i) : ξ.toFun i x = b.field.toFun i x :=
  coord_ext fun k => ((h i 2 (show (1 : ℝ) < 2 by norm_num) x hx).2 k).symm.trans
    ((X.hasField_right i 2 (show (1 : ℝ) < 2 by norm_num) x hx).2 k)

omit [T2Space W] [IsManifold (𝓡 4) ∞ W] in
/-- The class of the circle moved to the cylinder is one on the circle of each slice. -/
theorem cylinderClasses_angleClass (e : (ℝ × SphereCircle.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W)
    (c : ℝ) (hc : Continuous fun y => e (c, y)) :
    (cylinderClasses e angleClass).1 _ (circleLoop.map hc) = 1 :=
  (cylinderClasses_apply e angleClass c _ circleLoop (circleLoop.map hc) fun _ => rfl).trans
    angleClass_apply_circleLoop

/-- **The circle times the sphere**: its cylinder has data for equal groups on the two ends, none
for a zero group against all classes on either side, and on neither end the opposite field. -/
theorem exists_sphereCylinder :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W)
      (_ : T2Space W) (_ : IsManifold (𝓡 4) ∞ W)
      (e : (ℝ × SphereCircle.Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡 4⟯ W) (S₄ w₄ : Set W),
      (∀ φ, Nonempty (CobordismData (sphereData φ circleField) (sphereData φ circleField) e e
          S₄ w₄ (φ.map (cylinderClasses e)))) ∧
        IsEmpty (CobordismData (sphereData ⊤ circleField) (sphereData ⊥ circleField) e e
          S₄ w₄ ⊥) ∧
        IsEmpty (CobordismData (sphereData ⊥ circleField) (sphereData ⊤ circleField) e e
          S₄ w₄ ⊥) ∧
        IsEmpty (CobordismData (sphereData ⊥ circleField) (sphereData ⊤ circleField) e e
          S₄ w₄ ((⊤ : AddSubgroup (signClasses SphereCircle.Y)).map (cylinderClasses e))) ∧
        IsEmpty (CobordismData (sphereData ⊤ circleField) (sphereData ⊥ circleField) e e
          S₄ w₄ ((⊤ : AddSubgroup (signClasses SphereCircle.Y)).map (cylinderClasses e))) ∧
        ∀ X : CobordismData (sphereData ⊥ circleField) (sphereData ⊥ circleField) e e S₄ w₄ ⊥,
          ¬ X.leftEnd.HasField X.complexField (negField circleField) ∧
            ¬ X.rightEnd.HasField X.complexField (negField circleField) := by
  obtain ⟨W, hW, hT, hC, hM, ⟨e⟩⟩ := exists_diffeomorph_euclidean
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (m := 4) (by simp) (ℝ × SphereCircle.Y)
  have hc : ∀ c : ℝ, Continuous fun y => e (c, y) :=
    fun c => e.continuous.comp (by fun_prop)
  have h0 : angleClass ≠ 0 := fun h => by
    have h1 := angleClass_apply_circleLoop
    rw [h] at h1
    exact zero_ne_one (α := ZMod 2) h1
  have hm : cylinderClasses e angleClass ∈
      (⊤ : AddSubgroup (signClasses SphereCircle.Y)).map (cylinderClasses e) :=
    ⟨_, trivial, rfl⟩
  have h1 : ∀ c, (cylinderClasses e angleClass).1 _ (circleLoop.map (hc c)) ≠ 0 := fun c => by
    rw [cylinderClasses_angleClass e c (hc c)]
    exact one_ne_zero
  refine ⟨W, hW, hC, hT, hM, e, _, _,
    fun φ => ⟨cylinderDatum (sphereData φ circleField) nofun (fun _ => convex_univ) e⟩,
    isEmpty_of_surjective_left (hc _) (AddSubgroup.mem_top angleClass) h0,
    isEmpty_of_surjective_right (hc _) (AddSubgroup.mem_top angleClass) h0,
    isEmpty_of_classes_left (hc _) hm (h1 _), isEmpty_of_classes_right (hc _) hm (h1 _),
    fun X => ?_⟩
  let i : SphereCircle.sphereAtlas.Index := SphereCircle.point (1, SphereCircle.north)
  have hi : (0 : Coord 3) ∈ SphereCircle.sphereAtlas.domain i := trivial
  have hne : (negField circleField).toFun i 0 ≠ circleField.toFun i 0 := fun h => by
    have h2 : (2 : ℝ) • circleField.toFun i 0 = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact h.symm
    simp only [smul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
    simpa [h2] using circleField.unit i 0 hi
  exact ⟨fun h => hne (field_eq_of_hasField_left X h hi),
    fun h => hne (field_eq_of_hasField_right X h hi)⟩

end GaugeAnalysis.ExcisionCylinderDatum

end
