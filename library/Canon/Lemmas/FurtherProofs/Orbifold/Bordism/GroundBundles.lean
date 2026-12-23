/-
Bundles of links and surfaces which stand on a ground.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PrescribedMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationAlgebra

/-!
# Bundles of links and surfaces

Links in a closed 3-manifold and surfaces in its product with the line, which stand still near the
core of a ground, have bundles: near the core that of the ground, and elsewhere that of the forms.
The connections may be prescribed as well.  Then, where the metric of a surface does not depend on
the time, its bundle with the connection is the cylinder over that of the link.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_glued`: bundles over two parts.
* `FurtherProofs.Orbifold.Ground.exists_isLink`, `FurtherProofs.Orbifold.Ground.exists_isTotal`:
  the bundles of links and surfaces.
* `FurtherProofs.Orbifold.Ground.exists_isLink_isIdentification`,
  `FurtherProofs.Orbifold.Ground.exists_isTotal_isIdentification`: their connections.
* `FurtherProofs.Orbifold.Ground.isIdentification_cylinder`: cylinders over links.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- **Bundles over two parts** of an orbifold which are identified on the overlap. -/
theorem QuaternionBundle.exists_isIdentification_glued [T2Space X] {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {O : Set X} (hO : IsOpen O) {j : OpenPartialHomeomorph X' X}
    (hj : T'.IsIdentification T j) (hOj : O ∪ j.target = univ)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.trans (.ofSet O hO))) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁), T₁.IsIdentification T (.refl X) ∧
      F.toMetricBundle.IsIdentification F₁.toMetricBundle (.ofSet O hO) ∧
        F'.toMetricBundle.IsIdentification F₁.toMetricBundle j := by
  obtain ⟨T₀, F₀, -, h1, h2⟩ := QuaternionBundle.exists_glued F F' hO hj.isPositive hOj
    ⟨h.toIsIdentification.isPositive, h.isCovered⟩
  obtain ⟨T₁, F₁, -, h4, h5⟩ := QuaternionBundle.exists_isIdentification_pair
    h2.isPositive h2.isCovered h1.isPositive h1.isCovered (by rwa [union_comm] at hOj)
    (h.of_eqOnSource ⟨rfl, fun _ _ => rfl⟩)
  refine ⟨T₁, F₁, .of_forall fun x _ => ?_, h5, h4⟩
  obtain hx | hx := hOj.ge (mem_univ x)
  · exact (h5.toIsIdentification.symm).agreesAt (x := x) hx
  · have h6 := (h4.toIsIdentification.symm.trans hj).agreesAt (x := x)
      ⟨hx, j.map_target hx⟩
    refine h6.congr ?_
    filter_upwards [j.open_target.mem_nhds hx] with y hy using (j.right_inv hy).symm

end General

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

namespace Ground

variable {G : Ground Y} {C : ConeStructure (𝓡 3) Y}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

section Link

variable {S : MetricFrame (𝓡 3) (ConeManifold C) 3} (hS : S.IsPositiveOver G.base)
  (h : G.frame.IsIdentification S (G.part C))

private theorem union_part : (G.coreᶜ ∪ (G.part C).target : Set (ConeManifold C)) = univ :=
  eq_univ_of_forall fun (_ : Y) => or_iff_not_imp_left.2 fun hy =>
    ⟨G.core_subset (not_not.1 hy), mem_univ _⟩

include hS h

private theorem isLink {S₁ : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle S₁}
    (h1 : S₁.IsIdentification S (.refl _)) (h2 : G.bundle.AgreesAlong F.toMetricBundle (G.part C))
    (h3 : S.formAlgebra.AgreesAlong F.toMetricBundle
      (.ofSet (X := ConeManifold C) G.coreᶜ G.isClosed_core.isOpen_compl)) : G.IsLink F where
  isPositiveOver := hS.of_isPositive h1.isPositive
  isIdentification := by simpa using h.trans h1.symm
  agreesAlong_part := h2
  agreesAlong := by
    have h4 := h1.symm.formAlgebra_isIdentification
    exact (h3.symm.trans ⟨h4.toIsIdentification.isPositive, h4.isCovered⟩).of_eqOn
      (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => rfl

/-- **The bundle of a link** with a given metric. -/
theorem exists_isLink : ∃ (S₁ : MetricFrame (𝓡 3) (ConeManifold C) 3) (F : QuaternionBundle S₁),
    S₁.IsIdentification S (.refl _) ∧ G.IsLink F := by
  have h1 := h.formAlgebra_isIdentification
  obtain ⟨S₁, F, h2, h3, h4⟩ := QuaternionBundle.exists_glued S.formAlgebra G.bundle
    (O := (G.coreᶜ : Set Y)) (j := G.part C) G.isClosed_core.isOpen_compl h.isPositive union_part
    ((G.agreesAlong.trans ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩).of_eqOn
      (fun x hx => ⟨⟨hx.1.2, hx.2⟩, hx.1⟩) fun _ _ => rfl)
  exact ⟨S₁, F, h2, isLink hS h h2 h4 h3⟩

/-- **The bundle and the connection of a link** with a given metric.  They are the given ones where
the connection of the ground is that of the forms. -/
theorem exists_isLink_isIdentification
    (hG : G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
      (.ofSet (G.point ⁻¹' (G.region \ G.core))
        ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous))) :
    ∃ (S₁ : MetricFrame (𝓡 3) (ConeManifold C) 3) (F : QuaternionBundle S₁),
      S₁.IsIdentification S (.refl _) ∧ G.IsLink F ∧
        G.bundle.toMetricBundle.IsIdentification F.toMetricBundle (G.part C) ∧
          S.formAlgebra.toMetricBundle.IsIdentification F.toMetricBundle
            (.ofSet (X := ConeManifold C) G.coreᶜ G.isClosed_core.isOpen_compl) := by
  obtain ⟨S₁, F, h1, h2, h3⟩ := QuaternionBundle.exists_isIdentification_glued
    (F := S.formAlgebra) (O := (G.coreᶜ : Set Y)) G.isClosed_core.isOpen_compl h union_part
    ((hG.trans h.formAlgebra_isIdentification).of_eqOnSource
      ⟨ext fun x => ⟨fun hx => ⟨⟨hx.1.2, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩, fun _ _ => rfl⟩)
  exact ⟨S₁, F, h1, isLink hS h h1 ⟨h3.toIsIdentification.isPositive, h3.isCovered⟩
    ⟨h2.toIsIdentification.isPositive, h2.isCovered⟩, h3, h2⟩

end Link

section Total

variable {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
  (hR : R.IsPositiveOver G.base.cylinder) (h : G.frame.cylinder.IsIdentification R (G.still D))

private theorem union_still :
    ((univ ×ˢ G.core : Set (ℝ × Y))ᶜ ∪ (G.still D).target : Set (ConeManifold D)) = univ :=
  eq_univ_of_forall fun (_ : ℝ × Y) => or_iff_not_imp_left.2 fun hy =>
    ⟨⟨mem_univ _, G.core_subset (not_not.1 hy).2⟩, mem_univ _⟩

include hR h

private theorem isTotal {R₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle R₁} (h1 : R₁.IsIdentification R (.refl _))
    (h2 : G.bundle.cylinder.AgreesAlong F.toMetricBundle (G.still D))
    (h3 : R.selfDualAlgebra.AgreesAlong F.toMetricBundle
      (.ofSet (X := ConeManifold D) (univ ×ˢ G.core : Set (ℝ × Y))ᶜ
        (isClosed_univ.prod G.isClosed_core).isOpen_compl)) : G.IsTotal F where
  isPositiveOver := hR.of_isPositive h1.isPositive
  isIdentification := by simpa using h.trans h1.symm
  agreesAlong_still := h2
  agreesAlong := by
    have h4 := h1.symm.selfDualAlgebra_isIdentification
    exact (h3.symm.trans ⟨h4.toIsIdentification.isPositive, h4.isCovered⟩).of_eqOn
      (fun x hx => ⟨hx, mem_univ _⟩) fun _ _ => rfl

/-- **The bundle of a surface** with a given metric. -/
theorem exists_isTotal : ∃ (R₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
    (F : QuaternionBundle R₁), R₁.IsIdentification R (.refl _) ∧ G.IsTotal F := by
  have h1 := G.frame.isIdentification_selfDualAlgebra_cylinder.trans
    h.selfDualAlgebra_isIdentification
  obtain ⟨R₁, F, h2, h3, h4⟩ := QuaternionBundle.exists_glued R.selfDualAlgebra G.bundle.cylinder
    (O := (univ ×ˢ G.core : Set (ℝ × Y))ᶜ) (isClosed_univ.prod G.isClosed_core).isOpen_compl
    h.isPositive union_still
    (((G.agreesAlong.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by simp).trans
      ⟨h1.toIsIdentification.isPositive, h1.isCovered⟩).of_eqOn (fun x hx => ⟨⟨mem_univ _,
        hx.1.2.2, fun h => hx.2 ⟨mem_univ _, h⟩⟩, mem_univ _, hx.1⟩) fun _ _ => rfl)
  exact ⟨R₁, F, h2, isTotal hR h h2 h4 h3⟩

/-- **The bundle and the connection of a surface** with a given metric.  They are the given ones
where the connection of the ground is that of the forms. -/
theorem exists_isTotal_isIdentification
    (hG : G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
      (.ofSet (G.point ⁻¹' (G.region \ G.core))
        ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous))) :
    ∃ (R₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F : QuaternionBundle R₁), R₁.IsIdentification R (.refl _) ∧ G.IsTotal F ∧
        G.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle (G.still D) ∧
          R.selfDualAlgebra.toMetricBundle.IsIdentification F.toMetricBundle
            (.ofSet (X := ConeManifold D) (univ ×ˢ G.core : Set (ℝ × Y))ᶜ
              (isClosed_univ.prod G.isClosed_core).isOpen_compl) := by
  have ho : IsOpen (univ ×ˢ G.core : Set (ℝ × Y))ᶜ :=
    (isClosed_univ.prod G.isClosed_core).isOpen_compl
  have h0 : G.bundle.cylinder.toMetricBundle.IsIdentification R.selfDualAlgebra.toMetricBundle
      ((G.still D).trans (.ofSet (X := ConeManifold D) (univ ×ˢ G.core : Set (ℝ × Y))ᶜ ho)) :=
    ((hG.cylinder.trans G.frame.isIdentification_selfDualAlgebra_cylinder).trans
      h.selfDualAlgebra_isIdentification).of_eqOnSource
      ⟨ext fun x => ⟨fun hx => ⟨⟨⟨mem_univ _, hx.1.2.2, fun h => hx.2 ⟨mem_univ _, h⟩⟩, mem_univ _⟩,
        hx.1⟩, fun hx => ⟨hx.2, fun h => hx.1.1.2.2 h.2⟩⟩, fun _ _ => rfl⟩
  obtain ⟨R₁, F, h1, h2, h3⟩ := QuaternionBundle.exists_isIdentification_glued _ h union_still h0
  exact ⟨R₁, F, h1, isTotal hR h h1 ⟨h3.toIsIdentification.isPositive, h3.isCovered⟩
    ⟨h2.toIsIdentification.isPositive, h2.isCovered⟩, h3, h2⟩

end Total

/-- **Cylinders over links**: where the metric does not depend on the time, nor does the bundle. -/
theorem isIdentification_cylinder {S S₁ : MetricFrame (𝓡 3) (ConeManifold C) 3}
    {F : QuaternionBundle S₁}
    {R R₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {B : QuaternionBundle R₁}
    (h1 : G.bundle.toMetricBundle.IsIdentification F.toMetricBundle (G.part C))
    (h2 : S.formAlgebra.toMetricBundle.IsIdentification F.toMetricBundle
      (.ofSet (X := ConeManifold C) G.coreᶜ G.isClosed_core.isOpen_compl))
    (h3 : G.bundle.cylinder.toMetricBundle.IsIdentification B.toMetricBundle (G.still D))
    (h4 : R.selfDualAlgebra.toMetricBundle.IsIdentification B.toMetricBundle
      (.ofSet (X := ConeManifold D) (univ ×ˢ G.core : Set (ℝ × Y))ᶜ
        (isClosed_univ.prod G.isClosed_core).isOpen_compl)) {A : Set (ℝ × Y)} (hA : IsOpen A)
    (h : ∀ p ∈ A, S.cylinder.AgreesAt R (ConeManifold.cylinderChange C D) p) :
    F.cylinder.toMetricBundle.IsIdentification B.toMetricBundle
      (D.part (X := ℝ × ConeManifold C) (Homeomorph.refl (ℝ × Y)) hA) := by
  refine .of_forall_exists fun x hx => ?_
  by_cases hc : x.2 ∈ G.region
  · have h5 (y : ℝ × ConeManifold C) (hy : y.2 ∈ G.region) :
        y ∈ ((OpenPartialHomeomorph.refl ℝ).prod (G.part C)).target := ⟨mem_univ _, hy, mem_univ _⟩
    have h6 (y : ℝ × ConeManifold C) : G.point (G.point.symm y.2) = y.2 :=
      G.point.apply_symm_apply y.2
    refine ⟨_, h1.cylinder.symm.trans h3, ⟨h5 x hc, mem_univ _, mem_univ _, ?_⟩, ?_⟩
    · show G.point (G.point.symm x.2) ∈ G.region
      rwa [h6]
    · exact .of_forall fun y => Prod.ext rfl (h6 y).symm
  · obtain ⟨j, hj, h5, h6⟩ := h x hx.2
    refine ⟨_, ((h2.cylinder.symm.trans S.isIdentification_selfDualAlgebra_cylinder).trans
      h6.selfDualAlgebra_isIdentification).trans h4, ⟨⟨⟨⟨mem_univ _, ?_⟩, mem_univ _⟩, hj⟩, ?_⟩, ?_⟩
    · exact fun h => hc (G.core_subset h)
    · show j x ∈ (univ ×ˢ G.core : Set (ℝ × Y))ᶜ
      rw [h5.self_of_nhds]
      exact fun h => hc (G.core_subset h.2)
    · filter_upwards [h5] with y hy using hy.symm

end Ground

end FurtherProofs.Orbifold
