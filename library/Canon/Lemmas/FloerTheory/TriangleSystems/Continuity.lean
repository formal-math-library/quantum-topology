/-
The determinant line over a class of triangles at two families that differ at one vertex.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneSystem
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport

/-!
# The continuity of the determinant line bundle

The determinant line bundle over a class of triangles is continuous in the family of structures.
The test is a family of the plane changed at the vertex `i` of the triangle alone: no operator sees
the change, and a continuous path joins it to the complex structure.  So the line bundle compares
the two families over the constant triangle, and the only sign between them is `1`.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 8.

## Main results

* `FloerTheory.TriangleSystems.detLineSign_flat`: signs for the two families are signs for the
  complex structure.
* `FloerTheory.TriangleSystems.detLineSign_vertexFamily_iff`: the sign between the two families.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence FarFloer.ContactIndependence.TrianglePlane

noncomputable section

namespace FloerTheory.TriangleSystems

/-- No point of the plane has the strip coordinates of the vertex `i`. -/
theorem stripPoint_ne_I (p : ℝ × ℝ) : stripPoint p ≠ I := by
  intro h
  unfold stripPoint at h
  set e := exp (I * π * (p.1 + I * p.2))
  have he : e ≠ 0 := exp_ne_zero _
  by_cases hd : e + I = 0
  · rw [hd, div_zero] at h
    exact I_ne_zero h.symm
  · rw [div_eq_iff hd] at h
    have h2 : (2 * I) * e = 0 := by linear_combination -h
    exact he ((mul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero I_ne_zero))

section Congr

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operators see a family away from the vertex `i` only. -/
theorem frameStructure_congr_of_ne_I {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : ∀ z, z ≠ I → K z = K' z) (r : StripRep d X) :
    frameStructure r K = frameStructure r K' :=
  funext fun p => by simp only [frameStructure, h _ (stripPoint_ne_I p)]

/-- A family that varies at the vertices alone is continuous in its parameter. -/
theorem continuous_of_eqOn_puncturedTriangle {P : Type*} [TopologicalSpace P]
    {K : P → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (h : ∀ a b, ∀ z ∈ puncturedTriangle, K a z = K b z) : Continuous K := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun k =>
    continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun a => ?_)
  rw [ContinuousAt, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro C hC u hu
  refine Eventually.of_forall fun b q hq => ?_
  have hset : EqOn (familyInChart 𝓘(ℝ, Fin d → ℂ) (K b) x₀)
      (familyInChart 𝓘(ℝ, Fin d → ℂ) (K a) x₀)
      (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := fun w hw => by
    simp only [familyInChart, h b a _ hw.1]
  simp only [Function.comp_apply, UniformOnFun.toFun_ofFun]
  rw [iteratedFDerivWithin_congr hset (hC.2 hq) k]
  exact refl_mem_uniformity hu

end Congr

open scoped Classical in
/-- The complex structure of the plane, changed at the vertex `i` of the triangle alone. -/
def vertexFamily : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) :=
  fun z _ => if z = I then Gauge.mulI 1 + Gauge.imagPart 1 else Gauge.mulI 1

theorem vertexFamily_of_ne {z : ℂ} (hz : z ≠ I) : vertexFamily z = flatFamily z :=
  funext fun _ => if_neg hz

theorem vertexFamily_ne_flatFamily : vertexFamily ≠ flatFamily := fun h => by
  have e := congrArg
    (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => (L (fun _ => I) 0).re) (congrFun (congrFun h I) 0)
  simp [vertexFamily, flatFamily, Gauge.mulI, Gauge.imagPart] at e

/-- Each of the two families has the operators of the complex structure. -/
theorem frameStructure_pair {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    (hK : K ∈ ({flatFamily, vertexFamily} : Set _)) (r : StripRep 1 (Fin 1 → ℂ)) :
    frameStructure r K = frameStructure r flatFamily := by
  rcases hK with rfl | rfl
  · rfl
  · exact frameStructure_congr_of_ne_I (fun _ hz => vertexFamily_of_ne hz) r

theorem triangleOperator_pair {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    (hK : K ∈ ({flatFamily, vertexFamily} : Set _)) (r : StripRep 1 (Fin 1 → ℂ)) :
    triangleOperator r K = triangleOperator r flatFamily := by
  funext ξ p
  simp only [triangleOperator, frameStructure_pair hK r]

theorem cornerRep_pair {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    (hK : K ∈ ({flatFamily, vertexFamily} : Set _)) (r : StripRep 1 (Fin 1 → ℂ)) :
    cornerRep r K = cornerRep r flatFamily := by
  rw [cornerRep, cornerRep, frameStructure_pair hK r]

theorem isOverTriangle_pair {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    (hK : K ∈ ({flatFamily, vertexFamily} : Set _)) (r : StripRep 1 (Fin 1 → ℂ)) :
    IsOverTriangle r K planeClass ↔ IsOverTriangle r flatFamily planeClass := by
  simp only [IsOverTriangle, cornerRep_pair hK r]

/-- A sign between framings for the two families is one for the complex structure. -/
theorem detLineSign_flat {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (h𝒦 : flatFamily ∈ 𝒦) {K K' : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)}
    {r r' : StripRep 1 (Fin 1 → ℂ)} {b b' : StripBorder 1} {σ : ℤˣ}
    (h : DetLineSign {flatFamily, vertexFamily} planeClass K r b K' r' b' σ) :
    DetLineSign 𝒦 planeClass flatFamily r b flatFamily r' b' σ := by
  have hf : ∀ {K r b}, IsFramingOver {flatFamily, vertexFamily} planeClass K r b →
      IsFramingOver 𝒦 planeClass flatFamily r b := fun ⟨hK, hr, hb⟩ =>
    ⟨h𝒦, (isOverTriangle_pair hK _).1 hr, triangleOperator_pair hK _ ▸ hb⟩
  induction h with
  | compare K r b b' σ hb hb' hσ =>
    rw [triangleOperator_pair hb.1] at hσ
    exact .compare _ r b b' σ (hf hb) (hf hb') hσ
  | deform K r b b' σ hr hK hc hb hb' hσ =>
    refine .deform (fun _ => flatFamily) r b b' σ
      (fun τ hτ => ⟨h𝒦, (isOverTriangle_pair (hr τ hτ).1 _).1 (hr τ hτ).2⟩) continuousOn_const ?_
      (hf hb) (hf hb') (FloerAnalysis.Orientation.transportSign_congr
        (fun τ hτ u _ => congrFun (triangleOperator_pair (hr τ hτ).1 (r τ)) u) hσ)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc
    refine ⟨c1, c2, c3, c4, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨R, hR⟩ := c5 ε hε
      refine ⟨R, fun τ hτ => ?_⟩
      have e := hR τ hτ
      simp only [cornerRep_pair (hr τ hτ).1] at e
      exact e
    · obtain ⟨R, hR⟩ := c6 ε hε
      refine ⟨R, fun τ hτ => ?_⟩
      have e := hR τ hτ
      simp only [frameStructure_pair (hr τ hτ).1] at e
      exact e
    · obtain ⟨R, hR⟩ := c7 ε hε
      refine ⟨R, fun τ hτ => ?_⟩
      have e := hR τ hτ
      simp only [frameStructure_pair (hr τ hτ).1] at e
      exact e
    · obtain ⟨R, hR⟩ := c8 ε hε
      refine ⟨R, fun τ hτ => ?_⟩
      have e := hR τ hτ
      simp only [frameStructure_pair (hr τ hτ).1] at e
      exact e
  | reframe K r r' b hb hb' hmap hop =>
    simp only [triangleOperator_pair hb.1] at hop
    exact .reframe _ r r' b (hf hb) (hf hb') hmap hop
  | trans K K' K'' r r' r'' b b' b'' σ σ' _ _ h h' => exact .trans _ _ _ r r' r'' b b' b'' σ σ' h h'

/-- **Continuity in the family.**  Over the constant triangle the sign between the complex structure
and the family changed at a vertex is `1`, at the framing with no unknown and no equation. -/
theorem detLineSign_vertexFamily_iff {σ : ℤˣ} :
    DetLineSign {flatFamily, vertexFamily} planeClass flatFamily (planeRep turningPotential)
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ vertexFamily (planeRep turningPotential)
      ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ σ ↔ σ = 1 := by
  set r := planeRep turningPotential
  set b : StripBorder 1 := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hflat : b.IsFraming (triangleOperator r flatFamily) (triangleSections 1) (triangleTargets 1)
      (triangleForms 1) := FarFloer.Signs.isFraming_of_bijOn bijOn_flat
  constructor
  · intro h
    obtain ⟨oab, obc, oac, o, -, -⟩ := exists_plane_hasTriangleSign
    have e := o.toTriangleDeterminantOrientation.eq_mul (x := crossing _ _) (y := crossing _ _)
      (v := crossing _ _) planeClass _ r b _ r b σ (detLineSign_flat isTamedTriangleFamily_flat h)
    have h1 := o.toTriangleDeterminantOrientation.eq_one_or (x := crossing _ _) (y := crossing _ _)
      (v := crossing _ _) planeClass _ r b ⟨isTamedTriangleFamily_flat, isOverTriangle_flat, hflat⟩
    refine Units.ext ?_
    rw [Units.val_one]
    rcases h1 with h1 | h1 <;> rw [h1] at e <;> omega
  rintro rfl
  let K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) := fun τ =>
    if τ < 1 then flatFamily else vertexFamily
  have hK : ∀ τ, K τ ∈ ({flatFamily, vertexFamily} : Set _) := fun τ => by
    simp only [K]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcont : Continuous K := continuous_of_eqOn_puncturedTriangle fun a c z hz => by
    have hzI : z ≠ I := fun e => hz.2 (Or.inr (Or.inr e))
    have : ∀ τ, K τ z = flatFamily z := fun τ => by
      simp only [K]
      split_ifs
      · rfl
      · exact vertexFamily_of_ne hzI
    rw [this a, this c]
  have hr : ∀ τ, IsOverTriangle r (K τ) planeClass := fun τ =>
    (isOverTriangle_pair (hK τ) r).2 isOverTriangle_flat
  have hb : ∀ τ, IsFramingOver {flatFamily, vertexFamily} planeClass (K τ) r b := fun τ =>
    ⟨hK τ, hr τ, (triangleOperator_pair (hK τ) r).symm ▸ hflat⟩
  have hc : IsContinuousTriangleFamily (fun _ => r) K 0 0 0 := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
      isTamedTriangleFamily_flat.isContinuousTriangleFamily_const isOverTriangle_flat
    refine ⟨c1, c2, c3, c4, ?_, ?_, ?_, ?_⟩
    · simpa only [cornerRep_pair (hK _)] using c5
    all_goals
      intro ε hε
    · simpa only [frameStructure_pair (hK _)] using c6 ε hε
    · simpa only [frameStructure_pair (hK _)] using c7 ε hε
    · simpa only [frameStructure_pair (hK _)] using c8 ε hε
  have hconst : (fun τ => triangleOperator r (K τ)) = fun _ => triangleOperator r flatFamily :=
    funext fun τ => triangleOperator_pair (hK τ) r
  have hσ : TransportSign (fun τ => triangleOperator r (K τ)) (triangleSections 1)
      (triangleTargets 1) (triangleForms 1) b b 1 := by
    rw [hconst]
    have hlin := FarFloer.Signs.isLinearMap_triangleOperator r flatFamily
    have := FarFloer.Taubes.transportSign_const (T0 := FarFloer.Signs.triangleTargetSubmodule 1)
      (U0 := FarFloer.Signs.triangleSectionSubmodule 1) hlin (b := b) hflat
    have e : relSign (triangleOperator r flatFamily) (triangleSections 1) (triangleTargets 1)
        (triangleForms 1) b b = 1 :=
      relSign_self hflat (FarFloer.Signs.triangleSectionSubmodule 1).zero_mem
        (FarFloer.Signs.triangleTargetSubmodule 1).zero_mem hlin.map_zero
    exact e ▸ this
  simpa [K] using DetLineSign.deform K (fun _ => r) b b 1 (fun τ _ => ⟨hK τ, hr τ⟩)
    hcont.continuousOn hc (hb 0) (hb 1) hσ

end FloerTheory.TriangleSystems

end
