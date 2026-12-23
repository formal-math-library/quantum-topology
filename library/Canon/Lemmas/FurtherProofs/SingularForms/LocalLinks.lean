/-
Bundles over orbifolds of model connections of two links which agree near a point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ConjugationAt
import Canon.Lemmas.FurtherProofs.SingularForms.Isomorphism

/-!
# Model connections of two links which agree near a point

Let two links with arcs in the three-sphere agree near a point.  Then the bundles over orbifolds of
their model connections are isomorphic near this point.  If the point lies on the link or the arc,
then the isomorphism carries one connection to the other.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_isConjugation_near`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Metric SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace InstantonKnot

variable {m n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {G R G' R' : Gram} {A A' : Form}
  {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The complements of links with arcs which agree near a point. -/
private theorem exists_ball (hΓ : ∀ᶠ y in 𝓝 q, (y ∈ Γ.link.carrier ↔ y ∈ Γ'.link.carrier) ∧
    (y ∈ Γ.arc '' Icc 0 1 ↔ y ∈ Γ'.arc '' Icc 0 1)) : ∃ ρ > 0, ∀ w ∈ ball (toQuaternion q) ρ,
      w ∈ Γ.complement ↔ w ∈ Γ'.complement := by
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hΓ
  refine ⟨ρ, hρ, fun w hw => and_congr_right fun hw1 => not_congr ?_⟩
  obtain ⟨p, rfl⟩ := exists_toQuaternion_eq hw1
  have h1 : dist p q < ρ := by
    rw [mem_ball, toQuaternion_eq_symm, toQuaternion_eq_symm, LinearIsometryEquiv.dist_map] at hw
    exact hw
  rw [Model.toQuaternion_mem_singularSet, Model.toQuaternion_mem_singularSet, (h h1).1, (h h1).2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {r : X → ℍ[ℝ]}

/-- Over the complement of the link and the arc constants are smooth. -/
private theorem isSmoothAt_const {V : Set ℍ[ℝ]} (hF : IsSphere V G A R F r) {x : X} (hx : r x ∈ V)
    (q : ℍ[ℝ]) : F.IsSmoothAt (fun _ => q) x := by
  have h1 := hF.isReading.isSmoothAt_comp (g := fun _ => q) contDiffOn_const (y := lift x)
    (by rwa [Function.comp_apply, proj_lift])
  have h2 := (MetricBundle.isSmoothAt_proj (F := F.toMetricBundle) (f := fun _ => q)).2 h1
  rwa [proj_lift] at h2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*} [TopologicalSpace X']
  [OrbifoldSpace I' X'] {T' : MetricFrame I' X' 3} {F' : QuaternionBundle T'} {r' : X' → ℍ[ℝ]}
  {j : OpenPartialHomeomorph X X'} {B W : Set ℍ[ℝ]} {u : ℍ[ℝ] → ℍ[ℝ]}

/-- Where the bundles are flat, an intertwiner of the connections is an isomorphism. -/
private theorem isConjugation (hF : IsSphere Γ.complement G A R F r) (hA : IsSingularModel Γ A)
    (hF' : IsSphere Γ'.complement G' A' R' F' r') (hA' : IsSingularModel Γ' A')
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hr : ∀ x ∈ j.source, r' (j x) = r x ∧ r x ∈ B)
    (hf : ∀ x ∈ j.source, ∀ᶠ z in 𝓝 (lift x), ∀ i k, F.cover.curvatureMap i k z = 0)
    (hf' : ∀ x ∈ j.source, ∀ᶠ z in 𝓝 (lift (j x)), ∀ i k, F'.cover.curvatureMap i k z = 0)
    (hc : ∀ x : X, ∀ U ∈ 𝓝 (lift x : Cover I X), ∃ O, IsOpen O ∧ lift x ∈ O ∧ O ⊆ U ∧
      IsPreconnected (O ∩ {z | r (proj z) ∈ Γ.complement})) (hB : IsOpen B) (hW : IsOpen W)
    (hBW : Γ.complement ∩ B ⊆ Γ'.complement ∩ W)
    (hu : PropertyP.IsIntertwiner (GaugeAnalysis.HopfFlat.radialForm A)
      (GaugeAnalysis.HopfFlat.radialForm A') W u) {g : X → ℍ[ℝ]} (hg : ∀ x, ‖g x‖ = 1)
    (hgu : ∀ x, r x ∈ Γ.complement ∩ B → g x = star (u (r x))) :
    F.IsConjugation F' j {x | r x ∈ Γ.complement} g := by
  have h0 (x : X) : (g x)⁻¹ = star (g x) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg, mul_one,
      Quaternion.coe_one]
  refine QuaternionBundle.isConjugation_of_dense (V := {x | r x ∈ Γ.complement}) hF.dense hg
    fun x hx => ?_
  obtain ⟨e, he⟩ := hj x hx
  have hpe (z) (hz : z ∈ e.source) : (r' ∘ proj) (e z) = (r ∘ proj) z :=
    (congrArg r' (he.proj_apply hz)).trans (hr _ (he.proj_mem_source hz)).1
  obtain ⟨O, hO, W, hxO, hW, hWU⟩ := hF.isReading.exists_isCovered hF'.isReading hA.2.1 hA'.2.1
    he.contMDiffOn hpe he.lift_mem_source (hf x hx) (he.apply_lift ▸ hf' x hx) hF.dense (hc x) hB
      (by rw [Function.comp_apply, proj_lift]; exact (hr x hx).2) (ι := Unit) (c := fun _ _ => 1)
        (fun _ => contDiffOn_const) hW hBW (u := fun _ => u) (fun _ => hu)
          (U := fun z => InstantonKnot.Official.conjugation (g (proj z)) (hg _)) fun z hz q => by
            show g (proj z) * q * star (g (proj z)) = _
            simp [hgu _ hz]
  refine ⟨_, W, he.restr hO hxO, hW, fun z hz hzV q => ?_⟩
  rw [hWU z hz.2 hzV, h0]
  rfl

/-- **Model connections of two links** which agree near a point have isomorphic bundles there. -/
theorem IsSphere.exists_isConjugation_near {ζ ζ' : SimpleFunction}
    (hζ : IsDefiningFunction Γ ζ.toFun) {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3}
    {F : QuaternionBundle T} {T' : MetricFrame (𝓡 3) (ConeSphere ζ') 3} {F' : QuaternionBundle T'}
    (hF : IsSphere Γ.complement G A R F fun x => x.1) (hA : IsSingularModel Γ A)
    (hF' : IsSphere Γ'.complement G' A' R' F' fun x => x.1) (hA' : IsSingularModel Γ' A')
    {j : OpenPartialHomeomorph (ConeSphere ζ) (ConeSphere ζ')}
    (hj : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e)
    (hj' : ∀ x ∈ j.source, (j x).1 = x.1)
    (hΓ : ∀ᶠ y in 𝓝 q, (y ∈ Γ.link.carrier ↔ y ∈ Γ'.link.carrier) ∧
      (y ∈ Γ.arc '' Icc 0 1 ↔ y ∈ Γ'.arc '' Icc 0 1)) {x : ConeSphere ζ} (hx : x ∈ j.source)
    (hxq : x.1 = toQuaternion q) :
    ∃ (A : Set (ConeSphere ζ)) (hA : IsOpen A) (g : ConeSphere ζ → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) {y | y.1 ∈ Γ.complement} g ∧
      ContinuousOn g (A ∩ {y | y.1 ∈ Γ.complement}) := by
  obtain ⟨ρ, hρ, hV⟩ := exists_ball hΓ
  rw [← hxq] at hV
  have hc : Continuous fun y : ConeSphere ζ => y.1 := continuous_subtype_val
  have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  by_cases hxV : x.1 ∈ Γ.complement
  · have h1 {V : Set ℍ[ℝ]} (hV : IsOpen {w : ℍ[ℝ] | ‖w‖⁻¹ • w ∈ V}) {ζ : SimpleFunction}
        {x : ConeSphere ζ} (hx : x.1 ∈ V) : ∀ᶠ y : ConeSphere ζ in 𝓝 x, y.1 ∈ V := by
      have h1 (y : ConeSphere ζ) : ‖y.1‖⁻¹ • y.1 = y.1 := by
        rw [mem_sphere_zero_iff_norm.1 y.2, inv_one, one_smul]
      filter_upwards [(hV.preimage continuous_subtype_val).mem_nhds ((h1 x).symm ▸ hx :)] with y hy
      exact h1 y ▸ hy
    obtain ⟨B, hB, hxB, h⟩ := QuaternionBundle.exists_isConjugation_of_mem F F' hx (hj x hx)
      ((h1 hF.isReading.isOpen hxV).mono fun y hy => isSmoothAt_const hF hy)
      (p := fun _ => 1) (fun _ => norm_one)
      ((h1 hF'.isReading.isOpen ((hj' x hx).symm ▸ (hV _ (mem_ball_self hρ)).1 hxV :)).mono
        fun y hy q => by simpa using isSmoothAt_const hF' hy q) {y | y.1 ∈ Γ.complement}
    exact ⟨B, hB, _, hxB, h, continuousOn_const⟩
  · have hxS : x.1 ∈ Γ.singularSet := not_not.1 fun h => hxV ⟨hx1, h⟩
    have hxS' : x.1 ∈ Γ'.singularSet :=
      not_not.1 fun h => hxV ((hV _ (mem_ball_self hρ)).2 ⟨hx1, h⟩)
    obtain ⟨R, hR, u, v, hu⟩ := Model.exists_isIntertwinerPair_near_of_eventually hA hA' (hxq ▸ hxS)
      hΓ
    obtain ⟨ε, hε, hFε⟩ := hF.exists_thickening_curvatureMap_eq_zero hA
    obtain ⟨ε', hε', hFε'⟩ := hF'.exists_thickening_curvatureMap_eq_zero hA'
    rw [← hxq] at hu
    set B := ball x.1 (min (min R ρ) (min ε ε'))
    have hB : IsOpen {y : ConeSphere ζ | y.1 ∈ B} := isOpen_ball.preimage hc
    have hBR : B ⊆ ball x.1 R := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
    have hBρ : B ⊆ ball x.1 ρ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
    have hBε : B ⊆ thickening ε Γ.singularSet := fun w hw =>
      mem_thickening_iff.2 ⟨_, hxS, hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    have hBε' : B ⊆ thickening ε' Γ'.singularSet := fun w hw =>
      mem_thickening_iff.2 ⟨_, hxS', hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    classical
    let g (y : ConeSphere ζ) : ℍ[ℝ] := if y.1 ∈ Γ.complement ∩ B then star (u y.1) else 1
    have hg (y : ConeSphere ζ) : ‖g y‖ = 1 := by
      simp only [g]
      split_ifs with h
      · rw [norm_star, hu.norm_left (Model.mem_conePart h.1 (hBR h.2))]
      · exact norm_one
    refine ⟨{y | y.1 ∈ B}, hB, g, mem_ball_self (lt_min (lt_min hR hρ) (lt_min hε hε')),
      isConjugation (j := j.restrOpen _ hB) hF hA hF' hA' (fun y hy => ?_)
        (fun y hy => ⟨hj' y hy.1, hy.2⟩) (fun y hy => hFε _ (hBε ?_)) (fun y hy => hFε' _ (hBε' ?_))
          (fun y U hU => exists_isPreconnected_doubleCover hζ hU) isOpen_ball
            Model.isOpen_conePart (fun w hw => ⟨(hV w (hBρ hw.2)).1 hw.1,
              Model.mem_conePart hw.1 (hBR hw.2)⟩) hu.left hg fun y hy => if_pos hy, ?_⟩
    · obtain ⟨e, he⟩ := hj y hy.1
      exact ⟨_, he.restrOpen hB hy.2⟩
    · rw [proj_lift]
      exact hy.2
    · rw [proj_lift]
      exact (hj' y hy.1).symm ▸ hy.2
    · have h1 : ContinuousOn (fun y : ConeSphere ζ => star (u y.1))
          ({y | y.1 ∈ B} ∩ {y | y.1 ∈ Γ.complement}) :=
        continuous_star.comp_continuousOn (hu.left.contDiffOn.continuousOn.comp hc.continuousOn
          fun y hy => Model.mem_conePart hy.2 (hBR hy.1))
      exact h1.congr fun y hy => if_pos ⟨hy.2, hy.1⟩

end FurtherProofs.Orbifold
