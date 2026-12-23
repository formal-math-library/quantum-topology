import Canon.Lemmas.Links2.Proofs.HeegaardDiagram.ComplexDiagram
import Canon.Lemmas.Links2.Proofs.HeegaardDiagram.PolygonClass

/-!
# Empty polygons in Heegaard diagrams

In a pointed Heegaard diagram the differential of the chain complex of a nice diagram counts empty
embedded bigons and squares. For the proofs such a polygon is a chain of regions with a condition on
its boundary, on an oriented smooth surface; officially it is the domain of a class of Whitney disks
in the symmetric product of a Riemann surface. The two notions agree for every complex structure on
the surface of the diagram.

## Main results

* `Published2.Links.HeegaardDiagram.isEmptyPolygon_iff`: the two notions of an empty embedded
  polygon agree.
-/

open Set Filter Metric Topology Function Module FloerAnalysis
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FloerAnalysis.Cells (cellPair)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.HeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

section Mult

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} {H : CurveSystem S m k}

/-- The coefficient of a chain is the same at all points of a region. -/
private theorem mult_eq_of_mem (φ : H.Chain) {z z' : S} (hz : z ∈ H.complement)
    (h : z' ∈ connectedComponentIn H.complement z) : H.mult φ z' = H.mult φ z := by
  have hz' : z' ∈ H.complement := connectedComponentIn_subset _ _ h
  rw [connectedComponentIn_eq_image hz] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [mult, mult, dif_pos hz', dif_pos hz]
  exact congrArg φ (ConnectedComponents.coe_eq_coe'.2 hw)

end Mult

variable {P : PointedHeegaardDiagram} {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] (Φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ P.surface)
  (hP : 0 < P.genus + P.numBasepoints - 1)

private theorem range_lower :
    range ∘ (complexDiagram Φ hP).lower = fun i => Φ ⁻¹' P.curves.alpha i := funext fun i => by
  show range (Φ.symm ∘ (P.alpha_circle i).choose) = _
  rw [range_comp, (P.alpha_circle i).choose_spec.2]
  exact Φ.symm.toEquiv.image_eq_preimage_symm _

private theorem range_upper :
    range ∘ (complexDiagram Φ hP).upper = fun i => Φ ⁻¹' P.curves.beta i := funext fun i => by
  show range (Φ.symm ∘ (P.beta_circle i).choose) = _
  rw [range_comp, (P.beta_circle i).choose_spec.2]
  exact Φ.symm.toEquiv.image_eq_preimage_symm _

variable (P) in
/-- The alpha curves read on the Riemann surface. -/
private abbrev alphaPull : Fin (P.genus + P.numBasepoints - 1) → Set X :=
  fun i => Φ ⁻¹' P.curves.alpha i

variable (P) in
/-- The beta curves read on the Riemann surface. -/
private abbrev betaPull : Fin (P.genus + P.numBasepoints - 1) → Set X :=
  fun i => Φ ⁻¹' P.curves.beta i

omit [RiemannSurface X] in
private theorem curveUnion_alphaPull : curveUnion (alphaPull P Φ) = Φ ⁻¹' P.curves.alphaUnion :=
  preimage_iUnion.symm

omit [RiemannSurface X] in
private theorem curveUnion_betaPull : curveUnion (betaPull P Φ) = Φ ⁻¹' P.curves.betaUnion :=
  preimage_iUnion.symm

omit [RiemannSurface X] in
private theorem offCurves_pull :
    offCurves (alphaPull P Φ) (betaPull P Φ) = Φ ⁻¹' P.curves.complement := by
  rw [offCurves, curveUnion_alphaPull, curveUnion_betaPull]
  rfl

omit [ChartedSpace ℂ X] [RiemannSurface X] in
open Classical in
/-- The number of the points of a generator at a point. -/
private theorem count_points (e : X ≃ P.surface) (x : P.curves.Generator) (p : X) :
    ((SymmetricProductSpace.points (SymmetricProductSpace.mk (e.symm ∘ x.point))).count p : ℤ) =
      x.indicator (e p) := by
  have hx : Injective x.point := fun i j hij => by
    by_contra hne
    obtain ⟨σ, hσ⟩ := x.exists_perm
    exact disjoint_left.1 (P.alpha_disjoint hne) (hσ i).1 (hij ▸ (hσ j).1)
  rw [DomainBoundary.count_points_mk, Generator.indicator]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.card_eq_one.2 ⟨i, ?_⟩, Nat.cast_one]
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton, comp_apply, Equiv.symm_apply_eq, ← hi, hx.eq_iff]
    simp
  · rw [Finset.card_eq_zero.2, Nat.cast_zero]
    refine Finset.filter_eq_empty_iff.2 fun i _ hi => h ⟨i, ?_⟩
    rw [← hi, comp_apply, e.apply_symm_apply]

variable {Φ} {φ : P.curves.Chain} {f : X → ℤ}
  (hf : ∀ q, Φ q ∈ P.curves.complement → f q = P.curves.mult φ (Φ q))
include hf

omit [RiemannSurface X] in
/-- The coefficients are constant on the regions. -/
private theorem eq_of_mem_region {q r : X} (hq : Φ q ∈ P.curves.complement)
    (hr : r ∈ connectedComponentIn (Φ ⁻¹' P.curves.complement) q) : f r = f q := by
  have h : Φ r ∈ connectedComponentIn P.curves.complement (Φ q) := by
    have h1 := isPreconnected_connectedComponentIn (F := Φ ⁻¹' P.curves.complement) (x := q)
    refine (h1.image Φ Φ.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem Φ (mem_connectedComponentIn hq)) ?_ (mem_image_of_mem Φ hr)
    exact image_subset_iff.2 (connectedComponentIn_subset _ _)
  rw [hf q hq, hf r (connectedComponentIn_subset _ _ h), mult_eq_of_mem φ hq h]

variable (hΦ : ∀ p, Canon.PreservesOrientation
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap complexOrientation
    (P.orientation.orient (Φ p)))
include hΦ

/-- At a crossing there is a positive chart onto the unit disc in which the curves are the axes and
the coefficients in the quarters are those of the proofs. -/
private theorem exists_chart {p : X} (hp : Φ p ∈ P.curves.crossings) :
    ∃ (c : P.curves.CrossingChart P.orientation (Φ p)) (Ψ : OpenPartialHomeomorph X ℂ),
      IsStraightening 1 p Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ Φ ⁻¹' P.curves.alphaUnion ↔ (Ψ x).im = 0) ∧
        (x ∈ Φ ⁻¹' P.curves.betaUnion ↔ (Ψ x).re = 0)) ∧
      ∀ q : Fin 4, f (quadrantPoint (CornerChart.onUniv Ψ) (q : ZMod 4)) =
        P.curves.quadrantMult P.orientation c φ q := by
  obtain ⟨c⟩ := P.isTransverse _ hp
  obtain ⟨Ψ, hΨ, hax, δ, hδ, h⟩ := exists_straightening Φ (A := Φ ⁻¹' P.curves.alphaUnion)
    (B := Φ ⁻¹' P.curves.betaUnion) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (hΦ p) c
  refine ⟨c, Ψ, hΨ, hax, fun q => ?_⟩
  obtain ⟨hz, hre, him⟩ := (Manifold3.mem_sector_iff _ _).1 (CornerChart.middle_mem_sector q)
  set z : ℂ := (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (n := 4) q
  replace hz : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hv : δ • !₂[z.re, z.im] ∈ openQuadrant q := by
    have e : quadrant q 0 = (-1) ^ ((ZMod.val (n := 4) q + 1) / 2) ∧
        quadrant q 1 = (-1) ^ (ZMod.val (n := 4) q / 2) := by
      fin_cases q <;> simp [quadrant, ZMod.val]
    have h0 : (δ • !₂[z.re, z.im]) 0 = δ * z.re ∧ (δ • !₂[z.re, z.im]) 1 = δ * z.im := by simp
    rw [openQuadrant, mem_ofPred_eq, e.1, e.2, h0.1, h0.2]
    exact ⟨by linarith [mul_pos hδ hre], by linarith [mul_pos hδ him]⟩
  have h1 : Φ (quadrantPoint (CornerChart.onUniv Ψ) (q : ZMod 4)) =
      c.chart.symm (δ • !₂[z.re, z.im]) := h z hz
  have hoff : Φ (quadrantPoint (CornerChart.onUniv Ψ) (q : ZMod 4)) ∈ P.curves.complement := by
    rw [h1]
    exact c.symm_mem_complement (left_ne_zero_of_mul hv.1.ne') (left_ne_zero_of_mul hv.2.ne')
  rw [hf _ hoff, h1, c.mult_symm_eq_quadrantMult φ hv]

/-- The point measure at a crossing is a quarter of the sum over the corners. -/
private theorem pointMeasureAt_eq {p : X} (hp : Φ p ∈ P.curves.crossings) :
    IsCrossing (alphaPull P Φ) (betaPull P Φ) p ∧
      pointMeasureAt (alphaPull P Φ) (betaPull P Φ) f p =
        (P.curves.cornerSum P.orientation φ (Φ p) : ℚ) / 4 := by
  obtain ⟨c, Ψ, hΨ, hax, h⟩ := exists_chart hf hΦ hp
  have hc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  rw [← curveUnion_alphaPull, ← curveUnion_betaPull] at hc
  refine ⟨⟨_, hc⟩, ?_⟩
  rw [BP.pointMeasureAt_eq_of_chart (by
    rw [curveUnion_alphaPull, curveUnion_betaPull]
    exact fun x hx y hy => eq_of_mem_region hf hx hy) hc, cornerSum_eq c φ, Int.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun q _ => congrArg _ (h q)

open Classical in
/-- The corners of the coefficients are those of two generators exactly when the boundary along the
alpha curves leads from one to the other. -/
private theorem hasCorners_iff (x y : P.curves.Generator) :
    DomainBoundary.HasCorners (Φ ⁻¹' P.curves.alphaUnion) (Φ ⁻¹' P.curves.betaUnion) f
        (SymmetricProductSpace.mk (Φ.symm ∘ x.point))
        (SymmetricProductSpace.mk (Φ.symm ∘ y.point)) ↔
      ∀ p ∈ P.curves.crossings, P.curves.alphaVertexBoundary P.orientation φ p =
        y.indicator p - x.indicator p := by
  have key : ∀ (p : X) (c : P.curves.CrossingChart P.orientation (Φ p))
      (Ψ : OpenPartialHomeomorph X ℂ), (∀ q : Fin 4,
        f (quadrantPoint (CornerChart.onUniv Ψ) (q : ZMod 4)) =
          P.curves.quadrantMult P.orientation c φ q) →
      CornerChart.alternatingSum f (CornerChart.onUniv Ψ) =
        -P.curves.alphaVertexBoundary P.orientation φ (Φ p) := fun p c Ψ h => by
    rw [alphaVertexBoundary_eq c φ, ← h 0, ← h 1, ← h 2, ← h 3, CornerChart.alternatingSum]
    show _ = -(-f (quadrantPoint _ (0 : ZMod 4)) + f (quadrantPoint _ (1 : ZMod 4)) -
      f (quadrantPoint _ (2 : ZMod 4)) + f (quadrantPoint _ (3 : ZMod 4)))
    ring
  have hxy : ∀ (x : P.curves.Generator) (p : X), ((SymmetricProductSpace.points
      (SymmetricProductSpace.mk (Φ.symm ∘ x.point))).count p : ℤ) = x.indicator (Φ p) :=
    count_points Φ.toEquiv
  constructor
  · intro h q hq
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := Φ.surjective q
    obtain ⟨c, Ψ, hΨ, hax, hΨf⟩ := exists_chart hf hΦ hq
    have h1 := h.alternatingSum_eq (fun x hx y hy => eq_of_mem_region hf hx hy) hq one_ne_zero
      hΨ hax
    rw [key p c Ψ hΨf, hxy, hxy] at h1
    linarith
  · intro h p hp
    obtain ⟨c, Ψ, hΨ, hax, hΨf⟩ := exists_chart hf hΦ hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [key p c Ψ hΨf, hxy, hxy, h _ hp]
    ring

/-- The crossings on the Riemann surface. -/
private theorem isCrossing_iff {p : X} :
    IsCrossing (alphaPull P Φ) (betaPull P Φ) p ↔ Φ p ∈ P.curves.crossings := by
  refine ⟨fun ⟨c, _, h0, hax⟩ => ?_, fun hp => (pointMeasureAt_eq hf hΦ hp).1⟩
  have h := hax 0 (mem_ball_self one_pos)
  rw [h0, curveUnion_alphaPull, curveUnion_betaPull] at h
  exact ⟨h.1.2 rfl, h.2.2 rfl⟩

omit hΦ

omit [RiemannSurface X] in
/-- The coefficients are zero and one. -/
private theorem coeff_iff : (∀ q ∈ offCurves (alphaPull P Φ) (betaPull P Φ), f q = 0 ∨ f q = 1) ↔
    ∀ R, φ R = 0 ∨ φ R = 1 := by
  rw [offCurves_pull]
  refine ⟨fun h R => ?_, fun h q hq => ?_⟩
  · obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    obtain ⟨q, rfl⟩ : ∃ q, Φ q = z := Φ.surjective z
    have := h q hz
    rwa [hf q hz, mult, dif_pos hz] at this
  · have hq' : Φ q ∈ P.curves.complement := hq
    rw [hf q hq, mult, dif_pos hq']
    exact h _

omit [RiemannSurface X] in
/-- The region covered by a chain with coefficients zero and one. -/
private theorem closure_eq (h : ∀ R, φ R = 0 ∨ φ R = 1) :
    closure {q ∈ offCurves (alphaPull P Φ) (betaPull P Φ) | f q = 1} =
      Φ ⁻¹' P.curves.support φ := by
  have h1 : {q ∈ offCurves (alphaPull P Φ) (betaPull P Φ) | f q = 1} =
      Φ ⁻¹' {z | P.curves.mult φ z ≠ 0} := by
    rw [offCurves_pull]
    ext q
    simp only [mem_ofPred_eq, mem_preimage]
    by_cases hq : Φ q ∈ P.curves.complement
    · rw [hf q hq, mult, dif_pos hq]
      rcases h (ConnectedComponents.mk ⟨Φ q, hq⟩) with h | h <;> simp [h, hq]
    · simp [mult, hq]
  rw [h1, CurveSystem.support]
  exact (Φ.toHomeomorph.preimage_closure _).symm

omit hf [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Embedded closed discs. -/
private theorem nonempty_homeomorph_iff {S : Type*} [TopologicalSpace S] (e : X ≃ₜ S) {T : Set S} :
    Nonempty (↥(e ⁻¹' T) ≃ₜ closedBall (0 : ℂ) 1) ↔
      ∃ u : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → S, IsEmbedding u ∧ range u = T := by
  have g : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  have e' : ↥(e ⁻¹' T) ≃ₜ T := e.subtype fun _ => Iff.rfl
  constructor
  · rintro ⟨h⟩
    refine ⟨fun z => ((g.symm.trans (h.symm.trans e')) z : S),
      IsEmbedding.subtypeVal.comp (g.symm.trans (h.symm.trans e')).isEmbedding, ?_⟩
    rw [range_comp', (g.symm.trans (h.symm.trans e')).surjective.range_eq, image_univ,
      Subtype.range_coe]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e'.trans (hu.toHomeomorph.symm.trans g.symm)⟩

include hΦ in
/-- The vertices of a chain with coefficients zero and one. -/
private theorem vertices_iff (h01 : ∀ R, φ R = 0 ∨ φ R = 1) (n : ℕ) :
    ({p | IsCrossing (alphaPull P Φ) (betaPull P Φ) p ∧
          pointMeasureAt (alphaPull P Φ) (betaPull P Φ) f p = 1 / 4}.encard = (2 * n : ℕ) ∧
        ∀ p, IsCrossing (alphaPull P Φ) (betaPull P Φ) p →
          pointMeasureAt (alphaPull P Φ) (betaPull P Φ) f p ≠ 3 / 4) ↔
      (P.curves.vertices P.orientation φ).Finite ∧
        (P.curves.vertices P.orientation φ).ncard = 2 * n ∧
        ∀ p ∈ P.curves.vertices P.orientation φ, P.curves.cornerSum P.orientation φ p = 1 := by
  have hm : ∀ z, 0 ≤ P.curves.mult φ z ∧ P.curves.mult φ z ≤ 1 := fun z => by
    rw [mult]
    split_ifs with hz
    · rcases h01 (ConnectedComponents.mk ⟨z, hz⟩) with h | h <;> simp [h]
    · simp
  have hb : ∀ q ∈ P.curves.crossings, 0 ≤ P.curves.cornerSum P.orientation φ q ∧
      P.curves.cornerSum P.orientation φ q ≤ 4 := fun q hq => by
    obtain ⟨c⟩ := P.isTransverse q hq
    rw [cornerSum_eq c φ, Fin.sum_univ_four]
    have h0 := hm (c.chart.symm (quadrant 0))
    have h1 := hm (c.chart.symm (quadrant 1))
    have h2 := hm (c.chart.symm (quadrant 2))
    have h3 := hm (c.chart.symm (quadrant 3))
    simp only [quadrantMult]
    omega
  set V : Set P.surface := {q ∈ P.curves.crossings | P.curves.cornerSum P.orientation φ q = 1}
  have hU : {p | IsCrossing (alphaPull P Φ) (betaPull P Φ) p ∧
      pointMeasureAt (alphaPull P Φ) (betaPull P Φ) f p = 1 / 4} = Φ ⁻¹' V := by
    ext p
    rw [mem_ofPred_eq, isCrossing_iff hf hΦ]
    refine and_congr_right fun hp => ?_
    rw [(pointMeasureAt_eq hf hΦ hp).2]
    constructor
    · intro h
      have h' : (P.curves.cornerSum P.orientation φ (Φ p) : ℚ) = 1 := by linarith
      exact_mod_cast h'
    · intro h
      rw [h]
      norm_num
  have hV : ∀ {q}, q ∈ P.curves.vertices P.orientation φ → q ∈ V ∨
      P.curves.cornerSum P.orientation φ q = 3 := fun {q} ⟨hq, hodd⟩ => by
    obtain ⟨h0, h4⟩ := hb q hq
    obtain ⟨r, hr⟩ := hodd
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · exact Or.inl ⟨hq, by simpa using hr⟩
    · exact Or.inr (by simpa using hr)
  have hVv : V ⊆ P.curves.vertices P.orientation φ := fun q hq =>
    ⟨hq.1, by rw [hq.2]; exact odd_one⟩
  have hUV : (Φ ⁻¹' V).encard = V.encard :=
    encard_preimage_of_injective_subset_range Φ.injective fun q _ => Φ.surjective q
  rw [hU, hUV]
  constructor
  · rintro ⟨hn, h3⟩
    have hVe : P.curves.vertices P.orientation φ = V := subset_antisymm (fun q hq => by
      refine (hV hq).resolve_right fun h => ?_
      obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := Φ.surjective q
      refine h3 p ((isCrossing_iff hf hΦ).2 hq.1) ?_
      rw [(pointMeasureAt_eq hf hΦ hq.1).2, h]
      norm_num) hVv
    rw [hVe]
    exact ⟨finite_of_encard_eq_coe hn, by rw [ncard_def, hn, ENat.toNat_natCast], fun q hq => hq.2⟩
  · rintro ⟨hfin, hn, h1⟩
    have hVe : P.curves.vertices P.orientation φ = V :=
      subset_antisymm (fun q hq => ⟨hq.1, h1 q hq⟩) hVv
    rw [hVe] at hfin hn h1
    refine ⟨by rw [← hfin.cast_ncard_eq, hn], fun p hp h => ?_⟩
    have hp' := (isCrossing_iff hf hΦ).1 hp
    rw [(pointMeasureAt_eq hf hΦ hp').2] at h
    have h' : (P.curves.cornerSum P.orientation φ (Φ p) : ℚ) = 3 := by linarith
    have h'' : P.curves.cornerSum P.orientation φ (Φ p) = 3 := by exact_mod_cast h'
    have := h1 (Φ p) (hVe ▸ ⟨hp', by rw [h'']; decide⟩)
    omega

omit hf [ChartedSpace ℂ X] [RiemannSurface X] in
private theorem mem_points_iff (e : X ≃ P.surface) (x : P.curves.Generator) (p : X) :
    p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (e.symm ∘ x.point)) ↔
      ∃ i, x.point i = e p := by
  rw [SymmetricProductSpace.points_mk]
  simp [Equiv.symm_apply_eq]

omit hf [ChartedSpace ℂ X] [RiemannSurface X] in
private theorem mk_mem_torus (e : X ≃ P.surface) (x : P.curves.Generator) :
    SymmetricProductSpace.mk (e.symm ∘ x.point) ∈
      HeegaardFloer.torus (fun i => e ⁻¹' P.curves.alpha i) ∩
        HeegaardFloer.torus (fun i => e ⁻¹' P.curves.beta i) := by
  obtain ⟨σ, hσ⟩ := x.exists_perm
  refine ⟨⟨e.symm ∘ x.point, fun i => ?_, rfl⟩, (e.symm ∘ x.point) ∘ σ.symm, fun j => ?_,
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm, rfl⟩).symm⟩
  · rw [comp_apply, mem_preimage, e.apply_symm_apply]
    exact (hσ i).1
  · rw [comp_apply, comp_apply, mem_preimage, e.apply_symm_apply]
    simpa using (hσ (σ.symm j)).2

include hΦ hP in
/-- Polygons in terms of a chain. -/
private theorem isEmptyPolygon_iff_of_eq (n : ℕ) (x y : P.curves.Generator) :
    IsEmptyPolygon (alphaPull P Φ) (betaPull P Φ) (Φ.symm ∘ P.curves.base) n
        (SymmetricProductSpace.mk (Φ.symm ∘ x.point))
        (SymmetricProductSpace.mk (Φ.symm ∘ y.point)) f ↔
      P.curves.IsEmptyEmbeddedPolygon P.orientation n x y φ := by
  set D := complexDiagram Φ hP
  have hl : range ∘ D.lower = alphaPull P Φ := range_lower Φ hP
  have hu : range ∘ D.upper = betaPull P Φ := range_upper Φ hP
  have hgen : ∀ x : P.curves.Generator, SymmetricProductSpace.mk (Φ.symm ∘ x.point) ∈
      HeegaardFloer.torus (range ∘ D.lower) ∩ HeegaardFloer.torus (range ∘ D.upper) := fun x => by
    rw [hl, hu]
    exact mk_mem_torus Φ.toEquiv x
  let x' : D.Generator := ⟨_, hgen x⟩
  let y' : D.Generator := ⟨_, hgen y⟩
  have hwoff : ∀ i, (Φ.symm ∘ P.curves.base) i ∈ offCurves (alphaPull P Φ) (betaPull P Φ) :=
    fun i => by
      rw [offCurves_pull]
      rw [mem_preimage, comp_apply, Φ.apply_symm_apply]
      exact P.base_mem_complement i
  have hw : ∀ i, f ((Φ.symm ∘ P.curves.base) i) = P.curves.mult φ (P.curves.base i) := fun i => by
    have h := hf (Φ.symm (P.curves.base i)) (by
      rw [Φ.apply_symm_apply]
      exact P.base_mem_complement i)
    rwa [Φ.apply_symm_apply] at h
  have hcl : Manifold3.circleSet D.lower = Φ ⁻¹' P.curves.alphaUnion :=
    (congrArg curveUnion hl).trans (curveUnion_alphaPull Φ)
  have hcu : Manifold3.circleSet D.upper = Φ ⁻¹' P.curves.betaUnion :=
    (congrArg curveUnion hu).trans (curveUnion_betaPull Φ)
  have hint : interior (Φ ⁻¹' P.curves.support φ) = Φ ⁻¹' interior (P.curves.support φ) :=
    (Φ.toHomeomorph.preimage_interior _).symm
  have hpt : ∀ (x : P.curves.Generator) (p : X),
      p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (Φ.symm ∘ x.point)) ↔
        ∃ i, x.point i = Φ p := mem_points_iff Φ.toEquiv
  rw [← hl, ← hu] at hwoff ⊢
  constructor
  · rintro ⟨⟨⟨ψ, hψ⟩, h01, hdisc, hcard, h3, hne⟩, ψ', hψ', hfree⟩
    have hK := (Link.eventually_and_hasCorners_of_isDomain (D := D) (x := x') (y := y') hψ).2
    have hbase := (hψ'.isWFree_iff hwoff).1 hfree
    rw [hl, hu] at h01 hdisc hcard h3 hne
    have hφ := (coeff_iff hf).1 h01
    rw [closure_eq hf hφ] at hdisc hne
    have hv := (vertices_iff hf hΦ hφ n).1 ⟨hcard, h3⟩
    rw [hcl, hcu] at hK
    refine ⟨⟨(hasCorners_iff hf hΦ x y).1 hK, fun i => (hw i).symm.trans (hbase i)⟩, hφ,
      (nonempty_homeomorph_iff Φ.toHomeomorph).1 hdisc, hv.1, hv.2.1, hv.2.2, fun i => ?_⟩
    have key : ∀ z : P.surface, (∃ i, x.point i = z) ∨ (∃ i, y.point i = z) →
        z ∉ interior (P.curves.support φ) := fun z hz => by
      obtain ⟨p, rfl⟩ : ∃ p, Φ p = z := Φ.surjective z
      have h := hne p (hz.imp (hpt x p).2 (hpt y p).2)
      rwa [hint] at h
    exact ⟨key _ (Or.inl ⟨i, rfl⟩), key _ (Or.inr ⟨i, rfl⟩)⟩
  · intro h
    have hφ := h.coeff
    have h01 := (coeff_iff hf).2 hφ
    have hK := (hasCorners_iff hf hΦ x y).2 h.isBasepointFreeDomain.boundary
    have hbase : ∀ i, f ((Φ.symm ∘ P.curves.base) i) = 0 := fun i =>
      (hw i).trans (h.isBasepointFreeDomain.base i)
    obtain ⟨hcard, h3⟩ := (vertices_iff hf hΦ hφ n).2
      ⟨h.finite_vertices, h.card_vertices, h.cornerSum_eq_one⟩
    have hdisc : Nonempty (↥(closure {q ∈ offCurves (alphaPull P Φ) (betaPull P Φ) | f q = 1}) ≃ₜ
        closedBall (0 : ℂ) 1) := by
      rw [closure_eq hf hφ]
      exact (nonempty_homeomorph_iff Φ.toHomeomorph).2 h.isDisc
    have hne : ∀ p, p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (Φ.symm ∘ x.point)) ∨
        p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk (Φ.symm ∘ y.point)) →
        p ∉ interior (closure {q ∈ offCurves (alphaPull P Φ) (betaPull P Φ) | f q = 1}) :=
      fun p hp => by
        rw [closure_eq hf hφ, hint]
        rcases hp.imp (hpt x p).1 (hpt y p).1 with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact fun h' => (h.empty i).1 (hi ▸ h')
        · exact fun h' => (h.empty i).2 (hi ▸ h')
    have hconst : (cellPair D).IsRegionConstant f := fun q hq r hr => by
      have hoff : (cellPair D).off = Φ ⁻¹' P.curves.complement := by
        show (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ = _
        rw [hcl, hcu]
        rfl
      have hq' : q ∈ Φ ⁻¹' P.curves.complement := hoff ▸ hq
      have hr' : r ∈ connectedComponentIn (Φ ⁻¹' P.curves.complement) q := hoff ▸ hr
      exact eq_of_mem_region hf hq' hr'
    rw [← hl, ← hu] at h01 hcard h3 hdisc hne
    rw [← hcl, ← hcu] at hK
    obtain ⟨ψ, hψ⟩ := exists_isDomain_of_polygon (D := D) (x := x') (y := y') (n := n) hconst hK
      hbase h01 hdisc hcard h3 hne
    exact ⟨⟨⟨ψ, hψ⟩, h01, hdisc, hcard, h3, hne⟩, ψ, hψ, (hψ.isWFree_iff hwoff).2 hbase⟩

omit hf

/-- **Empty embedded polygons.** Let `P` be a pointed Heegaard diagram of the proofs with at least
one alpha curve, and let a Riemann surface be given with an orientation-preserving diffeomorphism to
its surface. A function on the Riemann surface is an official empty embedded `2n`-gon between two
generators if and only if its values off the curves are the coefficients of one of the proofs. -/
theorem isEmptyPolygon_iff (hP : 0 < P.genus + P.numBasepoints - 1) (hΦ : ∀ p,
      Canon.PreservesOrientation
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Φ p : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
        complexOrientation (P.orientation.orient (Φ p)))
    (n : ℕ) (x y : P.curves.Generator) :
    IsEmptyPolygon (fun i => Φ ⁻¹' P.curves.alpha i) (fun i => Φ ⁻¹' P.curves.beta i)
        (Φ.symm ∘ P.curves.base) n (SymmetricProductSpace.mk (Φ.symm ∘ x.point))
        (SymmetricProductSpace.mk (Φ.symm ∘ y.point)) f ↔
      ∃ φ : P.curves.Chain, P.curves.IsEmptyEmbeddedPolygon P.orientation n x y φ ∧
        ∀ q, Φ q ∈ P.curves.complement → f q = P.curves.mult φ (Φ q) := by
  refine ⟨fun h => ?_, fun ⟨φ, hφ, hf⟩ => (isEmptyPolygon_iff_of_eq hP hf hΦ n x y).2 hφ⟩
  obtain ⟨ψ, hψ⟩ := h.1.1
  let φ : P.curves.Chain := fun R =>
    f (Φ.symm ((ConnectedComponents.surjective_coe R).choose : P.surface))
  have hf : ∀ q, Φ q ∈ P.curves.complement → f q = P.curves.mult φ (Φ q) := fun q hq => by
    rw [mult, dif_pos hq]
    set R : P.curves.Region := ConnectedComponents.mk ⟨Φ q, hq⟩
    set z := (ConnectedComponents.surjective_coe R).choose
    have hz : ConnectedComponents.mk z = R := (ConnectedComponents.surjective_coe R).choose_spec
    have h1 : (z : P.surface) ∈ connectedComponentIn P.curves.complement (Φ q) := by
      rw [connectedComponentIn_eq_image hq]
      exact ⟨z, ConnectedComponents.coe_eq_coe'.1 hz, rfl⟩
    have h2 : Φ.symm z ∈ connectedComponentIn (offCurves (alphaPull P Φ) (betaPull P Φ)) q := by
      rw [offCurves_pull]
      refine ((isPreconnected_connectedComponentIn (F := P.curves.complement) (x := Φ q)).image
        Φ.symm Φ.symm.continuous.continuousOn).subset_connectedComponentIn
        ⟨Φ q, mem_connectedComponentIn hq, Φ.symm_apply_apply q⟩ ?_ ⟨_, h1, rfl⟩
      rintro _ ⟨r, hr, rfl⟩
      rw [mem_preimage, Φ.apply_symm_apply]
      exact connectedComponentIn_subset _ _ hr
    have : Nonempty X := ⟨q⟩
    exact (hψ.eq_of_mem_connectedComponentIn
      (fun i => (P.isCompact_alpha i).isClosed.preimage Φ.continuous)
      (fun i => (P.isCompact_beta i).isClosed.preimage Φ.continuous)
      (by rw [offCurves_pull]; exact hq) h2).symm
  exact ⟨φ, (isEmptyPolygon_iff_of_eq hP hf hΦ n x y).1 h, hf⟩

end Published2.Links.HeegaardDiagram
