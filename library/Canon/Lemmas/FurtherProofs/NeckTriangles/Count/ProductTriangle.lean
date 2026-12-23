/-
A product of regular triangles is regular.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.Intertwining
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductDiscChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductZero
import Canon.Lemmas.FloerAnalysis.CPT.DiagramPrimitives
import Canon.Lemmas.FloerAnalysis.GLUB.StripDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularTransport
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedUniqueness.Split.Regularity.PairSections
import Canon.Lemmas.FurtherProofs.NeckTriangles.TriangleTransport

/-!
# Products of regular triangles

A diffeomorphism of an open set of a product onto an open set carries two regular triangles to a
regular triangle, for structures that along the pair are the product of those of the two triangles:
in the product of two chart families the equation has the equations of the two triangles as parts,
and so has its linearisation.

## Main definitions

* `FurtherProofs.NeckTriangles.HasFamilyCoefficients`: a family of structures has coefficients
  in the chart families along a triangle.

## Main results

* `FurtherProofs.NeckTriangles.exists_productTriangleChart`: the product of chart families.
* `FurtherProofs.NeckTriangles.exists_productTriangleCharts`: chart families along two regular
  triangles and their product.
* `FurtherProofs.NeckTriangles.isRegularTriangle_prod`: the regular product.
-/

open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerTheory.BorderedUniqueness

/-! ### Chart families -/

section Chart

variable {a b : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin a → ℂ) X] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (Fin b → ℂ) Y] {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin (a + b) → ℂ) Z] {F : OpenPartialHomeomorph (X × Y) Z}
  (hF : ContMDiffOn ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞ F F.source)
  (hF' : ContMDiffOn 𝓘(ℝ, Fin (a + b) → ℂ) ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) ∞ F.symm
    F.target)
  {TαA TβA TγA : Set X} {TαB TβB TγB : Set Y} {Tα Tβ Tγ : Set Z}
  (hα : ∀ q ∈ F.source, F q ∈ Tα ↔ q.1 ∈ TαA ∧ q.2 ∈ TαB)
  (hβ : ∀ q ∈ F.source, F q ∈ Tβ ↔ q.1 ∈ TβA ∧ q.2 ∈ TβB)
  (hγ : ∀ q ∈ F.source, F q ∈ Tγ ↔ q.1 ∈ TγA ∧ q.2 ∈ TγB)
  {x y v : X} {x' y' v' : Y}

include hF hF' hα hβ hγ

/-- **The product chart family along a product of triangles.** -/
theorem exists_productTriangleChart [IsManifold 𝓘(ℝ, Fin (a + b) → ℂ) ∞ Z]
    {ΦA : (ℝ × ℝ) × (Fin a → ℂ) → X} {ΨA : (ℝ × ℝ) × X → Fin a → ℂ}
    {VA : Set ((ℝ × ℝ) × (Fin a → ℂ))} {WA : Set ((ℝ × ℝ) × X)} {RA : ℝ}
    {ΦB : (ℝ × ℝ) × (Fin b → ℂ) → Y} {ΨB : (ℝ × ℝ) × Y → Fin b → ℂ}
    {VB : Set ((ℝ × ℝ) × (Fin b → ℂ))} {WB : Set ((ℝ × ℝ) × Y)} {RB ρ : ℝ}
    (hA : IsTriangleChart TαA TβA TγA x y v ΦA ΨA VA WA ρ RA)
    (hB : IsTriangleChart TαB TβB TγB x' y' v' ΦB ΨB VB WB ρ RB)
    (hmem : ∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin a → ℂ) ρ, ∀ w' ∈ ball (0 : Fin b → ℂ) ρ,
      (ΦA (q, w), ΦB (q, w')) ∈ F.source) :
    ∃ Ψ V W R, IsTriangleChart Tα Tβ Tγ (F (x, x')) (F (y, y')) (F (v, v')) (productChart F ΦA ΦB)
      Ψ V W ρ R := by
  obtain ⟨hpA, hpB⟩ := contDiff_parts (d := a) (m := b)
  have hρ := hA.radius_pos
  set V₀ : Set ((ℝ × ℝ) × (Fin (a + b) → ℂ)) :=
    {q | (q.1, leftVec q.2) ∈ VA ∧ (q.1, rightVec q.2) ∈ VB}
  have hV₀ : IsOpen V₀ := (hA.isOpen_source.preimage hpA.continuous).inter
    (hB.isOpen_source.preimage hpB.continuous)
  set pair : (ℝ × ℝ) × (Fin (a + b) → ℂ) → X × Y := fun q =>
    (ΦA (q.1, leftVec q.2), ΦB (q.1, rightVec q.2))
  have hpair : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (a + b) → ℂ))
      ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) ∞ pair V₀ :=
    (hA.contMDiffOn.comp hpA.contMDiff.contMDiffOn fun q hq => hq.1).prodMk
      (hB.contMDiffOn.comp hpB.contMDiff.contMDiffOn fun q hq => hq.2)
  set V := V₀ ∩ pair ⁻¹' F.source
  have hVo : IsOpen V := hpair.continuousOn.isOpen_inter_preimage hV₀ F.open_source
  have hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin (a + b) → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞
      (productChart F ΦA ΦB) V := hF.comp (hpair.mono inter_subset_left) fun q hq => hq.2
  set W : Set ((ℝ × ℝ) × Z) :=
    {q | q.2 ∈ F.target ∧ (q.1, (F.symm q.2).1) ∈ WA ∧ (q.1, (F.symm q.2).2) ∈ WB}
  have hWo : IsOpen W := by
    have hc : ContinuousOn (fun q : (ℝ × ℝ) × Z => (q.1, F.symm q.2)) (Prod.snd ⁻¹' F.target) :=
      continuous_fst.continuousOn.prodMk
        (F.continuousOn_symm.comp continuous_snd.continuousOn fun q hq => hq)
    exact hc.isOpen_inter_preimage (F.open_target.preimage continuous_snd)
      ((hA.isOpen_target.preimage
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
        (hB.isOpen_target.preimage
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  set Ψ : (ℝ × ℝ) × Z → Fin (a + b) → ℂ := fun q =>
    Fin.append (ΨA (q.1, (F.symm q.2).1)) (ΨB (q.1, (F.symm q.2).2))
  have hΨ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (a + b) → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞ Ψ W := by
    have hs := hF'.comp (contMDiffOn_snd (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) (s := W)) fun q hq => hq.1
    have h1 := hA.contMDiffOn_inverse.comp (contMDiffOn_fst.prodMk
      (contMDiff_fst.comp_contMDiffOn hs)) fun q hq => hq.2.1
    have h2 := hB.contMDiffOn_inverse.comp (contMDiffOn_fst.prodMk
      (contMDiff_snd.comp_contMDiffOn hs)) fun q hq => hq.2.2
    refine contMDiffOn_pi_space.2 fun k => Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simpa only [Ψ, Fin.append_left, Function.comp_def] using contMDiffOn_pi_space.1 h1 i
    · simpa only [Ψ, Fin.append_right, Function.comp_def] using contMDiffOn_pi_space.1 h2 i
  have hleft : ∀ q ∈ V, (q.1, productChart F ΦA ΦB q) ∈ W ∧
      Ψ (q.1, productChart F ΦA ΦB q) = q.2 := fun q hq => by
    obtain ⟨l1, l2⟩ := hA.left_inv _ hq.1.1
    obtain ⟨r1, r2⟩ := hB.left_inv _ hq.1.2
    have e : F.symm (productChart F ΦA ΦB q) = pair q := F.left_inv hq.2
    exact ⟨⟨F.map_source hq.2, by rw [e]; exact ⟨l1, r1⟩⟩, by
      simp only [Ψ, e]
      rw [l2, r2]
      exact Fin.append_castAdd_natAdd⟩
  have hin : ∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin (a + b) → ℂ) ρ, (q, w) ∈ V :=
    fun q hq w hw =>
      have h := parts_mem_ball hρ hw
      ⟨⟨hA.subset_source ⟨hq, h.1⟩, hB.subset_source ⟨hq, h.2⟩⟩, hmem q hq _ h.1 _ h.2⟩
  have hedge : ∀ (T : Set Z) (TA : Set X) (TB : Set Y),
      (∀ q ∈ F.source, F q ∈ T ↔ q.1 ∈ TA ∧ q.2 ∈ TB) → ∀ q ∈ triangleStrip,
      ∀ w ∈ ball (0 : Fin (a + b) → ℂ) ρ, (ΦA (q, leftVec w) ∈ TA ↔ leftVec w ∈ realVectors a) →
      (ΦB (q, rightVec w) ∈ TB ↔ rightVec w ∈ realVectors b) →
      (productChart F ΦA ΦB (q, w) ∈ T ↔ w ∈ realVectors (a + b)) :=
    fun _ _ _ hT q hq w hw h1 h2 => (hT _ (hin q hq w hw).2).trans
      ((and_congr h1 h2).trans mem_realVectors_iff_parts.symm)
  have hR : ∀ {t : ℝ}, max RA RB < t → RA < t ∧ RB < t := fun h => max_lt_iff.1 h
  have hR' : ∀ {t : ℝ}, t < -max RA RB → t < -RA ∧ t < -RB := fun h =>
    ⟨h.trans_le (neg_le_neg (le_max_left _ _)), h.trans_le (neg_le_neg (le_max_right _ _))⟩
  refine ⟨Ψ, V, W, max RA RB,
    { radius_pos := hρ
      time_nonneg := hA.time_nonneg.trans (le_max_left _ _)
      isOpen_source := hVo
      isOpen_target := hWo
      subset_source := fun q hq => hin q.1 hq.1 q.2 hq.2
      contMDiffOn := hΦ
      isInvertible := fun q hq => ?_
      contMDiffOn_inverse := hΨ
      left_inv := hleft
      right_inv := fun q hq => ?_
      static_pos := fun q t hq h1 h2 => ?_
      static_neg := fun q t hq h1 h2 => ?_
      static_corner := fun q p hq h0 h0' h1 h2 h3 => ?_
      zero_pos := fun p hp h1 => ?_
      zero_neg := fun p hp h1 => ?_
      zero_corner := fun p hp h1 => ?_
      edge_one := fun t w hw => ?_
      edge_lower := fun t ht w hw => ?_
      edge_upper := fun t ht w hw => ?_ }⟩
  · refine GLUA.isInvertible_fibreDeriv hWo hΨ
      ((hΦ.contMDiffAt (hVo.mem_nhds hq)).mdifferentiableAt (by simp)) (hleft q hq).1 ?_
    filter_upwards [(Continuous.prodMk_right q.1).continuousAt.preimage_mem_nhds
      (hVo.mem_nhds hq)] with w hw
    exact (hleft _ hw).2
  · obtain ⟨ht, h1, h2⟩ := hq
    obtain ⟨l1, l2⟩ := hA.right_inv _ h1
    obtain ⟨r1, r2⟩ := hB.right_inv _ h2
    have hl : leftVec (Ψ q) = ΨA (q.1, (F.symm q.2).1) := funext fun k => Fin.append_left _ _ k
    have hr : rightVec (Ψ q) = ΨB (q.1, (F.symm q.2).2) := funext fun k => Fin.append_right _ _ k
    have e : pair (q.1, Ψ q) = F.symm q.2 := by
      simp only [pair, hl, hr, l2, r2]
    exact ⟨⟨⟨by rw [hl]; exact l1, by rw [hr]; exact r1⟩, by
      rw [mem_preimage, e]; exact F.map_target ht⟩, (congrArg F e).trans (F.right_inv ht)⟩
  · obtain ⟨l1, l2⟩ := hA.static_pos _ t hq.1.1 (hR h1).1 (hR h2).1
    obtain ⟨r1, r2⟩ := hB.static_pos _ t hq.1.2 (hR h1).2 (hR h2).2
    have e : pair q = pair ((q.1.1, t), q.2) := Prod.ext l2 r2
    exact ⟨⟨⟨l1, r1⟩, by rw [mem_preimage, ← e]; exact hq.2⟩, congrArg F e⟩
  · obtain ⟨l1, l2⟩ := hA.static_neg _ t hq.1.1 (hR' h1).1 (hR' h2).1
    obtain ⟨r1, r2⟩ := hB.static_neg _ t hq.1.2 (hR' h1).2 (hR' h2).2
    have e : pair q = pair ((q.1.1, t), q.2) := Prod.ext l2 r2
    exact ⟨⟨⟨l1, r1⟩, by rw [mem_preimage, ← e]; exact hq.2⟩, congrArg F e⟩
  · obtain ⟨l1, l2⟩ := hA.static_corner _ p hq.1.1 h0 h0' (hR' h1).1 (hR' h2).1 h3
    obtain ⟨r1, r2⟩ := hB.static_corner _ p hq.1.2 h0 h0' (hR' h1).2 (hR' h2).2 h3
    have e : pair q = pair (p, q.2) := Prod.ext l2 r2
    exact ⟨⟨⟨l1, r1⟩, by rw [mem_preimage, ← e]; exact hq.2⟩, congrArg F e⟩
  · exact congrArg F (Prod.ext (hA.zero_pos p hp.1.1 (hR h1).1) (hB.zero_pos p hp.1.2 (hR h1).2))
  · exact congrArg F (Prod.ext (hA.zero_neg p hp.1.1 (hR' h1).1) (hB.zero_neg p hp.1.2 (hR' h1).2))
  · exact congrArg F (Prod.ext (hA.zero_corner p hp (hR' h1).1) (hB.zero_corner p hp (hR' h1).2))
  · have h := parts_mem_ball hρ hw
    exact hedge _ _ _ hα _ (by simp [triangleStrip, strip, Prod.ext_iff]) w hw
      (hA.edge_one t _ h.1) (hB.edge_one t _ h.2)
  · have h := parts_mem_ball hρ hw
    exact hedge _ _ _ hβ _ (by simp [triangleStrip, strip, Prod.ext_iff, ht.ne]) w hw
      (hA.edge_lower t ht _ h.1) (hB.edge_lower t ht _ h.2)
  · have h := parts_mem_ball hρ hw
    exact hedge _ _ _ hγ _ (by simp [triangleStrip, strip, Prod.ext_iff, ht.ne']) w hw
      (hA.edge_upper t ht _ h.1) (hB.edge_upper t ht _ h.2)

end Chart

/-! ### Sections -/

section Sections

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Sections in the coordinates of a product are pairs of sections. -/
theorem exists_productSections (a b : ℕ) {C : Finset ℝ} (hC : IsSpaced C) :
    ∃ (T₁ : PuncturedSections (a + b) hC p →L[ℝ] PuncturedSections a hC p)
      (T₂ : PuncturedSections (a + b) hC p →L[ℝ] PuncturedSections b hC p),
      (∀ η, (⇑(T₁ η : Lp (TR.Jet a) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
          fun x => Stab.jetLift (leftCLM a b)
            ((η : Lp (TR.Jet (a + b)) p (puncturedMeasure C)) x)) ∧
        ∀ x, rep (T₁ η) x = leftCLM a b (rep η x)) ∧
      (∀ η, (⇑(T₂ η : Lp (TR.Jet b) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
          fun x => Stab.jetLift (rightCLM a b)
            ((η : Lp (TR.Jet (a + b)) p (puncturedMeasure C)) x)) ∧
        ∀ x, rep (T₂ η) x = rightCLM a b (rep η x)) ∧
      ∀ ξ₁ ξ₂, ∃ ξ, T₁ ξ = ξ₁ ∧ T₂ ξ = ξ₂ := by
  obtain ⟨T₁, hT₁⟩ := exists_puncturedSectionMap (hC := hC) (p := p) (leftCLM a b)
    fun v hv k => hv (Fin.castAdd b k)
  obtain ⟨T₂, hT₂⟩ := exists_puncturedSectionMap (hC := hC) (p := p) (rightCLM a b)
    fun v hv k => hv (Fin.natAdd a k)
  obtain ⟨I₁, hI₁⟩ := exists_puncturedSectionMap (hC := hC) (p := p) (leftIncl a b)
    fun v hv => leftIncl_mem hv
  obtain ⟨I₂, hI₂⟩ := exists_puncturedSectionMap (hC := hC) (p := p) (rightIncl a b)
    fun v hv => rightIncl_mem hv
  have hparts : ∀ (v : Fin a → ℂ) (w : Fin b → ℂ),
      leftCLM a b (leftIncl a b v + rightIncl a b w) = v ∧
        rightCLM a b (leftIncl a b v + rightIncl a b w) = w := fun v w => by
    rw [map_add, map_add]
    simp only [leftCLM_apply, rightCLM_apply, parts_leftIncl, parts_rightIncl, add_zero, zero_add,
      and_self]
  refine ⟨T₁, T₂, hT₁, hT₂, fun ξ₁ ξ₂ => ⟨I₁ ξ₁ + I₂ ξ₂, Subtype.ext (Lp.ext ?_),
    Subtype.ext (Lp.ext ?_)⟩⟩
  · filter_upwards [(hT₁ (I₁ ξ₁ + I₂ ξ₂)).1, (hI₁ ξ₁).1, (hI₂ ξ₂).1,
      Lp.coeFn_add (I₁ ξ₁ : Lp (TR.Jet (a + b)) p (puncturedMeasure C)) (I₂ ξ₂ : Lp _ _ _)]
      with x h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg _ (h₄.trans (congrArg₂ (· + ·) h₂ h₃))).trans
      (Prod.ext (hparts _ _).1 (Prod.ext (hparts _ _).1 (hparts _ _).1)))
  · filter_upwards [(hT₂ (I₁ ξ₁ + I₂ ξ₂)).1, (hI₁ ξ₁).1, (hI₂ ξ₂).1,
      Lp.coeFn_add (I₁ ξ₁ : Lp (TR.Jet (a + b)) p (puncturedMeasure C)) (I₂ ξ₂ : Lp _ _ _)]
      with x h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg _ (h₄.trans (congrArg₂ (· + ·) h₂ h₃))).trans
      (Prod.ext (hparts _ _).2 (Prod.ext (hparts _ _).2 (hparts _ _).2)))

end Sections

/-! ### Regularity -/

/-- A family of structures has coefficients of the equation in the chart families along triangles
with the given vertices. -/
def HasFamilyCoefficients {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ Tγ : Set X) (x y v : X) : Prop :=
  ∀ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
    ∃ R₁, IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)

/-- A map of the disc to a metric space has a neighbourhood of its graph with values near it. -/
theorem exists_graph_tube {X : Type*} [MetricSpace X] (u : C(closedBall (0 : ℂ) 1, X)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ O : Set (ℂ × X), IsOpen O ∧ (∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), u z) ∈ O) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (x : X), ((z : ℂ), x) ∈ O → dist x (u z) < δ := by
  have h : IsOpen {p : closedBall (0 : ℂ) 1 × X | dist p.2 (u p.1) < δ} :=
    isOpen_lt (continuous_snd.dist (u.continuous.comp continuous_fst)) continuous_const
  obtain ⟨O, hO, he⟩ := (Topology.IsInducing.subtypeVal.prodMap
    Topology.IsInducing.id).isOpen_iff.1 h
  exact ⟨O, hO, fun z => (he ▸ show dist (u z) (u z) < δ by rwa [dist_self] :
    (z, u z) ∈ Prod.map Subtype.val id ⁻¹' O), fun z x hx =>
      (he ▸ hx : (z, x) ∈ {p : closedBall (0 : ℂ) 1 × X | dist p.2 (u p.1) < δ})⟩

/-- Sections of two chart families are together a section of the product. -/
theorem isTriangleSection_productChart {a b : ℕ} {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {F : OpenPartialHomeomorph (X × Y) Z}
    {ΦA : (ℝ × ℝ) × (Fin a → ℂ) → X} {ΦB : (ℝ × ℝ) × (Fin b → ℂ) → Y} {ρ : ℝ} (hρ : 0 < ρ)
    {u₁ : C(closedBall (0 : ℂ) 1, X)} {u₂ : C(closedBall (0 : ℂ) 1, Y)}
    {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : ∀ z, u z = F (u₁ z, u₂ z)) {f : ℝ × ℝ → Fin (a + b) → ℂ}
    (h₁ : IsTriangleSection ΦA ρ (fun q => leftVec (f q)) u₁)
    (h₂ : IsTriangleSection ΦB ρ (fun q => rightVec (f q)) u₂) :
    IsTriangleSection (productChart F ΦA ΦB) ρ f u := by
  obtain ⟨⟨s₁, hs₁, hle₁⟩, hv₁⟩ := h₁
  obtain ⟨⟨s₂, hs₂, hle₂⟩, hv₂⟩ := h₂
  refine ⟨⟨max (max s₁ s₂) 0, max_lt (max_lt hs₁ hs₂) hρ, fun q hq => norm_le_of_parts'
    (le_max_right _ _) ((hle₁ q hq).trans ((le_max_left _ _).trans (le_max_left _ _)))
    ((hle₂ q hq).trans ((le_max_right _ _).trans (le_max_left _ _)))⟩, fun q hq => ?_⟩
  have e : stripForm u q = F (stripForm u₁ q, stripForm u₂ q) := by
    simp only [stripForm, diskExtension]
    split_ifs <;> exact hu _
  rw [e, hv₁ q hq, hv₂ q hq]
  rfl

variable {a b : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin a → ℂ) X] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (Fin b → ℂ) Y] {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin (a + b) → ℂ) Z] [IsManifold 𝓘(ℝ, Fin (a + b) → ℂ) ∞ Z]
  {F : OpenPartialHomeomorph (X × Y) Z} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y] (hp : 2 < p)
  (hp' : p ≠ ⊤)
  (hF : ContMDiffOn ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) ∞ F F.source)
  (hF' : ContMDiffOn 𝓘(ℝ, Fin (a + b) → ℂ) ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) ∞ F.symm
    F.target)
  {TαA TβA TγA : Set X} {TαB TβB TγB : Set Y} {Tα Tβ Tγ : Set Z}
  (hα : ∀ q ∈ F.source, F q ∈ Tα ↔ q.1 ∈ TαA ∧ q.2 ∈ TαB)
  (hβ : ∀ q ∈ F.source, F q ∈ Tβ ↔ q.1 ∈ TβA ∧ q.2 ∈ TβB)
  (hγ : ∀ q ∈ F.source, F q ∈ Tγ ↔ q.1 ∈ TγA ∧ q.2 ∈ TγB)
  {x y v : X} {x' y' v' : Y} {J₁ : EndomorphismFamily 𝓘(ℝ, Fin a → ℂ) X}
  {J₂ : EndomorphismFamily 𝓘(ℝ, Fin b → ℂ) Y} {u₁ : C(closedBall (0 : ℂ) 1, X)}
  {u₂ : C(closedBall (0 : ℂ) 1, Y)} (h₁ : IsRegularTriangle p J₁ TαA TβA TγA x y v u₁)
  (h₂ : IsRegularTriangle p J₂ TαB TβB TγB x' y' v' u₂) {O : Set (ℂ × X × Y)} (hO : IsOpen O)
  (huO : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), u₁ z, u₂ z) ∈ O) (hOF : ∀ q ∈ O, q.2 ∈ F.source)
include hp hp' hF hF' hα hβ hγ h₁ h₂ hO huO hOF

/-- **Chart families along a product of regular triangles** with values in a neighbourhood of the
two graphs, and their product. -/
theorem exists_productTriangleCharts :
    ∃ ρ ΦA ΨA VA WA RA ΦB ΨB VB WB RB Ψ V W R, IsTriangleChart TαA TβA TγA x y v ΦA ΨA VA WA ρ RA ∧
      IsTriangleChart TαB TβB TγB x' y' v' ΦB ΨB VB WB ρ RB ∧
      IsTriangleChart Tα Tβ Tγ (F (x, x')) (F (y, y')) (F (v, v')) (productChart F ΦA ΦB) Ψ V W ρ
        R ∧
      (∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin a → ℂ) ρ, ∀ w' ∈ ball (0 : Fin b → ℂ) ρ,
        (trianglePoint q, ΦA (q, w), ΦB (q, w')) ∈ O) ∧
      (∃ ξ₁ : PuncturedSections a isSpaced_zero p, IsTriangleSection ΦA ρ (rep ξ₁) u₁ ∧
        IsRegularZero (triangleLead ΦA fun _ : EuclideanSpace ℝ (Fin 0) => J₁)
          (triangleZero ΦA fun _ : EuclideanSpace ℝ (Fin 0) => J₁) (0, ξ₁)) ∧
      ∃ ξ₂ : PuncturedSections b isSpaced_zero p, IsTriangleSection ΦB ρ (rep ξ₂) u₂ ∧
        IsRegularZero (triangleLead ΦB fun _ : EuclideanSpace ℝ (Fin 0) => J₂)
          (triangleZero ΦB fun _ : EuclideanSpace ℝ (Fin 0) => J₂) (0, ξ₂) := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨Φ₁, Ψ₁, V₁, W₁, ρ₁, R₁, hΦ₁, η₁, hη₁, hz₁⟩ := h₁
  obtain ⟨Φ₂, Ψ₂, V₂, W₂, ρ₂, R₂, hΦ₂, η₂, hη₂, hz₂⟩ := h₂
  obtain ⟨δ, hδ, htube⟩ := exists_graph_margin' (u₁.prodMk u₂) hO huO
  have hstrip : ∀ q, stripForm (u₁.prodMk u₂) q = (stripForm u₁ q, stripForm u₂ q) := fun q => by
    simp only [stripForm, diskExtension]
    split_ifs <;> rfl
  obtain ⟨O₁, hO₁, huO₁, hd₁⟩ := exists_graph_tube u₁ hδ
  obtain ⟨O₂, hO₂, huO₂, hd₂⟩ := exists_graph_tube u₂ hδ
  obtain ⟨r₁, hr₁, hA⟩ := exists_recentred_triangleChart hΦ₁ hp hp' hη₁ isOpen_univ
    (fun _ => mem_univ _) hO₁ huO₁
  obtain ⟨r₂, hr₂, hB⟩ := exists_recentred_triangleChart hΦ₂ hp hp' hη₂ isOpen_univ
    (fun _ => mem_univ _) hO₂ huO₂
  have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  obtain ⟨ΦA, ΨA, VA, WA, RA, hA, -, hAO, ξ₁, hξ₁, hzA⟩ := hA _ ⟨hr, min_le_left _ _⟩
  obtain ⟨ΦB, ΨB, VB, WB, RB, hB, -, hBO, ξ₂, hξ₂, hzB⟩ := hB _ ⟨hr, min_le_right _ _⟩
  have hmem : ∀ q ∈ triangleStrip, ∀ w ∈ ball (0 : Fin a → ℂ) (min r₁ r₂),
      ∀ w' ∈ ball (0 : Fin b → ℂ) (min r₁ r₂), (trianglePoint q, ΦA (q, w), ΦB (q, w')) ∈ O :=
    fun q hq w hw w' hw' => by
      refine htube q hq _ ?_
      have hz := (trianglePoint_mem hq).1
      have e₁ : stripForm u₁ q = u₁ ⟨_, hz⟩ := StripDisc.diskExtension_apply hz
      have e₂ : stripForm u₂ q = u₂ ⟨_, hz⟩ := StripDisc.diskExtension_apply hz
      rw [hstrip, Prod.dist_eq, e₁, e₂]
      exact max_lt (hd₁ ⟨_, hz⟩ _ (hAO q hq w hw)) (hd₂ ⟨_, hz⟩ _ (hBO q hq w' hw'))
  obtain ⟨Ψ, V, W, R, hC⟩ := exists_productTriangleChart hF hF' hα hβ hγ hA hB
    fun q hq w hw w' hw' => hOF _ (hmem q hq w hw w' hw')
  exact ⟨_, ΦA, ΨA, VA, WA, RA, ΦB, ΨB, VB, WB, RB, Ψ, V, W, R, hA, hB, hC, hmem,
    ⟨ξ₁, hξ₁, hzA J₁ hz₁⟩, ξ₂, hξ₂, hzB J₂ hz₂⟩

/-- **A product of regular triangles is regular.** -/
theorem isRegularTriangle_prod {J : EndomorphismFamily 𝓘(ℝ, Fin (a + b) → ℂ) Z}
    (hc₁ : HasFamilyCoefficients J₁ TαA TβA TγA x y v)
    (hc₂ : HasFamilyCoefficients J₂ TαB TβB TγB x' y' v')
    (hc : HasFamilyCoefficients J Tα Tβ Tγ (F (x, x')) (F (y, y')) (F (v, v')))
    (hJ : ∀ z ∈ puncturedTriangle, ∀ q, (z, q) ∈ O → ∀ (α : Fin a → ℂ) (τ : Fin b → ℂ),
      J z (F q) (mfderiv ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) F q
          ((α, τ) : (Fin a → ℂ) × (Fin b → ℂ))) =
        mfderiv ((𝓘(ℝ, Fin a → ℂ)).prod 𝓘(ℝ, Fin b → ℂ)) 𝓘(ℝ, Fin (a + b) → ℂ) F q
          ((J₁ z q.1 α, J₂ z q.2 τ) : (Fin a → ℂ) × (Fin b → ℂ)))
    {u : C(closedBall (0 : ℂ) 1, Z)} (hu : ∀ z, u z = F (u₁ z, u₂ z)) :
    IsRegularTriangle p J Tα Tβ Tγ (F (x, x')) (F (y, y')) (F (v, v')) u := by
  obtain ⟨ρ, ΦA, ΨA, VA, WA, RA, ΦB, ΨB, VB, WB, RB, Ψ, V, W, R, hA, hB, hC, hmem, ⟨ξ₁, hξ₁, hzA₀,
    hsA⟩, ξ₂, hξ₂, hzB₀, hsB⟩ :=
    exists_productTriangleCharts hp hp' hF hF' hα hβ hγ h₁ h₂ hO huO hOF
  have hr := hA.radius_pos
  obtain ⟨_, habA⟩ := hc₁ _ _ _ _ _ _ hA
  obtain ⟨_, habB⟩ := hc₂ _ _ _ _ _ _ hB
  obtain ⟨_, hab⟩ := hc _ _ _ _ _ _ hC
  obtain ⟨T₁, T₂, hT₁, hT₂, hT⟩ := exists_productSections (p := p) a b isSpaced_zero
  obtain ⟨ξ, rfl, rfl⟩ := hT ξ₁ ξ₂
  -- the coefficients of the parts
  have hform : ∀ q ∈ puncturedStrip ({0} : Finset ℝ), ∀ w ∈ ball (0 : Fin (a + b) → ℂ) ρ,
      ∀ c ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))),
      ((∀ τ, (triangleLead ΦA fun _ : EuclideanSpace ℝ (Fin 0) => J₁) q (c, leftCLM a b w)
            (leftCLM a b τ) = leftCLM a b ((triangleLead (productChart F ΦA ΦB)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) q (c, w) τ)) ∧
          (triangleZero ΦA fun _ : EuclideanSpace ℝ (Fin 0) => J₁) q (c, leftCLM a b w) =
            leftCLM a b ((triangleZero (productChart F ΦA ΦB)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) q (c, w))) ∧
        (∀ τ, (triangleLead ΦB fun _ : EuclideanSpace ℝ (Fin 0) => J₂) q (c, rightCLM a b w)
            (rightCLM a b τ) = rightCLM a b ((triangleLead (productChart F ΦA ΦB)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) q (c, w) τ)) ∧
          (triangleZero ΦB fun _ : EuclideanSpace ℝ (Fin 0) => J₂) q (c, rightCLM a b w) =
            rightCLM a b ((triangleZero (productChart F ΦA ΦB)
              fun _ : EuclideanSpace ℝ (Fin 0) => J) q (c, w)) := fun q hq w hw c _ => by
    rw [puncturedStrip_zero] at hq
    obtain ⟨hl, hw'⟩ := parts_mem_ball hr hw
    have hVA := hA.subset_source (mk_mem_prod hq hl)
    have hVB := hB.subset_source (mk_mem_prod hq hw')
    have hO := hmem q hq _ hl _ hw'
    obtain ⟨e₁, e₂, e₃⟩ := productChart_coefficients hF hF'
      (hA.contMDiffOn.contMDiffAt (hA.isOpen_source.mem_nhds hVA))
      (hB.contMDiffOn.contMDiffAt (hB.isOpen_source.mem_nhds hVB)) (hOF _ hO)
      (hA.isInvertible _ hVA) (hB.isInvertible _ hVB)
      (hC.isInvertible _ (hC.subset_source (mk_mem_prod hq hw)))
      (J := fun _ => J (trianglePoint q)) (KA := fun _ => J₁ (trianglePoint q))
      (K := J₂ (trianglePoint q) (ΦB (q, rightVec w))) (hJ _ (trianglePoint_mem hq) _ hO)
    exact ⟨⟨fun τ => (e₁ τ).1.symm, e₂.symm⟩, fun τ => (e₁ τ).2.symm, e₃.symm⟩
  have hsec : IsTriangleSection (productChart F ΦA ΦB) ρ (rep ξ) u :=
    isTriangleSection_productChart hr hu ((funext (hT₁ ξ).2 : rep (T₁ ξ) = _) ▸ hξ₁)
      ((funext (hT₂ ξ).2 : rep (T₂ ξ) = _) ▸ hξ₂)
  have hz : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ puncturedDomain univ ρ :=
    mem_puncturedDomain_of_isTriangleSection hr (mem_univ _) hsec
  have hn₁ : ∀ v : Fin (a + b) → ℂ, ‖leftCLM a b v‖ ≤ ‖v‖ := norm_leftVec_le'
  have hn₂ : ∀ v : Fin (a + b) → ℂ, ‖rightCLM a b v‖ ≤ ‖v‖ := norm_rightVec_le'
  have hf₁ := fun q hq w hw c hc => (hform q hq w hw c hc).1
  have hf₂ := fun q hq w hw c hc => (hform q hq w hw c hc).2
  refine ⟨_, Ψ, V, W, ρ, R, hC, ξ, hsec, Lp_eq_zero_of_parts' _
    ((compLp_puncturedMap hp hp' hab habA hT₁ hn₁ le_rfl hf₁ hz).2.trans hzA₀)
    ((compLp_puncturedMap hp hp' hab habB hT₂ hn₂ le_rfl hf₂ hz).2.trans hzB₀), fun f => ?_⟩
  obtain ⟨ζ₁, e₁⟩ := hsA ((leftCLM a b).compLpL p (puncturedMeasure {0}) f)
  obtain ⟨ζ₂, e₂⟩ := hsB ((rightCLM a b).compLpL p (puncturedMeasure {0}) f)
  obtain ⟨ζ, rfl, rfl⟩ := hT ζ₁ ζ₂
  refine ⟨ζ, sub_eq_zero.1 (Lp_eq_zero_of_parts' _ ?_ ?_)⟩
  · rw [map_sub, compLp_fderiv_puncturedMap hp hp' hab habA hT₁ hn₁ le_rfl hf₁ hz ζ, e₁, sub_self]
  · rw [map_sub, compLp_fderiv_puncturedMap hp hp' hab habB hT₂ hn₂ le_rfl hf₂ hz ζ, e₂, sub_self]

end FurtherProofs.NeckTriangles

end
