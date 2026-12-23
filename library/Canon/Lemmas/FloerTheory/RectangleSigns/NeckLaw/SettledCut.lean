/-
The cuts of a rigid section for a settled family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.TriangleCut
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.SegmentSign
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledRep
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedFamily
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotatedTriangle

/-!
# Cuts for settled families

For a settled family whose rotation is tamed the sign of the empty border at a representative is,
up to one sign fixed at the ends, that of the rotated representative, where the signs of the tamed
families are transported.  So along a segment of rigid good sections it is constant, and a rigid
section has as near as wished good ones that vanish late and have its sign.

## Main results

* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.rotated_noBorder`: the rotated representative.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.exists_sign_near`: the sign near a rigid
  section.
* `FloerTheory.RectangleSigns.IsSettledTriangleFamily.exists_cut`: **the cuts**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (PuncturedSections rep)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip frameStructure IsOverTriangle triangleOperator
  triangleSections triangleTargets triangleForms IsContinuousTriangleFamily)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} [Fact ((1 : ℝ≥0∞) ≤ 4)]
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}

section Rotated

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

/-- **The rotated representative** of one framed by the empty border lies over the rotated class
and is framed by the empty border, with the sign times that of two rotations at the ends. -/
theorem IsSettledTriangleFamily.rotated_noBorder (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hKK' : IsRotatedFamily K K') (hK' : IsTamedTriangleFamily Tγ Tα Tβ K')
    (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
    (ht : IsTriangleSignSystem s sgn) (hr : IsOverTriangle r K ψ) {σ : ℤ}
    (hσ : IsRotatedTriangleSign sgn (-(F.ac.angle v)) (F.ab.angle x) (-(F.bc.angle y)) σ)
    (hb : (noBorder d).IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    IsOverTriangle (rotatedRep r K) K' (rotateClass ψ) ∧
      (noBorder d).IsFraming (triangleOperator (rotatedRep r K) K') (triangleSections d)
        (triangleTargets d) (triangleForms d) ∧
      triangleOrientationSign sgn (rotatedTriple F) v x y K' (rotatedRep r K) (noBorder d) =
        σ * triangleOrientationSign sgn F x y v K r (noBorder d) := by
  have hA := hK.hasStructureEnds hr
  have hr' : IsOverTriangle (rotatedRep r K) K' (rotateClass ψ) := by
    obtain ⟨⟨u, hu, rfl, hmap⟩, -⟩ := id hr
    exact isOverTriangle_rotatedRep hr hKK' hA.contDiffOn hA.sq hA.endLimit hA.corner
      (rotateTriangle u) hu.rotate fun p hp => by
        rw [hmap _ (mapsTo_cornerCoord hp), stripPoint_cornerCoord hp]
        refine diskExtension_rotateTriangle u ?_
        rw [Orientation.stripPoint_eq_stripMap]
        exact (FloerAnalysis.trianglePoint_mem hp).1
  have hSc := hK.isTriangleFredholmFamily_scaling hF hr
  have hb' : ((noBorder d).transport (structureTarget (frameStructure r K))
      (rotateChange d).back).IsFraming (triangleOperator (rotatedRep r K) K') (triangleSections d)
        (triangleTargets d) (triangleForms d) := by
    obtain ⟨f, hf⟩ := hSc.exists_framing (left_mem_Icc.2 zero_le_one)
    obtain ⟨τ, hτ⟩ := hSc.exists_transportSign f (noBorder d)
    obtain ⟨-, h₁, -⟩ := transportSign_rotationHomotopy_left hK' hKK' hr hr' hF hSc hf hb hτ
    rwa [triangleOperator_rotationHomotopy_one hK' hKK' hr' 0] at h₁
  have e : (noBorder d).transport (structureTarget (frameStructure r K)) (rotateChange d).back =
      noBorder d := eq_noBorder rfl rfl
  obtain ⟨gx, gy, gv⟩ := isGeneric_corners (F := F) hr 0
  rw [shiftEnd_zero] at gv
  have h := triangleOrientationSign_rotatedRep ht hF hK' hKK' hSc hr hr'
    (fun k S f hS hf => hσ.rotateSign_shift hs hins ht gx gy gv k hS hf) hb
  rw [e] at hb' h
  exact ⟨hr', hb', h⟩

/-- **The sign along a path.**  Along a continuous path of representatives framed by the empty
border the sign is constant. -/
theorem IsSettledTriangleFamily.sign_noBorder_path (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
    (hKK' : IsRotatedFamily K K') (hK' : IsTamedTriangleFamily Tγ Tα Tβ K')
    (hF : F.ExtendsLocally) (hs : IsSignSystem s) (hins : IsNormalised s)
    (ht : IsTriangleSignSystem s sgn) {r : ℝ → StripRep d X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
    (hc : IsContinuousTriangleFamily r (fun _ => K) x y v)
    (hA : ContinuousOn (fun a : ℝ × ℝ × ℝ => frameStructure (r a.1) K a.2)
      (Icc 0 1 ×ˢ triangleStrip))
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, (noBorder d).IsFraming (triangleOperator (r τ) K)
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    triangleOrientationSign sgn F x y v K (r 1) (noBorder d) =
      triangleOrientationSign sgn F x y v K (r 0) (noBorder d) := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hx, hy, hv⟩ := mem_inter_of_isOverTriangle (hr 0 m0)
  obtain ⟨gx, gy, gv⟩ := isGeneric_corners (F := F) (hr 0 m0) 0
  rw [shiftEnd_zero] at gv
  obtain ⟨σ, hσ1, hσ⟩ :=
    exists_isRotatedTriangleSign ht.isModelSign (isGeneric_neg gv) gx (isGeneric_neg gy)
  have key := fun τ hτ => hK.rotated_noBorder hKK' hK' hF hs hins ht (hr τ hτ) hσ (hb τ hτ)
  have hc' := isContinuousTriangleFamily_rotatedRep hc hKK' hA fun τ hτ p hp =>
    hK.frameStructure_mul_self (hr τ hτ) hp
  obtain ⟨o, ho⟩ := exists_triangleDeterminantOrientation (rotatedTriple_extendsLocally hF)
    ht.isModelSign
  obtain ⟨L, hLc, hL⟩ := (FarFloer.Signs.isTriangleFredholmFamily_scaled
    (r := fun τ => rotatedRep (r τ) K) (K := fun _ => K') (fun τ hτ => ⟨hK', (key τ hτ).1⟩)
    (fun x₀ => (hK'.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn
      fun a ha => ha.2) hc' (rotatedTriple_extendsLocally hF)).comp
    (γ := fun τ : ℝ => (τ, (1 : ℝ))) (continuousOn_id.prodMk continuousOn_const)
    fun τ hτ => ⟨hτ, m1⟩
  have h := sign_eq_of_framing_path o (x := ⟨v, hv.2, hv.1⟩) (y := ⟨x, hx⟩)
    (v := ⟨y, hy.2, hy.1⟩) two_lt_four four_ne_top hK' (fun τ hτ => (key τ hτ).1) hc'
    (fun τ hτ => by
      rw [← hK'.triangleOperator_scaled_one (key τ hτ).1]
      exact (hL τ hτ).1)
    (fun τ hτ => (hL τ hτ).2) hLc fun τ hτ => (key τ hτ).2.1
  rw [ho, ho, (key 1 m1).2.2, (key 0 m0).2.2] at h
  exact mul_left_cancel₀ (by rcases hσ1 with rfl | rfl <;> norm_num) h

end Rotated

variable {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {F : FramedTriple (d := d) Tα Tβ Tγ} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {W : Set ((ℝ × ℝ) × X)} {ρ R R' r : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : PuncturedSections d isSpaced_zero p}
  (hK : IsSettledTriangleFamily Tα Tβ Tγ K) (hKK' : IsRotatedFamily K K')
  (hK' : IsTamedTriangleFamily Tγ Tα Tβ K') (hF : F.ExtendsLocally) (hs : IsSignSystem s)
  (hins : IsNormalised s) (ht : IsTriangleSignSystem s sgn) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hab : Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
    (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
  (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hv : v ∈ Tα ∩ Tγ)
  {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
  {ξ₀ : ℝ × ℝ → Fin d → ℂ} (hu₀ : IsTriangleSection Φ ρ ξ₀ u)
  (hf : rep ξ ∈ triangleSections d) (hr : r < ρ) (hξ : ∀ q, ‖rep ξ q‖ ≤ r)
  (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ))
include hK hKK' hK' hF hs hins ht hp hp' hc hab hx hy hv hu hu₀ hf hr hξ hb

/-- **One sign near a rigid section.**  At the good sections of at most the same size near it the
empty border frames and has the same sign. -/
theorem IsSettledTriangleFamily.exists_sign_near :
    ∃ δ > 0, ∀ η : PuncturedSections d isSpaced_zero p,
      rep η ∈ triangleSections d → (∀ q, ‖rep η q‖ ≤ r) → ‖η - ξ‖ ≤ δ →
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (rep η)) K)
          (triangleSections d) (triangleTargets d) (triangleForms d) ∧
        triangleOrientationSign sgn F x y v K (triangleRep Φ K (rep η)) (noBorder d) =
          triangleOrientationSign sgn F x y v K (triangleRep Φ K (rep ξ)) (noBorder d) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  let L := fderiv ℝ (triangleEquation (p := p) Φ K)
  have hd : ∀ η : PuncturedSections d isSpaced_zero p, (∀ q, ‖rep η q‖ ≤ r) →
      ContinuousAt L η := fun η h => by
    have hd := (Punctured.contDiffOn_puncturedMap (hC := isSpaced_zero) hp hp' hab).contDiffAt
      ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
        (show ((0 : EuclideanSpace ℝ (Fin 0)), η) ∈ Punctured.puncturedDomain univ ρ from
          ⟨mem_univ _, r, hr, h⟩))
    exact (hd.comp η (contDiff_prodMk_right _).contDiffAt).continuousAt_fderiv (by simp)
  let e := ContinuousLinearEquiv.ofBijective (L ξ) (LinearMap.ker_eq_bot.2 hb.1)
    (LinearMap.range_eq_top.2 hb.2)
  have hopen : ∀ᶠ A : PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) in 𝓝 (L ξ), Function.Bijective A := by
    have h := ContinuousLinearEquiv.nhds e
    rw [show (e : _ →L[ℝ] _) = L ξ from ContinuousLinearMap.ext fun _ => rfl] at h
    filter_upwards [h] with A hA
    obtain ⟨g, rfl⟩ := hA
    exact g.bijective
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hd ξ hξ).eventually hopen)
  refine ⟨δ / 2, half_pos hδ, fun η hη hηr hηδ => ?_⟩
  have hmem : η ∈ ball ξ δ := mem_ball_iff_norm.2 (by linarith)
  let g : ℝ → ℝ × ℝ → Fin d → ℂ := fun τ q => (1 - τ) • rep ξ q + τ • rep η q
  have hseg : ∀ τ : ℝ, rep ((1 - τ) • ξ + τ • η) = g τ := fun τ => by
    funext q
    simp [g]
  have hg := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) =>
    segment_mem_triangleSections hf hη (fun q _ => hξ q) (fun q _ => hηr q) hτ
  have hover := fun f (hf' : f ∈ triangleSections d)
      (h : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ ≤ r) =>
    hK.isOverTriangle_of_section hp hp' hc hab hx hy hv hu hu₀ hf' hr h
  have hfr : ∀ τ ∈ Icc (0 : ℝ) 1, (noBorder d).IsFraming (triangleOperator
      (triangleRep Φ K (g τ)) K) (triangleSections d) (triangleTargets d) (triangleForms d) :=
    fun τ hτ => by
      rw [← hseg]
      refine (hK.isFraming_noBorder hp hp' hc hab hx hy hv hu hu₀ hF
        (by rw [hseg]; exact (hg τ hτ).1) ⟨r, hr, fun q => ?_⟩
        (hball _ (convex_ball ξ δ (mem_ball_self hδ) hmem (sub_nonneg.2 hτ.2) hτ.1
          (sub_add_cancel 1 τ)))).1
      rw [hseg]
      exact mem_closedBall_zero_iff.1 ((convex_closedBall (0 : Fin d → ℂ) r)
        (mem_closedBall_zero_iff.2 (hξ q)) (mem_closedBall_zero_iff.2 (hηr q))
        (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ))
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hξ 0)
  obtain ⟨hends, a, ha⟩ := hK.exists_endLimit_frameStructure
    (hover 0 (triangleSectionSubmodule d).zero_mem fun q _ => by simpa using hr0)
  obtain ⟨a₀, ha₀⟩ := hends (-1)
  obtain ⟨a₁, ha₁⟩ := hends 1
  have hcont := isContinuousTriangleFamily_segment hc hab
    (FarFloer.Signs.isContinuousTriangleFamily_const
      (hover 0 (triangleSectionSubmodule d).zero_mem fun q _ => by simpa using hr0)
      (hasUniformStructure_const_of_endLimit (e := id) ha₀)
      (hasUniformStructure_const_of_endLimit (e := id) ha₁)
      (hasUniformStructure_const_of_endLimit ha))
    hf hη hr0 hr (fun q _ => hξ q) (fun q _ => hηr q)
  have hA : ContinuousOn (fun a : ℝ × ℝ × ℝ => frameStructure (triangleRep Φ K (g a.1)) K a.2)
      (Icc 0 1 ×ˢ triangleStrip) := by
    simp only [frameStructure_triangleRep]
    refine hab.contDiffOn_lead.continuousOn.comp
      (f := fun a : ℝ × ℝ × ℝ => (a.2, ((0 : EuclideanSpace ℝ (Fin 0)), g a.1 a.2))) ?_
      fun a ha => ⟨puncturedStrip_zero ▸ ha.2, mem_univ _,
        mem_ball_zero_iff.2 (((hg a.1 ha.1).2 a.2 ha.2).trans_lt hr)⟩
    exact continuous_snd.continuousOn.prodMk (continuousOn_const.prodMk
      (((continuous_const.sub continuous_fst).continuousOn.smul
        (hf.1.2.1.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2)).add
        (continuous_fst.continuousOn.smul
          (hη.1.2.1.continuousOn.comp continuous_snd.continuousOn fun a ha => ha.2))))
  have h := hK.sign_noBorder_path hKK' hK' hF hs hins ht (r := fun τ => triangleRep Φ K (g τ))
    (fun τ hτ => hover _ (hg τ hτ).1 (hg τ hτ).2) hcont hA hfr
  refine ⟨?_, ?_⟩
  · simpa [g] using hfr 1 (right_mem_Icc.2 zero_le_one)
  · simpa [g] using h

/-- **The cuts of a rigid section.**  As near as wished are good sections that vanish deep at the
three ends, over the class, framed by the empty border with the sign of the section. -/
theorem IsSettledTriangleFamily.exists_cut {m : ℝ} (hm : 0 < m) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∃ η : PuncturedSections d isSpaced_zero p,
      rep η ∈ triangleSections d ∧ (∀ q, ‖rep η q‖ ≤ r) ∧
      (∀ q : ℝ × ℝ, N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N → rep η q = 0) ∧
      ‖η - ξ‖ ≤ m ∧
      IsOverTriangle (triangleRep Φ K (rep η)) K
        (Quot.mk _ ⟨u, hu⟩ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v) ∧
      (noBorder d).IsFraming (triangleOperator (triangleRep Φ K (rep η)) K) (triangleSections d)
        (triangleTargets d) (triangleForms d) ∧
      triangleOrientationSign sgn F x y v K (triangleRep Φ K (rep η)) (noBorder d) =
        triangleOrientationSign sgn F x y v K (triangleRep Φ K (rep ξ)) (noBorder d) := by
  obtain ⟨δ, hδ, hnear⟩ := hK.exists_sign_near hKK' hK' hF hs hins ht hp hp' hc hab hx hy hv hu hu₀
    hf hr hξ hb
  obtain ⟨N₀, hN₀⟩ := exists_triangleSection_vanishing (p := p) hp hp' ⟨rep ξ, hf⟩
    (fun q _ => hξ q) (lt_min hm hδ)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  obtain ⟨g, hgr, hg0, hgd⟩ := hN₀ (N - 1) (by linarith)
  have he : triangleSectionEmb (p := p) hp hp' ⟨rep ξ, hf⟩ = ξ :=
    eq_of_rep_eq hp hp' (rep_triangleSectionEmb hp hp' _)
  have hg := rep_triangleSectionEmb (p := p) hp hp' g
  rw [he] at hgd
  have hmem : rep (triangleSectionEmb (p := p) hp hp' g) ∈ triangleSections d := by
    rw [hg]
    exact g.2
  have hle : ∀ q, ‖rep (triangleSectionEmb (p := p) hp hp' g) q‖ ≤ r := fun q => by
    rw [hg]
    by_cases hq : q ∈ FloerAnalysis.triangleStrip
    · exact hgr q hq
    · rw [g.2.1.1 q hq, norm_zero]
      exact (norm_nonneg _).trans (hξ q)
  exact ⟨_, hmem, hle, fun q hq => by rw [hg]; exact hg0 q (by simpa using hq),
    hgd.trans (min_le_left _ _),
    hK.isOverTriangle_of_section hp hp' hc hab hx hy hv hu hu₀ hmem hr fun q _ => hle q,
    hnear _ hmem hle (hgd.trans (min_le_right _ _))⟩

end FloerTheory.RectangleSigns

end
