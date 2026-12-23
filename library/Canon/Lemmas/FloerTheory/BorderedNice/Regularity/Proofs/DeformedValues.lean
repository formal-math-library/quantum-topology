/-
The values over a cell of deformed pairs.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.CentredRegular
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Proofs.DiscEstimate

/-!
# The values of a deformed pair over a cell

If a deformed pair on any source has the tautological map of a curve whose domain is a cell, the
deformed projection is over the open disc the map of the cell composed with the values, every
point of the disc is a value, and the other values inside are common points of the generators.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_discMap_deform`: the values of a deformed pair.
* `FloerTheory.BorderedNice.Cell.eq_of_mem_disc_or_common`: a common point is apart from the disc.
* `FloerTheory.BorderedNice.tendsto_of_value_eq`: preimages tend to the only preimage of the limit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer BorderedFloer BorderedFloer.Strips FloerAnalysis StripCover

noncomputable section

namespace FloerTheory.BorderedNice

/-- **Preimages follow**: where a continuous family takes values that tend to one with only one
preimage at the limit of the parameters, the preimages tend to that point. -/
theorem tendsto_of_value_eq {T Y X S : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace S] [T2Space S] {U : Y × X → S} {y₀ : Y} {r₀ : X} {a : S}
    (hU : ∀ r, ContinuousAt U (y₀, r)) (huniq : ∀ r, U (y₀, r) = a → r = r₀) {l : Filter T}
    {y : T → Y} {A : T → S} {R : T → X} (hy : Tendsto y l (𝓝 y₀)) (hA : Tendsto A l (𝓝 a))
    (he : ∀ᶠ t in l, U (y t, R t) = A t) : Tendsto R l (𝓝 r₀) := by
  refine tendsto_nhds.2 fun O hO hr₀ => ?_
  have hev : ∀ᶠ q : Y × S in 𝓝 (y₀, a), ∀ r ∈ Oᶜ, U (q.1, r) ≠ q.2 := by
    refine hO.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun r hr => ?_
    have hne : U (y₀, r) ≠ a := fun h => hr (huniq r h ▸ hr₀)
    have h1 : ContinuousAt (fun z : (Y × S) × X => (U (z.1.1, z.2), z.1.2)) ((y₀, a), r) :=
      ((hU r).comp₂ (continuous_fst.comp continuous_fst).continuousAt continuousAt_snd).prodMk
        (continuous_snd.comp continuous_fst).continuousAt
    exact h1.eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  filter_upwards [(hy.prodMk_nhds hA).eventually hev, he] with t h1 h2
  by_contra h
  exact h1 _ h h2

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}

/-- A point of the open strip goes inside the disc. -/
theorem norm_toDisc_lt_one {c : ℂ} (hc : c.re ∈ Ioo (0 : ℝ) 1) : ‖toDisc c‖ < 1 := by
  have h := HeegaardFloer.norm_stripMap_lt hc.1 hc.2
  rwa [← neg_I_mul_toDisc, norm_neg, norm_mul, Complex.norm_I, one_mul] at h

/-- Near a common point of the generators every point that is in the open disc or common is that
point. -/
theorem Cell.eq_of_mem_disc_or_common (C : Cell H x y ρs n) {a : H.Surface}
    (ha : a ∈ x.1 ∩ y.1) :
    ∀ᶠ b in 𝓝 a, b ∈ C.param '' ball 0 1 ∪ x.1 ∩ y.1 → b = a := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have h1 : (C.param '' closedBall 0 1)ᶜ ∈ 𝓝 a :=
    ((isCompact_closedBall 0 1).image_of_continuousOn C.continuousOn).isClosed.isOpen_compl.mem_nhds
      (C.common a ha)
  have h2 : ((x.1 ∩ y.1) \ {a})ᶜ ∈ 𝓝 a :=
    ((((CurvePunctures.finite_generator x).inter_of_left _).sdiff).isClosed.isOpen_compl).mem_nhds
      fun h => h.2 rfl
  filter_upwards [h1, h2] with b hb1 hb2 hb
  rcases hb with hb | hb
  · exact absurd (image_mono ball_subset_closedBall hb) hb1
  · exact by_contra fun hne => hb2 ⟨hb, hne⟩

variable (C : Cell H x y ρs n) {X : Type} [TopologicalSpace X]
  [cs : ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X] {v : X → ℂ} {ι κ : Type}
  [Fintype κ] {Pm Pp : Set X}

/-- **The values of a deformed pair** with the tautological map of a curve whose domain is a
cell. -/
theorem Cell.exists_discMap_deform (D : DeformationData v ι κ) (hPm : Pm.ncard = H.genus)
    {b : D.Parameter} (hb : let g := D.deform b
      ∃ C' : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C' (cy := cs) g ∧ @IsStripMap X _ C' g Pm Pp)
    {u : X → H.Surface} (hu : Continuous u) {J : H.StructureFamily} {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u (D.deform b) w) (hmem : w ∈ tautMaps H J x y n ρs) :
    H.puncture ∉ C.param '' ball 0 1 ∧ ∃ f, C.IsDiscMap J f ∧
      (∀ r, u r ∈ C.param '' ball 0 1 → r ∉ Pm ∪ Pp ∧ D.deform b r = f (u r)) ∧
      (∀ a ∈ C.param '' ball 0 1, ∃ r, u r = a) ∧
      ∀ r ∉ Pm ∪ Pp, (D.deform b r).re ∈ Ioo (0 : ℝ) 1 →
        u r ∈ C.param '' ball 0 1 ∪ x.1 ∩ y.1 := by
  obtain ⟨X', _, _, Pm', Pp', E', u', v', h, hn, hw'⟩ := hmem
  have := h.source.1
  have := h.source.2
  obtain ⟨f, hfd, hf⟩ := C.exists_isDiscMap h hn hJ
  have hvals : ∀ {ζ : ℂ}, ‖ζ‖ ≤ 1 → ∀ a, a ∈ SymmetricProductSpace.points (fibreValues H w ζ) ↔
      ∃ q, completion (D.deform b) Pm Pp q = ζ ∧ u q = a :=
    fun hζ a => D.mem_fibreValues_deform hPm hb hu hw hζ a
  have hstrip : ∀ r ∉ Pm ∪ Pp, (D.deform b r).re ∈ Icc (0 : ℝ) 1 :=
    hb.elim fun C' h => @IsStripMap.strip X _ C' _ _ _ h.2
  have htop : ∀ r ∈ Pp, completion (D.deform b) Pm Pp r = -1 :=
    hb.elim fun C' h r => @IsStripMap.completion_of_mem_top X _ C' _ _ _ h.2 r
  refine ⟨C.puncture_notMem_disc h hn hJ, f, hfd, fun r hr => ?_, fun a ha => ?_,
    fun r hr hre => ?_⟩
  · have hre : (f (u r)).re ∈ Ioo (0 : ℝ) 1 := hfd.re_mem _ hr
    have hle : ‖completion (D.deform b) Pm Pp r‖ ≤ 1 := by
      by_cases hP : r ∈ Pm ∪ Pp
      · rcases hP with hP | hP
        · rw [IsStripMap.completion_of_mem_bot hP, norm_one]
        · rw [htop r hP, norm_neg, norm_one]
      · rw [IsStripMap.completion_of_notMem hP]
        exact norm_toDisc_le (hstrip r hP)
    have hc := C.toDisc_eq_of_mem_fibreValues h hn hJ hf hw' hr hle
      ((hvals hle _).2 ⟨r, rfl, rfl⟩)
    have hne := toDisc_ne (Ioo_subset_Icc_self hre)
    have hP : r ∉ Pm ∪ Pp := by
      rintro (hP | hP)
      · rw [IsStripMap.completion_of_mem_bot hP] at hc
        exact hne.1 hc.symm
      · rw [htop r hP] at hc
        exact hne.2 hc.symm
    rw [IsStripMap.completion_of_notMem hP] at hc
    exact ⟨hP, toDisc_inj (hstrip r hP) (Ioo_subset_Icc_self hre) hc⟩
  · obtain ⟨hle, hmem⟩ := C.mem_fibreValues_toDisc h hn hJ hf hw' ha
    obtain ⟨r, -, hr⟩ := (hvals hle a).1 hmem
    exact ⟨r, hr⟩
  · have hlt := norm_toDisc_lt_one hre
    exact C.mem_disc_or_common h hn hJ hw' hlt
      ((hvals hlt.le _).2 ⟨r, IsStripMap.completion_of_notMem hr, rfl⟩)

end FloerTheory.BorderedNice
