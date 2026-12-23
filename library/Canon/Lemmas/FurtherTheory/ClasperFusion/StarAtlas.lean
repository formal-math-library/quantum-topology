/-
Graph claspers from star charts that are given near the stars only.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceAtlas

/-!
# Star charts near the stars

Maps of `ℝ × ℂ` which are smooth, preserve orientation and embed the standard stars disjointly,
apart from the bands, on whose boxes they agree, give an atlas of star charts with the same values
on the stars: composed with a strong squeeze they map the chart domains close to the stars.

## Main results

* `FurtherTheory.ClasperFusion.exists_isAtlas_of_stars`: the atlas.
-/

open Set Filter Topology Clasper
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

variable {nl nd nn ne : ℕ} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}

/-- Two points of chart domains are **linked** if they lie in the boxes around the band of one edge,
seen from its two ends, and correspond under the symmetry of the band. -/
def Linked (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (p : ℝ × ℂ) (c' : Fin nl ⊕ Fin nd ⊕ Fin nn) (p' : ℝ × ℂ) :
    Prop :=
  ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ endConstituent x = c ∧ endConstituent y = c' ∧
    ∃ q ∈ stdOverlap, p = slotRot (endSlot x) q ∧
      p' = slotRot (endSlot y) (stdFlip false q)

theorem place_eq {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3}
    (h : endConstituent x = endConstituent y) (h' : endSlot x = endSlot y) : x = y := by
  rcases x with l | d | ⟨v, k⟩ <;> rcases y with l' | d' | ⟨v', k'⟩ <;>
    simp_all [endConstituent, endSlot]

/-- The other end of an edge is determined. -/
theorem other_end {x y y' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (h : x ≠ y) (h' : y' ≠ y)
    (e : (ends x).1 = (ends y).1) (e' : (ends y').1 = (ends y).1) : y' = x := by
  have h1 : (ends x).2 ≠ (ends y).2 := fun h2 => h (ends.injective (Prod.ext e h2))
  have h2 : (ends y').2 ≠ (ends y).2 := fun h2 => h' (ends.injective (Prod.ext e' h2))
  refine ends.injective (Prod.ext (e'.trans e.symm) ?_)
  revert h1 h2
  cases (ends x).2 <;> cases (ends y).2 <;> cases (ends y').2 <;> simp

theorem Linked.symm {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ}
    (h : Linked ends c p c' p') : Linked ends c' p' c p := by
  obtain ⟨x, y, hxy, he, hx, hy, q, hq, rfl, rfl⟩ := h
  exact ⟨y, x, hxy.symm, he.symm, hy, hx, _, stdOverlap_stdFlip_mem _ hq, rfl, by
    rw [stdFlip_stdFlip]⟩

/-- A point linked to a point that is linked to a third one is the third one. -/
theorem Linked.eq {c c' c'' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' p'' : ℝ × ℂ}
    (h : Linked ends c p c' p') (h' : Linked ends c' p' c'' p'') :
    c = c'' ∧ p = p'' := by
  obtain ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, rfl⟩ := h
  obtain ⟨x', y', hxy', he', hx', rfl, q', hq', e, rfl⟩ := h'
  have hf := stdOverlap_stdFlip_mem false hq
  have hs : endSlot x' = endSlot y := by
    by_contra hne
    have h1 := re_slotRotInv_le_of_ne (slotRot_mem_nodeDomain hf (endSlot y)) hne (by
      rw [slotRotInv_slotRot]
      linarith [hf.2.1])
    rw [e, slotRotInv_slotRot] at h1
    linarith [hq'.2.1]
  obtain rfl : x' = y := place_eq hx' hs
  obtain rfl : y' = x := other_end hxy hxy'.symm he he'.symm
  have e1 := slotRot_injective _ e
  refine ⟨rfl, ?_⟩
  rw [← e1, stdFlip_stdFlip]

/-- Points of chart domains with the same image in a surface with an atlas. -/
def Same (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (p : ℝ × ℂ) (c' : Fin nl ⊕ Fin nd ⊕ Fin nn) (p' : ℝ × ℂ) :
    Prop :=
  (c = c' ∧ p = p') ∨ Linked ends c p c' p'

theorem Same.symm {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ}
    (h : Same ends c p c' p') : Same ends c' p' c p :=
  h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) Linked.symm

theorem Same.trans {c c' c'' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' p'' : ℝ × ℂ}
    (h : Same ends c p c' p') (h' : Same ends c' p' c'' p'') :
    Same ends c p c'' p'' := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact h'
  rcases h' with ⟨rfl, rfl⟩ | h'
  · exact Or.inr h
  exact Or.inl (h.eq h')

/-- A map of the heights keeps the identifications of points of chart domains. -/
theorem same_heightMap {s : ℝ → ℝ} (hodd : ∀ h, s (-h) = -s h) (hmono : StrictMono s)
    (hlt : ∀ h, |h| < 1 → |s h| < 1) {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ}
    (hp : p ∈ chartDomain c) :
    Same ends c (heightMap s p) c' (heightMap s p') ↔ Same ends c p c' p' := by
  have hinj : Function.Injective (heightMap s) := fun p q hpq =>
    Prod.ext (hmono.injective (congrArg Prod.fst hpq)) (congrArg Prod.snd hpq :)
  refine or_congr (and_congr_right fun _ => hinj.eq_iff) (exists_congr fun x =>
    exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨q, hq, h1, h2⟩
    have e1 : s p.1 = q.1 := congrArg Prod.fst h1
    have hq1 : heightMap s (p.1, q.2) = q := Prod.ext e1 rfl
    have hp1 : |p.1| < 1 := abs_fst_lt_one_of_mem_chartDomain c hp
    refine ⟨(p.1, q.2), ⟨hp1, hq.2⟩, hinj ?_, hinj ?_⟩
    · rw [heightMap_slotRot, hq1, h1]
    · rw [heightMap_slotRot, heightMap_stdFlip hodd, hq1, h2]
  · rintro ⟨q, hq, rfl, rfl⟩
    exact ⟨heightMap s q, ⟨hlt _ hq.1, hq.2⟩, heightMap_slotRot s _ q, by
      rw [heightMap_slotRot, heightMap_stdFlip hodd]⟩

/-- The squeeze of the chart domains keeps the identifications of their points. -/
theorem same_squeezeChart {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 200)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ chartDomain c)
    (hp' : p' ∈ chartDomain c') :
    Same ends c (squeezeChart η c p) c' (squeezeChart η c' p') ↔
      Same ends c p c' p' := by
  refine or_congr ⟨?_, ?_⟩ (exists_congr fun x => exists_congr fun y => and_congr_right
    fun _ => and_congr_right fun _ => and_congr_right fun hx => and_congr_right fun hy => ?_)
  · rintro ⟨rfl, e⟩
    exact ⟨rfl, injOn_squeezePlane hη hη' (chartDomain_cases hp).1 (chartDomain_cases hp').1 e⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨q, hq, e, e'⟩
    have hq' := stdOverlap_stdFlip_mem false hq
    obtain ⟨a1, a2⟩ := exists_preimage_of_squeezeChart_eq hη hη' hx hp hq e
    obtain ⟨b1, b2⟩ := exists_preimage_of_squeezeChart_eq hη hη' hy hp' hq' e'
    set u := slotRotInv (endSlot x) p with hu
    have hre : u.2.re = q.2.re := by rw [← a1]; exact (updIm_snd_re _ _).symm
    have hfst : u.1 = q.1 := by rw [← a1]; rfl
    have hu' : slotRotInv (endSlot y) p' = stdFlip false u := by
      refine slotMove_injective hη hη' true ?_
      show bandMove η _ = bandMove η _
      rw [b1, ← a1, bandMove_stdFlip _ (by linarith [hq.2.1]) (by linarith [hq.2.2.1])]
    have him : |u.2.im| < 11 / 5 := by
      rcases le_total (13 / 5) q.2.re with hc | hc
      · exact a2 hc
      · have h1 := b2 (by
          simp [stdFlip]
          linarith)
        rw [hu'] at h1
        simp [stdFlip] at h1
        linarith
    refine ⟨u, ⟨by rw [hfst]; exact hq.1, by rw [hre]; exact hq.2.1,
      by rw [hre]; exact hq.2.2.1, him⟩, ?_, ?_⟩
    · rw [hu, slotRot_slotRotInv]
    · rw [← hu', slotRot_slotRotInv]
  · rintro ⟨q, hq, rfl, rfl⟩
    refine ⟨bandMove η q, bandMove_mem_stdOverlap hη hη' hq, ?_, ?_⟩
    · rw [← hx, squeezeChart_slotRot hη hη' x hq]
    · rw [← hy, squeezeChart_slotRot hη hη' y (stdOverlap_stdFlip_mem _ hq),
        bandMove_stdFlip _ (by linarith [hq.2.1]) (by linarith [hq.2.2.1])]

/-- A strong squeeze carries every point of a chart domain near a star, of its own constituent or,
beyond the far end of a band, of the one at the other end. -/
theorem exists_squeeze_near {U : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ)}
    (hU : ∀ c, U c ∈ 𝓝ˢ (stdStar c)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 200 ∧ ∀ c, ∀ p ∈ chartDomain c, ∃ c', ∃ p' ∈ U c',
      Same ends c (squeezeChart η c (heightMap (fun t => η * t) p)) c' p' := by
  have hev : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ z ∈ stdStar c, ∀ u, dist u z ≤ 4 * η → u ∈ U c := fun c => by
    obtain ⟨V, hV, hcV, hVU⟩ := mem_nhdsSet_iff_exists.1 (hU c)
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_stdStar c).exists_thickening_subset_open hV hcV
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 4 by linarith)] with η hη z hz u hu
    exact hVU (hδs (Metric.mem_thickening_iff.2 ⟨z, hz, by linarith [hη.2]⟩))
  obtain ⟨η, hηev, hη0, hη1⟩ :=
    ((eventually_all.2 hev).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num))).exists
  have hη' : η ≤ 1 / 200 := hη1.le
  refine ⟨η, hη0, hη', fun c p₀ hp₀ => ?_⟩
  have ht : |p₀.1| < 1 := abs_fst_lt_one_of_mem_chartDomain c hp₀
  have hlt : |η * p₀.1| < η := by
    rw [abs_mul, abs_of_pos hη0]
    exact mul_lt_of_lt_one_right hη0 ht
  set p := heightMap (fun t => η * t) p₀ with hpdef
  have hp : p ∈ chartDomain c := mk_mem_chartDomain c hp₀ (hlt.trans (by linarith))
  set v := squeezeChart η c p with hv
  have hh : |v.1| ≤ η := by
    rw [hv, squeezeChart, squeezePlane_fst]
    exact hlt.le
  obtain ⟨hn, hband, hne⟩ := chartDomain_cases hp
  have hnear := squeezePlane_near hη0 hη' hn hband hne
  rw [show squeezePlane η (hasHole c) (bandSlots c) p = v from hv.symm] at hnear
  rcases hnear with ⟨z, hz0, hzK, hzd⟩ | ⟨k, hb, hov, hre, him⟩
  · have hz : z ∈ stdStar c := by
      rcases hzK with ⟨hz1, hz2⟩ | ⟨k, hb, hz1⟩
      · refine Or.inl ?_
        rcases c with l | d | w
        · exact ⟨hz1, hz2 rfl⟩
        · exact hz1
        · exact hz1
      · obtain ⟨x, rfl, rfl⟩ := exists_place_of_bandSlots hb
        exact Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, (mem_slotRot_image _).2 hz1⟩)
    refine ⟨c, v, hηev c z hz v ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [hz0, Real.dist_eq, sub_zero]
      linarith
    · rw [dist_eq_norm]
      exact hzd
  · obtain ⟨x, hxc, rfl⟩ := exists_place_of_bandSlots hb
    set q := slotRotInv (endSlot x) v with hq
    set y := ends.symm ((ends x).1, !(ends x).2) with hy
    have hey : ends y = ((ends x).1, !(ends x).2) := ends.apply_symm_apply _
    have hxy : x ≠ y := fun e => by
      have h2 := congrArg Prod.snd ((congrArg ends e).trans hey)
      simp at h2
    have hqr : (stdFlip false q).2.re = 26 / 5 - q.2.re := by simp [stdFlip]
    have hqi : |(stdFlip false q).2.im| = |q.2.im| := by simp [stdFlip]
    have hqh : |(stdFlip false q).1| = |q.1| := by simp [stdFlip]
    obtain ⟨z, hz1, hz2, hz3⟩ := exists_mem_stdDisc_near hη0 (endSlot y)
      (u := (stdFlip false q).2) (by rw [hqr]; linarith [hov.2.2.1]) (by rw [hqr]; linarith)
      (by rw [hqr, hqi]; exact him)
    have hz : z ∈ stdStar (endConstituent y) := by
      refine Or.inl ?_
      rcases endConstituent y with l | d | w
      · exact ⟨hz1, hz2⟩
      · exact hz1
      · exact hz1
    refine ⟨endConstituent y, slotRot (endSlot y) (stdFlip false q),
      hηev (endConstituent y) z hz _ ?_, Or.inr ⟨x, y, hxy, by rw [hey], hxc, rfl, q, hov,
        by rw [hq, slotRot_slotRotInv], rfl⟩⟩
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · show dist (stdFlip false q).1 z.1 ≤ 4 * η
      rw [hz1.1, Real.dist_eq, sub_zero, hqh]
      show |v.1| ≤ 4 * η
      linarith
    · rw [dist_eq_norm]
      show ‖slotDir (endSlot y) * (stdFlip false q).2 - z.2‖ ≤ 4 * η
      linarith

section Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- A map that is smooth and preserves orientation near a point is injective near it. -/
theorem exists_injOn_of_eventually {f : ℝ × ℂ → M} {p : ℝ × ℂ}
    (h : ∀ᶠ q in 𝓝 p, PosAt o f q) : ∃ u ∈ 𝓝 p, InjOn f u := by
  obtain ⟨D, hD, hDo, hp⟩ := eventually_nhds_iff.1 h
  exact (isLocalDiffeomorphAt_of_preservesAt hDo
    (fun q hq => (hD q hq).1.contMDiffWithinAt) hp (hD p hp).2).exists_injOn

variable {Φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Star charts that are injective on the stars are injective near them. -/
theorem exists_nhdsSet_stdStar
    (h1 : ∀ c, ∀ p ∈ stdStar c, ∀ᶠ q in 𝓝 p, PosAt o (Φ c) q)
    (h2 : ∀ c c' p p', Linked ends c p c' p' → Φ c p = Φ c' p')
    (h3 : ∀ c c', ∀ p ∈ stdStar c, ∀ p' ∈ stdStar c', Φ c p = Φ c' p' →
      Same ends c p c' p') :
    ∃ U : Fin nl ⊕ Fin nd ⊕ Fin nn → Set (ℝ × ℂ), (∀ c, U c ∈ 𝓝ˢ (stdStar c)) ∧
      (∀ c, ∀ p ∈ U c, PosAt o (Φ c) p) ∧
      ∀ c c', ∀ p ∈ U c, ∀ p' ∈ U c', Φ c p = Φ c' p' → Same ends c p c' p' := by
  have key : ∀ c c', {a : (ℝ × ℂ) × (ℝ × ℂ) | Φ c a.1 = Φ c' a.2 →
      Same ends c a.1 c' a.2} ∈ 𝓝ˢ (stdStar c) ×ˢ 𝓝ˢ (stdStar c') := by
    intro c c'
    rw [← (isCompact_stdStar c).nhdsSet_prod_eq (isCompact_stdStar c')]
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro ⟨p, p'⟩ ⟨hp, hp'⟩
    have hc := (h1 c p hp).self_of_nhds.1.continuousAt
    have hc' := (h1 c' p' hp').self_of_nhds.1.continuousAt
    by_cases he : Φ c p = Φ c' p'
    · obtain ⟨u, hu, hui⟩ := exists_injOn_of_eventually (h1 c p hp)
      rcases h3 c c' p hp p' hp' he with ⟨rfl, rfl⟩ | ⟨x, y, hxy, hxe, rfl, rfl, q, hq, rfl, rfl⟩
      · filter_upwards [prod_mem_nhds hu hu] with a ha e
        exact Or.inl ⟨rfl, hui ha.1 ha.2 e⟩
      · have hg : ContinuousAt (fun a : (ℝ × ℂ) × (ℝ × ℂ) =>
            stdFlip false (slotRotInv (endSlot y) a.2))
            (slotRot (endSlot x) q, slotRot (endSlot y) (stdFlip false q)) :=
          (smoothPosAt_stdFlip _).1.continuousAt.comp
            ((smoothPosAt_slotRotInv _ _).1.continuousAt.comp continuousAt_snd)
        have hg0 : stdFlip false (slotRotInv (endSlot y) (slotRot (endSlot y) (stdFlip false q))) =
            q := by rw [slotRotInv_slotRot, stdFlip_stdFlip]
        have h4 := hg.preimage_mem_nhds (t := stdOverlap ∩ slotRot (endSlot x) ⁻¹' u) (by
          rw [hg0]
          exact inter_mem (isOpen_stdOverlap.mem_nhds hq)
            ((contDiff_slotRot _).continuous.continuousAt.preimage_mem_nhds hu))
        filter_upwards [prod_mem_nhds hu univ_mem, h4] with a ha ha' e
        have e1 : a.2 = slotRot (endSlot y) (stdFlip false
            (stdFlip false (slotRotInv (endSlot y) a.2))) := by
          rw [stdFlip_stdFlip, slotRot_slotRotInv]
        have hl : Linked ends (endConstituent x)
            (slotRot (endSlot x) (stdFlip false (slotRotInv (endSlot y) a.2)))
            (endConstituent y) a.2 := ⟨x, y, hxy, hxe, rfl, rfl, _, ha'.1, rfl, e1⟩
        rw [hui ha.1 ha'.2 (e.trans (h2 _ _ _ _ hl).symm)]
        exact Or.inr hl
    · filter_upwards [(hc.comp continuousAt_fst).prodMk (hc'.comp continuousAt_snd)
        ((isClosed_diagonal.isOpen_compl).mem_nhds he)] with a ha e
      exact absurd e ha
  choose A hA B hB hAB using fun c c' => mem_prod_iff.1 (key c c')
  refine ⟨fun c => {p | PosAt o (Φ c) p} ∩ ((⋂ c', A c c') ∩ ⋂ c', B c' c), fun c => ?_,
    fun c p hp => hp.1, fun c c' p hp p' hp' => @hAB c c' (p, p')
      ⟨mem_iInter.1 hp.2.1 c', mem_iInter.1 hp'.2.2 c⟩⟩
  exact inter_mem (mem_nhdsSet_iff_forall.2 (h1 c))
    (inter_mem (iInter_mem.2 fun c' => hA c c') (iInter_mem.2 fun c' => hB c' c))

/-- **An atlas from star charts that are given near the stars.** -/
theorem exists_isAtlas_of_stars
    (h1 : ∀ c, ∀ p ∈ stdStar c, ∀ᶠ q in 𝓝 p, PosAt o (Φ c) q)
    (h2 : ∀ c c' p p', Linked ends c p c' p' → Φ c p = Φ c' p')
    (h3 : ∀ c c', ∀ p ∈ stdStar c, ∀ p' ∈ stdStar c', Φ c p = Φ c' p' → Same ends c p c' p') :
    ∃ χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M,
      IsAtlas o ∅ (fun l => Φ (Sum.inl l) '' stdAnnulus)
        (fun d => Φ (Sum.inr (Sum.inl d)) '' stdDisc) (fun v => Φ (Sum.inr (Sum.inr v)) '' stdDisc)
        (fun e => Φ (endConstituent (ends.symm (e, false))) ''
          (slotRot (endSlot (ends.symm (e, false))) '' stdBand)) ends (fun _ => false) χ ∧
      ∀ c, EqOn (χ c) (Φ c) (stdStar c) := by
  obtain ⟨U, hU, hUp, hUi⟩ := exists_nhdsSet_stdStar h1 h2 h3
  obtain ⟨η, hη, hη', hnear⟩ := exists_squeeze_near (ends := ends) hU
  have hsame : ∀ {c c' p p'}, Same ends c p c' p' → Φ c p = Φ c' p' := by
    rintro c c' p p' (⟨rfl, rfl⟩ | h)
    · rfl
    · exact h2 _ _ _ _ h
  let s : ℝ → ℝ := fun t => η * t
  have hs : ContDiff ℝ ∞ s := contDiff_const.mul contDiff_id
  have hd : ∀ t, ∃ d, 0 < d ∧ HasDerivAt s d t := fun t =>
    ⟨η, hη, by simpa using (hasDerivAt_id t).const_mul η⟩
  have hlt : ∀ t : ℝ, |t| < 1 → |s t| < 1 := fun t ht => by
    rw [abs_mul, abs_of_pos hη]
    nlinarith [abs_nonneg t]
  let σ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → ℝ × ℂ := fun c => squeezeChart η c ∘ heightMap s
  have hmem : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, ∀ p ∈ chartDomain c, heightMap s p ∈ chartDomain c :=
    fun c p hp => mk_mem_chartDomain c hp (hlt _ (abs_fst_lt_one_of_mem_chartDomain c hp))
  have hfix : ∀ c, ∀ p ∈ stdStar c, σ c p = p := fun c p hp => by
    have e : heightMap s p = p := Prod.ext (by
      show η * p.1 = p.1
      rw [fst_eq_zero_of_mem_stdStar hp, mul_zero]) rfl
    show squeezeChart η c (heightMap s p) = p
    rw [e, squeezeChart_of_mem_stdStar hη hη' hp]
  have hσ : ∀ c c', ∀ p ∈ chartDomain c, ∀ p' ∈ chartDomain c',
      (Same ends c (σ c p) c' (σ c' p') ↔ Same ends c p c' p') := fun c c' p hp p' hp' =>
    (same_squeezeChart hη hη' (hmem c p hp) (hmem c' p' hp')).trans
      (same_heightMap (fun t => mul_neg _ _) (fun a b h => mul_lt_mul_of_pos_left h hη) hlt hp)
  have hpos : ∀ c, ∀ p ∈ chartDomain c, PosAt o (Φ c ∘ σ c) p := fun c p hp => by
    refine PosAt.comp ?_ (SmoothPosAt.comp (smoothPosAt_squeezePlane hη hη'
      (chartDomain_cases (hmem c p hp)).1 (chartDomain_cases (hmem c p hp)).2.2)
      (smoothPosAt_heightMap hs hd p))
    obtain ⟨c', p', hp', ⟨rfl, rfl⟩ | ⟨x, y, hxy, he, rfl, rfl, q, hq, e, rfl⟩⟩ := hnear c p hp
    · exact hUp _ _ hp'
    · have hp'' := hUp _ _ hp'
      have h4 : PosAt o (Φ (endConstituent y) ∘ (slotRot (endSlot y) ∘ stdFlip false ∘
          slotRotInv (endSlot x))) (σ (endConstituent x) p) := by
        refine PosAt.comp ?_ ((smoothPosAt_slotRot _ _).comp ((smoothPosAt_stdFlip _).comp
          (smoothPosAt_slotRotInv _ _)))
        show PosAt o _ (slotRot _ (stdFlip false (slotRotInv _ _)))
        rwa [show σ (endConstituent x) p = _ from e, slotRotInv_slotRot]
      refine h4.congr ?_
      have h5 : ∀ᶠ z in 𝓝 (σ (endConstituent x) p), slotRotInv (endSlot x) z ∈ stdOverlap :=
        (smoothPosAt_slotRotInv _ _).1.continuousAt.preimage_mem_nhds
          (isOpen_stdOverlap.mem_nhds (by
            rwa [show σ (endConstituent x) p = _ from e, slotRotInv_slotRot]))
      filter_upwards [h5] with z hz
      exact (h2 _ _ _ _
        ⟨x, y, hxy, he, rfl, rfl, _, hz, (slotRot_slotRotInv _ _).symm, rfl⟩).symm
  refine ⟨fun c => Φ c ∘ σ c, ⟨fun c p hp => (hpos c p hp).1.contMDiffWithinAt,
    fun c p hp => ⟨BoundarylessManifold.isInteriorPoint, (hpos c p hp).2⟩,
    fun l => ?_, fun d => ?_, fun v => ?_, fun x => ?_, fun c c' p p' hp hp' => ?_,
    fun l p hp => id, fun v p hp => id, fun d => ⟨∅, by simp, by simp⟩⟩,
    fun c p hp => congrArg (Φ c) (hfix c p hp)⟩
  · exact image_congr fun p hp => congrArg (Φ (Sum.inl l)) (hfix (Sum.inl l) p (Or.inl hp)).symm
  · exact image_congr fun p hp =>
      congrArg (Φ (Sum.inr (Sum.inl d))) (hfix (Sum.inr (Sum.inl d)) p (Or.inl hp)).symm
  · exact image_congr fun p hp =>
      congrArg (Φ (Sum.inr (Sum.inr v))) (hfix (Sum.inr (Sum.inr v)) p (Or.inl hp)).symm
  · have hband : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 →
        Φ (endConstituent x) '' (slotRot (endSlot x) '' stdBand) ⊆
          Φ (endConstituent y) '' (slotRot (endSlot y) '' stdBand) := by
      rintro x y hxy he _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨_, ⟨stdFlip false q, ⟨by simpa [stdFlip] using hq.1, ?_, ?_, ?_⟩, rfl⟩,
        (h2 _ _ _ _ ⟨x, y, hxy, he, rfl, rfl, q, ⟨by simp [hq.1], by linarith [hq.2.1],
          by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩, rfl, rfl⟩).symm⟩
      · simp [stdFlip]
        linarith [hq.2.2.1]
      · simp [stdFlip]
        linarith [hq.2.1]
      · simpa [stdFlip] using hq.2.2.2
    have e : (Φ (endConstituent x) ∘ σ (endConstituent x)) '' (slotRot (endSlot x) '' stdBand) =
        Φ (endConstituent x) '' (slotRot (endSlot x) '' stdBand) :=
      image_congr fun p hp => congrArg (Φ (endConstituent x))
        (hfix _ p (Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, hp⟩)))
    rw [e]
    show Φ (endConstituent (ends.symm ((ends x).1, false))) ''
      (slotRot (endSlot (ends.symm ((ends x).1, false))) '' stdBand) = _
    have hey : (ends (ends.symm ((ends x).1, false))).1 = (ends x).1 := by
      rw [Equiv.apply_symm_apply]
    generalize ends.symm ((ends x).1, false) = y at hey
    by_cases hxy : y = x
    · rw [hxy]
    · exact (hband y x hxy hey).antisymm (hband x y (Ne.symm hxy) hey.symm)
  · show Φ c (σ c p) = Φ c' (σ c' p') ↔ Same ends c p c' p'
    rw [← hσ c c' p hp p' hp']
    refine ⟨fun e => ?_, hsame⟩
    obtain ⟨c₁, p₁, hp₁, h4⟩ := hnear c p hp
    obtain ⟨c₂, p₂, hp₂, h5⟩ := hnear c' p' hp'
    exact h4.trans ((hUi _ _ _ hp₁ _ hp₂ ((hsame h4).symm.trans (e.trans (hsame h5)))).trans
      h5.symm)

end Manifold

end FurtherTheory.ClasperFusion
