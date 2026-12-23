/-
Where the boundaries of buildings with two positive ends at one slice lie.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.EndTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.NarrowEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.TurnedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductBoundary

/-!
# Boundaries of product buildings over a thin knot

A building of discs of the quadric with a chord from the origin to a thin knot on top and one back
at its last free end, both at one narrow slice, has one disc with these two ends, cylinders over
them, and buildings over short chords.  So its boundary lies over the origin and near this slice.

## Main results

* `KnotContact.IsEndTrace.isTrace`: buildings with pure free ends.
* `KnotContact.Thin.IsTame.eventually_product_trace_subset`
-/

open Filter Set Topology Braid
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder chordCylinders)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {J : Phase → Phase →L[ℝ] Phase}

/-- A building whose free ends are negative and pure is one over a pure chord, with negative ends
alone. -/
theorem IsEndTrace.isTrace {F : LinkChord K p → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (c.cylinder false)) {c : Chord (conormalCone K ∪ fibreCone p) × Bool}
    {l : List (Chord (conormalCone K ∪ fibreCone p) × Bool)} {B : Set Phase}
    (h : IsEndTrace J c l B) (hc : c.2 = false)
    (hl : ∀ d ∈ l, d.2 = false ∧ (Chord.linkEquiv.symm d.1).IsPure) :
    (Chord.linkEquiv.symm c.1).IsPure ∧ IsTrace J c.1 (l.map Prod.fst) B := by
  induction h with
  | cylinder c => exact ⟨(hl c (by simp)).2, .chord _⟩
  | @disc c k x e u l B hu _ hmem _ ih =>
    have hl' (i) (d) (hd : d ∈ l i) := hl d (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hd⟩)
    have he (i) : (e i).2 = false := by
      by_contra h1
      obtain ⟨d, hd, hd'⟩ := hmem i (by simpa using h1)
      exact absurd ((hl' i d hd).1.symm.trans hd') (by decide)
    have h1 (i) := ih i (he i) (hl' i)
    have h2 : ∀ {c : Chord (conormalCone K ∪ fibreCone p) × Bool}, c.2 = false → c = (c.1, false) :=
      fun h => Prod.ext rfl h
    have hu' : IsDisc (conormalCone K ∪ fibreCone p) J x u (stripCylinder (c.1, false))
        fun i => stripCylinder ((e i).1, false) := by
      simpa only [← h2 hc, ← h2 (he _)] using hu
    refine ⟨?_, ?_⟩
    · have h3 := ((show IsDisc _ J x u ((Chord.linkEquiv.symm c.1).cylinder false)
        fun i => (Chord.linkEquiv.symm (e i).1).cylinder false from hu').isFramedDisc (hF _)
          fun i => hF _).fst_curve_ne (fun i => (h1 i).1.fst_curve_ne (hF _)) (hF _).fst_curve_ne
      rw [(hF _).curve_ends.1, (hF _).curve_ends.2] at h3
      exact LinkChord.isPure_of_fst_ne h3
    · rw [List.map_flatten, List.map_ofFn]
      exact .disc hu' fun i => (h1 i).2

namespace Thin

variable {n m : ℕ}

private theorem countP_flatten {α : Type*} (P : α → Bool) {k : ℕ} (l : Fin k → List α) :
    (List.ofFn l).flatten.countP P = ∑ i, (l i).countP P := by
  rw [List.countP_flatten, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **Where the boundaries of buildings with two positive ends at one narrow slice lie**: over the
origin or near this slice. -/
theorem IsTame.eventually_product_trace_subset (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K → HasMorseLinkChords K 0 →
      ∀ (v u : LinkChord K 0) (l : List (Chord (conormalCone K ∪ fibreCone 0) × Bool))
        (B : Set Phase), IsEndTrace (quadricStructure fun q => k₀ (‖q‖ ^ 2)) (.ofLinkChord v, false)
          (l ++ [(.ofLinkChord u, true)]) B → v.IsToKnot → u.IsFromKnot →
      (∀ d ∈ l, d.2 = false ∧ (Chord.linkEquiv.symm d.1).IsPure) → ∀ (i j : Fin n) (θ : ℝ),
      point r z ε i θ = v.finish.1 → point r z ε j θ = u.start.1 → Real.cos (2 * m * θ) < 0 →
      ∀ y ∈ B, y.1 = 0 ∨ y.1 ∈ strandsOver r z ε
        (Icc (θ - 3 * (Real.pi / (2 * m))) (θ + 3 * (Real.pi / (2 * m)))) := by
  filter_upwards [self_mem_nhdsWithin, IsTame.eventually_eq_of_narrow (n := n) hm C hk hk₀ h1,
    IsSteep.eventually_product_boundary_mem (n := n) hm C hk hk₀ h1,
    IsTame.eventually_trace_subset (n := n) hm C hk hk₀ h1,
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε => 2 * ε * C) (𝓝[>] 0) (𝓝 0)).eventually_lt_const one_pos]
    with ε (hε : 0 < ε) hnarrow hprod hshort hεC ρ r z h hwave hsteep hcrit K hK hnd v u l B hB hv
      hu hl i j θ hθ hθ' hcos
  obtain ⟨i₀, hi₀⟩ := id hK
  obtain ⟨S, Θ, F, -, -, hF⟩ := exists_linkCoordinates h.toIsConfLoop hε hi₀
  set J := quadricStructure fun q : Space => k₀ (‖q‖ ^ 2)
  set L := conormalCone K ∪ fibreCone 0
  have hw : 0 < Real.pi / (2 * m) := by positivity
  have hJ : IsCylindrical J :=
    isCylindrical_quadricStructure (hk.comp (contDiff_id.norm_sq ℝ)) fun q => hk₀ _
  have hlong (x : LinkChord K 0) (hx : ¬ x.IsPure) : x.length ∈ Ico 1 2 := by
    obtain ⟨h2, h3⟩ := length_of_not_isPure (D := C) h.toIsConfLoop hε hK hx
    exact ⟨h2, by linarith [h3 h.abs_le]⟩
  have hact (c : Chord L × Bool) : (chordCylinders L).action c < 0 ↔ c.2 = true := by
    obtain ⟨c, b⟩ := c
    cases b
    · simpa [chordCylinders] using c.length_pos.le
    · simpa [chordCylinders] using c.length_pos
  -- in a disc at most one end leads to the positive free end
  have hone {k : ℕ} {e : Fin k → Chord L × Bool} {l : Fin k → List (Chord L × Bool)}
      (hmem : ∀ i, (e i).2 = true → ∃ d ∈ l i, d.2 = true)
      (hcount : (List.ofFn l).flatten.countP Prod.snd = 1) {i₁ : Fin k} (hi₁ : (e i₁).2 = true) :
      (l i₁).countP Prod.snd = 1 ∧ ∀ i ≠ i₁, (e i).2 = false ∧ ∀ d ∈ l i, d.2 = false := by
    rw [countP_flatten, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)] at hcount
    have h2 : 0 < (l i₁).countP Prod.snd := List.countP_pos_iff.2 (hmem i₁ hi₁)
    refine ⟨by omega, fun i hi => ?_⟩
    have h3 := List.countP_eq_zero.1 (Finset.sum_eq_zero_iff.1 (by omega :
      ∑ i ∈ Finset.univ.erase i₁, (l i).countP Prod.snd = 0) i (by simpa using hi))
    refine ⟨by_contra fun h4 => ?_, fun d hd => by simpa using h3 d hd⟩
    obtain ⟨d, hd, hd'⟩ := hmem i (by simpa using h4)
    exact h3 d hd hd'
  -- the discs below the second positive end
  have chain {c : Chord L × Bool} {l : List (Chord L × Bool)} {B : Set Phase}
      (hB : IsEndTrace J c l B) (hc : c.2 = true) (hcount : l.countP Prod.snd = 1)
      (hl : ∀ d ∈ l, d.2 = true → d = (.ofLinkChord u, true)) : c = (.ofLinkChord u, true) ∧
        ∀ y ∈ B, y.1 = 0 ∨ y.1 ∈ strandsOver r z ε
          (Icc (θ - Real.pi / (2 * m)) (θ + Real.pi / (2 * m))) := by
    induction hB with
    | cylinder c =>
      obtain rfl := hl c (by simp) hc
      refine ⟨rfl, ?_⟩
      rintro y (rfl | rfl)
      · exact .inr (mem_strandsOver.2 ⟨j, θ, ⟨by linarith, by linarith⟩, hθ'⟩)
      · exact .inl hu.2.1
    | @disc c k x e w l B hw' hsum hmem _ ih =>
      obtain ⟨i₁, hi₁⟩ : ∃ i, (e i).2 = true := by
        by_contra! h2
        refine (hsum.trans_lt ((hact c).2 hc)).not_ge (Finset.sum_nonneg fun i _ => not_lt.1 ?_)
        exact fun h3 => h2 i ((hact _).1 h3)
      obtain ⟨h2, h3⟩ := hone hmem hcount hi₁
      have hl' (i) (d) (hd : d ∈ l i) := hl d (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hd⟩)
      obtain ⟨h4, h5⟩ := ih i₁ hi₁ h2 (hl' i₁)
      -- with this end at infinity all other ends are negative
      obtain ⟨y, w', d, hw'', ⟨j₀, hj₀⟩, -, hd, hs⟩ := IsDisc.exists_turn
        (c := (Chord.linkEquiv.symm c.1, c.2))
        (e := fun i => (Chord.linkEquiv.symm (e i).1, (e i).2)) hJ.apply_apply hw' i₁
      have hd' (j) : (d j).2 = false := by
        obtain h6 | ⟨i, hi, h6⟩ := hd j
        · simp [h6, hc]
        · rw [h6]
          exact (h3 i hi).1
      simp only [hd', h4, Bool.not_true] at hw''
      obtain ⟨⟨rfl, h6⟩, h7⟩ := hnarrow h hwave hsteep hcrit K hK hnd hw'' j θ (.inr ⟨hu, hθ'⟩) hcos
      refine ⟨Prod.ext ?_ hc, ?_⟩
      · have h8 := h6 j₀
        rw [hj₀] at h8
        exact (Equiv.symm_apply_eq _).1 h8
      · rintro y (⟨s, hs', rfl⟩ | hy)
        · obtain ⟨t, ht, ht'⟩ := hs s hs'
          have h8 := h7 t ht
          rwa [ht'] at h8
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          obtain rfl := Subsingleton.elim i i₁
          exact h5 y hi
  suffices root : ∀ {c : Chord L × Bool} {l : List (Chord L × Bool)} {B : Set Phase},
      IsEndTrace J c l B → c = (.ofLinkChord v, false) → l.countP Prod.snd = 1 →
      (∀ d ∈ l, d.2 = true → d = (.ofLinkChord u, true)) →
      (∀ d ∈ l, d.2 = false → (Chord.linkEquiv.symm d.1).IsPure) → ∀ y ∈ B, y.1 = 0 ∨
        y.1 ∈ strandsOver r z ε (Icc (θ - 3 * (Real.pi / (2 * m))) (θ + 3 * (Real.pi / (2 * m)))) by
    refine root hB rfl ?_ (fun d hd hd' => ?_) fun d hd hd' => ?_
    · rw [List.countP_append, List.countP_eq_zero.2 fun d hd => by simp [(hl d hd).1]]
      simp
    · obtain h2 | h2 := List.mem_append.1 hd
      · exact absurd ((hl d h2).1.symm.trans hd') (by decide)
      · exact List.mem_singleton.1 h2
    · obtain h2 | h2 := List.mem_append.1 hd
      · exact (hl d h2).2
      · simp [List.mem_singleton.1 h2] at hd'
  intro c l B hB
  induction hB with
  | cylinder c =>
    rintro rfl hcount
    simp at hcount
  | @disc c k x e w l B hw' hsum hmem hpart ih =>
    rintro rfl hcount hl hpure
    have hl' (i) (d) (hd : d ∈ l i) : d ∈ (List.ofFn l).flatten :=
      List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hd⟩
    let e' i := Chord.linkEquiv.symm (e i).1
    have hd : IsDisc L J x w (v.cylinder false) fun i => (e' i).cylinder (e i).2 := hw'
    by_cases hpos : ∃ i, (e i).2 = true
    swap
    · -- the cylinder over the top
      push Not at hpos
      simp only [Bool.not_eq_true] at hpos
      simp only [hpos] at hd
      obtain ⟨⟨rfl, h2⟩, h3⟩ := hnarrow h hwave hsteep hcrit K hK hnd hd i θ (.inl ⟨hv, hθ⟩) hcos
      rw [countP_flatten, Fin.sum_univ_one] at hcount
      rintro y (⟨s, hs, rfl⟩ | hy)
      · exact (h3 s hs).imp_right fun h => strandsOver_mono
          (Icc_subset_Icc (by linarith) (by linarith)) h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        obtain rfl := Subsingleton.elim 0 i
        exact ih 0 (Prod.ext ((Equiv.symm_apply_eq _).1 (h2 0)) (hpos 0)) hcount
          (fun d hd => hl d (hl' _ d hd)) (fun d hd => hpure d (hl' _ d hd)) y hi
    · obtain ⟨i₁, hi₁⟩ := hpos
      obtain ⟨h2, h3⟩ := hone hmem hcount hi₁
      obtain ⟨h4, h5⟩ := chain (hpart i₁) hi₁ h2 fun d hd => hl d (hl' _ d hd)
      have h6 (i) (hi : i ≠ i₁) := (hpart i).isTrace hF (h3 i hi).1
        fun d hd => ⟨(h3 i hi).2 d hd, hpure d (hl' _ d hd) ((h3 i hi).2 d hd)⟩
      have hpure' (i) (hi : i ≠ i₁) : (e' i).IsPure := (h6 i hi).1
      have hg (i) := LinkCoordinates.isOver_endFraming hF (e' i, (e i).2)
      have hfr := hd.isFramedDisc (hF v) hg
      -- the second positive end is the last one
      obtain ⟨A, hA⟩ := hfr.exists_hasClasses hd.strictMono
      obtain _ | k := k
      · exact i₁.elim0
      obtain rfl : i₁ = Fin.last k := by
        by_contra hi
        have h7 := hA.mem_or hfr hd.strictMono (Fin.last (k + 1))
        simp only [Fin.snoc_last, (hF v).curve_ends.2, cond_false] at h7
        simp only [← Fin.succ_last, Fin.cons_succ, (hg _).curve_ends.2, (h3 _ (Ne.symm hi)).1,
          cond_false] at h7
        obtain ⟨h8, -, -⟩ := h7.resolve_left fun ⟨_, t, ht⟩ => S.ne t (ht.trans hv.1.1)
        exact (hpure' _ (Ne.symm hi)).1.elim fun t ht => S.ne t (ht.1.trans h8)
      have hne (i : Fin k) : i.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i).ne
      have hu' : e' (Fin.last k) = u := by simp only [e', h4]; rfl
      have hto {x : LinkChord K 0} (hx : x.IsToKnot ∨ x.IsFromKnot) : x.length < 2 := by
        refine (hlong x fun h2 => ?_).2
        obtain hx | hx := hx
        · exact h2.1.elim fun t ht => S.ne t (ht.1.trans hx.1.1)
        · exact h2.2.elim fun t ht => S.ne t (ht.1.trans hx.2.1)
      have hlen : ∑ i : Fin k, (e' i.castSucc).length < 4 := by
        rw [Fin.sum_univ_castSucc] at hsum
        have h7 : (chordCylinders L).action (e (Fin.last k)) = -u.length := by rw [h4]; rfl
        have h8 (i : Fin k) :
            (chordCylinders L).action (e i.castSucc) = (e' i.castSucc).length := by
          rw [chordCylinders]
          simp only [(h3 _ (hne i)).1, cond_false]
          rfl
        simp only [h7, h8] at hsum
        have h9 : (chordCylinders L).action (.ofLinkChord v, false) = v.length := rfl
        linarith [hto (.inl hv), hto (.inr hu)]
      obtain ⟨h7, h8⟩ := hprod h.toIsSteep hcrit K hK k x w v e' (fun i => (e i).2) hd hv
        (fun i => ⟨hpure' _ (hne i), (h3 _ (hne i)).1⟩) hi₁ (hu' ▸ hu) hlen i j θ hθ (hu' ▸ hθ')
      have hshape (i) (hi : (e i).2 = true) : (i : ℕ) + 1 = k + 1 ∧ v.IsToKnot ∧
          (e' i).IsFromKnot ∧ ∀ j, j ≠ i → (e' j).IsPure := by
        obtain rfl : i = Fin.last k := by_contra fun h => by simp [(h3 i h).1] at hi
        exact ⟨rfl, hv, hu' ▸ hu, hpure'⟩
      have hover := LinkDisc.isOver_of_isClosed S (isClosed_singleton.union (isClosed_strandsOver
        h.toIsConfLoop isCompact_Icc)) (D := .ofIsDisc hJ hd hshape) h8
      rintro y (⟨s, hs, rfl⟩ | hy)
      · exact (h8 s hs).imp_right fun h => strandsOver_mono
          (Icc_subset_Icc (by linarith) (by linarith)) h
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      induction i using Fin.lastCases with
      | last =>
        exact (h5 y hi).imp_right fun h => strandsOver_mono
          (Icc_subset_Icc (by linarith) (by linarith)) h
      | cast i =>
        obtain ⟨i', φ, hφ, hφ'⟩ := mem_strandsOver.1 ((hover.chord i.castSucc).2.resolve_left
          fun h0 => (hpure' _ (hne i)).2.elim fun t ht => S.ne t (ht.1.trans h0))
        obtain ⟨l', hl'⟩ := (h6 _ (hne i)).2.exists_of_isPure hF
          (P := fun x => x.IsPure ∧ x.length < 1) (fun _ h => h.1) (fun hu hc =>
            isPure_of_sum_length_le hlong (hu.sum_length_le_of_link hnd hk hk₀) hc.2)
          ⟨hpure' _ (hne i), h7 i⟩
        have h9 := (reach_mem m φ).2
        exact .inr (strandsOver_mono (Icc_subset_Icc (by linarith [hφ.1]) (by linarith [hφ.2]))
          ((hshort h K hK _ _ _ hl' i' φ hφ').1 (h7 i) y hi))

end Thin

end KnotContact
