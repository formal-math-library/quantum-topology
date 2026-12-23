/-
A band of regular levels round a descending strand of a closed tangle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.WindowCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A band round a descending strand

Near a regular level through a descending point of a closed tangle there is a band of heights
with a window round the strand in which the tangle has only this strand; on both sides of the
window the levels keep their words, and every point of the level keeps its place.

## Main results

* `Kontsevich.Insertion.exists_strandBand`: the band and the window.
* `Kontsevich.Insertion.eventually_exists_place`: the places along the band.
-/

open Set Filter TangleB
open scoped Topology

namespace Kontsevich.Insertion

variable {k : ℕ} {T : TangleB 0 k}

/-- A strand word depends only on the points of the level in the window. -/
theorem isStrandWord_of_levelJets {a c a' c' : ℕ} {S : TangleB a c} {S' : TangleB a' c'}
    {x₀ x₁ y₀ y₁ z : ℝ} {l : List Bool} (h : S.IsStrandWord x₀ x₁ z l)
    (he : S'.levelJets y₀ y₁ z = S.levelJets x₀ x₁ z) : S'.IsStrandWord y₀ y₁ z l := by
  simpa only [TangleB.IsStrandWord, he] using h

/-- The points of a level of a closed tangle on the left of an abscissa inside the box are as
many as the points with velocities in the window there. -/
theorem ncard_left_eq (T : TangleB 0 k) {x z : ℝ} :
    {q ∈ T.carrier | q.2.2 = z ∧ q.1 < x}.ncard = (T.levelJets 0 x z).ncard := by
  have he : {q ∈ T.carrier | q.2.2 = z ∧ q.1 < x} = Prod.fst '' T.levelJets 0 x z := by
    ext q
    rw [carrier_eq_image_jets]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h1, h2⟩
      exact ⟨j, ⟨hj, h1, (T.fst_mem_Ioo_of_mem_jets hj).1, h2⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h1, -, h2⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, h1, h2⟩
  rw [he]
  exact InjOn.ncard_image fun j hj j' hj' e => T.jets_ext hj.1 hj'.1 e

/-- The height along a closed curve has the vertical velocity as derivative. -/
theorem hasStrictDerivAt_height (T : TangleB 0 k) (c : Fin k) (t : ℝ) :
    HasStrictDerivAt (fun τ => (T.circle c τ).2.2) (deriv (T.circle c) t).2.2 t := by
  have h := ((T.circle_contDiff c).contDiffAt (x := t)).hasStrictDerivAt (by simp)
  exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasStrictFDerivAt).comp_hasStrictDerivAt t h

/-- The levels near a regular level keep a point of the same component at the same place. -/
theorem eventually_exists_place {l : List Bool} {z : ℝ} (hl : T.IsLevelWord 0 T.width z l)
    {c : Fin k} {b : ℕ} (hp : ∃ p ∈ range (T.circle c), p.2.2 = z ∧
      {q ∈ T.carrier | q.2.2 = z ∧ q.1 < p.1}.ncard = b) :
    ∀ᶠ z' in 𝓝 z, ∃ p ∈ range (T.circle c), p.2.2 = z' ∧
      {q ∈ T.carrier | q.2.2 = z' ∧ q.1 < p.1}.ncard = b := by
  obtain ⟨p, ⟨t, rfl⟩, rfl, hcard⟩ := hp
  have hj : (T.circle c t, deriv (T.circle c) t) ∈ T.jets := Or.inr ⟨c, t, rfl⟩
  obtain ⟨h0, h1⟩ := T.fst_mem_Ioo_of_mem_jets hj
  obtain ⟨L, R, -, hL, hev⟩ := hl.eventually_place h0 h1
  rw [ncard_left_eq T, hL.ncard_levelJets] at hcard
  obtain ⟨js, hjs, -, hreg, -⟩ := hl.2
  have hne := hreg _ ((hjs _).2 ⟨hj, rfl, h0, h1⟩)
  have hmap := (hasStrictDerivAt_height T c t).map_nhds_eq hne
  have hev' : ∀ᶠ z' in map (fun τ => (T.circle c τ).2.2) (𝓝 t), ∃ τ,
      (T.levelJets 0 (T.circle c τ).1 (T.circle c τ).2.2).ncard = L.length ∧
        (T.circle c τ).2.2 = z' :=
    eventually_map.2 (hev.mono fun τ hτ => ⟨τ, hτ, rfl⟩)
  rw [hmap] at hev'
  refine hev'.mono ?_
  rintro z' ⟨τ, hτ, rfl⟩
  refine ⟨_, ⟨τ, rfl⟩, rfl, ?_⟩
  rw [ncard_left_eq T, hτ, hcard]

/-- **A band round a descending strand.**  Round a point with `L` on its left and `R` on its
right of a regular level, where the strand descends, a window and a band of heights meet the
tangle only in this strand, and the levels of the band read `L` and `R` beside the window. -/
theorem exists_strandBand {i : Fin k} {τ₀ : ℝ} {L R : List Bool}
    (hl : T.IsLevelWord 0 T.width (T.circle i τ₀).2.2 (L ++ true :: R))
    (hL : {q ∈ T.carrier | q.2.2 = (T.circle i τ₀).2.2 ∧ q.1 < (T.circle i τ₀).1}.ncard =
      L.length) :
    ∃ u v : ℝ, 0 < u ∧ u < (T.circle i τ₀).1 ∧ (T.circle i τ₀).1 < v ∧ v < T.width ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        (∀ s, |s| ≤ ρ → (deriv (T.circle i) (τ₀ + s)).2.2 < 0 ∧
          u < (T.circle i (τ₀ + s)).1 ∧ (T.circle i (τ₀ + s)).1 < v) ∧
        ∀ z ∈ Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2,
          T.IsLevelWord 0 u z L ∧ T.IsLevelWord v T.width z R ∧
          T.IsClearLevel u v z ∧
          ∀ j ∈ T.levelJets u v z, ∃ s, |s| ≤ ρ ∧
            j = (T.circle i (τ₀ + s), deriv (T.circle i) (τ₀ + s)) := by
  set p := T.circle i τ₀ with hp
  set j₀ := (p, deriv (T.circle i) τ₀) with hj₀
  have hj : j₀ ∈ T.jets := Or.inr ⟨i, τ₀, rfl⟩
  obtain ⟨h0, h1⟩ := T.fst_mem_Ioo_of_mem_jets hj
  have hmem : j₀ ∈ T.levelJets 0 T.width p.2.2 := ⟨hj, rfl, h0, h1⟩
  obtain ⟨L', R', he, hL', hR'⟩ := hl.2.split_of_mem hmem
  have hlen : L'.length = L.length := by rw [← hL, ncard_left_eq T, hL'.ncard_levelJets]
  obtain ⟨hLL, he'⟩ := List.append_inj he.symm hlen
  rw [hLL] at hL'
  obtain ⟨hdown, hRR⟩ : (deriv (T.circle i) τ₀).2.2 < 0 ∧ R' = R := by
    simpa using List.cons.inj he'
  rw [hRR] at hR'
  obtain ⟨u, hu0, hu, hfree⟩ := exists_free_left hl.2.finite_levelJets h0 h1.le
  obtain ⟨v, hv, hv1, hfree'⟩ := exists_free_right hl.2.finite_levelJets h0.le h1
  have cu : ∀ j ∈ T.jets, j.1.2.2 = p.2.2 → j.1.1 ≠ u := fun j hj hjz e =>
    hfree j hj hjz e.ge (e.trans_lt hu)
  have cv : ∀ j ∈ T.jets, j.1.2.2 = p.2.2 → j.1.1 ≠ v := fun j hj hjz e =>
    hfree' j hj hjz (hv.trans_eq e.symm) e.le
  have wu : T.IsLevelWord 0 u p.2.2 L := ⟨fun j hj hz => ⟨(hl.1 j hj hz).1, cu j hj hz⟩,
    isStrandWord_of_levelJets hL' (Set.ext fun j => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1,
      h.2.2.2.trans hu⟩, fun h => ⟨h.1, h.2.1, h.2.2.1,
        lt_of_not_ge fun hle => hfree j h.1 h.2.1 hle h.2.2.2⟩⟩)⟩
  have wv : T.IsLevelWord v T.width p.2.2 R := ⟨fun j hj hz => ⟨cv j hj hz, (hl.1 j hj hz).2⟩,
    isStrandWord_of_levelJets hR' (Set.ext fun j => ⟨fun h => ⟨h.1, h.2.1, hv.trans h.2.2.1,
      h.2.2.2⟩, fun h => ⟨h.1, h.2.1, lt_of_not_ge fun hle => hfree' j h.1 h.2.1 h.2.2.1 hle,
        h.2.2.2⟩⟩)⟩
  have wm : T.IsLevelWord u v p.2.2 [true] := by
    obtain ⟨js, hjs, hpw, -, -⟩ := hl.2
    refine ⟨fun j hj hz => ⟨cu j hj hz, cv j hj hz⟩, [j₀], fun j => ⟨fun h => ?_, fun h => ?_⟩,
      List.pairwise_singleton _ _, fun j h => ?_, by simp [jetSigns, hj₀, hdown]⟩
    · obtain rfl := List.mem_singleton.1 h
      exact ⟨hj, rfl, hu, hv⟩
    · by_contra hne
      rw [List.mem_singleton] at hne
      have hx := fst_ne_of_pairwise_fst_lt hpw
        ((hjs j).2 ⟨h.1, h.2.1, hu0.trans h.2.2.1, h.2.2.2.trans hv1⟩) ((hjs _).2 hmem) hne
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · exact hfree j h.1 h.2.1 h.2.2.1.le hlt
      · exact hfree' j h.1 h.2.1 hgt h.2.2.2.le
    · obtain rfl := List.mem_singleton.1 h
      exact hdown.ne
  refine ⟨u, v, hu0, hu, hv, hv1, ?_⟩
  set h := fun s => (T.circle i (τ₀ + s)).2.2 with hh
  have hh0 : h 0 = p.2.2 := by simp [hh, hp]
  have hcont : Continuous fun s => T.circle i (τ₀ + s) :=
    (T.circle_contDiff i).continuous.comp (continuous_const.add continuous_id)
  have hhc : Continuous h := continuous_snd.comp (continuous_snd.comp hcont)
  have hbox : ∀ s, h s ∈ Icc 0 T.height := fun s =>
    ⟨(T.height_circle_mem_Ioo i _).1.le, (T.height_circle_mem_Ioo i _).2.le⟩
  have hs : ∀ᶠ s in 𝓝 (0 : ℝ), (deriv (T.circle i) (τ₀ + s)).2.2 < 0 ∧
      u < (T.circle i (τ₀ + s)).1 ∧ (T.circle i (τ₀ + s)).1 < v ∧
      T.IsLevelWord 0 u (h s) L ∧ T.IsLevelWord v T.width (h s) R ∧
      T.IsLevelWord u v (h s) [true] := by
    have hd : Continuous fun s => (deriv (T.circle i) (τ₀ + s)).2.2 :=
      continuous_snd.comp (continuous_snd.comp
        (((contDiff_infty_iff_deriv.1 (T.circle_contDiff i)).2).continuous.comp
          (continuous_const.add continuous_id)))
    have ht : Tendsto h (𝓝 0) (𝓝 p.2.2) := by rw [← hh0]; exact hhc.tendsto 0
    have hx : Tendsto (fun s => (T.circle i (τ₀ + s)).1) (𝓝 0) (𝓝 p.1) := by
      simpa [hp, Function.comp_def] using (continuous_fst.comp hcont).tendsto 0
    filter_upwards [hd.continuousAt.eventually_lt_const (by simpa using hdown),
      hx.eventually (eventually_gt_nhds hu), hx.eventually (eventually_lt_nhds hv),
      ht.eventually wu.eventually_nhds, ht.eventually wv.eventually_nhds,
      ht.eventually wm.eventually_nhds] with s e1 e2 e3 e4 e5 e6
    exact ⟨e1, e2, e3, e4 (hbox s), e5 (hbox s), e6 (hbox s)⟩
  obtain ⟨δ, hδ, hsδ⟩ := Metric.eventually_nhds_iff.1 hs
  filter_upwards [Ioo_mem_nhdsGT hδ] with ρ hρ
  have hin : ∀ s, |s| ≤ ρ → dist s (0 : ℝ) < δ := fun s hs => by
    rw [Real.dist_eq, sub_zero]; exact hs.trans_lt hρ.2
  refine ⟨fun s hs => ⟨(hsδ (hin s hs)).1, (hsδ (hin s hs)).2.1, (hsδ (hin s hs)).2.2.1⟩,
    fun z hz => ?_⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, |s| ≤ ρ ∧ h s = z := by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (by linarith [hρ.1] : -ρ ≤ ρ) hhc.continuousOn
      (by simpa [hh, sub_eq_add_neg] using hz : z ∈ Icc (h ρ) (h (-ρ)))
    exact ⟨s, abs_le.2 hs, e⟩
  obtain ⟨-, e2, e3, e4, e5, e6⟩ := hsδ (hin s hs)
  refine ⟨e4, e5, e6.1, fun j hj => ⟨s, hs, ?_⟩⟩
  obtain ⟨q, hq⟩ := ncard_eq_one.1 (e6.2.ncard_levelJets.trans rfl)
  have hjs : (T.circle i (τ₀ + s), deriv (T.circle i) (τ₀ + s)) ∈ T.levelJets u v (h s) :=
    ⟨Or.inr ⟨i, _, rfl⟩, rfl, e2, e3⟩
  rw [hq, mem_singleton_iff] at hj hjs
  rw [hj, hjs]

end Kontsevich.Insertion
