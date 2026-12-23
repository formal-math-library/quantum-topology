/-
Every component of a drawn diagram runs through a cut.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Combinatorial.InsertMarks

/-!
# The components of a drawn diagram

The highest and the lowest point of a closed component of a tangle that a diagram draws are
singular points of two different levels, so a cut passes between them and the component runs
through a point of this cut.

## Main statements

* `Kontsevich.ParenthesizedDiagram.Draws.walk_ne_nil`.
-/

open Set Filter Topology Autonomous.WordCat TangleB

namespace Kontsevich

namespace Plat

variable {k : ℕ} {T : TangleB 0 k}

/-- The points of a regular level are told apart by their places from the left. -/
theorem eq_of_ncard_left_eq {z : ℝ} {l : List Bool} (hl : T.IsLevelWord 0 T.width z l)
    {p q : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) (hq : q ∈ T.carrier) (hpz : p.2.2 = z)
    (hqz : q.2.2 = z)
    (h : {r ∈ T.carrier | r.2.2 = z ∧ r.1 < p.1}.ncard =
      {r ∈ T.carrier | r.2.2 = z ∧ r.1 < q.1}.ncard) : p = q := by
  obtain ⟨js, hjs, hpw, -, -⟩ := hl.2
  have hmem : ∀ r ∈ T.carrier, r.2.2 = z → ∃ j ∈ js, j.1 = r := by
    intro r hr hrz
    rw [carrier_eq_image_jets] at hr
    obtain ⟨j, hj, rfl⟩ := hr
    exact ⟨j, (hjs j).2 ⟨hj, hrz, (T.fst_mem_Ioo_of_mem_jets hj).1,
      (T.fst_mem_Ioo_of_mem_jets hj).2⟩, rfl⟩
  have hfin : {r ∈ T.carrier | r.2.2 = z}.Finite := by
    refine ((js.map Prod.fst).finite_toSet).subset fun r hr => ?_
    obtain ⟨j, hj, rfl⟩ := hmem r hr.1 hr.2
    exact List.mem_map.2 ⟨j, hj, rfl⟩
  have key : ∀ {p q : ℝ × ℝ × ℝ}, p ∈ T.carrier → p.2.2 = z → p.1 < q.1 →
      {r ∈ T.carrier | r.2.2 = z ∧ r.1 < p.1}.ncard <
        {r ∈ T.carrier | r.2.2 = z ∧ r.1 < q.1}.ncard := by
    intro p q hp hpz hlt
    refine Set.ncard_lt_ncard ?_ (hfin.subset fun r hr => ⟨hr.1, hr.2.1⟩)
    rw [Set.ssubset_iff_of_subset
      fun r (hr : r ∈ {r ∈ T.carrier | r.2.2 = z ∧ r.1 < p.1}) =>
        show r ∈ {r ∈ T.carrier | r.2.2 = z ∧ r.1 < q.1} from ⟨hr.1, hr.2.1, hr.2.2.trans hlt⟩]
    exact ⟨p, ⟨hp, hpz, hlt⟩, fun hr => lt_irrefl _ hr.2.2⟩
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hlt
  · exact absurd h (key hp hpz hlt).ne
  · obtain ⟨j, hj, rfl⟩ := hmem p hp hpz
    obtain ⟨j', hj', rfl⟩ := hmem q hq hqz
    by_contra hne
    exact fst_ne_of_pairwise_fst_lt hpw hj hj' (fun e => hne (congrArg Prod.fst e)) heq
  · exact absurd h (key hq hqz hlt).ne'

end Plat

namespace ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k} {T : TangleB 0 k}

/-- **Every component runs through a cut.** -/
theorem Draws.walk_ne_nil (hT : D.Draws T) (c : Fin k) : D.walk c ≠ [] := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  intro hnil
  set h : ℝ → ℝ := fun t => (T.circle c t).2.2 with hdef
  have hcont : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_snd.comp (contDiff_snd.comp (T.circle_contDiff c))
  have hper : Function.Periodic h 1 := fun t => by
    simp only [hdef]
    rw [T.circle_periodic c t]
  have hmem : ∀ t, T.circle c t ∈ T.carrier := fun t => by
    rw [carrier_eq_image_jets]
    exact ⟨_, Or.inr ⟨c, t, rfl⟩, rfl⟩
  -- a highest and a lowest point
  obtain ⟨tM, -, htM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.2 zero_le_one) hcont.continuous.continuousOn
  obtain ⟨tm, -, htm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hcont.continuous.continuousOn
  have hred : ∀ t, ∃ u ∈ Icc (0 : ℝ) 1, h t = h u := fun t => by
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ zero_lt_one t
    exact ⟨u, Ico_subset_Icc_self hu, he⟩
  have hmax : ∀ t, h t ≤ h tM := fun t => by
    obtain ⟨u, hu, he⟩ := hred t
    exact he ▸ htM hu
  have hmin : ∀ t, h tm ≤ h t := fun t => by
    obtain ⟨u, hu, he⟩ := hred t
    exact he ▸ htm hu
  have hcrit : ∀ t, deriv h t = 0 → (deriv (T.circle c) t).2.2 = 0 := by
    intro t ht
    have hd : HasDerivAt (T.circle c) (deriv (T.circle c) t) t :=
      ((T.circle_contDiff c).differentiable (by simp)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt h (deriv (T.circle c) t).2.2 t :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
    rw [← h2.deriv, ht]
  have hdM : deriv h tM = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hmax)
  have hdm : deriv h tm = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall hmin)
  -- a singular point is the node of its level, in a window between two cuts
  have hsing : ∀ t, deriv h t = 0 → ∃ j : Fin D.levels.length,
      z ((j : ℕ) + 1) < h t ∧ h t < z j ∧
        ∀ t', deriv h t' = 0 → z ((j : ℕ) + 1) < h t' → h t' < z j →
          T.circle c t' = T.circle c t := by
    intro t ht
    have hjet : ∀ u, (T.circle c u, deriv (T.circle c) u) ∈ T.jets := fun u => Or.inr ⟨c, u, rfl⟩
    obtain ⟨j, hj, hj1, hj2⟩ : ∃ j, j < D.levels.length ∧ z (j + 1) ≤ h t ∧ h t < z j := by
      by_contra hno
      push Not at hno
      have hall : ∀ j ≤ D.levels.length, h t < z j := by
        intro j hj
        induction j with
        | zero => exact (hout _ (hmem t)).2
        | succ j ih =>
          by_contra hle
          exact (ih (by omega)).not_ge (hno j (by omega) (not_lt.1 hle))
      exact (hout _ (hmem t)).1.not_gt (hall _ le_rfl)
    have hj1' : z (j + 1) < h t := by
      refine hj1.lt_of_ne fun he => ?_
      rcases Nat.lt_or_ge (j + 1) D.levels.length with hlt | hge
      · obtain ⟨hclear, js, hjs, -, hreg, -⟩ := (hlev ⟨j + 1, hlt⟩).1
        exact hreg _ ((hjs _).2 ⟨hjet t, he.symm, (T.fst_mem_Ioo_of_mem_jets (hjet t)).1,
          (T.fst_mem_Ioo_of_mem_jets (hjet t)).2⟩) (hcrit t ht)
      · have hjn : j + 1 = D.levels.length := by omega
        rw [hjn] at he
        exact ((hout _ (hmem t)).1.trans_eq he.symm).false
    refine ⟨⟨j, hj⟩, hj1', hj2, fun t' ht' h1 h2 => ?_⟩
    obtain ⟨zs, ws, -, hr, hf, hflat, ho⟩ := (hlev ⟨j, hj⟩).2.1
    -- there is one item in the window
    have hlen : zs.length ≤ 1 := by
      have hl := congrArg List.length hflat
      rw [List.length_flatten] at hl
      have hone : ws.map List.length = List.replicate ws.length 1 := by
        refine List.eq_replicate_iff.2 ⟨List.length_map _, fun x hx => ?_⟩
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        obtain ⟨y, -, hy⟩ := exists_of_forall₂_of_mem hf.flip hw
        obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 hy
        rfl
      rw [hone, List.sum_replicate, ← hf.length_eq] at hl
      have hle : (D.slab j D.levels[j]).toList.length ≤ 1 := by
        cases D.slab j D.levels[j] <;> simp
      simp only [smul_eq_mul, mul_one] at hl
      exact hl ▸ hle
    have hin : ∀ u, deriv h u = 0 → z (j + 1) < h u → h u < z j → h u ∈ zs := by
      intro u hu h1 h2
      by_contra hn
      obtain ⟨⟨l, hclear, js, hjs, -, hreg, -⟩, -⟩ := ho (h u) ⟨h1.le, h2.le⟩ hn
      exact hreg _ ((hjs _).2 ⟨hjet u, rfl, (T.fst_mem_Ioo_of_mem_jets (hjet u)).1,
        (T.fst_mem_Ioo_of_mem_jets (hjet u)).2⟩) (hcrit u hu)
    have hmemt := hin t ht hj1' hj2
    have hmemt' := hin t' ht' h1 h2
    have heq : h t' = h t := by
      match zs, hlen, hmemt, hmemt' with
      | [y], _, hy, hy' => rw [List.mem_singleton] at hy hy'; rw [hy, hy']
    obtain ⟨w, -, hitem⟩ := exists_of_forall₂_of_mem hf hmemt
    obtain ⟨s, ⟨-, x, -, -, hnode, hL, hR⟩, -⟩ := isItemAt_nil_iff.1 hitem
    obtain ⟨jsL, hjsL, -, hregL, -⟩ := hL
    obtain ⟨jsR, hjsR, -, hregR, -⟩ := hR
    have hx : ∀ u, deriv h u = 0 → h u = h t → (T.circle c u).1 = x := by
      intro u hu hhu
      rcases lt_trichotomy (T.circle c u).1 x with hlt | he | hgt
      · exact absurd (hcrit u hu) (hregL _ ((hjsL _).2
          ⟨hjet u, hhu, (T.fst_mem_Ioo_of_mem_jets (hjet u)).1, hlt⟩))
      · exact he
      · exact absurd (hcrit u hu) (hregR _ ((hjsR _).2
          ⟨hjet u, hhu, hgt, (T.fst_mem_Ioo_of_mem_jets (hjet u)).2⟩))
    have hproj : ∀ u, deriv h u = 0 → h u = h t → TangleB.proj (T.circle c u) = (x, h t) :=
      fun u hu hhu => Prod.ext (hx u hu hhu) hhu
    have hall : ∀ q g, T.IsNode q g → ∀ u v, deriv h u = 0 → deriv h v = 0 →
        TangleB.proj (T.circle c u) = q → TangleB.proj (T.circle c v) = q →
        T.circle c u = T.circle c v := by
      intro q g hg u v hu hv hqu hqv
      cases g with
      | box g =>
        obtain ⟨j₁, hj₁, j₂, hj₂, -, -, -, hall, hn₁, hn₂, -⟩ := hg
        rcases hall _ (hjet u) hqu with e | e
        · exact absurd (T.jets_ext (hjet u) hj₁ e ▸ hcrit u hu) hn₁
        · exact absurd (T.jets_ext (hjet u) hj₂ e ▸ hcrit u hu) hn₂
      | cup b =>
        obtain ⟨κ, p, -, -, -, -, -, -, hall⟩ := hg
        exact (hall _ (hjet u) hqu).trans (hall _ (hjet v) hqv).symm
      | cap b =>
        obtain ⟨κ, p, -, -, -, -, -, -, hall⟩ := hg
        exact (hall _ (hjet u) hqu).trans (hall _ (hjet v) hqv).symm
    exact hall _ _ hnode t' t ht' ht (hproj t' ht' heq) (hproj t ht rfl)
  obtain ⟨jM, hM1, hM2, huniqM⟩ := hsing tM hdM
  obtain ⟨jm, hm1, hm2, -⟩ := hsing tm hdm
  rcases eq_or_ne jm jM with rfl | hne
  · -- both in one window: all points would be one point
    have hflat : h tm = h tM := by
      rw [hdef]
      simp only
      rw [huniqM tm hdm hm1 hm2]
    have hconst : ∀ t, h t = h tM := fun t => le_antisymm (hmax t) (hflat ▸ hmin t)
    have hd0 : ∀ t, deriv h t = 0 := fun t => by
      rw [show h = fun _ => h tM from funext hconst, deriv_const]
    have e0 := huniqM 0 (hd0 0) (by rw [hconst]; exact hM1) (by rw [hconst]; exact hM2)
    have e1 := huniqM (1 / 2) (hd0 _) (by rw [hconst]; exact hM1) (by rw [hconst]; exact hM2)
    have := (T.circle_injective c c 0 ⟨le_rfl, one_pos⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
      (e0.trans e1.symm)).2
    norm_num at this
  -- a cut between them
  have hanti : ∀ a b : ℕ, a ≤ b → b ≤ D.levels.length → z b ≤ z a := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (hz b (Set.mem_Iio.2 (by omega))).le.trans (ih (by omega))
  have hlt : (jM : ℕ) < jm := by
    rcases Nat.lt_or_ge jM jm with h' | h'
    · exact h'
    · have hlt' : (jM : ℕ) ≥ jm + 1 := Nat.lt_of_le_of_ne h' (Fin.val_ne_of_ne hne)
      linarith [hanti _ _ hlt' jM.isLt.le, hmin tM]
  have hj : (jM : ℕ) + 1 < D.levels.length := by
    have := jm.isLt
    omega
  have hzm : h tm < z ((jM : ℕ) + 1) := hm2.trans_le (hanti _ _ hlt jm.isLt.le)
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := tm) (b := tM) hcont.continuous.continuousOn
    (show z ((jM : ℕ) + 1) ∈ uIcc (h tm) (h tM) from
      Icc_subset_uIcc ⟨hzm.le, hM1.le⟩)
  obtain ⟨hl, -, hlab⟩ := hlev ⟨(jM : ℕ) + 1, hj⟩
  set i : ℕ := {q ∈ T.carrier | q.2.2 = z ((jM : ℕ) + 1) ∧ q.1 < (T.circle c t).1}.ncard with hi
  obtain ⟨t₀, hsplit⟩ := (show Plat.IsPointAt T (z ((jM : ℕ) + 1)) c i from
    ⟨_, ⟨t, rfl⟩, ht, hi.symm⟩).exists_isMarkAt hl
  obtain ⟨L, R, s, hlR, hL, -⟩ := hsplit 0
  have hcut : ((jM : ℕ) + 1, i) ∈ Level.cutPoints D.dirs D.levels.length := by
    refine List.mem_flatMap.2
      ⟨_, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 ?_, rfl⟩⟩
    have := congrArg List.length hlR
    simp only [signs, List.length_map, List.length_append, List.length_cons] at this
    omega
  obtain ⟨w, hw, hiw⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 hcut)
  obtain ⟨c', rfl⟩ := (List.mem_ofFn' _ _).1 hw
  obtain ⟨p, ⟨t', rfl⟩, hpz, hcard⟩ := hlab c' i hiw
  have heq : T.circle c' t' = T.circle c t := Plat.eq_of_ncard_left_eq hl
    (by rw [carrier_eq_image_jets]; exact ⟨_, Or.inr ⟨c', t', rfl⟩, rfl⟩) (hmem t) hpz ht hcard
  obtain ⟨u, hu, hu'⟩ := (T.circle_periodic c).exists_mem_Ico₀ zero_lt_one t
  obtain ⟨v, hv, hv'⟩ := (T.circle_periodic c').exists_mem_Ico₀ zero_lt_one t'
  obtain ⟨rfl, -⟩ := T.circle_injective c' c v hv u hu (by rw [← hv', ← hu', heq])
  rw [hnil] at hiw
  exact List.not_mem_nil hiw

end ParenthesizedDiagram

end Kontsevich
