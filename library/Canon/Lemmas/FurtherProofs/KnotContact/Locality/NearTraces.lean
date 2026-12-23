/-
The boundaries of discs for structures near a given one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscOfEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Trace
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CylinderWords

/-!
# Near structures have near boundaries

A sequence of discs for structures that converge has a subsequence that converges to a building of
discs for the limit.  So for near structures the boundary of each disc is near that of a building.

## Main results

* `KnotContact.StructureTendsto.eventually_exists_isTrace`
-/

open Set Filter Bornology

noncomputable section

namespace KnotContact

open Compactness

section List

variable {α : Type*} {f : α → ℝ}

/-- In a list in the order of `f` the members with the least value come first. -/
private theorem filter_append_filter {m : ℝ} {l : List α} (hl : l.Pairwise fun i j => f i ≤ f j)
    (hm : ∀ i ∈ l, m ≤ f i) : (l.filter fun i => f i = m) ++ (l.filter fun i => f i ≠ m) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : f a = m
    · simpa [ha] using ih hl.2 fun i hi => hm i (List.mem_cons_of_mem _ hi)
    · have h1 : ∀ i ∈ a :: l, f i ≠ m := fun i hi => by
        have h2 : f a ≤ f i := by
          rcases List.mem_cons.1 hi with rfl | hi
          exacts [le_rfl, hl.1 i hi]
        exact (((hm a List.mem_cons_self).lt_of_ne' ha).trans_le h2).ne'
      rw [List.filter_eq_nil_iff.2 (by simpa using h1), List.nil_append,
        List.filter_eq_self.2 (by simpa using h1)]

/-- A list in the order of `f` is put together from the parts where `f` has one value. -/
private theorem flatten_filter {k : ℕ} {z : Fin k → ℝ} (hz : StrictMono z) {l : List α}
    (hl : l.Pairwise fun i j => f i ≤ f j) (hlz : ∀ i ∈ l, ∃ j, f i = z j) :
    (List.ofFn fun j => l.filter fun i => f i = z j).flatten = l := by
  induction k generalizing l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => (hlz i hi).choose.elim0
    simp
  | succ k ih =>
    have h1 := filter_append_filter hl (m := z 0) fun i hi => by
      obtain ⟨j, hj⟩ := hlz i hi
      exact (hz.monotone (Fin.zero_le j)).trans hj.ge
    have h2 := ih (hz.comp (Fin.strictMono_succ)) (hl.filter (fun i => f i ≠ z 0)) fun i hi => by
      obtain ⟨hi, hi'⟩ := List.mem_filter.1 hi
      obtain ⟨j, hj⟩ := hlz i hi
      have hj0 : j ≠ 0 := by
        rintro rfl
        simp [hj] at hi'
      exact ⟨j.pred hj0, by simpa using hj⟩
    rw [List.ofFn_succ, List.flatten_cons]
    conv_rhs => rw [← h1, ← h2]
    congr 3
    funext j
    rw [List.filter_filter]
    refine List.filter_congr fun i _ => ?_
    have h3 : z j.succ ≠ z 0 := hz.injective.ne (Fin.succ_ne_zero j)
    by_cases h4 : f i = z j.succ
    · simp [h4, h3]
    · simp [h4]

end List

variable {L : Set Phase} {R : ℝ}

/-- The ends of a chord. -/
private def edges (c : Chord L) : Set Phase :=
  {c.start, reebFlow c.length c.start}

private theorem map_snd_ne_zero (c : Chord L × Bool) (z : ℂ) :
    ((chordCylinders L).map c z).2 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (c.1.norm_start ▸ one_ne_zero))

/-- The edges of the cylinder over a chord lie over its ends. -/
private theorem unitCovector_map (c : Chord L) {a : ℝ} (ha : a ≠ 0) :
    unitCovector ((chordCylinders L).map (c, false) a) =
      if 0 < a then c.start else reebFlow c.length c.start := by
  have h1 : halfLog (a : ℂ) = Complex.log a :=
    halfLog_eq_log (by simp [upperHalf]) (Complex.ofReal_ne_zero.2 ha)
  have h2 : unitCovector (flowCylinder c.start c.length (Complex.log a)) =
      reebFlow ((Complex.log a).im / Real.pi * c.length) c.start := by
    simp only [unitCovector, flowCylinder, reebFlow, norm_smul, c.norm_start, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne',
      one_smul]
  change unitCovector (flowCylinder c.start c.length (halfLog a)) = _
  rw [h1, h2, Complex.log_im]
  split_ifs with h
  · rw [Complex.arg_ofReal_of_nonneg h.le]
    simp [reebFlow]
  · rw [Complex.arg_ofReal_of_neg ((not_lt.1 h).lt_of_ne ha), div_self Real.pi_ne_zero, one_mul]

/-- A map that is near a cylinder has edges near the ends of the chord. -/
private theorem exists_dist_le {u : ℂ → Phase} {c : Chord L × Bool} (hc : c.2 = false) {a x s : ℝ}
    (hs : 0 < s) (hax : a ≠ x) {η : ℝ}
    (h : relDist (u a) (scaleFibre s ((chordCylinders L).map c (a - x))) ≤ η) :
    ∃ y ∈ edges c.1, dist (unitCovector (u a)) y ≤ 2 * η := by
  obtain ⟨c, b⟩ := c
  obtain rfl : b = false := hc
  refine ⟨_, ?_, (dist_unitCovector_le_relDist (smul_ne_zero hs.ne' (map_snd_ne_zero _ _))).trans
    (mul_le_mul_of_nonneg_left h zero_le_two)⟩
  rw [unitCovector_scaleFibre hs, ← Complex.ofReal_sub, unitCovector_map c (sub_ne_zero.2 hax)]
  split_ifs
  exacts [mem_insert _ _, mem_insert_of_mem _ rfl]

variable {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase} {R' : ℝ}

/-- The limits of targets of structures that converge. -/
private theorem mem_cylindricalTargets (hJ : StructureTendsto R' J J₀) {T : ℕ → Target}
    (hT : ∀ n, T n ∈ cylindricalTargets (J n)) {T' : Target} (h : TendstoTarget T T') :
    T' ∈ cylindricalTargets J₀ := by
  have h1 := hJ.tendstoTarget hT (T' := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  exact ⟨fun x hx => tendsto_nhds_unique
      (h.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (h1.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩),
    fun x hx => tendsto_nhds_unique
      (h.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (h1.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)⟩

private theorem snd_eq_false {c : Chord L × Bool} (h : 0 < (chordCylinders L).action c) :
    c.2 = false := by
  obtain ⟨c, b⟩ := c
  cases b
  · rfl
  · exact absurd h (neg_neg_of_pos c.length_pos).not_gt

private theorem norm_ofReal_sub (a b : ℝ) : ‖(a : ℂ) - b‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **The boundaries of the curves of a cluster are near that of its building.** -/
theorem exists_isTrace_of_isBuilding {𝒯 : Set Target} (hJ : StructureTendsto R' J J₀)
    (hJn : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀) (hL : IsLagrangianCone L)
    (hnd : ∀ c : Chord L, c.IsNondegenerate) {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase}
    {x ρ : ℕ → ℝ} {c : Chord L × Bool} {p r : ℕ → κ → ℝ} {e : κ → Chord L × Bool}
    (hb : IsBuilding 𝒯 L R (chordCylinders L) T u x ρ c p r e)
    (hT : ∀ n, T n ∈ cylindricalTargets (J n)) (hc : c.2 = false) (he : ∀ i, (e i).2 = false)
    {l : List κ} (hl : ∀ i, i ∈ l) (hlp : ∀ᶠ n in atTop, l.Pairwise fun i j => p n i < p n j) :
    ∃ B, IsTrace J₀ c.1 (l.map fun i => (e i).1) B ∧ ∀ δ > 0, ∀ᶠ n in atTop, ∀ a : ℝ,
      |a - x n| ≤ ρ n → (∀ i, r n i ≤ |a - p n i|) →
        ∃ y ∈ B, dist (unitCovector (u n a)) y < δ := by
  induction hb with
  | @cylinder κ T u x ρ c p r e hcl i eq end_eq near =>
    obtain ⟨n, hn⟩ := hlp.exists
    have hl1 : l = [i] := by
      cases l with
      | nil => exact absurd (hl i) List.not_mem_nil
      | cons j l =>
        rw [List.pairwise_cons] at hn
        rw [eq j, List.eq_nil_iff_forall_not_mem.2 fun k hk => (hn.1 k hk).ne (by rw [eq j, eq k])]
    subst hl1
    refine ⟨edges c.1, ?_, fun δ hδ => ?_⟩
    · simpa [edges, end_eq] using IsTrace.chord (J := J₀) c.1
    have hδ4 : 0 < δ / 4 := by positivity
    filter_upwards [near _ hδ4, hcl.top 2 one_le_two _ hδ4, hcl.inside i 2] with
      n ⟨s, hs, h1⟩ ⟨s', hs', h2⟩ h3 a ha hr
    have hri := hcl.size_pos n i
    have hρ := hcl.radius_pos n
    have h4 := abs_sub_le a (x n) (p n i)
    rw [abs_sub_comm (x n)] at h4
    obtain ha' | ha' := le_total |a - x n| (ρ n / 2)
    · have h5 : a ≠ p n i := fun h => by
        have := hr i
        rw [h, sub_self, abs_zero] at this
        linarith
      obtain ⟨y, hy, hy'⟩ := exists_dist_le hc hs h5 (h1 a (by simp [upperHalf])
        (by rw [norm_ofReal_sub]; exact hr i) (by rw [norm_ofReal_sub]; linarith))
      exact ⟨y, hy, by linarith⟩
    · have h5 : a ≠ x n := fun h => by
        rw [h, sub_self, abs_zero] at ha'
        linarith
      obtain ⟨y, hy, hy'⟩ := exists_dist_le hc hs' h5 (h2 a (by simp [upperHalf])
        (by rwa [norm_ofReal_sub]) (by rw [norm_ofReal_sub]; linarith))
      exact ⟨y, hy, by linarith⟩
  | @disc κ T u x ρ c p r e hcl y σ s t T' mem Z e' w hlim f hf hpos hends ih =>
    set q := Z.orderEmbOfFin rfl with hq
    have hqZ (j) : q j ∈ Z := Z.orderEmbOfFin_mem rfl j
    have hT1 (n) : (T n).scale (s n)⁻¹ ∈ cylindricalTargets (J n) :=
      (isFamily_cylindricalTargets (hJn n)).scale_mem _ (hT n) _ (inv_pos.2 (hlim.scale_pos n).2)
    have he' (j) : (e' (q j)).2 = false := by
      refine snd_eq_false ((hpos _ (hqZ j)).resolve_right ?_)
      rintro ⟨i, -, hi⟩
      simp only [chordCylinders, he i, cond_false] at hi
      exact hi.not_gt (e i).1.length_pos
    have hlf : l.Pairwise fun i j => f i ≤ f j := by
      have hf' (i) := (hends _ (hf i)).isCluster.tendsto_point hlim.tendsto_radius ⟨i, rfl⟩
      refine List.pairwise_iff_getElem.2 fun i j hi hj hij =>
        le_of_tendsto_of_tendsto (hf' _) (hf' _) (hlp.mono fun n hn => ?_)
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (List.pairwise_iff_getElem.1 hn i j hi hj hij).le _)
        (hlim.scale_pos n).1.le
    have key (j) : ∃ B, IsTrace J₀ (e' (q j)).1 ((l.filter fun i => f i = q j).map
        fun i => (e i).1) B ∧ ∀ δ > 0, ∀ᶠ n in atTop, ∀ a : ℝ, |a - q j| ≤ t n →
          (∀ i : {i // f i = q j}, r n i / σ n ≤ |a - (p n i - y n) / σ n|) →
            ∃ y' ∈ B, dist (unitCovector (scaleFibre (s n) (u n (y n + σ n * a)))) y' < δ := by
      have h0 : ∀ i ∈ l.filter fun i => f i = q j, f i = q j := fun i hi => by
        simpa using (List.mem_filter.1 hi).2
      have h1 := List.attachWith_map_subtype_val h0
      obtain ⟨B, hB, hB'⟩ := ih _ (hqZ j) hT1 (he' j) (fun i => he i)
        (l := (l.filter fun i => f i = q j).attachWith _ h0) (fun i => by
          rw [← List.mem_map_of_injective Subtype.val_injective, h1]
          simpa using ⟨hl i, i.2⟩) (hlp.mono fun n hn => (List.pairwise_map (f := Subtype.val)
            (R := fun i j => (p n i - y n) / σ n < (p n j - y n) / σ n)).1 (by
              rw [h1]
              exact (hn.filter _).imp fun h => div_lt_div_of_pos_right (sub_lt_sub_right h _)
                (hlim.scale_pos n).1))
      refine ⟨B, ?_, hB'⟩
      rw [← h1, List.map_map]
      exact hB
    choose B hB hB' using key
    have hdisc : IsDisc L J₀ q w (stripCylinder (c.1, false))
        fun j => stripCylinder ((e' (q j)).1, false) := by
      have h1 : ∀ {c : Chord L × Bool}, c.2 = false → c = (c.1, false) := fun h => Prod.ext rfl h
      simp only [← h1 hc, ← h1 (he' _)]
      refine HasCylinderEnds.isDisc (R := R) hJ₀ hL hnd
        (mem_cylindricalTargets hJ hT1 hlim.tendsto_target) q.strictMono ?_
      rw [Finset.image_orderEmbOfFin_univ]
      exact hlim.hasCylinderEnds
    have hqf (a) (ha : a ∈ Z) : ∃ j, a = q j := by
      rw [← Finset.mem_coe, ← Z.range_orderEmbOfFin rfl] at ha
      exact ha.imp fun _ => Eq.symm
    have htrace := IsTrace.disc hdisc hB
    have hlist := congrArg (List.map fun i => (e i).1)
      (flatten_filter q.strictMono hlf fun i _ => hqf _ (hf i))
    rw [List.map_flatten, List.map_ofFn] at hlist
    refine ⟨_, hlist ▸ htrace, fun δ hδ => ?_⟩
    have hδ4 : 0 < δ / 4 := by positivity
    filter_upwards [hlim.near _ hδ4, eventually_all.2 fun j => hB' j δ hδ] with n h1 h2 a ha hr
    obtain ⟨hσ, hs⟩ := hlim.scale_pos n
    have ha' : y n + σ n * ((a - y n) / σ n) = a := by
      rw [mul_div_cancel₀ _ hσ.ne', add_sub_cancel]
    have haC : (y n : ℂ) + σ n * ((a - y n) / σ n : ℝ) = a := by exact_mod_cast ha'
    set b := (a - y n) / σ n with hb
    by_cases hb' : ∃ j, |b - q j| ≤ t n
    · obtain ⟨j, hj⟩ := hb'
      obtain ⟨y', hy, hy'⟩ := h2 j b hj fun i => by
        rw [hb, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hσ]
        exact div_le_div_of_nonneg_right (hr i) hσ.le
      rw [unitCovector_scaleFibre hs, haC] at hy'
      exact ⟨y', Or.inr (mem_iUnion.2 ⟨j, hy⟩), hy'⟩
    · push Not at hb'
      have h3 : ∀ z ∈ Z, t n < ‖(b : ℂ) - z‖ := fun z hz => by
        obtain ⟨j, rfl⟩ := hqf z hz
        rw [norm_ofReal_sub]
        exact hb' j
      have h4 : ∀ z ∈ Z, (b : ℂ) ≠ z := fun z hz h => by
        have := h3 z hz
        rw [h, sub_self, norm_zero] at this
        exact this.not_gt ((hends z hz).isCluster.radius_pos n)
      have h5 := h1 b (by simp [upperHalf]) (by rwa [haC, norm_ofReal_sub]) fun z hz => (h3 z hz).le
      rw [haC] at h5
      have h6 := dist_unitCovector_le_relDist (x := scaleFibre (s n) (u n a))
        (hlim.hasCylinderEnds.mapsTo ⟨h4, by simp [upperHalf]⟩)
      rw [unitCovector_scaleFibre hs] at h6
      exact ⟨_, Or.inl ⟨b, fun j hj => h4 _ (hqZ j) (congrArg _ hj), rfl⟩, by linarith⟩

/-- The ends of the chords of a building are limits of its boundary. -/
private theorem edges_subset_closure {c : Chord L} {l : List (Chord L)} {B : Set Phase}
    (h : IsTrace J₀ c l B) : edges c ⊆ closure B ∧ ∀ e ∈ l, edges e ⊆ closure B := by
  induction h with
  | chord c => exact ⟨subset_closure, fun e he => by
      rw [List.mem_singleton.1 he]
      exact subset_closure⟩
  | @disc c k x e u l B hu _ ih =>
    refine ⟨?_, fun e' he' => ?_⟩
    · obtain ⟨s, hs, hlim⟩ := exists_tendsto_relDist hu.asymptotic_top
      have h1 : Tendsto (fun a : ℝ => (a : ℂ)) (cobounded ℝ) (cobounded ℂ ⊓ 𝓟 upperHalf) :=
        tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1
          (tendsto_norm_cobounded_atTop.congr fun a => (Complex.norm_real a).symm),
          tendsto_principal.2 (.of_forall fun a => by simp [upperHalf])⟩
      have h2 := (tendsto_relDist_map hlim (by simpa using tendsto_log_infinity) (by
        filter_upwards [mem_inf_of_right (mem_principal_self _),
          (eventually_ne_cobounded ((0 : ℝ) : ℂ)).filter_mono inf_le_left] with z h1 h2
            using ⟨h1, h2⟩)).comp h1
      have key {F : Filter ℝ} [F.NeBot] {y : Phase} (hF : F ≤ cobounded ℝ)
          (hy : ∀ᶠ a : ℝ in F, unitCovector ((chordCylinders L).map (c, false) a) = y) :
          y ∈ closure ({y | ∃ s : ℝ, (∀ i, s ≠ x i) ∧ unitCovector (u s) = y} ∪ ⋃ i, B i) := by
        refine mem_closure_of_tendsto (f := fun a : ℝ => unitCovector (u a)) (b := F) ?_ ?_
        · rw [tendsto_iff_dist_tendsto_zero]
          have h3 := (h2.mono_left hF).const_mul 2
          rw [mul_zero] at h3
          refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h3
          filter_upwards [hy] with a ha
          rw [← ha, ← unitCovector_scaleFibre hs ((chordCylinders L).map _ _)]
          simpa using dist_unitCovector_le_relDist (x := u a)
            (y := scaleFibre s ((chordCylinders L).map (c, false) a))
            (smul_ne_zero hs.ne' (map_snd_ne_zero _ _))
        · filter_upwards [eventually_all.2 fun i => (eventually_ne_cobounded (x i)).filter_mono hF]
            with a ha using Or.inl ⟨a, ha, rfl⟩
      rintro y (rfl | rfl)
      · refine key IsOrderBornology.atTop_le_cobounded ?_
        filter_upwards [eventually_gt_atTop 0] with a ha
        rw [unitCovector_map c ha.ne', if_pos ha]
      · refine key IsOrderBornology.atBot_le_cobounded ?_
        filter_upwards [eventually_lt_atBot 0] with a ha
        rw [unitCovector_map c ha.ne, if_neg ha.not_gt]
    · obtain ⟨l', hl', he'⟩ := List.mem_flatten.1 he'
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl'
      exact ((ih i).2 e' he').trans (closure_mono (subset_union_of_subset_right
        (subset_iUnion B i) _))

/-- **The boundaries of discs for near structures are near those of buildings.** -/
theorem StructureTendsto.eventually_exists_isTrace {L : Set Phase} {R : ℝ}
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R) (hJ : StructureTendsto R J J₀)
    (hJn : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (h : IsSetting {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)} L R
      (chordCylinders L)) (hnd : ∀ c : Chord L, c.IsNondegenerate) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (c : Chord L) (k : ℕ) (x : Fin k → ℝ) (e : Fin k → Chord L) (u : ℂ → Phase),
      IsDisc L (J n) x u (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
        ∃ B, IsTrace J₀ c (List.ofFn e) B ∧
          ∀ s : ℝ, (∀ i, s ≠ x i) → ∃ y ∈ B, dist (unitCovector (u s)) y < δ := by
  have hfin : Finite (Chord L) := by
    have := h.finite
    exact .of_injective (fun c : Chord L => (c, false)) fun _ _ h => (Prod.ext_iff.1 h).1
  set T : ℕ → Target := fun n => ⟨J n, fun x => ‖x.2‖⁻¹⟩
  have hT (n) : T n ∈ cylindricalTargets (J n) := ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hends {n k : ℕ} {c : Chord L} {x : Fin k → ℝ} {e : Fin k → Chord L} {u : ℂ → Phase}
      (hu : IsDisc L (J n) x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false)) :
      ∃ e' : ℝ → Chord L × Bool, (∀ i, e' (x i) = (e i, false)) ∧
        HasCylinderEnds (T n) L R (chordCylinders L) (Finset.univ.image x) (c, false) e' u := by
    have he (i) : Function.extend x (fun i => (e i, false)) (fun _ => (c, false)) (x i) =
        (e i, false) := hu.strictMono.injective.extend_apply _ _ i
    exact ⟨_, he, hasCylinderEnds_of_isDisc (hT n) hR h₀ (fun x hx hRx v => by
      rw [hJ.far n x hx hRx.le, hstd x hx hRx]) hu he⟩
  -- the number of punctures is bounded
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ (n : ℕ) (c : Chord L) (k : ℕ) (x : Fin k → ℝ) (e : Fin k → Chord L)
      (u : ℂ → Phase), IsDisc L (J n) x u (stripCylinder (c, false))
        (fun i => stripCylinder (e i, false)) → k ≤ K := by
    obtain ⟨M, hM⟩ := (finite_range (Chord.length (L := L))).bddAbove
    obtain ⟨M', hM'⟩ := (finite_range fun c : Chord L => c.length⁻¹).bddAbove
    rw [mem_upperBounds, forall_mem_range] at hM hM'
    obtain ⟨K, hK⟩ := exists_nat_ge (M' * M)
    refine ⟨K, fun n c k x e u hu => ?_⟩
    obtain ⟨e', he', hu'⟩ := hends hu
    have h1 := hu'.sum_action_le h (Or.inr ⟨n, hT n⟩)
    rw [Finset.sum_image hu.strictMono.injective.injOn] at h1
    simp only [he'] at h1
    have h2 : (0 : ℝ) ≤ M' := (inv_pos.2 c.length_pos).le.trans (hM' c)
    have h3 : (k : ℝ) ≤ ∑ i, M' * (e i).length := by
      simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => M' * (e i).length) 1 fun i _ =>
        (inv_mul_cancel₀ (e i).length_pos.ne').ge.trans
          (mul_le_mul_of_nonneg_right (hM' (e i)) (e i).length_pos.le)
    rw [← Finset.mul_sum] at h3
    exact_mod_cast (h3.trans (mul_le_mul_of_nonneg_left h1 h2)).trans
      ((mul_le_mul_of_nonneg_left (hM c) h2).trans hK)
  suffices H : ∀ (c : Chord L) (k : ℕ) (e : Fin k → Chord L), ∀ᶠ n in atTop,
      ∀ (x : Fin k → ℝ) (u : ℂ → Phase), IsDisc L (J n) x u (stripCylinder (c, false))
        (fun i => stripCylinder (e i, false)) → ∃ B, IsTrace J₀ c (List.ofFn e) B ∧
          ∀ s : ℝ, (∀ i, s ≠ x i) → ∃ y ∈ B, dist (unitCovector (u s)) y < δ by
    filter_upwards [eventually_all.2 fun c => eventually_all.2 fun k : Fin (K + 1) =>
      eventually_all.2 fun e => H c k e] with n hn c k x e u hu
    exact hn c ⟨k, Nat.lt_succ_of_le (hK n c k x e u hu)⟩ e x u hu
  intro c k e
  by_contra hne
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
  push Not at hbad
  choose x u hu hbad using hbad
  choose e' he' hu' using fun n => hends (hu n)
  have hN (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  choose ρ' r' hρ' hr' _ _ _ htop _ hnear _ using fun n => (hu' n).exists_radii (hN n)
  obtain ⟨ρ, r, hcl, hρr⟩ := IsCluster.of_isDisc_of_le
    (N := fun n => max (n + 1) (max (ρ' n) (r' n)⁻¹))
    (𝒯 := {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)})
    (fun n => Or.inr ⟨φ n, hT _⟩) (fun n => (hu n).strictMono) he' hu' fun n => le_max_left _ _
  obtain ⟨ψ, hψ, hb⟩ := hcl.exists_isBuilding h c.length_pos fun i => (e i).length_pos
  obtain ⟨B, hB, hB'⟩ := exists_isTrace_of_isBuilding (hJ.comp (hφ.comp hψ).tendsto_atTop)
    (fun n => hJn _) hJ₀ h.isLagrangianCone hnd hb (fun n => hT _) rfl (fun _ => rfl)
    (l := List.finRange k) List.mem_finRange
    (.of_forall fun n => (List.pairwise_lt_finRange k).imp fun h => (hu _).strictMono h)
  replace hB : IsTrace J₀ c (List.ofFn e) B := List.ofFn_eq_map ▸ hB
  obtain ⟨hcB, heB⟩ := edges_subset_closure hB
  have hlim : ∀ᶠ n : ℕ in atTop, 2 * ((n : ℝ) + 1)⁻¹ < δ / 2 := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    simp only [one_div, mul_zero] at h1
    exact h1.eventually_lt_const (half_pos hδ)
  obtain ⟨n, hn, hn'⟩ := ((hB' δ hδ).and (hψ.tendsto_atTop.eventually hlim)).exists
  obtain ⟨a, ha, hfar⟩ := hbad (ψ n) B hB
  have key {e : Chord L} (he : edges e ⊆ closure B) {b s : ℝ} (hs : 0 < s) (hab : a ≠ b)
      (h1 : relDist (u (ψ n) a) (scaleFibre s ((chordCylinders L).map (e, false) (a - b))) ≤
        ((ψ n : ℝ) + 1)⁻¹) : False := by
    obtain ⟨y, hy, hy'⟩ := exists_dist_le rfl hs hab h1
    obtain ⟨y', hyB, hyy'⟩ := Metric.mem_closure_iff.1 (he hy) (δ / 2) (half_pos hδ)
    linarith [hfar y' hyB, dist_triangle (unitCovector (u (ψ n) a)) y y']
  obtain ⟨h1, h2⟩ := hρr (ψ n)
  have hN1 : (1 : ℝ) ≤ (ψ n : ℝ) + 1 := le_add_of_nonneg_left (ψ n).cast_nonneg
  by_cases h3 : |a| ≤ ρ (ψ n)
  · by_cases h4 : ∀ i, r (ψ n) i ≤ |a - x (ψ n) i|
    · obtain ⟨y, hy, hy'⟩ := hn a (by simpa using h3) h4
      exact (hfar y hy).not_gt hy'
    · push Not at h4
      obtain ⟨i, hi⟩ := h4
      obtain ⟨s, hs, h5⟩ := hnear (ψ n) _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      refine key (heB (e i) (by simp)) hs (ha i) ?_
      rw [← he' (ψ n)]
      refine h5 a (by simp [upperHalf]) (by exact_mod_cast ha i) ?_
      rw [norm_ofReal_sub]
      exact (hi.le.trans (h2 i)).trans ((inv_le_of_inv_le₀ (hr' _)
        ((le_max_right _ _).trans (le_max_right _ _))).trans (le_mul_of_one_le_left (hr' _).le hN1))
  · push Not at h3
    obtain ⟨s, hs, h5⟩ := htop (ψ n)
    refine key hcB (b := 0) hs ?_ ?_
    · rintro rfl
      rw [abs_zero] at h3
      exact h3.not_gt (hcl.radius_pos _)
    · rw [Complex.ofReal_zero, sub_zero]
      refine h5 a (by simp [upperHalf]) ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (div_le_self ((hN _).le.trans (hρ' _)) hN1).trans
        (((le_max_left _ _).trans ((le_max_right _ _).trans h1)).trans h3.le)

end KnotContact
