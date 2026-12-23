import Canon.Lemmas.Links2.RibbonSlices.Slices

/-!
# Strands of ribbon graphs

In general position the ribbons of a graph are strands: between two heights at which the rows change
each of them runs monotonically from the lower height to the upper one.

## Main definitions

* `Published2.RibbonSlices.IsRegularCurve`: ribbons are regular curves where not horizontal.
* `Published2.RibbonSlices.IsStrands`: strands over intervals of heights that are the ribbons.
* `Published2.RibbonSlices.IsTransverse`: ribbons behind one another are not parallel.

## Main statements

* `Published2.RibbonSlices.isVertical_iff`, `Published2.RibbonSlices.isPiece_crossing_iff`,
  `Published2.RibbonSlices.isPiece_cup_iff`, `Published2.RibbonSlices.isPiece_cap_iff`: vertical
  layers, crossings, minima and maxima by strands.
* `Published2.RibbonSlices.rows_iff_strands`: strands that meet in one point.
-/

open CategoryTheory RibbonGraphB Set Filter Topology

universe v u

namespace Published2.RibbonSlices

/-- Let a compact set be cut by each plane of a set of heights in the same number of points, which
differ in the second coordinate, and let its height be injective near each of them.  Then the points
taken in their order are continuous functions of the height. -/
theorem continuousOn_of_rows {n : ℕ} {Z : Set (ℝ × ℝ × ℝ)} {J : Set ℝ}
    {γ : Fin n → ℝ → ℝ × ℝ × ℝ} (hZ : IsCompact Z)
    (hγ : ∀ h ∈ J, ∀ p, p ∈ Z ∧ p.2.2 = h ↔ ∃ i, γ i h = p)
    (hlt : ∀ h ∈ J, StrictMono fun i => (γ i h).2.1)
    (hinj : ∀ p ∈ Z, p.2.2 ∈ J → ∃ N ∈ 𝓝 p, InjOn (fun q => q.2.2) (Z ∩ N)) (i : Fin n) :
    ContinuousOn (γ i) J := by
  intro h hh
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hJ : ∀ᶠ t in (𝒰 : Filter ℝ), t ∈ J := h𝒰 self_mem_nhdsWithin
  have hh' : Tendsto id (𝒰 : Filter ℝ) (𝓝 h) := h𝒰.trans nhdsWithin_le_nhds
  -- every strand converges to a point of the plane of height `h`
  have hlim (j : Fin n) : ∃ k, Tendsto (γ j) 𝒰 (𝓝 (γ k h)) := by
    obtain ⟨p, hp, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hZ (𝒰.map (γ j))
      (le_principal_iff.2 (hJ.mono fun t ht => ((hγ t ht _).2 ⟨j, rfl⟩).1))
    have hlim' : Tendsto (γ j) 𝒰 (𝓝 p) := hlim
    have hp2 : p.2.2 = h := by
      refine tendsto_nhds_unique ((continuous_snd.snd.tendsto p).comp hlim') (hh'.congr' ?_)
      exact hJ.mono fun t ht => ((hγ t ht _).2 ⟨j, rfl⟩).2.symm
    obtain ⟨k, rfl⟩ := (hγ h hh p).1 ⟨hp, hp2⟩
    exact ⟨k, hlim'⟩
  choose σ hσ using hlim
  have hmono : Monotone σ := by
    intro j k hjk
    refine (hlt h hh).le_iff_le.1 (le_of_tendsto_of_tendsto
      ((continuous_snd.fst.tendsto _).comp (hσ j)) ((continuous_snd.fst.tendsto _).comp (hσ k)) ?_)
    exact hJ.mono fun t ht => (hlt t ht).monotone hjk
  have hinj' : Function.Injective σ := by
    intro j k hjk
    by_contra hne
    obtain ⟨N, hN, hN'⟩ := hinj (γ (σ j) h) ((hγ h hh _).2 ⟨_, rfl⟩).1
      (by rw [((hγ h hh _).2 ⟨σ j, rfl⟩).2]; exact hh)
    obtain ⟨t, ⟨h1, h2⟩, ht⟩ := ((((hσ j).eventually_mem hN).and
      ((hσ k).eventually_mem (hjk ▸ hN))).and hJ).exists
    have e1 := (hγ t ht _).2 ⟨j, rfl⟩
    have e2 := (hγ t ht _).2 ⟨k, rfl⟩
    have := hN' ⟨e1.1, h1⟩ ⟨e2.1, h2⟩ (e1.2.trans e2.2.symm)
    exact hne ((hlt t ht).injective (congrArg (fun p => p.2.1) this))
  have hσ' := hmono.strictMono_of_injective hinj'
  have := hσ i
  rwa [le_antisymm hσ'.apply_le hσ'.le_apply] at this

variable {C : Type u} [Category.{v} C]

/-- The points `P i`, listed from left to right, are the points of the ribbons of the figure `T` in
the plane of height `h`, and have there the colours and directions listed in `w`. -/
structure IsRowOf (T : Figure C) (h : ℝ) (w : List (C × Bool)) (P : Fin w.length → ℝ × ℝ × ℝ) :
    Prop where
  height (i : Fin w.length) : (P i).2.2 = h
  strictMono : StrictMono fun i => (P i).2.1
  exists_mem (i : Fin w.length) : ∃ z ∈ T.1, z.1 = P i
  exists_eq : ∀ z ∈ T.1, z.1.2.2 = h → ∃ i, P i = z.1
  along : ∀ z ∈ T.1, ∀ i, z.1 = P i →
    z.2.2.2 = (w.get i).1 ∧ 0 < outward (w.get i).2 * z.2.1.2.2

/-- A direction that is not horizontal has a sign. -/
theorem exists_outward_mul_pos {x : ℝ} (hx : x ≠ 0) : ∃ ε, 0 < outward ε * x := by
  rcases lt_or_gt_of_ne hx with h | h
  exacts [⟨false, by simpa [outward] using h⟩, ⟨true, by simpa [outward] using h⟩]

/-- The sign of a direction is unique. -/
theorem eq_of_outward_mul_pos {x : ℝ} {ε δ : Bool} (h : 0 < outward ε * x)
    (h' : 0 < outward δ * x) : ε = δ := by
  cases ε <;> cases δ <;> simp [outward] at h h' ⊢ <;> linarith

/-- A row is a list of the points in which a plane cuts the ribbons. -/
theorem isRowAt_iff {T : Figure C} {h : ℝ} {w : List (C × Bool)} : IsRowAt T h w ↔
    (∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ h) ∧ ∃ P, IsRowOf T h w P := by
  rw [isRowAt_iff_exists]
  constructor
  · rintro ⟨hr, L, rfl, hL, hm⟩
    rw [List.pairwise_iff_get] at hL
    have key : ∀ z ∈ T.1, z.1.2.2 = h → ∃ k, ∃ ε, L.get k = ((z.1.1, z.1.2.1), z.2.2.2, ε) ∧
        0 < outward ε * z.2.1.2.2 := by
      rintro ⟨⟨x, y, t⟩, τ, n, X⟩ hz rfl
      obtain ⟨ε, hε⟩ := exists_outward_mul_pos (hr.1 _ hz rfl)
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 ((hm (x, y) X ε).2 ⟨τ, n, hz, hε⟩)
      exact ⟨k, ε, hk, hε⟩
    refine ⟨hr.2, fun i => ((L.get (i.cast (by simp))).1.1, (L.get (i.cast (by simp))).1.2, h),
      fun i => rfl, fun i j hij => hL _ _ hij, fun i => ?_, fun z hz hh => ?_, fun z hz i hi => ?_⟩
    · obtain ⟨τ, n, hz, -⟩ := (hm _ _ _).1 (L.get_mem (i.cast (by simp)))
      exact ⟨_, hz, rfl⟩
    · obtain ⟨k, ε, hk, -⟩ := key z hz hh
      refine ⟨k.cast (by simp), ?_⟩
      simp only [Fin.cast_cast, Fin.cast_eq_self, hk, ← hh]
    · obtain ⟨k, ε, hk, hε⟩ := key z hz (by rw [hi])
      have hki : k = i.cast (by simp) := by
        have h1 : (L.get k).1.2 = (L.get (i.cast (by simp))).1.2 := by rw [hk, hi]
        rcases lt_trichotomy k (i.cast (by simp)) with hlt | heq | hgt
        exacts [absurd h1 (hL _ _ hlt).ne, heq, absurd h1 (hL _ _ hgt).ne']
      subst hki
      have hw : (L.map Prod.snd).get i = (L.get (i.cast (by simp))).2 := by simp
      rw [hw, hk]
      exact ⟨rfl, hε⟩
  · rintro ⟨hc, P, hP⟩
    refine ⟨⟨fun z hz hh h0 => ?_, hc⟩, List.ofFn fun i => (((P i).1, (P i).2.1), w.get i), ?_, ?_,
      fun p X ε => ?_⟩
    · obtain ⟨i, hi⟩ := hP.exists_eq z hz hh
      have := (hP.along z hz i hi.symm).2
      simp [h0] at this
    · rw [List.map_ofFn]
      exact List.ofFn_get w
    · exact List.pairwise_ofFn.2 fun i j hij => hP.strictMono hij
    · rw [List.mem_ofFn]
      constructor
      · rintro ⟨i, hi⟩
        obtain ⟨z, hz, hzi⟩ := hP.exists_mem i
        obtain ⟨h1, h2⟩ := hP.along z hz i hzi
        obtain ⟨rfl, hw⟩ := Prod.mk.inj hi
        rw [hw] at h1 h2
        obtain rfl : z.2.2.2 = X := h1
        refine ⟨z.2.1, z.2.2.1, ?_, h2⟩
        convert hz using 1
        exact Prod.ext (by rw [hzi, ← hP.height i]) rfl
      · rintro ⟨τ, n, hz, hε⟩
        obtain ⟨i, hi⟩ := hP.exists_eq _ hz rfl
        obtain ⟨h1, h2⟩ := hP.along _ hz i hi.symm
        refine ⟨i, Prod.ext (by rw [hi]) (Prod.ext h1.symm (eq_of_outward_mul_pos h2 hε))⟩

/-- The ribbons of the figure `T` are compact and, away from the set `A`, have one colour and one
direction at each point.  Where this direction is not horizontal, they are regular curves without
double points that run in it; where it is horizontal, nothing more is asked. -/
structure IsRegularCurve (T : Figure C) (A : Set (ℝ × ℝ × ℝ) := ∅) : Prop where
  isCompact : IsCompact (Prod.fst '' T.1)
  tangent : ∀ z ∈ T.1, z.1 ∉ A → z.2.1.2.2 ≠ 0 → ∀ ε > 0, ∃ N ∈ 𝓝 z.1,
    ∀ p ∈ Prod.fst '' T.1 ∩ N, ∀ q ∈ Prod.fst '' T.1 ∩ N,
      ‖p - q - ((p.2.2 - q.2.2) / z.2.1.2.2) • z.2.1‖ ≤ ε * |p.2.2 - q.2.2|
  oriented : ∀ z ∈ T.1, z.1 ∉ A → z.2.1.2.2 ≠ 0 → ∃ N ∈ 𝓝 z.1, ∀ w ∈ T.1, w.1 ∈ N →
    w.2.2.2 = z.2.2.2 ∧ 0 < w.2.1.2.2 * z.2.1.2.2
  coherent : ∀ z ∈ T.1, z.1 ∉ A → ∀ z' ∈ T.1, z.1 = z'.1 →
    z.2.2.2 = z'.2.2.2 ∧ ∃ r : ℝ, 0 < r ∧ z'.2.1 = r • z.2.1

/-- Only the points of the ribbons matter for the exceptions. -/
theorem IsRegularCurve.mono {T : Figure C} {A B : Set (ℝ × ℝ × ℝ)} (hT : IsRegularCurve T A)
    (h : ∀ z ∈ T.1, z.1 ∈ A → z.1 ∈ B) : IsRegularCurve T B where
  isCompact := hT.isCompact
  tangent z hz hB := hT.tangent z hz fun hA => hB (h z hz hA)
  oriented z hz hB := hT.oriented z hz fun hA => hB (h z hz hA)
  coherent z hz hB := hT.coherent z hz fun hA => hB (h z hz hA)

/-- A compact part of regular curves consists of regular curves. -/
theorem IsRegularCurve.of_subset {T S : Figure C} {A : Set (ℝ × ℝ × ℝ)} (hT : IsRegularCurve T A)
    (h : S.1 ⊆ T.1) (hS : IsCompact (Prod.fst '' S.1)) : IsRegularCurve S A where
  isCompact := hS
  tangent z hz hA h0 ε hε := by
    obtain ⟨N, hN, H⟩ := hT.tangent z (h hz) hA h0 ε hε
    exact ⟨N, hN, fun p hp q hq => H p ⟨image_mono h hp.1, hp.2⟩ q ⟨image_mono h hq.1, hq.2⟩⟩
  oriented z hz hA h0 := by
    obtain ⟨N, hN, H⟩ := hT.oriented z (h hz) hA h0
    exact ⟨N, hN, fun w hw => H w (h hw)⟩
  coherent z hz hA z' hz' := hT.coherent z (h hz) hA z' (h hz')

/-- At each point the ribbons have one colour and direction. -/
theorem IsRegularCurve.along_of_eq {T : Figure C} (hT : IsRegularCurve T)
    {z w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hw : w ∈ T.1)
    (h : w.1 = z.1) {e : C × Bool} (H : z.2.2.2 = e.1 ∧ 0 < outward e.2 * z.2.1.2.2) :
    w.2.2.2 = e.1 ∧ 0 < outward e.2 * w.2.1.2.2 := by
  obtain ⟨h1, r, hr, h2⟩ := hT.coherent z hz (notMem_empty _) w hw h.symm
  refine ⟨h1 ▸ H.1, ?_⟩
  rw [h2, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, mul_left_comm]
  exact mul_pos hr H.2

/-- At each point the ribbons have one slope. -/
theorem IsRegularCurve.slope_eq {T : Figure C} (hT : IsRegularCurve T)
    {z w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hw : w ∈ T.1)
    (h : w.1 = z.1) : w.2.1.2.1 / w.2.1.2.2 = z.2.1.2.1 / z.2.1.2.2 := by
  obtain ⟨-, r, hr, h2⟩ := hT.coherent z hz (notMem_empty _) w hw h.symm
  simp [h2, mul_div_mul_left _ _ hr.ne']

/-- Near a point that is not a turning point the height is injective on the ribbons. -/
theorem IsRegularCurve.exists_injOn {T : Figure C} {A : Set (ℝ × ℝ × ℝ)} (hT : IsRegularCurve T A)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hA : z.1 ∉ A)
    (h0 : z.2.1.2.2 ≠ 0) :
    ∃ N ∈ 𝓝 z.1, InjOn (fun q : ℝ × ℝ × ℝ => q.2.2) (Prod.fst '' T.1 ∩ N) := by
  obtain ⟨N, hN, h⟩ := hT.tangent z hz hA h0 1 one_pos
  refine ⟨N, hN, fun p hp q hq hpq => ?_⟩
  have := h p hp q hq
  rw [show p.2.2 = q.2.2 from hpq, sub_self, zero_div, zero_smul, sub_zero, abs_zero, mul_zero,
    norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- Where the rows of a ribbon graph do not change, its ribbons are continuous strands. -/
theorem IsRegularCurve.exists_strands {T : Figure C} {A : Set (ℝ × ℝ × ℝ)}
    (hT : IsRegularCurve T A) {J : Set ℝ} (hA : ∀ p ∈ A, p.2.2 ∉ J) {w : List (C × Bool)}
    (H : ∀ h ∈ J, IsRowAt T h w) :
    ∃ γ : Fin w.length → ℝ → ℝ × ℝ × ℝ, (∀ i, ContinuousOn (γ i) J) ∧
      ∀ h ∈ J, IsRowOf T h w fun i => γ i h := by
  choose! P hP using fun h hh => (isRowAt_iff.1 (H h hh)).2
  refine ⟨fun i h => P h i, fun i => ?_, hP⟩
  refine continuousOn_of_rows (γ := fun i h => P h i) hT.isCompact (fun h hh p => ?_)
    (fun h hh => (hP h hh).strictMono) (fun p hp hpJ => ?_) i
  · constructor
    · rintro ⟨⟨z, hz, rfl⟩, rfl⟩
      exact (hP _ hh).exists_eq z hz rfl
    · rintro ⟨i, rfl⟩
      exact ⟨(hP h hh).exists_mem i, (hP h hh).height i⟩
  · obtain ⟨z, hz, rfl⟩ := hp
    exact hT.exists_injOn hz (fun h => hA _ h hpJ) ((H _ hpJ).1.1 z hz rfl)

/-- The points of a row are determined by their order. -/
theorem IsRowOf.unique {T : Figure C} {h : ℝ} {w : List (C × Bool)} {P Q : Fin w.length → ℝ × ℝ × ℝ}
    (hP : IsRowOf T h w P) (hQ : IsRowOf T h w Q) : P = Q := by
  have key : ∀ i, ∃ j, P i = Q j := fun i => by
    obtain ⟨z, hz, hi⟩ := hP.exists_mem i
    obtain ⟨j, hj⟩ := hQ.exists_eq z hz (by rw [hi, hP.height])
    exact ⟨j, hi.symm.trans hj.symm⟩
  choose σ hσ using key
  have h : StrictMono σ := fun i j hij => hQ.strictMono.lt_iff_lt.1 (by
    simpa only [hσ] using hP.strictMono hij)
  funext i
  rw [hσ, le_antisymm h.apply_le h.le_apply]

/-- A row that does not change up to a plane in general position is the row of this plane, if no
ribbon of this plane lies beyond it. -/
theorem IsRegularCurve.row_eq {T : Figure C} (hT : IsRegularCurve T) {c : ℝ} {F : Filter ℝ}
    [F.NeBot] (hF : F ≤ 𝓝 c) {l w : List (C × Bool)} (hl : ∀ᶠ h in F, IsRowAt T h l)
    (hw : IsRowAt T c w) (hend : ∀ z ∈ T.1, z.1.2.2 = c → ∀ N ∈ 𝓝 z.1, ∀ᶠ h in F, ∃ z' ∈ T.1,
      z'.1 ∈ N ∧ z'.1.2.2 = h) : l = w := by
  obtain ⟨Q, hQ⟩ := (isRowAt_iff.1 hw).2
  have hP' : ∀ h, ∃ P, IsRowAt T h l → IsRowOf T h l P := fun h => by
    by_cases hh : IsRowAt T h l
    · obtain ⟨P, hP⟩ := (isRowAt_iff.1 hh).2
      exact ⟨P, fun _ => hP⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' hh⟩
  choose P hP' using hP'
  set 𝒰 := Ultrafilter.of F
  have h𝒰 : (𝒰 : Filter ℝ) ≤ F := Ultrafilter.of_le F
  have hP : ∀ᶠ h in (𝒰 : Filter ℝ), IsRowOf T h l (P h) := (hl.filter_mono h𝒰).mono hP'
  have hlim (i : Fin l.length) : ∃ j, Tendsto (fun h => P h i) 𝒰 (𝓝 (Q j)) := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hT.isCompact
      (𝒰.map fun h => P h i) (le_principal_iff.2 (hP.mono fun h hh => hh.exists_mem i))
    have hlim' : Tendsto (fun h => P h i) 𝒰 (𝓝 z.1) := hlim
    have hz2 : z.1.2.2 = c := by
      refine tendsto_nhds_unique ((continuous_snd.snd.tendsto z.1).comp hlim')
        (Tendsto.congr' ?_ (h𝒰.trans hF : Tendsto id (𝒰 : Filter ℝ) (𝓝 c)))
      exact hP.mono fun h hh => (hh.height i).symm
    obtain ⟨j, hj⟩ := hQ.exists_eq z hz hz2
    exact ⟨j, hj ▸ hlim'⟩
  choose σ hσ using hlim
  have hmono : Monotone σ := by
    intro i j hij
    refine hQ.strictMono.le_iff_le.1 (le_of_tendsto_of_tendsto
      ((continuous_snd.fst.tendsto _).comp (hσ i)) ((continuous_snd.fst.tendsto _).comp (hσ j)) ?_)
    exact hP.mono fun h hh => hh.strictMono.monotone hij
  have hz (i : Fin l.length) : ∃ z ∈ T.1, z.1 = Q (σ i) ∧ z.2.1.2.2 ≠ 0 := by
    obtain ⟨z, hz, hzi⟩ := hQ.exists_mem (σ i)
    exact ⟨z, hz, hzi, hw.1.1 z hz (by rw [hzi, hQ.height])⟩
  have hinj : Function.Injective σ := by
    intro i j hij
    by_contra hne
    obtain ⟨z, hz, hzi, h0⟩ := hz i
    obtain ⟨N, hN, hN'⟩ := hT.exists_injOn hz (notMem_empty _) h0
    rw [hzi] at hN
    obtain ⟨h, ⟨h1, h2⟩, hh⟩ := ((((hσ i).eventually_mem hN).and
      ((hσ j).eventually_mem (hij ▸ hN))).and hP).exists
    exact hne (hh.strictMono.injective (congrArg (fun p => p.2.1)
      (hN' ⟨hh.exists_mem i, h1⟩ ⟨hh.exists_mem j, h2⟩ ((hh.height i).trans (hh.height j).symm))))
  have hsurj : Function.Surjective σ := by
    by_contra! h
    obtain ⟨j, hj⟩ := not_forall.1 h
    have hN (i : Fin l.length) : ∃ N ∈ 𝓝 (Q j), ∀ᶠ h in (𝒰 : Filter ℝ), P h i ∉ N := by
      have hne : Q (σ i) ≠ Q j := fun e => hj ⟨i, hQ.strictMono.injective
        (congrArg (fun p => p.2.1) e)⟩
      obtain ⟨N, hN, M, hM, hd⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 hne)
      exact ⟨M, hM, ((hσ i).eventually_mem hN).mono fun h hh => disjoint_left.1 hd hh⟩
    choose N hN hN' using hN
    obtain ⟨z, hz, hzj⟩ := hQ.exists_mem j
    obtain ⟨h, ⟨⟨z', hz', hzN, hzh⟩, hh⟩, hh'⟩ := (((hend z hz (by rw [hzj, hQ.height]) (⋂ i, N i)
      (hzj ▸ iInter_mem.2 hN)).filter_mono h𝒰 |>.and hP).and (eventually_all.2 hN')).exists
    obtain ⟨i, hi⟩ := hh.exists_eq z' hz' hzh
    exact hh' i (hi ▸ mem_iInter.1 hzN i)
  have hcard : l.length = w.length := by
    simpa using Fintype.card_of_bijective ⟨hinj, hsurj⟩
  have hσ' : StrictMono fun i => (σ i).cast hcard.symm := hmono.strictMono_of_injective hinj
  refine List.ext_get hcard fun n h1 h2 => ?_
  obtain ⟨z, hz, hzi, h0⟩ := hz ⟨n, h1⟩
  have he : (σ ⟨n, h1⟩).cast hcard.symm = ⟨n, h1⟩ := le_antisymm hσ'.apply_le hσ'.le_apply
  have hn : σ ⟨n, h1⟩ = ⟨n, h2⟩ := Fin.ext (by simpa using congrArg Fin.val he)
  obtain ⟨N, hN, h3⟩ := hT.oriented z hz (notMem_empty _) h0
  obtain ⟨h, hhN, hh⟩ := (((hσ ⟨n, h1⟩).eventually_mem (hzi ▸ hN)).and hP).exists
  obtain ⟨z', hz', hzh⟩ := hh.exists_mem ⟨n, h1⟩
  obtain ⟨h4, h5⟩ := h3 z' hz' (hzh ▸ hhN)
  obtain ⟨h6, h7⟩ := hh.along z' hz' ⟨n, h1⟩ hzh
  obtain ⟨h8, h9⟩ := hQ.along z hz ⟨n, h2⟩ (hn ▸ hzi)
  refine Prod.ext (h6.symm.trans (h4.trans h8)) (eq_of_outward_mul_pos (x := z.2.1.2.2) ?_ h9)
  refine pos_of_mul_pos_left (b := z'.2.1.2.2 * z'.2.1.2.2) ?_ (mul_self_nonneg _)
  rw [mul_mul_mul_comm, mul_comm z.2.1.2.2]
  exact mul_pos h7 h5

/-- The strands `γ i`, each running from the height `lo i` to the height `hi i`, are the ribbons of
the figure `T`, and between these heights they have the colours and directions `e i`. -/
structure IsStrands (T : Figure C) {ι : Type*} (e : ι → C × Bool) (lo hi : ι → ℝ)
    (γ : ι → ℝ → ℝ × ℝ × ℝ) : Prop where
  continuousOn (i : ι) : ContinuousOn (γ i) (Icc (lo i) (hi i))
  height (i : ι) : ∀ h ∈ Icc (lo i) (hi i), (γ i h).2.2 = h
  exists_eq : ∀ z ∈ T.1, ∃ i, ∃ h ∈ Icc (lo i) (hi i), γ i h = z.1
  exists_mem (i : ι) : ∀ h ∈ Icc (lo i) (hi i), ∃ z ∈ T.1, z.1 = γ i h
  along (i : ι) : ∀ h ∈ Ioo (lo i) (hi i), ∀ z ∈ T.1, z.1 = γ i h →
    z.2.2.2 = (e i).1 ∧ 0 < outward (e i).2 * z.2.1.2.2

/-- The order in which strands are numbered does not matter. -/
theorem IsStrands.comp_equiv {T : Figure C} {ι ι' : Type*} {e : ι → C × Bool} {lo hi : ι → ℝ}
    {γ : ι → ℝ → ℝ × ℝ × ℝ} (H : IsStrands T e lo hi γ) (σ : ι' ≃ ι) :
    IsStrands T (e ∘ σ) (lo ∘ σ) (hi ∘ σ) (γ ∘ σ) where
  continuousOn i := H.continuousOn (σ i)
  height i := H.height (σ i)
  exists_eq z hz := by
    obtain ⟨i, h⟩ := H.exists_eq z hz
    exact ⟨σ.symm i, by simpa using h⟩
  exists_mem i := H.exists_mem (σ i)
  along i := H.along (σ i)

/-- The plane of a height at which no strand ends and no coupon lies is transverse to the strands. -/
theorem IsStrands.isTransverseLevel {T : Figure C} {ι : Type*} {e : ι → C × Bool} {lo hi : ι → ℝ}
    {γ : ι → ℝ → ℝ × ℝ × ℝ} (H : IsStrands T e lo hi γ) {h : ℝ}
    (hc : ∀ κ ∈ T.2, ∀ q, (κ.1 q).2.2 ≠ h)
    (hh : ∀ i, h ∈ Icc (lo i) (hi i) → h ∈ Ioo (lo i) (hi i)) : IsTransverseLevel T h := by
  refine ⟨fun z hz hzh h0 => ?_, hc⟩
  obtain ⟨i, t, ht, hi⟩ := H.exists_eq z hz
  obtain rfl : t = h := by rw [← H.height i t ht, hi, hzh]
  have := (H.along i t (hh i ht) z hz hi.symm).2
  simp [h0] at this

/-- Where its tangent is not horizontal, a strand has its colour and direction also at its ends. -/
theorem IsStrands.along_of_ne {T : Figure C} {A : Set (ℝ × ℝ × ℝ)} {ι : Type*} {e : ι → C × Bool}
    {lo hi : ι → ℝ} {γ : ι → ℝ → ℝ × ℝ × ℝ} (H : IsStrands T e lo hi γ) (hT : IsRegularCurve T A)
    {i : ι} (hlt : lo i < hi i) {h : ℝ} (hh : h ∈ Icc (lo i) (hi i))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hzh : z.1 = γ i h)
    (hA : z.1 ∉ A) (h0 : z.2.1.2.2 ≠ 0) :
    z.2.2.2 = (e i).1 ∧ 0 < outward (e i).2 * z.2.1.2.2 := by
  obtain ⟨N, hN, h1⟩ := hT.oriented z hz hA h0
  have : (𝓝[Ioo (lo i) (hi i)] h).NeBot := by
    rwa [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
  obtain ⟨t, ht, htN⟩ := (eventually_mem_nhdsWithin.and (((H.continuousOn i h hh).mono
    Ioo_subset_Icc_self).eventually_mem (hzh ▸ hN))).exists
  obtain ⟨w, hw, hwt⟩ := H.exists_mem i t (Ioo_subset_Icc_self ht)
  obtain ⟨h2, h3⟩ := h1 w hw (hwt ▸ htN)
  obtain ⟨h4, h5⟩ := H.along i t ht w hw hwt
  refine ⟨h2 ▸ h4, pos_of_mul_pos_left (b := w.2.1.2.2 * w.2.1.2.2) ?_ (mul_self_nonneg _)⟩
  rw [mul_mul_mul_comm, mul_comm z.2.1.2.2]
  exact mul_pos h5 h3

/-- The strands that pass a transverse plane, listed from left to right, are the row of the plane. -/
theorem IsStrands.isRowAt {T : Figure C} {A : Set (ℝ × ℝ × ℝ)} {ι : Type*} {e : ι → C × Bool}
    {lo hi : ι → ℝ} {γ : ι → ℝ → ℝ × ℝ × ℝ} (H : IsStrands T e lo hi γ) (hT : IsRegularCurve T A)
    {h : ℝ} (hA : ∀ q ∈ A, q.2.2 ≠ h) (hr : IsTransverseLevel T h) {w : List (C × Bool)}
    {f : Fin w.length → ι} (hlt : ∀ k, lo (f k) < hi (f k))
    (hf : ∀ k, h ∈ Icc (lo (f k)) (hi (f k)) ∧ e (f k) = w.get k)
    (hf' : ∀ i, h ∈ Icc (lo i) (hi i) → ∃ k, f k = i)
    (hord : ∀ k l, k < l → (γ (f k) h).2.1 < (γ (f l) h).2.1) : IsRowAt T h w := by
  refine isRowAt_iff.2 ⟨hr.2, fun k => γ (f k) h, fun k => H.height _ _ (hf k).1, hord,
    fun k => H.exists_mem _ _ (hf k).1, fun z hz hh => ?_, fun z hz k hk => (hf k).2 ▸
      H.along_of_ne hT (hlt k) (hf k).1 hz hk (fun h' => hA _ h' ?_) (hr.1 z hz ?_)⟩
  · obtain ⟨i, t, ht, hi⟩ := H.exists_eq z hz
    obtain rfl : t = h := by rw [← H.height i t ht, hi, hh]
    obtain ⟨k, rfl⟩ := hf' i ht
    exact ⟨k, hi⟩
  all_goals rw [hk, H.height _ _ (hf k).1]

/-- **Vertical layers by strands.**  A ribbon graph between two heights is vertical exactly when its
ribbons are strands side by side, each running from the lower to the upper height, and the planes
of these heights are transverse to them. -/
theorem isVertical_iff {T : Figure C} (hT : IsRegularCurve T) {a b : ℝ} (hab : a < b)
    (hc : T.2 = ∅) (hs : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b)
    (hf : ∀ z ∈ T.1, (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1) {w : List (C × Bool)} :
    IsVertical T a b w ↔ (∃ γ : Fin w.length → ℝ → ℝ × ℝ × ℝ,
      IsStrands T w.get (fun _ => a) (fun _ => b) γ ∧
        ∀ i j, i < j → ∀ h ∈ Icc a b, (γ i h).2.1 < (γ j h).2.1) ∧
      IsTransverseLevel T a ∧ IsTransverseLevel T b := by
  constructor
  · rintro ⟨-, H, -⟩
    obtain ⟨γ, hγ, hP⟩ := hT.exists_strands (by simp) H
    refine ⟨⟨γ, ⟨hγ, fun i h hh => (hP h hh).height i, fun z hz => ?_,
      fun i h hh => (hP h hh).exists_mem i,
      fun i h hh z hz hi => (hP h (Ioo_subset_Icc_self hh)).along z hz i hi⟩,
      fun i j hij h hh => (hP h hh).strictMono hij⟩,
      (H a (left_mem_Icc.2 hab.le)).isTransverseLevel,
      (H b (right_mem_Icc.2 hab.le)).isTransverseLevel⟩
    obtain ⟨i, hi⟩ := (hP _ (hs z hz)).exists_eq z hz rfl
    exact ⟨i, _, hs z hz, hi⟩
  · rintro ⟨⟨γ, hγ, hlt⟩, ha, hb⟩
    refine ⟨hab.le, fun h hh => hγ.isRowAt (f := id) hT (by simp) ?_ (fun _ => hab)
      (fun k => ⟨hh, rfl⟩) (fun i _ => ⟨i, rfl⟩) fun k l hkl => hlt k l hkl h hh,
      fun z hz _ => hf z hz⟩
    rcases hh.1.eq_or_lt with rfl | h1
    · exact ha
    rcases hh.2.eq_or_lt with rfl | h2
    · exact hb
    exact hγ.isTransverseLevel (by simp [hc]) fun _ _ => ⟨h1, h2⟩

/-- A strand that approaches a plane which meets the ribbons in one point ends in this point. -/
theorem tendsto_of_forall_eq {Z : Set (ℝ × ℝ × ℝ)} (hZ : IsCompact Z) {f : ℝ → ℝ × ℝ × ℝ}
    {l : Filter ℝ} {c : ℝ} (hl : l ≤ 𝓝 c) (hf : ∀ᶠ h in l, f h ∈ Z ∧ (f h).2.2 = h)
    {p : ℝ × ℝ × ℝ} (hp : ∀ q ∈ Z, q.2.2 = c → q = p) : Tendsto f l (𝓝 p) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_
  have hf' : ∀ᶠ h in (𝒰 : Filter ℝ), f h ∈ Z ∧ (f h).2.2 = h := h𝒰 hf
  obtain ⟨q, hq, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hZ (𝒰.map f)
    (le_principal_iff.2 (hf'.mono fun t ht => ht.1))
  have hlim' : Tendsto f 𝒰 (𝓝 q) := hlim
  have hq2 : q.2.2 = c := by
    refine tendsto_nhds_unique ((continuous_snd.snd.tendsto q).comp hlim')
      (Tendsto.congr' ?_ (h𝒰.trans hl : Tendsto id (𝒰 : Filter ℝ) (𝓝 c)))
    exact hf'.mono fun t ht => ht.2.symm
  exact hp q hq hq2 ▸ hlim'

/-- The ribbons reach every height that is approached by a strand. -/
theorem exists_height_eq {Z : Set (ℝ × ℝ × ℝ)} (hZ : IsCompact Z) {f : ℝ → ℝ × ℝ × ℝ}
    {l : Filter ℝ} [l.NeBot] {c : ℝ} (hl : l ≤ 𝓝 c) (hf : ∀ᶠ h in l, f h ∈ Z ∧ (f h).2.2 = h) :
    ∃ q ∈ Z, q.2.2 = c := by
  have hc : c ∈ closure ((fun q : ℝ × ℝ × ℝ => q.2.2) '' Z) :=
    mem_closure_of_tendsto (f := fun h => (f h).2.2)
      ((tendsto_congr' (hf.mono fun t ht => ht.2)).2 hl) (hf.mono fun t ht => ⟨_, ht.1, rfl⟩)
  rwa [(hZ.image (by fun_prop)).isClosed.closure_eq] at hc

/-- A strand is continued continuously by its limit. -/
theorem continuousOn_update {J : Set ℝ} {f : ℝ → ℝ × ℝ × ℝ} (hf : ContinuousOn f J) {c : ℝ}
    (hc : c ∉ J) {p : ℝ × ℝ × ℝ} (hp : Tendsto f (𝓝[J] c) (𝓝 p)) :
    ContinuousOn (Function.update f c p) (insert c J) := by
  intro h hh
  rcases hh with rfl | hh
  · rw [continuousWithinAt_update_same, insert_sdiff_self_of_notMem hc]
    exact hp
  · have hne : h ≠ c := fun e => hc (e ▸ hh)
    rw [continuousWithinAt_update_of_ne hne, ContinuousWithinAt, nhdsWithin_insert_of_ne hne]
    exact hf h hh

/-- **Strands that meet in one point.**  Between two heights the planes below a height `c` cut a
ribbon graph in the row `l` and those above it in the row `m`, and the plane of height `c` meets its
ribbons at most in the point `p`, exactly when the ribbons are strands which run from below and from
above to `p`, those of each row side by side. -/
theorem rows_iff_strands {T : Figure C} {A : Set (ℝ × ℝ × ℝ)} (hT : IsRegularCurve T A)
    {a b c : ℝ} (hA : ∀ q ∈ A, q.2.2 = c) (hac : a < c) (hcb : c < b) (hc : T.2 = ∅)
    (hs : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b) {l m : List (C × Bool)}
    (hne : T.1.Nonempty → Nonempty (Fin l.length ⊕ Fin m.length)) {p : ℝ × ℝ × ℝ} :
    ((∀ h ∈ Ico a c, IsRowAt T h l) ∧ (∀ h ∈ Ioc c b, IsRowAt T h m) ∧
      ∀ z ∈ T.1, z.1.2.2 = c → z.1 = p) ↔
    (∃ γ : Fin l.length ⊕ Fin m.length → ℝ → ℝ × ℝ × ℝ,
      IsStrands T (Sum.elim l.get m.get) (Sum.elim (fun _ => a) fun _ => c)
        (Sum.elim (fun _ => c) fun _ => b) γ ∧ (∀ i, γ i c = p) ∧
      (∀ i j, i < j → ∀ h ∈ Ico a c, (γ (.inl i) h).2.1 < (γ (.inl j) h).2.1) ∧
      ∀ i j, i < j → ∀ h ∈ Ioc c b, (γ (.inr i) h).2.1 < (γ (.inr j) h).2.1) ∧
    IsTransverseLevel T a ∧ IsTransverseLevel T b := by
  constructor
  · rintro ⟨hl, hm, hp⟩
    obtain ⟨γ, hγ, hP⟩ := hT.exists_strands (fun q hq h => h.2.ne (hA q hq)) hl
    obtain ⟨δ, hδ, hQ⟩ := hT.exists_strands (fun q hq h => h.1.ne' (hA q hq)) hm
    have hp' : ∀ q ∈ Prod.fst '' T.1, q.2.2 = c → q = p := by
      rintro _ ⟨z, hz, rfl⟩ h
      exact hp z hz h
    have hγ' (i) : ∀ h ∈ Ico a c, γ i h ∈ Prod.fst '' T.1 ∧ (γ i h).2.2 = h := fun h hh =>
      ⟨(hP h hh).exists_mem i, (hP h hh).height i⟩
    have hδ' (i) : ∀ h ∈ Ioc c b, δ i h ∈ Prod.fst '' T.1 ∧ (δ i h).2.2 = h := fun h hh =>
      ⟨(hQ h hh).exists_mem i, (hQ h hh).height i⟩
    have hmem : Fin l.length ⊕ Fin m.length → ∃ z ∈ T.1, z.1 = p ∧ z.1.2.2 = c := by
      rintro (i | i)
      · have : (𝓝[Ico a c] c).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hac.ne]
          exact right_mem_Icc.2 hac.le
        obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_height_eq hT.isCompact
          (nhdsWithin_le_nhds : 𝓝[Ico a c] c ≤ 𝓝 c) (eventually_mem_nhdsWithin.mono (hγ' i))
        exact ⟨z, hz, hp z hz h, h⟩
      · have : (𝓝[Ioc c b] c).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hcb.ne]
          exact left_mem_Icc.2 hcb.le
        obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_height_eq hT.isCompact
          (nhdsWithin_le_nhds : 𝓝[Ioc c b] c ≤ 𝓝 c) (eventually_mem_nhdsWithin.mono (hδ' i))
        exact ⟨z, hz, hp z hz h, h⟩
    have hc1 : ∀ h ∈ Ico a c, h ≠ c := fun h hh => hh.2.ne
    have hc2 : ∀ h ∈ Ioc c b, h ≠ c := fun h hh => hh.1.ne'
    refine ⟨⟨Sum.elim (fun i => Function.update (γ i) c p) fun i => Function.update (δ i) c p,
      ⟨?_, ?_, fun z hz => ?_, ?_, ?_⟩, ?_, fun i j hij h hh => ?_, fun i j hij h hh => ?_⟩,
      (hl a ⟨le_rfl, hac⟩).isTransverseLevel, (hm b ⟨hcb, le_rfl⟩).isTransverseLevel⟩
    · rintro (i | i)
      · simp only [Sum.elim_inl, ← Ico_insert_right hac.le]
        exact continuousOn_update (hγ i) (by simp) (tendsto_of_forall_eq hT.isCompact
          nhdsWithin_le_nhds (eventually_mem_nhdsWithin.mono (hγ' i)) hp')
      · simp only [Sum.elim_inr, ← Ioc_insert_left hcb.le]
        exact continuousOn_update (hδ i) (by simp) (tendsto_of_forall_eq hT.isCompact
          nhdsWithin_le_nhds (eventually_mem_nhdsWithin.mono (hδ' i)) hp')
    · intro i h hh
      obtain ⟨z, -, hz, hzc⟩ := hmem i
      rcases eq_or_ne h c with rfl | hne
      · rcases i with i | i <;> simp [← hz, hzc]
      · rcases i with i | i
        · simpa [hne] using (hγ' i h ⟨hh.1, hh.2.lt_of_ne hne⟩).2
        · simpa [hne] using (hδ' i h ⟨hh.1.lt_of_ne' hne, hh.2⟩).2
    · obtain ⟨h1, h2⟩ := hs z hz
      rcases lt_trichotomy z.1.2.2 c with h | h | h
      · obtain ⟨i, hi⟩ := (hP _ ⟨h1, h⟩).exists_eq z hz rfl
        exact ⟨.inl i, _, ⟨h1, h.le⟩, by simpa [h.ne] using hi⟩
      · obtain ⟨i⟩ := hne ⟨z, hz⟩
        refine ⟨i, c, ?_, ?_⟩
        · rcases i with i | i
          exacts [⟨hac.le, le_rfl⟩, ⟨le_rfl, hcb.le⟩]
        · rcases i with i | i <;> simp [hp z hz h]
      · obtain ⟨i, hi⟩ := (hQ _ ⟨h, h2⟩).exists_eq z hz rfl
        exact ⟨.inr i, _, ⟨h.le, h2⟩, by simpa [h.ne'] using hi⟩
    · intro i h hh
      rcases eq_or_ne h c with rfl | hne
      · obtain ⟨z, hz, hzp, -⟩ := hmem i
        exact ⟨z, hz, by rcases i with i | i <;> simp [hzp]⟩
      · rcases i with i | i
        · simpa [hne] using (hP h ⟨hh.1, hh.2.lt_of_ne hne⟩).exists_mem i
        · simpa [hne] using (hQ h ⟨hh.1.lt_of_ne' hne, hh.2⟩).exists_mem i
    · rintro (i | i) h hh z hz hi
      · have hne : h ≠ c := (show h < c from hh.2).ne
        exact (hP h ⟨hh.1.le, hh.2⟩).along z hz i (by simpa [hne] using hi)
      · have hne : h ≠ c := (show c < h from hh.1).ne'
        exact (hQ h ⟨hh.1, hh.2.le⟩).along z hz i (by simpa [hne] using hi)
    · rintro (i | i) <;> simp
    · simpa [hc1 h hh] using (hP h hh).strictMono hij
    · simpa [hc2 h hh] using (hQ h hh).strictMono hij
  · rintro ⟨⟨γ, hγ, hp, hl, hm⟩, ha, hb⟩
    refine ⟨fun h hh => ?_, fun h hh => ?_, fun z hz h => ?_⟩
    · refine hγ.isRowAt (f := Sum.inl) hT (fun q hq => (hA q hq).trans_ne hh.2.ne') ?_
        (fun _ => hac) (fun k => ⟨⟨hh.1, hh.2.le⟩, rfl⟩) (fun i hi => ?_)
        fun k j hkj => hl k j hkj h hh
      · rcases hh.1.eq_or_lt with rfl | h1
        · exact ha
        refine hγ.isTransverseLevel (by simp [hc]) fun i hi => ?_
        rcases i with i | i
        exacts [⟨h1, hh.2⟩, absurd hi.1 (not_le.2 hh.2)]
      · rcases i with i | i
        exacts [⟨i, rfl⟩, absurd hi.1 (not_le.2 hh.2)]
    · refine hγ.isRowAt (f := Sum.inr) hT (fun q hq => (hA q hq).trans_ne hh.1.ne) ?_
        (fun _ => hcb) (fun k => ⟨⟨hh.1.le, hh.2⟩, rfl⟩) (fun i hi => ?_)
        fun k j hkj => hm k j hkj h hh
      · rcases hh.2.eq_or_lt with rfl | h1
        · exact hb
        refine hγ.isTransverseLevel (by simp [hc]) fun i hi => ?_
        rcases i with i | i
        exacts [absurd hi.2 (not_le.2 hh.1), ⟨hh.1, h1⟩]
      · rcases i with i | i
        exacts [absurd hi.2 (not_le.2 hh.1), ⟨i, rfl⟩]
    · obtain ⟨i, t, ht, hi⟩ := hγ.exists_eq z hz
      obtain rfl : t = c := by rw [← hγ.height i t ht, hi, h]
      rw [← hi, hp]

/-! ### Crossings -/

/-- Of two strands that pass behind one another the one that moves to the right compared with the
other does not have the smaller slope. -/
theorem IsRegularCurve.slope_le {T : Figure C} (hT : IsRegularCurve T)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hz' : z' ∈ T.1)
    (h0 : z.2.1.2.2 ≠ 0) (h0' : z'.2.1.2.2 ≠ 0) (h : z.1.2 = z'.1.2) {l : Filter ℝ} [l.NeBot]
    {f g : ℝ → ℝ × ℝ × ℝ} (hf : Tendsto f l (𝓝 z.1)) (hg : Tendsto g l (𝓝 z'.1))
    (hfg : ∀ᶠ t in l, (f t ∈ Prod.fst '' T.1 ∧ (f t).2.2 = t) ∧
      (g t ∈ Prod.fst '' T.1 ∧ (g t).2.2 = t) ∧ 0 < (t - z.1.2.2) * ((f t).2.1 - (g t).2.1)) :
    z'.2.1.2.1 / z'.2.1.2.2 ≤ z.2.1.2.1 / z.2.1.2.2 := by
  by_contra hlt
  rw [not_le] at hlt
  set μ := z.2.1.2.1 / z.2.1.2.2 with hμ
  set μ' := z'.2.1.2.1 / z'.2.1.2.2 with hμ'
  have hε : 0 < (μ' - μ) / 2 := by linarith
  obtain ⟨N, hN, h1⟩ := hT.tangent z hz (notMem_empty _) h0 _ hε
  obtain ⟨N', hN', h2⟩ := hT.tangent z' hz' (notMem_empty _) h0' _ hε
  obtain ⟨t, ⟨ht1, ht2, ht3⟩, hN1, hN2⟩ := (hfg.and ((hf.eventually_mem hN).and
    (hg.eventually_mem hN'))).exists
  have e1 := h1 _ ⟨ht1.1, hN1⟩ z.1 ⟨⟨z, hz, rfl⟩, mem_of_mem_nhds hN⟩
  have e2 := h2 _ ⟨ht2.1, hN2⟩ z'.1 ⟨⟨z', hz', rfl⟩, mem_of_mem_nhds hN'⟩
  have key (x : ℝ × ℝ × ℝ) : |x.2.1| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
  have e1' := (key _).trans e1
  have e2' := (key _).trans e2
  simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, ht1.2, ht2.2,
    ← h, div_mul_eq_mul_div, mul_div_assoc, ← hμ, ← hμ'] at e1' e2'
  set δ := t - z.1.2.2
  have h3 : δ * ((f t).2.1 - (g t).2.1) = δ * ((f t).2.1 - z.1.2.1 - δ * μ) -
      δ * ((g t).2.1 - z.1.2.1 - δ * μ') - δ ^ 2 * (μ' - μ) := by ring
  have h4 : δ * ((f t).2.1 - z.1.2.1 - δ * μ) ≤ |δ| * ((μ' - μ) * (|δ| / 2)) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left e1' (abs_nonneg _)))
  have h5 : -(δ * ((g t).2.1 - z.1.2.1 - δ * μ')) ≤ |δ| * ((μ' - μ) * (|δ| / 2)) :=
    (neg_le_abs _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left e2' (abs_nonneg _)))
  nlinarith [sq_abs δ]

/-- Two strands that approach a crossing and change their sides there run into the two points of
the crossing. -/
theorem IsRegularCurve.tendsto_crossing {T : Figure C} (hT : IsRegularCurve T)
    {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.1) (hz' : z' ∈ T.1)
    (h0 : z.2.1.2.2 ≠ 0) (h0' : z'.2.1.2.2 ≠ 0) (h : z.1.2 = z'.1.2)
    (hslope : z'.2.1.2.1 / z'.2.1.2.2 < z.2.1.2.1 / z.2.1.2.2)
    (hall : ∀ w ∈ T.1, w.1.2.2 = z.1.2.2 → w.1 = z.1 ∨ w.1 = z'.1) {l : Filter ℝ}
    (hl : l ≤ 𝓝 z.1.2.2) {f g : ℝ → ℝ × ℝ × ℝ}
    (hfg : ∀ᶠ t in l, (f t ∈ Prod.fst '' T.1 ∧ (f t).2.2 = t) ∧
      (g t ∈ Prod.fst '' T.1 ∧ (g t).2.2 = t) ∧ 0 < (t - z.1.2.2) * ((f t).2.1 - (g t).2.1)) :
    Tendsto f l (𝓝 z.1) ∧ Tendsto g l (𝓝 z'.1) := by
  suffices key : ∀ 𝒰 : Ultrafilter ℝ, (𝒰 : Filter ℝ) ≤ l →
      Tendsto f 𝒰 (𝓝 z.1) ∧ Tendsto g 𝒰 (𝓝 z'.1) from
    ⟨tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => (key 𝒰 h𝒰).1,
      tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => (key 𝒰 h𝒰).2⟩
  intro 𝒰 h𝒰
  have hfg' := hfg.filter_mono h𝒰
  have hlim {k : ℝ → ℝ × ℝ × ℝ}
      (hk : ∀ᶠ t in (𝒰 : Filter ℝ), k t ∈ Prod.fst '' T.1 ∧ (k t).2.2 = t) :
      Tendsto k 𝒰 (𝓝 z.1) ∨ Tendsto k 𝒰 (𝓝 z'.1) := by
    obtain ⟨_, ⟨w, hw, rfl⟩, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hT.isCompact (𝒰.map k)
      (le_principal_iff.2 (hk.mono fun t ht => ht.1))
    have hlim' : Tendsto k 𝒰 (𝓝 w.1) := hlim
    have hw2 : w.1.2.2 = z.1.2.2 := by
      refine tendsto_nhds_unique ((continuous_snd.snd.tendsto w.1).comp hlim')
        (Tendsto.congr' ?_ (h𝒰.trans hl : Tendsto id (𝒰 : Filter ℝ) (𝓝 z.1.2.2)))
      exact hk.mono fun t ht => ht.2.symm
    rcases hall w hw hw2 with e | e
    exacts [Or.inl (e ▸ hlim'), Or.inr (e ▸ hlim')]
  have hsep {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hw : w ∈ T.1) (hw0 : w.2.1.2.2 ≠ 0)
      (h1 : Tendsto f 𝒰 (𝓝 w.1)) (h2 : Tendsto g 𝒰 (𝓝 w.1)) : False := by
    obtain ⟨N, hN, hN'⟩ := hT.exists_injOn hw (notMem_empty _) hw0
    obtain ⟨t, ⟨ht1, ht2, ht3⟩, hN1, hN2⟩ := (hfg'.and ((h1.eventually_mem hN).and
      (h2.eventually_mem hN))).exists
    rw [hN' ⟨ht1.1, hN1⟩ ⟨ht2.1, hN2⟩ (ht1.2.trans ht2.2.symm)] at ht3
    simp at ht3
  rcases hlim (hfg'.mono fun t ht => ht.1) with h1 | h1 <;>
    rcases hlim (hfg'.mono fun t ht => ht.2.1) with h2 | h2
  · exact (hsep hz h0 h1 h2).elim
  · exact ⟨h1, h2⟩
  · refine absurd hslope (not_lt.2 (hT.slope_le hz' hz h0' h0 h.symm h1 h2 ?_))
    rwa [← h]
  · exact (hsep hz' h0' h1 h2).elim

/-- The strand that is `f` below the height `c`, the point `p` there and `g` above it. -/
private noncomputable def glue (c : ℝ) (f : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (g : ℝ → ℝ × ℝ × ℝ) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  if t < c then f t else if t = c then p else g t

private theorem glue_of_lt {c t : ℝ} (h : t < c) (f : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (g : ℝ → ℝ × ℝ × ℝ) : glue c f p g t = f t :=
  if_pos h

private theorem glue_self (c : ℝ) (f : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) (g : ℝ → ℝ × ℝ × ℝ) :
    glue c f p g c = p := by
  simp [glue]

private theorem glue_of_gt {c t : ℝ} (h : c < t) (f : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ)
    (g : ℝ → ℝ × ℝ × ℝ) : glue c f p g t = g t := by
  simp [glue, h.not_gt, h.ne']

private theorem continuousOn_glue {a b c : ℝ} (hac : a < c) (hcb : c < b) {f g : ℝ → ℝ × ℝ × ℝ}
    {p : ℝ × ℝ × ℝ} (hf : ContinuousOn f (Ico a c)) (hg : ContinuousOn g (Ioc c b))
    (hf' : Tendsto f (𝓝[Ico a c] c) (𝓝 p)) (hg' : Tendsto g (𝓝[Ioc c b] c) (𝓝 p)) :
    ContinuousOn (glue c f p g) (Icc a b) := by
  have h1 := continuousOn_update hf (by simp) hf'
  have h2 := continuousOn_update hg (by simp) hg'
  rw [Ico_insert_right hac.le] at h1
  rw [Ioc_insert_left hcb.le] at h2
  rw [← Icc_union_Icc_eq_Icc hac.le hcb.le]
  refine (h1.congr fun t ht => ?_).union_of_isClosed (h2.congr fun t ht => ?_) isClosed_Icc
    isClosed_Icc
  · rcases ht.2.lt_or_eq with h | rfl
    · rw [glue_of_lt h, Function.update_of_ne h.ne]
    · rw [glue_self, Function.update_self]
  · rcases ht.1.lt_or_eq with h | rfl
    · rw [glue_of_gt h, Function.update_of_ne h.ne']
    · rw [glue_self, Function.update_self]

/-- Where ribbons lie behind one another, their directions are not parallel in the projection. -/
def IsTransverse (T : Figure C) : Prop :=
  ∀ z ∈ T.1, ∀ z' ∈ T.1, z.1.2 = z'.1.2 → z.1 ≠ z'.1 →
    z.2.1.2.1 * z'.2.1.2.2 ≠ z'.2.1.2.1 * z.2.1.2.2

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Ribbons cross transversely in elementary ribbon graphs. -/
theorem IsPiece.isTransverse {T : Figure C} (hT : IsRegularCurve T) {a b : ℝ}
    (hs : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b) {l m : List (C × Bool)} {p : Piece C l m}
    (H : IsPiece T a b p) : IsTransverse T := by
  obtain ⟨-, c, d, hac, hcd, hdb, hl, hm, hp⟩ := H
  intro w hw w' hw' hww hne
  have ht : w.1.2.2 = w'.1.2.2 := by rw [hww]
  rcases lt_or_ge w.1.2.2 c with h1 | h1
  · exact absurd ((hl _ ⟨(hs w hw).1, h1⟩).eq_of_snd_eq hw hw' rfl ht.symm (by rw [hww])).1 hne
  rcases lt_or_ge d w.1.2.2 with h2 | h2
  · exact absurd ((hm _ ⟨h2, (hs w hw).2⟩).eq_of_snd_eq hw hw' rfl ht.symm (by rw [hww])).1 hne
  rcases p with ⟨x, y, front⟩ | ⟨X, ε⟩ | ⟨X, ε⟩ | f
  · obtain ⟨rfl, -, z, hz, z', hz', hall, -, -, hslope, k, k'⟩ := hp
    have hwc := le_antisymm h2 h1
    rcases (hall w hw).1 hwc with e | e <;> rcases (hall w' hw').1 (ht ▸ hwc) with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · rw [ne_eq, ← div_eq_div_iff (right_ne_zero_of_mul (hT.along_of_eq hz hw e k).2.ne')
        (right_ne_zero_of_mul (hT.along_of_eq hz' hw' e' k').2.ne'), hT.slope_eq hz hw e,
        hT.slope_eq hz' hw' e']
      exact hslope.ne'
    · rw [ne_eq, ← div_eq_div_iff (right_ne_zero_of_mul (hT.along_of_eq hz' hw e k').2.ne')
        (right_ne_zero_of_mul (hT.along_of_eq hz hw' e' k).2.ne'), hT.slope_eq hz' hw e,
        hT.slope_eq hz hw' e']
      exact hslope.ne
    · exact absurd (e.trans e'.symm) hne
  iterate 2
    obtain ⟨rfl, -, z, hz, hall⟩ := hp
    have hwc := le_antisymm h2 h1
    exact absurd (((hall w hw).1 hwc).trans ((hall w' hw').1 (ht ▸ hwc)).symm) hne
  · obtain ⟨-, κ, -, -, -, hlt, hlt', hin⟩ := hp
    obtain ⟨q, hq⟩ := hin w hw ⟨h1, h2⟩
    obtain ⟨q', hq'⟩ := hin w' hw' (ht ▸ ⟨h1, h2⟩)
    have h3 : q.1.2 = q'.1.2 := le_antisymm
      (not_lt.1 fun h => ((hlt _ _).2 h).ne (by rw [hq, hq', ht]))
      (not_lt.1 fun h => ((hlt _ _).2 h).ne (by rw [hq, hq', ht]))
    have h4 : q.1.1 = q'.1.1 := le_antisymm
      (not_lt.1 fun h => (hlt' _ _ h3.symm h).ne (by rw [hq, hq', hww]))
      (not_lt.1 fun h => (hlt' _ _ h3 h).ne (by rw [hq, hq', hww]))
    exact absurd (hq.symm.trans ((congrArg κ (Subtype.ext (Prod.ext h4 h3))).trans hq')) hne

/-- **Crossings by strands.**  A ribbon graph between two heights is a crossing exactly when its
ribbons are two strands which run from the lower to the upper height and change their sides once,
one behind the other and not in the same direction, and the planes of both heights are transverse to
them. -/
theorem isPiece_crossing_iff {T : Figure C} (hT : IsRegularCurve T) {a b : ℝ} (hc : T.2 = ∅)
    (hs : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b) (hf : ∀ z ∈ T.1, (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1)
    {x y : C × Bool} {front : Bool} : IsPiece T a b (Piece.crossing x y front) ↔
      (∃ (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (m : ℝ), m ∈ Ioo a b ∧
        IsStrands T ![x, y] (fun _ => a) (fun _ => b) γ ∧
        (∀ h ∈ Ico a m, (γ 0 h).2.1 < (γ 1 h).2.1) ∧ (∀ h ∈ Ioc m b, (γ 1 h).2.1 < (γ 0 h).2.1) ∧
        (γ 0 m).2.1 = (γ 1 m).2.1 ∧
          if front then (γ 1 m).1 < (γ 0 m).1 else (γ 0 m).1 < (γ 1 m).1) ∧
      IsTransverseLevel T a ∧ IsTransverseLevel T b ∧ IsTransverse T := by
  constructor
  · intro H
    have htr := H.isTransverse hT hs
    obtain ⟨-, c, _, hac, -, hcb, hl, hm, rfl, -, H⟩ := H
    obtain ⟨z, hz, z', hz', hall, hy, hfr, hslope, h1, h2⟩ := H
    obtain ⟨α, hα, hP⟩ := hT.exists_strands (by simp) hl
    obtain ⟨δ, hδ, hQ⟩ := hT.exists_strands (by simp) hm
    have hzc : z.1.2.2 = c := (hall z hz).2 (Or.inl rfl)
    have hzc' : z'.1.2.2 = c := (hall z' hz').2 (Or.inr rfl)
    have h0 := right_ne_zero_of_mul h1.2.ne'
    have h0' := right_ne_zero_of_mul h2.2.ne'
    have hyy : z.1.2 = z'.1.2 := Prod.ext hy (hzc.trans hzc'.symm)
    have hα' : ∀ t ∈ Ico a c, (α 0 t).2.1 < (α 1 t).2.1 := fun t ht =>
      (hP t ht).strictMono (show (0 : Fin 2) < 1 by decide)
    have hδ' : ∀ t ∈ Ioc c b, (δ 0 t).2.1 < (δ 1 t).2.1 := fun t ht =>
      (hQ t ht).strictMono (show (0 : Fin 2) < 1 by decide)
    have hcross : ∀ w ∈ T.1, w.1.2.2 = z.1.2.2 → w.1 = z.1 ∨ w.1 = z'.1 := fun w hw h =>
      (hall w hw).1 (h.trans hzc)
    obtain ⟨hα0, hα1⟩ := hT.tendsto_crossing hz hz' h0 h0' hyy hslope hcross
      (l := 𝓝[Ico a c] c) (f := α 0) (g := α 1) (by rw [hzc]; exact nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht => ⟨⟨(hP t ht).exists_mem _, (hP t ht).height _⟩,
        ⟨(hP t ht).exists_mem _, (hP t ht).height _⟩,
        mul_pos_of_neg_of_neg (sub_neg.2 (ht.2.trans_eq hzc.symm)) (sub_neg.2 (hα' t ht))⟩)
    obtain ⟨hδ1, hδ0⟩ := hT.tendsto_crossing hz hz' h0 h0' hyy hslope hcross
      (l := 𝓝[Ioc c b] c) (f := δ 1) (g := δ 0) (by rw [hzc]; exact nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun t ht => ⟨⟨(hQ t ht).exists_mem _, (hQ t ht).height _⟩,
        ⟨(hQ t ht).exists_mem _, (hQ t ht).height _⟩,
        mul_pos (sub_pos.2 (hzc.trans_lt ht.1)) (sub_pos.2 (hδ' t ht))⟩)
    refine ⟨⟨![glue c (α 0) z.1 (δ 1), glue c (α 1) z'.1 (δ 0)], c, ⟨hac, hcb⟩,
      ⟨fun i => ?_, fun i h hh => ?_, fun w hw => ?_, fun i h hh => ?_, fun i h hh w hw hi => ?_⟩,
      fun h hh => ?_, fun h hh => ?_, ?_, ?_⟩, (hl a ⟨le_rfl, hac⟩).isTransverseLevel,
      (hm b ⟨hcb, le_rfl⟩).isTransverseLevel, htr⟩
    · fin_cases i
      exacts [continuousOn_glue hac hcb (hα 0) (hδ 1) hα0 hδ1,
        continuousOn_glue hac hcb (hα 1) (hδ 0) hα1 hδ0]
    · rcases lt_trichotomy h c with h' | rfl | h'
      · fin_cases i <;> simpa [glue_of_lt h'] using (hP h ⟨hh.1, h'⟩).height _
      · fin_cases i <;> simpa [glue_self]
      · fin_cases i <;> simpa [glue_of_gt h'] using (hQ h ⟨h', hh.2⟩).height _
    · obtain ⟨h1', h2'⟩ := hs w hw
      rcases lt_trichotomy w.1.2.2 c with h' | h' | h'
      · obtain ⟨i, hi⟩ := (hP _ ⟨h1', h'⟩).exists_eq w hw rfl
        refine ⟨i, _, hs w hw, ?_⟩
        fin_cases i <;> simpa [glue_of_lt h'] using hi
      · rcases (hall w hw).1 h' with e | e
        exacts [⟨0, c, ⟨hac.le, hcb.le⟩, by simp [glue_self, e]⟩,
          ⟨1, c, ⟨hac.le, hcb.le⟩, by simp [glue_self, e]⟩]
      · obtain ⟨i, hi⟩ := (hQ _ ⟨h', h2'⟩).exists_eq w hw rfl
        fin_cases i
        exacts [⟨1, _, hs w hw, by simpa [glue_of_gt h'] using hi⟩,
          ⟨0, _, hs w hw, by simpa [glue_of_gt h'] using hi⟩]
    · rcases lt_trichotomy h c with h' | rfl | h'
      · fin_cases i <;> simpa [glue_of_lt h'] using (hP h ⟨hh.1, h'⟩).exists_mem _
      · fin_cases i
        exacts [⟨z, hz, by simp [glue_self]⟩, ⟨z', hz', by simp [glue_self]⟩]
      · fin_cases i <;> simpa [glue_of_gt h'] using (hQ h ⟨h', hh.2⟩).exists_mem _
    · rcases lt_trichotomy h c with h' | rfl | h'
      · have := (hP h ⟨hh.1.le, h'⟩).along w hw
        fin_cases i
        exacts [this 0 (by simpa [glue_of_lt h'] using hi),
          this 1 (by simpa [glue_of_lt h'] using hi)]
      · fin_cases i
        exacts [hT.along_of_eq hz hw (by simpa [glue_self] using hi) h1,
          hT.along_of_eq hz' hw (by simpa [glue_self] using hi) h2]
      · have := (hQ h ⟨h', hh.2.le⟩).along w hw
        fin_cases i
        exacts [this 1 (by simpa [glue_of_gt h'] using hi),
          this 0 (by simpa [glue_of_gt h'] using hi)]
    · simpa [glue_of_lt hh.2] using hα' h hh
    · simpa [glue_of_gt hh.1] using hδ' h hh
    · simpa [glue_self] using hy
    · simpa [glue_self] using hfr
  · rintro ⟨⟨γ, m, hm, hγ, h1, h2, h3, h4⟩, ha, hb, ht⟩
    have hfin : ∀ k l : Fin 2, k < l → k = 0 ∧ l = 1 := by decide
    refine ⟨fun z hz _ => hf z hz, m, m, hm.1, le_rfl, hm.2, fun h hh => ?_, fun h hh => ?_, rfl,
      by simp [hc], ?_⟩
    · refine hγ.isRowAt (w := [x, y]) (f := id) hT (by simp) ?_ (fun _ => hm.1.trans hm.2)
        (fun k => ⟨⟨hh.1, hh.2.le.trans hm.2.le⟩, by fin_cases k <;> rfl⟩) (fun i _ => ⟨i, rfl⟩)
        fun k l hkl => ?_
      · rcases hh.1.eq_or_lt with rfl | h'
        exacts [ha, hγ.isTransverseLevel (by simp [hc]) fun _ _ => ⟨h', hh.2.trans hm.2⟩]
      · obtain ⟨rfl, rfl⟩ := hfin k l hkl
        exact h1 h hh
    · refine hγ.isRowAt (w := [y, x]) (f := ![1, 0]) hT (by simp) ?_ (fun _ => hm.1.trans hm.2)
        (fun k => ⟨⟨hm.1.le.trans hh.1.le, hh.2⟩, by fin_cases k <;> rfl⟩)
        (fun i _ => ⟨![1, 0] i, by fin_cases i <;> rfl⟩) fun k l hkl => ?_
      · rcases hh.2.eq_or_lt with rfl | h'
        exacts [hb, hγ.isTransverseLevel (by simp [hc]) fun _ _ => ⟨hm.1.trans hh.1, h'⟩]
      · obtain ⟨rfl, rfl⟩ := hfin k l hkl
        exact h2 h hh
    · have hm' := Ioo_subset_Icc_self hm
      obtain ⟨z, hz, hz1⟩ := hγ.exists_mem 0 m hm'
      obtain ⟨z', hz', hz1'⟩ := hγ.exists_mem 1 m hm'
      have k1 := hγ.along 0 m hm z hz hz1
      have k2 := hγ.along 1 m hm z' hz' hz1'
      have hzm : z.1.2.2 = m := by rw [hz1, hγ.height 0 m hm']
      have hzm' : z'.1.2.2 = m := by rw [hz1', hγ.height 1 m hm']
      have hyy : z.1.2 = z'.1.2 := Prod.ext (by rw [hz1, hz1', h3]) (hzm.trans hzm'.symm)
      have hne : z.1 ≠ z'.1 := fun e => by
        rw [hz1, hz1'] at e
        rw [e] at h4
        cases front <;> simp at h4
      refine ⟨z, hz, z', hz', fun w hw => ⟨fun hwm => ?_, ?_⟩, by rw [hyy], by rwa [hz1, hz1'], ?_,
        k1, k2⟩
      · obtain ⟨i, t, ht, hi⟩ := hγ.exists_eq w hw
        obtain rfl : t = m := by rw [← hγ.height i t ht, hi, hwm]
        fin_cases i
        exacts [Or.inl (hi.symm.trans hz1.symm), Or.inr (hi.symm.trans hz1'.symm)]
      · rintro (e | e) <;> rw [e]
        exacts [hzm, hzm']
      · refine lt_of_le_of_ne ?_ (mt (div_eq_div_iff (right_ne_zero_of_mul k2.2.ne')
          (right_ne_zero_of_mul k1.2.ne')).1 (ht z' hz' z hz hyy.symm hne.symm))
        have : (𝓝[Ioc m b] m).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hm.2.ne]
          exact left_mem_Icc.2 hm.2.le
        have hsub : Ioc m b ⊆ Icc a b := fun t ht => ⟨hm.1.le.trans ht.1.le, ht.2⟩
        refine hT.slope_le hz hz' (right_ne_zero_of_mul k1.2.ne')
          (right_ne_zero_of_mul k2.2.ne') hyy (l := 𝓝[Ioc m b] m) (f := γ 0) (g := γ 1)
          (hz1 ▸ (hγ.continuousOn 0 m hm').mono hsub) (hz1' ▸ (hγ.continuousOn 1 m hm').mono hsub)
          (eventually_mem_nhdsWithin.mono fun t ht => ⟨⟨?_, hγ.height 0 t (hsub ht)⟩, ⟨?_,
            hγ.height 1 t (hsub ht)⟩, ?_⟩)
        · exact hγ.exists_mem 0 t (hsub ht)
        · exact hγ.exists_mem 1 t (hsub ht)
        · rw [hzm]
          exact mul_pos (sub_pos.2 ht.1) (sub_pos.2 (h2 t ht))

/-- **Minima by strands.**  A ribbon graph between two heights is a minimum exactly when its ribbons
are two strands which run side by side from one point to the upper height, and the plane there is
transverse to them. -/
theorem isPiece_cup_iff {T : Figure C} (hT : IsRegularCurve T) {a b : ℝ} (hc : T.2 = ∅)
    (hs : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b) (hf : ∀ z ∈ T.1, (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1)
    {X : C} {ε : Bool} : IsPiece T a b (Piece.cup X ε) ↔
      (∃ (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (m : ℝ), m ∈ Ioo a b ∧
        IsStrands T ![(X, ε), (X, !ε)] (fun _ => m) (fun _ => b) γ ∧ γ 0 m = γ 1 m ∧
        ∀ h ∈ Ioc m b, (γ 0 h).2.1 < (γ 1 h).2.1) ∧ IsTransverseLevel T b := by
  have hfin : ∀ k l : Fin 2, k < l → k = 0 ∧ l = 1 := by decide
  have hlab : ([(X, ε), (X, !ε)] : List (C × Bool)).get = ![(X, ε), (X, !ε)] := by
    funext i
    fin_cases i <;> rfl
  let σ : Fin ([] : List (C × Bool)).length ⊕ Fin [(X, ε), (X, !ε)].length ≃ Fin 2 :=
    Equiv.emptySum (Fin 0) (Fin 2)
  constructor
  · rintro ⟨-, c, _, hac, -, hcb, hl, hm, rfl, -, z, hz, hall⟩
    obtain ⟨⟨γ, hγ, hp, -, hlt⟩, -, hb⟩ := (rows_iff_strands hT (by simp) hac hcb hc hs
      (fun _ => ⟨.inr ⟨0, by simp⟩⟩)).1 ⟨hl, hm, fun w hw => (hall w hw).1⟩
    refine ⟨⟨fun i => γ (.inr i), c, ⟨hac, hcb⟩, ?_, (hp _).trans (hp _).symm, hlt _ _ ?_⟩, hb⟩
    · rw [← hlab]
      exact hγ.comp_equiv σ.symm
    · exact (by decide : (0 : Fin 2) < 1)
  · rintro ⟨⟨γ, m, hm, hγ, h1, h2⟩, hb⟩
    have hσ : IsStrands T (Sum.elim ([] : List (C × Bool)).get [(X, ε), (X, !ε)].get)
        (Sum.elim (fun _ => a) fun _ => m) (Sum.elim (fun _ => m) fun _ => b) (γ ∘ σ) := by
      have h1 : Sum.elim ([] : List (C × Bool)).get [(X, ε), (X, !ε)].get =
          ![(X, ε), (X, !ε)] ∘ σ :=
        funext fun i => i.casesOn (fun i => i.elim0) fun i => congrFun hlab i
      have h2 : (Sum.elim (fun _ => a) fun _ => m) = (fun _ => m) ∘ σ :=
        funext fun i => i.casesOn (fun i => i.elim0) fun i => rfl
      have h3 : (Sum.elim (fun _ => m) fun _ => b) = (fun _ => b) ∘ σ :=
        funext fun i => i.casesOn (fun i => i.elim0) fun i => rfl
      rw [h1, h2, h3]
      exact hγ.comp_equiv σ
    have hσm : ∀ i, (γ ∘ σ) i m = γ 0 m := by
      have h0 : ∀ i : Fin 2, γ i m = γ 0 m := Fin.forall_fin_two.2 ⟨rfl, h1.symm⟩
      exact fun i => h0 (σ i)
    have ha : ∀ z ∈ T.1, z.1.2.2 ≠ a := fun z hz h => by
      obtain ⟨i, t, ht, hi⟩ := hγ.exists_eq z hz
      rw [← hi, hγ.height i t ht] at h
      exact (h ▸ ht.1).not_gt hm.1
    obtain ⟨hl, hu, hp⟩ := (rows_iff_strands hT (by simp) hm.1 hm.2 hc hs (l := [])
      (m := [(X, ε), (X, !ε)]) (fun _ => ⟨.inr ⟨0, by simp⟩⟩) (p := γ 0 m)).2
      ⟨⟨γ ∘ σ, hσ, hσm, fun i => i.elim0, fun i j hij h hh => by
        obtain ⟨rfl, rfl⟩ := hfin i j hij; exact h2 h hh⟩,
        ⟨fun z hz h => absurd h (ha z hz), by simp [hc]⟩, hb⟩
    obtain ⟨z, hz, hz1⟩ := hγ.exists_mem 0 m ⟨le_rfl, hm.2.le⟩
    have hzm : z.1.2.2 = m := by rw [hz1, hγ.height 0 m ⟨le_rfl, hm.2.le⟩]
    exact ⟨fun w hw _ => hf w hw, m, m, hm.1, le_rfl, hm.2, hl, hu, rfl, by simp [hc], z, hz,
      fun w hw => ⟨fun h => (hp w hw h).trans hz1.symm, fun h => by rw [h, hzm]⟩⟩

/-- **Maxima by strands.**  A ribbon graph between two heights is a maximum exactly when its ribbons
are two strands which run side by side from the lower height to one point, and the plane there is
transverse to them. -/
theorem isPiece_cap_iff {T : Figure C} (hT : IsRegularCurve T) {a b : ℝ} (hc : T.2 = ∅)
    (hs : ∀ z ∈ T.1, z.1.2.2 ∈ Icc a b) (hf : ∀ z ∈ T.1, (z.1, z.2.1, (1, 0, 0), z.2.2.2) ∈ T.1)
    {X : C} {ε : Bool} : IsPiece T a b (Piece.cap X ε) ↔
      (∃ (γ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (m : ℝ), m ∈ Ioo a b ∧
        IsStrands T ![(X, ε), (X, !ε)] (fun _ => a) (fun _ => m) γ ∧ γ 0 m = γ 1 m ∧
        ∀ h ∈ Ico a m, (γ 0 h).2.1 < (γ 1 h).2.1) ∧ IsTransverseLevel T a := by
  have hfin : ∀ k l : Fin 2, k < l → k = 0 ∧ l = 1 := by decide
  have hlab : ([(X, ε), (X, !ε)] : List (C × Bool)).get = ![(X, ε), (X, !ε)] := by
    funext i
    fin_cases i <;> rfl
  let σ : Fin [(X, ε), (X, !ε)].length ⊕ Fin ([] : List (C × Bool)).length ≃ Fin 2 :=
    Equiv.sumEmpty (Fin 2) (Fin 0)
  constructor
  · rintro ⟨-, c, _, hac, -, hcb, hl, hm, rfl, -, z, hz, hall⟩
    obtain ⟨⟨γ, hγ, hp, hlt, -⟩, ha, -⟩ := (rows_iff_strands hT (by simp) hac hcb hc hs
      (fun _ => ⟨.inl ⟨0, by simp⟩⟩)).1 ⟨hl, hm, fun w hw => (hall w hw).1⟩
    refine ⟨⟨fun i => γ (.inl i), c, ⟨hac, hcb⟩, ?_, (hp _).trans (hp _).symm, hlt _ _ ?_⟩, ha⟩
    · rw [← hlab]
      exact hγ.comp_equiv σ.symm
    · exact (by decide : (0 : Fin 2) < 1)
  · rintro ⟨⟨γ, m, hm, hγ, h1, h2⟩, ha⟩
    have hσ : IsStrands T (Sum.elim [(X, ε), (X, !ε)].get ([] : List (C × Bool)).get)
        (Sum.elim (fun _ => a) fun _ => m) (Sum.elim (fun _ => m) fun _ => b) (γ ∘ σ) := by
      have h1 : Sum.elim [(X, ε), (X, !ε)].get ([] : List (C × Bool)).get =
          ![(X, ε), (X, !ε)] ∘ σ :=
        funext fun i => i.casesOn (fun i => congrFun hlab i) fun i => i.elim0
      have h2 : (Sum.elim (fun _ => a) fun _ => m) = (fun _ => a) ∘ σ :=
        funext fun i => i.casesOn (fun i => rfl) fun i => i.elim0
      have h3 : (Sum.elim (fun _ => m) fun _ => b) = (fun _ => m) ∘ σ :=
        funext fun i => i.casesOn (fun i => rfl) fun i => i.elim0
      rw [h1, h2, h3]
      exact hγ.comp_equiv σ
    have hσm : ∀ i, (γ ∘ σ) i m = γ 0 m := by
      have h0 : ∀ i : Fin 2, γ i m = γ 0 m := Fin.forall_fin_two.2 ⟨rfl, h1.symm⟩
      exact fun i => h0 (σ i)
    have hb : ∀ z ∈ T.1, z.1.2.2 ≠ b := fun z hz h => by
      obtain ⟨i, t, ht, hi⟩ := hγ.exists_eq z hz
      rw [← hi, hγ.height i t ht] at h
      exact (h ▸ ht.2).not_gt hm.2
    obtain ⟨hl, hu, hp⟩ := (rows_iff_strands hT (by simp) hm.1 hm.2 hc hs
      (l := [(X, ε), (X, !ε)]) (m := []) (fun _ => ⟨.inl ⟨0, by simp⟩⟩) (p := γ 0 m)).2
      ⟨⟨γ ∘ σ, hσ, hσm, fun i j hij h hh => by
        obtain ⟨rfl, rfl⟩ := hfin i j hij; exact h2 h hh, fun i => i.elim0⟩,
        ha, fun z hz h => absurd h (hb z hz), by simp [hc]⟩
    obtain ⟨z, hz, hz1⟩ := hγ.exists_mem 0 m ⟨hm.1.le, le_rfl⟩
    have hzm : z.1.2.2 = m := by rw [hz1, hγ.height 0 m ⟨hm.1.le, le_rfl⟩]
    exact ⟨fun w hw _ => hf w hw, m, m, hm.1, le_rfl, hm.2, hl, hu, rfl, by simp [hc], z, hz,
      fun w hw => ⟨fun h => (hp w hw h).trans hz1.symm, fun h => by rw [h, hzm]⟩⟩

end Published2.RibbonSlices
