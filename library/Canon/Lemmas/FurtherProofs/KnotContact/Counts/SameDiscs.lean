/-
Discs that are the same maps up to symmetries.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# Discs as maps of the half plane

A disc on a link is known by its restriction to the open half plane.  A symmetry that carries one
disc to another fixes the puncture at infinity: the limits of the boundary on the two sides of a
puncture are the two ends of a chord, in opposite orders at infinity and at negative punctures, and
the chords at the two positive punctures of a disc that is counted by the product go in opposite
directions.

## Main definitions

* `KnotContact.ConeDisc.toLinkDisc`: a disc of a conormal torus as one of a link.

## Main results

* `KnotContact.LinkDisc.isSame_iff`, `KnotContact.ConeDisc.isSame_iff`: two discs are the same
  when they are the same maps up to symmetries.
-/

open Set Filter Topology UpperHalfPlane ContactCurves.ConormalDGA
open scoped MatrixGroups

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- Increasing lists with the same members are equal. -/
private theorem exists_cast {m n : ℕ} {f : Fin m → ℝ} {g : Fin n → ℝ} (hf : StrictMono f)
    (hg : StrictMono g) (h : range f = range g) : ∃ e : m = n, ∀ i, g (Fin.cast e i) = f i := by
  have e : m = n := by
    have h1 := congrArg Nat.card (congrArg ((↑) : Set ℝ → Type) h)
    rwa [Nat.card_range_of_injective hf.injective, Nat.card_range_of_injective hg.injective,
      Nat.card_fin, Nat.card_fin] at h1
  subst e
  exact ⟨rfl, fun i => congrFun ((hf.range_inj hg).1 h).symm i⟩

/-- Two segments of the flow do not lead back. -/
private theorem false_of_flow {x : Phase} (hx : x.2 ≠ 0) {T T' : ℝ} (hT : 0 < T) (hT' : 0 ≤ T')
    (h : reebFlow T' (reebFlow T x) = x) : False := by
  have h1 := congrArg Prod.fst h
  simp only [reebFlow, add_assoc, add_eq_left, ← add_smul] at h1
  exact smul_ne_zero (add_pos_of_pos_of_nonneg hT hT').ne' hx h1

/-- The covectors of a chord are not zero. -/
private theorem LinkChord.start_ne_zero (c : LinkChord K p) : c.start.2 ≠ 0 :=
  norm_ne_zero_iff.1 (c.norm_start ▸ one_ne_zero)

/-- Chords with the same ends are equal. -/
private theorem LinkChord.eq_of_endAt {c c' : LinkChord K p} {b b' : Bool}
    (h : c.endAt b = c'.endAt b') (h' : c.endAt (!b) = c'.endAt !b') : c = c' ∧ b = b' := by
  have key {c c' : LinkChord K p} (h : c.start = c'.start) (h' : c.finish = c'.finish) :
      c = c' := by
    refine LinkChord.ext h (smul_left_injective ℝ c.start_ne_zero
      (add_left_cancel (a := c.start.1) ?_))
    have h1 := congrArg Prod.fst h'
    rwa [LinkChord.finish, LinkChord.finish, ← h] at h1
  have key' {c c' : LinkChord K p} (h : c.start = c'.finish) (h' : c.finish = c'.start) : False :=
    false_of_flow c'.start_ne_zero c'.length_pos c.length_pos.le (by
      rw [← LinkChord.finish, ← h]
      exact h')
  cases b <;> cases b'
  exacts [⟨key h h', rfl⟩, (key' h h').elim, (key' h' h).elim, ⟨key h' h, rfl⟩]

/-- The two ends of a chord differ. -/
private theorem LinkChord.endAt_ne (c : LinkChord K p) (b : Bool) : c.endAt b ≠ c.endAt !b := by
  have h : c.start ≠ c.finish := fun h =>
    false_of_flow c.start_ne_zero c.length_pos le_rfl (by
      rw [← LinkChord.finish, ← h]
      simp [reebFlow])
  cases b
  exacts [h, h.symm]

/-- The limits of the boundary of a disc at the ends. -/
private theorem tendsto_ends (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) :
    (Tendsto (fun t : ℝ => unitCovector (D.toFun t)) atTop (𝓝 D.top.start) ∧
      Tendsto (fun t : ℝ => unitCovector (D.toFun t)) atBot (𝓝 D.top.finish)) ∧
    ∀ i, Tendsto (fun t : ℝ => unitCovector (D.toFun t)) (𝓝[>] D.puncture i)
        (𝓝 ((D.chord i).endAt (D.isPositive i))) ∧
      Tendsto (fun t : ℝ => unitCovector (D.toFun t)) (𝓝[<] D.puncture i)
        (𝓝 ((D.chord i).endAt !D.isPositive i)) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, R, hR, hp⟩
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  have hu := D.isFramedDisc hF
  have h0 (c) : (F c).curve 0 = c.start := (hF c).2.1.endAt_fst false
  have h1 (c) : (F c).curve Real.pi = c.finish := (hF c).2.1.endAt_fst true
  refine ⟨⟨h0 _ ▸ hu.tendsto_atBot_atTop.2, h1 _ ▸ hu.tendsto_atBot_atTop.1⟩, fun i => ?_⟩
  have h2 := hu.tendsto_left_right i
  rw [LinkDisc.framedEnd] at h2
  cases hb : D.isPositive i <;> rw [hb] at h2
  · rw [cond_false, h0, h1] at h2
    exact h2.symm
  · simp only [cond_true, LinkCoordinates.FramedChord.reverse, sub_zero, sub_self, h0, h1] at h2
    exact h2.symm

/-- The limits of the boundary at the two sides of a point. -/
private theorem exists_limits (hp : ∀ s, K 0 s ≠ p) (D : LinkDisc K p J) (t : ℝ) : ∃ x y : Phase,
    Tendsto (fun t : ℝ => unitCovector (D.toFun t)) (𝓝[>] t) (𝓝 x) ∧
      Tendsto (fun t : ℝ => unitCovector (D.toFun t)) (𝓝[<] t) (𝓝 y) ∧
        ((∀ i, t ≠ D.puncture i) → x = y) ∧
          ∀ i, t = D.puncture i → x = (D.chord i).endAt (D.isPositive i) ∧
            y = (D.chord i).endAt !D.isPositive i := by
  by_cases h : ∀ i, t ≠ D.puncture i
  · have hm {s : ℝ} (h : ∀ i, s ≠ D.puncture i) : (s : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i hi => h i (Complex.ofReal_injective hi)⟩
    have hc : Tendsto (fun t : ℝ => unitCovector (D.toFun t)) (𝓝 t)
        (𝓝 (unitCovector (D.toFun t))) :=
      (continuousAt_unitCovector (D.fibre_ne_zero _ (hm h))).tendsto.comp
        ((D.contDiffOn.continuousOn _ (hm h)).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨Complex.continuous_ofReal.tendsto t, (eventually_all.2 fun i =>
            eventually_ne_nhds (h i)).mono fun s hs => hm hs⟩))
    exact ⟨_, _, hc.mono_left nhdsWithin_le_nhds, hc.mono_left nhdsWithin_le_nhds, fun _ => rfl,
      fun i hi => absurd hi (h i)⟩
  · push Not at h
    obtain ⟨i, rfl⟩ := h
    have h := (tendsto_ends hp D).2 i
    refine ⟨_, _, h.1, h.2, fun h => absurd rfl (h i), fun j hj => ?_⟩
    rw [D.puncture_strictMono.injective hj]
    exact ⟨rfl, rfl⟩

/-- A disc is continuous up to the boundary. -/
private theorem tendsto_toFun (D : LinkDisc K p J) {t : ℝ} (ht : ∀ i, t ≠ D.puncture i)
    {ι : Type*} {l : Filter ι} {f : ι → ℂ} (hf : Tendsto f l (𝓝 t)) (h : ∀ᶠ i in l, 0 < (f i).im) :
    Tendsto (fun i => D.toFun (f i)) l (𝓝 (D.toFun t)) := by
  have hm : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  refine (D.contDiffOn.continuousOn _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hf, ?_⟩)
  exact h.mono fun i hi => ⟨hi.le, fun j hj => hi.ne' (by rw [hj, Complex.ofReal_im])⟩

/-- Maps which agree up to a symmetry on the half plane agree on the boundary. -/
private theorem toFun_eq {D E : LinkDisc K p J} {g : SL(2, ℝ)} {c : ℝ}
    (h : HalfMap.move g c D.isDisc.halfMap = E.isDisc.halfMap) {s t : ℝ}
    (hs : ∀ i, s ≠ E.puncture i) (ht : ∀ i, t ≠ D.puncture i) (hg : g 1 0 * s + g 1 1 ≠ 0)
    (hst : t = (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1)) :
    E.toFun s = ((D.toFun t).1, c • (D.toFun t).2) := by
  have h1 : Tendsto (fun y : ℝ => (s : ℂ) + y * Complex.I) (𝓝[>] 0) (𝓝 s) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℂ => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) (𝓝 s) (𝓝 t) := by
    rw [hst]
    push_cast
    refine ContinuousAt.tendsto (ContinuousAt.div₀ (by fun_prop) (by fun_prop) ?_)
    exact_mod_cast hg
  have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < ((s : ℂ) + y * Complex.I).im :=
    eventually_nhdsWithin_of_forall fun y hy => by simpa using hy
  have key (y : ℝ) (hy : 0 < ((s : ℂ) + y * Complex.I).im) :=
    coe_specialLinearGroup_apply g ⟨(s : ℂ) + y * Complex.I, hy⟩
  have h3 := tendsto_toFun E hs h1 hy
  have h4 := tendsto_toFun D ht (h2.comp h1) (hy.mono fun y hy => by
    have := (g • (⟨(s : ℂ) + y * Complex.I, hy⟩ : ℍ)).im_pos
    rwa [← coe_im, key] at this)
  refine tendsto_nhds_unique h3 ((((continuous_fst.tendsto _).comp h4).prodMk_nhds
    (((continuous_snd.tendsto _).comp h4).const_smul c)).congr' (hy.mono fun y hy => ?_))
  have h5 := DFunLike.congr_fun h (⟨(s : ℂ) + y * Complex.I, hy⟩ : ℍ)
  refine Eq.trans ?_ h5
  simp only [HalfMap.move, IsDisc.halfMap, ContinuousMap.coe_mk, key, Function.comp_apply]
  rfl

/-- The boundary of the second disc has the limits of the first one. -/
private theorem tendsto_boundary {D E : LinkDisc K p J} {g : SL(2, ℝ)} {c : ℝ} (hc : 0 < c)
    (h : HalfMap.move g c D.isDisc.halfMap = E.isDisc.halfMap) {l l' : Filter ℝ} {x : Phase}
    (hx : Tendsto (fun t : ℝ => unitCovector (D.toFun t)) l' (𝓝 x)) (hl : l ≤ cofinite)
    (hl' : l' ≤ cofinite)
    (ht : Tendsto (fun s => (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1)) l l') :
    Tendsto (fun t : ℝ => unitCovector (E.toFun t)) l (𝓝 x) := by
  have hne {l : Filter ℝ} (hl : l ≤ cofinite) {n : ℕ} (x : Fin n → ℝ) : ∀ᶠ s in l, ∀ i, s ≠ x i :=
    eventually_all.2 fun i => hl (finite_singleton (x i)).compl_mem_cofinite
  have hg : {s | g 1 0 * s + g 1 1 = 0}.Subsingleton := fun s hs t ht => by
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    rw [mem_ofPred_eq] at hs ht
    have h1 : g 1 0 * (s - t) = 0 := by linear_combination hs - ht
    refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left fun h0 => ?_)
    have h2 : g 1 1 = 0 := by simpa [h0] using hs
    simp [h0, h2] at hdet
  refine (hx.comp ht).congr' ?_
  filter_upwards [hne hl E.puncture, hl hg.finite.compl_mem_cofinite,
    ht.eventually (hne hl' D.puncture)] with s h1 h2 h3
  rw [Function.comp_apply, toFun_eq h h1 h3 h2 rfl]
  exact (unitCovector_scaleFibre hc _).symm

/-- A symmetry that carries a disc to a disc fixes infinity. -/
private theorem entry_eq_zero (hp : ∀ s, K 0 s ≠ p) {D E : LinkDisc K p J} {g : SL(2, ℝ)} {c : ℝ}
    (hc : 0 < c) (h : HalfMap.move g c D.isDisc.halfMap = E.isDisc.halfMap)
    (hD : ∀ i, D.isPositive i = true → E.top.IsToKnot ∧ (D.chord i).IsFromKnot) : g 1 0 = 0 := by
  by_contra hr
  obtain ⟨x, y, hright, hleft, hne, hend⟩ := exists_limits hp D (g 0 0 / g 1 0)
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have hr2 : 0 < g 1 0 ^ 2 := by positivity
  -- the symmetry as a translate of an inverse
  have hm {l : Filter ℝ} (hl : l ≤ cofinite) :
      (fun s => g 0 0 / g 1 0 - (g 1 0 ^ 2 * s + g 1 0 * g 1 1)⁻¹) =ᶠ[l]
        fun s => (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1) := by
    filter_upwards [hl (finite_singleton (-(g 1 1 / g 1 0))).compl_mem_cofinite] with s hs
    have h1 : g 1 0 * s + g 1 1 ≠ 0 := fun h0 => hs (by
      rw [mem_singleton_iff]
      field_simp
      linarith)
    have h2 : g 1 0 ^ 2 * s + g 1 0 * g 1 1 = g 1 0 * (g 1 0 * s + g 1 1) := by ring
    rw [h2, mul_inv, eq_div_iff h1, sub_mul, mul_assoc _⁻¹, inv_mul_cancel₀ h1, mul_one]
    field_simp
    linear_combination hdet
  have h1 : E.top.start = y := by
    have h3 := tendsto_nhdsWithin_iff.1 (tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_atTop_add_const_right atTop (g 1 0 * g 1 1) (tendsto_id.const_mul_atTop hr2)))
    refine tendsto_nhds_unique (tendsto_ends hp E).1.1 (tendsto_boundary hc h hleft
      atTop_le_cofinite ((nhdsLT_le_nhdsNE _).trans (nhdsNE_le_cofinite _))
      ((tendsto_nhdsWithin_iff.2 ⟨(h3.1.const_sub (g 0 0 / g 1 0)).trans_eq (by rw [sub_zero]),
        h3.2.mono fun s hs => ?_⟩).congr' (hm atTop_le_cofinite)))
    exact sub_lt_self _ (mem_Ioi.1 hs)
  have h2 : E.top.finish = x := by
    have h3 := tendsto_nhdsWithin_iff.1 (tendsto_inv_atBot_nhdsLT_zero.comp
      (tendsto_atBot_add_const_right atBot (g 1 0 * g 1 1) (tendsto_id.const_mul_atBot hr2)))
    refine tendsto_nhds_unique (tendsto_ends hp E).1.2 (tendsto_boundary hc h hright
      atBot_le_cofinite ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _))
      ((tendsto_nhdsWithin_iff.2 ⟨(h3.1.const_sub (g 0 0 / g 1 0)).trans_eq (by rw [sub_zero]),
        h3.2.mono fun s hs => ?_⟩).congr' (hm atBot_le_cofinite)))
    exact lt_sub_iff_add_lt.2 (add_lt_of_neg_right _ (mem_Iio.1 hs))
  by_cases hi : ∀ i, g 0 0 / g 1 0 ≠ D.puncture i
  · exact E.top.endAt_ne false (h1.trans ((hne hi).symm.trans h2.symm))
  push Not at hi
  obtain ⟨i, hi⟩ := hi
  obtain ⟨h3, h4⟩ := hend i hi
  cases hb : D.isPositive i with
  | false =>
    rw [hb] at h3 h4
    exact absurd (LinkChord.eq_of_endAt (b := false) (b' := true) (h1.trans h4) (h2.trans h3)).2
      (by simp)
  | true =>
    obtain ⟨h5, h6⟩ := hD i hb
    rw [hb] at h4
    obtain ⟨s, hs, -⟩ := h6.1
    exact hp s (hs.trans ((congrArg Prod.fst (h1.trans h4)).symm.trans h5.1.1))

/-- Discs that agree up to an affine symmetry are the same. -/
private theorem isSame_of_affine (hp : ∀ s, K 0 s ≠ p) {D E : LinkDisc K p J} {a b c : ℝ}
    (ha : 0 < a) (hc : 0 < c)
    (htend : ∀ {l l' : Filter ℝ} {x : Phase},
      Tendsto (fun t : ℝ => unitCovector (D.toFun t)) l' (𝓝 x) → l ≤ cofinite → l' ≤ cofinite →
        Tendsto (fun s => a * s + b) l l' →
          Tendsto (fun t : ℝ => unitCovector (E.toFun t)) l (𝓝 x))
    (hE : ∀ z ∈ puncturedHalf E.puncture, (∀ s : ℝ, s = z → ∀ i, a * s + b ≠ D.puncture i) →
      E.toFun z = ((D.toFun (a * z + b)).1, c • (D.toFun (a * z + b)).2)) : D.IsSame E := by
  -- the punctures and the chords correspond
  have key (s : ℝ) : ((∀ i, s ≠ E.puncture i) ↔ ∀ i, a * s + b ≠ D.puncture i) ∧
      ∀ i j, s = E.puncture i → a * s + b = D.puncture j →
        E.chord i = D.chord j ∧ E.isPositive i = D.isPositive j := by
    obtain ⟨-, -, hleft, hright⟩ := tendsto_lineMap ha b s
    obtain ⟨x, y, h1, h2, h3, h4⟩ := exists_limits hp D (a * s + b)
    obtain ⟨x', y', h1', h2', h3', h4'⟩ := exists_limits hp E s
    obtain rfl : x' = x := tendsto_nhds_unique h1' (htend h1
      ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _))
      ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) hright)
    obtain rfl : y' = y := tendsto_nhds_unique h2' (htend h2
      ((nhdsLT_le_nhdsNE _).trans (nhdsNE_le_cofinite _))
      ((nhdsLT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) hleft)
    refine ⟨⟨fun h i hi => ?_, fun h i hi => ?_⟩, fun i j hi hj => ?_⟩
    · exact (D.chord i).endAt_ne _ ((h4 i hi).1.symm.trans ((h3' h).trans (h4 i hi).2))
    · exact (E.chord i).endAt_ne _ ((h4' i hi).1.symm.trans ((h3 h).trans (h4' i hi).2))
    · exact LinkChord.eq_of_endAt ((h4' i hi).1.symm.trans (h4 j hj).1)
        ((h4' i hi).2.symm.trans (h4 j hj).2)
  obtain ⟨htop, hbot, -, -⟩ := tendsto_lineMap ha b 0
  have hstart : D.top.start = E.top.start :=
    tendsto_nhds_unique (htend (tendsto_ends hp D).1.1 atTop_le_cofinite atTop_le_cofinite htop)
      (tendsto_ends hp E).1.1
  have hfinish : D.top.finish = E.top.finish :=
    tendsto_nhds_unique (htend (tendsto_ends hp D).1.2 atBot_le_cofinite atBot_le_cofinite hbot)
      (tendsto_ends hp E).1.2
  have hrange : range D.puncture = range fun i => a * E.puncture i + b := by
    ext t
    have h1 : a * ((t - b) / a) + b = t := by
      field_simp
      ring
    have h2 := (key ((t - b) / a)).1
    rw [h1] at h2
    refine ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩ <;> by_contra hn
    · exact h2.1 (fun j hj => hn ⟨j, by simpa only [← hj] using h1⟩) i hi.symm
    · refine h2.2 (fun j hj => hn ⟨j, hj.symm⟩) i ?_
      rw [← hi]
      field_simp
      ring
  obtain ⟨e, he⟩ := exists_cast D.puncture_strictMono (fun i j hij => by
    simpa using mul_lt_mul_of_pos_left (E.puncture_strictMono hij) ha) hrange
  refine ⟨a, ha, b, c, hc, e, (LinkChord.eq_of_endAt (b := false) (b' := false) hstart hfinish).1,
    fun i => ?_, fun z hz => hE z hz fun s hs => (key s).1.1 fun i hi => hz.2 i (by rw [← hs, hi])⟩
  have h := (key _).2 _ _ rfl (he i)
  exact ⟨h.1, h.2, (he i).symm⟩

/-- Two discs with one positive puncture, or two of the shape counted by the product, are the same
when they are the same maps up to symmetries. -/
theorem LinkDisc.isSame_iff (hp : ∀ s, K 0 s ≠ p) {D E : LinkDisc K p J}
    (h : D.IsDifferentialShape ∧ E.IsDifferentialShape ∨ D.IsProductShape ∧ E.IsProductShape) :
    D.IsSame E ↔
      HalfMap.IsMoved (Units.posSubgroup ℝ) D.isDisc.halfMap E.isDisc.halfMap := by
  constructor
  · rintro ⟨a, ha, b, c, hc, -, -, -, hE⟩
    have hs := Real.sqrt_pos.2 ha
    let g : SL(2, ℝ) := ⟨!![√a, b / √a; 0, (√a)⁻¹], by simp [hs.ne']⟩
    refine ⟨g, Units.mk0 c hc.ne', hc, ContinuousMap.ext fun z => Eq.symm ?_⟩
    have hg : ((g • z : ℍ) : ℂ) = a * z + b := by
      have hs' : ((√a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      have h2 : ((√a : ℝ) : ℂ) * (√a : ℝ) = a := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
      rw [coe_specialLinearGroup_apply]
      simp [g]
      field_simp
      rw [sq, h2, mul_comm]
    refine (hE z ⟨z.im_pos.le, fun i hi => z.im_pos.ne' ?_⟩).trans ?_
    · rw [← coe_im, hi, Complex.ofReal_im]
    · rw [← hg]
      rfl
  · rintro ⟨g, c, hc, h'⟩
    have hr := entry_eq_zero hp hc h' fun i hi => by
      obtain ⟨h, -⟩ | ⟨⟨-, h0, -, h1, h2⟩, h3, -⟩ := h
      · rw [h i] at hi
        exact absurd hi (by simp)
      · obtain h4 | h4 := (Nat.le_sub_one_of_lt i.2).lt_or_eq
        · rw [h2 i h4] at hi
          exact absurd hi (by simp)
        · exact ⟨h3, (Fin.ext h4.symm : (⟨D.arity - 1, Nat.sub_one_lt_of_lt h0⟩ : Fin D.arity) =
            i) ▸ h1⟩
    have hdet : g 0 0 * g 1 1 = 1 := by
      have := g.2
      rwa [Matrix.det_fin_two, hr, mul_zero, sub_zero] at this
    have h00 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have h11 : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
    have hm (s : ℝ) : (g 0 0 * s + g 0 1) / (g 1 0 * s + g 1 1) =
        g 0 0 ^ 2 * s + g 0 0 * g 0 1 := by
      rw [hr, zero_mul, zero_add, div_eq_iff h11]
      linear_combination -(g 0 0 * s + g 0 1) * hdet
    refine isSame_of_affine hp (a := g 0 0 ^ 2) (b := g 0 0 * g 0 1) (by positivity) hc
      (fun hx hl hl' ht => tendsto_boundary hc h' hx hl hl' (by simpa only [hm] using ht))
      fun z hz hzs => ?_
    rcases hz.1.eq_or_lt with h0 | h0
    · obtain ⟨s, rfl⟩ : ∃ s : ℝ, (s : ℂ) = z := ⟨z.re, Complex.ext rfl h0⟩
      have h1 := toFun_eq h' (fun i hi => hz.2 i (congrArg _ hi)) (hzs s rfl)
        (by rwa [hr, zero_mul, zero_add]) (hm s).symm
      exact_mod_cast h1
    · have hd : (g 0 0 : ℂ) * g 1 1 = 1 := by exact_mod_cast hdet
      have h2 : ((g • (⟨z, h0⟩ : ℍ) : ℍ) : ℂ) =
          ((g 0 0 ^ 2 : ℝ) : ℂ) * z + ((g 0 0 * g 0 1 : ℝ) : ℂ) := by
        rw [coe_specialLinearGroup_apply, hr]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_zero, zero_mul,
          zero_add]
        rw [div_eq_iff (Complex.ofReal_ne_zero.2 h11)]
        push_cast
        linear_combination -((g 0 0 : ℂ) * z + g 0 1) * hd
      rw [← h2]
      exact (DFunLike.congr_fun h' (⟨z, h0⟩ : ℍ)).symm

theorem ReebChord.toLinkChord_injective :
    Function.Injective (ReebChord.toLinkChord (K := K) p) := fun _ _ h =>
  ReebChord.ext (congrArg LinkChord.start h) (congrArg LinkChord.length h)

variable (p) in
/-- A disc of a conormal torus as a disc of a link. -/
def ConeDisc.toLinkDisc (D : ConeDisc K J) : LinkDisc K p J where
  arity := D.arity
  puncture := D.puncture
  puncture_strictMono := D.puncture_strictMono
  isPositive _ := false
  toFun := D.toFun
  top := D.positive.toLinkChord p
  chord i := (D.negative i).toLinkChord p
  shape := .inl fun _ => rfl
  contDiffOn := D.contDiffOn
  fibre_ne_zero := D.fibre_ne_zero
  holomorphic := D.holomorphic
  boundary s hs := .inl (D.boundary s hs)
  asymptotic_top := D.isDisc.asymptotic_top
  asymptotic := D.isDisc.asymptotic
  cylindrical := D.cylindrical

/-- Two discs of a conormal torus are the same when they are the same discs of a link. -/
theorem ConeDisc.isSame_toLinkDisc {D E : ConeDisc K J} :
    (D.toLinkDisc p).IsSame (E.toLinkDisc p) ↔ D.IsSame E := by
  constructor
  · rintro ⟨a, ha, b, c, hc, e, htop, hi, hE⟩
    exact ⟨a, ha, b, c, hc, e, ReebChord.toLinkChord_injective htop, fun i =>
      ⟨ReebChord.toLinkChord_injective (hi i).1, (hi i).2.2⟩, hE⟩
  · rintro ⟨a, ha, b, c, hc, e, htop, hi, hE⟩
    exact ⟨a, ha, b, c, hc, e, congrArg (ReebChord.toLinkChord p) htop, fun i =>
      ⟨congrArg (ReebChord.toLinkChord p) (hi i).1, rfl, (hi i).2⟩, hE⟩

/-- Two discs of a conormal torus are the same when they are the same maps up to symmetries. -/
theorem ConeDisc.isSame_iff (D E : ConeDisc K J) :
    D.IsSame E ↔ HalfMap.IsMoved (Units.posSubgroup ℝ) D.halfMap E.halfMap := by
  obtain ⟨p, hp⟩ := (ae_forall_ne (K.contDiff 0)).exists
  rw [← isSame_toLinkDisc (p := p), LinkDisc.isSame_iff hp (.inl ⟨fun _ => rfl, fun _ => rfl⟩)]
  rfl

end KnotContact
