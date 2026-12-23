/-
Closed curves that are cut at two levels give a framed tangle.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.LevelCut

/-!
# Closed curves cut at two levels

Closed curves with fields along them are cut at the heights `0` and `h`.  If they cross these levels
vertically and what lies between them is embedded in a box, the parts between the two levels are the
components of a framed tangle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.IsCuttable`: such curves.

## Main results

* `FurtherNotions.RelativeHandlebody.IsCuttable.exists_framedTangle`: the framed tangle.
-/

open Set Function Filter Topology TangleB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A map that is smooth near a compact interval agrees near it with a smooth map. -/
theorem exists_contDiff_eventuallyEq_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b : ℝ} (hf : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ ∀ x ∈ Icc a b, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (U := interior {y | ContDiffAt ℝ ∞ f y}) isCompact_Icc isOpen_interior
    fun x hx => mem_interior_iff_mem_nhds.2 (hf x hx)
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · exact hχ.contDiffAt.smul (interior_subset (hCU hx))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      rw [hχ0 y hy, zero_smul]
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [hy, one_smul]

/-- The closed curves `Q i`, with the fields `F i` along them, can be **cut** at the levels `0` and
`h`: they cross these levels vertically with the field `(0, -1, 0)`, and what lies between them is
embedded in the box of width `w`, the fields being nowhere tangent.  The continuous function `H i`
is the height of `Q i` near the part between the levels; the curves and fields need not be
continuous elsewhere. -/
structure IsCuttable (w h : ℝ) {n : ℕ} (H : Fin n → ℝ → ℝ) (Q F : Fin n → ℝ → ℝ × ℝ × ℝ) :
    Prop where
  width_pos : 0 < w
  height_pos : 0 < h
  continuous : ∀ i, Continuous (H i)
  periodic : ∀ i, Periodic (H i) 1
  periodic_curve : ∀ i, Periodic (Q i) 1
  periodic_field : ∀ i, Periodic (F i) 1
  smooth : ∀ i u, H i u ∈ Icc 0 h → ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (Q i) v ∧
    ContDiffAt ℝ ∞ (F i) v ∧ (Q i v).2.2 = H i v
  deriv_ne_zero : ∀ i u, H i u ∈ Icc 0 h → deriv (Q i) u ≠ 0
  not_tangent : ∀ i u, H i u ∈ Icc 0 h → ∀ x : ℝ, F i u ≠ x • deriv (Q i) u
  mem_box : ∀ i u, H i u ∈ Icc 0 h → 0 < (Q i u).1 ∧ (Q i u).1 < w ∧ |(Q i u).2.1| < 1
  vertical : ∀ i u, H i u = 0 ∨ H i u = h → (Q i u).2.1 = 0 ∧
    ∀ᶠ v in 𝓝 u, (deriv (Q i) v).1 = 0 ∧ (deriv (Q i) v).2.1 = 0 ∧ F i v = (0, -1, 0)
  injective : ∀ i j u v, H i u ∈ Icc 0 h → H j v ∈ Icc 0 h → Q i u = Q j v →
    i = j ∧ ∃ k : ℤ, u = v + k

namespace IsCuttable

variable {w h : ℝ} {n : ℕ} {H : Fin n → ℝ → ℝ} {Q F : Fin n → ℝ → ℝ × ℝ × ℝ}
  (hQ : IsCuttable w h H Q F)

include hQ

/-- The two levels themselves belong to the closed interval between them. -/
theorem mem_Icc_of_or {i : Fin n} {u : ℝ} (hu : H i u = 0 ∨ H i u = h) : H i u ∈ Icc 0 h := by
  rcases hu with e | e <;> rw [e]
  · exact ⟨le_rfl, hQ.height_pos.le⟩
  · exact ⟨hQ.height_pos.le, le_rfl⟩

/-- The levels are crossed with nonzero vertical speed. -/
theorem exists_hasDerivAt {i : Fin n} {u : ℝ} (hu : H i u = 0 ∨ H i u = h) :
    ∃ d, d ≠ 0 ∧ HasDerivAt (H i) d u := by
  have hm := hQ.mem_Icc_of_or hu
  have hs := hQ.smooth i u hm
  obtain ⟨h1, h2, -⟩ := (hQ.vertical i u hu).2.self_of_nhds
  have hd := (hs.self_of_nhds.1.differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt (fun v => (Q i v).2.2) (deriv (Q i) u).2.2 u :=
    (hasDerivAt_coords hd).2.2
  exact ⟨_, fun h0 => hQ.deriv_ne_zero i u hm (Prod.ext h1 (Prod.ext h2 h0)),
    h3.congr_of_eventuallyEq (hs.mono fun v hv => hv.2.2.symm)⟩

/-- The height has a nonzero derivative where the curves cross the levels. -/
theorem deriv_height_ne_zero {i : Fin n} {u : ℝ} (hu : H i u = 0 ∨ H i u = h) :
    deriv (H i) u ≠ 0 := by
  obtain ⟨d, hd, h1⟩ := hQ.exists_hasDerivAt hu
  rwa [h1.deriv]

omit hQ in
/-- An arc between the two levels: the curve `p.1` from the parameter `p.2.1` to `p.2.2`. -/
def IsArc (h : ℝ) (H : Fin n → ℝ → ℝ) (p : Fin n × ℝ × ℝ) : Prop :=
  IsSpan (H p.1) 0 h p.2.1 p.2.2 ∧ p.2.1 ∈ Ico (0 : ℝ) 1

/-- There are finitely many arcs. -/
theorem finite_isArc : {p | IsArc h H p}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : Fin n × ℝ × ℝ => (p.1, p.2.1)) ?_ ?_
  · have hfin : ∀ i (L : ℝ), L = 0 ∨ L = h → {u | u ∈ Icc (0 : ℝ) 1 ∧ H i u = L}.Finite :=
      fun i L hL => finite_setOf_eq_of_hasDerivAt (hQ.continuous i) fun u _ e =>
        hQ.exists_hasDerivAt (by rwa [e])
    refine (finite_iUnion fun i => ((hfin i 0 (Or.inl rfl)).union
      (hfin i h (Or.inr rfl))).image fun u => (i, u)).subset ?_
    rintro _ ⟨⟨i, s, t⟩, hp, rfl⟩
    have hs : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hp.2
    exact mem_iUnion.2 ⟨i, s, hp.1.2.1.imp (fun e => ⟨hs, e⟩) fun e => ⟨hs, e⟩, rfl⟩
  · rintro ⟨i, s, t⟩ hp ⟨i', s', t'⟩ hp' e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min hp.1.1 hp'.1.1)
    obtain ⟨-, rfl⟩ := hp.1.eq_of_mem_Ioo hp'.1 ⟨hm1, hm2.trans_le (min_le_left _ _)⟩
      ⟨hm1, hm2.trans_le (min_le_right _ _)⟩
    rfl

/-- Two arcs with a common point are equal, and the point has one parameter. -/
theorem eq_of_isArc {p p' : Fin n × ℝ × ℝ} (hp : IsArc h H p) (hp' : IsArc h H p') {τ τ' : ℝ}
    (hτ : τ ∈ Icc p.2.1 p.2.2) (hτ' : τ' ∈ Icc p'.2.1 p'.2.2) (e : Q p.1 τ = Q p'.1 τ') :
    p = p' ∧ τ = τ' := by
  have h0 := hQ.height_pos.le
  obtain ⟨i, s, t⟩ := p
  obtain ⟨i', s', t'⟩ := p'
  obtain ⟨h1, k, rfl⟩ := hQ.injective _ _ _ _ (hp.1.mem_Icc h0 hτ) (hp'.1.mem_Icc h0 hτ') e
  obtain rfl : i = i' := h1
  have h2 := hp'.1.add_int (hQ.periodic i) k
  obtain ⟨h3, h4⟩ := hp.1.eq_of_mem_Icc h2 (hQ.deriv_height_ne_zero hp.1.2.2.1)
    (hQ.deriv_height_ne_zero h2.2.2.1) hτ ⟨by simpa using hτ'.1, by simpa using hτ'.2⟩
  have h5 : s ∈ Ico (0 : ℝ) 1 := hp.2
  have h6 : s' ∈ Ico (0 : ℝ) 1 := hp'.2
  have h3 : s = s' + k := h3
  have h4 : t = t' + k := h4
  have h7 : (-1 : ℝ) < k := by linarith [h5.1, h6.2]
  have h8 : (k : ℝ) < 1 := by linarith [h5.2, h6.1]
  have h9 : k = 0 := by
    have : -1 < k := by exact_mod_cast h7
    have : k < 1 := by exact_mod_cast h8
    omega
  subst h9
  rw [Int.cast_zero, add_zero] at h3 h4 ⊢
  exact ⟨by rw [h3, h4], rfl⟩

/-- Heights, curves and fields do not change if an integer is added to the parameter. -/
theorem periodic_int (i : Fin n) (u : ℝ) (k : ℤ) :
    H i (u + k) = H i u ∧ Q i (u + k) = Q i u ∧ F i (u + k) = F i u := by
  have h1 := (hQ.periodic i).int_mul k u
  have h2 := (hQ.periodic_curve i).int_mul k u
  have h3 := (hQ.periodic_field i).int_mul k u
  rw [mul_one] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A span lies in an arc, up to an integer. -/
theorem exists_isArc_of_isSpan {i : Fin n} {s t u : ℝ} (hst : IsSpan (H i) 0 h s t)
    (hu : u ∈ Icc s t) : ∃ p, IsArc h H p ∧ ∃ τ ∈ Icc p.2.1 p.2.2, Q p.1 τ = Q i u ∧
      F p.1 τ = F i u := by
  have h1 := hst.add_int (hQ.periodic i) (-⌊s⌋)
  have h2 := hQ.periodic_int i u (-⌊s⌋)
  refine ⟨(i, _, _), ⟨h1, ?_⟩, u + (-⌊s⌋ : ℤ), ⟨by simpa using hu.1, by simpa using hu.2⟩, h2.2.1,
    h2.2.2⟩
  have h3 : s + ((-⌊s⌋ : ℤ) : ℝ) = Int.fract s := by
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
  show s + ((-⌊s⌋ : ℤ) : ℝ) ∈ _
  rw [h3]
  exact ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩

/-- A point between the levels lies on an arc or on a curve that stays between them. -/
theorem exists_isArc {i : Fin n} {u : ℝ} (hu : H i u ∈ Icc 0 h) (hi : ¬ ∀ v, H i v ∈ Ioo 0 h) :
    ∃ p, IsArc h H p ∧ ∃ τ ∈ Icc p.2.1 p.2.2, Q p.1 τ = Q i u ∧ F p.1 τ = F i u := by
  have hc := hQ.continuous i
  by_cases hu' : H i u ∈ Ioo 0 h
  · obtain ⟨v, hv⟩ := not_forall.1 hi
    have key : ∀ k : ℤ, H i (v + k) ∉ Ioo 0 h := fun k => by rwa [(hQ.periodic_int i v k).1]
    obtain ⟨s, t, hst, hu2, -, -⟩ := exists_isSpan_of_mem_Ioo hc hu' (u₀ := v + (-⌈v - u⌉ : ℤ))
      (u₁ := v + (-⌊v - u⌋ : ℤ)) (by push_cast; linarith [Int.le_ceil (v - u)]) (key _)
      (by push_cast; linarith [Int.floor_le (v - u)]) (key _)
    exact hQ.exists_isArc_of_isSpan hst (Ioo_subset_Icc_self hu2)
  have hlev : H i u = 0 ∨ H i u = h := by
    rcases hu.1.eq_or_lt with e | e
    · exact Or.inl e.symm
    · exact Or.inr (hu.2.antisymm (not_lt.1 fun e' => hu' ⟨e, e'⟩))
  obtain ⟨d, hd, hd'⟩ := hQ.exists_hasDerivAt hlev
  have hper : ∀ k : ℤ, H i (u + k) ∉ Ioo 0 h := fun k => by rwa [(hQ.periodic_int i u k).1]
  rcases eventually_mem_Ioo_of_hasDerivAt hQ.height_pos hd' hd hlev with h1 | h1
  · obtain ⟨δ, hδ, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h1
    have hδ : δ < u := hδ
    obtain ⟨s, t, hst, h3, -, h4⟩ := exists_isSpan_of_mem_Ioo hc
      (τ := max ((δ + u) / 2) (u - 1 / 2))
      (h2 ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩)
      (u₀ := u + (-1 : ℤ)) (le_max_of_le_right (by push_cast; linarith)) (hper _)
      (max_le (by linarith) (by linarith)) hu'
    have h5 : t = u := h4.eq_or_lt.resolve_right fun h5 => notMem_Ioo_of_eq_or_eq hst.2.2.1
      (h2 ⟨lt_trans (lt_max_of_lt_left (by linarith)) h3.2, h5⟩)
    exact hQ.exists_isArc_of_isSpan hst ⟨h5 ▸ hst.1.le, h5.ge⟩
  · obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    have hδ : u < δ := hδ
    obtain ⟨s, t, hst, h3, h4, -⟩ := exists_isSpan_of_mem_Ioo hc
      (τ := min ((δ + u) / 2) (u + 1 / 2))
      (h2 ⟨lt_min (by linarith) (by linarith), min_lt_of_left_lt (by linarith)⟩)
      (u₀ := u) (le_min (by linarith) (by linarith)) hu' (u₁ := u + (1 : ℤ))
      (min_le_of_right_le (by push_cast; linarith)) (hper _)
    have h5 : u = s := h4.eq_or_lt.resolve_right fun h5 => notMem_Ioo_of_eq_or_eq hst.2.1
      (h2 ⟨h5, lt_trans h3.1 (min_lt_of_left_lt (by linarith))⟩)
    exact hQ.exists_isArc_of_isSpan hst ⟨h5.ge, h5 ▸ hst.1.le⟩

omit hQ in
/-- The parameter of the curve `p.1` at the parameter `u ∈ [0, 1]` of the arc. -/
def arcTime (p : Fin n × ℝ × ℝ) (u : ℝ) : ℝ :=
  (p.2.2 - p.2.1) * u + p.2.1

/-- The curves of the arcs, made smooth everywhere. -/
theorem exists_curve {p : Fin n × ℝ × ℝ} (hp : IsArc h H p) : ∃ G N : ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ N ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      G u = Q p.1 (arcTime p u) ∧ N u = F p.1 (arcTime p u) ∧
      ∀ᶠ v in 𝓝 u, deriv G v = (p.2.2 - p.2.1) • deriv (Q p.1) (arcTime p v) ∧
        N v = F p.1 (arcTime p v) := by
  have hc : ContDiff ℝ ∞ (arcTime p) := (contDiff_const.mul contDiff_id).add contDiff_const
  obtain ⟨G, hG, hGQ⟩ := exists_contDiff_eventuallyEq_Icc (a := 0) (b := 1)
    (f := fun u => (Q p.1 (arcTime p u), F p.1 (arcTime p u))) fun u hu => by
      filter_upwards [hc.continuous.continuousAt.eventually (hQ.smooth p.1 _
        (hp.1.mem_Icc hQ.height_pos.le (affine_mem_Icc hp.1.1 hu)))] with v hv
      exact (hv.1.comp v hc.contDiffAt).prodMk (hv.2.1.comp v hc.contDiffAt)
  refine ⟨fun u => (G u).1, fun u => (G u).2, hG.fst, hG.snd, fun u hu => ?_⟩
  have h1 : (fun u => (G u).1) =ᶠ[𝓝 u] fun u => Q p.1 (arcTime p u) :=
    (hGQ u hu).mono fun v hv => congrArg Prod.fst hv
  have h2 := (hGQ u hu).eq_of_nhds
  refine ⟨congrArg Prod.fst h2, congrArg Prod.snd h2, ?_⟩
  filter_upwards [h1.deriv, hGQ u hu] with v hv hv'
  refine ⟨hv.trans ?_, congrArg Prod.snd hv'⟩
  have h3 := deriv_comp_mul_left (p.2.2 - p.2.1) (fun v => Q p.1 (v + p.2.1)) v
  rwa [deriv_comp_add_const] at h3

/-- **The part between the levels is a framed tangle.** -/
theorem exists_framedTangle : ∃ (a c : ℕ) (S : FramedTangleB a c), S.width = w ∧ S.height = h ∧
    S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
    S.framing = {q | ∃ i u, H i u ∈ Icc 0 h ∧ q = (Q i u, F i u)} := by
  have : Finite {p // IsArc h H p} := hQ.finite_isArc.to_subtype
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin {p // IsArc h H p}
  obtain ⟨c, ⟨f⟩⟩ := Finite.exists_equiv_fin {i : Fin n // ∀ u, H i u ∈ Ioo 0 h}
  have h0 := hQ.height_pos.le
  choose G N hG hN hGN using fun x : Fin a => hQ.exists_curve (e.symm x).2
  have hcirc : ∀ (y : Fin c) u, H (f.symm y).1 u ∈ Icc 0 h := fun y u =>
    Ioo_subset_Icc_self ((f.symm y).2 u)
  have harc : ∀ (x : Fin a), ∀ u ∈ Icc (0 : ℝ) 1,
      H (e.symm x).1.1 (arcTime (e.symm x).1 u) ∈ Icc 0 h := fun x u hu =>
    (e.symm x).2.1.mem_Icc h0 (affine_mem_Icc (e.symm x).2.1.1 hu)
  have hbox : ∀ i u, H i u ∈ Ioo 0 h → Q i u ∈ openBox w h := fun i u hu => by
    have h1 := hQ.mem_box i u (Ioo_subset_Icc_self hu)
    have h2 := (hQ.smooth i u (Ioo_subset_Icc_self hu)).self_of_nhds.2.2
    have h3 := abs_lt.1 h1.2.2
    exact ⟨h1.1, h1.2.1, h3.1, h3.2, h2 ▸ hu.1, h2 ▸ hu.2⟩
  have hend : ∀ (x : Fin a) (b : Bool), H (e.symm x).1.1 (arcTime (e.symm x).1 b.toNat) = 0 ∨
      H (e.symm x).1.1 (arcTime (e.symm x).1 b.toNat) = h := fun x b => by
    have h1 := (e.symm x).2.1
    cases b
    · simpa [arcTime] using h1.2.1
    · simpa [arcTime] using h1.2.2.1
  have hb01 : ∀ b : Bool, (b.toNat : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp
  have hline : ∀ (x : Fin a) (b : Bool), G x b.toNat ∈ endLines w h := fun x b => by
    have h1 := harc x _ (hb01 b)
    have h2 := (hQ.smooth _ _ h1).self_of_nhds.2.2
    have h3 := hQ.mem_box _ _ h1
    rw [(hGN x _ (hb01 b)).1]
    refine ⟨h3.1, h3.2.1, (hQ.vertical _ _ (hend x b)).1, ?_⟩
    rw [h2]
    exact hend x b
  have hvert : ∀ (x : Fin a) (b : Bool), ∀ᶠ u in 𝓝 (b.toNat : ℝ),
      (deriv (G x) u).1 = 0 ∧ (deriv (G x) u).2.1 = 0 ∧ N x u = (0, -1, 0) := fun x b => by
    have hc : Continuous (arcTime (e.symm x).1) :=
      (continuous_const.mul continuous_id).add continuous_const
    filter_upwards [(hGN x _ (hb01 b)).2.2, hc.continuousAt.eventually
      (hQ.vertical _ _ (hend x b)).2] with u hu hu'
    rw [hu.1, hu.2, Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, hu'.1, hu'.2.1, hu'.2.2]
    simp
  have hG' : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, deriv (G x) u = ((e.symm x).1.2.2 - (e.symm x).1.2.1) •
      deriv (Q (e.symm x).1.1) (arcTime (e.symm x).1 u) := fun x u hu =>
    (hGN x u hu).2.2.self_of_nhds.1
  have hpos : ∀ x, (e.symm x).1.2.2 - (e.symm x).1.2.1 ≠ 0 := fun x =>
    (sub_pos.2 (e.symm x).2.1.1).ne'
  let S : FramedTangleB a c :=
    { width := w
      height := h
      width_pos := hQ.width_pos
      height_pos := hQ.height_pos
      arc := G
      circle := fun y => Q (f.symm y).1
      arc_contDiff := hG
      circle_contDiff := fun y => contDiff_iff_contDiffAt.2 fun u =>
        (hQ.smooth _ u (hcirc y u)).self_of_nhds.1
      circle_periodic := fun y => hQ.periodic_curve _
      arc_deriv_ne_zero := fun x u hu => by
        rw [hG' x u hu]
        exact smul_ne_zero (hpos x) (hQ.deriv_ne_zero _ _ (harc x u hu))
      circle_deriv_ne_zero := fun y u => hQ.deriv_ne_zero _ u (hcirc y u)
      arc_injective := fun x x' u hu u' hu' heq => by
        rw [(hGN x u hu).1, (hGN x' u' hu').1] at heq
        obtain ⟨h1, h2⟩ := hQ.eq_of_isArc (e.symm x).2 (e.symm x').2
          (affine_mem_Icc (e.symm x).2.1.1 hu) (affine_mem_Icc (e.symm x').2.1.1 hu') heq
        obtain rfl : x = x' := e.symm.injective (Subtype.ext h1)
        exact ⟨rfl, mul_left_cancel₀ (hpos x) (add_right_cancel h2)⟩
      circle_injective := fun y y' u hu u' hu' heq => by
        obtain ⟨h1, k, rfl⟩ := hQ.injective _ _ _ _ (hcirc y u) (hcirc y' u') heq
        obtain rfl : y = y' := f.symm.injective (Subtype.ext h1)
        have h2 : (-1 : ℝ) < k := by linarith [hu.1, hu'.2]
        have h3 : (k : ℝ) < 1 := by linarith [hu.2, hu'.1]
        have h4 : k = 0 := by
          have : -1 < k := by exact_mod_cast h2
          have : k < 1 := by exact_mod_cast h3
          omega
        simp [h4]
      arc_ne_circle := fun x y u hu u' heq => by
        rw [(hGN x u hu).1] at heq
        have h1 := (hQ.injective _ _ _ _ (harc x u hu) (hcirc y u') heq).1
        have h2 := hend x false
        rw [h1] at h2
        exact notMem_Ioo_of_eq_or_eq h2 ((f.symm y).2 _)
      arc_mem_openBox := fun x u hu => by
        rw [(hGN x u (Ioo_subset_Icc_self hu)).1]
        exact hbox _ _ ((e.symm x).2.1.2.2.2 _ (affine_mem_Ioo (e.symm x).2.1.1 hu))
      circle_mem_openBox := fun y u => hbox _ _ ((f.symm y).2 u)
      arc_zero_mem := fun x => by simpa using hline x false
      arc_one_mem := fun x => by simpa using hline x true
      arcFrame := N
      circleFrame := fun y => F (f.symm y).1
      arcFrame_not_tangent := fun x u hu r => by
        rw [hG' x u hu, (hGN x u hu).2.1, smul_smul]
        exact hQ.not_tangent _ _ (harc x u hu) _
      arcFrame_zero := fun x => by simpa using (hvert x false).self_of_nhds.2.2
      arcFrame_one := fun x => by simpa using (hvert x true).self_of_nhds.2.2
      arcFrame_contDiff := hN
      circleFrame_not_tangent := fun y u => hQ.not_tangent _ u (hcirc y u)
      circleFrame_periodic := fun y => hQ.periodic_field _
      circleFrame_contDiff := fun y => contDiff_iff_contDiffAt.2 fun u =>
        (hQ.smooth _ u (hcirc y u)).self_of_nhds.2.1 }
  have hnear : ∀ x, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
      (deriv (G x) u).1 = 0 ∧ (deriv (G x) u).2.1 = 0 ∧ N x u = (0, -1, 0) := fun x => by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hvert x false)
    obtain ⟨δ', hδ', h2⟩ := Metric.eventually_nhds_iff.1 (hvert x true)
    refine ⟨min δ δ' / 2, by positivity, ?_⟩
    have h3 := min_le_left δ δ'
    have h4 := min_le_right δ δ'
    rintro u (hu | hu)
    · refine h1 ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> simp <;> linarith [hu.1, hu.2]
    · refine h2 ?_
      rw [Real.dist_eq, abs_lt]
      constructor <;> simp <;> linarith [hu.1, hu.2]
  refine ⟨a, c, S, rfl, rfl, fun x => ?_, fun x => ?_, Set.ext fun q => ⟨?_, ?_⟩⟩
  · obtain ⟨ε, hε, h1⟩ := hnear x
    exact ⟨ε, hε, fun u hu => ⟨(h1 u hu).1, (h1 u hu).2.1⟩⟩
  · obtain ⟨ε, hε, h1⟩ := hnear x
    exact ⟨ε, hε, fun u hu => (h1 u hu).2.2⟩
  · rintro (⟨x, u, hu, rfl⟩ | ⟨y, u, rfl⟩)
    · exact ⟨_, _, harc x u hu, Prod.ext (hGN x u hu).1 (hGN x u hu).2.1⟩
    · exact ⟨_, u, hcirc y u, rfl⟩
  · rintro ⟨i, u, hu, rfl⟩
    by_cases hi : ∀ v, H i v ∈ Ioo 0 h
    · refine Or.inr ⟨f ⟨i, hi⟩, u, ?_⟩
      simp [S]
    · obtain ⟨p, hp, τ, hτ, h1, h2⟩ := hQ.exists_isArc hu hi
      have h3 : 0 < p.2.2 - p.2.1 := sub_pos.2 hp.1.1
      have h4 : (τ - p.2.1) / (p.2.2 - p.2.1) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 hτ.1) h3.le, (div_le_one h3).2 (by linarith [hτ.2])⟩
      have h5 : arcTime p ((τ - p.2.1) / (p.2.2 - p.2.1)) = τ := by
        rw [arcTime, mul_div_cancel₀ _ h3.ne', sub_add_cancel]
      refine Or.inl ⟨e ⟨p, hp⟩, _, h4, ?_⟩
      have h6 := hGN (e ⟨p, hp⟩) _ h4
      rw [e.symm_apply_apply, h5, h1, h2] at h6
      exact Prod.ext h6.1.symm h6.2.1.symm

end IsCuttable

end FurtherNotions.RelativeHandlebody

end
