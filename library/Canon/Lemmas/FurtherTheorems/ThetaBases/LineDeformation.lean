/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.StructureConstants
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Moving the end point of a broken line

A broken line moves with its end point: at every end point close to its own that is general
enough there is a line with the same monomials. A line is determined by its end point and its
monomials.

## Main statements

* `FurtherTheorems.ThetaBases.eventually_exists_isLineTo`;
* `FurtherTheorems.ThetaBases.eq_of_map_snd_eq`.
-/

noncomputable section

namespace FurtherTheorems.ThetaBases

open Cluster Matrix Finset Cluster.ScatteringDiagram Filter Topology

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

section General

variable {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k}

/-- Off the singular locus, the walls through a point are those through the points close to it on
their common hyperplane. -/
theorem eventually_wallsAt_eq {x : ι → ℝ} (hx : x ∉ 𝔇.singularLocus) {n : ex →₀ ℕ}
    (hn : ∀ W ∈ 𝔇.walls, x ∈ W.support → W.normal = n) (N : ℕ) :
    ∀ᶠ z in 𝓝 x, intPairing (wallNormal n) z = 0 → 𝔇.wallsAt N z = 𝔇.wallsAt N x := by
  classical
  have hfr : ∀ W ∈ 𝔇.walls, x ∉ intrinsicFrontier ℝ W.support := by
    simp only [singularLocus, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hx
    exact hx.1
  have key : ∀ W ∈ (𝔇.finite_nontrivialAt N).toFinset, ∀ᶠ z in 𝓝 x,
      intPairing (wallNormal n) z = 0 → (z ∈ W.support ↔ x ∈ W.support) := by
    intro W hW
    obtain ⟨hW, -⟩ := (Set.Finite.mem_toFinset _).1 hW
    by_cases hxW : x ∈ W.support
    · obtain ⟨U, hU, hUs⟩ := W.exists_nhds_of_notMem_intrinsicFrontier hxW (hfr W hW)
      filter_upwards [hU] with z hz h0
      exact iff_of_true (hUs z hz (by rw [hn W hW hxW]; exact h0)) hxW
    · filter_upwards [W.isClosed_support'.isOpen_compl.mem_nhds hxW] with z hz _
      exact iff_of_false hz hxW
  filter_upwards [(Finset.eventually_all _).2 key] with z hz h0
  ext W
  simp only [mem_wallsAt]
  exact and_congr_right fun hW => and_congr_left fun hN =>
    hz W ((Set.Finite.mem_toFinset _).2 ⟨hW, hN⟩) h0

variable [DecidableEq ι] {q : kˣ} {m₀ : ι → ℤ}

omit [Fintype ι] [DecidableEq ι] [CommRing k] in
/-- The last exponent is read off the monomials. -/
theorem lastExponent_congr {l l' : List (ℝ × k × (ι → ℤ))}
    (h : l'.map Prod.snd = l.map Prod.snd) : lastExponent m₀ l' = lastExponent m₀ l := by
  have := congrArg (fun L => (L.getLast?.map Prod.snd).getD m₀) h
  simpa [lastExponent, List.getLast?_map, Option.map_map, Function.comp_def] using this

omit [Fintype ι] [DecidableEq ι] in
/-- The last coefficient is read off the monomials. -/
theorem lastCoeff_congr {l l' : List (ℝ × k × (ι → ℤ))}
    (h : l'.map Prod.snd = l.map Prod.snd) : lastCoeff l' = lastCoeff l := by
  have := congrArg (fun L => (L.getLast?.map Prod.fst).getD 1) h
  simpa [lastCoeff, List.getLast?_map, Option.map_map, Function.comp_def] using this

/-- At a non-trivial bend the exponent is not parallel to the wall. -/
theorem wallHeight_ne_zero_of_bendCoeff {x : ι → ℝ} {n : ex →₀ ℕ} {m : ι → ℤ} {j : ℕ}
    (hj : 0 < j) (h : 𝔇.bendCoeff q x n m j ≠ 0) : wallHeight n m ≠ 0 := fun h0 => h <| by
  rw [bendCoeff_eq_wallProductAt, h0, wallFactor, Int.natAbs_zero, range_zero, prod_empty,
    PowerSeries.coeff_one, if_neg hj.ne', mul_zero]

/-- The last bend of a line: its walls share a primitive normal `n`, it is on the hyperplane of
`n`, and the time is determined by the end point and the exponent. -/
theorem exists_lastBend {y : ι → ℝ} {l : List (ℝ × k × (ι → ℤ))} {b : ℝ × k × (ι → ℤ)}
    (hl : IsLineTo 𝔇 q m₀ y (l ++ [b])) : ∃ (W : Wall B k) (j : ℕ), 0 < j ∧
      (∀ V ∈ 𝔇.walls, y + (-b.1) • (fun i => (b.2.2 i : ℝ)) ∈ V.support → V.normal = W.normal) ∧
      b.2.2 = lastExponent m₀ l + wallExponent B (j • W.normal) ∧
      b.2.1 = lastCoeff l * 𝔇.bendCoeff q (y + (-b.1) • fun i => (b.2.2 i : ℝ)) W.normal
        (lastExponent m₀ l) j ∧ b.2.1 ≠ 0 ∧
      wallHeight W.normal b.2.2 ≠ 0 ∧
      -b.1 = -intPairing (wallNormal W.normal) y / (wallHeight W.normal b.2.2 : ℝ) := by
  obtain ⟨-, -, -, n, hn, j, hj, he, hc, hc0⟩ := isLineTo_append_singleton.1 hl
  obtain ⟨W, hW, hWx⟩ := 𝔇.exists_wall_of_bendCoeff_ne_zero hj (right_ne_zero_of_mul (hc ▸ hc0))
  obtain rfl := hn W hW hWx
  rw [← wallExponent_nsmul] at he
  have hh : wallHeight W.normal b.2.2 ≠ 0 := by
    rw [he, wallHeight_add_nsmul W.skew]
    exact wallHeight_ne_zero_of_bendCoeff hj (right_ne_zero_of_mul (hc ▸ hc0))
  refine ⟨W, j, hj, hn, he, hc, hc0, hh, ?_⟩
  have hx := W.intPairing_eq_zero hWx
  rw [intPairing_add_right, intPairing_smul_right, intPairing_intCast, dotProduct_comm] at hx
  rw [eq_div_iff (Int.cast_ne_zero.2 hh), wallHeight]
  linarith

/-- **A line moves with its end point.** If the path of a line avoids the singular locus, then at
every end point close to its own that can be reached with its last exponent there is a line with
the same monomials. -/
theorem eventually_exists_isLineTo {l : List (ℝ × k × (ι → ℤ))} :
    ∀ {y : ι → ℝ}, IsLineTo 𝔇 q m₀ y l →
      (∀ t ≤ 0, brokenPath m₀ (l.map fun a => (a.1, a.2.2)) y t ∉ 𝔇.singularLocus) →
      ∀ᶠ z in 𝓝 y, IsArrivalPoint z (lastExponent m₀ l) →
        ∃ l', IsLineTo 𝔇 q m₀ z l' ∧ l'.map Prod.snd = l.map Prod.snd := by
  induction h : l.length generalizing l with
  | zero =>
    intro y _ _
    obtain rfl := List.length_eq_zero_iff.1 h
    exact Eventually.of_forall fun z _ => ⟨[], isLineTo_nil z, rfl⟩
  | succ N ih =>
    intro y hl hs
    obtain rfl | ⟨l, b, rfl⟩ := List.eq_nil_or_concat' l
    · simp at h
    have hlt : ∀ a ∈ l, a.1 < b.1 := fun a ha =>
      (List.pairwise_append.1 hl.1).2.2 a ha b (by simp)
    obtain ⟨hb0, hline, hne, -⟩ := isLineTo_append_singleton.1 hl
    obtain ⟨W, j, hj, hn, he, hc, hc0, hh, hb⟩ := exists_lastBend hl
    set n := W.normal
    set r := b.2.2
    have hxy : y + (-b.1) • (fun i => (r i : ℝ)) = bendPoint y r n := by rw [hb]; rfl
    rw [hxy] at hline hn hc
    have hs' : ∀ t ≤ 0, brokenPath m₀ ((shiftBends (-b.1) l).map fun a => (a.1, a.2.2))
        (bendPoint y r n) t ∉ 𝔇.singularLocus := fun t ht => by
      have := hs (t + b.1) (by linarith)
      rwa [brokenPath_append_singleton b l m₀ y _ (fun a ha => (hlt a ha).le) (by linarith),
        add_neg_cancel_right, hxy] at this
    have hxs : bendPoint y r n ∉ 𝔇.singularLocus := by
      have := hs' 0 le_rfl
      rw [brokenPath_eq_of_forall_lt] at this
      · simpa using this
      · intro a ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        simpa using hlt c hc
    have hcont : Continuous fun z => -intPairing (wallNormal n) z / (wallHeight n r : ℝ) :=
      (continuous_intPairing _).neg.div_const _
    have hbend : Continuous fun z => bendPoint z r n :=
      continuous_id.add (hcont.smul continuous_const)
    filter_upwards [hbend.continuousAt.eventually (ih (by simpa [shiftBends] using h) hline hs'),
      hbend.continuousAt.eventually (eventually_wallsAt_eq hxs hn (j * n.degree)),
      hcont.continuousAt.eventually (lt_mem_nhds (hb ▸ neg_pos.2 hb0))] with z h1 h2 h3 hz
    have hlast : lastExponent m₀ (l ++ [b]) = r := by simp [lastExponent, r]
    rw [hlast] at hz
    have hz0 : intPairing (wallNormal n) (bendPoint z r n) = 0 := by
      rw [bendPoint, intPairing_add_right, intPairing_smul_right, intPairing_intCast,
        dotProduct_comm, ← wallHeight, div_mul_cancel₀ _ (Int.cast_ne_zero.2 hh)]
      ring
    have hh' : wallHeight n (lastExponent m₀ l) ≠ 0 := by
      rwa [← wallHeight_add_nsmul W.skew n _ j, ← he]
    obtain ⟨l', hl', hmap⟩ := h1 (by
      rw [lastExponent_shiftBends]
      exact hz.add_smul hz0 (by rwa [dotProduct_comm]))
    have hmap' : l'.map Prod.snd = l.map Prod.snd := by
      rw [hmap, shiftBends, List.map_map]
      rfl
    have hgen : IsGenericOn (wallNormal n) (bendPoint z r n) := by
      obtain ⟨a, ha⟩ := hz.exists_isGenericOn_add_smul
        (-intPairing (wallNormal n) z / (wallHeight n r : ℝ))
      exact ha.of_intPairing_eq_zero (wallNormal_ne_zero W.normal_ne_zero') hz0
    set s := -intPairing (wallNormal n) z / (wallHeight n r : ℝ)
    refine ⟨shiftBends (-s) l' ++ [(-s, b.2)], isLineTo_append_singleton.2 ?_, ?_⟩
    · simp only [neg_neg, shiftBends_shiftBends, neg_add_cancel, shiftBends_zero,
        lastExponent_shiftBends, lastCoeff_shiftBends, lastExponent_congr hmap',
        lastCoeff_congr hmap']
      refine ⟨neg_lt_zero.2 h3, hl', hne, n, fun V _ hV => hgen.normal_eq W.normal_primitive
        V.normal_primitive (V.intPairing_eq_zero hV), j, hj, ?_, ?_, hc0⟩
      · rw [← wallExponent_nsmul]
        exact he
      · rw [hc, bendCoeff_eq_wallProductAt, bendCoeff_eq_wallProductAt, wallProductAt,
          wallProductAt, ← h2 hz0]
        rfl
    · simp only [List.map_append, shiftBends, List.map_map, List.map_cons, List.map_nil]
      exact congrArg (· ++ [b.2]) hmap'

/-- **A line is determined by its end point and its monomials.** -/
theorem eq_of_map_snd_eq {l l' : List (ℝ × k × (ι → ℤ))} : ∀ {y : ι → ℝ},
    IsLineTo 𝔇 q m₀ y l → IsLineTo 𝔇 q m₀ y l' → l'.map Prod.snd = l.map Prod.snd → l' = l := by
  induction h : l.length generalizing l l' with
  | zero =>
    intro y _ _ hmap
    obtain rfl := List.length_eq_zero_iff.1 h
    simpa using hmap
  | succ N ih =>
    intro y hl hl' hmap
    obtain rfl | ⟨l, b, rfl⟩ := List.eq_nil_or_concat' l
    · simp at h
    obtain rfl | ⟨l', b', rfl⟩ := List.eq_nil_or_concat' l'
    · simp at hmap
    rw [List.map_append, List.map_append] at hmap
    obtain ⟨hmap, hb⟩ := List.append_inj' hmap rfl
    have hb : b'.2 = b.2 := by simpa using hb
    obtain ⟨-, hline, -⟩ := isLineTo_append_singleton.1 hl
    obtain ⟨-, hline', -⟩ := isLineTo_append_singleton.1 hl'
    obtain ⟨W, j, hj, -, he, -, -, hh, ht⟩ := exists_lastBend hl
    obtain ⟨W', j', hj', -, he', -, -, hh', ht'⟩ := exists_lastBend hl'
    rw [hb, he, lastExponent_congr hmap] at he'
    have hn : j • W.normal = j' • W'.normal := by
      have := W.injective (add_left_cancel he')
      exact Finsupp.ext fun i => Int.ofNat.inj (congrFun this i)
    have hn' : W'.normal = W.normal :=
      eq_of_zsmul_wallNormal (a := j') (b := j) W.normal_primitive W'.normal_primitive
        (by exact_mod_cast hj'.ne') (by rw [← wallNormal_nsmul, ← wallNormal_nsmul, hn])
    rw [hn', hb, ← ht] at ht'
    have hbb : b' = b := Prod.ext (neg_injective ht') hb
    subst hbb
    have := ih (by simpa [shiftBends] using h) hline hline' (by
      simpa [shiftBends, List.map_map, Function.comp_def] using hmap)
    have := congrArg (shiftBends b'.1) this
    simp only [shiftBends_shiftBends, neg_add_cancel, shiftBends_zero] at this
    rw [this]

omit [DecidableEq ι] in
/-- A line to a general point is a broken line. -/
theorem exists_bends_eq (hm : m₀ ≠ 0) {z : ι → ℝ} (hz : IsGenericOn 0 z)
    {l : List (ℝ × k × (ι → ℤ))} (hl : IsLineTo 𝔇 q m₀ z l) :
    ∃ γ : QuantumBrokenLine 𝔇 q m₀ z, γ.bends = l :=
  ⟨⟨l, hm, hz.notMem_support 𝔇, hl.1, hl.2.1, hl.2.2, fun t ht =>
    (hl.exists_isGenericOn (hz.isArrivalPoint _) t ht).elim fun _ h =>
      h.notMem_singularLocus 𝔇⟩, rfl⟩

end General

/-! ### The number of broken lines -/

variable [DecidableEq ι] {k : Type*} [Field k] [CharZero k] {𝔇 : ScatteringDiagram B k}
  {d : ι → ℕ+} {m : ι → ℤ}

/-- A set on which a function has positive natural values has at most as many elements as the
values add up to. -/
theorem card_le_of_finsum_mem_eq {α : Type*} {s : Set α} (hs : s.Finite) {f : α → k}
    (hf : ∀ x ∈ s, f x ≠ 0 ∧ ∃ c : ℕ, f x = c) {N : ℕ} (hN : ∑ᶠ x ∈ s, f x = N) :
    s.ncard ≤ N := by
  choose g hg using fun x : α => fun hx : x ∈ s => (hf x hx).2
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, ← Finset.sum_attach,
    Finset.sum_congr rfl fun x _ => hg x.1 (hs.mem_toFinset.1 x.2), ← Nat.cast_sum,
    Nat.cast_inj] at hN
  rw [← hN, Set.ncard_eq_toFinset_card s hs, ← Finset.card_attach]
  refine Finset.card_eq_sum_ones _ |>.trans_le (Finset.sum_le_sum fun x _ => ?_)
  refine Nat.one_le_iff_ne_zero.2 fun h0 => (hf x.1 (hs.mem_toFinset.1 x.2)).1 ?_
  rw [hg x.1 (hs.mem_toFinset.1 x.2), h0, Nat.cast_zero]

/-- At a general point there are at most as many broken lines as the sums over broken lines add
up to. -/
theorem card_multiplierBrokenLine_le (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) {z : ι → ℝ} (hz : IsGenericOn 0 z)
    (hm : IsMultiplierExponent d m) {s : Finset (ex →₀ ℕ)} {N : (ex →₀ ℕ) → ℕ}
    (hN : ∀ ν, (𝔇.rescale d).lineSum 1 m z ν = N ν) (hs : ∀ ν, ν ∉ s → N ν = 0) :
    Finite (MultiplierBrokenLine 𝔇 d m z) ∧
      Nat.card (MultiplierBrokenLine 𝔇 d m z) ≤ ∑ ν ∈ s, N ν := by
  have hfib := h.finsum_mem_exponent_eq hinj hz hm
  have hle : ∀ ν, {x : ThetaTerm 𝔇 d m z | x.exponent = m + wallExponent B ν}.ncard ≤ N ν :=
    fun ν => card_le_of_finsum_mem_eq (hfib ν).1 (fun x _ => (h.coeff_term_ne_zero hm x).1)
      ((hfib ν).2.trans (hN ν))
  have huniv : (Set.univ : Set (ThetaTerm 𝔇 d m z)) ⊆
      ⋃ ν ∈ s, {x : ThetaTerm 𝔇 d m z | x.exponent = m + wallExponent B ν} := fun x _ => by
    obtain ⟨ν, hν⟩ := (h.coeff_term_ne_zero hm x).2
    refine Set.mem_biUnion (by_contra fun hνs => ?_) hν
    have h0 := hle ν
    rw [hs ν hνs, Nat.le_zero, Set.ncard_eq_zero (hfib ν).1] at h0
    exact Set.notMem_empty x (h0 ▸ hν)
  have hfin : (⋃ ν ∈ s, {x : ThetaTerm 𝔇 d m z | x.exponent = m + wallExponent B ν}).Finite :=
    s.finite_toSet.biUnion fun ν _ => (hfib ν).1
  have : Finite (ThetaTerm 𝔇 d m z) := Set.finite_univ_iff.1 (hfin.subset huniv)
  refine ⟨Finite.of_injective (Sum.inl : _ → ThetaTerm 𝔇 d m z) Sum.inl_injective, ?_⟩
  calc Nat.card (MultiplierBrokenLine 𝔇 d m z)
      ≤ Nat.card (ThetaTerm 𝔇 d m z) := Nat.card_le_card_of_injective _ Sum.inl_injective
    _ = (Set.univ : Set (ThetaTerm 𝔇 d m z)).ncard := (Set.ncard_univ _).symm
    _ ≤ _ := Set.ncard_le_ncard huniv hfin
    _ ≤ ∑ ν ∈ s, {x : ThetaTerm 𝔇 d m z | x.exponent = m + wallExponent B ν}.ncard :=
        Finset.set_ncard_biUnion_le s _
    _ ≤ ∑ ν ∈ s, N ν := Finset.sum_le_sum fun ν _ => hle ν

/-- **Finitely many broken lines at every point** of an open set, if the sums over broken lines
are the same at all its general points and have finite support. -/
theorem finite_multiplierBrokenLine_of_isOpen (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (hm : IsMultiplierExponent d m)
    {U : Set (ι → ℝ)} (hU : IsOpen U) {s : Finset (ex →₀ ℕ)} {N : (ex →₀ ℕ) → ℕ}
    (hN : ∀ z ∈ U, IsGenericOn 0 z → ∀ ν, (𝔇.rescale d).lineSum 1 m z ν = N ν)
    (hs : ∀ ν, ν ∉ s → N ν = 0) {Q : ι → ℝ} (hQ : Q ∈ U) :
    Finite (MultiplierBrokenLine 𝔇 d m Q) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (MultiplierBrokenLine 𝔇 d m Q)
    (∑ ν ∈ s, N ν + 1)
  let e : ∀ z : ι → ℝ, MultiplierBrokenLine 𝔇 d m z ≃ QuantumBrokenLine (𝔇.rescale d) 1 m z :=
    fun z => rescaleLineEquiv h.1 hm
  have hline : ∀ γ : MultiplierBrokenLine 𝔇 d m Q,
      IsLineTo (𝔇.rescale d) 1 m Q (e Q γ).bends := fun γ =>
    ⟨(e Q γ).times_increasing, (e Q γ).times_neg, (e Q γ).bend_rule⟩
  obtain ⟨z, ⟨hzU, hzT⟩, hz⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left Q)
    (inter_mem (hU.mem_nhds hQ) ((Finset.eventually_all T).2 fun γ _ =>
      eventually_exists_isLineTo (hline γ) (e Q γ).avoids_singularLocus))
  have hm0 : m ≠ 0 := by
    obtain ⟨γ⟩ := hinf.nonempty
    exact γ.initial_ne_zero
  have hdef : ∀ γ ∈ T, ∃ γ' : QuantumBrokenLine (𝔇.rescale d) 1 m z,
      γ'.bends.map Prod.snd = (e Q γ).bends.map Prod.snd := fun γ hγ => by
    obtain ⟨l, hl, hmap⟩ := hzT γ hγ (hz.isArrivalPoint _)
    obtain ⟨γ', hγ'⟩ := exists_bends_eq hm0 hz hl
    exact ⟨γ', hγ' ▸ hmap⟩
  choose f hf using hdef
  obtain ⟨hfin, hcard⟩ := card_multiplierBrokenLine_le h hinj hz hm (hN z hzU hz) hs
  have hle := Nat.card_le_card_of_injective (fun γ : T => (e z).symm (f γ.1 γ.2)) fun γ γ' hγ => by
    have h1 := congrArg (fun γ => (QuantumBrokenLine.bends γ).map Prod.snd)
      ((e z).symm.injective hγ)
    simp only [hf] at h1
    exact Subtype.ext ((e Q).injective (bends_injective
      (eq_of_map_snd_eq (hline γ'.1) (hline γ.1) h1)))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hT] at hle
  omega

end FurtherTheorems.ThetaBases
