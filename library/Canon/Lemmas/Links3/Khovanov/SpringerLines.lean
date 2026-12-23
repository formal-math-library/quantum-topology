import Canon.Khovanov.ArcAlgebra.SpringerFibre
import Canon.Lemmas.Khovanov.SpringerFibre.LineSphere
import Canon.Lemmas.Khovanov.ArcAlgebra.CentreCircles
import Canon.Published3.Khovanov.MatchingDiagonal

/-!
# The lines of a flag of the Springer fibre

A flag `V` of the `(n, n)` Springer fibre has a sequence of `2n` lines of `ℂ²`: the evaluation
`ℂ²ⁿ → ℂ²` maps the orthogonal complement of `Vᵢ` in `Vᵢ₊₁` onto a line. This file shows that the
flags correspond to the sequences in which the points of some crossingless matching carry orthogonal
lines, continuously in both directions. The space `ℂ²ⁿ` is placed in a larger one, in which every
flag can be continued by any line.
-/

noncomputable section

open Module

namespace Khovanov.SpringerFibre

/-- The standard nilpotent operator with two Jordan blocks is the lowering map. -/
theorem twoBlockNilpotent_eq (n : ℕ) : twoBlockNilpotent n = lower n :=
  rfl

/-- Orthogonal lines are antipodal points of the two-sphere. -/
theorem lineHomeomorphSphere_perp (l : Line) :
    lineHomeomorphSphere (perp l) = -lineHomeomorphSphere l := by
  refine Subtype.ext ?_
  show bloch (perp l) = -bloch l
  have h : ∀ i j, (perp l).entry i j = (if i = j then 1 else 0) - l.entry i j := fun i j => by
    simp [Line.entry, proj_perp]
  ext i
  fin_cases i <;> simp [bloch, h]

/-- A word still cancels when it is read backwards. -/
theorem Cancels.reverse {α : Type*} {σ : α → α} (hσ : Function.Involutive σ) {x : List α}
    (h : Cancels σ x) : Cancels σ x.reverse := by
  induction h with
  | nil => exact Cancels.nil
  | insert y x l _ ih =>
    have h := Cancels.insert x.reverse y.reverse (σ l) (by simpa using ih)
    rw [hσ l] at h
    simpa using h

variable {n N : ℕ}

/-- The space `Amb n` as a subspace of `Amb N`, the further coordinates being zero. -/
def extend (n N : ℕ) : Amb n →ₗ[ℂ] Amb N where
  toFun w := WithLp.toLp 2 fun p => coeff w p.1 p.2
  map_add' v w := by ext p; simp [coeff_add]
  map_smul' c w := by ext p; simp [coeff_smul]

/-- The coefficients do not change. -/
theorem coeff_extend (h : n ≤ N) (w : Amb n) (a : Fin 2) (j : ℕ) :
    coeff (extend n N w) a j = coeff w a j := by
  by_cases hj : j < N
  · simp [coeff, extend, hj]
  · rw [coeff_of_le _ _ (not_lt.1 hj), coeff_of_le _ _ (h.trans (not_lt.1 hj))]

/-- The evaluation does not change. -/
theorem eval_extend (h : n ≤ N) (w : Amb n) : eval N (extend n N w) = eval n w := by
  have key : ∀ {M : ℕ} (v : Amb M) (a : Fin 2), eval M v a = ∑ j ∈ Finset.range M, coeff v a j :=
    fun v a => by simp [eval_apply, Finset.sum_range, coeff_apply]
  ext a
  rw [key, key]
  simp only [coeff_extend h]
  exact Finset.sum_subset (Finset.range_mono h) (fun j _ hj =>
    coeff_of_le _ _ (by simpa using hj)) |>.symm

/-- Lowering commutes with the inclusion. -/
theorem lower_extend (h : n ≤ N) (w : Amb n) :
    lower N (extend n N w) = extend n N (lower n w) :=
  coeff_ext fun a j => by rw [coeff_lower, coeff_extend h, coeff_extend h, coeff_lower]

/-- The inclusion is an isometry. -/
theorem inner_extend (h : n ≤ N) (v w : Amb n) :
    inner ℂ (extend n N v) (extend n N w) = inner ℂ v w := by
  have key : ∀ {M : ℕ} (x y : Amb M), inner ℂ x y =
      ∑ a, ∑ j ∈ Finset.range M, coeff y a j * (starRingEnd ℂ) (coeff x a j) := fun x y => by
    simp [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply, Finset.sum_range,
      coeff_apply]
  rw [key, key]
  simp only [coeff_extend h]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_subset (Finset.range_mono h) fun j _ hj => ?_).symm
  rw [coeff_of_le w a (by simpa using hj), zero_mul]

/-- The inclusion is injective. -/
theorem extend_injective (h : n ≤ N) : Function.Injective (extend n N) := fun v w e =>
  coeff_ext fun a j => by rw [← coeff_extend h, e, coeff_extend h]

/-- The image of the inclusion is the low subspace. -/
theorem range_extend (h : n ≤ N) : LinearMap.range (extend n N) = low N n := by
  refine le_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨w, rfl⟩ a j hj
    rw [coeff_extend h, coeff_of_le _ _ hj]
  · refine ⟨WithLp.toLp 2 fun p => coeff w p.1 p.2, coeff_ext fun a j => ?_⟩
    rw [coeff_extend h]
    by_cases hj : j < n
    · simp [coeff, hj]
    · rw [coeff_of_le _ _ (not_lt.1 hj), hw a j (not_lt.1 hj)]

/-- The inclusion respects orthogonal complements. -/
theorem map_extend_inf_orthogonal (h : n ≤ N) (A B : Submodule ℂ (Amb n)) :
    (A ⊓ Bᗮ).map (extend n N) = A.map (extend n N) ⊓ (B.map (extend n N))ᗮ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, ⟨ha, hb⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    rintro _ ⟨b, hb', rfl⟩
    rw [inner_extend h]
    exact Submodule.inner_right_of_mem_orthogonal hb' hb
  · rintro _ ⟨⟨a, ha, rfl⟩, hb⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro b hb'
    rw [← inner_extend h]
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hb') hb

/-- The dimension of a member of a flag, below the top. -/
theorem finrank_space_of_le (V : SpringerFlag (twoBlockNilpotent n)) {k : ℕ} (hk : k ≤ 2 * n) :
    finrank ℂ (V.space k) = k := by
  rw [V.finrank_space, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, min_eq_left hk]

/-- The members of a flag from `2n` on are the whole space. -/
theorem space_eq_top (V : SpringerFlag (twoBlockNilpotent n)) {k : ℕ} (hk : 2 * n ≤ k) :
    V.space k = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [V.finrank_space, min_eq_right]
  simpa using hk

/-- The image of a member of a flag in the larger space is the flag of a word, whose lines are the
evaluations of the orthogonal complements of each member in the next one. -/
theorem exists_word (V : SpringerFlag (twoBlockNilpotent n)) {k : ℕ} (hk : k ≤ 2 * n) :
    ∃ x : List Line, x.length = k ∧ flag (2 * n) x = (V.space k).map (extend n (2 * n)) ∧
      x.map Line.carrier = List.ofFn fun i : Fin k =>
        (V.space (k - (i + 1) + 1) ⊓ (V.space (k - (i + 1)))ᗮ).map (eval n) := by
  have hn : n ≤ 2 * n := by omega
  induction k with
  | zero =>
    refine ⟨[], rfl, ?_, by simp⟩
    rw [Submodule.finrank_eq_zero.1 (finrank_space_of_le V hk), Submodule.map_bot]
    rfl
  | succ k ih =>
    obtain ⟨x, hx, hflag, hline⟩ := ih (by omega)
    obtain ⟨l, hl⟩ := exists_flag_cons (N := 2 * n) (x := x) (by omega)
      (L := (V.space (k + 1)).map (extend n (2 * n)))
      (by rw [hflag]; exact Submodule.map_mono (V.monotone_space k.le_succ))
      (by
        rw [hflag]
        rintro _ ⟨w, hw, rfl⟩
        rw [Submodule.mem_comap, lower_extend hn]
        exact Submodule.mem_map_of_mem (V.map_space_succ_le k (Submodule.mem_map_of_mem hw)))
      (by rw [← (Submodule.equivMapOfInjective _ (extend_injective hn) _).finrank_eq,
        finrank_space_of_le V hk, hx])
    refine ⟨l :: x, by simp [hx], hl, ?_⟩
    have hpiece := sup_piece_inf (flag (2 * n) x) l
    rw [← flag_cons, hl, hflag, ← map_extend_inf_orthogonal hn] at hpiece
    have hc := map_eval_piece (N := 2 * n) (k := x.length) (by omega) (flag_le_low (by omega))
      (flag_le_comap_self (by omega)) l
    rw [hflag, ← hpiece, ← Submodule.map_comp] at hc
    have he : (eval (2 * n)).comp (extend n (2 * n)) = eval n :=
      LinearMap.ext fun w => eval_extend hn w
    rw [List.map_cons, hline, List.ofFn_succ, ← hc, he]
    simp

/-- The evaluation maps the orthogonal complement of a member of a flag in the next one onto a
line. -/
theorem finrank_map_eval (V : SpringerFlag (twoBlockNilpotent n)) {i : ℕ} (hi : i < 2 * n) :
    finrank ℂ ((V.space (i + 1) ⊓ (V.space i)ᗮ).map (eval n)) = 1 := by
  obtain ⟨x, -, -, hx⟩ := exists_word V (k := i + 1) hi
  rw [List.ofFn_succ] at hx
  obtain ⟨l, -, -, hl, -⟩ := List.map_eq_cons_iff.1 hx
  have hl' : l.carrier = (V.space (i + 1) ⊓ (V.space i)ᗮ).map (eval n) := by simpa using hl
  rw [← hl', l.finrank_eq]

/-- The first `k` letters of a sequence of lines, the last one first. -/
def lineWord (l : Fin (2 * n) → Line) (k : ℕ) : List Line :=
  ((List.ofFn l).take k).reverse

/-- The word as a sequence. -/
theorem lineWord_eq_ofFn (l : Fin (2 * n) → Line) {k : ℕ} (hk : k ≤ 2 * n) :
    lineWord l k = List.ofFn fun i : Fin k => l ⟨k - (i + 1), by omega⟩ := by
  refine List.ext_getElem (by simp [lineWord, hk]) fun i h1 h2 => ?_
  simp [lineWord, List.getElem_reverse, hk, Nat.sub_sub, Nat.add_comm 1 i]

/-- The length of a word. -/
theorem length_lineWord (l : Fin (2 * n) → Line) (k : ℕ) :
    (lineWord l k).length = min k (2 * n) := by
  simp [lineWord]

/-- A word of one letter more. -/
theorem lineWord_succ (l : Fin (2 * n) → Line) {k : ℕ} (hk : k < 2 * n) :
    lineWord l (k + 1) = l ⟨k, hk⟩ :: lineWord l k := by
  rw [lineWord, List.take_succ_eq_append_getElem (by simpa using hk)]
  simp [lineWord]

/-- The word of all letters. -/
theorem lineWord_of_le (l : Fin (2 * n) → Line) {k : ℕ} (hk : 2 * n ≤ k) :
    lineWord l k = (List.ofFn l).reverse := by
  rw [lineWord, List.take_of_length_le (by simpa using hk)]

section Lines

variable {V : SpringerFlag (twoBlockNilpotent n)} {l : Fin (2 * n) → Line}
  (hl : ∀ i, (l i).carrier = (V.space (i + 1) ⊓ (V.space i)ᗮ).map (eval n))

include hl

/-- A flag is determined by its lines. -/
theorem flag_lineWord {k : ℕ} (hk : k ≤ 2 * n) :
    flag (2 * n) (lineWord l k) = (V.space k).map (extend n (2 * n)) := by
  obtain ⟨x, -, hflag, hx⟩ := exists_word V hk
  rw [← hflag, lineWord_eq_ofFn l hk]
  refine congrArg _ (List.map_injective_iff.2 (fun _ _ => Line.ext) ?_)
  rw [hx, List.map_ofFn]
  exact congrArg _ (funext fun i => hl _)

/-- The lines of a flag can be matched without crossings, partners being orthogonal. -/
theorem exists_matching : ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i) := by
  have h := flag_lineWord hl le_rfl
  rw [space_eq_top V le_rfl, Submodule.map_top, range_extend (by omega),
    flag_eq_low_iff (by simp [length_lineWord]) le_rfl, lineWord_of_le l le_rfl] at h
  have h' := h.reverse perp_involutive
  rw [List.reverse_reverse, cancels_iff_matched perp_involutive, matched_ofFn_iff] at h'
  obtain ⟨a, ha⟩ := h'
  exact ⟨KhovanovArc.Matching.equivCrossingless.symm a, ha⟩

end Lines

/-- If some crossingless matching pairs orthogonal lines, the word of all letters has the flag
`low`. -/
theorem flag_lineWord_eq_low {l : Fin (2 * n) → Line}
    (h : ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i)) {k : ℕ}
    (hk : 2 * n ≤ k) : flag (2 * n) (lineWord l k) = low (2 * n) n := by
  obtain ⟨a, ha⟩ := h
  have h : Cancels perp (List.ofFn l) := by
    rw [cancels_iff_matched perp_involutive, matched_ofFn_iff]
    exact ⟨a.toCrossingless, ha⟩
  rw [lineWord_of_le l hk, flag_eq_low_iff (by simp) le_rfl]
  exact h.reverse perp_involutive

/-- The flags of longer words are larger. -/
theorem flag_lineWord_mono (l : Fin (2 * n) → Line) :
    Monotone fun k => flag (2 * n) (lineWord l k) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases lt_or_ge k (2 * n) with hk | hk
  · rw [lineWord_succ l hk, flag_cons]
    exact le_sup_left
  · rw [lineWord_of_le l hk, lineWord_of_le l (hk.trans k.le_succ)]

section OfLines

variable {l : Fin (2 * n) → Line}
  (h : ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i))

include h in
/-- The flags of the words lie in `Amb n`. -/
theorem map_comap_flag_lineWord (k : ℕ) :
    ((flag (2 * n) (lineWord l k)).comap (extend n (2 * n))).map (extend n (2 * n)) =
      flag (2 * n) (lineWord l k) := by
  rw [Submodule.map_comap_eq, inf_eq_right, range_extend (by omega),
    ← flag_lineWord_eq_low h (le_max_left (2 * n) k)]
  exact flag_lineWord_mono l (le_max_right _ _)

/-- The flag of the Springer fibre with given lines. -/
def ofLines : SpringerFlag (twoBlockNilpotent n) :=
  ⟨fun k => (flag (2 * n) (lineWord l k)).comap (extend n (2 * n)), fun k => by
    rw [(Submodule.equivMapOfInjective _ (extend_injective (by omega : n ≤ 2 * n)) _).finrank_eq,
      map_comap_flag_lineWord h, finrank_flag (by simp [length_lineWord]), length_lineWord,
      finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin],
    fun _ _ hk => Submodule.comap_mono (flag_lineWord_mono l hk), fun k => by
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap, twoBlockNilpotent_eq,
      ← lower_extend (by omega : n ≤ 2 * n)]
    rcases lt_or_ge k (2 * n) with hk | hk
    · refine flag_cons_le_comap (l := l ⟨k, hk⟩) (by simpa [length_lineWord] using hk) ?_
      rw [← lineWord_succ l hk]
      exact hw
    · refine flag_le_comap_self (by simp [length_lineWord]) ?_
      rw [lineWord_of_le l hk, ← lineWord_of_le l (hk.trans k.le_succ)]
      exact hw⟩

/-- The members of `ofLines` in the larger space. -/
theorem map_space_ofLines (k : ℕ) :
    ((ofLines h).space k).map (extend n (2 * n)) = flag (2 * n) (lineWord l k) :=
  map_comap_flag_lineWord h k

/-- The lines of `ofLines` are the given ones. -/
theorem lines_ofLines (i : Fin (2 * n)) :
    ((ofLines h).space (i + 1) ⊓ ((ofLines h).space i)ᗮ).map (eval n) = (l i).carrier := by
  have hn : n ≤ 2 * n := by omega
  have he : (eval (2 * n)).comp (extend n (2 * n)) = eval n :=
    LinearMap.ext fun w => eval_extend hn w
  rw [← he, Submodule.map_comp, map_extend_inf_orthogonal hn, map_space_ofLines,
    map_space_ofLines, lineWord_succ l i.2, flag_cons, sup_piece_inf,
    map_eval_piece (k := (lineWord l i).length) (by simp [length_lineWord]) (flag_le_low
      (by simp [length_lineWord])) (flag_le_comap_self (by simp [length_lineWord]))]

end OfLines

/-- The projection onto a subspace of `Amb n` seen in the larger space. -/
theorem starProjection_comap (h : n ≤ N) {A : Submodule ℂ (Amb N)} (hA : A ≤ low N n) :
    (A.comap (extend n N)).starProjection =
      (ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (extend n N))).comp
        (A.starProjection.comp (LinearMap.toContinuousLinearMap (extend n N))) := by
  set E : Amb n →L[ℂ] Amb N := LinearMap.toContinuousLinearMap (extend n N)
  have hE : ∀ w, E w = extend n N w := fun _ => rfl
  have hadj : ∀ u ∈ low N n, E (ContinuousLinearMap.adjoint E u) = u := fun u hu => by
    rw [← range_extend h] at hu
    obtain ⟨w, rfl⟩ := hu
    refine congrArg _ (ext_inner_left ℂ fun v => ?_)
    rw [ContinuousLinearMap.adjoint_inner_right, hE, inner_extend h]
  ext1 w
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) ?_ fun p hp => ?_
  · have hm := Submodule.starProjection_apply_mem A (E w)
    show E (ContinuousLinearMap.adjoint E (A.starProjection (E w))) ∈ A
    rwa [hadj _ (hA hm)]
  · rw [inner_sub_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      ← inner_extend h, ← hE, ← hE, ← inner_sub_left]
    exact Submodule.inner_left_of_mem_orthogonal hp
      (Submodule.sub_starProjection_mem_orthogonal (E w))

/-- Sequences of lines with partners orthogonal for some crossingless matching form a compact
space. -/
theorem compactSpace_matched (n : ℕ) : CompactSpace {l : Fin (2 * n) → Line //
    ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i)} := by
  have h : IsClosed (⋃ a : KhovanovArc.Matching n, ⋂ i,
      {l : Fin (2 * n) → Line | l (a.partner i) = perp (l i)}) :=
    isClosed_iUnion_of_finite fun a => isClosed_iInter fun i =>
      isClosed_eq (continuous_apply _) (continuous_perp.comp (continuous_apply i))
  have he : {l : Fin (2 * n) → Line | ∃ a : KhovanovArc.Matching n,
      ∀ i, l (a.partner i) = perp (l i)} = ⋃ a : KhovanovArc.Matching n, ⋂ i,
        {l : Fin (2 * n) → Line | l (a.partner i) = perp (l i)} := by
    ext l
    simp
  exact isCompact_iff_compactSpace.1 (he ▸ h).isCompact

/-- The flag depends continuously on the lines. -/
theorem continuous_ofLines (n : ℕ) : Continuous fun l : {l : Fin (2 * n) → Line //
    ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i)} => ofLines l.2 := by
  have hn : n ≤ 2 * n := by omega
  refine continuous_induced_rng.2 (continuous_pi fun k => ?_)
  have he : ∀ l : {l : Fin (2 * n) → Line // ∃ a : KhovanovArc.Matching n,
      ∀ i, l (a.partner i) = perp (l i)}, ((ofLines l.2).space k).starProjection =
        (ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (extend n (2 * n)))).comp
          ((flag (2 * n) (lineWord l.1 (min k (2 * n)))).starProjection.comp
            (LinearMap.toContinuousLinearMap (extend n (2 * n)))) := fun l => by
    have hw : lineWord l.1 k = lineWord l.1 (min k (2 * n)) := by
      rcases le_total k (2 * n) with hk | hk
      · rw [min_eq_left hk]
      · rw [min_eq_right hk, lineWord_of_le _ hk, lineWord_of_le _ le_rfl]
    rw [← hw]
    refine starProjection_comap hn ?_
    rw [← flag_lineWord_eq_low l.2 (le_max_left (2 * n) k)]
    exact flag_lineWord_mono l.1 (le_max_right _ _)
  show Continuous fun l : {l : Fin (2 * n) → Line // ∃ a : KhovanovArc.Matching n,
      ∀ i, l (a.partner i) = perp (l i)} => ((ofLines l.2).space k).starProjection
  simp only [he, lineWord_eq_ofFn _ (min_le_right k (2 * n))]
  refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
  exact (continuous_starProjection_flag (min_le_right k (2 * n))).comp
    (continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val)

/-- The map that sends a flag of the Springer fibre to its lines is a homeomorphism onto the
sequences of lines with partners orthogonal for some crossingless matching. -/
theorem isHomeomorph_lines {f : SpringerFlag (twoBlockNilpotent n) → {l : Fin (2 * n) → Line //
    ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i)}}
    (hf : ∀ V i, ((f V).1 i).carrier = (V.space (i + 1) ⊓ (V.space i)ᗮ).map (eval n)) :
    IsHomeomorph f := by
  have := compactSpace_matched n
  have : T2Space (SpringerFlag (twoBlockNilpotent n)) :=
    T2Space.of_injective_continuous (f := fun V i => (V.space i).starProjection)
      (fun V W e => SpringerFlag.ext (funext fun i =>
        Submodule.starProjection_inj.1 (congrFun e i))) continuous_induced_dom
  have hinj : Function.Injective f := fun V W e => by
    refine SpringerFlag.ext (funext fun k => ?_)
    rcases le_total k (2 * n) with hk | hk
    · refine Submodule.map_injective_of_injective (extend_injective (by omega : n ≤ 2 * n)) ?_
      rw [← flag_lineWord (hf V) hk, ← flag_lineWord (hf W) hk, e]
    · rw [space_eq_top V hk, space_eq_top W hk]
  have hright : ∀ l, f (ofLines l.2) = l := fun l =>
    Subtype.ext (funext fun i => Line.ext (by rw [hf, lines_ofLines]))
  let e : {l : Fin (2 * n) → Line // ∃ a : KhovanovArc.Matching n,
      ∀ i, l (a.partner i) = perp (l i)} ≃ SpringerFlag (twoBlockNilpotent n) :=
    ⟨fun l => ofLines l.2, f, hright, fun V => hinj (hright (f V))⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_ofLines n)).symm.isHomeomorph

/-- The line of the step from `Vᵢ` to `Vᵢ₊₁`. -/
def lineAt (V : SpringerFlag (twoBlockNilpotent n)) (i : Fin (2 * n)) : Line :=
  ⟨(V.space (i + 1) ⊓ (V.space i)ᗮ).map (eval n), finrank_map_eval V i.2⟩

/-- The lines of a flag as points of the two-sphere are antipodal along some crossingless matching.
-/
theorem lineAt_mem_sphereAntidiagonals (V : SpringerFlag (twoBlockNilpotent n)) :
    (fun i => lineHomeomorphSphere (lineAt V i)) ∈ Published3.sphereAntidiagonals n := by
  obtain ⟨a, ha⟩ := exists_matching (V := V) (l := lineAt V) fun _ => rfl
  refine Set.mem_iUnion.2 ⟨a, fun i => ?_⟩
  rw [← lineHomeomorphSphere_perp]
  exact congrArg _ (ha i)

/-- The map that sends a flag of the Springer fibre to its lines, as points of the two-sphere, is a
homeomorphism onto the sequences that are antipodal along some crossingless matching. -/
theorem isHomeomorph_points
    {f : SpringerFlag (twoBlockNilpotent n) → Published3.sphereAntidiagonals n}
    (hf : ∀ V i, (f V).1 i = lineHomeomorphSphere (lineAt V i)) : IsHomeomorph f := by
  let g : SpringerFlag (twoBlockNilpotent n) → {l : Fin (2 * n) → Line //
      ∃ a : KhovanovArc.Matching n, ∀ i, l (a.partner i) = perp (l i)} := fun V =>
    ⟨lineAt V, exists_matching (V := V) fun _ => rfl⟩
  let h : {l : Fin (2 * n) → Line // ∃ a : KhovanovArc.Matching n,
      ∀ i, l (a.partner i) = perp (l i)} ≃ₜ Published3.sphereAntidiagonals n :=
    (Homeomorph.piCongrRight fun _ => lineHomeomorphSphere).subtype fun l => by
      simp [Published3.sphereAntidiagonals, Published3.matchingAntidiagonal,
        ← lineHomeomorphSphere_perp]
  have hfg : f = h ∘ g := funext fun V => Subtype.ext (funext fun i => hf V i)
  rw [hfg]
  exact h.isHomeomorph.comp (isHomeomorph_lines fun _ _ => rfl)

end Khovanov.SpringerFibre
