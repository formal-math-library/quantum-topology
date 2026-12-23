import Canon.Lemmas.Khovanov.SpringerFibre.Lines
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The `(n, n)` Springer fibre is a union of tori of spheres

The flags `0 = F₀ ≤ ⋯ ≤ F_{2n} = ℂ^{2n}` lowered by a step by the nilpotent `lower n` (two Jordan
blocks of size `n`), topologised by their orthogonal projections, are homeomorphic to the tuples of
`2n` points of `ℂP¹` which are antipodal, or after twisting every second coordinate equal, along
some crossingless matching. This is the conjecture of Khovanov proved by Wehrli and by
Russell–Tymoczko.
-/

noncomputable section

open Module
open scoped InnerProductSpace

namespace Khovanov.SpringerFibre

/-- The same coordinates in another number of levels. -/
def pad (n N : ℕ) : Amb n →ₗ[ℂ] Amb N where
  toFun w := WithLp.toLp 2 fun p => coeff w p.1 p.2
  map_add' v w := by ext p; simp [coeff_add]
  map_smul' c w := by ext p; simp [coeff_smul]

variable {n N : ℕ}

/-- Padding to more coordinates keeps all coefficients. -/
theorem coeff_pad (h : n ≤ N) (w : Amb n) (a : Fin 2) (j : ℕ) :
    coeff (pad n N w) a j = coeff w a j := by
  by_cases hj : j < N
  · simp [coeff, pad, hj]
  · rw [coeff_of_le _ _ (not_lt.1 hj), coeff_of_le _ _ (by omega)]

/-- Cutting down keeps the coefficients that remain. -/
theorem coeff_pad_of_lt (w : Amb N) (a : Fin 2) {j : ℕ} (hj : j < n) :
    coeff (pad N n w) a j = coeff w a j := by
  simp [coeff, pad, hj]

/-- Cutting down undoes padding. -/
theorem pad_pad (h : n ≤ N) (w : Amb n) : pad N n (pad n N w) = w := by
  refine coeff_ext fun a j => ?_
  by_cases hj : j < n
  · rw [coeff_pad_of_lt _ _ hj, coeff_pad h]
  · rw [coeff_of_le _ _ (not_lt.1 hj), coeff_of_le _ _ (not_lt.1 hj)]

/-- Padding undoes cutting down on vectors without higher coordinates. -/
theorem pad_pad_of_mem_low (h : n ≤ N) {w : Amb N} (hw : w ∈ low N n) :
    pad n N (pad N n w) = w := by
  refine coeff_ext fun a j => ?_
  rw [coeff_pad h]
  by_cases hj : j < n
  · rw [coeff_pad_of_lt _ _ hj]
  · rw [coeff_of_le _ _ (not_lt.1 hj), hw a j (not_lt.1 hj)]

/-- Padding is injective. -/
theorem pad_injective (h : n ≤ N) : Function.Injective (pad n N) :=
  Function.LeftInverse.injective (g := pad N n) (pad_pad h)

/-- The image of padding consists of the vectors without higher coordinates. -/
theorem range_pad (h : n ≤ N) : LinearMap.range (pad n N) = low N n := by
  refine le_antisymm ?_ fun w hw => ⟨pad N n w, pad_pad_of_mem_low h hw⟩
  rintro _ ⟨w, rfl⟩ a j hj
  rw [coeff_pad h, coeff_of_le _ _ hj]

/-- Padding commutes with lowering. -/
theorem pad_lower (h : n ≤ N) (w : Amb n) : pad n N (lower n w) = lower N (pad n N w) :=
  coeff_ext fun a j => by rw [coeff_pad h, coeff_lower, coeff_lower, coeff_pad h]

/-- Padding preserves inner products. -/
theorem inner_pad (h : n ≤ N) (v w : Amb n) : ⟪pad n N v, pad n N w⟫_ℂ = ⟪v, w⟫_ℂ := by
  have e : ∀ {M : ℕ} (x y : Amb M), ⟪x, y⟫_ℂ =
      ∑ a, ∑ j ∈ Finset.range M, coeff y a j * (starRingEnd ℂ) (coeff x a j) := fun x y => by
    simp [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply, Finset.sum_range,
      coeff_apply]
  rw [e, e]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [coeff_pad h]
  refine (Finset.sum_subset (Finset.range_subset_range.2 h) fun j _ hj => ?_).symm
  rw [coeff_of_le w a (by simpa using hj), zero_mul]

/-- Padding carries a subspace of `low N n` back with the same dimension. -/
theorem finrank_comap_pad (h : n ≤ N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N n) :
    finrank ℂ (L.comap (pad n N)) = finrank ℂ L := by
  rw [(Submodule.equivMapOfInjective _ (pad_injective h) _).finrank_eq,
    Submodule.map_comap_eq, range_pad h, inf_of_le_right hL]

/-- A subspace of the padded vectors is the image of its preimage. -/
theorem map_comap_pad (h : n ≤ N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N n) :
    (L.comap (pad n N)).map (pad n N) = L := by
  rw [Submodule.map_comap_eq, range_pad h, inf_of_le_right hL]

/-- The projection on a subspace brought back by padding. -/
theorem starProjection_comap_pad (h : n ≤ N) {L : Submodule ℂ (Amb N)} (hL : L ≤ low N n)
    (y : Amb n) :
    (L.comap (pad n N)).starProjection y = pad N n (L.starProjection (pad n N y)) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝕜 := ℂ) ?_ fun w hw => ?_
  · rw [Submodule.mem_comap,
      pad_pad_of_mem_low h (hL (Submodule.starProjection_apply_mem _ _))]
    exact Submodule.starProjection_apply_mem _ _
  · rw [← inner_pad h, map_sub,
      pad_pad_of_mem_low h (hL (Submodule.starProjection_apply_mem _ _))]
    exact Submodule.starProjection_inner_eq_zero _ _ hw

/-- A flag of `ℂ^{2n}` lowered by a step by the nilpotent with two blocks of size `n`. -/
@[ext]
structure StepFlag (n : ℕ) where
  /-- The subspaces of the flag. -/
  space : Fin (2 * n + 1) → Submodule ℂ (Amb n)
  finrank_space : ∀ i, finrank ℂ (space i) = i
  le_succ : ∀ i : Fin (2 * n), space i.castSucc ≤ space i.succ
  lower_le : ∀ i : Fin (2 * n), (space i.succ).map (lower n) ≤ space i.castSucc

/-- The tuple of orthogonal projections of a flag. -/
def StepFlag.proj (F : StepFlag n) (i : Fin (2 * n + 1)) : Amb n →L[ℂ] Amb n :=
  (F.space i).starProjection

/-- A flag is determined by its projections. -/
theorem StepFlag.proj_injective : Function.Injective (StepFlag.proj (n := n)) := fun _ _ h =>
  StepFlag.ext (funext fun i => Submodule.starProjection_inj.1 (congrFun h i))

instance : TopologicalSpace (StepFlag n) := .induced StepFlag.proj inferInstance

instance : T2Space (StepFlag n) :=
  (Topology.IsEmbedding.mk ⟨rfl⟩ StepFlag.proj_injective).t2Space

/-- The antipodal tori: points antipodal along some crossingless matching. -/
abbrev AntipodalTori (n : ℕ) : Type :=
  {x : Fin (2 * n) → Line // ∃ a : CrossinglessMatching n, ∀ i, x (a.pair i) = perp (x i)}

/-- The union `S̃` of the tori: points equal along some crossingless matching. -/
abbrev DiagonalTori (n : ℕ) : Type :=
  {x : Fin (2 * n) → Line // ∃ a : CrossinglessMatching n, ∀ i, x (a.pair i) = x i}

/-- The antipode on every second coordinate. -/
def twist (x : Fin (2 * n) → Line) (i : Fin (2 * n)) : Line :=
  if (i : ℕ) % 2 = 0 then x i else perp (x i)

/-- Twisting twice gives the tuple back. -/
theorem twist_twist (x : Fin (2 * n) → Line) : twist (twist x) = x := by
  funext i
  unfold twist
  split_ifs
  · rfl
  · exact perp_involutive _

/-- After twisting, paired points are equal exactly where they were antipodal. -/
theorem twist_pair (a : CrossinglessMatching n) (x : Fin (2 * n) → Line) (i : Fin (2 * n)) :
    (twist x (a.pair i) = twist x i ↔ x (a.pair i) = perp (x i)) := by
  have := pair_add_odd a i
  unfold twist
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · exact perp_involutive.eq_iff
  · omega

/-- Twisting is continuous. -/
theorem continuous_twist : Continuous (twist (n := n)) := by
  refine continuous_pi fun i => ?_
  unfold twist
  by_cases h : (i : ℕ) % 2 = 0
  · simpa [h] using continuous_apply i
  · simpa [h, Function.comp_def] using continuous_perp.comp (continuous_apply i)

/-- Twisting every second coordinate makes antipodal pairs equal. -/
def antipodalHomeomorphDiagonal (n : ℕ) : AntipodalTori n ≃ₜ DiagonalTori n where
  toFun x := ⟨twist x.1, x.2.imp fun a ha i => (twist_pair a x.1 i).2 (ha i)⟩
  invFun x := ⟨twist x.1, x.2.imp fun a ha i => (twist_pair a _ i).1 (by
    rw [twist_twist]; exact ha i)⟩
  left_inv x := Subtype.ext (twist_twist _)
  right_inv x := Subtype.ext (twist_twist _)
  continuous_toFun := (continuous_twist.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_twist.comp continuous_subtype_val).subtype_mk _

instance : Finite (CrossinglessMatching n) :=
  Finite.of_injective CrossinglessMatching.pair fun _ _ h => CrossinglessMatching.ext h

instance : CompactSpace (AntipodalTori n) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact
    (s := {x : Fin (2 * n) → Line | ∃ a : CrossinglessMatching n,
      ∀ i, x (a.pair i) = perp (x i)}) ?_)
  have e : {x : Fin (2 * n) → Line | ∃ a : CrossinglessMatching n, ∀ i, x (a.pair i) = perp (x i)} =
      ⋃ a : CrossinglessMatching n, {x | ∀ i, x (a.pair i) = perp (x i)} := by
    ext x; simp
  rw [e]
  refine isClosed_iUnion_of_finite fun a => ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_eq (continuous_apply _) (continuous_perp.comp (continuous_apply i))

/-- The first `i` steps of a tuple read from the top. -/
def word (x : Fin (2 * n) → Line) (i : ℕ) (hi : i ≤ 2 * n) : List Line :=
  List.ofFn fun j : Fin i => x ⟨j + (2 * n - i), by omega⟩

/-- The word grows by one point at each level. -/
theorem word_succ (x : Fin (2 * n) → Line) (i : ℕ) (hi : i + 1 ≤ 2 * n) :
    word x (i + 1) hi = x ⟨2 * n - (i + 1), by omega⟩ :: word x i (Nat.le_of_succ_le hi) := by
  rw [word, List.ofFn_succ, word]
  congr 1
  · simp
  · congr 1
    funext j
    congr 1
    ext
    simp
    omega

/-- The word of top level lists the whole tuple. -/
theorem word_full (x : Fin (2 * n) → Line) : word x (2 * n) le_rfl = List.ofFn x := by
  simp [word]

/-- The flag of a tuple, at level `i`. -/
def level (x : Fin (2 * n) → Line) (i : ℕ) (hi : i ≤ 2 * n) : Submodule ℂ (Amb (2 * n)) :=
  flag (2 * n) (word x i hi)

/-- The levels increase. -/
theorem level_mono (x : Fin (2 * n) → Line) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * n) :
    level x i (hij.trans hj) ≤ level x j hj := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine (ih (Nat.le_of_succ_le hj)).trans ?_
    rw [level, level, word_succ x k hj]
    exact le_sup_left

/-- The top of the flag of a tuple is `low n` exactly on the antipodal tori. -/
theorem level_top_eq_low_iff (x : Fin (2 * n) → Line) :
    level x (2 * n) le_rfl = low (2 * n) n ↔
      ∃ a : CrossinglessMatching n, ∀ i, x (a.pair i) = perp (x i) := by
  rw [level, word_full, flag_eq_low_iff (by simp) le_rfl,
    cancels_iff_matched perp_involutive, matched_ofFn_iff]

/-- The subspace of a level has no coordinates at or above that level. -/
theorem level_le_low (x : AntipodalTori n) (i : ℕ) (hi : i ≤ 2 * n) :
    level x.1 i hi ≤ low (2 * n) n :=
  (level_mono x.1 hi le_rfl).trans ((level_top_eq_low_iff x.1).2 x.2).le

/-- The flag of an antipodal tuple. -/
def toStepFlag (x : AntipodalTori n) : StepFlag n where
  space i := (level x.1 i (Nat.le_of_lt_succ i.2)).comap (pad n (2 * n))
  finrank_space i := by
    rw [finrank_comap_pad (by omega) (level_le_low x _ _), level,
      finrank_flag (by simp [word]; omega)]
    simp [word]
  le_succ i := Submodule.comap_mono (level_mono x.1 (by simp) (by simp))
  lower_le i := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.mem_comap, pad_lower (by omega)]
    have hi : (i : ℕ) + 1 ≤ 2 * n := i.2
    have h := flag_cons_le_comap (N := 2 * n) (l := x.1 ⟨2 * n - (i + 1), by omega⟩)
      (x := word x.1 i i.2.le) (by simp [word])
    rw [← word_succ x.1 i hi] at h
    exact h hw

/-- A tuple is determined by its flag. -/
theorem toStepFlag_injective : Function.Injective (toStepFlag (n := n)) := by
  intro x y e
  refine Subtype.ext (funext fun j => ?_)
  have h : ∀ i (hi : i ≤ 2 * n), word x.1 i hi = word y.1 i hi := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      have e' := congrArg (fun F : StepFlag n =>
        (F.space ⟨i + 1, Nat.lt_succ_of_le hi⟩).map (pad n (2 * n))) e
      simp only [toStepFlag, map_comap_pad (show n ≤ 2 * n by omega) (level_le_low x _ _),
        map_comap_pad (show n ≤ 2 * n by omega) (level_le_low y _ _)] at e'
      rw [level, level, word_succ x.1 i hi, word_succ y.1 i hi,
        ← ih (Nat.le_of_succ_le hi)] at e'
      rw [word_succ x.1 i hi, word_succ y.1 i hi, ← ih (Nat.le_of_succ_le hi),
        flag_cons_injective (by simp [word]; omega) e']
  have := h (2 * n) le_rfl
  rw [word_full, word_full] at this
  exact congrFun (List.ofFn_injective this) j

/-- Every flag of the fibre comes from a tuple. -/
theorem toStepFlag_surjective : Function.Surjective (toStepFlag (n := n)) := by
  intro F
  have hn : n ≤ 2 * n := by omega
  have key : ∀ i (hi : i ≤ 2 * n), ∃ w : List Line, w.length = i ∧ ∀ j (hj : j ≤ i),
      flag (2 * n) (w.drop (i - j)) = (F.space ⟨j, by omega⟩).map (pad n (2 * n)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨[], rfl, fun j hj => ?_⟩
      obtain rfl : j = 0 := by omega
      rw [Submodule.finrank_eq_zero.1 (F.finrank_space ⟨0, Nat.succ_pos _⟩), Submodule.map_bot]
      rfl
    | succ i ih =>
      intro hi
      obtain ⟨w, hw, hF⟩ := ih (Nat.le_of_succ_le hi)
      have h0 := hF i le_rfl
      rw [Nat.sub_self, List.drop_zero] at h0
      have hmap : ∀ j : Fin (2 * n + 1),
          finrank ℂ ((F.space j).map (pad n (2 * n))) = j := fun j => by
        rw [← (Submodule.equivMapOfInjective _ (pad_injective hn) _).finrank_eq, F.finrank_space]
      obtain ⟨l, hl⟩ := exists_flag_cons (N := 2 * n) (x := w) (by omega)
        (L := (F.space ⟨i + 1, by omega⟩).map (pad n (2 * n)))
        (by rw [h0]; exact Submodule.map_mono (F.le_succ ⟨i, by omega⟩))
        (by
          rw [h0]
          rintro _ ⟨v, hv, rfl⟩
          exact ⟨lower n v, F.lower_le ⟨i, by omega⟩ ⟨v, hv, rfl⟩, pad_lower hn v⟩)
        (by rw [hmap, hw])
      refine ⟨l :: w, by simp [hw], fun j hj => ?_⟩
      rcases eq_or_lt_of_le hj with rfl | hj'
      · rw [Nat.sub_self, List.drop_zero, hl]
      · rw [show i + 1 - j = i - j + 1 by omega, List.drop_succ_cons, hF j (by omega)]
  obtain ⟨w, hw, hF⟩ := key (2 * n) le_rfl
  let x : Fin (2 * n) → Line := fun j => w[(j : ℕ)]'(by omega)
  have hx : ∀ i (hi : i ≤ 2 * n),
      level x i hi = (F.space ⟨i, by omega⟩).map (pad n (2 * n)) := by
    intro i hi
    rw [level, ← hF i hi]
    congr 1
    refine List.ext_getElem (by simp [word, hw]; omega) fun k h1 h2 => ?_
    simp [word, x, Nat.add_comm]
  have htop : F.space ⟨2 * n, by omega⟩ = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [F.finrank_space, finrank_euclideanSpace, Fintype.card_prod]
    simp
  refine ⟨⟨x, (level_top_eq_low_iff x).1 ?_⟩, StepFlag.ext (funext fun i => ?_)⟩
  · rw [hx (2 * n) le_rfl, htop, Submodule.map_top, range_pad hn]
  · show (level x i _).comap (pad n (2 * n)) = F.space i
    rw [hx i (Nat.le_of_lt_succ i.2)]
    exact Submodule.comap_map_eq_of_injective (pad_injective hn) _

/-- The map from tuples to flags is continuous. -/
theorem continuous_toStepFlag : Continuous (toStepFlag (n := n)) := by
  rw [continuous_induced_rng]
  refine continuous_pi fun i => ?_
  have hi : (i : ℕ) ≤ 2 * n := Nat.le_of_lt_succ i.2
  have e : (fun x : AntipodalTori n => (toStepFlag x).proj i) = fun x : AntipodalTori n =>
      (LinearMap.toContinuousLinearMap (pad (2 * n) n)).comp
        ((level x.1 i hi).starProjection.comp (LinearMap.toContinuousLinearMap (pad n (2 * n)))) := by
    funext x
    ext1 y
    exact starProjection_comap_pad (by omega) (level_le_low x _ _) y
  show Continuous fun x : AntipodalTori n => (toStepFlag x).proj i
  rw [e]
  refine continuous_const.clm_comp (Continuous.clm_comp ?_ continuous_const)
  exact (continuous_starProjection_flag hi).comp
    (continuous_pi fun j => (continuous_apply _).comp continuous_subtype_val)

/-- The flags lowered by a step are homeomorphic to the antipodal tori. -/
def homeomorphAntipodal (n : ℕ) : AntipodalTori n ≃ₜ StepFlag n :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toStepFlag ⟨toStepFlag_injective, toStepFlag_surjective⟩)
    continuous_toStepFlag

/-- The `(n, n)` Springer fibre is homeomorphic to the union `S̃` of diagonal tori. -/
def homeomorphDiagonal (n : ℕ) : StepFlag n ≃ₜ DiagonalTori n :=
  (homeomorphAntipodal n).symm.trans (antipodalHomeomorphDiagonal n)

end Khovanov.SpringerFibre
