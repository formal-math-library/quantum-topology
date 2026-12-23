import Canon.Lemmas.FusionFieldTheory.Extension.TupleMaps
import Canon.Lemmas.HomotopyGroup.Contractible

/-!
# The non-zero sequences of plane vectors as a universal space of the rotations

The rotations turn the non-zero sequences of plane vectors, a model of the infinite sphere with
the circle acting. This space is contractible, it maps equivariantly to every space with trivial
homotopy groups and an action of the rotations, and two of its points are joined by a path which
moves equivariantly with them: the entries are spread to the odd and to the even places.

The equivariant map first cuts a sequence off by weights that do not see rotations, so that near
each sequence only finitely many entries remain, and then applies the maps of finite tuples.

## Main definitions

* `FusionFieldTheory.Extension.Sequences`: the space.
* `FusionFieldTheory.Extension.interleave`: the paths.

## Main results

* `FusionFieldTheory.Extension.exists_equivariant_sequenceMap`: the equivariant map.
* `FusionFieldTheory.Extension.subsingleton_homotopyGroup_sequences`: trivial homotopy groups.
-/

open Set Matrix Topology
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.Extension

/-- The non-zero sequences of plane vectors. -/
def Sequences : Type :=
  {z : ℕ → Fin 2 → ℝ // z ≠ 0}

instance : TopologicalSpace Sequences :=
  inferInstanceAs (TopologicalSpace {z : ℕ → Fin 2 → ℝ // z ≠ 0})

/-- A rotation turns no non-zero vector to zero. -/
theorem mulVec_eq_zero_iff (g : rotationGroup 2) (w : Fin 2 → ℝ) : g.1.1 *ᵥ w = 0 ↔ w = 0 :=
  ⟨fun h => dotProduct_self_eq_zero.1 (by rw [← dotProduct_turn g, h]; simp),
    fun h => by rw [h, mulVec_zero]⟩

instance : MulAction (rotationGroup 2) Sequences where
  smul g z := ⟨fun i => g.1.1 *ᵥ z.1 i,
    fun h => z.2 (funext fun i => (mulVec_eq_zero_iff g _).1 (congrFun h i))⟩
  one_smul z := Subtype.ext (funext fun i => one_mulVec (z.1 i))
  mul_smul g h z := Subtype.ext (funext fun i => (mulVec_mulVec (z.1 i) g.1.1 h.1.1).symm)

/-- The entries of a turned sequence. -/
theorem Sequences.smul_apply (g : rotationGroup 2) (z : Sequences) (i : ℕ) :
    (g • z).1 i = g.1.1 *ᵥ z.1 i :=
  rfl

instance : ContinuousSMul (rotationGroup 2) Sequences :=
  ⟨Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).matrix_mulVec
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) _⟩

section Truncation

/-- The squared length of the entries before a place. -/
def lengthBefore (a : ℕ) (z : ℕ → Fin 2 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range a, z i ⬝ᵥ z i

/-- The weight of a place: one up to the first entry, zero far beyond it. -/
def cutWeight (a : ℕ) (z : ℕ → Fin 2 → ℝ) : ℝ :=
  max 0 (1 - a * lengthBefore a z)

/-- The first entries of a sequence, weighted. -/
def cutOff (k : ℕ) (z : ℕ → Fin 2 → ℝ) : Fin k → Fin 2 → ℝ :=
  fun i => cutWeight i z • z i

/-- The length before a place grows with the place. -/
theorem lengthBefore_mono {a b : ℕ} (h : a ≤ b) (z : ℕ → Fin 2 → ℝ) :
    lengthBefore a z ≤ lengthBefore b z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun i _ _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (z i j)

/-- The length before a place is continuous. -/
theorem continuous_lengthBefore (a : ℕ) : Continuous (lengthBefore a) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).dotProduct (continuous_apply i)

/-- The weights are continuous. -/
theorem continuous_cutOff (k : ℕ) : Continuous (cutOff k) :=
  continuous_pi fun i => (continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_lengthBefore i)))).smul (continuous_apply (i : ℕ))

/-- Where the length before `k` is above `1 / k`, the weights from `k` on vanish. -/
theorem cutWeight_eq_zero {k a : ℕ} {z : ℕ → Fin 2 → ℝ} (h : 1 < k * lengthBefore k z)
    (hka : k ≤ a) : cutWeight a z = 0 := by
  refine max_eq_left ?_
  have h0 : 0 ≤ lengthBefore k z :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (z i j)
  nlinarith [mul_le_mul (Nat.cast_le (α := ℝ).2 hka) (lengthBefore_mono hka z) h0
    (Nat.cast_nonneg a)]

/-- A cut off sequence with positive length before the cut is non-zero. -/
theorem cutOff_ne_zero {k : ℕ} {z : ℕ → Fin 2 → ℝ} (h : 1 < k * lengthBefore k z) :
    cutOff k z ≠ 0 := by
  intro h0
  have hall : ∀ i, i < k → z i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hP : lengthBefore i z = 0 := Finset.sum_eq_zero fun j hj => by
        rw [ih j (Finset.mem_range.1 hj) ((Finset.mem_range.1 hj).trans hi)]
        simp
      simpa [cutOff, cutWeight, hP] using congrFun h0 ⟨i, hi⟩
  have hz : lengthBefore k z = 0 := Finset.sum_eq_zero fun j hj => by
    rw [hall j (Finset.mem_range.1 hj)]
    simp
  rw [hz, mul_zero] at h
  linarith

/-- Near a non-zero sequence the weights vanish beyond some place. -/
theorem exists_lt_mul_lengthBefore {z : ℕ → Fin 2 → ℝ} (hz : z ≠ 0) :
    ∃ k : ℕ, 1 < k * lengthBefore k z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
  have hpos : 0 < lengthBefore (i + 1) z :=
    Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun l _ => mul_self_nonneg (z j l))
      ⟨i, Finset.self_mem_range_succ i, dotProduct_self_pos hi⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / lengthBefore (i + 1) z)
  refine ⟨max N (i + 1), ?_⟩
  rw [div_lt_iff₀ hpos] at hN
  exact hN.trans_le (mul_le_mul (Nat.cast_le.2 (le_max_left _ _))
    (lengthBefore_mono (le_max_right _ _) z) hpos.le (Nat.cast_nonneg _))

/-- The cut off sequence of a turned one. -/
theorem cutOff_smul (g : rotationGroup 2) (k : ℕ) (z : Sequences) :
    cutOff k (g • z).1 = turnTuple g (cutOff k z.1) := by
  funext i
  simp only [cutOff, cutWeight, lengthBefore, turnTuple, Sequences.smul_apply, dotProduct_turn,
    mulVec_smul]

end Truncation

section Maps

variable {Q : Type*} [TopologicalSpace Q] [MulAction (rotationGroup 2) Q]
  [ContinuousSMul (rotationGroup 2) Q]

/-- **An equivariant map out of the non-zero sequences** into every space with trivial homotopy
groups and an action of the rotations. -/
theorem exists_equivariant_sequenceMap (hne : Nonempty Q)
    (hπ : ∀ (j : ℕ) (q : Q), Subsingleton (HomotopyGroup.Pi j Q q)) :
    ∃ Ψ : C(Sequences, Q), ∀ (g : rotationGroup 2) (z : Sequences), Ψ (g • z) = g • Ψ z := by
  obtain ⟨f, hf, hsnoc⟩ := exists_equivariant_tupleMaps hne hπ
  choose K hK using fun z : Sequences => exists_lt_mul_lengthBefore z.2
  let Ψ : Sequences → Q := fun z => f (K z) (cutOff (K z) z.1)
  have hstep : ∀ (z : Sequences) (k l : ℕ), 1 < k * lengthBefore k z.1 → k ≤ l →
      f l (cutOff l z.1) = f k (cutOff k z.1) := by
    intro z k l hk hkl
    induction l, hkl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      have h0 : 1 < l * lengthBefore l z.1 := hk.trans_le (mul_le_mul (Nat.cast_le.2 hl)
        (lengthBefore_mono hl z.1) (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => mul_self_nonneg (z.1 i j)) (Nat.cast_nonneg _))
      have e : cutOff (l + 1) z.1 = Fin.snoc (cutOff l z.1) 0 := funext fun i => by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]
          simp [cutOff, cutWeight_eq_zero h0 le_rfl]
        · rw [Fin.snoc_castSucc]
          rfl
      rw [e, hsnoc l _ (cutOff_ne_zero h0), ih]
  have hΨ : ∀ (z : Sequences) (k : ℕ), 1 < k * lengthBefore k z.1 →
      Ψ z = f k (cutOff k z.1) := fun z k hk => by
    rcases le_total k (K z) with h | h
    · exact hstep z k _ hk h
    · exact (hstep z _ k (hK z) h).symm
  refine ⟨⟨Ψ, continuous_iff_continuousAt.2 fun z => ?_⟩, fun g z => ?_⟩
  · have hO : IsOpen {w : Sequences | 1 < K z * lengthBefore (K z) w.1} :=
      isOpen_lt continuous_const (continuous_const.mul
        ((continuous_lengthBefore _).comp continuous_subtype_val))
    refine ContinuousOn.continuousAt ?_ (hO.mem_nhds (hK z))
    exact ((hf (K z)).1.comp ((continuous_cutOff _).comp continuous_subtype_val).continuousOn
      fun w hw => cutOff_ne_zero hw).congr fun w hw => hΨ w _ hw
  · have h : 1 < K z * lengthBefore (K z) (g • z).1 := by
      have := hK z
      simp only [lengthBefore, Sequences.smul_apply, dotProduct_turn]
      exact this
    change Ψ (g • z) = g • Ψ z
    rw [hΨ _ _ h, cutOff_smul, (hf (K z)).2.1 g _ (cutOff_ne_zero (hK z))]

end Maps

section Interleave

/-- The entries of a sequence moved along a map of places, zeros at the other places. -/
def spread (s : ℕ → ℕ) (z : ℕ → Fin 2 → ℝ) : ℕ → Fin 2 → ℝ :=
  Function.extend s z 0

/-- Spreading is continuous. -/
theorem continuous_spread {s : ℕ → ℕ} (hs : Function.Injective s) : Continuous (spread s) := by
  refine continuous_pi fun j => ?_
  by_cases h : ∃ i, s i = j
  · obtain ⟨i, rfl⟩ := h
    exact (continuous_apply i).congr fun z =>
      (hs.extend_apply z (0 : ℕ → Fin 2 → ℝ) i).symm
  · exact (continuous_const (y := (0 : Fin 2 → ℝ))).congr fun z =>
      (Function.extend_apply' z (0 : ℕ → Fin 2 → ℝ) j h).symm

/-- Spreading commutes with turning. -/
theorem spread_turn {s : ℕ → ℕ} (hs : Function.Injective s) (g : rotationGroup 2)
    (z : ℕ → Fin 2 → ℝ) (j : ℕ) :
    spread s (fun i => g.1.1 *ᵥ z i) j = g.1.1 *ᵥ spread s z j := by
  by_cases h : ∃ i, s i = j
  · obtain ⟨i, rfl⟩ := h
    simp only [spread, hs.extend_apply]
  · simp only [spread, Function.extend_apply' _ _ _ h]
    exact (mulVec_zero g.1.1).symm

/-- The segment from a sequence to its spreading avoids zero when every place moves up. -/
theorem segment_spread_ne_zero {s : ℕ → ℕ} (hs : Function.Injective s) (hup : ∀ i, i < s i)
    (t : ℝ) {z : ℕ → Fin 2 → ℝ} (hz : z ≠ 0) : (1 - t) • z + t • spread s z ≠ 0 := by
  intro h
  rcases eq_or_ne t 1 with rfl | ht
  · refine hz (funext fun i => ?_)
    simpa [spread, hs.extend_apply] using congrFun h (s i)
  refine hz (funext fun j => ?_)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hj : spread s z j = 0 := by
      by_cases he : ∃ i, s i = j
      · obtain ⟨i, rfl⟩ := he
        rw [spread, hs.extend_apply]
        exact ih i (hup i)
      · exact Function.extend_apply' _ _ _ he
    have := congrFun h j
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hj, smul_zero, add_zero] at this
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ht.symm)

/-- The odd places. -/
def oddPlace (i : ℕ) : ℕ :=
  2 * i + 1

/-- The positive even places. -/
def evenPlace (i : ℕ) : ℕ :=
  2 * i + 2

/-- The odd places are different. -/
theorem injective_oddPlace : Function.Injective oddPlace :=
  fun i j (h : 2 * i + 1 = 2 * j + 1) => by omega

/-- The even places are different. -/
theorem injective_evenPlace : Function.Injective evenPlace :=
  fun i j (h : 2 * i + 2 = 2 * j + 2) => by omega

/-- The segment between the spreadings to odd and even places avoids zero. -/
theorem segment_odd_even_ne_zero (t : ℝ) {a b : ℕ → Fin 2 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 - t) • spread oddPlace a + t • spread evenPlace b ≠ 0 := by
  intro h
  have hodd : ∀ i, (1 - t) • a i = 0 := fun i => by
    have he : ¬∃ j, evenPlace j = oddPlace i := fun ⟨j, hj⟩ => by
      simp only [evenPlace, oddPlace] at hj
      omega
    have := congrFun h (oddPlace i)
    simpa [spread, injective_oddPlace.extend_apply, Function.extend_apply' _ _ _ he] using this
  have heven : ∀ i, t • b i = 0 := fun i => by
    have he : ¬∃ j, oddPlace j = evenPlace i := fun ⟨j, hj⟩ => by
      simp only [evenPlace, oddPlace] at hj
      omega
    have := congrFun h (evenPlace i)
    simpa [spread, injective_evenPlace.extend_apply, Function.extend_apply' _ _ _ he] using this
  rcases eq_or_ne t 0 with rfl | ht
  · exact ha (funext fun i => by simpa using hodd i)
  · exact hb (funext fun i => (smul_eq_zero.1 (heven i)).resolve_left ht)

/-- A segment of continuous maps into sequences, off zero, as a homotopy. -/
def segmentHomotopy {X : Type*} [TopologicalSpace X] (f g : C(X, Sequences))
    (h : ∀ (t : ℝ) x, (1 - t) • (f x).1 + t • (g x).1 ≠ 0) : ContinuousMap.Homotopy f g where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (f p.2).1 + (p.1 : ℝ) • (g p.2).1, h p.1 p.2⟩
  continuous_toFun := Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))) _
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

/-- A sequence spread along an injection. -/
def spreadMap (s : ℕ → ℕ) (hs : Function.Injective s) : C(Sequences, Sequences) :=
  ⟨fun z => ⟨spread s z.1, fun h => z.2 (funext fun i => by
      simpa [spread, hs.extend_apply] using congrFun h (s i))⟩,
    ((continuous_spread hs).comp continuous_subtype_val).subtype_mk _⟩

/-- Spreading is equivariant. -/
theorem spreadMap_smul (s : ℕ → ℕ) (hs : Function.Injective s) (g : rotationGroup 2)
    (z : Sequences) : spreadMap s hs (g • z) = g • spreadMap s hs z :=
  Subtype.ext (funext fun j => spread_turn hs g z.1 j)

/-- The first of two sequences to the odd places, across to the second at the even places, and
the second back. -/
def interleaveHomotopy :
    ContinuousMap.Homotopy (ContinuousMap.fst : C(Sequences × Sequences, Sequences))
      ContinuousMap.snd :=
  (segmentHomotopy ContinuousMap.fst
      ((spreadMap oddPlace injective_oddPlace).comp ContinuousMap.fst) fun t x =>
        segment_spread_ne_zero injective_oddPlace
          (fun i => show i < 2 * i + 1 by omega) t x.1.2).trans
    ((segmentHomotopy ((spreadMap oddPlace injective_oddPlace).comp ContinuousMap.fst)
        ((spreadMap evenPlace injective_evenPlace).comp ContinuousMap.snd) fun t x =>
          segment_odd_even_ne_zero t x.1.2 x.2.2).trans
      (segmentHomotopy ContinuousMap.snd
        ((spreadMap evenPlace injective_evenPlace).comp ContinuousMap.snd) fun t x =>
          segment_spread_ne_zero injective_evenPlace
            (fun i => show i < 2 * i + 2 by omega) t x.2.2).symm)

/-- The path between two sequences, jointly continuous in all three arguments. -/
def interleave : C(I × Sequences × Sequences, Sequences) :=
  interleaveHomotopy.toContinuousMap

/-- The path starts at the first sequence. -/
theorem interleave_zero (a b : Sequences) : interleave (0, a, b) = a :=
  interleaveHomotopy.apply_zero (a, b)

/-- The path ends at the second sequence. -/
theorem interleave_one (a b : Sequences) : interleave (1, a, b) = b :=
  interleaveHomotopy.apply_one (a, b)

/-- A segment of equivariant maps is equivariant. -/
theorem segmentHomotopy_smul {X : Type*} [TopologicalSpace X] [MulAction (rotationGroup 2) X]
    (f g : C(X, Sequences)) (h : ∀ (t : ℝ) x, (1 - t) • (f x).1 + t • (g x).1 ≠ 0)
    (γ : rotationGroup 2) {x : X} (hf : f (γ • x) = γ • f x) (hg : g (γ • x) = γ • g x) (t : I) :
    segmentHomotopy f g h (t, γ • x) = γ • segmentHomotopy f g h (t, x) := by
  refine Subtype.ext (funext fun i => ?_)
  change (1 - (t : ℝ)) • (f (γ • x)).1 i + (t : ℝ) • (g (γ • x)).1 i =
    γ.1.1 *ᵥ ((1 - (t : ℝ)) • (f x).1 i + (t : ℝ) • (g x).1 i)
  rw [hf, hg, mulVec_add, mulVec_smul, mulVec_smul]
  rfl

/-- The paths move with their ends under the rotations. -/
theorem interleave_smul (γ : rotationGroup 2) (t : I) (a b : Sequences) :
    interleave (t, γ • a, γ • b) = γ • interleave (t, a, b) := by
  change interleaveHomotopy (t, γ • (a, b)) = γ • interleaveHomotopy (t, (a, b))
  simp only [interleaveHomotopy, ContinuousMap.Homotopy.trans_apply,
    ContinuousMap.Homotopy.symm_apply]
  split_ifs <;>
    refine segmentHomotopy_smul _ _ _ _ ?_ ?_ _ <;>
      first
        | rfl
        | exact spreadMap_smul _ injective_oddPlace _ _
        | exact spreadMap_smul _ injective_evenPlace _ _

/-- A sequence with the first unit vector at the start. -/
def Sequences.base : Sequences :=
  ⟨fun _ => ![1, 0], fun h => by simpa using congrFun (congrFun h 0) 0⟩

instance : ContractibleSpace Sequences :=
  (contractible_iff_id_nullhomotopic _).2 ⟨Sequences.base,
    ⟨{ toFun := fun p => interleave (p.1, p.2, Sequences.base)
       continuous_toFun := interleave.continuous.comp
         (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
       map_zero_left := fun z => interleave_zero z _
       map_one_left := fun z => interleave_one z _ }⟩⟩

/-- The non-zero sequences have trivial homotopy groups and one component. -/
theorem subsingleton_homotopyGroup_sequences (k : ℕ) (z : Sequences) :
    Subsingleton (HomotopyGroup.Pi k Sequences z) := by
  rcases k with _ | k
  · have : Subsingleton (ZerothHomotopy Sequences) := ⟨fun a b =>
      Quotient.inductionOn₂ a b fun x y => Quotient.sound (PathConnectedSpace.joined x y)⟩
    exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  · exact HomotopyGroup.subsingleton_of_contractibleSpace z

end Interleave

end FusionFieldTheory.Extension
