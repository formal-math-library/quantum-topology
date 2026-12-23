/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.UnitInterval

/-!
# Lifts in the direction of the time

Let a space `E` have a map to the product of a space `B` with the unit interval.  A transport moves
the points of `E` over a box of the product in the direction of the time.  Let `B` have a map to a
normal Lindelöf space `M`.  If there is a transport over a neighbourhood of each point of the
product of `M` with the interval, then points of `E` at the time zero can be moved through the whole
interval, continuously in parameters and compatibly with the symmetries of `E` that commute with the
transports.

## Main definitions

* `KTheory.IsTransport`: transports over a box.

## Main results

* `KTheory.exists_lift_of_isTransport`: lifts over the whole interval.
-/

open Set Topology unitInterval

namespace KTheory

variable {M B E X Z A : Type*} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace E]
  [TopologicalSpace X] [TopologicalSpace Z] {π : B → M} {b : E → B} {h : E → I} {a : A → E → E}

/-- A **transport** in the direction of the time over the box `O × J`: the point `T e t` lies over
the same point of `B` as `e`, at the time `t`. -/
structure IsTransport (b : E → B) (h : E → I) (a : A → E → E) (O : Set B) (J : Set I)
    (T : E → I → E) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn (fun z : E × I => T z.1 z.2) {z | b z.1 ∈ O ∧ h z.1 ∈ J ∧ z.2 ∈ J}
  /-- It keeps the point of `B`. -/
  base_eq : ∀ e t, b e ∈ O → h e ∈ J → t ∈ J → b (T e t) = b e
  /-- It goes to the given time. -/
  time_eq : ∀ e t, b e ∈ O → h e ∈ J → t ∈ J → h (T e t) = t
  /-- It does not move a point to its own time. -/
  self_eq : ∀ e, b e ∈ O → h e ∈ J → T e (h e) = e
  /-- It commutes with the symmetries. -/
  map_eq : ∀ i e t, b e ∈ O → h e ∈ J → t ∈ J → T (a i e) t = a i (T e t)

/-- A family of points is moved to other times, where these differ from the old ones only over one
box with a transport. -/
theorem IsTransport.exists_move {O : Set B} {J : Set I} {T : E → I → E}
    (hT : IsTransport b h a O J T) (hb : Continuous b) (hh : Continuous h) (hO : IsOpen O)
    (hJ : IsOpen J) (ha : ∀ i e, h (a i e) = h e) {e : Z → E} (he : Continuous e) {s : Z → I}
    (hs : Continuous s) {C : Set Z} (hC : IsClosed C)
    (hCO : ∀ z ∈ C, b (e z) ∈ O ∧ h (e z) ∈ J ∧ s z ∈ J) (hCs : ∀ z ∉ C, s z = h (e z)) :
    ∃ e' : Z → E, Continuous e' ∧ (∀ z, b (e' z) = b (e z)) ∧ (∀ z, h (e' z) = s z) ∧
      (∀ z, s z = h (e z) → e' z = e z) ∧
      ∀ i z z', e z' = a i (e z) → s z' = s z → e' z' = a i (e' z) := by
  classical
  let e' : Z → E := fun z => if s z = h (e z) then e z else T (e z) (s z)
  have hmem : ∀ z, s z ≠ h (e z) → z ∈ C := fun z hz => by_contra fun hC' => hz (hCs z hC')
  have h₁ : ∀ z, b (e z) ∈ O → h (e z) ∈ J → e' z = T (e z) (s z) := fun z hzO hzJ => by
    by_cases hz : s z = h (e z)
    · simp only [e', if_pos hz]
      rw [hz, hT.self_eq _ hzO hzJ]
    · simp only [e', if_neg hz]
  refine ⟨e', continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_, fun z => ?_,
    fun z hz => if_pos hz, fun i z z' hz hs' => ?_⟩
  · by_cases hz : z ∈ C
    · have hD : IsOpen {z | b (e z) ∈ O ∧ h (e z) ∈ J ∧ s z ∈ J} :=
        (hO.preimage (hb.comp he)).inter ((hJ.preimage (hh.comp he)).inter (hJ.preimage hs))
      refine ContinuousOn.continuousAt (s := {z | b (e z) ∈ O ∧ h (e z) ∈ J ∧ s z ∈ J}) ?_
        (hD.mem_nhds (hCO z hz))
      exact (hT.continuousOn.comp (he.prodMk hs).continuousOn fun y hy => hy).congr
        fun y hy => h₁ y hy.1 hy.2.1
    · exact he.continuousAt.congr (Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hz)
        fun y hy => (if_pos (hCs y hy)).symm)
  · by_cases hz : s z = h (e z)
    · simp only [e', if_pos hz]
    · obtain ⟨h₂, h₃, h₄⟩ := hCO z (hmem z hz)
      simp only [e', if_neg hz, hT.base_eq _ _ h₂ h₃ h₄]
  · by_cases hz : s z = h (e z)
    · simp only [e', if_pos hz, hz]
    · obtain ⟨h₂, h₃, h₄⟩ := hCO z (hmem z hz)
      simp only [e', if_neg hz, hT.time_eq _ _ h₂ h₃ h₄]
  · by_cases hz₂ : s z = h (e z)
    · simp only [e', if_pos hz₂, hs', hz, ha]
    · obtain ⟨h₂, h₃, h₄⟩ := hCO z (hmem z hz₂)
      simp only [e', if_neg hz₂, hs', hz, ha, hT.map_eq _ _ _ h₂ h₃ h₄]

omit [TopologicalSpace B] in
/-- A transport over a smaller box. -/
theorem IsTransport.mono {O O' : Set B} {J : Set I} {T : E → I → E}
    (hT : IsTransport b h a O J T) (hO : O' ⊆ O) : IsTransport b h a O' J T :=
  ⟨hT.continuousOn.mono fun _ hz => ⟨hO hz.1, hz.2⟩, fun e t he => hT.base_eq e t (hO he),
    fun e t he => hT.time_eq e t (hO he), fun e he => hT.self_eq e (hO he),
    fun i e t he => hT.map_eq i e t (hO he)⟩

omit [TopologicalSpace B] in
/-- Over a neighbourhood of each point finitely many boxes with transports cover the interval. -/
theorem exists_isTransport_chain
    (hloc : ∀ m t, ∃ (O : Set M) (J : Set I) (T : E → I → E), IsOpen O ∧ m ∈ O ∧ IsOpen J ∧ t ∈ J ∧
      IsTransport b h a (π ⁻¹' O) J T) (m : M) :
    ∃ (O : Set M) (t : ℕ → I) (n : ℕ) (J : ℕ → Set I) (T : ℕ → E → I → E), IsOpen O ∧ m ∈ O ∧
      t 0 = 0 ∧ Monotone t ∧ t n = 1 ∧ (∀ k, IsOpen (J k)) ∧ (∀ k, Icc (t k) (t (k + 1)) ⊆ J k) ∧
      ∀ k < n, IsTransport b h a (π ⁻¹' O) (J k) (T k) := by
  choose O J T hO hm hJ ht hT using hloc m
  obtain ⟨t, ht₀, htm, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hJ
    fun s _ => mem_iUnion.2 ⟨s, ht s⟩
  choose i hi using hsub
  exact ⟨⋂ k : Fin n, O (i k), t, n, fun k => J (i k), fun k => T (i k),
    isOpen_iInter_of_finite fun k => hO _, mem_iInter.2 fun k => hm _, ht₀, htm, hn n le_rfl,
    fun k => hJ _, hi,
    fun k hk => (hT (i k)).mono
      (preimage_mono (iInter_subset (fun k : Fin n => O (i k)) ⟨k, hk⟩))⟩

/-- A family of points is moved to later times over a neighbourhood with a chain of transports. -/
theorem exists_step (hb : Continuous b) (hh : Continuous h) (hah : ∀ i e, h (a i e) = h e)
    {O : Set B} {t : ℕ → I} {n : ℕ} {J : ℕ → Set I} {T : ℕ → E → I → E} (hO : IsOpen O)
    (ht₀ : t 0 = 0) (ht : Monotone t) (htn : t n = 1)
    (hJ : ∀ k, IsOpen (J k)) (hJt : ∀ k, Icc (t k) (t (k + 1)) ⊆ J k)
    (hT : ∀ k < n, IsTransport b h a O (J k) (T k)) {e : Z → E} (he : Continuous e) {s : Z → I}
    (hs : Continuous s) (hes : ∀ z, h (e z) ≤ s z) {C : Set Z} (hC : IsClosed C)
    (hCO : ∀ z ∈ C, b (e z) ∈ O) (hCs : ∀ z ∉ C, s z = h (e z)) :
    ∃ e' : Z → E, Continuous e' ∧ (∀ z, b (e' z) = b (e z)) ∧ (∀ z, h (e' z) = s z) ∧
      (∀ z, s z = h (e z) → e' z = e z) ∧
      ∀ i z z', e z' = a i (e z) → s z' = s z → e' z' = a i (e' z) := by
  suffices key : ∀ k ≤ n, ∃ e' : Z → E, Continuous e' ∧ (∀ z, b (e' z) = b (e z)) ∧
      (∀ z, h (e' z) = max (h (e z)) (min (t k) (s z))) ∧ (∀ z, s z = h (e z) → e' z = e z) ∧
      ∀ i z z', e z' = a i (e z) → s z' = s z → e' z' = a i (e' z) by
    obtain ⟨e', h₁, h₂, h₃, h₄, h₅⟩ := key n le_rfl
    refine ⟨e', h₁, h₂, fun z => ?_, h₄, h₅⟩
    rw [h₃, htn, min_eq_right unitInterval.le_one', max_eq_right (hes z)]
  intro k hk
  induction k with
  | zero =>
    refine ⟨e, he, fun _ => rfl, fun z => ?_, fun _ _ => rfl, fun _ _ _ h _ => h⟩
    rw [ht₀, min_eq_left unitInterval.nonneg', max_eq_left unitInterval.nonneg']
  | succ k ih =>
    obtain ⟨e₁, h₁, h₂, h₃, h₄, h₅⟩ := ih (by omega)
    have htk := ht k.le_succ
    obtain ⟨e₂, k₁, k₂, k₃, k₄, k₅⟩ := (hT k (by omega)).exists_move hb hh hO (hJ k) hah h₁
      (s := fun z => max (h (e z)) (min (t (k + 1)) (s z)))
      ((hh.comp he).max (continuous_const.min hs))
      (C := C ∩ ({z | t k ≤ s z} ∩ {z | h (e z) ≤ t (k + 1)}))
      (hC.inter ((isClosed_le continuous_const hs).inter
        (isClosed_le (hh.comp he) continuous_const)))
      (fun z hz => by
        obtain ⟨hz, hz₁, hz₂⟩ := hz
        refine ⟨h₂ z ▸ hCO z hz, hJt k ?_, hJt k ?_⟩
        · rw [h₃, min_eq_left hz₁]
          exact ⟨le_max_right _ _, max_le hz₂ htk⟩
        · exact ⟨le_max_of_le_right (le_min htk hz₁), max_le hz₂ (min_le_left _ _)⟩)
      fun z hz => by
        rw [h₃]
        by_cases hzC : z ∈ C
        · have hz' : ¬ (t k ≤ s z ∧ h (e z) ≤ t (k + 1)) := fun h => hz ⟨hzC, h⟩
          rcases not_and_or.1 hz' with hz' | hz'
          · have hz' := (not_le.1 hz').le
            rw [min_eq_right hz', min_eq_right (hz'.trans htk)]
          · have hz' := (not_le.1 hz').le
            rw [max_eq_left ((min_le_left _ _).trans hz'),
              max_eq_left ((min_le_left _ _).trans (htk.trans hz'))]
        · rw [hCs z hzC, max_eq_left (min_le_right _ _), max_eq_left (min_le_right _ _)]
    refine ⟨e₂, k₁, fun z => (k₂ z).trans (h₂ z), k₃, fun z hz => ?_, fun i z z' hz hs' => ?_⟩
    · refine (k₄ z ?_).trans (h₄ z hz)
      rw [h₃, hz, max_eq_left (min_le_right _ _), max_eq_left (min_le_right _ _)]
    · exact k₅ i z z' (h₅ i z z' hz hs') (by simp only [hz, hah, hs'])

/-- **Lifts over the whole interval.**  If there are transports over neighbourhoods of all points of
the product of a normal Lindelöf space `M` with the interval, then points at the time zero are moved
to all times. -/
theorem exists_lift_of_isTransport [NormalSpace M] [ParacompactSpace M] [LindelofSpace M]
    (hπ : Continuous π) (hb : Continuous b) (hh : Continuous h)
    (hab : ∀ i e, π (b (a i e)) = π (b e))
    (hah : ∀ i e, h (a i e) = h e)
    (hloc : ∀ m t, ∃ (O : Set M) (J : Set I) (T : E → I → E), IsOpen O ∧ m ∈ O ∧ IsOpen J ∧ t ∈ J ∧
      IsTransport b h a (π ⁻¹' O) J T)
    {x : X → E} (hx : Continuous x) (hx₀ : ∀ y, h (x y) = 0) {c : A → X → X}
    (hc : ∀ i y, x (c i y) = a i (x y)) :
    ∃ L : X × I → E, Continuous L ∧ (∀ y, L (y, 0) = x y) ∧ (∀ z, b (L z) = b (x z.1)) ∧
      (∀ z, h (L z) = z.2) ∧ ∀ i y t, L (c i y, t) = a i (L (y, t)) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨y₀⟩⟩
  · exact ⟨fun z => hX.elim z.1, continuous_iff_continuousAt.2 fun z => hX.elim z.1,
      fun y => hX.elim y, fun z => hX.elim z.1, fun z => hX.elim z.1, fun _ y => hX.elim y⟩
  choose O t n J T hO hm ht₀ ht htn hJ hJt hT using exists_isTransport_chain hloc
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds fun m => (hO m).mem_nhds (hm m)
  obtain ⟨f, rfl⟩ := hs.exists_eq_range (by
    obtain ⟨m, hm, -⟩ := mem_iUnion₂.1 (hcov.ge (mem_univ (π (b (x y₀)))))
    exact ⟨m, hm⟩)
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i => O (f i))
    (fun i => hO _) fun m hm => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.1 (hcov.ge hm)
      exact mem_iUnion.2 ⟨i, hi⟩
  have hm₀ : Continuous fun z : X × I => π (b (x z.1)) :=
    hπ.comp (hb.comp (hx.comp continuous_fst))
  -- the part of the time that is reached after some steps
  let S : ℕ → M → I := fun i m => projIcc 0 1 zero_le_one (∑ j ∈ Finset.range i, ρ j m)
  have hS : ∀ i, Continuous (S i) := fun i =>
    continuous_projIcc.comp (continuous_finsetSum _ fun j _ => (ρ j).continuous)
  have hSs : ∀ i m, ρ i m = 0 → S (i + 1) m = S i m := fun i m h => by
    simp only [S, Finset.sum_range_succ, h, add_zero]
  have hSm : ∀ i m, S i m ≤ S (i + 1) m := fun i m => monotone_projIcc _ (by
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (ρ.nonneg i m))
  have hSt : ∀ i, Continuous fun z : X × I => z.2 * S i (π (b (x z.1))) := fun i =>
    continuous_snd.mul ((hS i).comp hm₀)
  let P : ℕ → (X × I → E) → Prop := fun i L => Continuous L ∧ (∀ z, b (L z) = b (x z.1)) ∧
    (∀ z, h (L z) = z.2 * S i (π (b (x z.1)))) ∧ (∀ y, L (y, 0) = x y) ∧
    ∀ j y t, L (c j y, t) = a j (L (y, t))
  have hP₀ : P 0 fun z => x z.1 := ⟨hx.comp continuous_fst, fun _ => rfl, fun z => by
    simp [hx₀, S], fun _ => rfl, fun j y _ => hc j y⟩
  have hstep : ∀ i L, P i L → ∃ L', P (i + 1) L' ∧ ∀ z, ρ i (π (b (x z.1))) = 0 → L' z = L z := by
    rintro i L ⟨h₁, h₂, h₃, h₄, h₅⟩
    obtain ⟨L', k₁, k₂, k₃, k₄, k₅⟩ := exists_step hb hh hah ((hO (f i)).preimage hπ) (ht₀ _)
      (ht _) (htn _) (hJ _) (hJt _) (hT _) h₁ (hSt (i + 1))
      (fun z => (h₃ z).trans_le (mul_le_mul_right (hSm i _) z.2))
      (C := {z | π (b (x z.1)) ∈ tsupport (ρ i)}) ((isClosed_tsupport _).preimage hm₀)
      (fun z hz => (h₂ z).symm ▸ hρ i hz)
      fun z hz => by rw [h₃, hSs i _ (image_eq_zero_of_notMem_tsupport hz)]
    refine ⟨L', ⟨k₁, fun z => (k₂ z).trans (h₂ z), k₃, fun y => ?_, fun j y t => ?_⟩,
      fun z hz => ?_⟩
    · refine (k₄ _ ?_).trans (h₄ y)
      rw [h₃, zero_mul, zero_mul]
    · exact k₅ j (y, t) (c j y, t) (h₅ j y t) (by simp only [hc, hab])
    · exact k₄ z (by rw [h₃, hSs i _ hz])
  obtain ⟨F, hF, hF'⟩ : ∃ F : ℕ → X × I → E, (∀ i, P i (F i)) ∧
      ∀ i z, ρ i (π (b (x z.1))) = 0 → F (i + 1) z = F i z := by
    have : Nonempty E := ⟨x y₀⟩
    choose! next hnext using hstep
    let F : ℕ → X × I → E := fun i => Nat.rec (fun z => x z.1) next i
    have hF : ∀ i, P i (F i) := fun i => by
      induction i with
      | zero => exact hP₀
      | succ i ih => exact (hnext i _ ih).1
    exact ⟨F, hF, fun i => (hnext i _ (hF i)).2⟩
  -- near each point finitely many steps suffice
  have hfin : ∀ m, ∃ V ∈ 𝓝 m, ∃ N, ∀ m' ∈ V, S N m' = 1 ∧ ∀ i, N ≤ i → ρ i m' = 0 := fun m => by
    obtain ⟨V, hV, hfin⟩ := ρ.locallyFinite m
    obtain ⟨N, hN⟩ := hfin.bddAbove
    have h0 : ∀ m' ∈ V, ∀ i, N + 1 ≤ i → ρ i m' = 0 := fun m' hm' i hi => by
      by_contra h
      exact absurd (hN ⟨m', h, hm'⟩) (by omega)
    refine ⟨V, hV, N + 1, fun m' hm' => ⟨?_, h0 m' hm'⟩⟩
    have h1 : ∑ j ∈ Finset.range (N + 1), ρ j m' = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ fun i hi => ?_]
      · exact ρ.sum_eq_one (mem_univ m')
      · exact Finset.mem_coe.2 (Finset.mem_range.2 (not_le.1 fun h => hi (h0 m' hm' i h)))
    simp only [S, h1, projIcc_right]
    rfl
  choose V hV N hN using hfin
  have hconst : ∀ z m, π (b (x z.1)) ∈ V m → ∀ i, N m ≤ i → F i z = F (N m) z := by
    intro z m hz i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (hF' i z ((hN m _ hz).2 i hi)).trans ih
  have heq : ∀ z m, π (b (x z.1)) ∈ V m → F (N (π (b (x z.1)))) z = F (N m) z := fun z m hz =>
    (hconst z _ (mem_of_mem_nhds (hV _)) _ (le_max_left _ (N m))).symm.trans
      (hconst z m hz _ (le_max_right _ _))
  refine ⟨fun z => F (N (π (b (x z.1)))) z, continuous_iff_continuousAt.2 fun z => ?_,
    fun y => (hF _).2.2.2.1 y, fun z => (hF _).2.1 z, fun z => ?_, fun j y t => ?_⟩
  · refine (hF (N (π (b (x z.1))))).1.continuousAt.congr ?_
    filter_upwards [hm₀.continuousAt (hV (π (b (x z.1))))] with z' hz'
    exact (heq z' _ hz').symm
  · rw [(hF _).2.2.1, (hN _ _ (mem_of_mem_nhds (hV _))).1, mul_one]
  · simp only [hc, hab]
    exact (hF _).2.2.2.2 j y t

end KTheory
