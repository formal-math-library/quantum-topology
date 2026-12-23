/-
Loops of one surface of a crossed pair in general position to the other.
-/
import Canon.Lemmas.GordonLitherland.Loops.Polygon
import Canon.Lemmas.Manifold.ChartLinearChange

/-!
# General position of loops

Every smooth loop of the first surface of a crossed pair is homotopic in it to one that avoids the
edge and crosses the circles transversally to the second surface, each at most once, outside a
given finite set and at finitely many times in a period.  The loop is made of chords of pieces
whose ends are chosen one after the other outside null sets.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.swap`
* `Knot.GordonLitherland.IsCrossedPair.exists_loop_general_position`
-/

open Set Topology Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S : Set E3}

/-- A crossed pair may be read the other way round. -/
theorem IsCrossedPair.swap (h : IsCrossedPair L c F S) : IsCrossedPair L c S F := by
  let R : E3 ≃L[ℝ] E3 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)).toContinuousLinearEquiv
  have hR : ∀ (y : E3) (i : Fin 3), R y i = y (Equiv.swap (0 : Fin 3) 1 i) := fun y i => by
    simp [R, Equiv.symm_swap]
  have himg : ∀ p : E3 → Prop, R '' {y | p y} = {y | p (R y)} := fun p => by
    have hRR : ∀ y, R (R y) = y := fun y => by ext i; rw [hR, hR, Equiv.swap_apply_self]
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ (by rwa [mem_ofPred_eq, hRR]), fun hy => ⟨R y, hy, hRR y⟩⟩
  refine ⟨h.isCompact_right, h.isCompact_left, h.isSurfaceAt_right, h.isSurfaceAt_left,
    by rw [inter_comm, h.inter_eq], h.disjoint_carrier, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨φ, hφ, hps, hF, hS⟩ := h.exists_chart_crossing p hp
    refine ⟨_, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ R, by simpa using hps,
      ?_, ?_⟩
    · rw [Manifold.trans_continuousLinearEquiv_image φ R S hS, himg fun y => y 1 = 0]
      simp [hR]
    · rw [Manifold.trans_continuousLinearEquiv_image φ R F hF, himg fun y => y 0 = 0]
      simp [hR]
  · obtain ⟨φ, hφ, hps, hF, hS, hL⟩ := h.exists_chart_edge p hp
    refine ⟨_, Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ R, by simpa using hps,
      ?_, ?_, ?_⟩
    · rw [Manifold.trans_continuousLinearEquiv_image φ R S hS,
        himg fun y => y 1 = 0 ∧ 0 ≤ y 0]
      simp [hR]
    · rw [Manifold.trans_continuousLinearEquiv_image φ R F hF,
        himg fun y => y 0 = 0 ∧ 0 ≤ y 1]
      simp [hR]
    · rw [Manifold.trans_continuousLinearEquiv_image φ R L.carrier hL,
        himg fun y => y 0 = 0 ∧ y 1 = 0]
      simp [hR, and_comm]

/-- Every point of the first surface lies in a piece. -/
theorem IsCrossedPair.exists_piece_left (h : IsCrossedPair L c F S) {p : E3} (hp : p ∈ F) :
    ∃ P : SurfacePiece F L.carrier, p ∈ P.V :=
  exists_surfacePiece (link_isCompact_carrier L).isClosed h.isSurfaceAt_left (fun q hq => by
    obtain ⟨φ, hφ, hqs, hF, -, hL⟩ := h.exists_chart_edge q hq
    exact ⟨φ, hφ, hqs, hF, hL⟩) hp

/-- A point of the surface off the edge has interior coordinates. -/
theorem SurfacePiece.coord_mem_interior (P : SurfacePiece F L.carrier) {a : E3} (ha : a ∈ P.V ∩ F)
    (haL : a ∉ L.carrier) : P.coord a ∈ interior P.K :=
  (P.mem_interior_iff _ (P.coord_mem a ha)).2 (by rwa [P.param_coord a ha])

/-- The circles are null in the coordinates of a piece. -/
theorem SurfacePiece.exists_null_forall_notMem (P : SurfacePiece F L.carrier)
    (c : Link (𝓡 3) E3 m) :
    ∃ N : Set (ℝ × ℝ), volume N = 0 ∧ ∀ y ∈ P.K, y ∉ N → P.param y ∉ c.carrier := by
  refine ⟨⋃ j, (fun s => P.coord (c j s)) '' {s | c j s ∈ P.V}, measure_iUnion_null fun j =>
    volume_curve_eq_zero fun s hs => DifferentiableAt.comp s
      ((P.contDiffAt_coord _ hs).differentiableAt (by simp))
      ((link_contDiff c j).differentiable (by simp) s), fun y hy hyN hc => hyN ?_⟩
  obtain ⟨j, t, ht⟩ : ∃ j t, c j t = P.param y := by simpa [Link.carrier] using hc
  refine mem_iUnion.2 ⟨j, t, ?_, ?_⟩
  · rw [mem_ofPred_eq, ht]; exact (P.param_mem y hy).1
  · simp only [ht, P.coord_param y hy]

/-- Near a point of two pieces there are points outside any null set, joined to it in both. -/
theorem exists_vertex {C : Set E3} (P P' : SurfacePiece F C) {z : E3} (hz : z ∈ P.V ∩ P'.V ∩ F)
    {N : Set (ℝ × ℝ)} (hN : volume N = 0) :
    ∃ y ∈ interior P.K, y ∉ N ∧ P.param y ∈ P'.V ∧ ∃ p : ℝ → E3, ContinuousOn p (Icc 0 1) ∧
      p 0 = z ∧ p 1 = P.param y ∧ ∀ r ∈ Icc (0 : ℝ) 1, p r ∈ P.V ∩ P'.V ∩ F := by
  have hzK := P.coord_mem z ⟨hz.1.1, hz.2⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    ((P.contDiffAt_param _ hzK).continuousAt.preimage_mem_nhds
      (P'.isOpen.mem_nhds (by rw [P.param_coord z ⟨hz.1.1, hz.2⟩]; exact hz.1.2)))
  have hO : 0 < volume (Metric.ball (P.coord z) ρ ∩ interior P.K) :=
    (Metric.isOpen_ball.inter isOpen_interior).measure_pos volume
      (mem_closure_iff_nhds.1 (P.subset_closure hzK) _ (Metric.ball_mem_nhds _ hρ))
  obtain ⟨y, ⟨hyb, hyi⟩, hyN⟩ : ((Metric.ball (P.coord z) ρ ∩ interior P.K) \ N).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    exact hO.ne' (measure_mono_null hne hN)
  refine ⟨y, hyi, hyN, hball hyb, fun r => P.param (P.coord z + r • (y - P.coord z)),
    P.continuousOn_param.comp (by fun_prop) fun r hr =>
      P.convex.add_smul_sub_mem hzK (interior_subset hyi) hr, ?_, ?_, fun r hr => ?_⟩
  · simpa using P.param_coord z ⟨hz.1.1, hz.2⟩
  · simp
  · have hrK := P.convex.add_smul_sub_mem hzK (interior_subset hyi) hr
    exact ⟨⟨(P.param_mem _ hrK).1, hball ((convex_ball _ _).add_smul_sub_mem
      (Metric.mem_ball_self hρ) hyb hr)⟩, (P.param_mem _ hrK).2⟩

/-- Two chords with a common end, not in one line, meet only there. -/
theorem mem_line_of_chords_meet {A B y : ℝ × ℝ} {s r : ℝ} (hs : s ≠ 0) (hAB : A ≠ B)
    (e : A + r • (y - A) = y + s • (B - y)) : y ∈ range fun l : ℝ => A + l • (B - A) := by
  have key : (1 - s - r) • (y - A) = -(s • (B - A)) := by
    rw [show (1 - s - r) • (y - A) = y + s • (B - y) - (A + r • (y - A)) - s • (B - A) by module,
      e, sub_self, zero_sub]
  by_cases hd : 1 - s - r = 0
  · rw [hd, zero_smul, zero_eq_neg, smul_eq_zero] at key
    exact absurd (sub_eq_zero.1 (key.resolve_left hs)).symm hAB
  · refine ⟨-((1 - s - r)⁻¹ * s), ?_⟩
    change A + (-((1 - s - r)⁻¹ * s)) • (B - A) = y
    rw [neg_smul, mul_smul, ← smul_neg, ← key, smul_smul, inv_mul_cancel₀ hd, one_smul,
      add_sub_cancel]

/-- A continuous loop of the first surface splits into `k + 2` parts in pieces of it, the last two
parts in the same piece. -/
theorem IsCrossedPair.exists_subdivision (h : IsCrossedPair L c F S) {x : ℝ → E3}
    (hxc : Continuous x) (hxp : Function.Periodic x (2 * Real.pi)) (hxF : ∀ t, x t ∈ F) :
    ∃ (k : ℕ) (P : ℤ → SurfacePiece F L.carrier), 2 ≤ k ∧
      Function.Periodic P ((k + 2 : ℕ) : ℤ) ∧ P (k + 1) = P k ∧ ∀ (j : ℤ) (v : ℝ),
        v ∈ Icc (0 : ℝ) 1 → x (2 * Real.pi * (j + v) / (k + 2 : ℕ)) ∈ (P j).V ∩ F := by
  set Z : ℝ → E3 := fun w => x (2 * Real.pi * w) with hZ
  have hZper : Function.Periodic Z 1 := fun w => by
    simp only [hZ, mul_add, mul_one]; exact hxp _
  choose Pp hPp using fun p : F => h.exists_piece_left p.2
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun p : F => Z ⁻¹' (Pp p).V)
    (fun p => (Pp p).isOpen.preimage (hxc.comp (by fun_prop)))
    fun t _ => mem_iUnion.2 ⟨⟨Z t, hxF _⟩, hPp ⟨Z t, hxF _⟩⟩
  have : Nonempty F := ⟨⟨x 0, hxF 0⟩⟩
  choose! piece hpiece using hleb
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hδ
  set M : ℕ := M₀ + 2 with hMdef
  have hM : (0 : ℝ) < M := by simp [M]; positivity
  have hMδ : 1 / (M : ℝ) < δ := lt_of_le_of_lt (by simp only [M]; gcongr; push_cast; linarith) hM₀
  let P : ℤ → SurfacePiece F L.carrier := fun j =>
    Pp (piece ((((j / 2) % (M : ℤ) : ℤ) : ℝ) / M))
  refine ⟨2 * M₀ + 2, P, by omega, fun j => ?_, ?_, fun j v hv => ⟨?_, hxF _⟩⟩
  · simp only [P]
    rw [show ((2 * M₀ + 2 + 2 : ℕ) : ℤ) = 2 * (M : ℤ) by simp [M]; ring,
      Int.add_mul_ediv_left _ _ two_ne_zero, Int.add_emod_right]
  · simp only [P]
    rw [show (((2 * M₀ + 2 : ℕ) : ℤ) + 1) / 2 = ((2 * M₀ + 2 : ℕ) : ℤ) / 2 by omega]
  set i : ℤ := j / 2
  set r : ℤ := i % (M : ℤ)
  set q : ℤ := i / (M : ℤ)
  have hMz : (0 : ℤ) < M := by simp [M]; omega
  have hir : (i : ℝ) = r + q * M := by
    have := Int.emod_add_mul_ediv i M
    rw [mul_comm] at this
    exact_mod_cast this.symm
  have hx0 : (r : ℝ) / M ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by exact_mod_cast Int.emod_nonneg _ hMz.ne') hM.le, ?_⟩
    rw [div_le_one hM]
    exact_mod_cast (Int.emod_lt_of_pos i hMz).le
  have hj : (2 * i : ℝ) ≤ j ∧ (j : ℝ) ≤ 2 * i + 1 := by
    constructor <;> exact_mod_cast (by simp only [i]; omega)
  have hw : Z ((j + v) / (2 * M) - q) = Z ((j + v) / (2 * M)) := by
    simpa using hZper.sub_int_mul_eq (x := (j + v) / (2 * (M : ℝ))) q
  have hin := hpiece _ hx0 (show ((j + v) / (2 * (M : ℝ)) - q) ∈ Metric.ball ((r : ℝ) / M) δ by
    rw [Metric.mem_ball, Real.dist_eq]
    refine lt_of_le_of_lt ?_ hMδ
    have e : (j + v) / (2 * (M : ℝ)) - q - r / M = (j + v - 2 * i) / 2 * (1 / M) := by
      field_simp
      linear_combination 2 * hir
    rw [e, abs_mul, abs_of_pos (one_div_pos.2 hM)]
    refine mul_le_of_le_one_left (one_div_pos.2 hM).le ?_
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2, hj.1, hj.2])
  rw [mem_preimage, hw] at hin
  simp only [P, hZ] at hin ⊢
  convert hin using 2
  simp only [M]
  push_cast
  ring

/-- **General position.**  A loop of the first surface is homotopic in it to one that misses the
edge and crosses the circles transversally to the second surface, outside a given finite set, each
point at most once and at finitely many times in a period. -/
theorem IsCrossedPair.exists_loop_general_position (h : IsCrossedPair L c F S) {x : ℝ → E3}
    (hx : IsLoopIn F x) {Q : Set E3} (hQ : Q.Finite) :
    ∃ y : ℝ → E3, IsLoopIn F y ∧
      (∃ H : ℝ × ℝ → E3, Continuous H ∧ (∀ r t, H (r, t + 2 * Real.pi) = H (r, t)) ∧
        (∀ z, H z ∈ F) ∧ (∀ t, H (0, t) = x t) ∧ ∀ t, H (1, t) = y t) ∧
      (∀ t, y t ∉ L.carrier) ∧
      (∀ t, y t ∈ c.carrier → y t ∉ Q ∧ deriv y t ∉ tangentConeAt ℝ S (y t)) ∧
      (∀ s t, y s = y t → y t ∈ c.carrier → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      {t ∈ Icc (0 : ℝ) (2 * Real.pi) | y t ∈ c.carrier}.Finite := by
  obtain ⟨l, P, hl, hP, hlast, hmem⟩ := h.exists_subdivision hx.contDiff.continuous hx.periodic
    hx.mem
  set X : ℝ → E3 := fun u => x (2 * Real.pi * u / (l + 2 : ℕ)) with hXdef
  have hNR : (0 : ℝ) < (l + 2 : ℕ) := by positivity
  have hXper : Function.Periodic X (l + 2 : ℕ) := fun u => by
    simp only [hXdef]
    rw [show 2 * Real.pi * (u + (l + 2 : ℕ)) / (l + 2 : ℕ) =
      2 * Real.pi * u / (l + 2 : ℕ) + 2 * Real.pi by field_simp]
    exact hx.periodic _
  have hXi : ∀ j : ℤ, X j ∈ (P (j - 1)).V ∩ (P j).V ∩ F := fun j => by
    have h1 := hmem (j - 1) 1 (right_mem_Icc.2 zero_le_one)
    have h2 := hmem j 0 (left_mem_Icc.2 zero_le_one)
    push_cast at h1 h2
    rw [sub_add_cancel] at h1
    rw [add_zero] at h2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hXdef] using h1.1
    · simpa [hXdef] using h2.1
    · simpa [hXdef] using h2.2
  -- vertices, with the crossings of the chords between them
  let Vtx : ℕ → E3 → Prop := fun i a => a ∉ L.carrier ∧ a ∉ c.carrier ∧ ∃ p : ℝ → E3,
    ContinuousOn p (Icc 0 1) ∧ p 0 = X i ∧ p 1 = a ∧
      ∀ r ∈ Icc (0 : ℝ) 1, p r ∈ (P (i - 1)).V ∩ (P i).V ∩ F
  have hVmem : ∀ {i a}, Vtx i a → a ∈ (P (i - 1)).V ∩ (P i).V ∩ F := fun {i a} hv => by
    obtain ⟨p, -, -, hp1, hp⟩ := hv.2.2
    exact hp1 ▸ hp 1 (right_mem_Icc.2 zero_le_one)
  have hVint : ∀ {i a}, Vtx i a → (P i).coord a ∈ interior (P i).K := fun {i a} hv =>
    (P i).coord_mem_interior ⟨(hVmem hv).1.2, (hVmem hv).2⟩ hv.1
  have hVintS : ∀ {i : ℕ} {a}, Vtx (i + 1) a → (P i).coord a ∈ interior (P i).K :=
    fun {i a} hv => by
      have := hVmem hv
      push_cast at this
      rw [add_sub_cancel_right] at this
      exact (P i).coord_mem_interior ⟨this.1.1, this.2⟩ hv.1
  let pt : (ℕ → E3) → ℕ → ℝ → E3 := fun a i s =>
    (P i).param ((P i).coord (a i) + s • ((P i).coord (a (i + 1)) - (P i).coord (a i)))
  let Qs : (ℕ → E3) → ℕ → Set E3 := fun a i =>
    Q ∪ ⋃ j ∈ Finset.range i, pt a j '' {s ∈ Icc (0 : ℝ) 1 | pt a j s ∈ c.carrier}
  let Good : (ℕ → E3) → ℕ → Prop := fun a k => (∀ i < k, Vtx i (a i)) ∧
    (∀ i < k, 0 < i → a i ≠ a 0) ∧ ∀ i, i + 1 < k → (P i).IsTransverseChord c
      ((P i).coord (a i)) ((P i).coord (a (i + 1))) (Qs a i)
  have hQs : ∀ {a k}, Good a k → ∀ i, i < k → (Qs a i).Finite := fun {a k} hG i hi =>
    hQ.union ((Finset.range i).finite_toSet.biUnion fun j hj => (h.finite_chord_crossings (P j)
      (hVint (hG.1 j (by simp at hj; omega))) (hVintS (hG.1 (j + 1) (by simp at hj; omega)))
      (hG.2.2 j (by simp at hj; omega))).image _)
  have hQs_congr : ∀ {a a' : ℕ → E3} {i}, (∀ j ≤ i, a j = a' j) → Qs a i = Qs a' i :=
    fun {a a' i} e => by
      refine congrArg (Q ∪ ·) (iUnion₂_congr fun j hj => ?_)
      have hj' := Finset.mem_range.1 hj
      simp only [pt, e j hj'.le, e (j + 1) hj']
  have hstep : ∀ k, k ≤ l + 1 → ∃ a, Good a k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ => 0, by simp [Good]⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, ha⟩ := ih (by omega)
      obtain ⟨N₀, hN₀, hc₀⟩ := (P ((k : ℤ) - 1)).exists_null_forall_notMem c
      obtain ⟨N₁, hN₁, hN₁'⟩ : ∃ N : Set (ℝ × ℝ), volume N = 0 ∧
          ∀ y ∈ interior (P ((k : ℤ) - 1)).K, y ∉ N → 0 < k →
            (P ((k : ℤ) - 1)).param y ≠ a 0 ∧ (P ((k : ℤ) - 1)).IsTransverseChord c
              ((P ((k : ℤ) - 1)).coord (a (k - 1))) y (Qs a (k - 1)) := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · exact ⟨∅, measure_empty, fun _ _ _ h0 => absurd h0 (lt_irrefl 0)⟩
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have e : ((j + 1 : ℕ) : ℤ) - 1 = j := by push_cast; ring
        rw [e, show j + 1 - 1 = j from rfl]
        obtain ⟨N, hN, hN'⟩ := (P j).exists_null_forall_isTransverseChord (c := c)
          (Q := Qs a j) (hVint (ha.1 j (by omega)))
          (by rw [(P j).param_coord _ ⟨(hVmem (ha.1 j (by omega))).1.2,
              (hVmem (ha.1 j (by omega))).2⟩]
              exact (ha.1 j (by omega)).2.1) (hQs ha j (by omega))
        refine ⟨N ∪ {(P j).coord (a 0)}, measure_union_null hN ?_, fun y hy hyN _ => ?_⟩
        · exact measure_mono_null (by simp) (volume_line_eq_zero ((P j).coord (a 0)) 0)
        simp only [mem_union, mem_singleton_iff, not_or] at hyN
        refine ⟨fun e0 => hyN.2 ?_, (hN' y hy hyN.1).2.2⟩
        rw [← e0, (P j).coord_param y (interior_subset hy)]
      obtain ⟨y, hy, hyN, hy', p, hp⟩ := exists_vertex (P ((k : ℤ) - 1)) (P k)
        (hXi k) (measure_union_null hN₀ hN₁)
      simp only [mem_union, not_or] at hyN
      refine ⟨Function.update a k ((P ((k : ℤ) - 1)).param y), fun i hi => ?_, fun i hi hi0 => ?_,
        fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_of_ne hi.ne]; exact ha.1 i hi
        · rw [Function.update_self]
          refine ⟨((P _).mem_interior_iff _ (interior_subset hy)).1 hy,
            hc₀ y (interior_subset hy) hyN.1, p, hp.1, ?_, hp.2.2.1, hp.2.2.2⟩
          simpa using hp.2.1
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [Function.update_of_ne hi.ne, Function.update_of_ne (by omega : (0 : ℕ) ≠ k)]
          exact ha.2.1 i hi hi0
        · rw [Function.update_self, Function.update_of_ne hi0.ne]
          exact (hN₁' y hy hyN.2 hi0).1
      · have e := hQs_congr (a := Function.update a k ((P ((k : ℤ) - 1)).param y)) (a' := a)
          (i := i) fun j hj => Function.update_of_ne (by omega) _ _
        rw [e, Function.update_of_ne (by omega : i ≠ k)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi'
        · rw [Function.update_of_ne (by omega : i + 1 ≠ k)]; exact ha.2.2 i hi'
        · subst hi'
          rw [Function.update_self]
          have := (hN₁' y hy hyN.2 (Nat.succ_pos i)).2
          have e' : ((i + 1 : ℕ) : ℤ) - 1 = i := by push_cast; ring
          simp only [e', add_tsub_cancel_right] at this hy ⊢
          rwa [(P i).coord_param y (interior_subset hy)]
  obtain ⟨a, ha⟩ := hstep (l + 1) le_rfl
  -- the last vertex
  have hl0 := ha.1 0 (by omega)
  have hll := ha.1 l (by omega)
  have hP0 : P (-1) = P l := by
    rw [← hlast, ← hP (-1)]; push_cast; ring_nf
  have ha0V : a 0 ∈ (P l).V ∩ F := by
    have := hVmem hl0
    rw [Nat.cast_zero, zero_sub, hP0] at this
    exact ⟨this.1.1, this.2⟩
  have halV : a l ∈ (P l).V ∩ F := ⟨(hVmem hll).1.2, (hVmem hll).2⟩
  have hAB : (P l).coord (a l) ≠ (P l).coord (a 0) := fun e =>
    ha.2.1 l (by omega) (by omega) (by rw [← (P l).param_coord _ halV, e, (P l).param_coord _ ha0V])
  obtain ⟨N₁, hN₁, hN₁'⟩ := (P l).exists_null_forall_isTransverseChord (c := c) (Q := Qs a l)
    ((P l).coord_mem_interior halV hll.1) (by rw [(P l).param_coord _ halV]; exact hll.2.1)
    (hQs ha l (by omega))
  obtain ⟨N₂, hN₂, hN₂'⟩ := (P l).exists_null_forall_isTransverseChord (c := c) (Q := Qs a l)
    ((P l).coord_mem_interior ha0V hl0.1) (by rw [(P l).param_coord _ ha0V]; exact hl0.2.1)
    (hQs ha l (by omega))
  have hz : X (l + 1 : ℕ) ∈ (P l).V ∩ (P (l + 1 : ℕ)).V ∩ F := by
    have := hXi (l + 1 : ℕ)
    push_cast at this ⊢
    simpa using this
  obtain ⟨y, hy, hyN, hy', p, hp⟩ := exists_vertex (P l) (P (l + 1 : ℕ)) hz
    (measure_union_null (measure_union_null hN₁ hN₂)
      (volume_line_eq_zero ((P l).coord (a l)) ((P l).coord (a 0) - (P l).coord (a l))))
  simp only [mem_union, not_or] at hyN
  obtain ⟨hyc, -, hT₁⟩ := hN₁' y hy hyN.1.1
  obtain ⟨-, -, hT₂⟩ := hN₂' y hy hyN.1.2
  set b := Function.update a (l + 1) ((P l).param y) with hb
  have hbe : ∀ i ≤ l, b i = a i := fun i hi => Function.update_of_ne (by omega) _ _
  have hbl : b (l + 1) = (P l).param y := Function.update_self ..
  have hbV : ∀ i < l + 2, Vtx i (b i) := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [hbe i (by omega)]; exact ha.1 i hi
    · rw [hbl]
      refine ⟨((P l).mem_interior_iff _ (interior_subset hy)).1 hy, hyc, p, hp.1, hp.2.1, hp.2.2.1,
        ?_⟩
      push_cast at hp ⊢
      simpa using hp.2.2.2
  have hPl : P ((l + 1 : ℕ) : ℤ) = P l := by push_cast; exact hlast
  have hT : ∀ i < l + 2, (P i).IsTransverseChord c ((P i).coord (b i))
      ((P i).coord (b ((i + 1) % (l + 2)))) (Qs a (min i l)) := by
    intro i hi
    rcases lt_trichotomy i l with hi' | rfl | hi'
    · rw [Nat.mod_eq_of_lt (by omega), min_eq_left hi'.le, hbe i hi'.le, hbe (i + 1) hi']
      exact ha.2.2 i (by omega)
    · rw [Nat.mod_eq_of_lt (by omega), min_self, hbe i le_rfl, hbl,
        (P i).coord_param y (interior_subset hy)]
      exact hT₁
    · obtain rfl : i = l + 1 := by omega
      rw [hPl, min_eq_right (by omega), Nat.mod_self, hbe 0 (by omega), hbl,
        (P l).coord_param y (interior_subset hy)]
      exact hT₂.symm
  -- the polygon
  let idx : ℤ → ℕ := fun k => (k % ((l + 2 : ℕ) : ℤ)).toNat
  have hidx : ∀ k, idx k < l + 2 ∧ ∃ q : ℤ, k = idx k + q * ((l + 2 : ℕ) : ℤ) := fun k => by
    have h1 := Int.emod_nonneg k (show ((l + 2 : ℕ) : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < ((l + 2 : ℕ) : ℤ) by omega)
    refine ⟨by simp only [idx]; omega, k / ((l + 2 : ℕ) : ℤ), ?_⟩
    simp only [idx, Int.toNat_of_nonneg h1]
    rw [mul_comm, Int.emod_add_mul_ediv]
  have hidx1 : ∀ k, idx (k + 1) = (idx k + 1) % (l + 2) := fun k => by
    obtain ⟨hk, q, hq⟩ := hidx k
    conv_lhs => rw [hq]
    simp only [idx]
    rw [show (idx k : ℤ) + q * ((l + 2 : ℕ) : ℤ) + 1 = ((idx k + 1 : ℕ) : ℤ) + q * ((l + 2 : ℕ) : ℤ)
      by push_cast; ring, Int.add_mul_emod_self_right, ← Int.natCast_mod, Int.toNat_natCast]
  have hPidx : ∀ k, P k = P (idx k) := fun k => by
    obtain ⟨-, q, hq⟩ := hidx k
    conv_lhs => rw [hq]
    exact (hP.int_mul q) _
  choose! pv hpv using fun i (hi : i < l + 2) => (hbV i hi).2.2
  obtain ⟨Y, hYsm, hYper, hYF, hYeq, H, hH, hHper, hHF, hH0, hH1⟩ := exists_polygon P
    (N := l + 2) hP (X := X) (hx.contDiff.continuous.comp (by fun_prop)) hXper
    (fun k v hv => hmem k v hv) (fun k => b (idx k)) (fun k => pv (idx k))
    (fun k => by simp only [idx, Int.add_emod_right, and_self]) fun k => by
      obtain ⟨hk, q, hq⟩ := hidx k
      obtain ⟨h1, h2, h3, h4⟩ := hpv (idx k) hk
      refine ⟨h1, h2.trans ?_, h3, fun r hr => ?_⟩
      · conv_rhs => rw [hq]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        exact (hXper.int_mul q _).symm
      · have e : P (k - 1) = P ((idx k : ℤ) - 1) := by
          conv_lhs => rw [hq, add_sub_right_comm]
          exact (hP.int_mul q) _
        rw [e, hPidx k]
        exact h4 r hr
  -- the chord at a time
  let A : ℕ → ℝ × ℝ := fun i => (P i).coord (b i)
  let B : ℕ → ℝ × ℝ := fun i => (P i).coord (b ((i + 1) % (l + 2)))
  have hY : ∀ u, Y u = (P (idx ⌊u⌋)).param
      (A (idx ⌊u⌋) + chordTime (Int.fract u) • (B (idx ⌊u⌋) - A (idx ⌊u⌋))) := fun u => by
    rw [hYeq u, hPidx ⌊u⌋, hidx1]
  have hAK : ∀ i < l + 2, A i ∈ interior (P i).K := fun i hi => hVint (hbV i hi)
  have hend : ∀ i < l + 2, b ((i + 1) % (l + 2)) ∈ (P i).V ∩ F := fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
      have := hVmem (hbV (i + 1) (by omega))
      push_cast at this
      rw [add_sub_cancel_right] at this
      exact ⟨this.1.1, this.2⟩
    · rw [Nat.mod_self, hbe 0 (by omega), hPl]; exact ha0V
  have hBK : ∀ i < l + 2, B i ∈ interior (P i).K := fun i hi =>
    (P i).coord_mem_interior (hend i hi) (hbV _ (Nat.mod_lt _ (by omega))).1
  have hσ : ∀ u, Y u ∈ c.carrier → chordTime (Int.fract u) ∈ Ioo (0 : ℝ) 1 := fun u hu => by
    have hi := (hidx ⌊u⌋).1
    rw [hY u] at hu
    refine ⟨(chordTime_mem _).1.lt_of_ne' fun e => ?_, (chordTime_mem _).2.lt_of_ne fun e => ?_⟩
    · rw [e, zero_smul, add_zero, (P _).param_coord _ ⟨(hVmem (hbV _ hi)).1.2,
        (hVmem (hbV _ hi)).2⟩] at hu
      exact (hbV _ hi).2.1 hu
    · rw [e, one_smul, add_sub_cancel, (P _).param_coord _ (hend _ hi)] at hu
      exact (hbV _ (Nat.mod_lt _ (by omega))).2.1 hu
  -- two times at one crossing
  have hinj : ∀ u w, Y u = Y w → Y w ∈ c.carrier → idx ⌊w⌋ ≤ idx ⌊u⌋ →
      idx ⌊u⌋ = idx ⌊w⌋ ∧ Int.fract u = Int.fract w := by
    intro u w e hw hle
    have hu : Y u ∈ c.carrier := by rw [e]; exact hw
    obtain ⟨hi, -⟩ := hidx ⌊u⌋
    obtain ⟨hj, -⟩ := hidx ⌊w⌋
    have hsu := hσ u hu
    have hsw := hσ w hw
    rw [hY u] at hu e
    rw [hY w] at e hw
    set i := idx ⌊u⌋
    set j := idx ⌊w⌋
    rcases hle.eq_or_lt with hij | hij
    · have e' := congrArg (P i).coord e
      rw [hij] at e'
      rw [(P i).coord_param _ (interior_subset
          (SurfacePiece.chord_mem_interior (hAK i hi) (hBK i hi) (chordTime_mem _))),
        (P i).coord_param _ (interior_subset
          (SurfacePiece.chord_mem_interior (hAK i hi) (hBK i hi) (chordTime_mem _))),
        add_right_inj] at e'
      have hne : B i - A i ≠ 0 := fun h0 => by
        have := (hT i hi _ (chordTime_mem (Int.fract u)) hu).2
        obtain ⟨k, t, ht⟩ : ∃ k t, c k t = (P i).param
            (A i + chordTime (Int.fract u) • (B i - A i)) := by
          simpa [Link.carrier] using hu
        refine this k t ht 0 ?_
        change fderiv ℝ (P i).param _ (B i - A i) = _
        rw [h0, map_zero, zero_smul]
      refine ⟨hij.symm, chordTime_injOn hsu (smul_left_injective ℝ hne ?_)⟩
      simpa using e'
    · exfalso
      by_cases hlast' : i = l + 1 ∧ j = l
      · obtain ⟨hi', hj'⟩ := hlast'
        have hlK := fun s hs => interior_subset (SurfacePiece.chord_mem_interior
          ((P l).coord_mem_interior halV hll.1) hy (s := s) hs)
        have hlK' := fun s hs => interior_subset (SurfacePiece.chord_mem_interior hy
          ((P l).coord_mem_interior ha0V hl0.1) (s := s) hs)
        simp only [A, B, hi', hj', hPl, Nat.mod_self, hbe 0 (by omega), hbl,
          Nat.mod_eq_of_lt (show l + 1 < l + 2 by omega), hbe l le_rfl,
          (P l).coord_param y (interior_subset hy)] at e
        have e' := congrArg (P l).coord e
        rw [(P l).coord_param _ (hlK' _ (chordTime_mem _)),
          (P l).coord_param _ (hlK _ (chordTime_mem _))] at e'
        exact hyN.2 (mem_line_of_chords_meet hsu.1.ne' hAB e'.symm)
      refine (hT i hi _ (chordTime_mem _) hu).1 (Or.inr ?_)
      have hjl : j < min i l := lt_min hij (by omega)
      refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hjl, chordTime (Int.fract w), ?_, ?_⟩
      · refine ⟨chordTime_mem _, ?_⟩
        simp only [pt, ← hbe j (by omega), ← hbe (j + 1) (by omega)]
        simpa only [A, B, Nat.mod_eq_of_lt (show j + 1 < l + 2 by omega)] using hw
      · simp only [pt, ← hbe j (by omega), ← hbe (j + 1) (by omega)]
        simpa only [A, B, Nat.mod_eq_of_lt (show j + 1 < l + 2 by omega)] using e.symm
  -- back to period `2π`
  set ν : ℝ := (l + 2 : ℕ) / (2 * Real.pi) with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ∀ t, (t + 2 * Real.pi) * ν = t * ν + (l + 2 : ℕ) := fun t => by
    rw [hν]; field_simp
  refine ⟨fun t => Y (t * ν), ⟨hYsm.comp (contDiff_id.mul contDiff_const),
      fun t => by simp only [hν1]; exact hYper _, fun t => hYF _⟩,
    ⟨fun z => H (z.1, z.2 * ν), hH.comp (by fun_prop),
      fun r t => by simp only [hν1]; exact hHper _ _, fun z => hHF _,
      fun t => by
        simp only [hH0, hXdef]
        rw [show 2 * Real.pi * (t * ν) / (l + 2 : ℕ) = t by rw [hν]; field_simp],
      fun t => hH1 _⟩,
    fun t => ?_, fun t ht => ?_, fun s t e ht => ?_, ?_⟩
  · have hi := (hidx ⌊t * ν⌋).1
    change Y (t * ν) ∉ L.carrier
    rw [hY]
    have hint := SurfacePiece.chord_mem_interior (hAK _ hi) (hBK _ hi)
      (chordTime_mem (Int.fract (t * ν)))
    exact ((P _).mem_interior_iff _ (interior_subset hint)).1 hint
  · have hs := hσ _ ht
    have hi := (hidx ⌊t * ν⌋).1
    obtain ⟨r, hr, hdσ⟩ := exists_hasDerivAt_chordTime hs
    set i := idx ⌊t * ν⌋ with hidef
    have hfr : Int.fract (t * ν) ≠ 0 := fun e0 => by
      rw [e0, chordTime_of_le (by norm_num)] at hs
      exact lt_irrefl _ hs.1
    have hloc : (fun t' => Y (t' * ν)) =ᶠ[𝓝 t] fun t' => (P i).param
        (A i + chordTime (t' * ν - ⌊t * ν⌋) • (B i - A i)) := by
      have hlt : (⌊t * ν⌋ : ℝ) < t * ν := by
        have := (Int.fract_nonneg (t * ν)).lt_of_ne' hfr
        rw [Int.fract] at this; linarith
      filter_upwards [(show Continuous fun t' : ℝ => t' * ν by fun_prop).continuousAt
        |>.preimage_mem_nhds
        (Ioo_mem_nhds hlt (Int.lt_floor_add_one (t * ν)))] with t' ht'
      have hfl : ⌊t' * ν⌋ = ⌊t * ν⌋ := Int.floor_eq_iff.2 ⟨ht'.1.le, ht'.2⟩
      rw [hY, Int.fract, hfl]
    have hline : HasDerivAt (fun t' => A i + chordTime (t' * ν - ⌊t * ν⌋) • (B i - A i))
        ((r * ν) • (B i - A i)) t := by
      have h1 : HasDerivAt (fun t' : ℝ => t' * ν - ⌊t * ν⌋) ν t := by
        simpa using ((hasDerivAt_id t).mul_const ν).sub_const (⌊t * ν⌋ : ℝ)
      exact ((hdσ.comp t h1).smul_const (B i - A i)).const_add (A i)
    have hint := SurfacePiece.chord_mem_interior (hAK i hi) (hBK i hi)
      (chordTime_mem (Int.fract (t * ν)))
    have hδ : HasDerivAt (fun t' => Y (t' * ν)) ((r * ν) •
        fderiv ℝ (P i).param (A i + chordTime (Int.fract (t * ν)) • (B i - A i))
          (B i - A i)) t := by
      rw [← map_smul]
      exact ((SurfacePiece.hasDerivAt_param (P := P i) hline (interior_subset hint))
        ).congr_of_eventuallyEq hloc
    have hpt : Y (t * ν) = (P i).param (A i + chordTime (Int.fract (t * ν)) • (B i - A i)) := hY _
    have hc' := hT i hi _ (chordTime_mem (Int.fract (t * ν))) (hpt ▸ ht)
    refine ⟨fun hq => hc'.1 (Or.inl (hpt ▸ hq)), ?_⟩
    rw [hδ.deriv]
    refine h.notMem_tangentConeAt_of_crossing (δ := fun t' => Y (t' * ν)) hδ
      (Eventually.of_forall fun _ => hYF _) ht
      fun j u hju κ e => hc'.2 j u (hju.trans hpt) ((r * ν)⁻¹ * κ) ?_
    rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ (mul_ne_zero hr hν0.ne'), one_smul]
  · obtain ⟨hij, hf⟩ : idx ⌊s * ν⌋ = idx ⌊t * ν⌋ ∧ Int.fract (s * ν) = Int.fract (t * ν) := by
      rcases le_total (idx ⌊t * ν⌋) (idx ⌊s * ν⌋) with hle | hle
      · exact hinj _ _ e ht hle
      · obtain ⟨h1, h2⟩ := hinj _ _ e.symm (by
          rw [show Y (s * ν) = Y (t * ν) from e]; exact ht) hle
        exact ⟨h1.symm, h2.symm⟩
    obtain ⟨-, q₁, hq₁⟩ := hidx ⌊s * ν⌋
    obtain ⟨-, q₂, hq₂⟩ := hidx ⌊t * ν⌋
    refine ⟨q₁ - q₂, ?_⟩
    have hd : s * ν - t * ν = ((q₁ - q₂ : ℤ) : ℝ) * (l + 2 : ℕ) := by
      have e1 : (⌊s * ν⌋ : ℝ) = (idx ⌊s * ν⌋ : ℝ) + q₁ * (l + 2 : ℕ) := by exact_mod_cast hq₁
      have e2 : (⌊t * ν⌋ : ℝ) = (idx ⌊t * ν⌋ : ℝ) + q₂ * (l + 2 : ℕ) := by exact_mod_cast hq₂
      rw [← Int.floor_add_fract (s * ν), ← Int.floor_add_fract (t * ν), hf, e1, e2, hij]
      push_cast
      ring
    rw [hν] at hd
    field_simp at hd
    linarith
  · -- one time for each crossing of each chord
    let T : ℕ → Set ℝ := fun i =>
      {s ∈ Icc (0 : ℝ) 1 | (P i).param (A i + s • (B i - A i)) ∈ c.carrier}
    refine Set.Finite.of_finite_image (f := fun t => (⌊t * ν⌋, chordTime (Int.fract (t * ν)))) ?_ ?_
    · refine ((finite_Icc (0 : ℤ) (l + 2 : ℕ)).prod ((Finset.range (l + 2)).finite_toSet.biUnion
        fun i hi => h.finite_chord_crossings (P i) (hAK i (Finset.mem_range.1 hi))
          (hBK i (Finset.mem_range.1 hi)) (hT i (Finset.mem_range.1 hi)))).subset ?_
      rintro _ ⟨t, ⟨htI, ht⟩, rfl⟩
      have ht2 : t * ν ≤ (l + 2 : ℕ) :=
        le_trans (mul_le_mul_of_nonneg_right htI.2 hν0.le) (by rw [hν]; field_simp; exact le_rfl)
      refine ⟨⟨Int.floor_nonneg.2 (mul_nonneg htI.1 hν0.le), Int.floor_le_iff.2 ?_⟩,
        mem_iUnion₂.2 ⟨idx ⌊t * ν⌋, Finset.mem_range.2 (hidx _).1, chordTime_mem _, ?_⟩⟩
      · push_cast; push_cast at ht2; linarith
      · change Y (t * ν) ∈ c.carrier at ht
        rw [hY] at ht
        exact ht
    · rintro t ⟨-, ht⟩ t' ⟨-, ht'⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have := chordTime_injOn (hσ _ ht) e2
      refine mul_right_cancel₀ hν0.ne' ?_
      rw [← Int.floor_add_fract (t * ν), ← Int.floor_add_fract (t' * ν), e1, this]

end Knot.GordonLitherland
