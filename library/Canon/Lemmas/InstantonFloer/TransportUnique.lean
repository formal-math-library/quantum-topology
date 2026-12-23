/-
Framings of a linear map: the sign of transport along a family of maps is determined by the family
and by the two framings at its ends.
-/
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
# Transport of orientations is well defined

Along a family of maps `D t`, `0 ≤ t ≤ 1`, that are linear on a subspace, two chains of framings
that carry `f0` to `f1` give the same sign: on each interval where a framing of the first chain
and one of the second are both defined their relative sign is constant, since the determinant
that gives it is continuous and does not vanish, and at the points of subdivision the relative
signs multiply.  So `SingularInstanton.TransportSign` compares the orientations that `f0` and `f1`
give to the determinant lines of `D 0` and `D 1` along the line bundle of the family.

## Main results

* `SingularInstanton.relSign_eq_of_continuousOn`: the relative sign is constant on an interval.
* `SingularInstanton.TransportSign.unique`: the transported sign is unique.
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : ℝ → U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- A relative sign that is not zero compares two framings of one index. -/
theorem isFraming_of_relSign_ne_zero {D : U → T} {S : Set U} {R : Set T} {f g : Border U T}
    (h : relSign D S R Q0 f g ≠ 0) :
    f.IsFraming D S R Q0 ∧ g.IsFraming D S R Q0 ∧ f.n + g.m = g.n + f.m := by
  by_contra hc
  exact h (by rw [relSign, if_neg hc])

/-- The relative sign of two framings is constant on an interval on which both are framings and
the solutions of the second depend continuously on the parameter. -/
theorem relSign_eq_of_continuousOn {a b : ℝ} {f g : Border U T}
    (hD : ∀ t ∈ Set.Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
    (hf : ∀ t ∈ Set.Icc a b, f.IsFraming (D t) U0 T0 Q0)
    (hg : ∀ t ∈ Set.Icc a b, g.IsFraming (D t) U0 T0 Q0) (hidx : f.n + g.m = g.n + f.m)
    (hc : ∀ w ∈ T0, ∀ y : Fin g.n → ℝ,
      ContinuousOn (fun t => (Border.solve (D t) U0 g.ψ g.Q g.M (w, y)).2) (Set.Icc a b) ∧
        ∀ q ∈ Q0,
          ContinuousOn (fun t => q (Border.solve (D t) U0 g.ψ g.Q g.M (w, y)).1) (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    relSign (D s) (U0 : Set U) T0 Q0 f g = relSign (D t) (U0 : Set U) T0 Q0 f g := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = g.m + f.m := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = g.n + f.m := ⟨_, rfl⟩
  have a1 : μ = f.m + g.m := by omega
  have a2 : ν = f.n + g.m := by omega
  have hdet : ContinuousOn (fun r => (Border.compMatrix (D r) (U0 : Set U) (f.padψ μ) (g.padψ μ)
      (f.padQ ν) (g.padQ ν) (f.padM μ ν) (g.padM μ ν)).det) (Set.Icc a b) := by
    refine Continuous.comp_continuousOn (continuous_id.matrix_det) ?_
    subst hμ hν
    have hsolve : ∀ r ∈ Set.Icc a b, ∀ (w : T), w ∈ T0 → ∀ y : Fin (g.n + f.m) → ℝ,
        Border.solve (D r) (U0 : Set U) (g.padψ (g.m + f.m)) (g.padQ (g.n + f.m))
            (g.padM (g.m + f.m) (g.n + f.m)) (w, y) =
          ((Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M (w, fun i => y (Fin.castAdd f.m i))).1,
            Fin.append
              (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M (w, fun i => y (Fin.castAdd f.m i))).2
              fun i => y (Fin.natAdd g.n i)) := by
      intro r hr w hw y
      obtain ⟨hu, hx⟩ := Border.solve_spec
        ((hg r hr).2.2.2.2 w hw fun i => y (Fin.castAdd f.m i)).exists
      refine Border.solve_eq ((hg r hr).existsUnique_pad f.m hw y) ⟨hu, ?_⟩
      rw [Border.extend_pad]
      refine Prod.ext ?_ ?_
      · simpa [Border.extend] using congrArg Prod.fst hx
      · simp only [Fin.append_left, Fin.append_right]
        rw [show (g.Q _ + g.M.mulVec _) = fun i => y (Fin.castAdd f.m i) from congrArg Prod.snd hx]
        exact Fin.append_castAdd_natAdd (f := y)
    refine continuousOn_pi.2 fun l => continuousOn_pi.2 fun k => ?_
    obtain ⟨⟨w, y⟩, hw, hk⟩ : ∃ p : T × (Fin (g.n + f.m) → ℝ), p.1 ∈ T0 ∧
        Sum.elim (fun j => (f.padψ (g.m + f.m) j - g.padψ (g.m + f.m) j,
            (0 : Fin (g.n + f.m) → ℝ))) (fun i => ((0 : T), Pi.single i (1 : ℝ))) k = p := by
      refine ⟨_, ?_, rfl⟩
      rcases k with j | i
      · exact T0.sub_mem ((hf s hs).padψ_mem T0.zero_mem _ j)
          ((hg s hs).padψ_mem T0.zero_mem _ j)
      · exact T0.zero_mem
    have hw' : w ∈ T0 := hw
    obtain ⟨hp, hq⟩ := hc w hw' fun i => y (Fin.castAdd f.m i)
    have hp' : ContinuousOn (fun r => Fin.append
        (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M (w, fun i => y (Fin.castAdd f.m i))).2
        fun i => y (Fin.natAdd g.n i)) (Set.Icc a b) := by
      refine continuousOn_pi.2 fun j => ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using continuousOn_pi.1 hp j
      · simpa using continuousOn_const
    have hQ : ∀ (c : Border U T), (∀ i, (fun u => c.Q u i) ∈ Q0) → ∀ i : Fin (g.n + f.m),
        ContinuousOn (fun r => c.padQ (g.n + f.m) (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M
          (w, fun i => y (Fin.castAdd f.m i))).1 i) (Set.Icc a b) := fun c hc' i => by
      simp only [Border.padQ]
      by_cases h : (i : ℕ) < c.n
      · simpa [h] using hq _ (hc' ⟨i, h⟩)
      · simpa [h] using continuousOn_const
    refine ContinuousOn.congr (f := fun r =>
      (1 : Matrix (Fin (g.m + f.m) ⊕ Fin (g.n + f.m)) (Fin (g.m + f.m) ⊕ Fin (g.n + f.m)) ℝ) l k +
        Sum.elim (Fin.append
            (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M (w, fun i => y (Fin.castAdd f.m i))).2
            fun i => y (Fin.natAdd g.n i))
          (f.padQ (g.n + f.m) (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M
              (w, fun i => y (Fin.castAdd f.m i))).1 -
            g.padQ (g.n + f.m) (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M
              (w, fun i => y (Fin.castAdd f.m i))).1 +
            (f.padM (g.m + f.m) (g.n + f.m) - g.padM (g.m + f.m) (g.n + f.m)).mulVec (Fin.append
              (Border.solve (D r) (U0 : Set U) g.ψ g.Q g.M
                (w, fun i => y (Fin.castAdd f.m i))).2
              fun i => y (Fin.natAdd g.n i))) l) ?_ fun r hr => ?_
    · refine continuousOn_const.add ?_
      rcases l with j | i
      · exact continuousOn_pi.1 hp' j
      · refine ((hQ f (hf s hs).2.1 i).sub (hQ g (hg s hs).2.1 i)).add ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (continuousOn_pi.1 hp' j)
    · simp [Border.compMatrix, hk, hsolve r hr w hw' y]
  have hne : ∀ r ∈ Set.Icc a b, (Border.compMatrix (D r) (U0 : Set U) (f.padψ μ) (g.padψ μ)
      (f.padQ ν) (g.padQ ν) (f.padM μ ν) (g.padM μ ν)).det ≠ 0 := fun r hr =>
    Border.IsUniquelySolvable.det_compMatrix_ne_zero (hD r hr)
      ((hf r hr).isUniquelySolvable_pad g.m a1 a2) ((hg r hr).isUniquelySolvable_pad f.m hμ hν)
  rw [relSign_eq (hD s hs) (hf s hs) (hg s hs) a1 a2 hμ hν,
    relSign_eq (hD t ht) (hf t ht) (hg t ht) a1 a2 hμ hν]
  congr 1
  rcases lt_or_gt_of_ne (hne s hs) with h1 | h1 <;> rcases lt_or_gt_of_ne (hne t ht) with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · obtain ⟨r, hr, hr0⟩ := (isPreconnected_Icc.intermediate_value hs ht hdet) ⟨h1.le, h2.le⟩
    exact absurd hr0 (hne r hr)
  · obtain ⟨r, hr, hr0⟩ := (isPreconnected_Icc.intermediate_value ht hs hdet) ⟨h2.le, h1.le⟩
    exact absurd hr0 (hne r hr)
  · rw [sign_pos h1, sign_pos h2]

/-- The induction that multiplies a value by one factor at each step gives, at the last place, the
value times the product of the factors. -/
private theorem induction_mul_last {n : ℕ} (a : ℤ) (c : Fin n → ℤ) :
    Fin.induction (motive := fun _ => ℤ) a (fun k x => x * c k) (Fin.last n) = a * ∏ i, c i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h : ∀ i : Fin (n + 1),
        Fin.induction (motive := fun _ => ℤ) a (fun k x => x * c k) i.castSucc =
          Fin.induction (motive := fun _ => ℤ) a (fun k x => x * c k.castSucc) i := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ k hk => rw [← Fin.succ_castSucc, Fin.induction_succ, Fin.induction_succ, hk]
    rw [Fin.prod_univ_castSucc, ← mul_assoc, ← ih a fun i : Fin n => c i.castSucc, ← Fin.succ_last,
      Fin.induction_succ, h]

/-- The sign by which two framings differ after transport along a family of maps that are linear
on a subspace is determined by the family and the two framings, when it is not zero. -/
theorem TransportSign.unique (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    {f0 f1 : Border U T} {s s' : ℤ} (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (h' : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s') (hs : s ≠ 0) (hs' : s' ≠ 0) : s = s' := by
  obtain ⟨-, N, r, g, hr0, hr1, hmono, hfr, -, rfl⟩ := h
  obtain ⟨-, N', r', g', hr0', hr1', hmono', hfr', hc', rfl⟩ := h'
  rw [mul_ne_zero_iff, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hs hs'
  obtain ⟨hA, hA2, hA3⟩ := isFraming_of_relSign_ne_zero hs.1.1
  obtain ⟨hB, hB2, hB3⟩ := isFraming_of_relSign_ne_zero hs'.1.1
  have hsub : ∀ {N : ℕ} {r : Fin (N + 2) → ℝ}, StrictMono r → r 0 = 0 →
      r (Fin.last (N + 1)) = 1 → ∀ i, r i ∈ Set.Icc (0 : ℝ) 1 := fun hm h0 h1 i =>
    ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩
  -- the accumulated signs of the two chains
  have hidx : ∀ i : Fin (N + 1), (g i).n + f0.m = f0.n + (g i).m := fun i => by
    induction i using Fin.induction with
    | zero => omega
    | succ k ih =>
      have := (isFraming_of_relSign_ne_zero (hs.1.2 k (Finset.mem_univ k))).2.2
      omega
  have hidx' : ∀ i : Fin (N' + 1), (g' i).n + f0.m = f0.n + (g' i).m := fun i => by
    induction i using Fin.induction with
    | zero => omega
    | succ k ih =>
      have := (isFraming_of_relSign_ne_zero (hs'.1.2 k (Finset.mem_univ k))).2.2
      omega
  let S : ∀ i : Fin (N + 1), ℤ := Fin.induction (motive := fun _ => ℤ)
    (relSign (D 0) (U0 : Set U) T0 Q0 f0 (g 0))
    fun k x => x * relSign (D (r k.succ.castSucc)) (U0 : Set U) T0 Q0 (g k.castSucc) (g k.succ)
  let S' : ∀ i : Fin (N' + 1), ℤ := Fin.induction (motive := fun _ => ℤ)
    (relSign (D 0) (U0 : Set U) T0 Q0 f0 (g' 0))
    fun k x => x * relSign (D (r' k.succ.castSucc)) (U0 : Set U) T0 Q0 (g' k.castSucc) (g' k.succ)
  have claim : ∀ (n : ℕ) (i : Fin (N + 1)) (j : Fin (N' + 1)), (i : ℕ) + (j : ℕ) = n →
      ∀ t ∈ Set.Icc (r i.castSucc) (r i.succ), t ∈ Set.Icc (r' j.castSucc) (r' j.succ) →
        S i * relSign (D t) (U0 : Set U) T0 Q0 (g i) (g' j) = S' j := by
    intro n
    induction n with
    | zero =>
      intro i j hij t ht ht'
      obtain rfl : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      have h0 : (0 : ℝ) ∈ Set.Icc (max (r (Fin.castSucc 0)) (r' (Fin.castSucc 0)))
          (min (r (Fin.succ 0)) (r' (Fin.succ 0))) := by
        simp only [Fin.castSucc_zero, hr0, hr0', max_self, Set.mem_Icc, le_refl, true_and,
          le_min_iff]
        exact ⟨(hsub hmono hr0 hr1 _).1, (hsub hmono' hr0' hr1' _).1⟩
      have hin : ∀ x ∈ Set.Icc (max (r (Fin.castSucc 0)) (r' (Fin.castSucc 0)))
          (min (r (Fin.succ 0)) (r' (Fin.succ 0))), x ∈ Set.Icc (r (Fin.castSucc 0))
            (r (Fin.succ 0)) ∧ x ∈ Set.Icc (r' (Fin.castSucc 0)) (r' (Fin.succ 0)) := fun x hx =>
        ⟨⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩,
          ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩⟩
      rw [relSign_eq_of_continuousOn (t := 0)
        (fun x hx => hD x ⟨(hsub hmono hr0 hr1 _).1.trans (hin x hx).1.1,
          (hin x hx).1.2.trans (hsub hmono hr0 hr1 _).2⟩)
        (fun x hx => hfr 0 x (hin x hx).1) (fun x hx => hfr' 0 x (hin x hx).2)
        (by have := hidx 0; have := hidx' 0; omega)
        (fun w hw y => ⟨(hc' 0 w hw y).1.mono fun x hx => (hin x hx).2,
          fun q hq => ((hc' 0 w hw y).2 q hq).mono fun x hx => (hin x hx).2⟩)
        ⟨max_le ht.1 ht'.1, le_min ht.2 ht'.2⟩ h0]
      exact relSign_mul (hD 0 ⟨le_rfl, zero_le_one⟩) hA hA2 hB2 hA3
        (by have := hidx 0; have := hidx' 0; omega)
    | succ n ih =>
      intro i j hij t ht ht'
      have hin : ∀ x ∈ Set.Icc (max (r i.castSucc) (r' j.castSucc))
          (min (r i.succ) (r' j.succ)), x ∈ Set.Icc (r i.castSucc) (r i.succ) ∧
            x ∈ Set.Icc (r' j.castSucc) (r' j.succ) := fun x hx =>
        ⟨⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩,
          ⟨(le_max_right _ _).trans hx.1, hx.2.trans (min_le_right _ _)⟩⟩
      have hi := hidx i
      have hj := hidx' j
      have hlo : max (r i.castSucc) (r' j.castSucc) ≤ min (r i.succ) (r' j.succ) :=
        (max_le ht.1 ht'.1).trans (le_min ht.2 ht'.2)
      rw [relSign_eq_of_continuousOn (t := max (r i.castSucc) (r' j.castSucc))
        (fun x hx => hD x ⟨(hsub hmono hr0 hr1 _).1.trans (hin x hx).1.1,
          (hin x hx).1.2.trans (hsub hmono hr0 hr1 _).2⟩)
        (fun x hx => hfr i x (hin x hx).1) (fun x hx => hfr' j x (hin x hx).2) (by omega)
        (fun w hw y => ⟨(hc' j w hw y).1.mono fun x hx => (hin x hx).2,
          fun q hq => ((hc' j w hw y).2 q hq).mono fun x hx => (hin x hx).2⟩)
        ⟨max_le ht.1 ht'.1, le_min ht.2 ht'.2⟩ ⟨le_rfl, hlo⟩]
      have hlin : IsLinearMap ℝ fun u : U0 => D (max (r i.castSucc) (r' j.castSucc)) u :=
        hD _ ⟨(hsub hmono hr0 hr1 _).1.trans (le_max_left _ _),
          max_le (hsub hmono hr0 hr1 _).2 (hsub hmono' hr0' hr1' _).2⟩
      have hgi := hfr i _ (hin _ ⟨le_rfl, hlo⟩).1
      have hgj := hfr' j _ (hin _ ⟨le_rfl, hlo⟩).2
      rcases le_total (r' j.castSucc) (r i.castSucc) with hle | hle
      · induction i using Fin.cases with
        | zero =>
          -- then the subdivision of the second chain starts at zero too
          have : r' j.castSucc = r' 0 :=
            le_antisymm (hle.trans_eq (by simp [hr0, hr0']))
              (hmono'.monotone (Fin.zero_le _))
          have := hmono'.injective this
          rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero] at this
          rw [Fin.val_zero] at hij
          omega
        | succ k =>
          rw [max_eq_left hle] at hlin hgi hgj ⊢
          have hk : r k.succ.castSucc = r k.castSucc.succ := rfl
          have hprev := ih k.castSucc j (by simp at hij ⊢; omega) (r k.succ.castSucc)
            ⟨(hmono.monotone (by simp [Fin.le_def])), le_of_eq hk⟩
            ⟨hle, ht.1.trans ht'.2⟩
          have hgk := hfr k.castSucc (r k.succ.castSucc)
            ⟨(hmono.monotone (by simp [Fin.le_def])), le_of_eq hk⟩
          have hik := hidx k.castSucc
          have := relSign_mul hlin hgk hgi hgj (by omega) (by omega)
          rw [← this, ← mul_assoc] at hprev
          exact hprev
      · induction j using Fin.cases with
        | zero =>
          have : r i.castSucc = r 0 :=
            le_antisymm (hle.trans_eq (by simp [hr0, hr0']))
              (hmono.monotone (Fin.zero_le _))
          have := hmono.injective this
          rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero] at this
          rw [Fin.val_zero] at hij
          omega
        | succ k =>
          rw [max_eq_right hle] at hlin hgi hgj ⊢
          have hk : r' k.succ.castSucc = r' k.castSucc.succ := rfl
          have hprev := ih i k.castSucc (by simp at hij ⊢; omega) (r' k.succ.castSucc)
            ⟨hle, ht'.1.trans ht.2⟩
            ⟨(hmono'.monotone (by simp [Fin.le_def])), le_of_eq hk⟩
          have hgk := hfr' k.castSucc (r' k.succ.castSucc)
            ⟨(hmono'.monotone (by simp [Fin.le_def])), le_of_eq hk⟩
          have hjk := hidx' k.castSucc
          rw [← relSign_mul hlin hgi hgk hgj (by omega) (by omega), ← mul_assoc, hprev]
          rfl
  have hlast := claim _ (Fin.last N) (Fin.last N') rfl 1
    ⟨(hsub hmono hr0 hr1 _).2, by rw [Fin.succ_last, hr1]⟩
    ⟨(hsub hmono' hr0' hr1' _).2, by rw [Fin.succ_last, hr1']⟩
  have hprod : S (Fin.last N) = relSign (D 0) (U0 : Set U) T0 Q0 f0 (g 0) *
      ∏ i : Fin N, relSign (D (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (g i.castSucc) (g i.succ) :=
    induction_mul_last _ _
  have hprod' : S' (Fin.last N') = relSign (D 0) (U0 : Set U) T0 Q0 f0 (g' 0) *
      ∏ i : Fin N', relSign (D (r' i.succ.castSucc)) (U0 : Set U) T0 Q0 (g' i.castSucc)
        (g' i.succ) :=
    induction_mul_last _ _
  obtain ⟨-, hF, hF3⟩ := isFraming_of_relSign_ne_zero hs.2
  obtain ⟨hG, -, -⟩ := isFraming_of_relSign_ne_zero hs'.2
  have h1 : (1 : ℝ) ∈ Set.Icc (r (Fin.last N).castSucc) (r (Fin.last N).succ) :=
    ⟨(hsub hmono hr0 hr1 _).2, by rw [Fin.succ_last, hr1]⟩
  have hi := hidx (Fin.last N)
  have hj := hidx' (Fin.last N')
  rw [← hprod, ← hprod', ← hlast, mul_assoc, relSign_mul (hD 1 ⟨zero_le_one, le_rfl⟩)
    (hfr _ 1 h1) hG hF (by omega) (by omega)]

/-- The relative sign of two framings of one index is symmetric. -/
theorem relSign_comm {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T} :
    relSign D (U0 : Set U) T0 Q0 f g = relSign D (U0 : Set U) T0 Q0 g f := by
  by_cases h : f.IsFraming D U0 T0 Q0 ∧ g.IsFraming D U0 T0 Q0 ∧ f.n + g.m = g.n + f.m
  · obtain ⟨hf, hg, hi⟩ := h
    have h1 := relSign_mul hD hf hg hf hi hi.symm
    rw [relSign_self hf U0.zero_mem T0.zero_mem hD.map_zero] at h1
    exact Int.eq_of_mul_eq_one h1
  · rw [relSign, if_neg h, relSign, if_neg fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]

/-- Reversing an equation of the framing at the end of a family reverses the transported sign. -/
theorem TransportSign.negRow_right (hD : IsLinearMap ℝ fun u : U0 => D 1 u)
    (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0) {f0 f1 : Border U T} {s : ℤ}
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) (i : Fin f1.n) :
    TransportSign D (U0 : Set U) T0 Q0 f0 (f1.negRow i) (-s) := by
  obtain ⟨hl, N, r, g, h0, h1, hm, hf, hc, rfl⟩ := h
  refine ⟨hl, N, r, g, h0, h1, hm, hf, hc, ?_⟩
  rw [relSign_comm (g := f1.negRow i) hD, relSign_negRow_left hQ T0.zero_mem
    (fun w hw w' hw' => T0.sub_mem hw hw') i, relSign_comm (f := f1) hD]
  ring

end SingularInstanton
