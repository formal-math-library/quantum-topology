/-
Discs with conditions break at most once if their degree falls by one more than the conditions ask.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Compactness

/-!
# Breaking of discs with conditions

A sequence of discs with conditions on a bounded part of the strip converges to a chain of discs.
The conditions hold in the limit for the member of the chain that does not move off, so this member
lowers the degree by a given number.  The other members lower it, too.  So if the degree falls by
one more than this number, then the sequence converges or breaks into two discs, of which one has
the conditions and the other one moves off.

## Main definitions

* `SeidelSmith.TendstoOnParts e u v`: convergence on bounded parts of the strip.
* `SeidelSmith.HasChains Tα Tβ J e x z S`: compactness up to breaking.

## Main results

* `SeidelSmith.HasChains.exists_marked_chain`: the chain with the conditions.
* `SeidelSmith.HasChains.exists_tendsto`: compactness of the isolated discs.
* `SeidelSmith.HasChains.exists_tendsto_or_isSplicedAt`: **breaking**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {X W : Type*} [TopologicalSpace X] [MetricSpace W]

/-- The discs `u n` tend to the disc `v` uniformly on bounded parts of the strip, read through the
map `e`. -/
def TendstoOnParts (e : X → W) (u : ℕ → C(closedBall (0 : ℂ) 1, X))
    (v : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ R : ℝ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ b ∈ stripBox (-R) R,
    dist (e (stripForm (u n) b)) (e (stripForm v b)) < ε

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Every sequence of discs of `S` has a subsequence that converges to a chain of discs from `x` to
`z` that are not constant. -/
def HasChains (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (e : X → W) (x z : X)
    (S : Set C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∀ u : ℕ → C(closedBall (0 : ℂ) 1, X), (∀ n, u n ∈ S) → ∃ j : ℕ → ℕ, StrictMono j ∧
    ∃ (l : ℕ) (q : Fin (l + 1) → X) (v : Fin l → C(closedBall (0 : ℂ) 1, X)) (t : ℕ → Fin l → ℝ),
      q 0 = x ∧ q (Fin.last l) = z ∧
      (∀ i, IsDiscBetween Tα Tβ J (q i.castSucc) (q i.succ) (v i) ∧ ∃ b b', v i b ≠ v i b') ∧
      IsChainLimit (fun n b => e (stripForm (u (j n)) b)) l (e ∘ q)
        (fun i b => e (stripForm (v i) b)) t

variable {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ} {e : X → W}
  {x z : X} {m : ℤ} {S P Q : Set C(closedBall (0 : ℂ) 1, X)}

namespace HasChains

variable (h : HasChains Tα Tβ J e x z S) (hJ : IsTamedPath Tα Tβ J) (hx : x ∈ Tα ∩ Tβ) (hm : 0 < m)
  (hP : ∀ (u : ℕ → C(closedBall (0 : ℂ) 1, X)) y y' v, (∀ n, u n ∈ S) →
    IsDiscBetween Tα Tβ J y y' v → TendstoOnParts e u v → v ∈ P)
  (hPdeg : ∀ y y' v, IsDiscBetween Tα Tβ J y y' v → v ∈ P → deg y' + m ≤ deg y)
  (hQ : ∀ (u : ℕ → C(closedBall (0 : ℂ) 1, X)) (t : ℕ → ℝ) y y' v, (∀ n, u n ∈ S) →
    Tendsto (fun n => |t n|) atTop atTop → IsDiscBetween Tα Tβ J y y' v →
      TendstoOnParts e (fun n => translate (t n) (u n)) v → v ∈ Q)
  (hQdeg : ∀ y y' v, IsDiscBetween Tα Tβ J y y' v → v ∈ Q → (∃ b b', v b ≠ v b') → deg y' < deg y)
include h hJ hx hm hP hPdeg hQ hQdeg

/-- **The chain with the conditions.** -/
theorem exists_marked_chain (he : Continuous e) {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    (hu : ∀ n, u n ∈ S) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (l : ℕ) (q : Fin (l + 1) → X)
      (v : Fin l → C(closedBall (0 : ℂ) 1, X)) (t : ℕ → Fin l → ℝ) (k : Fin l),
      q 0 = x ∧ q (Fin.last l) = z ∧ l + m ≤ deg x - deg z + 1 ∧
      (∀ i, IsDiscBetween Tα Tβ J (q i.castSucc) (q i.succ) (v i)) ∧ v k ∈ P ∧
      (∀ i, i ≠ k → v i ∈ Q ∧ ∃ b b', v i b ≠ v i b') ∧ (∀ n, t n k = 0) ∧
      IsChainLimit (fun n b => e (stripForm (u (j n)) b)) l (e ∘ q)
        (fun i b => e (stripForm (v i) b)) t := by
  obtain ⟨j, hj, l, q, v, t, rfl, rfl, hv, hlim⟩ := h u hu
  have hq : ∀ i, q i ∈ Tα ∩ Tβ := fun i => by
    induction i using Fin.cases with
    | zero => exact hx
    | succ i => exact (hv i).1.right_mem
  obtain ⟨ψ, hψ, ⟨k, a, ha⟩ | ⟨i, hi⟩⟩ := hlim.exists_subseq_dist_lt
  · -- the member at time zero
    have hcont : ContinuousOn (fun b => e (stripForm (v k) b)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      he.comp_continuousOn (StripDisc.continuousOn_stripForm _)
    have hbox (R : ℝ) (ε : ℝ) (hε : ε > 0) : ∀ᶠ n in atTop, ∀ b ∈ stripBox (-R) R,
        dist (e (stripForm (u (j (ψ n))) (b.1, b.2 + 0)))
          (e (stripForm (translate (-a) (v k)) b)) < ε := by
      filter_upwards [(hlim.comp_strictMono hψ).eventually_dist_lt k ha hcont R hε] with n hn b hb
      rw [Continuation.stripForm_translate _ _ ⟨hb.1, mem_univ _⟩, ← sub_eq_add_neg, add_zero]
      exact hn b hb
    set v' := Function.update v k (translate (-a) (v k)) with hv'
    have hvk : v' k = translate (-a) (v k) := Function.update_self _ _ _
    have hvi : ∀ i, i ≠ k → v' i = v i := fun i hi => Function.update_of_ne hi _ _
    have hdisc : ∀ i, IsDiscBetween Tα Tβ J (q i.castSucc) (q i.succ) (v' i) := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · exact hvk ▸ (hv i).1.translate hJ.1 _
      · exact hvi i hi ▸ (hv i).1
    have hlim' := ((hlim.comp_strictMono hψ).retime k (c' := fun _ => 0) (by simpa using ha) hbox
      hcont).2.congr (v' := fun i b => e (stripForm (v' i) b)) fun i b _ => by
        rcases eq_or_ne i k with rfl | hi
        · simp only [hvk, Function.update_self]
        · simp only [hvi i hi, Function.update_of_ne hi]
    have hkP : v' k ∈ P := hP (fun n => u (j (ψ n))) _ _ _ (fun n => hu _) (hdisc k)
      fun R ε hε => (hbox R ε hε).mono fun n hn b hb => by
        rw [hvk]
        simpa using hn b hb
    have hQi : ∀ i, i ≠ k → v' i ∈ Q ∧ ∃ b b', v' i b ≠ v' i b' := fun i hi => by
      rw [hvi i hi]
      refine ⟨hQ (fun n => u (j (ψ n))) (fun n => t (ψ n) i) _ _ _ (fun n => hu _) ?_ (hv i).1
        fun R ε hε => ((hlim.comp_strictMono hψ).tendsto i R ε hε).mono fun n hn b hb => ?_,
        (hv i).2⟩
      · rcases lt_or_gt_of_ne hi with hi | hi
        · exact tendsto_abs_atBot_atTop.comp ((ha.add_atBot (tendsto_neg_atTop_atBot.comp
            ((hlim.gap i k hi).comp hψ.tendsto_atTop))).congr fun n => by simp)
        · exact tendsto_abs_atTop_atTop.comp ((ha.add_atTop ((hlim.gap k i hi).comp
            hψ.tendsto_atTop)).congr fun n => by simp)
      · rw [Continuation.stripForm_translate _ _ ⟨hb.1, mem_univ _⟩]
        exact hn b hb
    have hlt : ∀ i : Fin l, deg (q i.succ) < deg (q i.castSucc) := fun i => by
      rcases eq_or_ne i k with rfl | hi
      · have := hPdeg _ _ _ (hdisc i) hkP
        omega
      · exact hQdeg _ _ _ (hdisc i) (hQi i hi).1 (hQi i hi).2
    refine ⟨j ∘ ψ, hj.comp hψ, l, q, v', _, k, rfl, rfl, ?_, hdisc, hkP, hQi,
      fun n => Function.update_self _ _ _, hlim'⟩
    have h1 := natCast_le_sub_of_forall_lt
      (f := fun i => deg (q i) + if k.castSucc < i then m - 1 else 0) fun i => by
        have h1 := hlt i
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        rcases eq_or_ne i k with rfl | hi
        · have := hPdeg _ _ _ (hdisc i) hkP
          simp
          omega
        · have h2 : (k : ℕ) ≠ i := fun h => hi (Fin.ext h.symm)
          split_ifs <;> omega
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_zero, Fin.val_last, k.isLt, if_true,
      Nat.not_lt_zero, if_false] at h1
    omega
  · -- a constant disc does not satisfy the conditions
    have hconst : IsDiscBetween Tα Tβ J (q i) (q i) (ContinuousMap.const _ (q i)) :=
      ⟨hq i, hq i, ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => (hq i).1, fun _ _ _ => (hq i).2⟩,
        PlaneModel.isHolomorphicDisk_constDisk _ _⟩
    have h1 := hPdeg _ _ _ hconst (hP (fun n => u (j (ψ n))) _ _ _ (fun n => hu _) hconst
      fun R ε hε => (hi R ε hε).mono fun n hn b hb => by
        have h1 : stripForm (ContinuousMap.const _ (q i)) b = q i :=
          (GLUB.apply_stripPointIn _ ⟨b.1, hb.1⟩ b.2).symm
        rw [h1]
        exact hn b hb)
    omega

/-- A sequence of discs with conditions whose degree falls by as much as the conditions ask has a
subsequence that converges to a disc with the conditions. -/
theorem exists_tendsto (he : Topology.IsInducing e) (hxz : deg x - deg z = m)
    {u : ℕ → C(closedBall (0 : ℂ) 1, X)} (hu : ∀ n, u n ∈ S) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∃ v ∈ P, IsDiscBetween Tα Tβ J x z v ∧ Tendsto (u ∘ k) atTop (𝓝 v) := by
  obtain ⟨j, hj, l, q, v, t, k, rfl, rfl, hl, hv, hk, -, ht, hlim⟩ :=
    h.exists_marked_chain hJ hx hm hP hPdeg hQ hQdeg he.continuous hu
  match l, k with
  | 1, 0 =>
    have hlim' := hlim.tendsto_translate he
    simp only [ht, FarFloer.Signs.translate_zero_eq] at hlim'
    exact ⟨j, hj, v 0, hk, hv 0, hlim'⟩
  | l + 2, k => omega

/-- **Breaking.**  A sequence of discs with conditions whose degree falls by one more than the
conditions ask has a subsequence that converges to a disc with the conditions, or to such a disc and
another one that moves off. -/
theorem exists_tendsto_or_isSplicedAt (he : Topology.IsEmbedding e)
    (hT : IsStraightPair (d := d) Tα Tβ) (hz : z ∈ Tα ∩ Tβ) (hxz : deg x - deg z = m + 1)
    {χ : WhitneyClass Tα Tβ x z} (hS : S ⊆ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ) (w : ℕ → S) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      ((∃ v ∈ P ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z χ,
        Tendsto (fun n => (w (k n)).1) atTop (𝓝 v)) ∨
      ∃ y u v, ∃ hu : IsDiscBetween Tα Tβ J x y u, ∃ hv : IsDiscBetween Tα Tβ J y z v,
        χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) ∧
        ((u ∈ P ∧ v ∈ Q ∧ (∃ b b', v b ≠ v b') ∧ deg x - deg y = m ∧ deg y - deg z = 1 ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, GLUB.IsSplicedAt (GLUB.stripCurve e u)
            (GLUB.stripCurve e v) ε 0 r (GLUB.stripCurve e (w (k n)).1)) ∨
        u ∈ Q ∧ v ∈ P ∧ (∃ b b', u b ≠ u b') ∧ deg x - deg y = 1 ∧ deg y - deg z = m ∧
          ∀ ε > 0, ∀ᶠ n in atTop, ∃ r, GLUB.IsSplicedAt (GLUB.stripCurve e u)
            (GLUB.stripCurve e v) ε r 0 (GLUB.stripCurve e (w (k n)).1))) := by
  have : T2Space X := he.t2Space
  have hmem := fun {u : C(closedBall (0 : ℂ) 1, X)} =>
    mem_moduliSpace_iff (u := u) hJ.1 hx hz (φ := χ)
  choose hw hφ using fun n => hmem.1 (hS (w n).2)
  obtain ⟨j, hj, l, q, v, t, k, rfl, rfl, hl, hv, hk, hi, ht, hlim⟩ :=
    h.exists_marked_chain hJ hx hm hP hPdeg hQ hQdeg he.continuous fun n => (w n).2
  have hkm := hPdeg _ _ _ (hv k) hk
  match l, k with
  | 1, 0 =>
    have hlim' := hlim.tendsto_translate he.isInducing
    simp only [ht, FarFloer.Signs.translate_zero_eq] at hlim'
    obtain ⟨n, hn⟩ := (hlim'.eventually (hT.eventually_mk_eq hJ (hv 0))).exists
    exact ⟨j, hj, Or.inl ⟨v 0, ⟨hk, hmem.2 ⟨hv 0,
      (hn (hw (j n)).isWhitneyDisk).symm.trans (hφ (j n))⟩⟩, hlim'⟩⟩
  | 2, k =>
    have hnear := fun {ε : ℝ} (hε : 0 < ε) => GLUA.eventually_isSplicedAt_of_isChainLimit hlim
      (f₁ := GLUB.stripCurve e (v 0)) (f₂ := GLUB.stripCurve e (v 1)) (r₁ := 0) (r₂ := 0)
      (fun s t => by rw [add_zero]; exact congrArg e (GLUB.apply_stripPointIn _ s t))
      (fun s t => by rw [add_zero]; exact congrArg e (GLUB.apply_stripPointIn _ s t)) hε
    have hcurve : ∀ n, GLUB.stripCurve e (w (j n)).1 = fun (s : Icc (0 : ℝ) 1) t =>
        e (stripForm (w (j n)).1 (↑s, t)) := fun n =>
      funext fun s => funext fun t => congrArg e (GLUB.apply_stripPointIn _ s t)
    refine ⟨j, hj, Or.inr ⟨q 1, v 0, v 1, hv 0, hv 1, ?_, ?_⟩⟩
    · obtain ⟨ε, hε, H⟩ := hT.exists_forall_mk_eq_juxtapose hJ he (hv 0) (hv 1)
      obtain ⟨n, hn⟩ := (hnear hε).exists
      exact (hφ (j n)).symm.trans (H _ _ _ _ ((hcurve n).symm ▸ hn))
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · obtain ⟨h1, h2⟩ := hi 1 (by decide)
        have h3 : deg (q (Fin.last 2)) < deg (q 1) := hQdeg _ _ _ (hv 1) h1 h2
        have h4 : deg (q 1) + m ≤ deg (q 0) := hkm
        refine Or.inl ⟨hk, h1, h2, by omega, by omega, fun ε hε => ?_⟩
        filter_upwards [hnear hε] with n hn
        rw [ht n] at hn
        exact ⟨_, hcurve n ▸ (add_zero (0 : ℝ) ▸ hn)⟩
      · obtain ⟨h1, h2⟩ := hi 0 (by decide)
        have h3 : deg (q 1) < deg (q 0) := hQdeg _ _ _ (hv 0) h1 h2
        have h4 : deg (q (Fin.last 2)) + m ≤ deg (q 1) := hkm
        refine Or.inr ⟨h1, hk, h2, by omega, by omega, fun ε hε => ?_⟩
        filter_upwards [hnear hε] with n hn
        rw [ht n] at hn
        exact ⟨_, hcurve n ▸ (add_zero (0 : ℝ) ▸ hn)⟩
  | l + 3, k => omega

end HasChains

end SeidelSmith
