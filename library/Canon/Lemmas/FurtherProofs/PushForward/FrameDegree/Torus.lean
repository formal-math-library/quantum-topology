/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Basic
import Canon.Lemmas.FurtherProofs.PushForward.FrameDegree.Transport
import Canon.Lemmas.Topology.AngleCocycle.Average
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Frames over a torus

Let `F x y` be frames of a twisting over the square of a torus, over points that do not depend on
`x`.  If the degrees on the coordinate tori of one variable `x i` and one `y j` are `B i j`, and
those of two variables `x i` vanish, the frames differ from `F 0 y` by unitary operators that
change as the theta functions of type `B`.

The transport along a circle changes in going round it by a phase, whose winding numbers are the
degrees.  A real lift of this phase corrects the transport to a periodic one.

## Main results

* `KTheory.CompactOperatorBundle.HasFrameDegree.winding`: the degree as a winding number.
* `KTheory.CompactOperatorBundle.exists_circleFamily`: the theta functions of one coordinate.
* `KTheory.CompactOperatorBundle.exists_thetaFamily`: the theta functions.
-/

noncomputable section

open Set

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A multiple by a point of the circle is one by a phase. -/
theorem eq_phase_mul_iff {u w : unitary (H →L[ℂ] H)} {x : ℝ} :
    u = phase (x : UnitAddCircle) * w ↔
      (u : H →L[ℂ] H) = (Circle.exp (2 * Real.pi * x) : ℂ) • (w : H →L[ℂ] H) := by
  rw [Subtype.ext_iff, coe_phase_mul, AddCircle.toCircle_apply_mk, div_one]

namespace CompactOperatorBundle

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P}

/-- **The degree is the winding number of the transport.** -/
theorem HasFrameDegree.winding {F : ℝ → ℝ → P} {m : ℤ} (h : τ.HasFrameDegree F m)
    {T : ℝ → ℝ → unitary (H →L[ℂ] H)}
    (hT : IsStrongOn (fun q : ℝ × ℝ => T q.1 q.2) (Icc 0 1 ×ˢ univ)) (hT0 : ∀ t, T 0 t = 1)
    (hTF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, τ.act (F 0 t) (T s t) = F s t)
    (hper : ∀ s t, T s (t + 1) = T s t) {r : ℝ → ℝ} (hr : Continuous r)
    (hTr : ∀ t, T 1 t = phase (r t : UnitAddCircle)) (t : ℝ) : r (t + 1) = r t - m := by
  obtain ⟨θ, hθ, hθF, hθp⟩ := h
  let c : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => Subtype.coe_prop _
  choose η hη using fun q : ℝ × ℝ => τ.exists_phase_of_act_eq (p := F 0 q.2)
    ((hTF _ (hcm q.1) q.2).trans (hθF _ _))
  have hηc : Continuous η := continuousOn_univ.1 <| continuousOn_phase
    (IsStrongOn.comp (u := fun q : ℝ × ℝ => T q.1 q.2) hT (g := fun q : ℝ × ℝ => (c q.1, q.2))
      (by fun_prop) fun q _ => ⟨hcm _, trivial⟩)
    (fun v => ((hθ v).comp (f := fun q : ℝ × ℝ => (c q.1, q.2)) (by fun_prop)).continuousOn)
    fun q _ => hη q
  obtain ⟨e, he, -, heη⟩ := UnitAddCircle.exists_continuous_lift hηc (0, 0) _
    (Function.surjInv_eq QuotientAddGroup.mk_surjective (η (0, 0)))
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 1 := by simp [c]
  -- the change along the period does not depend on the first variable
  have hD := AngleCocycle.eq_of_coe_eq_zero
    (r := fun s => e (s, t + 1) - e (s, t) + m * c s) (by fun_prop) (fun s => by
      have h1 := hη (s, t + 1)
      have h2 : θ (c s) (t + 1) = phase ((m * c s : ℝ) : UnitAddCircle) * θ (c s) t :=
        eq_phase_mul_iff.2 (by simpa using hθp (c s) t 0 1)
      dsimp only at h1
      rw [hper, hη (s, t), h2, ← mul_assoc, ← phase_add] at h1
      have h3 := phase_mul_inj h1
      rw [AddCircle.coe_add, AddCircle.coe_sub, heη, heη, h3]
      abel) 1 0
  have hE := AngleCocycle.eq_of_coe_eq_zero (r := fun t => r t - e (1, t) + e (0, t))
    (by fun_prop) (fun t => by
      have h1 := hη (1, t)
      have h0 := hη (0, t)
      have h2 : θ 1 t = θ 0 t := Subtype.ext (by simpa using hθp 0 t 1 0)
      dsimp only at h0 h1
      rw [hc0, hT0] at h0
      rw [hc1, hTr, h2, ← mul_one (phase _), h0, ← mul_assoc, ← phase_add] at h1
      have h3 := phase_mul_inj h1
      rw [AddCircle.coe_add, AddCircle.coe_sub, heη, heη, ← h3]
      abel) (t + 1) t
  simp only [hc0, hc1] at hD hE
  linarith

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {F : (κ → ℝ) → (κ → ℝ) → P}
  (hF : Continuous fun q : (κ → ℝ) × (κ → ℝ) => F q.1 q.2)
  (hper : ∀ x y (a b : κ → ℤ), F (x + fun i => (a i : ℝ)) (y + fun i => (b i : ℝ)) = F x y)
  (hproj : ∀ x y, τ.proj (F x y) = τ.proj (F 0 y)) (B : Matrix κ κ ℤ)
  (h₁ : ∀ i j, τ.HasFrameDegree (fun s t => F (Pi.single i s) (Pi.single j t)) (B i j))
  (h₀ : ∀ i j, i ≠ j →
    τ.HasFrameDegree (fun s t => F (Pi.single i s + Pi.single j t) 0) 0)

include hper in
omit [Fintype κ] [DecidableEq κ] [TopologicalSpace P] in
/-- Frames at points that differ by integers are equal. -/
theorem eq_of_forall_sub_int {x x' y y' : κ → ℝ} (hx : ∀ i, ∃ n : ℤ, x' i = x i + n)
    (hy : ∀ i, ∃ n : ℤ, y' i = y i + n) : F x' y' = F x y := by
  choose a ha using hx
  choose b hb using hy
  rw [funext ha, funext hb]
  exact hper x y a b

include hF hper hproj h₁ h₀ in
omit [Fintype κ] in
/-- **The theta functions of one coordinate.** -/
theorem exists_circleFamily (l : κ) : ∃ Θ : (κ → ℝ) → (κ → ℝ) → unitary (H →L[ℂ] H),
    IsStrongOn (fun q : (κ → ℝ) × (κ → ℝ) => Θ q.1 q.2) univ ∧
    (∀ x y, τ.act (F (Function.update x l 0) y) (Θ x y) = F x y) ∧
    (∀ i x y, Θ (x + Pi.single i 1) y = Θ x y) ∧
    (∀ j x y, Θ x (y + Pi.single j 1) = phase ((x l * B l j : ℝ) : UnitAddCircle) * Θ x y) ∧
    ∀ x y, x l = 0 → Θ x y = 1 := by
  let p : (κ → ℝ) × (κ → ℝ) → ℝ → P := fun z t => F (Function.update z.1 l t) z.2
  have hp : Continuous fun q : ((κ → ℝ) × (κ → ℝ)) × ℝ => p q.1 q.2 :=
    hF.comp (f := fun q : ((κ → ℝ) × (κ → ℝ)) × ℝ => (Function.update q.1.1 l q.2, q.1.2))
      (by fun_prop)
  have hpint : ∀ {z z' : (κ → ℝ) × (κ → ℝ)} {t t' : ℝ},
      (∀ i ≠ l, ∃ n : ℤ, z'.1 i = z.1 i + n) → (∃ n : ℤ, t' = t + n) →
      (∀ i, ∃ n : ℤ, z'.2 i = z.2 i + n) → p z' t' = p z t := fun {z z' t t'} hx ht hy => by
    refine eq_of_forall_sub_int hper (fun i => ?_) hy
    rcases eq_or_ne i l with rfl | h
    · simpa using ht
    · simpa [h] using hx i h
  have hfract : ∀ u : ℝ, ∃ n : ℤ, Int.fract u = u + n := fun u =>
    ⟨-⌊u⌋, by rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]⟩
  have hrefl : ∀ u : ℝ, ∃ n : ℤ, u = u + n := fun u => ⟨0, by simp⟩
  obtain ⟨T, hT, hT0, hTp⟩ := τ.exists_transport hp
    (fun z t => (hproj _ _).trans (hproj _ _).symm)
    ((isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun z => ⟨(fun i => Int.fract (z.1 i), fun i => Int.fract (z.2 i)),
      ⟨fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩,
      funext fun t => hpint (fun i _ => hfract _) (hrefl t) fun i => hfract _⟩
  -- the change along the circle is a phase
  choose ζ hζ using fun z => τ.exists_phase_of_act_eq (p := p z 0) (u := T (p z) 1) (w := 1) (by
    rw [hTp z 1 (by simp), τ.act_one]
    exact hpint (fun i _ => hrefl _) ⟨1, by simp⟩ fun i => hrefl _)
  have hζc : Continuous ζ := continuousOn_univ.1 <| continuousOn_phase
    (hT.comp (g := fun z : (κ → ℝ) × (κ → ℝ) => (z, (1 : ℝ))) (by fun_prop) fun z _ => by simp)
    (isStrongOn_const 1 univ) fun z _ => hζ z
  obtain ⟨r, hr, -, hrζ⟩ := UnitAddCircle.exists_continuous_lift hζc (0, 0) _
    (Function.surjInv_eq QuotientAddGroup.mk_surjective (ζ (0, 0)))
  have hT1 : ∀ z, T (p z) 1 = phase (r z : UnitAddCircle) := fun z => by
    rw [hrζ, hζ, mul_one]
  have hshift : ∀ (c : (κ → ℝ) × (κ → ℝ)) (m : ℤ), (∀ z, p (z + c) = p z) →
      τ.HasFrameDegree (fun s t => p (t • c) s) m → ∀ z, r (z + c) = r z - m := by
    intro c m hc hm z
    have h1 := hm.winding (T := fun s t => T (p (t • c)) s) (r := fun t => r (t • c))
      (hT.comp (g := fun q : ℝ × ℝ => (q.2 • c, q.1)) (by fun_prop) fun q hq => ⟨trivial, hq.1⟩)
      (fun t => hT0 _) (fun s hs t => by simpa using hTp _ s hs)
      (fun s t => by rw [add_smul, one_smul, hc]) (by fun_prop) (fun t => hT1 _) 0
    have h2 := AngleCocycle.eq_of_coe_eq_zero (r := fun z => r (z + c) - r z) (by fun_prop)
      (fun z => by
        have h := hT1 (z + c)
        rw [hc, hT1, ← mul_one (phase _), ← mul_one (phase ((r (z + c) : ℝ) : UnitAddCircle))] at h
        rw [AddCircle.coe_sub, phase_mul_inj h, sub_self]) z ((0 : ℝ) • c)
    rw [add_smul, one_smul] at h1
    linarith
  have hsingle : ∀ i j : κ, ∃ n : ℤ, (Pi.single i 1 : κ → ℝ) j = n := fun i j => by
    rcases eq_or_ne j i with rfl | h
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp [h]⟩
  have hrx : ∀ i ≠ l, ∀ x y, r (x + Pi.single i 1, y) = r (x, y) := fun i hi x y => by
    have h := hshift (Pi.single i 1, 0) 0 (fun z => funext fun t => hpint
      (fun j _ => (hsingle i j).imp fun n hn => by rw [← hn]; rfl) (hrefl t)
      fun j => by simp) ?_ (x, y)
    · simpa using h
    · refine (congrArg₂ τ.HasFrameDegree (funext₂ fun s t => congrArg₂ F (funext fun k => ?_)
        (smul_zero t)) rfl).mpr (h₀ l i hi.symm)
      rcases eq_or_ne k l with rfl | hk
      · simp [hi.symm]
      · simp [hk, Pi.single_apply]
  have hry : ∀ j x y, r (x, y + Pi.single j 1) = r (x, y) - B l j := fun j x y => by
    have h := hshift (0, Pi.single j 1) (B l j) (fun z => funext fun t => hpint
      (fun j _ => by simp) (hrefl t)
      fun i => (hsingle j i).imp fun n hn => by rw [← hn]; rfl) ?_ (x, y)
    · simpa using h
    · refine (congrArg₂ τ.HasFrameDegree (funext₂ fun s t => congrArg₂ F ?_ (funext fun k => ?_))
        rfl).mpr (h₁ l j)
      · exact congrArg (fun w : κ → ℝ => Function.update w l s) (smul_zero t)
      · simp [Pi.single_apply]
  let f : (κ → ℝ) × (κ → ℝ) → ℝ → unitary (H →L[ℂ] H) := fun z t =>
    phase ((-(t * r (Function.update z.1 l 0, z.2)) : ℝ) : UnitAddCircle) * T (p z) t
  have hpu : ∀ z : (κ → ℝ) × (κ → ℝ), p (Function.update z.1 l 0, z.2) = p z := fun z => by
    simp [p]
  have hf0 : ∀ z, f z 0 = 1 := fun z => by simp [f, hT0]
  have hf1 : ∀ z, f z 0 = f z 1 := fun z => by
    rw [hf0]
    simp only [f]
    rw [← hpu z, hT1, ← phase_add, one_mul, ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero,
      phase_zero]
  have hfc : IsStrongOn (fun q : ((κ → ℝ) × (κ → ℝ)) × ℝ => f q.1 q.2) (univ ×ˢ Icc 0 1) :=
    hT.phase_mul ((AddCircle.continuous_mk' 1).comp (by fun_prop)).continuousOn
  refine ⟨fun x y => f (x, y) (Int.fract (x l)), fun v => ?_, fun x y => ?_, fun i x y => ?_,
    fun j x y => ?_, fun x y h => ?_⟩
  · exact (ContinuousOn.comp_fract (f := fun z t => (f z t : H →L[ℂ] H) v) (hfc v)
      (s := fun q : (κ → ℝ) × (κ → ℝ) => q.1 l) (by fun_prop)
      fun z => by rw [hf1]).continuousOn
  · refine (τ.act_phase_mul _ _ _).trans
      ((hTp (x, y) _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).trans ?_)
    refine (hpint (fun i _ => hrefl _) (hfract _) fun i => hrefl _).trans ?_
    exact congrArg (F · y) (Function.update_eq_self l x)
  · have hpx : p (x + Pi.single i 1, y) = p (x, y) := funext fun t => hpint
      (fun j _ => (hsingle i j).imp fun n hn => by rw [← hn]; rfl) (hrefl t) fun j => hrefl _
    simp only [f, hpx]
    rcases eq_or_ne i l with rfl | hi
    · have h : Function.update (x + Pi.single i 1) i 0 = Function.update x i 0 := funext fun k => by
        rcases eq_or_ne k i with rfl | hk
        · simp
        · simp [hk]
      rw [h, Pi.add_apply, Pi.single_eq_same, Int.fract_add_one]
    · have h : Function.update (x + Pi.single i 1) l 0 = Function.update x l 0 + Pi.single i 1 :=
        funext fun k => by
          rcases eq_or_ne k l with rfl | hk
          · simp [hi.symm]
          · simp [hk]
      rw [h, hrx i hi, Pi.add_apply, Pi.single_eq_of_ne hi.symm, add_zero]
  · have hpy : p (x, y + Pi.single j 1) = p (x, y) := funext fun t => hpint
      (fun j _ => hrefl _) (hrefl t) fun i => (hsingle j i).imp fun n hn => by rw [← hn]; rfl
    have h : ((x l * B l j : ℝ) : UnitAddCircle) = (Int.fract (x l) * B l j : ℝ) := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, ← sub_mul, Int.self_sub_fract,
        AddCircle.coe_eq_zero_iff]
      exact ⟨⌊x l⌋ * B l j, by simp⟩
    simp only [f, hpy, hry]
    rw [h, ← mul_assoc, ← phase_add, ← AddCircle.coe_add]
    congr 3
    ring
  · simp only [h, Int.fract_zero, hf0]

include hF hper hproj h₁ h₀ in
/-- **Frames over a torus have the theta functions of their degrees.** -/
theorem exists_thetaFamily : ∃ θ : (κ → ℝ) → (κ → ℝ) → unitary (H →L[ℂ] H),
    (∀ v, Continuous fun q : (κ → ℝ) × (κ → ℝ) => (θ q.1 q.2 : H →L[ℂ] H) v) ∧
    (∀ x y, F x y = τ.act (F 0 y) (θ x y)) ∧ (∀ y, θ 0 y = 1) ∧
    ∀ x y (a b : κ → ℤ),
      (θ (x + fun i => (a i : ℝ)) (y + fun i => (b i : ℝ)) : H →L[ℂ] H) =
        (Circle.exp (2 * Real.pi * ∑ i, ∑ j, x i * B i j * b j) : ℂ) • (θ x y : H →L[ℂ] H) := by
  have key : ∀ s : Finset κ, ∃ θ : (κ → ℝ) → (κ → ℝ) → unitary (H →L[ℂ] H),
      IsStrongOn (fun q : (κ → ℝ) × (κ → ℝ) => θ q.1 q.2) univ ∧
      (∀ x y, τ.act (F 0 y) (θ x y) = F (s.piecewise x 0) y) ∧
      (∀ i x y, θ (x + Pi.single i 1) y = θ x y) ∧
      (∀ j x y, θ x (y + Pi.single j 1) =
        phase ((∑ i ∈ s, x i * B i j : ℝ) : UnitAddCircle) * θ x y) ∧ ∀ y, θ 0 y = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ _ => 1, isStrongOn_const 1 _, fun x y => ?_, fun _ _ _ => rfl, fun j x y => ?_,
        fun _ => rfl⟩
      · rw [τ.act_one, Finset.piecewise_empty]
      · simp
    | insert l s hl ih =>
      obtain ⟨θ, hθ, hθF, hθx, hθy, hθ0⟩ := ih
      obtain ⟨Θ, hΘ, hΘF, hΘx, hΘy, hΘ0⟩ := exists_circleFamily hF hper hproj B h₁ h₀ l
      refine ⟨fun x y => θ x y * Θ ((insert l s).piecewise x 0) y, ?_, fun x y => ?_,
        fun i x y => ?_, fun j x y => ?_, fun y => ?_⟩
      · have hc : Continuous fun x : κ → ℝ => (insert l s).piecewise x 0 :=
          continuous_pi fun i => by
            by_cases hi : i ∈ insert l s
            · simpa [hi] using continuous_apply i
            · simpa [hi] using continuous_const
        exact hθ.mul (hΘ.comp
          (g := fun q : (κ → ℝ) × (κ → ℝ) => ((insert l s).piecewise q.1 0, q.2))
          (by fun_prop) fun _ _ => trivial)
      · have h := hΘF ((insert l s).piecewise x 0) y
        rw [show Function.update ((insert l s).piecewise x 0) l 0 = s.piecewise x 0 from
          funext fun k => ?_] at h
        · rw [← τ.act_mul, hθF, h]
        · rcases eq_or_ne k l with rfl | hk
          · simp [hl]
          · by_cases hks : k ∈ s <;> simp [hk, hks]
      · dsimp only
        rw [hθx]
        by_cases hi : i ∈ insert l s
        · have h : (insert l s).piecewise (x + Pi.single i 1) (0 : κ → ℝ) =
              (insert l s).piecewise x 0 + Pi.single i 1 := funext fun k => by
            by_cases hk : k ∈ insert l s
            · simp only [Finset.piecewise_eq_of_mem _ _ _ hk, Pi.add_apply]
            · simp only [Finset.piecewise_eq_of_notMem _ _ _ hk, Pi.add_apply]
              rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hk).symm, add_zero]
          rw [h, hΘx]
        · have h : (insert l s).piecewise (x + Pi.single i 1) (0 : κ → ℝ) =
              (insert l s).piecewise x 0 := funext fun k => by
            by_cases hk : k ∈ insert l s
            · simp only [Finset.piecewise_eq_of_mem _ _ _ hk, Pi.add_apply]
              rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hk hi), add_zero]
            · simp only [Finset.piecewise_eq_of_notMem _ _ _ hk]
          rw [h]
      · dsimp only
        rw [hθy, hΘy, mul_assoc, mul_phase_mul, ← mul_assoc, ← phase_add, ← AddCircle.coe_add,
          Finset.sum_insert hl, add_comm,
          Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self l s)]
      · dsimp only
        rw [hθ0, one_mul]
        exact hΘ0 _ _ (by simp)
  obtain ⟨θ, hθ, hθF, hθx, hθy, hθ0⟩ := key Finset.univ
  have hgen : ∀ S : AddSubgroup (κ → ℤ), (∀ i, Pi.single i 1 ∈ S) → ∀ a, a ∈ S := fun S hS a => by
    rw [← Finset.univ_sum_single a]
    exact sum_mem fun i _ => by simpa [← Pi.single_smul'] using S.zsmul_mem (hS i) (a i)
  let Sx : AddSubgroup (κ → ℤ) :=
    { carrier := {a | ∀ x y, θ (x + fun i => (a i : ℝ)) y = θ x y}
      zero_mem' := fun x y => by simp [← Pi.zero_def]
      add_mem' := fun {a b} ha hb x y => by
        rw [← ha x y, ← hb (x + fun i => (a i : ℝ)) y, add_assoc]
        congr 2
        ext i
        simp
      neg_mem' := fun {a} ha x y => by
        rw [← ha (x + fun i => ((-a) i : ℝ)) y]
        congr 1
        ext i
        simp }
  let Sy : AddSubgroup (κ → ℤ) :=
    { carrier := {b | ∀ x y, θ x (y + fun i => (b i : ℝ)) =
        phase ((∑ i, ∑ j, x i * B i j * b j : ℝ) : UnitAddCircle) * θ x y}
      zero_mem' := fun x y => by simp [← Pi.zero_def]
      add_mem' := fun {a b} ha hb x y => by
        have h : y + (fun i => ((a + b) i : ℝ)) =
            y + (fun i => (a i : ℝ)) + fun i => (b i : ℝ) := by
          ext i
          simp [add_assoc]
        rw [h, hb, ha, ← mul_assoc, ← phase_add, ← AddCircle.coe_add, add_comm]
        simp [mul_add, Finset.sum_add_distrib]
      neg_mem' := fun {a} ha x y => by
        have h := ha x (y + fun i => ((-a) i : ℝ))
        rw [show y + (fun i => ((-a) i : ℝ)) + (fun i => (a i : ℝ)) = y by ext i; simp] at h
        rw [h, ← mul_assoc, ← phase_add, ← AddCircle.coe_add]
        simp }
  have hcast : ∀ i : κ, (fun j => ((Pi.single i 1 : κ → ℤ) j : ℝ)) = Pi.single i 1 := fun i => by
    ext j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h]
  refine ⟨θ, fun v => continuousOn_univ.1 (hθ v), fun x y => ?_, hθ0, fun x y a b => ?_⟩
  · rw [hθF, Finset.piecewise_univ]
  · have ha : a ∈ Sx := hgen Sx (fun i x y => by rw [hcast, hθx]) a
    have hb : b ∈ Sy := hgen Sy (fun j x y => by
      rw [hcast, hθy]
      simp [Pi.single_apply]) b
    rw [ha, hb]
    exact eq_phase_mul_iff.1 rfl

end CompactOperatorBundle

end KTheory
