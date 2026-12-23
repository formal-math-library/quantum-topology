import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralValues
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.TurnValues
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.GeneratorMatch

/-!
# The climb

Where the logarithm along the last middle circle follows `2 π μ N` times the step and the others
are bounded, the value of a middle generator follows `- 2 π μ N` times the step of its last
vertex.  So a disc to a generator of a value near a quarter of the turns changes no value, and its
end has its last vertex on the climb.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_joinedClimb`: the vertices, the
  value and the place.
-/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {W w C : ℝ} {N μ : ℤ} {a : ℕ}

/-- **Joined generators of a value near the quarter are on the climb.** -/
theorem exists_joinedClimb (hW : 0 < W) (hW2 : W < 1 / 2) (hw : 0 < w) (hw2 : w ≤ 1 / 2)
    {f : C(S, Circle)} {La H : Fin (t + 1) → C(ℝ, ℝ)} (hμ : μ ≠ 0)
    (hac : IsCurveFamily F.lower) (hcc : IsCurveFamily (F.middleSystem hε hε'))
    (hLe : ∀ k s, Circle.exp (La k s) = f (F.lower k (Circle.exp s)))
    (hLd : ∀ k, Circle.degree (f.comp ⟨F.lower k, hac.continuous k⟩) = 0)
    (hLb : ∀ k s, |La k s| ≤ C)
    (hHe : ∀ k s, Circle.exp (H k s) = f (F.middleSystem hε hε' k (Circle.exp s)))
    (hH0 : ∀ k, k ≠ Fin.last t →
      Circle.degree (f.comp ⟨F.middleSystem hε hε' k, hcc.continuous k⟩) = 0 ∧
      ∀ s, |H k s| ≤ C)
    (hQd : |(Circle.degree (f.comp ⟨F.middleSystem hε hε' (Fin.last t),
        hcc.continuous _⟩) : ℝ) - μ * N| * π ≤ C + 2 * π * |(μ : ℝ)| * (a + 2))
    (hHb : ∀ u : ℝ, |u| ≤ 1 / 2 →
      |H (Fin.last t) (2 * π * u) - 2 * π * μ * N * Real.periodicStep 0 (2 * W) id u| ≤
        C + 2 * π * |(μ : ℝ)| * (a + 2))
    {R : ℝ} (hR : R = (2 * t + 4) * C + 2 * π * |(μ : ℝ)| * (C + a + 3))
    (hN : (N : ℝ) < -(8 * R + 8))
    (hlev : ∀ j : ℤ, |(j : ℝ) - N / 4| ≤ 2 * R + C + 5 →
      (j : ℝ) ∈ Ioo (3 / 10 * ε + N * Real.periodicStep 0 (2 * W) id 0)
        (3 / 10 * ε + N * Real.periodicStep 0 (2 * W) id (-w)))
    {v₀ v : SymmetricProductSpace S (t + 1)} {sv₀ r₀ : Fin (t + 1) → ℝ}
    (hsv₀ : SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (sv₀ k))) = v₀)
    (hr₀ : SymmetricProductSpace.mk
      (fun k => F.middleSystem hε hε' k (Circle.exp (r₀ k))) = v₀)
    (hI₀ : |∑ k, (La k (sv₀ k) - H k (r₀ k)) + 2 * π * μ * (N / 4)| ≤ R)
    (hv : v ∈ HeegaardFloer.torus (range ∘ F.lower) ∩
      HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
    (χ : WhitneyClass (HeegaardFloer.torus (range ∘ F.lower))
      (HeegaardFloer.torus (range ∘ F.middleSystem hε hε')) v₀ v) :
    ∃ (V : Fin (t + 1) → S) (ς : Equiv.Perm (Fin (t + 1))) (u : ℝ) (sv r : Fin (t + 1) → ℝ),
      v = SymmetricProductSpace.mk V ∧
      (∀ k, V k ∈ range (F.lower k) ∩ range (F.middleSystem hε hε' (ς k))) ∧
      u ∈ Ioo (-w) 0 ∧ V (ς.symm (Fin.last t)) = F.torus (u, middleHeight hε hε' u) ∧
      |N * Real.periodicStep 0 (2 * W) id u - N / 4| ≤ R ∧
      SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (sv k))) = v ∧
      SymmetricProductSpace.mk (fun k => F.middleSystem hε hε' k (Circle.exp (r k))) = v ∧
      r (Fin.last t) = 2 * π * u ∧
      ∑ k, (La k (sv k) - H k (r k)) = ∑ k, (La k (sv₀ k) - H k (r₀ k)) := by
  set l := Fin.last t
  set σ := fun u => (N : ℝ) * Real.periodicStep 0 (2 * W) id u with hσdef
  obtain ⟨V, ς, hvV, hVm⟩ := exists_vertices (F := F) (B := F.middleSystem hε hε') ⟨v, hv⟩
  choose sv hsv using fun k => show ∃ r : ℝ, F.lower k (Circle.exp r) = V k from by
    obtain ⟨z, hz⟩ := (hVm k).1
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    exact ⟨r, hz⟩
  choose rc hrc using fun k =>
    show ∃ r : ℝ, F.middleSystem hε hε' k (Circle.exp r) = V (ς.symm k) from by
      obtain ⟨z, hz⟩ := (hVm (ς.symm k)).2
      rw [ς.apply_symm_apply] at hz
      obtain ⟨r, rfl⟩ := Circle.exp_surjective z
      exact ⟨r, hz⟩
  set u := Int.fract (rc l / (2 * π) + 1 / 2) - 1 / 2 with hudef
  have hu : |u| ≤ 1 / 2 := by
    rw [abs_le, hudef]
    constructor <;> linarith [Int.fract_nonneg (rc l / (2 * π) + 1 / 2),
      Int.fract_lt_one (rc l / (2 * π) + 1 / 2)]
  set r := update rc l (2 * π * u) with hrdef
  have hexp : Circle.exp (2 * π * u) = Circle.exp (rc l) :=
    Circle.exp_eq_exp.2 ⟨-⌊rc l / (2 * π) + 1 / 2⌋, by
      rw [hudef, Int.fract]; push_cast; field_simp; ring⟩
  have hrV : ∀ k, F.middleSystem hε hε' k (Circle.exp (r k)) = V (ς.symm k) := fun k => by
    rcases eq_or_ne k l with rfl | hk
    · rw [hrdef, update_self, hexp]
      exact hrc l
    · rw [hrdef, update_of_ne hk]
      exact hrc k
  have hsvV : SymmetricProductSpace.mk (fun k => F.lower k (Circle.exp (sv k))) = v :=
    (congrArg SymmetricProductSpace.mk (funext hsv)).trans hvV.symm
  have hrV' : SymmetricProductSpace.mk
      (fun k => F.middleSystem hε hε' k (Circle.exp (r k))) = v :=
    ((congrArg SymmetricProductSpace.mk (funext hrV)).trans
      ((SymmetricProductSpace.mk_eq_mk_iff V (V ∘ ς.symm)).2 ⟨ς.symm, rfl⟩).symm).trans
      hvV.symm
  have hC : 0 ≤ C := (abs_nonneg _).trans (hLb 0 0)
  have hμR : 0 ≤ 2 * π * |(μ : ℝ)| := by positivity
  have hRpos : 0 ≤ R := by rw [hR]; positivity
  have hC1 : C + 2 * π * |(μ : ℝ)| * (a + 2) ≤ R := by
    rw [hR]
    nlinarith [mul_nonneg hμR hC, mul_nonneg (Nat.cast_nonneg t (α := ℝ)) hC]
  -- its value is within a bound of the twist
  have hbd : |∑ k, (La k (sv k) - H k (r k)) + 2 * π * μ * σ u| ≤ R := by
    rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ (fun k => H k (r k))
      (Finset.mem_univ l)]
    have b1 : |∑ k, La k (sv k)| ≤ (t + 1) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C
        fun k _ => hLb k _).trans (by simp))
    have b2 : |∑ k ∈ Finset.univ.erase l, H k (r k)| ≤ t * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ C
        fun k hk => (hH0 k (Finset.ne_of_mem_erase hk)).2 _).trans (by simp [l]))
    obtain ⟨u1, v1⟩ := abs_le.1 b1
    obtain ⟨u2, v2⟩ := abs_le.1 b2
    obtain ⟨u3, v3⟩ := abs_le.1 (hHb u hu)
    have e : r l = 2 * π * u := update_self _ _ _
    simp only [e, hσdef]
    rw [hR, abs_le]
    constructor <;> nlinarith [mul_nonneg hμR hC]
  obtain ⟨nj, hnj⟩ := exists_turnValue_sub_eq hac hcc f hLe hHe l hLd
    (fun k hk => (hH0 k hk).1) χ hsv₀ hsvV hr₀ hrV'
  have hN0 : (N : ℝ) < 0 := by linarith
  have hst : |σ u - (N : ℝ) / 4| ≤ -N * (3 / 4) := by
    have hs01 : Real.periodicStep 0 (2 * W) id u ∈ Icc (0 : ℝ) 1 := by
      rw [periodicStep_id_eq hW hW2 0 (u := u) (by simpa using hu.trans (by linarith)),
        Int.cast_zero, zero_add]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    simp only [hσdef]
    rw [abs_le]
    constructor <;> nlinarith [hs01.1, hs01.2]
  obtain ⟨a1, a2⟩ := abs_le.1 hbd
  obtain ⟨b1, b2⟩ := abs_le.1 hI₀
  have hnj0 : nj = 0 := by
    refine eq_zero_of_turns_le hμ hRpos hN (hQd.trans hC1) ?_
    rw [← hnj]
    have h3 : |2 * π * μ * (σ u - N / 4)| ≤ 2 * π * |(μ : ℝ)| * (-N * (3 / 4)) := by
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left hst hμR
    obtain ⟨c1, c2⟩ := abs_le.1 h3
    rw [abs_le]
    constructor <;> linarith
  rw [hnj0, Int.cast_zero, zero_mul, zero_mul, sub_eq_zero] at hnj
  have hnear : |σ u - (N : ℝ) / 4| ≤ R := by
    have h1 : |2 * π * μ * (σ u - N / 4)| ≤ 2 * R := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    have hμ1 : (1 : ℝ) ≤ |(μ : ℝ)| := by exact_mod_cast Int.one_le_abs hμ
    nlinarith [mul_le_mul_of_nonneg_left hμ1 (abs_nonneg (σ u - (N : ℝ) / 4)), Real.two_le_pi,
      abs_nonneg (σ u - (N : ℝ) / 4)]
  have huw : u ∈ Ioo (-w) 0 := mem_Ioo_of_step hW hW2 hw hw2 (by exact_mod_cast hN0) hRpos
    (e := 3 / 10 * ε) (by linarith) (by linarith) (fun j hj => hlev j (hj.trans (by linarith)))
    hu hnear
  refine ⟨V, ς, u, sv, r, hvV, hVm, huw, ?_, hnear, hsvV, hrV', update_self _ _ _, hnj⟩
  rw [← hrV l, hrdef, update_self, middleSystem_last_exp,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
