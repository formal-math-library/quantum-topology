/-
A braided link off a meridian circle as a loop of configurations.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.LoopPush
import Canon.Lemmas.Braid.BraidedClosure

/-!
# A braided link off a meridian circle as a loop of configurations

A link off `obstacle a ε` with positive angular velocity has, up to an annular isotopy of the
images, the form of the link of a loop of configurations whose configuration at angle zero misses
the obstacle.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_loop_form`: the loop.
-/

open Braid Braid.ClosedBraid Knot Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {n : ℕ} {a ε : ℝ}

/-- The images of a link and of the link reparametrised by circle diffeomorphisms of degree one
are annularly isotopic. -/
theorem annularIsotopic_push_reparam {L K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {ψ : Fin n → ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hpos : ∀ i t, 0 < deriv (ψ i) t)
    (hper : ∀ i t, ψ i (t + 2 * π) = ψ i t + 2 * π) (hoff : ∀ i t, L i t ∉ obstacle a ε)
    (hK : ∀ i t, K i t = pushMap a ε (L i t))
    (hK' : ∀ i t, K' i t = pushMap a ε (L i (ψ i t))) : K.AnnularIsotopic K' := by
  set φ : ℝ → Fin n → ℝ → ℝ := fun u i t => (1 - u) * t + u * ψ i t with hφ
  have hφc : ∀ u i, ContDiff ℝ ∞ (φ u i) := fun u i =>
    (contDiff_const.mul contDiff_id).add (contDiff_const.mul (hψ i))
  have hφper : ∀ u i t, φ u i (t + 2 * π) = φ u i t + 2 * π := fun u i t => by
    simp only [hφ, hper]
    ring
  have hφpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < deriv (φ u i) t := by
    intro u hu i t
    have hd : HasDerivAt (φ u i) ((1 - u) * 1 + u * deriv (ψ i) t) t :=
      ((hasDerivAt_id t).const_mul (1 - u)).add
        (((hψ i).differentiable (by simp) t).hasDerivAt.const_mul u)
    rw [hd.deriv]
    rcases hu.1.eq_or_lt with rfl | h0
    · simp
    · nlinarith [mul_pos h0 (hpos i t), hu.2]
  obtain ⟨M, hM⟩ : ∃ M : ∀ u ∈ Icc (0 : ℝ) 1, Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ u (hu : u ∈ Icc (0 : ℝ) 1) i t, M u hu i t = L i (φ u i t) :=
    ⟨fun u hu => L.reparam (φ u) (hφc u) (hφpos u hu) (hφper u), fun _ _ _ _ => rfl⟩
  refine annularIsotopic_of_pushFamily (fun u i t => L i (φ u i t)) (a := fun _ => a)
    (ε := fun _ => ε)
    (fun i => (L.contDiff i).comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul ((hψ i).comp contDiff_snd))))
    (fun u hu i t => ?_) (fun u hu i t => ?_) (fun u hu i j s t h => ?_) contDiff_const
    contDiff_const (fun _ _ i t => hoff i _) (fun i t => by simpa [hφ] using hK i t)
    fun i t => by simpa [hφ] using hK' i t
  · simpa [← hM u hu] using (M u hu).periodic i t
  · simpa [← hM u hu] using (M u hu).deriv_ne_zero i t
  · exact (M u hu).injective (by rw [hM u hu, hM u hu]; exact h)

/-- **The loop of a braided link.** -/
theorem exists_loop_form (L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hang : ∀ i t, 0 < L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)
    (hoff : ∀ i t, L i t ∉ obstacle a ε) (hK : ∀ i t, K i t = pushMap a ε (L i t)) :
    ∃ (N : ℕ) (π' : Equiv.Perm (Fin N)) (r z : Fin N → ℝ → ℝ) (f : Fin n → Fin N)
      (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      IsConfLoop π' r z ∧ (∀ k, ∃! c, π'.SameCycle (f c) k) ∧
      (∀ k, BaseOff a ε (r k 0) (z k 0)) ∧ IsLoopPush a ε π' r z f K' ∧ K'.IsAnnular ∧
      K.AnnularIsotopic K' := by
  obtain ⟨d, ρ, ζ, ψ, hψ, hpos, hper, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    L.exists_reparam_angular_form hang
  obtain ⟨r, z, f, hc, hf, hL'⟩ := exists_confLoop_of_angular_form d ρ ζ
    (L.reparam ψ hψ hpos hper) hd hρ hζ hρp hζp hρpos hform
  obtain ⟨K', hK', hKa⟩ := exists_push (a := a) (ε := ε) (L.reparam ψ hψ hpos hper)
    fun i t => hoff i _
  have hiso := annularIsotopic_push_reparam hψ hpos hper hoff hK (fun i t => hK' i t)
  set ι : (Σ i : Fin n, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  set π' : Equiv.Perm (Fin (∑ i, d i)) := (ι.symm.trans (AngularStrands.blockRotate d)).trans ι
  have hperiod : ∀ c, Function.minimalPeriod π' (ι (f c)) =
      Function.minimalPeriod (AngularStrands.blockRotate d) (f c) := fun c =>
    minimalPeriod_conj ι _ _
  have hc' := hc.relabel ι
  have hf' : ∀ k, ∃! c, π'.SameCycle (ι (f c)) k := fun k => by
    obtain ⟨c, hc1, hc2⟩ := hf (ι.symm k)
    exact ⟨c, (sameCycle_conj_iff ι _ _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff ι _ _ _).1 hc')⟩
  have hpush : IsLoopPush a ε π' (fun b => r (ι.symm b)) (fun b => z (ι.symm b))
      (fun c => ι (f c)) K' := fun c t => by
    rw [hK', hL', hperiod]
    simp only [Equiv.symm_apply_apply]
  refine ⟨_, π', _, _, _, K', hc', hf', fun k heq => ?_, hpush, hKa, hiso⟩
  obtain ⟨c, ⟨j, hj⟩, -⟩ := hf' k
  set p := Function.minimalPeriod π' (ι (f c)) with hp
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos _ _).ne'
  refine hoff c (ψ c (j * (2 * π) / p)) ?_
  rw [← Link.reparam_apply L ψ hψ hpos hper, hL', ← hperiod, ← hp, mul_div_cancel₀ _ hp0]
  have e : ∀ g : (Σ i : Fin n, Fin (d i)) → ℝ → ℝ,
      (∀ b θ, g (ι.symm b) (θ + 2 * π) = g (ι.symm (π' b)) θ) →
      g (f c) (j * (2 * π)) = g (ι.symm k) 0 := fun g hg => by
    have h := @shift_int_mul _ π' (fun b => g (ι.symm b)) hg j (ι (f c)) 0
    rw [hj, zero_add] at h
    simpa using h
  rw [e r hc'.shift_r, e z hc'.shift_z]
  refine ⟨?_, ?_⟩
  · have hs : Real.sin ((j : ℝ) * (2 * π)) = 0 :=
      Real.sin_eq_zero_iff.2 ⟨2 * j, by push_cast; ring⟩
    simp [cyl, hs]
  · simpa [cyl, Real.cos_int_mul_two_pi] using heq

end FloerLinks.GrigsbyNi.Braiding

end
