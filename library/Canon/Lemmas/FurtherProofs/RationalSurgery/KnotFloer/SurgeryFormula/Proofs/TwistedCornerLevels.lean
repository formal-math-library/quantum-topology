/-
The first corners of the twisted surgery triangle have one level.
-/
import Canon.Lemmas.FloerAnalysis.SURG.ConeTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductCorners

/-!
# The levels of the first corners

From the first corner of a window the two twisted curves run at the same angles of the longitude
to the cores of this window and of the one before; the segments of the torus between them lie in
the band or, between the windows, in the gap about the longitude.  With the waves in the tunnels
this gives two triangles that avoid the far points, so the corners of neighbouring windows have
one level, and so have all, as the slope is prime to the number of strands.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_window_square`: the square at the meridian.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.level_firstCorner_eq`: one level.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {L : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube L} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

omit [RiemannSurface S] in
/-- A curve of slots at an angle of the longitude. -/
theorem IsFractionalSystem.apply_exp {N : ℤ} {Ls : ℤ → ℝ → ℝ}
    (E : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η Ls γ) (x : ℝ) :
    ι (γ (Circle.exp (x / q))) =
      torusPoint T x (stackedLevel N a₀ δ₀ (angleStrands σ Ls) x) := by
  rw [E.curve.apply_eq, ((E.strands.isAngleStrands E.frame E.injective).isSlopeLevel
    E.frame.pos E.frame.le_one).torusLoop_exp,
    mul_div_cancel₀ _ (by exact_mod_cast E.strands.pos.ne')]

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (Pf : IsFarPicture F cs Q K C circ lo hi ch qf z p R) (G : IsFarGap T φT ι F σ (K ∪ C) R η)

include D

omit [RiemannSurface S] in
/-- At the corner of a window the two angles differ by the turns before it. -/
theorem stackedLevel_corner (w : ℤ) :
    stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))
        (a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) + ((-(m * (w - 1)) : ℤ) : ℝ) * (2 * π) =
      stackedLevel n a₀ δ₀ (angleStrands σ fun j θ => b + turnLevel q n ε j θ)
        (a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) := by
  obtain ⟨hθ, hW⟩ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ _ := D.cornerHeight_spec
  have habs : |cornerHeight m a c| ≤ 3 / 4 :=
    abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have W := D.first.frame
  rw [IsAngleStrands.stackedLevel_band W.pos W.le_one w (habs.trans (by norm_num)),
    IsAngleStrands.stackedLevel_band W.pos W.le_one w (habs.trans (by norm_num)),
    angleStrands_middle habs, angleStrands_middle habs]
  have e : twistLevel q n m a ε (b + c) ((n + q * m) * w) (cornerHeight m a c) =
      b + turnLevel q n ε (n * w) (cornerHeight m a c) + ((m * (w - 1) : ℤ) : ℝ) * (2 * π) := by
    rw [twistLevel, hW, show (n + q * m) * w = n * w + (m * w) * q by ring,
      turnLevel_add_mul D.first.strands.pos]
    push_cast
    ring
  rw [e, angle_add_int_mul W]
  push_cast
  ring

omit [RiemannSurface S] in
/-- Between two windows both curves are at one slot, translated by `c`. -/
theorem stackedLevel_between {w : ℤ} {x : ℝ}
    (h₁ : a₀ + (w - 1) * (2 * π) + δ₀ * (7 / 8) ≤ x) (h₂ : x ≤ a₀ + w * (2 * π) - δ₀ * (7 / 8)) :
    stackedLevel n a₀ δ₀ (angleStrands σ fun j θ => b + turnLevel q n ε j θ) x =
        b + slotLevel q ε (n * (w - 1)) ∧
      stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c))) x +
          ((-(m * (w - 1)) : ℤ) : ℝ) * (2 * π) = b + c + slotLevel q ε (n * (w - 1)) := by
  have hπ := Real.pi_gt_three
  have hδ := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have key : ∀ {N : ℤ} {b' : ℝ} {Ls : ℤ → ℝ → ℝ}, IsBandStrands q N ε b' Ls →
      stackedLevel N a₀ δ₀ (angleStrands σ Ls) x = b' + slotLevel q ε (N * (w - 1)) := by
    intro N b' Ls hL
    rcases lt_or_ge (x - a₀ - ((w - 1 : ℤ) : ℝ) * (2 * π)) π with hlt | hge
    · have hθ : -(x - a₀ - ((w - 1 : ℤ) : ℝ) * (2 * π)) / δ₀ ≤ -(7 / 8) :=
        (div_le_iff₀ hδ).2 (by push_cast; linarith)
      conv_lhs => rw [show x = a₀ + ((w - 1 : ℤ) : ℝ) * (2 * π) +
        (x - a₀ - ((w - 1 : ℤ) : ℝ) * (2 * π)) by ring]
      rw [IsAngleStrands.stackedLevel_eq ⟨by push_cast; linarith, hlt⟩, angleStrands,
        heightCutoff_of_ge (by norm_num) (le_abs'.2 (Or.inl hθ)), hL.left _ _
          (hθ.trans (by norm_num))]
      ring
    · have hθ : 7 / 8 ≤ -(x - a₀ - w * (2 * π)) / δ₀ := (le_div_iff₀ hδ).2 (by linarith)
      push_cast at hge
      conv_lhs => rw [show x = a₀ + (w : ℝ) * (2 * π) + (x - a₀ - w * (2 * π)) by ring]
      rw [IsAngleStrands.stackedLevel_eq ⟨by linarith, by nlinarith⟩, angleStrands,
        heightCutoff_of_ge (by norm_num) (le_abs.2 (Or.inl hθ)),
        hL.right _ _ (le_trans (by norm_num) hθ), show N * w - N = N * (w - 1) by ring]
      ring
  refine ⟨key D.first.strands, ?_⟩
  rw [key D.second.strands, show (n + q * m) * (w - 1) = n * (w - 1) + (m * (w - 1)) * q by ring,
    slotLevel_add_mul D.first.strands.pos]
  push_cast
  ring

include Pf G

omit [RiemannSurface S] in
/-- **The square at the meridian**: from the corner of the window `w` the segments between the
two curves, up to the core of a window `v` next to it, avoid the picture. -/
theorem exists_window_square (hι : Topology.IsEmbedding ι) (w : ℤ) {v : ℤ}
    (hv : v = w ∨ v = w - 1) :
    ∃ f : ℝ × ℝ → S, ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, f (0, τ) = f (0, 0)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f (x, 0) ∈ range γ ∧ f (x, 1) ∈ range δ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, f (1, τ) ∈ range (F.core F.μ)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f r ∉ K ∪ C) ∧
      f (0, 0) = γ (Circle.exp ((a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) / q)) ∧
      f (1, 1) = δ (Circle.exp ((a₀ + v * (2 * π)) / q)) ∧
      f (1, 0) = γ (Circle.exp ((a₀ + v * (2 * π)) / q)) := by
  have : Nonempty S := ⟨γ 1⟩
  have hπ := Real.pi_gt_three
  have hδ := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have hq := D.first.strands.pos
  set Λ₁ := stackedLevel n a₀ δ₀ (angleStrands σ fun j θ => b + turnLevel q n ε j θ)
  set Λ₂ : ℝ → ℝ := fun x => stackedLevel (n + q * m) a₀ δ₀
    (angleStrands σ (twistLevel q n m a ε (b + c))) x + ((-(m * (w - 1)) : ℤ) : ℝ) * (2 * π)
  set xc := a₀ + w * (2 * π) - δ₀ * cornerHeight m a c with hxc
  set x₁ := a₀ + v * (2 * π) with hx₁
  set X : ℝ → ℝ := fun s => (1 - s) * xc + s * x₁ with hX
  set Θ : ℝ × ℝ → ℝ := fun r => (1 - r.2) * Λ₁ (X r.1) + r.2 * Λ₂ (X r.1) with hΘ
  obtain ⟨hc1, hc2⟩ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) := D.cornerHeight_spec.1
  have hin : ∀ s ∈ Icc (0 : ℝ) 1,
      X s ∈ Icc (a₀ + (w - 1) * (2 * π)) (a₀ + w * (2 * π)) := by
    intro s hs
    have h0 : xc ∈ Icc (a₀ + (w - 1) * (2 * π)) (a₀ + w * (2 * π)) :=
      ⟨by rw [hxc]; nlinarith, by rw [hxc]; nlinarith⟩
    have h1 : x₁ ∈ Icc (a₀ + (w - 1) * (2 * π)) (a₀ + w * (2 * π)) := by
      rcases hv with rfl | rfl <;> constructor <;> simp only [hx₁] <;> push_cast <;> linarith
    exact (convex_Icc _ _) h0 h1 (by linarith [hs.2]) hs.1 (by ring)
  have hex : ∀ r : ℝ × ℝ, r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      ∃ y, ι y = torusPoint T (X r.1) (Θ r) ∧ y ∉ K ∪ C := by
    rintro ⟨s, τ⟩ ⟨hs, hτ⟩
    obtain ⟨l₁, l₂⟩ := hin s hs
    -- over a window the point is one of the band
    have hband : ∀ i : ℤ, |X s - a₀ - i * (2 * π)| < δ₀ * (7 / 8) →
        ∃ y, ι y = torusPoint T (X s) (Θ (s, τ)) ∧ y ∉ K ∪ C := by
      intro i hi
      set θ := -(X s - a₀ - i * (2 * π)) / δ₀ with hθ
      have hθ7 : |θ| < 7 / 8 := by
        rw [hθ, abs_div, abs_neg, abs_of_pos hδ, div_lt_iff₀ hδ]
        linarith
      obtain ⟨u, hu⟩ := exists_band_torusPoint D.first.frame (hθ7.trans (by norm_num))
        (Θ (s, τ))
      refine ⟨_, hu.trans (torusPoint_eq_iff.2 ⟨⟨-i, ?_⟩, 0, by simp⟩),
        Pf.strip F.μ (u, θ) hθ7.le⟩
      rw [hθ, mul_div_cancel₀ _ hδ.ne']
      push_cast
      ring
    rcases lt_or_ge (X s) (a₀ + (w - 1) * (2 * π) + δ₀ * (7 / 8)) with h₁ | h₁
    · refine hband (w - 1) (abs_lt.2 ⟨?_, ?_⟩) <;> push_cast <;> nlinarith
    rcases lt_or_ge (a₀ + w * (2 * π) - δ₀ * (7 / 8)) (X s) with h₂ | h₂
    · refine hband w (abs_lt.2 ⟨?_, ?_⟩) <;> nlinarith
    -- between the windows it is in the gap
    obtain ⟨e₁, e₂⟩ := D.stackedLevel_between h₁ h₂
    obtain ⟨m₁, m₂⟩ := slotLevel_mem hq D.width_pos (n * (w - 1))
    set k : ℤ := n * (w - 1) / q
    set c' := Θ (s, τ) - k * (2 * π) with hc'
    have hΘ' : Θ (s, τ) = b + slotLevel q ε (n * (w - 1)) + τ * c := by
      simp only [hΘ, Λ₁, Λ₂, e₁, e₂]
      ring
    have hgap : |c' - F.s₀| < η := by
      rw [abs_lt, hc', hΘ']
      constructor <;> nlinarith [D.radius_lt, D.lt_gap, D.neg, hτ.1, hτ.2, G.pos]
    obtain ⟨η', P, hle, hP⟩ := G.exists_band
    have hη : 0 < η' := hP.pos
    have hP' : ι (P (X s, (c' - F.s₀) / η')) = torusPoint T (X s) c' := by
      refine (hP.level_parallel _ ?_).trans ?_
      · rw [abs_div, abs_of_pos hη, div_lt_one hη]
        exact hgap.trans_le hle
      · rw [mul_div_cancel₀ _ hη.ne', add_sub_cancel]
        rfl
    exact ⟨_, hP'.trans (torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, -k, by rw [hc']; push_cast; ring⟩),
      fun h => G.avoid (X s) c' hgap _ h hP'⟩
  choose! f hf hfK using hex
  have heq : ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ y,
      ι y = torusPoint T (X r.1) (Θ r) → f r = y := fun r hr y hy =>
    hι.injective ((hf r hr).trans hy.symm)
  have hfc : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine hι.isInducing.continuousOn_iff.2 (ContinuousOn.congr (Continuous.continuousOn ?_)
      fun r hr => hf r hr)
    have hΛ₁ : Continuous Λ₁ := ((D.first.strands.isAngleStrands D.first.frame
      D.first.injective).isSlopeLevel hδ hδ1).contDiff.continuous
    have hΛ₂ : Continuous Λ₂ := (((D.second.strands.isAngleStrands D.first.frame
      D.first.injective).isSlopeLevel hδ hδ1).contDiff.continuous).add continuous_const
    have hXc : Continuous fun r : ℝ × ℝ => X r.1 := by simp only [hX]; fun_prop
    exact continuous_torusPoint.comp (hXc.prodMk
      (((continuous_const.sub continuous_snd).mul (hΛ₁.comp hXc)).add
        (continuous_snd.mul (hΛ₂.comp hXc))))
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hγ : ∀ x ∈ Icc (0 : ℝ) 1, f (x, 0) = γ (Circle.exp (X x / q)) := fun x hx =>
    heq _ ⟨hx, I0⟩ _ ((D.first.apply_exp _).trans (by simp [hΘ, Λ₁]))
  have hδ' : ∀ x ∈ Icc (0 : ℝ) 1, f (x, 1) = δ (Circle.exp (X x / q)) := fun x hx =>
    heq _ ⟨hx, I1⟩ _ ((D.second.apply_exp _).trans (torusPoint_eq_iff.2
      ⟨⟨0, by simp⟩, m * (w - 1), by simp [hΘ, Λ₂]⟩))
  refine ⟨f, hfc, fun τ hτ => ?_, fun x hx => ⟨⟨_, (hγ x hx).symm⟩, ⟨_, (hδ' x hx).symm⟩⟩,
    fun τ hτ => ?_, hfK, (hγ 0 I0).trans (by simp [hX]), (hδ' 1 I1).trans (by simp [hX]),
    (hγ 1 I1).trans (by simp [hX])⟩
  · refine heq _ ⟨I0, hτ⟩ _ ((hf _ ⟨I0, I0⟩).trans ?_)
    have : Λ₂ xc = Λ₁ xc := D.stackedLevel_corner w
    simp [hΘ, hX, this]
    exact congrArg _ (by ring)
  · refine ⟨Circle.exp (Θ (1, τ)), (heq _ ⟨I1, hτ⟩ _ ?_).symm⟩
    rw [F.core_exp, D.first.frame.level_band _ (by simp), D.first.frame.angle_zero]
    exact torusPoint_eq_iff.2 ⟨⟨-v, by simp [hX, hx₁]⟩, 0, by simp⟩

omit [RiemannSurface S] in
omit Pf G in
/-- The residue of a window. -/
theorem exists_residue (v : ℤ) : ∃ k : Fin q,
    strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) ∧
      strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have h0 := Int.emod_nonneg (n * v) hq.ne'
  have h1 := Int.emod_lt_of_pos (n * v) hq
  refine ⟨⟨(n * v % q).toNat, by omega⟩, ?_, ?_⟩ <;> simp only [Int.toNat_of_nonneg h0]
  · have := D.first.exp_window_eq (n := v) (l := -(n * v / q)) (j := n * v % q)
      (by rw [Int.emod_def]; ring) a₀
    simp only [strandParam, mul_zero, sub_zero]
    exact this.symm
  · have := D.second.exp_window_eq (n := v) (l := -(n * v / q) - m * v) (j := n * v % q)
      (by rw [Int.emod_def]; ring) a₀
    simp only [strandParam, mul_zero, sub_zero]
    exact this.symm

omit [RiemannSurface S] [TopologicalSpace Y] [ChartedSpace E3 Y] in
omit D G in
/-- **The square in a tunnel**: the segments between the waves from their crossing to the core. -/
theorem exists_tunnel_square {j : Fin (t + 1)} (hj : j ≠ F.μ) :
    ∃ f : ℝ × ℝ → S, ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, f (0, τ) = f (0, 0)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f (x, 0) ∈ range (shiftedFamily F φ γ j) ∧
        f (x, 1) ∈ range (fractionalFamily F δ j)) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, f (1, τ) ∈ range (F.core j)) ∧
      (∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f r ∉ K ∪ C) ∧
      f (0, 0) = shiftedFamily F φ γ j (Circle.exp (cornerAngle φ)) ∧
      f (1, 1) = fractionalFamily F δ j (Circle.exp π) ∧
      f (1, 0) = shiftedFamily F φ γ j (Circle.exp (π - φ)) := by
  set sA := cornerAngle φ
  set P₁ : ℝ → ℝ := fun x => sA + x * (π - φ - sA) with hP₁
  set P₂ : ℝ → ℝ := fun x => sA + x * (π - sA) with hP₂
  set H : ℝ × ℝ → ℝ := fun r =>
    (1 - r.2) * shiftHeight φ (P₁ r.1) + r.2 * translateHeight (P₂ r.1) with hH
  set f : ℝ × ℝ → S := fun r => F.band j ((1 - r.2) * P₁ r.1 + r.2 * P₂ r.1, H r) with hf
  have hsh := (shiftHeight_spec φ).1.continuous
  have htr := translateHeight_spec.1.continuous
  have hsA : translateHeight sA = shiftHeight φ sA := by
    obtain ⟨B, -, hB⟩ := exists_translateHeight_sub_shiftHeight φ
    have := hB sA
    rwa [sub_self, Real.sin_zero, mul_zero, sub_eq_zero] at this
  have h0 : ∀ τ : ℝ, f (0, τ) = F.band j (sA, shiftHeight φ sA) := fun τ => by
    simp only [hf, hH, hP₁, hP₂, zero_mul, add_zero, hsA]
    congr 2 <;> ring
  have hγ : ∀ x, f (x, 0) = shiftedFamily F φ γ j (Circle.exp (P₁ x)) := fun x => by
    rw [shiftedFamily_exp φ γ hj]
    simp [hf, hH]
  have hδ : ∀ x, f (x, 1) = fractionalFamily F δ j (Circle.exp (P₂ x)) := fun x => by
    rw [fractionalFamily_exp δ hj]
    simp [hf, hH]
  have e₁ : P₁ 1 = π - φ := by simp [hP₁]
  have e₂ : P₂ 1 = π := by simp [hP₂]
  refine ⟨f, ((F.isBand j).contMDiff.continuous.comp (by simp only [hH, hP₁, hP₂]; fun_prop)
    ).continuousOn, fun τ _ => (h0 τ).trans (h0 0).symm,
    fun x _ => ⟨⟨_, (hγ x).symm⟩, ⟨_, (hδ x).symm⟩⟩, fun τ _ => ?_, fun r hr => Pf.strip j _ ?_,
    ?_, (hδ 1).trans (by rw [e₂]), (hγ 1).trans (by rw [e₁])⟩
  · refine ⟨Circle.exp ((1 - τ) * P₁ 1 + τ * P₂ 1), ?_⟩
    rw [F.core_exp]
    simp only [hf, hH, e₁, e₂]
    simp [shiftHeight, translateHeight]
  · obtain ⟨-, h1, h2⟩ := hr
    have := abs_le.1 ((shiftHeight_spec φ).2.2 (P₁ r.1))
    have := abs_le.1 (translateHeight_spec.2.2 (P₂ r.1))
    exact abs_le.2 ⟨by simp only [hH]; nlinarith, by simp only [hH]; nlinarith⟩
  · rw [h0, shiftedFamily_exp φ γ hj]

variable [Nonempty S]

/-- **The triangle from the corner of a window** to the cores of a window next to it avoids the
far points. -/
theorem exists_cornerTriangle (hι : Topology.IsEmbedding ι) (w : ℤ) {v : ℤ}
    (hv : v = w ∨ v = w - 1) {k : Fin q}
    (hk : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q))
    (hk' : strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 =
      Circle.exp ((a₀ + v * (2 * π)) / q)) :
    ∃ ψ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * w)).1 (D.secondCorner k).1 (D.thirdCorner k).1,
      ∀ x ∈ insert p (z : Set S), IsTriangleMultiplicity x ψ 0 := by
  classical
  obtain ⟨g, hgc, hg0, hgab, hgcore, hgK, g00, g11, g10⟩ := D.exists_window_square Pf G hι w hv
  choose f hfc hf0 hfab hfcore hfK f00 f11 f10 using
    fun j : {j : Fin (t + 1) // j ≠ F.μ} =>
      exists_tunnel_square (φ := φ) (γ := γ) (δ := δ) Pf j.2
  set h : Fin (t + 1) → ℝ × ℝ → S := fun j => if e : j = F.μ then g else f ⟨j, e⟩ with hh
  have hμ : h F.μ = g := dif_pos rfl
  have hne : ∀ j (e : j ≠ F.μ), h j = f ⟨j, e⟩ := fun j e => dif_neg e
  have hK : ∀ x ∈ insert p (z : Set S), x ∈ K := fun x hx => by
    rcases hx with rfl | hx
    exacts [Pf.far.subset Pf.base_mem, Pf.far.subset (Pf.subset hx)]
  have hoff : ∀ x ∈ insert p (z : Set S), ∀ i j, x ∉ range (families F φ γ δ i j) :=
    fun x hx i j hm => by
      rcases hx with rfl | hx
      exacts [D.base_notMem Pf G i (mem_iUnion.2 ⟨j, hm⟩),
        D.far_notMem Pf G (Pf.subset hx) i (mem_iUnion.2 ⟨j, hm⟩)]
  obtain ⟨ψ, hψ⟩ := exists_coneTriangle (a := range ∘ shiftedFamily F φ γ)
    (b := range ∘ fractionalFamily F δ) (c := range ∘ F.core) h
    (fun j => by rcases eq_or_ne j F.μ with rfl | e; exacts [hμ ▸ hgc, hne j e ▸ hfc _])
    (fun j => by rcases eq_or_ne j F.μ with rfl | e; exacts [hμ ▸ hg0, hne j e ▸ hf0 _])
    (fun j x hx => by
      rcases eq_or_ne j F.μ with rfl | e
      · rw [hμ, comp_apply, shiftedFamily_self]
        exact (hgab x hx).1
      · rw [hne j e]
        exact (hfab ⟨j, e⟩ x hx).1)
    (fun j x hx => by
      rcases eq_or_ne j F.μ with rfl | e
      · rw [hμ, comp_apply, fractionalFamily_self]
        exact (hgab x hx).2
      · rw [hne j e]
        exact (hfab ⟨j, e⟩ x hx).2)
    (fun j τ hτ => by
      rcases eq_or_ne j F.μ with rfl | e
      · rw [hμ]; exact hgcore τ hτ
      · rw [hne j e]; exact hfcore ⟨j, e⟩ τ hτ)
    (fun x hx j => ⟨hoff x hx 1 j, hoff x hx 2 j, hoff x hx 3 j⟩)
    (fun j r hr hm => by
      rcases eq_or_ne j F.μ with rfl | e
      · exact hgK r hr (hμ ▸ Or.inl (hK _ hm))
      · exact hfK ⟨j, e⟩ r hr (hne j e ▸ Or.inl (hK _ hm)))
  have ex : (SymmetricProductSpace.mk fun j => h j (0, 0)) = (D.firstCorner (n * w)).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | e
    · rw [hμ, g00, shiftedFamily_self, cornerTuple, update_self, cornerParam, strandParam]
      have := D.first.exp_window_eq (n := w) (l := 0) (j := n * w) (by ring)
        (a₀ - δ₀ * cornerHeight m a c)
      rw [add_sub_right_comm a₀, add_sub_right_comm a₀, this]
    · rw [hne j e, f00 ⟨j, e⟩, cornerTuple, update_of_ne e]
  have ey : (SymmetricProductSpace.mk fun j => h j (1, 1)) = (D.secondCorner k).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | e
    · rw [hμ, g11, fractionalFamily_self, spiralCorner, update_self, hk']
    · rw [hne j e, f11 ⟨j, e⟩, spiralCorner, update_of_ne e]
  have ev : (SymmetricProductSpace.mk fun j => h j (1, 0)) = (D.thirdCorner k).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
    rcases eq_or_ne j F.μ with rfl | e
    · rw [hμ, g10, shiftedFamily_self, update_self, hk]
    · rw [hne j e, f10 ⟨j, e⟩, update_of_ne e]
  clear_value h
  rw [← ex, ← ey, ← ev]
  exact ⟨ψ, hψ⟩

variable {hp : ∀ i, p ∉ circleSet (families F φ γ δ i)}
  {A : ∀ i j, (D.quadruple p hp).Generator i j → ℚ}

/-- The triangle of a corner gives the level of the third corner. -/
theorem level_thirdCorner_eq (hι : Topology.IsEmbedding ι)
    (hA : (D.quadruple p hp).IsLevelSystem z A) (w : ℤ) {v : ℤ} (hv : v = w ∨ v = w - 1)
    {k : Fin q} (hk : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q))
    (hk' : strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 =
      Circle.exp ((a₀ + v * (2 * π)) / q)) :
    A 1 3 (D.thirdCorner k) = A 1 2 (D.firstCorner (n * w)) + A 2 3 (D.secondCorner k) := by
  obtain ⟨ψ, hψ⟩ := D.exists_cornerTriangle Pf G hι w hv hk hk'
  refine HS.level_eq_of_avoids (Q := D.quadruple p hp) (u := z) (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) ψ (fun i l => ?_) (fun x hx => hψ x (Or.inr hx))
    (Finset.Subset.refl z) hA
  have hw0 := hψ p (mem_insert p _)
  refine ⟨fun hl => ?_, fun hl => hl ▸ hw0⟩
  exact (existsUnique_isTriangleMultiplicity (fun j h => hp 1 (mem_iUnion.2 ⟨j, h⟩))
    (fun j h => hp 2 (mem_iUnion.2 ⟨j, h⟩)) (fun j h => hp 3 (mem_iUnion.2 ⟨j, h⟩)) ψ).unique
    hl hw0

/-- **The first corners have one level.** -/
theorem level_firstCorner_eq (hι : Topology.IsEmbedding ι)
    (hA : (D.quadruple p hp).IsLevelSystem z A) (i j : ℤ) :
    A 1 2 (D.firstCorner i) = A 1 2 (D.firstCorner j) := by
  have step : ∀ w : ℤ, A 1 2 (D.firstCorner (n * w)) = A 1 2 (D.firstCorner (n * (w + 1))) := by
    intro w
    obtain ⟨k, hk, hk'⟩ := D.exists_residue w
    linarith [D.level_thirdCorner_eq Pf G hι hA w (Or.inl rfl) hk hk',
      D.level_thirdCorner_eq Pf G hι hA (w + 1) (Or.inr (by ring)) hk hk']
  have hall : ∀ w : ℤ, A 1 2 (D.firstCorner (n * w)) = A 1 2 (D.firstCorner (n * 0)) := fun w => by
    induction w using Int.induction_on with
    | zero => rfl
    | succ w ih => rw [← step, ih]
    | pred w ih => rw [step, sub_add_cancel, ih]
  have key : ∀ i, A 1 2 (D.firstCorner i) = A 1 2 (D.firstCorner (n * 0)) := fun i => by
    obtain ⟨w, l, rfl⟩ :=
      (D.first.strands.isAngleStrands D.first.frame D.first.injective).exists_window i
    rw [D.firstCorner_add_mul, hall]
  rw [key i, key j]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
