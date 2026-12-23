/-
The corners of the windows of a twisted system and their turns.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ProductDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedClosure
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductCorners

/-!
# The windows of a twisted system

The corner of the waves and translates in the window `w` lies on the strands of index `n w` and
`(n + q m) w`, whose levels there differ by `m (w - 1)` turns; the corners with the cores in the
window `V` lie on the strands of index `(n + q m) V` and `n V`.  At the tops in the tunnels the
lifts of the map to the circle agree.  So with the products of degree zero these corners form a
window product, and a small triangle from a generator with `ℓ` turns at the window `w` gives the
matched generator the index `n (w - 1) - q ℓ`, which does not depend on `m`.

## Main definitions

* `KnotFloer.SurgeryFormula.IsTwistedSystem.windowResidue`: the residue of a window.
* `KnotFloer.SurgeryFormula.secondAngles`, `coreAngles`, `cornerAngles`: angles of the corners.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isMeridianLift`: the lifts along the three families.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isWindowProduct`: the windows form a window product.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.degreeAt_small`: the degree at a matched generator.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ}

/-- The angles on the second curves of the second corner of the window `V`. -/
def secondAngles (F : WindingFrame S (t + 1)) (a₀ : ℝ) (q : ℕ) (V : ℤ) : Fin (t + 1) → ℝ :=
  update (fun _ => π) F.μ ((a₀ + V * (2 * π)) / q)

/-- The angles on the cores of the second corner of the window `V`: at the meridian the level of
its strand. -/
def coreAngles (F : WindingFrame S (t + 1)) (q : ℕ) (n : ℤ) (m a : ℕ) (ε b : ℝ) (V : ℤ) :
    Fin (t + 1) → ℝ :=
  update (fun _ => π) F.μ (b + slotLevel q ε ((n + q * m) * V) - π * (2 * a + 1))

/-- The angles of the first corner of the window `w`, on both families. -/
def cornerAngles (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (q m a : ℕ) (c φ : ℝ) (w : ℤ) :
    Fin (t + 1) → ℝ :=
  update (fun _ => cornerAngle φ) F.μ ((a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) / q)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {R : ℝ × ℝ → ℝ} {Hγ Hδ : ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {p : S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] [Nonempty S] in
/-- *The residue of a window*: that of its strand. -/
def windowResidue (V : ℤ) : Fin q :=
  ⟨(n * V % q).toNat, by
    have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
    have h0 := Int.emod_nonneg (n * V) hq.ne'
    have h1 := Int.emod_lt_of_pos (n * V) hq
    omega⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Windows one period apart have one residue. -/
theorem windowResidue_add_mul (V i : ℤ) : D.windowResidue (V + q * i) = D.windowResidue V := by
  ext
  simp only [windowResidue, mul_add, ← mul_assoc]
  rw [mul_comm n q, mul_assoc, Int.add_mul_emod_self_left]

omit [RiemannSurface S] [Nonempty S] in
/-- The strands of the residue at the angles of its window. -/
theorem strandParam_windowResidue (V : ℤ) :
    strandParam a₀ δ₀ q n (D.windowResidue V : ℕ) 0 =
        Circle.exp ((a₀ + V * (2 * π)) / q) ∧
      strandParam a₀ δ₀ q (n + q * m) (D.windowResidue V : ℕ) 0 =
        Circle.exp ((a₀ + V * (2 * π)) / q) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have e : ((D.windowResidue V : ℕ) : ℤ) = n * V % q :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  simp only [e, strandParam, mul_zero, sub_zero]
  refine ⟨(D.first.exp_window_eq (n := V) (l := -(n * V / q)) (j := n * V % q) ?_ a₀).symm,
    (D.second.exp_window_eq (n := V) (l := -(n * V / q) - m * V) (j := n * V % q) ?_ a₀).symm⟩ <;>
  · rw [Int.emod_def]
    ring

omit [RiemannSurface S] [TopologicalSpace Y] [ChartedSpace E3 Y] [Nonempty S] in
omit D in
/-- **The lifts** along the three upper families have the slopes as degrees at the meridian. -/
theorem isMeridianLift (hM : IsBandLifts F M)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) :
    IsMeridianLift F.map (shiftedFamily F φ γ) F.μ n
        (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ) ∧
      IsMeridianLift F.map (fractionalFamily F δ) F.μ (n + q * m)
        (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) ∧
      IsMeridianLift F.map F.core F.μ 1 (fun k s => M k (s, 0)) := by
  refine ⟨⟨fun k => ?_, fun k s => ?_⟩, ⟨fun k => ?_, fun k s => ?_⟩, ⟨fun k => ?_, fun k s => ?_⟩⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, shiftedFamily_self]
      exact hγ.isLift
    · rw [update_of_ne hk]
      exact ⟨(hM.continuous k).comp (continuous_id.prodMk (shiftHeight_spec φ).1.continuous),
        fun s => by rw [hM.lift, shiftedFamily_exp φ γ hk]⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · simp only [update_self, if_pos, hγ.degree]
    · simp [hM.period, hk, (shiftHeight_spec φ).2.1 s]
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, fractionalFamily_self]
      exact hδ.isLift
    · rw [update_of_ne hk]
      exact ⟨(hM.continuous k).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
        fun s => by rw [hM.lift, fractionalFamily_exp δ hk]⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · simp only [update_self, if_pos, hδ.degree]
    · simp [hM.period, hk, translateHeight_spec.2.1 s]
  · exact ⟨(hM.continuous k).comp (continuous_id.prodMk continuous_const),
      fun s => by rw [hM.lift, F.core_exp]⟩
  · rw [hM.period]
    split_ifs <;> simp

omit [RiemannSurface S] [Nonempty S] in
/-- **The second corner of a window** by its angles, whose lifts have equal sums. -/
theorem secondCorner_window
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) (V : ℤ) :
    SymmetricProductSpace.mk (fun k => fractionalFamily F δ k
        (Circle.exp (secondAngles F a₀ q V k))) = (D.secondCorner (D.windowResidue V)).1 ∧
      SymmetricProductSpace.mk (fun k => F.core k
        (Circle.exp (coreAngles F q n m a ε (b + c) V k))) =
          (D.secondCorner (D.windowResidue V)).1 ∧
      ∑ k, M k (coreAngles F q n m a ε (b + c) V k, 0) =
        ∑ k, update (fun k s => M k (s, translateHeight s)) F.μ Hδ k (secondAngles F a₀ q V k) := by
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  have hL : twistLevel q n m a ε (b + c) ((n + q * m) * V) 0 =
      b + c + slotLevel q ε ((n + q * m) * V) - π * (2 * a + 1) :=
    twistLevel_middle ⟨by norm_num, by norm_num⟩
  have hpt : δ (Circle.exp ((a₀ + V * (2 * π)) / q)) =
      F.band F.μ (b + c + slotLevel q ε ((n + q * m) * V) - π * (2 * a + 1), 0) := by
    have h := D.second.exp_window_eq (n := V) (l := 0) (j := (n + q * m) * V) (by ring) a₀
    rw [h, ← hL, ← D.second.apply_strandParam _ h0]
    simp [strandParam]
  have hk : ∀ k, k ≠ F.μ → fractionalFamily F δ k (Circle.exp π) = F.core k (Circle.exp π) :=
    fun k hk => by rw [fractionalFamily_exp δ hk, F.core_exp]; simp [translateHeight]
  have h₂ : SymmetricProductSpace.mk (fun k => fractionalFamily F δ k
      (Circle.exp (secondAngles F a₀ q V k))) = (D.secondCorner (D.windowResidue V)).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg _ ?_)
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [secondAngles, update_self, spiralCorner, update_self,
        (D.strandParam_windowResidue V).2]
    · rw [secondAngles, update_of_ne hk, spiralCorner, update_of_ne hk]
  refine ⟨h₂, ?_, Finset.sum_congr rfl fun k _ => ?_⟩
  · refine Eq.trans ?_ h₂
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    rcases eq_or_ne k F.μ with rfl | hk'
    · rw [coreAngles, update_self, secondAngles, update_self, fractionalFamily_self, F.core_exp,
        hpt]
    · rw [coreAngles, update_of_ne hk', secondAngles, update_of_ne hk', hk k hk']
  · rcases eq_or_ne k F.μ with rfl | hk'
    · simp only [coreAngles, secondAngles, update_self]
      have := hδ.window V 0 h0
      rw [mul_zero, sub_zero, hL] at this
      rw [this]
    · simp only [coreAngles, secondAngles, update_of_ne hk']
      simp [translateHeight]

omit [RiemannSurface S] [Nonempty S] in
/-- **The first corner of a window** by its angles: the second lifts sum to `m (w - 1)` turns more
than the first. -/
theorem firstCorner_window (hM : IsBandLifts F M)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) (w : ℤ) :
    SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k
        (Circle.exp (cornerAngles F a₀ δ₀ q m a c φ w k))) = (D.firstCorner (n * w)).1 ∧
      SymmetricProductSpace.mk (fun k => fractionalFamily F δ k
        (Circle.exp (cornerAngles F a₀ δ₀ q m a c φ w k))) = (D.firstCorner (n * w)).1 ∧
      ∑ k, update (fun k s => M k (s, translateHeight s)) F.μ Hδ k
          (cornerAngles F a₀ δ₀ q m a c φ w k) -
        ∑ k, update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ k
          (cornerAngles F a₀ δ₀ q m a c φ w k) = (m * (w - 1) : ℤ) * (2 * π) := by
  obtain ⟨hh, hW⟩ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ _ := D.cornerHeight_spec
  have habs : |cornerHeight m a c| ≤ 3 / 4 :=
    abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have e : twistLevel q n m a ε (b + c) ((n + q * m) * w) (cornerHeight m a c) =
      b + turnLevel q n ε (n * w) (cornerHeight m a c) + ((m * (w - 1) : ℤ) : ℝ) * (2 * π) := by
    rw [twistLevel, hW, show (n + q * m) * w = n * w + (m * w) * q by ring,
      turnLevel_add_mul D.first.strands.pos]
    push_cast
    ring
  have eγ : γ (Circle.exp ((a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) / q)) =
      F.band F.μ (b + turnLevel q n ε (n * w) (cornerHeight m a c), cornerHeight m a c) := by
    have h := D.first.exp_window_eq (n := w) (l := 0) (j := n * w) (by ring)
      (a₀ - δ₀ * cornerHeight m a c)
    rw [add_sub_right_comm a₀, h, ← D.first.apply_strandParam _ habs]
    simp [strandParam, add_sub_right_comm]
  have eδ : δ (Circle.exp ((a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) / q)) =
      F.band F.μ (b + turnLevel q n ε (n * w) (cornerHeight m a c), cornerHeight m a c) := by
    have h := D.second.exp_window_eq (n := w) (l := 0) (j := (n + q * m) * w) (by ring)
      (a₀ - δ₀ * cornerHeight m a c)
    rw [add_sub_right_comm a₀, h, ← (F.isBand F.μ).periodic_int (m * (w - 1))
      (b + turnLevel q n ε (n * w) (cornerHeight m a c)) (cornerHeight m a c), ← e,
      ← D.second.apply_strandParam _ habs]
    simp [strandParam, add_sub_right_comm]
  have hsA : translateHeight (cornerAngle φ) = shiftHeight φ (cornerAngle φ) := by
    obtain ⟨B, -, hB⟩ := exists_translateHeight_sub_shiftHeight φ
    have := hB (cornerAngle φ)
    rwa [sub_self, Real.sin_zero, mul_zero, sub_eq_zero] at this
  have h₁ : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k
      (Circle.exp (cornerAngles F a₀ δ₀ q m a c φ w k))) = (D.firstCorner (n * w)).1 := by
    refine congrArg SymmetricProductSpace.mk (funext fun k => congrArg _ ?_)
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [cornerAngles, update_self, cornerTuple, update_self, cornerParam, strandParam]
      have := D.first.exp_window_eq (n := w) (l := 0) (j := n * w) (by ring)
        (a₀ - δ₀ * cornerHeight m a c)
      rw [add_sub_right_comm a₀, add_sub_right_comm a₀, this]
    · rw [cornerAngles, update_of_ne hk, cornerTuple, update_of_ne hk]
  refine ⟨h₁, ?_, ?_⟩
  · refine Eq.trans ?_ h₁
    refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [cornerAngles, update_self, fractionalFamily_self, shiftedFamily_self, eγ, eδ]
    · rw [cornerAngles, update_of_ne hk, fractionalFamily_exp δ hk, shiftedFamily_exp φ γ hk, hsA]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single F.μ]
    · simp only [cornerAngles, update_self]
      rw [hδ.window w _ habs, hγ.window w _ habs, e]
      have : ∀ (i : ℤ) (s θ : ℝ), M F.μ (s + i * (2 * π), θ) = M F.μ (s, θ) + i * (2 * π) := by
        intro i s θ
        induction i using Int.induction_on with
        | zero => simp
        | succ k ih =>
          have h := hM.period F.μ (s + (k : ℝ) * (2 * π)) θ
          simp only [Int.cast_natCast] at ih
          rw [if_pos rfl, ih] at h
          push_cast
          rw [show s + ((k : ℝ) + 1) * (2 * π) = s + k * (2 * π) + 2 * π by ring, h]
          ring
        | pred k ih =>
          have h := hM.period F.μ (s + (-(k : ℝ) - 1) * (2 * π)) θ
          rw [if_pos rfl, show s + (-(k : ℝ) - 1) * (2 * π) + 2 * π = s + -(k : ℝ) *
            (2 * π) by ring]
            at h
          push_cast at ih ⊢
          linarith
      rw [this]
      ring
    · intro k _ hk
      simp [cornerAngles, update_of_ne hk, hsA]
    · simp

/-- **The windows form a window product**, given the products of degree zero. -/
theorem isWindowProduct (hM : IsBandLifts F M)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hprod : ∀ w v, v = w ∨ v = w - 1 → ∃ Δa Δb Δc,
      HasArcs (shiftedFamily F φ γ) (fractionalFamily F δ) F.core p (D.firstCorner (n * w)).1
        (D.secondCorner (D.windowResidue v)).1 (D.thirdCorner (D.windowResidue v)).1 Δa Δb Δc 0 ∧
      Δb F.μ = cornerAngles F a₀ δ₀ q m a c φ w F.μ - secondAngles F a₀ q v F.μ ∧
      Δc F.μ = coreAngles F q n m a ε (b + c) v F.μ - (b + slotLevel q ε (n * v)) -
        (m * (w - 1) : ℤ) * (2 * π)) :
    IsWindowProduct F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core p F.μ F.map
      (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) (fun k s => M k (s, 0)) n q m
      (fun w => (D.firstCorner (n * w)).1) (fun V => (D.secondCorner (D.windowResidue V)).1)
      (fun V => (D.thirdCorner (D.windowResidue V)).1)
      (fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ) (secondAngles F a₀ q)
      (coreAngles F q n m a ε (b + c)) (fun V => b + slotLevel q ε (n * V)) := by
  obtain ⟨-, hl₃, hl₄⟩ := isMeridianLift (φ := φ) hM hγ hδ
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
  exact
  { map_first := F.map_lower
    lifts₃ := hl₃
    lifts₄ := hl₄
    pos := D.first.strands.pos
    coprime := D.first.strands.coprime
    slope_ne := fun h => by
      have h' := D.slope_lt
      rw [show n = -((q : ℤ) * m) by linarith, abs_neg] at h'
      exact (le_abs_self _).not_gt h'
    crosses₃₄ := D.crosses 2 3 (by decide)
    shift₁ := fun w i => ⟨by
        show (D.firstCorner (n * (w + q * i))).1 = _
        rw [show n * (w + q * i) = n * w + n * i * q by ring, D.firstCorner_add_mul], by
        simp only [cornerAngles, update_self]
        field_simp
        push_cast
        ring⟩
    shift₂ := fun V i => ⟨by rw [D.windowResidue_add_mul], by
        simp only [coreAngles, update_self]
        rw [show (n + q * m) * (V + q * i) = (n + q * m) * V + (n + q * m) * i * q by ring,
          slotLevel_add_mul D.first.strands.pos]
        ring, by
        simp only [secondAngles, update_self]
        field_simp
        push_cast
        ring⟩
    shift₃ := fun V i => ⟨by rw [D.windowResidue_add_mul], by
        rw [show n * (V + q * i) = n * V + n * i * q by ring,
          slotLevel_add_mul D.first.strands.pos]
        ring⟩
    start₃ := fun V => (D.secondCorner_window hδ V).1
    start₄ := fun V => (D.secondCorner_window hδ V).2.1
    turns₂ := fun V => (D.secondCorner_window hδ V).2.2
    product := hprod }

/-- **The degree at a matched generator**: a class from a generator of the first pair with `ℓ`
turns to the corner of the window `w` gives the index `n (w - 1) - q ℓ`. -/
theorem degreeAt_small (hM : IsBandLifts F M)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) {M₁ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ)) → ℤ}
    {x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ))}
    {y : SymmetricProductSpace S (t + 1)} {w : ℤ} {Δa Δb Δc : Fin (t + 1) → ℝ} {g ℓ : ℤ}
    (h : HasArcs F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p x.1
      (D.firstCorner (n * w)).1 y Δa Δb Δc g)
    (hℓ : ∑ k, update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ k
      (cornerAngles F a₀ δ₀ q m a c φ w k + Δb k) = ℓ * (2 * π)) :
    DegreeAt F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p F.μ
      (fun w => (D.firstCorner (n * w)).1) (fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ)
      (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q
      (fun w => (n + q * m) * (w - 1)) M₁ y (n * (w - 1) - q * ℓ) (M₁ x - g) := by
  obtain ⟨hl₂, hl₃, -⟩ := isMeridianLift (φ := φ) hM hγ hδ
  obtain ⟨h₁, h₂, hK⟩ := D.firstCorner_window hM hγ hδ w
  have := DegreeAt.of_hasArcs (M := M₁) (q := q) (F := fun w => (n + q * m) * (w - 1))
    (θ := fun w => (D.firstCorner (n * w)).1)
    (τ := fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ) F.isCurveFamily_lower
    D.isCurveFamily_first (D.isCurveFamily 2) F.map_lower hl₂.isLift hl₃.isLift h₁ h₂ rfl hK h hℓ
  rwa [show (n + q * m) * (w - 1) - q * (ℓ + m * (w - 1)) = n * (w - 1) - q * ℓ by ring] at this

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
