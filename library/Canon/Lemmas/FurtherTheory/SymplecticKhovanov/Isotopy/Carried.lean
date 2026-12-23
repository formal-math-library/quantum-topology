import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Rescaled

/-!
# Transport of paths of exact Lagrangians

The evolutions of a tame family, with any rescaling, carry a path of exact Lagrangian submanifolds
to such a path.  So naive transport along smooth paths of the base carries a path over the starting
points to one over the end points, and it is isotopic to rescaled transport.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.carried`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.evolution`
* `FurtherTheory.SymplecticKhovanov.exists_isExactPath_carried`
* `FurtherTheory.SymplecticKhovanov.exists_isExactPath_rescaled`
-/

open Set Function EmbeddedKahler SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

/-- The points to which naive transport along the family `F` carries the subset `A` of `F 0`. -/
def carried {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (F : ℝ → Set E)
    (A : Set E) : Set E :=
  {y | ∃ u : ℝ → E, u 0 ∈ A ∧ IsTransportLine F 0 u (Icc 0 1) ∧ u 1 = y}

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : B × E → W} {O : Set B} {d : ℕ} {A : Set E}

/-- Naive transport is that of an evolution without rescaling. -/
theorem carried_eq_image (h : IsTameFamily G O) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {b : Q × ℝ → B} {σ : Q → ℝ} {S : Set Q} {J : Set ℝ} {φ : Q → ℝ → ℝ → E → E}
    (hφ : IsEvolution G b σ S J φ) {q : Q} (hq : q ∈ S) (hσ : σ q = 0) (hJ : Icc 0 1 ⊆ J)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, b (q, s) ∈ O) (hA : A ⊆ level G (b (q, 0))) :
    carried (fun s => level G (b (q, s))) A = φ q 0 1 '' A := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu0, hu, rfl⟩
    exact ⟨u 0, hu0, (hφ.unique q hq 0 1 hJ u (hσ ▸ (h.isTransportLine_iff hO).1 hu) 1 h1).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun t => φ q 0 t z, by simpa only [hφ.self] using hz, (h.isTransportLine_iff hO).2 ?_,
      rfl⟩
    exact hσ ▸ (hφ.isLine hq (hJ h0) (hA hz)).mono hJ

/-- **Evolutions carry paths of exact Lagrangians to such**, with any rescaling and between times
that may depend on the parameter of the path. -/
theorem IsExactPath.evolution {b : ℝ × ℝ → B} {p q : ℝ → ℝ} {f : ℝ → E → E}
    (hf : IsExactPath d (fun r => level G (b (r, p r))) A f) (h : IsTameFamily G O) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) {S J : Set ℝ} (hS : Icc 0 1 ⊆ S) (hJ : J.OrdConnected)
    {φ : ℝ → ℝ → ℝ → E → E} (hφ : IsEvolution G b σ S J φ) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (hpJ : ∀ r ∈ Icc (0 : ℝ) 1, p r ∈ J)
    (hqJ : ∀ r ∈ Icc (0 : ℝ) 1, q r ∈ J) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b (r, p r) ∈ O) :
    IsExactPath d (fun r => level G (b (r, q r))) (φ 0 (p 0) (q 0) '' A)
      fun r y => φ r (p r) (q r) (f r (φ 0 (q 0) (p 0) y)) := by
  obtain ⟨κ, hκ, hκ'⟩ := hφ.exists_primitive hσ hJ
  have hinv : ∀ r s t y, φ r t s (φ r s t y) = y := fun r s t y =>
    (hφ.comp r s t s y).trans (hφ.self r s y)
  have hd : ∀ r s t, Differentiable ℝ (φ r s t) := fun r s t =>
    (hφ.contDiff.comp (f := fun y : E => (r, s, t, y)) (by fun_prop)).differentiable (by simp)
  have hc : ContDiff ℝ ∞ fun r => Real.exp (-(σ r * (q r - p r))) :=
    (hσ.mul (hq.sub hp)).neg.exp
  have hκp : ContDiff ℝ ∞ fun z : ℝ × E => κ z.1 (p z.1) (q z.1) z.2 :=
    hκ.comp (f := fun z : ℝ × E => (z.1, p z.1, q z.1, z.2)) (by fun_prop)
  refine hf.comp (F' := fun r => level G (b (r, q r))) (Φ := fun r => φ r (p r) (q r))
    (Ψ := φ 0 (q 0) (p 0))
    (hφ.contDiff.comp (f := fun z : ℝ × E => (z.1, p z.1, q z.1, z.2)) (by fun_prop))
    (hφ.contDiff.comp (f := fun y : E => (0, q 0, p 0, y)) (by fun_prop)) (fun y _ => hinv _ _ _ y)
    (fun r hr y hy => hφ.mem r (hS hr) _ (hpJ r hr) _ (hqJ r hr) y hy) (fun r _ y _ z _ hyz => ?_)
    (fun r hr y hy v hv hv0 => ?_) hc
    (κ := fun r y => Real.exp (-(σ r * (q r - p r))) * κ r (p r) (q r) y)
    ((hc.comp contDiff_fst).mul hκp) fun r hr y hy v hv => ?_
  · rw [← hinv r (p r) (q r) y, ← hinv r (p r) (q r) z]
    exact congrArg _ hyz
  · have h2 : HasFDerivAt (fun y => φ r (q r) (p r) (φ r (p r) (q r) y)) _ y :=
      (hd _ _ _ _).hasFDerivAt.comp y (hd _ _ _ y).hasFDerivAt
    simp only [hinv] at h2
    have h3 := DFunLike.congr_fun (h2.unique (hasFDerivAt_id y)) v
    rwa [ContinuousLinearMap.comp_apply, hv0, map_zero, eq_comm] at h3
  · have h2 := hκ' r (hS hr) _ (hpJ r hr) _ (hqJ r hr) y hy v
      ((h.mem_tangent_iff (hO r hr) hy v).1 hv)
    have h3 : fderiv ℝ (fun y => Real.exp (-(σ r * (q r - p r))) * κ r (p r) (q r) y) y v =
        Real.exp (-(σ r * (q r - p r))) * fderiv ℝ (κ r (p r) (q r)) y v := by
      rw [fderiv_const_mul (differentiable_of_uncurry (g := fun r y => κ r (p r) (q r) y) hκp r y)]
      rfl
    have h4 : Real.exp (-(σ r * (q r - p r))) * Real.exp (σ r * (q r - p r)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [h3, ← h2]
    simp only [liouvilleForm, symplecticForm]
    linear_combination -((⟪φ r (p r) (q r) y, fderiv ℝ (φ r (p r) (q r)) y v⟫_ℂ).im / 2) * h4

variable [FiniteDimensional ℝ B]

/-- **Naive transport carries paths of exact Lagrangians to such.** -/
theorem exists_isExactPath_carried (h : IsTameFamily G O) {b : ℝ × ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) {f : ℝ → E → E}
    (hf : IsExactPath d (fun r => level G (b (r, 0))) A f) :
    ∃ g, IsExactPath d (fun r => level G (b (r, 1))) (carried (fun s => level G (b (0, s))) A) g ∧
      ∀ r ∈ Icc (0 : ℝ) 1, g r '' carried (fun s => level G (b (0, s))) A =
        carried (fun s => level G (b (r, s))) (f r '' A) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution
    ((isCompact_Icc.prod isCompact_Icc).image hb.continuous : IsCompact (b '' Icc 0 1 ×ˢ Icc 0 1))
    (image_subset_iff.2 fun p hp => hO p.1 hp.1 p.2 hp.2) hb (σ := fun _ => 0) contDiff_const
    (S := Icc 0 1) ordConnected_Icc fun r hr s hs => mem_image_of_mem b ⟨hr, hs⟩
  have h2 := hf.evolution (p := fun _ => 0) (q := fun _ => 1) h contDiff_const Subset.rfl
    ordConnected_Icc hφ contDiff_const contDiff_const (fun _ _ => h0) (fun _ _ => h1)
    fun r hr => hO r hr 0 h0
  have h3 : A ⊆ level G (b (0, 0)) := fun y hy => hf.zero y hy ▸ hf.mapsTo 0 h0 hy
  rw [← carried_eq_image h hφ h0 rfl Subset.rfl (hO 0 h0) h3] at h2
  refine ⟨_, h2, fun r hr => ?_⟩
  rw [carried_eq_image h hφ h0 rfl Subset.rfl (hO 0 h0) h3,
    carried_eq_image h hφ hr rfl Subset.rfl (hO r hr) (hf.mapsTo r hr).image_subset, image_image,
    image_image]
  simp only [hφ.comp, hφ.self]

/-- Naive transport is that of a diffeomorphism. -/
theorem exists_carried_eq_image (h : IsTameFamily G O) {b : ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ O) (hA : A ⊆ level G (b 0)) :
    ∃ Φ Ψ : E → E, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧ (∀ y, Ψ (Φ y) = y) ∧
      carried (fun s => level G (b s)) A = Φ '' A := by
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hb.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => b p.2) (hb.comp contDiff_snd) (σ := fun _ => 0)
    contDiff_const (S := univ) ordConnected_Icc fun _ _ s hs => mem_image_of_mem b hs
  have hd : ∀ r s, ContDiff ℝ ∞ (φ 0 r s) := fun r s =>
    hφ.contDiff.comp (f := fun y : E => (0, r, s, y)) (by fun_prop)
  exact ⟨φ 0 0 1, φ 0 1 0, hd 0 1, hd 1 0, fun y => (hφ.comp 0 0 1 0 y).trans (hφ.self 0 0 y),
    carried_eq_image h hφ (q := 0) trivial rfl Subset.rfl hO hA⟩

/-- **Rescaled transport is isotopic to naive transport.** -/
theorem exists_isExactPath_rescaled (h : IsTameFamily G O) {b : ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ O) {c σ : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (b s)) c σ U) (hAc : ∀ y ∈ A, ‖y‖ ^ 2 / 4 ≤ c)
    (hA : IsExactPath d (fun _ => level G (b 0)) A fun _ => id) :
    ∃ g, IsExactPath d (fun _ => level G (b 1)) (carried (fun s => level G (b s)) A) g ∧
      g 1 '' carried (fun s => level G (b s)) A = (fun y => U y (1 + σ)) '' A := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ : ContDiff ℝ ∞ fun r : ℝ => r * σ := contDiff_id.mul contDiff_const
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hb.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => b p.2) (hb.comp contDiff_snd) hσ
    (S := univ) (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) fun _ _ s hs => mem_image_of_mem b hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := b 1))
    (singleton_subset_iff.2 (hO 1 h1)) (b := fun _ : ℝ × ℝ => b 1) contDiff_const (σ := fun _ => -1)
    contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  have hA0 : A ⊆ level G (b 0) := hA.mapsTo 0 h0
  have h2 := hA.evolution (b := fun p => b p.2) (p := fun _ => 0) (q := fun _ => 1) h hσ
    (subset_univ _) ordConnected_Icc hφ contDiff_const contDiff_const (fun _ _ => h0)
    (fun _ _ => h1) fun _ _ => hO 0 h0
  have h3 := h2.evolution (b := fun _ => b 1) (p := fun _ => 1) (q := fun r => 1 + r * σ) h
    contDiff_const (subset_univ _) ordConnected_univ hl contDiff_const (contDiff_const.add hσ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) fun _ _ => hO 1 h1
  have h4 := carried_eq_image h hφ (q := 0) trivial (zero_mul σ) Subset.rfl hO hA0
  simp only [zero_mul, add_zero, hl.self, image_id', ← h4] at h3
  refine ⟨_, h3, ?_⟩
  rw [h4, image_image]
  refine image_congr fun y hy => ?_
  have h5 := h.eq_of_isRescaledTransport hφ hl (q := 1) trivial hO rfl (c := c) (U := U)
    (by simpa using hU) (hA0 hy) (hAc y hy)
  simp only [one_mul] at h5
  simp only [one_mul, id, hφ.comp, hφ.self, h5]

end FurtherTheory.SymplecticKhovanov
