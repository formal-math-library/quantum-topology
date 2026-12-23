/-
The pairing with the first Chern class on the coefficients of a map to the circle.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.TripleWitness

/-!
# The pairing on the coefficients of a smooth map

On a Heegaard surface the pairing of a class with periodic domains is an additive function of the
coefficients of the dual maps.  A smooth map to the circle is itself dual to its fibre at `-1`, a
domain of the diagram without circles that the halves of the manifold make.  So the function takes
at the coefficients of the map twice the degree of the map and a field of the class.

## Main results

* `FurtherProofs.ContactClass.isDual_halves`: the fibre as a domain.
* `FurtherProofs.ContactClass.exists_isPairingFunction`: the function and this value.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Manifold HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.SpinAdmissible HeegaardFloer.HasChernPairing

noncomputable section

namespace FurtherProofs.ContactClass

/-- The argument is continuous on the closed upper half plane without zero. -/
theorem continuousOn_arg_upper : ContinuousOn Complex.arg {z | 0 ≤ z.im ∧ z ≠ 0} := by
  rintro z ⟨hz, hz0⟩
  by_cases h : z ∈ Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    have hre : z.re < 0 := h.1.lt_of_ne fun e => hz0 (Complex.ext e h.2)
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre h.2).mono fun w hw => hw.1

/-- A number of norm one is the exponential of its argument. -/
theorem eq_exp_arg {z : ℂ} (hz : ‖z‖ = 1) :
    z = Circle.exp (2 * π * (Complex.arg z / (2 * π))) := by
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
  simpa [hz] using (Complex.norm_mul_exp_arg_mul_I z).symm

variable {M : Type} [TopologicalSpace M] {ρ : M → ℂ}

open Classical in
/-- A map to the circle is dual to the fibre at `-1` in the two halves of the manifold. -/
theorem isDual_halves (hρ : Continuous ρ) (hρ1 : ∀ x, ‖ρ x‖ = 1) :
    IsDual {x | 0 ≤ (ρ x).im} {x | (ρ x).im ≤ 0} (Fin.elim0 : Fin 0 → Circle → M) Fin.elim0
      (fun x => if ρ x = -1 then 1 else 0) ρ := by
  have hne : ∀ x, ρ x ≠ 0 := fun x h => by simpa [h] using hρ1 x
  refine ⟨Fin.elim0, Fin.elim0, fun x => Complex.arg (ρ x) / (2 * π),
    fun x => -(Complex.arg ((starRingEnd ℂ) (ρ x)) / (2 * π)), ⟨fun i => i.elim0, fun i => i.elim0⟩,
    ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_, fun y _ => eq_exp_arg (hρ1 y), fun y _ => ?_,
    fun y hy => ?_⟩
  · exact ((continuousOn_arg_upper.comp hρ.continuousOn fun x hx => ⟨hx.1, hne x⟩).div_const _)
  · refine ((continuousOn_arg_upper.comp (Complex.continuous_conj.comp hρ).continuousOn
      fun x hx => ⟨?_, ?_⟩).div_const _).neg
    · simpa using hx.1
    · simpa using hne x
  · have := eq_exp_arg (z := (starRingEnd ℂ) (ρ y)) (by simpa using hρ1 y)
    rw [mul_neg, Circle.exp_neg, Circle.coe_inv_eq_conj, ← this, Complex.conj_conj]
  · obtain ⟨⟨h1, h2⟩, -⟩ := hy
    have him : (ρ y).im = 0 := le_antisymm h2 h1
    have hconj : (starRingEnd ℂ) (ρ y) = ρ y := Complex.conj_eq_iff_im.2 him
    simp only [hconj]
    have hre : (ρ y).re = 1 ∨ (ρ y).re = -1 := by
      have h := Complex.sq_norm (ρ y)
      rw [hρ1, Complex.normSq_apply, him] at h
      have h0 : ((ρ y).re - 1) * ((ρ y).re + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h0 with h | h
      exacts [Or.inl (by linarith), Or.inr (by linarith)]
    rcases hre with h | h
    · have e : ρ y = 1 := Complex.ext h him
      rw [e, if_neg (by norm_num), Complex.arg_one]
      simp
    · have e : ρ y = -1 := Complex.ext h (by simp [him])
      rw [e, if_pos rfl, Complex.arg_neg_one]
      have := Real.pi_pos.ne'
      push_cast
      field_simp
      norm_num

open Classical in
/-- Another map dual to this fibre has the same coefficients on a surface. -/
theorem hasCoefficient_of_isDual_halves {X : Type} [TopologicalSpace X] {J : Type*} [Fintype J]
    {ι : X → M} (hι : Continuous ι) {F : CutFamily X J} {v : J → ℤ} (hρ : Continuous ρ)
    (hρ1 : ∀ x, ‖ρ x‖ = 1) (hv : HasCoefficient ι F ρ v) {θ : M → ℂ}
    (hd : IsDual {x | 0 ≤ (ρ x).im} {x | (ρ x).im ≤ 0} (Fin.elim0 : Fin 0 → Circle → M) Fin.elim0
      (fun x => if ρ x = -1 then 1 else 0) θ) : HasCoefficient ι F θ v := by
  obtain ⟨F₁, F₂, f₁, f₂, -, -, hf₁, hf₂, e₁, e₂, h⟩ := hd
  obtain ⟨G₁, G₂, g₁, g₂, -, -, hg₁, hg₂, d₁, d₂, h'⟩ := isDual_halves hρ hρ1
  have hu : ∀ G : Fin 0 → Metric.closedBall (0 : ℂ) 1 → M, ⋃ i, range (G i) = ∅ := fun G =>
    iUnion_of_empty _
  have hc : ∀ c : Fin 0 → Circle → M, Manifold3.circleSet c = ∅ := fun c => iUnion_of_empty _
  simp only [hu, hc, union_empty, sdiff_empty] at hf₁ hf₂ e₁ e₂ h hg₁ hg₂ d₁ d₂ h'
  have hcl₁ : IsClosed {x | 0 ≤ (ρ x).im} := isClosed_le continuous_const
    (Complex.continuous_im.comp hρ)
  have hcl₂ : IsClosed {x | (ρ x).im ≤ 0} := isClosed_le (Complex.continuous_im.comp hρ)
    continuous_const
  obtain ⟨g, hg⟩ := hv
  set k : M → ℝ := fun x => if 0 ≤ (ρ x).im then f₁ x - g₁ x else f₂ x - g₂ x with hk
  have hk₂ : ∀ x, (ρ x).im ≤ 0 → k x = f₂ x - g₂ x := fun x hx => by
    simp only [hk]
    split_ifs with h0
    · linarith [h x ⟨h0, hx⟩, h' x ⟨h0, hx⟩]
    · rfl
  have hkc : Continuous k := by
    rw [← continuousOn_univ, show (univ : Set M) = {x | 0 ≤ (ρ x).im} ∪ {x | (ρ x).im ≤ 0} from
      (eq_univ_of_forall fun x => le_total 0 (ρ x).im).symm]
    exact ((hf₁.sub hg₁).congr fun x hx => if_pos hx).union_of_isClosed
      ((hf₂.sub hg₂).congr fun x hx => hk₂ x hx) hcl₁ hcl₂
  have hθ : ∀ x, θ x = Circle.exp (2 * π * k x) * ρ x := fun x => by
    rcases le_total 0 (ρ x).im with hx | hx
    · rw [show k x = f₁ x - g₁ x from if_pos hx, d₁ x hx, e₁ x hx, ← Circle.coe_mul,
        ← Circle.exp_add]
      ring_nf
    · rw [hk₂ x hx, d₂ x hx, e₂ x hx, ← Circle.coe_mul, ← Circle.exp_add]
      ring_nf
  refine ⟨⟨k ∘ ι, hkc.comp hι⟩ + g, fun x => ?_⟩
  rw [hθ, hg, ← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, comp_apply]
  ring

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The pairing as a function of the coefficients**, with its value at the coefficients of a
smooth map. -/
theorem exists_isPairingFunction {X : Type} [TopologicalSpace X] {n : ℕ} {ι : X → M}
    (hι : Continuous ι) (hl : LiftsFromSurface ι) (F : CutFamily X (Fin n))
    {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ) (hρ1 : ∀ x, ‖ρ x‖ = 1) {k : ℤ}
    (hk : (k : ℝ) = 2 * SeibergWitten.IsTuraevClass.degree o he ρ u) :
    ∃ h : (Fin n → ℤ) →+ ℝ,
      (∀ H₁ H₂, IsPairingFunction o H₁ H₂ ι F (Manifold.VectorFieldClass.mk u hu) h) ∧
        ∀ v, HasCoefficient ι F ρ v → h v = k := by
  obtain ⟨h, hh⟩ := exists_forall_chernPairing_eq hl F o (Manifold.VectorFieldClass.mk u hu)
  exact ⟨h, fun _ _ _ _ _ _ _ => hh, fun v hv => (hh ⟨e, he, u, hu, ρ, ho, rfl, hus, hρ, hρ1,
    isDual_halves hρ.continuous hρ1, hk⟩ fun θ _ _ hd =>
      hasCoefficient_of_isDual_halves hι hρ.continuous hρ1 hv hd).symm⟩

end FurtherProofs.ContactClass
