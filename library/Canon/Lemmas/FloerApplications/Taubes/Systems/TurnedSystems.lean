/-
The signs of linear equations on the cylinder in a frame that turns.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurnedTerms

/-!
# Linear equations on the cylinder in a turning frame

Isomorphisms which respect the cuts of a cylinder change coherent signs by one sign for each limit.
So the sign of a system of linear equations on the cylinder changes like this if the functions are
read at another time and in a frame that turns.

## Main result

* `FarFloer.Taubes.AreLoopSigns.exists_signBy_turn`: **turned systems**.
-/

open Complex EmbeddedContact Filter Function Set
open FurtherProofs.InstantonKnot
open MetricFrame.End (laterPieces)
open scoped BoundedContinuousFunction ComplexConjugate ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FarFloer.Taubes

section Signs

variable {ι 𝓛 E F Γ : Type*} {l : Filter ι} [l.NeBot] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Group Γ]
  [MulAction Γ 𝓛] {Y : ι → ι → Pieces E F (E × E) (F × F)} {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)}
  {a₀ : Γ →* E ≃L[ℝ] E} {b₀ : Γ →* F ≃L[ℝ] F} {C : Set 𝓛} {σ τ : 𝓛 → 𝓛 → BorderFunction E F}
  (hσ : IsNormalLine l Y 𝒟 a₀ b₀ C τ σ)
  (h : ∀ r s t, ∀ᶠ i in l, IsGlueing l (Y i) (𝒟 r t) (𝒟 r s) (𝒟 s t)) {a : E ≃L[ℝ] E}
  {b : F ≃L[ℝ] F} {g : 𝓛 → 𝓛}
  (hab : ∀ i j, (Y i j).IsCarried (Y i j) a b (a.prodCongr a) (b.prodCongr b))
  (hg : ∀ {s t T}, T ∈ 𝒟 s t →
    b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 (g s) (g t))

include hσ h hab hg

/-- **An isomorphism changes coherent signs** by one sign for each limit. -/
private theorem exists_isMultiple : ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t,
    IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t) ((σ (g s) (g t)).carried a.symm b.symm) := by
  refine exists_isMultiple_mul h hσ.orients (fun s t => ?_) hσ.multiplies fun r s t => ?_
  · have h1 := (hσ.orients (g s) (g t)).carried (a := a.symm) (b := b.symm)
      (h (g s) (g s) (g t)).exists.choose_spec.second
    exact ⟨fun hS hS' => h1.mul_eq_sign (hg hS) (hg hS')⟩
  · filter_upwards [hσ.multiplies (g r) (g s) (g t)] with i h1
    have h3 := h1.carried (P := Y i) (Q := Y i) (a := a.symm) (b := b.symm) (a₁ := a.symm)
      (b₁ := b.symm) (a₂ := a.symm) (b₂ := b.symm) (.of_forall fun j => (hab i j).symm)
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h4⟩ := h3 S₁ S₂ (hg hS₁) (hg hS₂) i₁ i₂
    exact ⟨ε, hε, h4.mono fun j hj T hT hTs => hj T (hg hT) hTs⟩

/-- These signs are one where the isomorphism keeps the given signs. -/
private theorem exists_isMultiple_of_given (hC : C.Nonempty) (hgC : ∀ s ∈ C, g s ∈ C)
    (hτ : ∀ s ∈ C, ∀ t ∈ C,
      IsMultiple 1 (𝒟 s t) (τ s t) ((τ (g s) (g t)).carried a.symm b.symm)) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ (∀ s ∈ C, ρ s = 1) ∧ ∀ s t,
      IsMultiple (ρ s * ρ t) (𝒟 s t) (σ s t) ((σ (g s) (g t)).carried a.symm b.symm) := by
  obtain ⟨ρ, hρ, h1⟩ := exists_isMultiple hσ h hab hg
  obtain ⟨c, hc⟩ := hC
  refine ⟨fun s => ρ s * ρ c, fun s => by rw [mul_mul_mul_comm, hρ, hρ, one_mul], fun s hs => ?_,
    fun s t => by simpa only [mul_mul_mul_comm _ (ρ c), hρ c, mul_one] using h1 s t⟩
  obtain ⟨p, q, S, hS, i⟩ := (h s s c).exists.choose_spec.second.exists_isInvertible
  have h2 := hσ.eq_given hs hc S hS i
  have h3 := hσ.eq_given (hgC s hs) (hgC c hc) (carried a b S)
    (corner_carried (a := a) (b := b) S ▸ hg hS) (isInvertible_carried i)
  have h4 : τ (g s) (g c) (carried a b S) = 1 * τ s c S := hτ s hs c hc S hS i
  have h5 : σ (g s) (g c) (carried a b S) = ρ s * ρ c * σ s c S := h1 s c S hS i
  rw [one_mul] at h2 h3 h4
  rw [← h3, h4, h2] at h5
  linear_combination (1 - ρ s * ρ c) * (hσ.orients s c).mul_self hS i - σ s c S * h5

end Signs

attribute [local instance] circleBorel borelSpace_circle

section Turn

variable {a : CylinderSobolev ≃L[ℝ] CylinderSobolev} {b : CylinderSquare ≃L[ℝ] CylinderSquare}

private theorem exists_tendsto_comp {X : Type*} [PseudoMetricSpace X] {φ : X → X}
    (hφ : LipschitzWith 1 φ) (c : ℝ →ᵇ X) : ∃ c' : ℝ →ᵇ X, (∀ t, c' t = φ (c t)) ∧
      ∀ {l : Filter ℝ} {s x}, Tendsto (fun t => c (s * t)) l (𝓝 x) →
        Tendsto (fun t => c' (s * t)) l (𝓝 (φ x)) :=
  ⟨c.comp φ hφ, fun _ => rfl, fun h => (hφ.continuous.tendsto _).comp h⟩

set_option maxSynthPendingDepth 3 in
/-- Operators over the cylinder are carried to such operators. -/
private theorem comp_comp_mem_loopOperators {φ : CircleTerm → CircleTerm} (hφ : LipschitzWith 1 φ)
    (hT : ∀ c c' : ℝ →ᵇ CircleTerm, (∀ t, c' t = φ (c t)) →
      ∀ K, cylinderLine c' (a K) = b (cylinderLine c K)) {A B A' B' : Loop}
    (hA : φ (loopTerm A.1) = loopTerm A'.1) (hB : φ (loopTerm B.1) = loopTerm B'.1)
    {K : CylinderSobolev →L[ℝ] CylinderSquare} (hK : K ∈ loopOperators A B) :
    b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ loopOperators A' B' := by
  obtain ⟨c, h0, h1, rfl⟩ := hK
  obtain ⟨c', hc, hc'⟩ := exists_tendsto_comp hφ c
  refine ⟨c', hA ▸ hc' h0, hB ▸ hc' h1, ContinuousLinearMap.ext fun K => ?_⟩
  exact (hT c c' hc _).symm.trans (congrArg (cylinderLine c') (a.apply_symm_apply K))

/-- The cuts of the cylinder. -/
private abbrev cuts (r : ℝ) : Ioi (0 : ℝ) → Pieces CylinderSobolev CylinderSquare
    (CylinderSobolev × CylinderSobolev) (CylinderSquare × CylinderSquare) :=
  laterPieces (Ψ := circleEnd (-1)) ℂ (fun c => (circleMetric.isIdentification_translate c).trivial)
    r

variable {u : ℝ → ℂ} {θ : ℝ} (h : IsTurn θ u a b)

include h in
private theorem IsTurn.isCarried_cuts (c : ℝ) (r : Ioi (0 : ℝ)) :
    (cuts c r).IsCarried (cuts c r) a b (a.prodCongr a) (b.prodCongr b) :=
  MetricFrame.End.isCarried_laterPieces_along (Ψ := circleEnd (-1)) (Ψ₁ := circleEnd (-1))
    (fun c => (circleMetric.isIdentification_translate c).trivial)
    (fun c => (circleMetric.isIdentification_translate c).trivial) rfl
    (σ := fun z : Circle => z * Circle.exp (2 * Real.pi * θ))
    (A₀ := fun z : Circle => conj (u (arg z / (2 * Real.pi))) • ContinuousLinearMap.id ℝ ℂ)
    (B₀ := fun z : Circle => conj (u (arg z / (2 * Real.pi))) • ContinuousLinearMap.id ℝ ℂ)
    h.isCarriedAlong c r

/-- The complex linear loops. -/
private abbrev complexLoops : Set Loop := {A | ∀ t z, A.1 t (I * z) = I * A.1 t z}

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}

include h in
/-- Coherent signs in a turning frame. -/
private theorem AreLoopSigns.exists_isMultiple (hσ : AreLoopSigns σ₀ d) {g : Loop → Loop}
    (hg : ∀ {A B K}, K ∈ loopOperators A B →
      b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ loopOperators (g A) (g B))
    (hgI : ∀ A ∈ complexLoops, g A ∈ complexLoops) :
    ∃ ρ : Loop → ℤ, (∀ A, ρ A * ρ A = 1) ∧ (∀ A ∈ complexLoops, ρ A = 1) ∧
      ∀ A B, IsMultiple (ρ A * ρ B) (loopOperators A B) (σ₀ A.1 B.1)
        ((σ₀ (g A).1 (g B).1).carried a.symm b.symm) := by
  refine exists_isMultiple_of_given (Y := fun a : Ioi (0 : ℝ) => cuts a) hσ.isNormalLine
    (fun A B C => .of_forall fun i => isGlueing_loopOperators i A B C)
    (fun i r => h.isCarried_cuts i r) hg exists_complexLoop hgI fun A hA B hB => ?_
  exact isMultiple_complexSigns jetsI_comp_jetsI squareI_comp_squareI h.apply_jetsI h.apply_squareI
    fun T hT => isAlmostComplex_of_mem_loopOperators hA hB hT

end Turn

/-- Operators with further unknowns and equations are carried to such operators. -/
private theorem borderedBy_eq_carried {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {a : E ≃L[ℝ] E'} {b : F ≃L[ℝ] F'} {L : E →L[ℝ] F}
    {L' : E' →L[ℝ] F'} (h : ∀ v, L' (a v) = b (L v)) {p q : ℕ} {u : Fin p → F} {u' : Fin p → F'}
    (hu : ∀ i, b (u i) = u' i) {w : Fin q → E →L[ℝ] ℝ} {w' : Fin q → E' →L[ℝ] ℝ}
    (hw : ∀ j v, w' j (a v) = w j v) (M : Matrix (Fin q) (Fin p) ℝ) :
    borderedBy L' u' w' M = carried a b (borderedBy L u w M) := by
  refine ContinuousLinearMap.ext fun ⟨v, s⟩ => ?_
  obtain ⟨v, rfl⟩ := a.surjective v
  simp [carried, borderedBy_apply, h, hu, hw]

/-- The operator of a system belongs to a path of terms. -/
private theorem exists_cylinderLine_term_eq {ℓ : CylinderSystem} (hc : Continuous ℓ.term)
    (hs : ∀ s, ContDiff ℝ ∞ fun t => ℓ.term (s, t)) (hp : ∀ s t, ℓ.term (s, t + 1) = ℓ.term (s, t))
    (he : ∃ R : ℝ, ∀ (σ : ℤˣ) (s t : ℝ), R ≤ σ * s → ℓ.term (s, t) = ℓ.limit σ t) :
    ∃ c : ℝ →ᵇ CircleTerm, (∀ s, c s = loopTerm fun t => ℓ.term (s, t)) ∧
      periodicMap ℓ.term = cylinderLine c := by
  obtain ⟨R, hR⟩ := he
  have h1 (s t : ℝ) (h : R ≤ s) : ℓ.term (s, t) = ℓ.limit 1 t := hR 1 s t (by simpa)
  have h2 (s t : ℝ) (h : s ≤ -R) : ℓ.term (s, t) = ℓ.limit (-1) t :=
    hR (-1) s t (by simpa using le_neg_of_le_neg h)
  exact exists_cylinderLine_eq hc hs hp (exists_forall_norm_le_of_ends hc hp
    (fun s t h => (h1 s t h).trans (h1 R t le_rfl).symm)
      fun s t h => (h2 s t h).trans (h2 (-R) t le_rfl).symm)

variable {ℓ : CylinderSystem} (hℓ : ℓ.IsRegular) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
  (hup : Periodic u 1) (hu1 : ∀ t, ‖u t‖ = 1) {θ : ℝ}

include hℓ hu in
private theorem continuous_turn : Continuous (ℓ.turn θ u).term := by
  have h1 := hℓ.continuous
  have h2 := hu.continuous
  have h3 : Continuous (deriv u) := (contDiff_infty_iff_deriv.1 hu).2.continuous
  simp only [CylinderSystem.turn, framedLoop]
  fun_prop

include hℓ in
private theorem exists_term_turn_eq : ∃ R : ℝ, ∀ (σ : ℤˣ) (s t : ℝ), R ≤ σ * s →
    (ℓ.turn θ u).term (s, t) = (ℓ.turn θ u).limit σ t :=
  hℓ.exists_eq.imp fun R hR σ s t hs => by
    have h1 : (fun t => ℓ.term (s, t)) = ℓ.limit σ := funext fun t => hR σ s t hs
    exact congrFun (congrArg (framedLoop 1 θ u) h1) t

include hℓ hu hup hu1 in
private theorem isRegular_turn (hi : (ℓ.turn θ u).operator.IsInvertible) :
    (ℓ.turn θ u).IsRegular := by
  have h0 (σ : ℤˣ) := isNondegeneratePotential_framedLoop_one (hℓ.isSymmetricLoop σ)
    (hℓ.isNondegeneratePotential σ) θ hu hup hu1
  refine ⟨continuous_turn hℓ hu, fun s => contDiff_framedLoop hu (hℓ.contDiff s) 1 θ, fun s =>
    periodic_framedLoop (B := fun t => ℓ.term (s, t)) hup (hℓ.periodic s) θ, fun σ => (h0 σ).1,
    fun σ => (h0 σ).2, exists_term_turn_eq hℓ, fun f hf => ?_, hℓ.even, hi⟩
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ range ℓ.border.unknown ∪ range ℓ.border.equation,
      (fun p => conj (u p.2) * g (p.1, p.2 + θ)) = f := by
    rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    exacts [⟨_, .inl ⟨i, rfl⟩, rfl⟩, ⟨_, .inr ⟨i, rfl⟩, rfl⟩]
  obtain ⟨h1, h2, R, h3⟩ := hℓ.border g hg
  have h4 := hu.continuous
  refine ⟨by fun_prop, fun s t => ?_, R, fun s t hs => ?_⟩
  · simp only [hup t, add_right_comm t 1, h2]
  · simp only [h3 s _ hs, mul_zero]

omit hℓ hu hup hu1 in
/-- **Turned systems** have the sign of the system, up to one sign for each limit. -/
theorem AreLoopSigns.exists_signBy_turn {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) →
      BorderFunction CylinderSobolev CylinderSquare} {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}
    (h : AreLoopSigns σ₀ d) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hup : Periodic u 1)
    (hu1 : ∀ t, ‖u t‖ = 1) (θ : ℝ) : ∃ e : (ℝ → ℂ →L[ℝ] ℂ) → ℤ, (∀ A, e A * e A = 1) ∧
      (∀ A, (∀ t z, A t (I * z) = I * A t z) → e A = 1) ∧ ∀ ℓ : CylinderSystem, ℓ.IsRegular →
        (ℓ.turn θ u).IsRegular ∧
          (ℓ.turn θ u).signBy σ₀ = e (ℓ.limit 1) * e (ℓ.limit (-1)) * ℓ.signBy σ₀ := by
  classical
  obtain ⟨a, b, hab, φ, hφ, hφA, hT⟩ := exists_turn hu hup hu1 θ
  let g (A : Loop) : Loop := ⟨framedLoop 1 θ u A.1,
    isNondegeneratePotential_framedLoop_one A.2.1 A.2.2 θ hu hup hu1⟩
  have hg (A : Loop) : φ (loopTerm A.1) = loopTerm (g A).1 := hφA A.1 A.2.1.contDiff A.2.1.periodic
  have hI (A : Loop) (hA : A ∈ complexLoops) : g A ∈ complexLoops := fun t z => by
    have h2 : (g A).1 = framedLoop 1 θ u A.1 := rfl
    rw [h2, framedLoop_apply, framedLoop_apply, mul_left_comm (u t), hA]
    ring
  obtain ⟨ρ, hρ, hρI, h1⟩ := h.exists_isMultiple hab (g := g)
    (comp_comp_mem_loopOperators hφ hT (hg _) (hg _)) hI
  refine ⟨fun A => if hA : Ends.IsSymmetricLoop A ∧ IsNondegeneratePotential A then ρ ⟨A, hA⟩
    else 1, fun A => ?_, fun A hA => ?_, fun ℓ hℓ => ?_⟩
  · beta_reduce
    split_ifs with hA
    exacts [hρ _, one_mul 1]
  · beta_reduce
    split_ifs with h'
    exacts [hρI _ hA, rfl]
  have h2 (σ : ℤˣ) : Ends.IsSymmetricLoop (ℓ.limit σ) ∧ IsNondegeneratePotential (ℓ.limit σ) :=
    ⟨hℓ.isSymmetricLoop σ, hℓ.isNondegeneratePotential σ⟩
  have h3 (K : CylinderSobolev) :
      periodicMap (ℓ.turn θ u).term (a K) = b (periodicMap ℓ.term K) := by
    obtain ⟨c, hc, hc'⟩ := exists_cylinderLine_term_eq hℓ.continuous hℓ.contDiff hℓ.periodic
      hℓ.exists_eq
    obtain ⟨k, hk, hk'⟩ := exists_cylinderLine_term_eq (continuous_turn hℓ hu (θ := θ))
      (fun s => contDiff_framedLoop hu (hℓ.contDiff s) 1 θ)
      (fun s => periodic_framedLoop (B := fun t => ℓ.term (s, t)) hup (hℓ.periodic s) θ)
      (exists_term_turn_eq hℓ)
    rw [hc', hk']
    refine hT c k (fun s => ?_) K
    rw [hk, hc, hφA _ (hℓ.contDiff s) (hℓ.periodic s)]
    rfl
  have h4 : (ℓ.turn θ u).operator = carried a b ℓ.operator := by
    refine borderedBy_eq_carried h3 (fun i => hab.apply_cylinderVector hup hu1
      (hℓ.border _ (.inl ⟨i, rfl⟩)).2.1) (fun j K => ?_) 0
    have h5 := hab.apply_cylinderVector hup hu1 (hℓ.border _ (.inr ⟨j, rfl⟩)).2.1
    exact (congrArg₂ (fun f g : CylinderSquare => ⟪f, g⟫) h5.symm (hab.jetValue_eq K)).trans
      (hab.inner_eq hu1 _ _)
  refine ⟨isRegular_turn hℓ hu hup hu1 (h4 ▸ isInvertible_carried hℓ.isInvertible), ?_⟩
  beta_reduce
  rw [dif_pos (h2 1), dif_pos (h2 (-1))]
  exact (congrArg (fun S => σ₀ (framedLoop 1 θ u (ℓ.limit 1)) (framedLoop 1 θ u (ℓ.limit (-1))) S)
    h4).trans (h1 ⟨_, h2 1⟩ ⟨_, h2 (-1)⟩ ℓ.operator (hℓ.corner_mem rfl rfl) hℓ.isInvertible)

end FarFloer.Taubes
