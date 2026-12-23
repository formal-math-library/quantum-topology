/-
Two first-order deformations of a flat bundle differ by a holomorphic function.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.FrameJets
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Unique

/-!
# Shifts of flat frames

Two maps of a family of torsors to a family with parameters in the dual numbers compare two
first-order deformations of a flat bundle.  The element of the group that moves the frame of one to
the frame of the other is a holomorphic function on the half-plane, and changes by the two
deformations of the representation.

## Main result

* `UnitaryBundles.Cover.exists_shift`
-/

noncomputable section

open Filter Topology UpperHalfPlane TensorProduct TrivSqZeroExt WithConv
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped ContDiff MatrixGroups DualNumber

namespace UnitaryBundles

section Chart

variable {D : Set ℍ} {E : Type} [CommRing E] [Algebra ℂ E] (v : {z // z ∉ D} → E →ₐ[ℂ] ℂ)

/-- The points of a chart with parameters in the dual numbers. -/
def dualPoint (z : {z // z ∉ D}) : ℂ[ε] ⊗[ℂ] E →ₐ[ℂ] ℂ[ε] :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ[ε]) ((inlAlgHom ℂ ℂ ℂ).comp (v z)) fun _ _ => .all _ _

variable {v}

/-- The points of a chart vary holomorphically. -/
theorem dualPoint_mem (hv : ∀ e, ∃ n, HasPoles n fun z => v z e) (c : ℂ[ε] ⊗[ℂ] E) :
    (fun z => dualPoint v z c) ∈ dualHolomorphic D := by
  induction c using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact (dualHolomorphic D).zero_mem
  | add x y hx hy =>
    simp only [map_add]
    exact (dualHolomorphic D).add_mem hx hy
  | tmul r e =>
    obtain ⟨n, f, hf, hf', -⟩ := hv e
    refine ⟨fun w => r * inl (f w), fun z => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · simp [dualPoint, ← hf]
    · simpa using (hf' z hz).differentiableAt.const_mul r.fst
    · simpa using (hf' z hz).differentiableAt.const_mul r.snd

end Chart

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C} {A : Type}
  [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}

variable {R : Type} [CommRing R] [Algebra ℂ R] {χ : (Γ →* K) → R →ₐ[ℂ] ℂ} {θ θ' : R →ₐ[ℂ] ℂ[ε]}
  {V : Set (Γ →* K)} {a b a' b' : ℝ → (Γ →* K)}

section Chart

variable {D : Set ℍ} (hD : IsClosed D) {E : Type} [CommRing E] [Algebra ℂ E]
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} (hv : IsChart j D v)
  (h : IsCurvePair ι ρ V a b) (h' : IsCurvePair ι ρ V a' b') {X : AffineTorsor ℂ A (R ⊗[ℂ] E)}
  {X' : AffineTorsor ℂ A (ℂ[ε] ⊗[ℂ] E)} {f f' : R ⊗[ℂ] E →ₐ[ℂ] ℂ[ε] ⊗[ℂ] E}
  {q : AffineTorsor.Hom f X X'} {q' : AffineTorsor.Hom f' X X'}
  {σ : X →ₐ[ℂ] smoothFamilies ι ρ D} {G : ℍ → WithConv (A →ₐ[ℂ] ℂ[ε])}
  (hG : ∀ z : {z // z ∉ D}, AffineTorsor.IsShift q q' (dualPoint v z) ((h.family hD z).comp σ)
    ((h'.family hD z).comp σ) (G z))

include hv hG in
/-- The shift between two deformations of a flat frame is holomorphic. -/
theorem IsChart.differentiableAt_shift (c : A) {z : ℍ} (hz : z ∉ D) :
    DifferentiableAt ℂ (fun w => ((G (ofComplex w)).ofConv c).fst) (z : ℂ) ∧
      DifferentiableAt ℂ (fun w => ((G (ofComplex w)).ofConv c).snd) (z : ℂ) := by
  obtain ⟨u, hu, hu'⟩ := AffineTorsor.IsShift.apply_mem (E := dualHolomorphic D) hG
    (dualPoint_mem hv.exists_hasPoles) (fun x => h.family_mem hD (σ x))
    (fun x => h'.family_mem hD (σ x)) c
  have h1 : ∀ᶠ w in 𝓝 (z : ℂ), (G (ofComplex w)).ofConv c = u w := by
    filter_upwards [eventually_exists_notMem hD hz] with w hw
    obtain ⟨z', hz', rfl⟩ := hw
    rw [ofComplex_apply]
    exact hu ⟨z', hz'⟩
  exact ⟨(hu' z hz).1.congr_of_eventuallyEq (h1.mono fun w hw => congrArg _ hw),
    (hu' z hz).2.congr_of_eventuallyEq (h1.mono fun w hw => congrArg _ hw)⟩

include hv hG in
/-- The shift between two deformations of a flat frame changes by the deformations of the
representation. -/
theorem IsChart.rep_mul_shift (hσ : ∀ φ ∈ V, IsFlatFrame j ι φ
      (fun z => Algebra.TensorProduct.lift (χ φ) (v z) fun _ _ => .all _ _) X
      fun z => (familyEval ι ρ D φ z).comp σ) (γ : Γ) {z : ℍ} (hz : z ∉ D) :
    h.rep γ * G z = G (j γ • z) * h'.rep γ := by
  have h1 : j γ • z ∉ D := fun h => hz ((hv.smul_mem_iff γ z).1 h)
  have h2 : dualPoint v ⟨j γ • z, h1⟩ = dualPoint v ⟨z, hz⟩ := Algebra.TensorProduct.ext' fun s e =>
    by simp [dualPoint, hv.apply_smul γ ⟨z, hz⟩ ⟨j γ • z, h1⟩ rfl]
  refine (hG ⟨j γ • z, h1⟩).mul_eq_mul ?_
  rw [h.act_family hD hσ (z := ⟨z, hz⟩) rfl, h'.act_family hD hσ (z := ⟨z, hz⟩) rfl, h2]
  exact hG ⟨z, hz⟩

end Chart

variable {T : TwoChartTorsor A C R} {T' : TwoChartTorsor A C ℂ[ε]}

/-- **The shift between two deformations of a flat bundle** is holomorphic on the half-plane. -/
theorem Cover.exists_shift (hD₀ : IsClosed U.D₀) (hD₁ : IsClosed U.D₁)
    (h : IsCurvePair ι ρ V a b) (h' : IsCurvePair ι ρ V a' b')
    (hθ : ∀ r, θ r = inl (χ ρ r) +
      inr (deriv (fun t => χ (b t) r) 0 - Complex.I * deriv (fun t => χ (a t) r) 0))
    (hθ' : ∀ r, θ' r = inl (χ ρ r) +
      inr (deriv (fun t => χ (b' t) r) 0 - Complex.I * deriv (fun t => χ (a' t) r) 0))
    (q : TwoChartTorsor.Hom θ T T') (q' : TwoChartTorsor.Hom θ' T T')
    {σ₀ : T.P₀ →ₐ[ℂ] smoothFamilies ι ρ U.D₀} {σ₁ : T.P₁ →ₐ[ℂ] smoothFamilies ι ρ U.D₁}
    {σ : T.P →ₐ[ℂ] smoothFamilies ι ρ (U.D₀ ∪ U.D₁)}
    (hσ : ∀ φ ∈ V, IsFlatFrame j ι φ
        (fun z => Algebra.TensorProduct.lift (χ φ) (U.v₀ z) fun _ _ => .all _ _) T.P₀
        (fun z => (familyEval ι ρ _ φ z).comp σ₀) ∧ IsFlatFrame j ι φ
        (fun z => Algebra.TensorProduct.lift (χ φ) (U.v₁ z) fun _ _ => .all _ _) T.P₁
        (fun z => (familyEval ι ρ _ φ z).comp σ₁) ∧ IsFlatFrame j ι φ
        (fun z => Algebra.TensorProduct.lift (χ φ) (U.v z) fun _ _ => .all _ _) T.P
        (fun z => (familyEval ι ρ _ φ z).comp σ) ∧
      (∀ z x, (σ (T.ι₀.toAlgHom x)).1 (φ, z) = (σ₀ x).1 (φ, ⟨z, fun h => z.2 (.inl h)⟩)) ∧
      ∀ z x, (σ (T.ι₁.toAlgHom x)).1 (φ, z) = (σ₁ x).1 (φ, ⟨z, fun h => z.2 (.inr h)⟩)) :
    ∃ G : ℍ → WithConv (A →ₐ[ℂ] ℂ[ε]), (∀ f (z : ℍ),
      DifferentiableAt ℂ (fun w => ((G (ofComplex w)).ofConv f).fst) (z : ℂ) ∧
        DifferentiableAt ℂ (fun w => ((G (ofComplex w)).ofConv f).snd) (z : ℂ)) ∧
      ∀ γ z, h.rep γ * G z = G (j γ • z) * h'.rep γ := by
  have hD : IsClosed (U.D₀ ∪ U.D₁) := hD₀.union hD₁
  -- the shifts over the charts
  let S₀ := fun z => AffineTorsor.IsShift q.hom₀ q'.hom₀ (dualPoint U.v₀ z)
    ((h.family hD₀ z).comp σ₀) ((h'.family hD₀ z).comp σ₀)
  let S₁ := fun z => AffineTorsor.IsShift q.hom₁ q'.hom₁ (dualPoint U.v₁ z)
    ((h.family hD₁ z).comp σ₁) ((h'.family hD₁ z).comp σ₁)
  let S := fun z => AffineTorsor.IsShift q.homOverlap q'.homOverlap (dualPoint U.v z)
    ((h.family hD z).comp σ) ((h'.family hD z).comp σ)
  have hS₀ : ∀ z, ∃! g, S₀ z g := fun z => AffineTorsor.existsUnique_isShift
    (h.family_algebraMap hD₀ (fun φ hφ => (hσ φ hφ).1) hθ z)
    (h'.family_algebraMap hD₀ (fun φ hφ => (hσ φ hφ).1) hθ' z)
  have hS₁ : ∀ z, ∃! g, S₁ z g := fun z => AffineTorsor.existsUnique_isShift
    (h.family_algebraMap hD₁ (fun φ hφ => (hσ φ hφ).2.1) hθ z)
    (h'.family_algebraMap hD₁ (fun φ hφ => (hσ φ hφ).2.1) hθ' z)
  have hS : ∀ z, ∃! g, S z g := fun z => AffineTorsor.existsUnique_isShift
    (h.family_algebraMap hD (fun φ hφ => (hσ φ hφ).2.2.1) hθ z)
    (h'.family_algebraMap hD (fun φ hφ => (hσ φ hφ).2.2.1) hθ' z)
  -- they agree over the overlap
  have h₀ : ∀ (z : {z // z ∉ U.D₀ ∪ U.D₁}) g, S z g → S₀ ⟨z, fun h => z.2 (.inl h)⟩ g :=
    fun z g hg => by
    have h1 := hg.comp (h₁' := q.hom₀) (h₂' := q'.hom₀) (i := T.ι₀) (i' := T'.ι₀) q.comm₀ q'.comm₀
    have h2 : ∀ {a b : ℝ → (Γ →* K)} (h : IsCurvePair ι ρ V a b),
        ((h.family hD z).comp σ).comp T.ι₀.toAlgHom =
          (h.family hD₀ ⟨z, fun h => z.2 (.inl h)⟩).comp σ₀ := fun h => AlgHom.ext fun x =>
      h.family_congr hD hD₀ fun φ hφ => (hσ φ hφ).2.2.2.1 z x
    have h3 : (dualPoint U.v z).comp ((C.res₀ ℂ[ε]).restrictScalars ℂ) =
        dualPoint U.v₀ ⟨z, fun h => z.2 (.inl h)⟩ := Algebra.TensorProduct.ext' fun s a => by
      simp [dualPoint, U.apply_i₀]
    rwa [h2, h2, h3] at h1
  have h₁ : ∀ (z : {z // z ∉ U.D₀ ∪ U.D₁}) g, S z g → S₁ ⟨z, fun h => z.2 (.inr h)⟩ g :=
    fun z g hg => by
    have h1 := hg.comp (h₁' := q.hom₁) (h₂' := q'.hom₁) (i := T.ι₁) (i' := T'.ι₁) q.comm₁ q'.comm₁
    have h2 : ∀ {a b : ℝ → (Γ →* K)} (h : IsCurvePair ι ρ V a b),
        ((h.family hD z).comp σ).comp T.ι₁.toAlgHom =
          (h.family hD₁ ⟨z, fun h => z.2 (.inr h)⟩).comp σ₁ := fun h => AlgHom.ext fun x =>
      h.family_congr hD hD₁ fun φ hφ => (hσ φ hφ).2.2.2.2 z x
    have h3 : (dualPoint U.v z).comp ((C.res₁ ℂ[ε]).restrictScalars ℂ) =
        dualPoint U.v₁ ⟨z, fun h => z.2 (.inr h)⟩ := Algebra.TensorProduct.ext' fun s a => by
      simp [dualPoint, U.apply_i₁]
    rwa [h2, h2, h3] at h1
  have hG : ∀ z : ℍ, ∃ g, (∀ hz, S₀ ⟨z, hz⟩ g) ∧ ∀ hz, S₁ ⟨z, hz⟩ g := fun z => by
    by_cases h0 : z ∈ U.D₀
    · have h1 : z ∉ U.D₁ := U.disjoint.notMem_of_mem_left h0
      obtain ⟨g, hg, -⟩ := hS₁ ⟨z, h1⟩
      exact ⟨g, fun h => absurd h0 h, fun _ => hg⟩
    · by_cases h1 : z ∈ U.D₁
      · obtain ⟨g, hg, -⟩ := hS₀ ⟨z, h0⟩
        exact ⟨g, fun _ => hg, fun h => absurd h1 h⟩
      · have h2 : z ∉ U.D₀ ∪ U.D₁ := fun h => h.elim h0 h1
        obtain ⟨g, hg, -⟩ := hS ⟨z, h2⟩
        exact ⟨g, fun _ => h₀ ⟨z, h2⟩ g hg, fun _ => h₁ ⟨z, h2⟩ g hg⟩
  choose G hG₀ hG₁ using hG
  have hG₀' : ∀ z : {z // z ∉ U.D₀}, AffineTorsor.IsShift q.hom₀ q'.hom₀ (dualPoint U.v₀ z)
      ((h.family hD₀ z).comp σ₀) ((h'.family hD₀ z).comp σ₀) (G z) := fun z => hG₀ z z.2
  have hG₁' : ∀ z : {z // z ∉ U.D₁}, AffineTorsor.IsShift q.hom₁ q'.hom₁ (dualPoint U.v₁ z)
      ((h.family hD₁ z).comp σ₁) ((h'.family hD₁ z).comp σ₁) (G z) := fun z => hG₁ z z.2
  refine ⟨G, fun c z => ?_, fun γ z => ?_⟩
  all_goals by_cases h0 : z ∈ U.D₀
  · exact U.isChart₁.differentiableAt_shift hD₁ h h' hG₁' c (U.disjoint.notMem_of_mem_left h0)
  · exact U.isChart₀.differentiableAt_shift hD₀ h h' hG₀' c h0
  · exact U.isChart₁.rep_mul_shift hD₁ h h' hG₁' (fun φ hφ => (hσ φ hφ).2.1) γ
      (U.disjoint.notMem_of_mem_left h0)
  · exact U.isChart₀.rep_mul_shift hD₀ h h' hG₀' (fun φ hφ => (hσ φ hφ).1) γ h0

end UnitaryBundles
