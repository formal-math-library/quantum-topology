/-
Signs of slow changes and of framings in a frame that turns.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurnedBorders
import Canon.Lemmas.FloerApplications.Taubes.Systems.TurnedSystems

/-!
# Signs in turning frames

The signs of systems on the cylinder change by signs `e` of their limits if functions are read in
another frame. Then the same holds for the signs of slow changes between loops and for the signs of
framings of the operators of ends.

## Main results

* `FarFloer.Taubes.AreSlowSigns.framedLoop`: slow changes.
* `FarFloer.Taubes.HasEndSign.framedLoop`: framings.
* `FarFloer.Taubes.AreLoopSigns.exists_turn`: the same signs `e` serve for all of them.
-/

open Complex EmbeddedContact Function MeasureTheory Set
open FurtherProofs.InstantonKnot (BorderFunction)
open SingularInstanton (Border relSign)
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section Reading

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {F : U →ₗ[ℝ] U'} {G : T →ₗ[ℝ] T'}
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {U0' : Set U'} {T0' : Set T'} {D : U → T} {D' : U' → T'}
  {b c : Border U T} {b' c' : Border U' T'}

/-- Relative signs do not change if all forms are admitted, even if the borders are no framings. -/
private theorem relSign_eq (h : IsIdentification F G U0 T0 univ U0' T0' univ)
    (hG : ∀ w, G w ∈ T0' → w ∈ T0) (hD : ∀ u ∈ U0, D' (F u) = G (D u)) (hb : IsReading F G b b')
    (hc : IsReading F G c c') : relSign D' U0' T0' univ b' c' = relSign D U0 T0 univ b c := by
  have hD' (u : U) (hu : u ∈ U0) : D' (F u) = G (D u) ∧ (G (D u) ∈ T0' → D u ∈ T0) :=
    ⟨hD u hu, hG _⟩
  have h1 {b : Border U T} {b' : Border U' T'} (hb : IsReading F G b b') :
      b'.IsFraming D' U0' T0' univ ↔ b.IsFraming D U0 T0 univ := by
    refine ⟨fun h1 => hb.isFraming h hD' (fun j => ?_) h1,
      hb.isFraming' h hD' fun _ => mem_univ _⟩
    obtain ⟨Q, rfl, -⟩ := hb
    exact hG _ (h1.1 j)
  by_cases h2 : b.IsFraming D U0 T0 univ ∧ c.IsFraming D U0 T0 univ
  · exact hb.relSign_eq h hD' hc h2.1 h2.2 ((h1 hb).2 h2.1) ((h1 hc).2 h2.2)
  · exact (if_neg fun h3 => h2 ⟨(h1 hb).1 h3.1, (h1 hc).1 h3.2.1⟩).trans
      (if_neg fun h3 => h2 ⟨h3.1, h3.2.1⟩).symm

/-- The admitted unknowns alone. -/
private theorem isIdentification_subtype (hF : BijOn F U0 U0') (hG : BijOn G T0 T0') :
    IsIdentification (F ∘ₗ U0.subtype) G ⊤ T0 univ U0' T0' univ := by
  have h : Injective (F ∘ₗ U0.subtype) := fun u v h => Subtype.ext (hF.injOn u.2 v.2 h)
  refine ⟨⟨fun u _ => hF.mapsTo u.2, h.injOn, fun v hv => ?_⟩, hG,
    image_univ_of_surjective h.surjective_comp_right⟩
  obtain ⟨u, hu, rfl⟩ := hF.surjOn hv
  exact ⟨⟨u, hu⟩, trivial, rfl⟩

/-- Relative signs only depend on the values of the borders on admitted unknowns. -/
private theorem relSign_eq_of_eqOn (hF : BijOn F U0 U0') (hG' : BijOn G T0 T0')
    (hG : ∀ w, G w ∈ T0' → w ∈ T0) (hD : ∀ u ∈ U0, D' (F u) = G (D u)) {P : U' → Fin b.n → ℝ}
    (hP : ∀ u ∈ U0, P (F u) = b.Q u) {Q : U' → Fin c.n → ℝ} (hQ : ∀ u ∈ U0, Q (F u) = c.Q u) :
    relSign D' U0' T0' univ ⟨b.m, b.n, fun j => G (b.ψ j), P, b.M⟩
      ⟨c.m, c.n, fun j => G (c.ψ j), Q, c.M⟩ = relSign D U0 T0 univ b c := by
  let r (b : Border U T) : Border U0 T := ⟨b.m, b.n, b.ψ, fun u => b.Q u, b.M⟩
  have h1 (b : Border U T) : IsReading (LinearMap.id ∘ₗ U0.subtype) LinearMap.id (r b) b :=
    ⟨b.Q, rfl, fun _ => rfl⟩
  exact (relSign_eq (b := r b) (c := r c) (D := fun u : U0 => D u)
    (isIdentification_subtype hF hG') hG (fun u _ => hD u u.2) ⟨P, rfl, fun u => hP u u.2⟩
    ⟨Q, rfl, fun u => hQ u u.2⟩).trans (relSign_eq (D := fun u : U0 => D u)
      (isIdentification_subtype (bijOn_id _) (bijOn_id _)) (fun _ => id) (fun _ _ => rfl)
        (h1 b) (h1 c)).symm

end Reading

section Integral

variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hp : ∀ s t, F (s, t + 1) = F (s, t))
  {R : ℝ} (hR : ∀ s t, R ≤ |s| → F (s, t) = 0)

include hF hp hR

private theorem integral_onCylinder :
    ∫ p, onCylinder F p ∂circleMetric.cylinder.volume = ∫ s, ∫ t in (0 : ℝ)..1, F (s, t) := by
  have h1 := (contMDiff_onCylinder hF hp).continuous
  have h2 : Integrable (onCylinder F) circleMetric.cylinder.volume :=
    h1.integrable_of_hasCompactSupport (.intro ((isCompact_Icc (a := -R) (b := R)).prod
      isCompact_univ) fun p hp => hR _ _ (by
        by_contra! h
        exact hp ⟨⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩, mem_univ _⟩))
  rw [circleMetric.volume_cylinder] at h2 ⊢
  rw [integral_prod _ h2]
  refine integral_congr_ae (.of_forall fun s => ?_)
  refine (integral_circleMetric (f := fun z => onCylinder F (s, z))
    (h1.comp (.prodMk_right s))).trans ?_
  simp only [onCylinder_exp hp]

/-- Integrals over the cylinder do not change if it is turned. -/
private theorem integral_onCylinder_add (θ : ℝ) :
    ∫ p, onCylinder (fun q => F (q.1, q.2 + θ)) p ∂circleMetric.cylinder.volume =
      ∫ p, onCylinder F p ∂circleMetric.cylinder.volume := by
  have h1 := integral_onCylinder (F := fun q => F (q.1, q.2 + θ))
    (hF.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)))
    (fun s t => (congrArg (fun t => F (s, t)) (add_right_comm t 1 θ)).trans (hp s _))
    fun s t => hR s _
  rw [h1, integral_onCylinder hF hp hR]
  refine integral_congr_ae (.of_forall fun s => ?_)
  have h2 : Periodic (fun t => F (s, t)) 1 := hp s
  refine (intervalIntegral.integral_comp_add_right (fun t => F (s, t)) θ).trans ?_
  rw [zero_add, add_comm, h2.intervalIntegral_add_eq θ 0, zero_add]

end Integral

variable {u : ℝ → ℂ}

section Border

variable {b : ValueBorder (ℝ × ℝ)} (hb : b.IsTest)

include hb

private theorem isTest_turn (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1) (θ : ℝ) :
    (b.turn θ u).IsTest := by
  have key {f : ℝ × ℝ → ℂ} (hf : f ∈ range b.unknown ∪ range b.equation) :
      let g (p : ℝ × ℝ) := conj (u p.2) * f (p.1, p.2 + θ)
      ContDiff ℝ ∞ g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
        ∃ R : ℝ, ∀ s t, R ≤ |s| → g (s, t) = 0 := by
    obtain ⟨h2, h3, R, h4⟩ := hb f hf
    refine ⟨(conjCLE.contDiff.comp (hu.comp contDiff_snd)).mul
      (h2.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))), fun s t => ?_, R,
        fun s t hs => (congrArg _ (h4 s _ hs)).trans (mul_zero _)⟩
    change conj (u (t + 1)) * f (s, t + 1 + θ) = conj (u t) * f (s, t + θ)
    rw [hp, add_right_comm, h3]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  exacts [key (.inl ⟨i, rfl⟩), key (.inr ⟨i, rfl⟩)]

/-- The equations in another frame. -/
private theorem weightedCylinder_turn_Q (h1 : ∀ t, ‖u t‖ = 1) (r θ : ℝ) {f : CylinderField}
    (hf : f ∈ cylinderFields) : ((b.turn θ u).weightedCylinder r).Q (turnedField θ u f) =
      (b.weightedCylinder r).Q f := by
  funext i
  obtain ⟨h2, h3, R, h4⟩ := hb (b.equation i) (.inr ⟨i, rfl⟩)
  have h5 := isPeriodicField_of_mem hf
  refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) (integral_onCylinder_add
    (F := fun q => ⟪b.equation i q, Real.exp (r * q.1) * f q.1 q.2⟫) (R := R)
      (h2.inner ℝ (.mul (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst).exp) h5.smooth))
        (fun s t => congrArg₂ (fun a c : ℂ => ⟪a, Real.exp (r * s) * c⟫) (h3 s t) (h5.periodic s t))
          (fun s t hs => (congrArg (⟪·, _⟫) (h4 s t hs)).trans (inner_zero_left _)) θ)
  have h6 (a c x v : ℂ) (hv : ‖v‖ = 1) : ⟪conj v * a, x * (conj v * c)⟫ = ⟪a, x * c⟫ := by
    have h7 : v * conj v = 1 := by
      rw [mul_conj', hv]
      simp
    rw [Complex.inner, Complex.inner, map_mul, conj_conj]
    refine congrArg re ?_
    linear_combination x * c * conj a * h7
  exact h6 _ _ _ _ (h1 _)

private theorem relSign_turn (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1) (h1 : ∀ t, ‖u t‖ = 1)
    (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (g : Border CylinderField CylinderField) (r θ : ℝ) :
    relSign (cylinderOperator fun s => framedLoop 1 θ u (S s)) cylinderFields cylinderFields univ
        (turnedBorder θ u g) ((b.turn θ u).weightedCylinder r) =
      relSign (cylinderOperator S) cylinderFields cylinderFields univ g (b.weightedCylinder r) := by
  have h2 := isIdentification_turnedField_univ hu hp h1 θ
  refine Eq.trans (congrArg (relSign _ _ _ _ _) ?_) (relSign_eq_of_eqOn (b := g)
    (c := b.weightedCylinder r) h2.bijOn h2.bijOn'
    (fun f => (turnedField_mem_cylinderFields_iff hu hp h1).1)
    (fun f => cylinderOperator_turnedField hu h1) (P := (turnedBorder θ u g).Q)
    (fun f _ => congrArg g.Q (turnedField_left_inv h1 θ f))
    (Q := ((b.turn θ u).weightedCylinder r).Q) fun f => weightedCylinder_turn_Q hb h1 r θ)
  exact congrArg (Sigma.mk b.m) (congrArg (Sigma.mk b.n) (congrArg (·, _) (funext fun j =>
    funext fun s => funext fun t => mul_left_comm _ _ _)))

end Border

theorem framedLoop_sub_smul_id (h1 : ∀ t, ‖u t‖ = 1) (r θ : ℝ) (A : ℝ → ℂ →L[ℝ] ℂ) :
    framedLoop 1 θ u (fun t => A t - r • .id ℝ ℂ) =
      fun t => framedLoop 1 θ u A t - r • .id ℝ ℂ := by
  refine funext fun t => ContinuousLinearMap.ext fun z => ?_
  have h2 : conj (u t) * u t = 1 := by
    rw [conj_mul', h1]
    simp
  simp only [framedLoop_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, real_smul,
    ofReal_one]
  linear_combination (-r * z) * h2

variable {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {e : (ℝ → ℂ →L[ℝ] ℂ) → ℤ} {θ : ℝ}
  (h : ∀ ℓ : CylinderSystem, ℓ.IsRegular → (ℓ.turn θ u).IsRegular ∧
    (ℓ.turn θ u).signBy σ₀ = e (ℓ.limit 1) * e (ℓ.limit (-1)) * ℓ.signBy σ₀)

include h

/-- **Slow changes** in a turning frame. -/
theorem AreSlowSigns.framedLoop {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
    {A : V → ℝ → ℂ →L[ℝ] ℂ} {E : V → ℤ} (hE : AreSlowSigns σ₀ K A E) (he : ∀ A, e A * e A = 1) :
    AreSlowSigns σ₀ K (fun x => EmbeddedContact.framedLoop 1 θ u (A x)) fun x => e (A x) * E x := by
  obtain ⟨hE, c, hc, h1⟩ := hE
  refine ⟨fun x hx => ?_, c, hc, fun ψ L hψ hψc hL => ?_⟩
  · linear_combination E x * E x * he (A x) + hE x hx
  · obtain ⟨h2, h3⟩ := h1 ψ L hψ hψc hL
    obtain ⟨h4, h5⟩ := h _ h2
    have h6 : CylinderSystem.turn ⟨fun p => A (ψ p.1) p.2, fun σ => A (L σ), 0, 0, Fin.elim0,
        Fin.elim0⟩ θ u = ⟨fun p => EmbeddedContact.framedLoop 1 θ u (A (ψ p.1)) p.2,
          fun σ => EmbeddedContact.framedLoop 1 θ u (A (L σ)), 0, 0, Fin.elim0, Fin.elim0⟩ :=
      congrArg₂ (fun f g => CylinderSystem.mk _ _ ⟨0, 0, f, g⟩) (funext fun i => i.elim0)
        (funext fun i => i.elim0)
    rw [h6] at h4 h5
    refine ⟨h4, h5.trans ?_⟩
    rw [h3]
    ring

/-- **Framings** in a turning frame. -/
theorem HasEndSign.framedLoop {r : ℝ} {A : ℝ → ℂ →L[ℝ] ℂ} {g : Border CylinderField CylinderField}
    {s : ℤ} (hs : HasEndSign σ₀ r A g s) (hu : ContDiff ℝ ∞ u) (hp : Periodic u 1)
    (h1 : ∀ t, ‖u t‖ = 1) (he : ∀ A, (∀ t z, A t (I * z) = I * A t z) → e A = 1) :
    HasEndSign σ₀ r (EmbeddedContact.framedLoop 1 θ u A) (turnedBorder θ u g)
      (e (fun t => A t - r • .id ℝ ℂ) * s) := by
  obtain ⟨b, hb, h2, rfl⟩ := hs
  obtain ⟨h3, h4⟩ := h _ h2
  set S := switchedPotential A fun t => complexPart (A t)
  have h5 : switchedPotential (EmbeddedContact.framedLoop 1 θ u A) (fun t =>
      complexPart (EmbeddedContact.framedLoop 1 θ u A t)) =
        fun s => EmbeddedContact.framedLoop 1 θ u (S s) := by
    simp only [complexPart_framedLoop]
    exact switchedPotential_framedLoop θ u A _
  have h6 : (CylinderSystem.mk (fun q => S q.1 q.2 - r • .id ℝ ℂ)
      (fun τ t => (if τ = 1 then A t else complexPart (A t)) - r • .id ℝ ℂ) b).turn θ u =
      ⟨fun q => EmbeddedContact.framedLoop 1 θ u (S q.1) q.2 - r • .id ℝ ℂ, fun τ t =>
        (if τ = 1 then EmbeddedContact.framedLoop 1 θ u A t else
          complexPart (EmbeddedContact.framedLoop 1 θ u A t)) - r • .id ℝ ℂ, b.turn θ u⟩ := by
    refine congrArg₂ (CylinderSystem.mk · · _) (funext fun q => ?_) (funext fun τ => ?_)
    · exact congrFun (framedLoop_sub_smul_id h1 r θ (S q.1)) q.2
    · refine (framedLoop_sub_smul_id h1 r θ _).trans ?_
      simp only [complexPart_framedLoop]
      split_ifs <;> rfl
  have h7 : e (fun t => complexPart (A t) - r • .id ℝ ℂ) = 1 := he _ fun t z => by
    simp only [sub_apply, complexPart_commutes, smul_apply, ContinuousLinearMap.id_apply, real_smul]
    ring
  refine ⟨b.turn θ u, isTest_turn hb hu hp θ, ?_⟩
  dsimp only
  rw [h5, ← h6]
  refine ⟨h3, ?_⟩
  rw [h4, relSign_turn hb hu hp h1]
  simp only [if_true, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), h7]
  ring

omit h in
/-- **Signs in a turning frame**: systems, slow changes and framings. -/
theorem AreLoopSigns.exists_turn {dg : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} (hσ : AreLoopSigns σ₀ dg)
    (hu : ContDiff ℝ ∞ u) (hup : Periodic u 1) (hu1 : ∀ t, ‖u t‖ = 1) (θ : ℝ) :
    ∃ e : (ℝ → ℂ →L[ℝ] ℂ) → ℤ, (∀ A, e A * e A = 1) ∧
      (∀ A, (∀ t z, A t (I * z) = I * A t z) → e A = 1) ∧
      (∀ ℓ : CylinderSystem, ℓ.IsRegular → (ℓ.turn θ u).IsRegular ∧
        (ℓ.turn θ u).signBy σ₀ = e (ℓ.limit 1) * e (ℓ.limit (-1)) * ℓ.signBy σ₀) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set V}
        {A : V → ℝ → ℂ →L[ℝ] ℂ} {E : V → ℤ}, AreSlowSigns σ₀ K A E →
          AreSlowSigns σ₀ K (fun x => EmbeddedContact.framedLoop 1 θ u (A x))
            fun x => e (A x) * E x) ∧
      ∀ {r A g s}, HasEndSign σ₀ r A g s →
        HasEndSign σ₀ r (EmbeddedContact.framedLoop 1 θ u A) (turnedBorder θ u g)
          (e (fun t => A t - r • .id ℝ ℂ) * s) := by
  obtain ⟨e, he, heI, h⟩ := hσ.exists_signBy_turn hu hup hu1 θ
  exact ⟨e, he, heI, h, fun hE => hE.framedLoop h he, fun hs => hs.framedLoop h hu hup hu1 heI⟩

end FarFloer.Taubes
