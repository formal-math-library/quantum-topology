/-
The linearised equations of two rectangles that correspond under a change of variable.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.BoundedChange
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.PointwiseEquiv
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedExpression
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCovering

/-!
# The equation under a change of variable and of charts

A change of variable between the strips of two rectangles followed by the change between two chart
families gives isomorphisms of the sections and of the right-hand sides, and at a zero these carry
the derivative of one equation of rectangles into that of the other.

## Main results

* `FloerTheory.RectangleSigns.fderiv_bandExpr_zero`: the derivative at the height of the chart.
* `FloerTheory.RectangleSigns.fderiv_jetExpr_turned`: the derivatives of the expressions.
* `FloerTheory.RectangleSigns.exists_changedSections`, `exists_changedFields`: the isomorphisms.
* `FloerTheory.RectangleSigns.rectangleDeriv_change_ae`: **the derivatives correspond**.
* `FloerTheory.RectangleSigns.exists_changeConjugation`: the conjugation.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

section Pointwise

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {C : Finset ℝ} {U : Set (P × ℝ)} {ρ R : ℝ} {a : TR.LeadCoeff d (P × ℝ)}
  {b : TR.ZeroCoeff d (P × ℝ)} {w : ℝ → ℝ} {x : ℝ × ℝ} {c : P} {z : TR.Jet d}

/-- **At the height of the chart** the derivative of the expression of rectangles in the jet is
that of the expression of the punctured strip. -/
theorem fderiv_bandExpr_zero (hab : Punctured.IsPuncturedCoeff C U ρ R a b)
    (hx : x ∈ Punctured.puncturedStrip C) (hc : (c, 0) ∈ U)
    (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ) (v : TR.Jet d) :
    bandExpr w a (Punctured.scaledZero C b) x ((c, 0), z) =
        TR.jetExpr a (Punctured.scaledZero C b) x ((c, 0), z) ∧
      fderiv ℝ (bandExpr w a (Punctured.scaledZero C b) x) ((c, 0), z) (((0 : P), (0 : ℝ)), v) =
        fderiv ℝ (fun z => TR.jetExpr a (Punctured.scaledZero C b) x ((c, 0), z)) z v := by
  refine ⟨by simp [bandExpr], ?_⟩
  have h : HasFDerivAt (fun z => TR.jetExpr a (Punctured.scaledZero C b) x ((c, 0), z))
      ((fderiv ℝ (TR.jetExpr a (Punctured.scaledZero C b) x) ((c, 0), z)).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (TR.Jet d))) z :=
    (Punctured.differentiableAt_jetExpr hab hc hx hz).2.hasFDerivAt.comp z
      (hasFDerivAt_prodMk_right _ z)
  rw [(hasFDerivAt_bandExpr hab hx (z := ((c, 0), z)) hc hz).2, h.fderiv]
  simp [Prod.mk_zero_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {C' : Finset ℝ} {U₁ U₂ : Set Q}
  {ρ' R' : ℝ} {α α' : TR.LeadCoeff d Q} {β β' : TR.ZeroCoeff d Q} {o : Q}
  {T T' : ℂ → ℂ} {g : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)}
  {J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

/-- **At a zero the derivatives of the two stored expressions** are related as the expressions
are. -/
theorem fderiv_jetExpr_turned (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hgx : g x = holoMap T x)
    (hgd : HasFDerivAt g (planeMul (T' (Complex.equivRealProdCLM.symm x))) x)
    (hJ : ∀ q w, J q (J q w) = -w)
    (ha : ∀ v, α (holoMap T x) (o, v) = GLUB.chartA Φ (fun _ => J) (holoMap T x, v) ∧
      β (holoMap T x) (o, v) = GLUB.chartB Φ (fun _ => J) (holoMap T x, v))
    (ha' : ∀ v, α' x (o, v) = GLUB.chartA Φ' (fun _ => J) (x, v) ∧
      β' x (o, v) = GLUB.chartB Φ' (fun _ => J) (x, v))
    (hab : Punctured.IsPuncturedCoeff C' U₁ ρ R α β)
    (hab' : Punctured.IsPuncturedCoeff C U₂ ρ' R' α' β') (ho : o ∈ U₁) (ho' : o ∈ U₂)
    (hx : x ∈ Punctured.puncturedStrip C) (hTx : holoMap T x ∈ Punctured.puncturedStrip C')
    {z : TR.Jet d} (hz : z.1 ∈ ball (0 : Fin d → ℂ) ρ)
    (hm : (x, z.1) ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W')
    (hz' : GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ' (x, z.1) ∈ ball (0 : Fin d → ℂ) ρ')
    (h0 : TR.jetExpr α (Punctured.scaledZero C' β) (holoMap T x) (o, z) = 0) (v : TR.Jet d) :
    fderiv ℝ (fun z => TR.jetExpr α' (Punctured.scaledZero C β') x (o, z))
        (Punctured.scaleJet (Punctured.scale C x)
          (GLUA.transitionJet (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') x
            (Punctured.scaleJet (Punctured.scale C x)⁻¹
              (jetPull 1 0 (changeFactor C C' T T' x) z))))
        (Punctured.scaleJet (Punctured.scale C x)
          (fderiv ℝ (GLUA.transitionJet (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') x)
            (Punctured.scaleJet (Punctured.scale C x)⁻¹
              (jetPull 1 0 (changeFactor C C' T T' x) z))
            (Punctured.scaleJet (Punctured.scale C x)⁻¹
              (jetPull 1 0 (changeFactor C C' T T' x) v)))) =
      Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') (x, z.1)
        (conjAction (α (holoMap T x) (o, z.1)) (changeFactor C C' T T' x)
          (fderiv ℝ (fun z => TR.jetExpr α (Punctured.scaledZero C' β) (holoMap T x) (o, z))
            z v)) := by
  set Φt := fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)
  set Vt := Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V
  set τ := GLUA.transition Φt Ψ'
  set σ := Punctured.scale C x
  set κ := changeFactor C C' T T' x
  set D := GLUA.transitionDomain Φt Vt W'
  set ι : TR.Jet d →L[ℝ] TR.Jet d := (Punctured.scaleJet σ⁻¹).comp (jetPull 1 0 κ)
  have hft := hf.comp_base hO hg
  have hD : IsOpen D := GLUA.isOpen_transitionDomain hft hf'
  have hτ : ContDiffOn ℝ ∞ τ D := GLUA.contDiffOn_transition hft hf'
  have hι : ∀ z : TR.Jet d, (ι z).1 = z.1 := fun z => by
    simp [ι, Punctured.scaleJet_apply]
  have hπ : Continuous fun z : TR.Jet d => (x, z.1) := continuous_const.prodMk continuous_fst
  have hτj := GLUA.fderiv_transitionJet hD hτ (z := ι z) (x := x) (by rwa [hι])
  have hA : HasFDerivAt (fun z => Punctured.scaleJet σ (GLUA.transitionJet τ x (ι z))) _ z :=
    (Punctured.scaleJet σ).hasFDerivAt.comp z (hτj.1.hasFDerivAt.comp z ι.hasFDerivAt)
  have hαd : DifferentiableAt ℝ (fun z : TR.Jet d => α (holoMap T x) (o, z.1)) z :=
    (((hab.contDiffOn_lead.comp (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_id)).contDiffOn (fun v hv => ⟨hTx, ho, hv⟩)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).comp z differentiableAt_fst
  have hFs : ContDiffOn ℝ ∞ (Punctured.fibreField τ) D :=
    (hτ.fderiv_of_isOpen hD le_rfl).clm_comp contDiffOn_const
  have hFd : DifferentiableAt ℝ (fun z : TR.Jet d => Punctured.fibreField τ (x, z.1)) z :=
    DifferentiableAt.comp (g := Punctured.fibreField τ) z
      ((hFs.contDiffAt (hD.mem_nhds hm)).differentiableAt (by simp))
      ((differentiableAt_const x).prodMk differentiableAt_fst)
  have hLd : DifferentiableAt ℝ (fun z : TR.Jet d =>
      (Punctured.fibreField τ (x, z.1)).comp (conjAction (α (holoMap T x) (o, z.1)) κ)) z :=
    hFd.clm_comp ((differentiableAt_const _).sub (hαd.const_smul κ.im))
  have key := fderiv_apply_fderiv_of_eventuallyEq
    (e := fun z => TR.jetExpr α (Punctured.scaledZero C' β) (holoMap T x) (o, z))
    (e' := fun z => TR.jetExpr α' (Punctured.scaledZero C β') x (o, z))
    (A := fun z => Punctured.scaleJet σ (GLUA.transitionJet τ x (ι z)))
    (mem_of_superset ((hD.preimage hπ).mem_nhds hm) fun z' hz' =>
      jetExpr_turned hf hf' hO hg hgx hgd hJ ha ha' hz')
    ((Punctured.differentiableAt_jetExpr hab ho hTx hz).2.comp z
      (hasFDerivAt_prodMk_right o z).differentiableAt)
    ((Punctured.differentiableAt_jetExpr hab' ho' hx (by
      show τ (x, (ι z).1) ∈ _
      rwa [hι])).2.comp _ (hasFDerivAt_prodMk_right o _).differentiableAt)
    hA.differentiableAt hLd h0 v
  rw [hA.fderiv] at key
  exact key

end Pointwise

section Change

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} {k k₁ : ℝ} {hk : 1 / 5 ≤ k} {hk₁ : 1 / 5 ≤ k₁}
  {T T' : ℂ → ℂ} {Λ : RectangleW d hk₁ ≃L[ℝ] RectangleW d hk}
  {ξ : RectangleW d hk₁} {ξ' : RectangleW d hk}

variable (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
  (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
  (hT : Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
    (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
    (Λ ξ) ξ')

include hf hf' hO hg hT

variable (hrep : ∀ η, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
  Punctured.rep (Λ η) p = Punctured.rep η (holoMap T p))

include hrep

/-- Along the sections the derivative of the change is the quotient of those of the two families at
corresponding points. -/
theorem fibreField_shifted
    (hgc : EqOn g (holoMap T) (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    {p : ℝ × ℝ} (hp : p ∈ interior strip) (w : Fin d → ℂ) :
    GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p)
        (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
          (p, Punctured.rep (Λ ξ) p) w) =
        GLUB.fibreDeriv Φ
          (holoMap T p, Punctured.rep ξ (holoMap T p)) w ∧
      Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
          (p, Punctured.rep (Λ ξ) p) w =
        (GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p)).inverse (GLUB.fibreDeriv Φ
          (holoMap T p, Punctured.rep ξ (holoMap T p)) w) := by
  have hp' := Punctured.interior_strip_subset (C := ({0, k} : Finset ℝ)) hp
  obtain ⟨hm, e⟩ := fibreField_changeAlong hf hf' hO hg (hT.mem p hp')
  have h : GLUB.fibreDeriv Φ (g p, Punctured.rep (Λ ξ) p) w =
      GLUB.fibreDeriv Φ'
        (p, turnTransition Φ Ψ' ((p, g p), Punctured.rep (Λ ξ) p))
        (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
          (p, Punctured.rep (Λ ξ) p) w) :=
    (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L w)
      (fibreDeriv_pairChange hf hf' hm)).trans
      (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => GLUB.fibreDeriv Φ'
        (p, turnTransition Φ Ψ' ((p, g p), Punctured.rep (Λ ξ) p)) (L w)) e.symm)
  have h₁ : turnTransition Φ Ψ' ((p, g p), Punctured.rep (Λ ξ) p) =
      Punctured.rep ξ' p := hT.eq_rep p hp'
  have hv : (p, turnTransition Φ Ψ' ((p, g p), Punctured.rep (Λ ξ) p)) ∈ V' :=
    (hf'.right_inv _ hm.2).1
  rw [h₁] at h hv
  rw [hgc hp'] at h
  rw [← hrep ξ p hp', h]
  exact ⟨rfl, ((hf'.isInvertible _ hv).inverse_apply_self _).symm⟩

variable (hsη : ContDiffOn ℝ ∞ (Punctured.rep (Λ ξ)) (interior strip))
  (hinv : ∀ q ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W',
    (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).IsInvertible)
  (hb : ∃ B : ℝ, ∀ x ∈ interior strip,
    let F := fun q =>
      (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).inverse
    let q := (x, Punctured.rep (Λ ξ) x)
    ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
      Punctured.scale ({0, k} : Finset ℝ) x *
        ‖(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)

include hsη hinv hb

/-- **The turn and the change on the sections**: an isomorphism, with its jets and values. -/
theorem exists_changedSections :
    ∃ P : RectangleW d hk₁ ≃L[ℝ] RectangleW d hk,
      (∀ η, ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ),
        (P η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x =
          Punctured.fieldJet
            (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
              (x, Punctured.rep (Λ ξ) x))
            (Punctured.scale ({0, k} : Finset ℝ) x • fderiv ℝ (fun y =>
              Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
                (y, Punctured.rep (Λ ξ) y)) x)
            ((Λ η :
              Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x)) ∧
      ∀ η, ∀ x ∈ interior strip, Punctured.rep (P η) x =
        Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
          (x, Punctured.rep (Λ ξ) x)
          (Punctured.rep η (holoMap T x)) := by
  set τ := GLUA.transition (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)) Ψ'
  set ξt := Λ ξ
  have hft := hf.comp_base hO hg
  have hD := GLUA.isOpen_transitionDomain hft hf'
  have hFs : ContDiffOn ℝ ∞ (Punctured.fibreField τ) (GLUA.transitionDomain
      (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W') :=
    ((GLUA.contDiffOn_transition hft hf').fderiv_of_isOpen hD le_rfl).clm_comp contDiffOn_const
  obtain ⟨G, hG⟩ := Punctured.exists_graphEquiv (p := 4) (by norm_num) (by norm_num) hD hFs
    hinv hsη hT.mem hT.bounded hb hT.real
  have := Punctured.completeSpace_puncturedSections (d := d)
    (hC := isSpaced_pair hk) (p := 4) (by norm_num) (by norm_num)
  have hGc : Continuous G := continuous_of_ae_apply (by norm_num) (by norm_num) G.toLinearMap
    (L := fun x => Punctured.fieldJet (Punctured.fibreField τ (x, Punctured.rep ξt x))
      (Punctured.scale ({0, k} : Finset ℝ) x •
        fderiv ℝ (fun y => Punctured.fibreField τ (y, Punctured.rep ξt y)) x))
    (fun x => by unfold Punctured.fieldJet; fun_prop) hG
  refine ⟨Λ.trans (G.toContinuousLinearEquivOfContinuous hGc),
    fun η => hG _, fun η x hx => ?_⟩
  rw [← hrep η x (Punctured.interior_strip_subset hx)]
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := Punctured.rep (G (Λ η)))
    (g := fun y => Punctured.fibreField τ (y, Punctured.rep ξt y)
      (Punctured.rep (Λ η) y)) ?_ isOpen_interior
    ((Punctured.continuousOn_rep _).mono Punctured.interior_strip_subset)
    ((hFs.continuousOn.comp ((continuousOn_id.prodMk (Punctured.continuousOn_rep ξt)).mono
      Punctured.interior_strip_subset) fun y hy =>
        hT.mem y (Punctured.interior_strip_subset hy)).clm_apply
      ((Punctured.continuousOn_rep _).mono Punctured.interior_strip_subset)) hx
  refine ae_restrict_of_ae_restrict_of_subset interior_subset
    ((Punctured.absolutelyContinuous_puncturedMeasure (C := ({0, k} : Finset ℝ))).ae_le ?_)
  filter_upwards [Punctured.rep_ae_eq (G (Λ η)),
    Punctured.rep_ae_eq (Λ η), hG (Λ η)] with y h₁ h₂ h₃
  rw [← h₁, ← h₂]
  exact congrArg Prod.fst h₃

omit hsη hrep in
/-- **The change of variable and of charts on the right-hand sides**, for an isomorphism given at
almost every point by a field. -/
theorem exists_changedFields {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (Q₀ : RectangleE d k₁ ≃L[ℝ] RectangleE d k)
    (hQ₀ : ∀ f, ⇑(Q₀ f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
      conjAction (A (holoMap T x))
        (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' x) (f (holoMap T x))) :
    ∃ Q : RectangleE d k₁ ≃L[ℝ] RectangleE d k, ∀ f,
      ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
        Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
          (x, Punctured.rep (Λ ξ) x)
          (conjAction (A (holoMap T x))
            (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' x)
            (f (holoMap T x))) := by
  set τ := GLUA.transition (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)) Ψ'
  set ξt := Λ ξ
  have hft := hf.comp_base hO hg
  have hD := GLUA.isOpen_transitionDomain hft hf'
  obtain ⟨B, hB⟩ := hT.bounded
  obtain ⟨B', hB'⟩ := hb
  have hFs : ContDiffOn ℝ ∞ (Punctured.fibreField τ) (GLUA.transitionDomain
      (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W') :=
    ((GLUA.contDiffOn_transition hft hf').fderiv_of_isOpen hD le_rfl).clm_comp contDiffOn_const
  obtain ⟨N, hN⟩ := exists_mulEquiv (C := ({0, k} : Finset ℝ)) (p := (4 : ℝ≥0∞))
    (F := fun x => Punctured.fibreField τ (x, Punctured.rep ξt x))
    (hFs.continuousOn.comp ((continuousOn_id.prodMk (Punctured.continuousOn_rep ξt)).mono
      Punctured.interior_strip_subset) fun x hx => hT.mem x (Punctured.interior_strip_subset hx))
    (fun x hx => hinv _ (hT.mem x (Punctured.interior_strip_subset hx)))
    ⟨max B B', fun x hx => ⟨(hB x hx).1.trans (le_max_left _ _),
      (hB' x hx).1.trans (le_max_right _ _)⟩⟩
  refine ⟨Q₀.trans N, fun f => ?_⟩
  filter_upwards [hN (Q₀ f), hQ₀ f] with x h₁ h₂
  refine h₁.trans ?_
  rw [h₂]

end Change

section Equation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ} {k k₁ : ℝ} {hk : 1 / 5 ≤ k} {hk₁ : 1 / 5 ≤ k₁}
  {T T' : ℂ → ℂ} {Λ : RectangleW d hk₁ ≃L[ℝ] RectangleW d hk}
  {ξ : RectangleW d hk₁} {ξ' : RectangleW d hk} {ρ ρ' R R' : ℝ}
  {J J' : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {U U' : Set (EuclideanSpace ℝ (Fin 0) × ℝ)}

/-- **The stored jets** of the turned section, of the changed one and of the changed tangent
section at almost every point. -/
theorem changedJets_ae (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hT : Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
      (Λ ξ) ξ')
    (hsη : ContDiffOn ℝ ∞ (Punctured.rep (Λ ξ)) (interior strip))
    (hsξ' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip))
    (hW : IsWeightChange ({0, k} : Finset ℝ) {0, k₁} T T')
    (hΛ : ∀ η, (Λ η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) =
      changeJets hW (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))))
    (hrep : ∀ η, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Punctured.rep (Λ η) p = Punctured.rep η (holoMap T p))
    {η : RectangleW d hk₁} {ζ : RectangleW d hk}
    (hζ : ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ),
      (ζ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x =
        Punctured.fieldJet
          (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
            (x, Punctured.rep (Λ ξ) x))
          (Punctured.scale ({0, k} : Finset ℝ) x • fderiv ℝ (fun y =>
            Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
              (y, Punctured.rep (Λ ξ) y)) x)
          ((Λ η :
            Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x)) :
    ∀ᵐ p ∂puncturedMeasure ({0, k} : Finset ℝ),
      ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
        (holoMap T p)).1 =
          Punctured.rep (Λ ξ) p ∧
        (ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) p =
          Punctured.scaleJet (Punctured.scale ({0, k} : Finset ℝ) p)
            (GLUA.transitionJet (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') p
              (Punctured.scaleJet (Punctured.scale ({0, k} : Finset ℝ) p)⁻¹
                (jetPull 1 0
                  (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' p)
                  ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
                    (holoMap T p))))) ∧
        (ζ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) p =
          Punctured.scaleJet (Punctured.scale ({0, k} : Finset ℝ) p)
            (fderiv ℝ (GLUA.transitionJet (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') p)
              (Punctured.scaleJet (Punctured.scale ({0, k} : Finset ℝ) p)⁻¹
                (jetPull 1 0
                  (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' p)
                  ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
                    (holoMap T p))))
              (Punctured.scaleJet (Punctured.scale ({0, k} : Finset ℝ) p)⁻¹
                (jetPull 1 0
                  (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' p)
                  ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
                    (holoMap T p))))) := by
  have hft := hf.comp_base hO hg
  filter_upwards [hζ, hW.ae_comp (Punctured.rep_ae_eq ξ),
    coeFn_changeJets hW (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))),
    coeFn_changeJets hW (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))),
    hT.jet_ae_eq hft hf' hsη hsξ'] with p h₄ h₇ h₈ h₉ h₁₀
  obtain ⟨hp, e, e'⟩ := h₁₀
  have hp' := Punctured.interior_strip_subset (C := {0, k}) hp
  have hσ := (Punctured.scale_spec ({0, k} : Finset ℝ) p).1.ne'
  have hu : Punctured.scaleJet (Punctured.scale ({0, k} : Finset ℝ) p)⁻¹
      (jetPull 1 0
        (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' p)
        ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
          (holoMap T p))) =
      (Punctured.rep (Λ ξ) p,
        fderiv ℝ (Punctured.rep (Λ ξ)) p (1, 0),
        fderiv ℝ (Punctured.rep (Λ ξ)) p (0, 1)) := by
    rw [← h₈, show changeJets hW
      (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))) =
      (Λ ξ).1 from (hΛ ξ).symm, e]
    simp [Punctured.scaleJet_apply, smul_smul, hσ]
  refine ⟨h₇.trans (hrep ξ p hp').symm, e'.trans (by rw [hu]), h₄.trans ?_⟩
  rw [hu, hΛ, h₉, ← Punctured.fieldJet_scaleJet
    (GLUA.isOpen_transitionDomain hft hf') (GLUA.contDiffOn_transition hft hf')
    ((hsη.contDiffAt (isOpen_interior.mem_nhds hp)).differentiableAt (by simp))
    (hT.mem p hp') _ _, Punctured.scaleJet_inv hσ]

/-- **The derivatives of the two equations correspond** almost everywhere, at a zero. -/
theorem rectangleDeriv_change_ae (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hgc : EqOn g (holoMap T) (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hT : Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
      (Λ ξ) ξ')
    (hsη : ContDiffOn ℝ ∞ (Punctured.rep (Λ ξ)) (interior strip))
    (hsξ' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip))
    (hab : Punctured.IsPuncturedCoeff ({0, k₁} : Finset ℝ) U ρ R
      (rectangleLead k₁ Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero k₁ Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : Punctured.IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J'))
    (hc0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ U)
    (hc0' : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ U')
    (hξ : ∃ r < ρ, ∀ p, ‖Punctured.rep ξ p‖ ≤ r) (hξ' : ∃ r < ρ', ∀ p, ‖Punctured.rep ξ' p‖ ≤ r)
    (hsq : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ u w,
      J (k₁, ζ) u (J (k₁, ζ) u w) = -w)
    (hJ' : ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      J' (k, trianglePoint p) = J (k₁, trianglePoint (holoMap T p)))
    (h0 : rectangleEquation k₁ Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0, 0), ξ) = 0)
    (hW : IsWeightChange ({0, k} : Finset ℝ) {0, k₁} T T')
    (hΛ : ∀ η, (Λ η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) =
      changeJets hW (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))))
    (hrep : ∀ η, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Punctured.rep (Λ η) p = Punctured.rep η (holoMap T p))
    {η : RectangleW d hk₁} {ζ : RectangleW d hk}
    (hζ : ∀ᵐ x ∂puncturedMeasure ({0, k} : Finset ℝ),
      (ζ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x =
        Punctured.fieldJet
          (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
            (x, Punctured.rep (Λ ξ) x))
          (Punctured.scale ({0, k} : Finset ℝ) x • fderiv ℝ (fun y =>
            Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
              (y, Punctured.rep (Λ ξ) y)) x)
          ((Λ η :
            Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) x)) :
    ∀ᵐ p ∂puncturedMeasure ({0, k} : Finset ℝ),
      Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ')
          (p, Punctured.rep (Λ ξ) p)
          (conjAction (rectangleLead k₁ Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (holoMap T p) ((0, 0), Punctured.rep ξ (holoMap T p)))
            (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' p)
            (fderiv ℝ (rectangleEquation k₁ Φ
              fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) ((0, 0), η)
                (holoMap T p))) =
        fderiv ℝ (rectangleEquation k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          ((0, 0), ξ') ((0, 0), ζ) p := by
  have hk0 := pos_of_fifth_le hk
  have hmaps : MapsTo (holoMap T) (interior strip) (interior strip) := fun p hp => by
    rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact hW.mapsTo (mem_interior_strip_iff.1 hp)
  -- the equation
  obtain ⟨hval, hder⟩ := fderiv_rectangleEquation_ae (p := 4) (by norm_num) (by norm_num)
    (pos_of_fifth_le hk₁) hab hc0 hξ
  obtain ⟨-, hder'⟩ := fderiv_rectangleEquation_ae (p := 4) (by norm_num) (by norm_num)
    hk0 hab' hc0' hξ'
  rw [h0] at hval
  filter_upwards [hW.ae_comp (hder (0, 0) η), hder' (0, 0) ζ, hW.ae_comp hval,
    hW.ae_comp (Lp.coeFn_zero (Fin d → ℂ) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))),
    changedJets_ae hf hf' hO hg hT hsη hsξ' hW hΛ hrep hζ, Punctured.rep_ae_eq ξ',
    Punctured.ae_mem_interior ({0, k} : Finset ℝ)]
    with p h₂ h₃ h₅ h₆ hjets hr hp
  obtain ⟨hj, hξ'j, hζj⟩ := hjets
  have hp' := Punctured.interior_strip_subset (C := {0, k}) hp
  have hp'' := Punctured.interior_strip_subset (C := {0, k₁}) (hmaps hp)
  have hjρ : ((ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
      (holoMap T p)).1 ∈ ball (0 : Fin d → ℂ) ρ := by
    obtain ⟨r, hr, hle⟩ := hξ
    rw [hj, hrep ξ p hp']
    exact mem_ball_zero_iff.2 ((hle _).trans_lt hr)
  have hτρ : GLUA.transition (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)) Ψ'
      (p, ((ξ : Lp (TR.Jet d) 4 
        (puncturedMeasure ({0, k₁} : Finset ℝ)))
      (holoMap T p)).1) ∈ ball (0 : Fin d → ℂ) ρ' := by
    obtain ⟨r, hr, hle⟩ := hξ'
    rw [hj, show GLUA.transition (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)) Ψ'
      (p, Punctured.rep (Λ ξ) p) =
      Punctured.rep ξ' p from hT.eq_rep p hp']
    exact mem_ball_zero_iff.2 ((hle _).trans_lt hr)
  have hξ'ρ : ((ξ' : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) p).1 ∈
      ball (0 : Fin d → ℂ) ρ' := by
    obtain ⟨r, hr', hle⟩ := hξ'
    exact mem_ball_zero_iff.2 (((congrArg norm hr).trans_le (hle p)).trans_lt hr')
  have hev : g =ᶠ[𝓝 p] holoMap T :=
    eventually_of_mem (isOpen_interior.mem_nhds hp) fun y hy =>
      hgc (Punctured.interior_strip_subset hy)
  have hzero := h₅.symm.trans h₆
  rw [(fderiv_bandExpr_zero hab hp'' hc0 hjρ 0).1] at hzero
  have key := fderiv_jetExpr_turned (o := ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)))
    (T' := T') (J := J (k₁, trianglePoint (holoMap T p)))
    hf hf' hO hg (hgc hp')
    ((hasFDerivAt_holoMap (hW.hasDerivAt _ (mem_interior_strip_iff.1 hp))).congr_of_eventuallyEq
      hev)
    (fun u w => hsq _ (trianglePoint_mem_of_openStrip
      (Punctured.interior_strip_eq_openStrip.subset (hmaps hp))) u w)
    (fun v => ⟨rectangleLead_zero .., rectangleZero_zero ..⟩)
    (fun v => ⟨(rectangleLead_zero ..).trans (by
        simp only [triangleLead, hJ' p hp']),
      (rectangleZero_zero ..).trans (by
        simp only [triangleZero, hJ' p hp'])⟩)
    hab hab' hc0 hc0' hp' hp'' hjρ (hj ▸ hT.mem p hp') hτρ hzero
    ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ)))
      (holoMap T p))
  rw [← hζj, ← hξ'j] at key
  refine Eq.trans ?_ h₃.symm
  rw [(fderiv_bandExpr_zero hab' hp' hc0' (c := (0 : EuclideanSpace ℝ (Fin 0))) hξ'ρ _).2, key, hj,
    ← hrep ξ p hp']
  exact congrArg (fun r => Punctured.fibreField
      (GLUA.transition (fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)) Ψ')
      (p, Punctured.rep (Λ ξ) p) (conjAction _ _ r))
    (h₂.trans (fderiv_bandExpr_zero hab hp'' hc0 hjρ _).2)

/-- **The conjugation**: isomorphisms of the sections and of the right-hand sides carry the
derivative of one equation into that of the other. -/
theorem exists_changeConjugation (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    (hgc : EqOn g (holoMap T) (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hT : Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
      (Λ ξ) ξ')
    (hsη : ContDiffOn ℝ ∞ (Punctured.rep (Λ ξ)) (interior strip))
    (hsξ' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip))
    (hab : Punctured.IsPuncturedCoeff ({0, k₁} : Finset ℝ) U ρ R
      (rectangleLead k₁ Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero k₁ Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hab' : Punctured.IsPuncturedCoeff ({0, k} : Finset ℝ) U' ρ' R'
      (rectangleLead k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (rectangleZero k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J'))
    (hc0 : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ U)
    (hc0' : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)) ∈ U')
    (hξ : ∃ r < ρ, ∀ p, ‖Punctured.rep ξ p‖ ≤ r) (hξ' : ∃ r < ρ', ∀ p, ‖Punctured.rep ξ' p‖ ≤ r)
    (hsq : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ u w,
      J (k₁, ζ) u (J (k₁, ζ) u w) = -w)
    (hJ' : ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      J' (k, trianglePoint p) = J (k₁, trianglePoint (holoMap T p)))
    (h0 : rectangleEquation k₁ Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0, 0), ξ) = 0)
    (hW : IsWeightChange ({0, k} : Finset ℝ) {0, k₁} T T')
    (hΛ : ∀ η, (Λ η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k} : Finset ℝ))) =
      changeJets hW (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, k₁} : Finset ℝ))))
    (hrep : ∀ η, ∀ p ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Punctured.rep (Λ η) p = Punctured.rep η (holoMap T p))
    (hinv : ∀ q ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
        (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W',
      (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).IsInvertible)
    (hb : ∃ B : ℝ, ∀ x ∈ interior strip,
      let F := fun q =>
        (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).inverse
      let q := (x, Punctured.rep (Λ ξ) x)
      ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
        Punctured.scale ({0, k} : Finset ℝ) x *
          ‖(fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B)
    (Q₀ : RectangleE d k₁ ≃L[ℝ] RectangleE d k)
    (hQ₀ : ∀ f, ⇑(Q₀ f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
      conjAction (rectangleLead k₁ Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) (holoMap T x)
          ((0, 0), Punctured.rep ξ (holoMap T x)))
        (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' x) (f (holoMap T x))) :
    ∃ (P : RectangleW d hk₁ ≃L[ℝ] RectangleW d hk)
      (Q : RectangleE d k₁ ≃L[ℝ] RectangleE d k),
      (∀ η, Q (fderiv ℝ (rectangleEquation k₁ Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, 0), ξ) ((0, 0), η)) =
        fderiv ℝ (rectangleEquation k Φ' fun _ : EuclideanSpace ℝ (Fin 0) => J')
          ((0, 0), ξ') ((0, 0), P η)) ∧
      (∀ η, ∀ p ∈ interior strip,
        GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p) (Punctured.rep (P η) p) =
          GLUB.fibreDeriv Φ (holoMap T p, Punctured.rep ξ (holoMap T p))
            (Punctured.rep η (holoMap T p))) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun p =>
        (GLUB.fibreDeriv Φ' (p, Punctured.rep ξ' p)).inverse (GLUB.fibreDeriv Φ
          (holoMap T p, Punctured.rep ξ (holoMap T p))
          (conjAction (rectangleLead k₁ Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
              (holoMap T p) ((0, 0), Punctured.rep ξ (holoMap T p)))
            (changeFactor ({0, k} : Finset ℝ) {0, k₁} T T' p) (f (holoMap T p)))) := by
  obtain ⟨P, hP, hPrep⟩ := exists_changedSections hf hf' hO hg hT hrep hsη hinv hb
  obtain ⟨Q, hQ⟩ := exists_changedFields (A := fun y => rectangleLead k₁ Φ
    (fun _ : EuclideanSpace ℝ (Fin 0) => J) y ((0, 0), Punctured.rep ξ y))
    hf hf' hO hg hT hinv hb Q₀ hQ₀
  refine ⟨P, Q, fun η => ?_, fun η p hp => ?_, fun f => ?_⟩
  · refine Lp.ext ?_
    filter_upwards [hQ (fderiv ℝ (rectangleEquation k₁ Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, 0), ξ) ((0, 0), η)),
      rectangleDeriv_change_ae hf hf' hO hg hgc hT hsη hsξ' hab hab' hc0 hc0' hξ hξ' hsq hJ' h0 hW
        hΛ hrep (hP η)] with p h₁ h₂
    exact h₁.trans h₂
  · rw [hPrep η p hp]
    exact (fibreField_shifted hf hf' hO hg hT hrep hgc hp _).1
  · filter_upwards [hQ f, Punctured.ae_mem_interior ({0, k} : Finset ℝ)] with p hp hpi
    rw [hp]
    exact (fibreField_shifted hf hf' hO hg hT hrep hgc hpi _).2

end Equation

end FloerTheory.RectangleSigns

end
