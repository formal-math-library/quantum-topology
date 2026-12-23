/-
Coherent systems of orientations are coherent sections of the determinant line bundles.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.TurnGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.Supplements.DeterminantLine.CarriedOrientations

/-!
# Coherent orientations and determinant line bundles

The library writes a coherent system of orientations by the signs of framings.  Here it is compared
with the determinant lines themselves: a system is a choice of orientations of the determinant lines
of all Cauchy-Riemann operators over all classes of Whitney disks, which is continuous as a section
of the determinant line bundle over each class and compatible with gluing and with sums with
spheres.

## Main definitions

* `HeegaardFloer.LineSection 𝒥 Tα Tβ`: orientations of all determinant lines.
* `HeegaardFloer.LineSection.IsMultiplicative`: the continuous ones that are compatible with gluing.
* `HeegaardFloer.LineSection.IsCoherent`: the coherent ones.

## Main results

* `HeegaardFloer.CoherentOrientation.existsUnique_lineSection`: a coherent system of orientations
  is one choice of orientations of the determinant lines.
* `HeegaardFloer.LineSection.isCoherent_iff_exists`: these choices are the coherent ones.
* `HeegaardFloer.AnalyticDiagram.isCoherent_iff_exists`: both for a Heegaard diagram.
-/

open scoped Manifold ContDiff
open Set Module SingularInstanton FloerAnalysis.Orientation Supplements.DeterminantLine

noncomputable section

namespace HeegaardFloer

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The *determinant line* `det (ker D) ⊗ (det (coker D))^*` of the operator `D` of the
representative `r` for the path `J`. -/
abbrev StripLine (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) : Type _ :=
  Line (isLinearMap_operator r J) (targetSubmodule d)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Orientations of the determinant lines of all operators over the classes of Whitney disks, for
the paths of almost complex structures in `𝒥`. -/
abbrev LineSection (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (Tα Tβ : Set X) : Type _ :=
  ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X),
    J ∈ 𝒥 → r.IsOver φ → Ray ℝ (StripLine J r)

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}

/-- The orientations `ν` of the determinant lines are *multiplicative*: over each class they are a
continuous section of the line bundle of the determinant lines, which depends neither on the frame
in which an operator is written nor on the origin of time, and they multiply under gluing. -/
structure LineSection.IsMultiplicative (ν : LineSection 𝒥 Tα Tβ) : Prop where
  /-- The orientations are continuous along every deformation. -/
  isContinuousAt : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ → StripRep d X)
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ), ContinuousOn J (Icc 0 1) →
    StripRep.IsContinuousFamily r (x : X) y → ∀ τ : Icc (0 : ℝ) 1,
      IsContinuousAt (realisation d) (D := fun τ : Icc (0 : ℝ) 1 => (r τ).operator (J τ))
        (fun τ => isLinearMap_operator (r τ) (J τ))
        (fun τ => ν φ (J τ) (r τ) (h τ τ.2).1 (h τ τ.2).2) τ
  /-- A change of frame and of the origin of time keeps them. -/
  reframe : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r q : StripRep d X) (c : ℝ) (b : StripBorder d)
    (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (hq : q.IsOver φ) (σ : ℤˣ),
    (∀ p ∈ strip, q.map p = r.map (p.1, p.2 - c)) →
    (∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      q.operator J (r.reframe q c ξ) p = r.reframe q c (r.operator J ξ) p) →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    IsInducedBy b (σ • ν φ J r hJ hr) →
      IsInducedBy (b.transport (r.reframe q c) (q.reframe r (-c))) (σ • ν φ J q hJ hq)
  /-- They multiply under gluing. -/
  glue : ∀ ⦃x y z : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (φ' : WhitneyClass Tα Tβ (y : X) z) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (r r' : StripRep d X) (b b' : StripBorder d) (R : ℝ) (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (σ σ' : ℤˣ), r.IsStaticBeyond R → r'.IsStaticBeyond R →
    (∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    IsInducedBy b (σ • ν φ J r hJ hr) → IsInducedBy b' (σ' • ν φ' J r' hJ hr') →
      ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ (ψ : WhitneyClass Tα Tβ (x : X) z) (hψ : (r.glue r' T).IsOver ψ),
        IsInducedBy (gluedBorder b b' T)
          (((-1) ^ (b.m * (b'.m + b'.n)) * (σ * σ')) • ν ψ J (r.glue r' T) hJ hψ)

/-- The orientations `ν` of the determinant lines are *coherent*: they are multiplicative and are
kept by sums with spheres, which are oriented by their complex structure. -/
structure LineSection.IsCoherent (ν : LineSection 𝒥 Tα Tβ) : Prop
    extends ν.IsMultiplicative where
  /-- Sums with spheres keep them. -/
  sphereSum : ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ φ' : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r r' : StripRep d X) (b : StripBorder d) (n : ℕ)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
    (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ) (Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ) (hJ : J ∈ 𝒥)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (σ : ℤˣ), r.IsSphereSum J r' M p v →
    (∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = b.Q ξ) →
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
    (StripRep.sphereSumBorder b M Q p v).IsFraming (r'.operator J) (stripSections d)
        (stripTargets d) (stripForms d) →
    IsInducedBy b (σ • ν φ J r hJ hr) →
      IsInducedBy (StripRep.sphereSumBorder b M Q p v) (σ • ν φ' J r' hJ hr')

/-- The orientations `ν` are those of the system `o`: a framing with the sign `σ` induces `σ`
times the orientation of `ν`. -/
def LineSection.IsOf (ν : LineSection 𝒥 Tα Tβ) (o : CoherentOrientation 𝒥 Tα Tβ) : Prop :=
  ∀ ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) (hJ : J ∈ 𝒥)
    (hr : r.IsOver φ),
    b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
      ∀ σ : ℤˣ, o.sign φ J r b = σ ↔ IsInducedBy b (σ • ν φ J r hJ hr)

/-- A continuous family of representatives stays one when the parameter is changed. -/
theorem isContinuousFamily_comp {r : ℝ → StripRep d X} {x y : X}
    (h : StripRep.IsContinuousFamily r x y) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hm : MapsTo g (Icc 0 1) (Icc 0 1)) : StripRep.IsContinuousFamily (fun τ => r (g τ)) x y := by
  refine ⟨h.1.comp ((hg.comp continuousOn_fst fun _ ha => ha.1).prodMk continuousOn_snd)
    fun _ ha => ⟨hm ha.1, ha.2⟩, h.2.1.comp
      ((hg.comp continuousOn_fst fun _ ha => ha.1).prodMk continuousOn_snd)
        fun _ ha => ⟨hm ha.1, ha.2⟩, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨R, hR⟩ := h.2.2.1 ε hε
    exact ⟨R, fun τ hτ => hR _ (hm hτ)⟩
  · obtain ⟨R, hR⟩ := h.2.2.2 ε hε
    exact ⟨R, fun τ hτ => hR _ (hm hτ)⟩

/-- A framing has a sign. -/
theorem exists_sign_eq (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : StripRep d X} (hJ : J ∈ 𝒥) (hr : r.IsOver φ) {b : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ σ : ℤˣ, o.sign φ J r b = σ := by
  rcases o.sign_eq_one_or φ J r b hJ hr hb with h | h
  exacts [⟨1, h⟩, ⟨-1, h⟩]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {o : CoherentOrientation 𝒥 Tα Tβ} {ν : LineSection 𝒥 Tα Tβ}
  (hF : F.ExtendsLocally) (hT : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J)
include hF hT

/-- **A coherent system of orientations is a choice of orientations of the determinant lines**:
there is exactly one such that every framing with the sign `σ` induces `σ` times the chosen
orientation. -/
theorem CoherentOrientation.existsUnique_lineSection (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃! ν : LineSection 𝒥 Tα Tβ, ν.IsOf o := by
  have key ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (hJ : J ∈ 𝒥) (hr : r.IsOver φ) :
      ∃ w : Ray ℝ (StripLine J r), ∀ b : StripBorder d,
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
          ∀ σ : ℤˣ, o.sign φ J r b = σ ↔ IsInducedBy b (σ • w) := by
    obtain ⟨b₀, hb₀⟩ := (hT J hJ).exists_framing hF hr
    obtain ⟨τ, hτ⟩ := exists_sign_eq o hJ hr hb₀
    obtain ⟨w, hw⟩ := exists_isInducedBy (hD := isLinearMap_operator r J)
      (T0 := targetSubmodule d) (f := b₀) ⟨hb₀.1, fun _ => trivial, hb₀.2.2⟩
    refine ⟨τ • w, fun b hb σ => ?_⟩
    obtain ⟨ρ, hρ⟩ := isUnit_relSign (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (isLinearMap_operator r J) hb₀ hb
    rw [smul_smul, isInducedBy_smul_iff hb₀ hb hw, o.sign_mul_relSign φ J r b₀ b hJ hr hb₀ hb, hτ]
    refine Iff.trans (Iff.of_eq (congrArg (fun z => (τ : ℤ) * z = σ) hρ.symm))
      (Iff.trans ?_ (Iff.of_eq (congrArg (· = ((σ * τ : ℤˣ) : ℤ)) hρ)))
    rw [← Units.val_mul, Units.val_inj, Units.val_inj]
    have h : ∀ τ ρ σ : ℤˣ, τ * ρ = σ ↔ ρ = σ * τ := by decide
    exact h τ ρ σ
  choose ν hν using key
  refine ⟨ν, fun x y φ J r b hJ hr hb => hν φ J r hJ hr b hb, fun ν' hν' => ?_⟩
  funext x y φ J r hJ hr
  obtain ⟨b, hb⟩ := (hT J hJ).exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_sign_eq o hJ hr hb
  exact smul_left_cancel σ (((hν' φ J r b hJ hr hb σ).1 hσ).unique hb
    ((hν φ J r hJ hr b hb σ).1 hσ))

/-- **Continuity and transport.** Along a deformation of the operators orientations of the
determinant lines are continuous if and only if transport compares them. -/
theorem forall_isContinuousAt_iff_transport {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r : ℝ → StripRep d X} (hr : ∀ τ ∈ Icc (0 : ℝ) 1, J τ ∈ 𝒥 ∧ (r τ).IsOver φ)
    (hJ : ContinuousOn J (Icc 0 1)) (hc : StripRep.IsContinuousFamily r (x : X) y)
    (μ : ∀ τ : Icc (0 : ℝ) 1, Ray ℝ (StripLine (J τ) (r τ))) :
    (∀ τ : Icc (0 : ℝ) 1, IsContinuousAt (realisation d)
        (D := fun τ : Icc (0 : ℝ) 1 => (r τ).operator (J τ))
        (fun τ => isLinearMap_operator (r τ) (J τ)) μ τ) ↔
      ∀ (t : Icc (0 : ℝ) 1) (f g : StripBorder d) (σ ρ : ℤˣ),
        f.IsFraming ((r 0).operator (J 0)) (stripSections d) (stripTargets d) (stripForms d) →
        g.IsFraming ((r t).operator (J t)) (stripSections d) (stripTargets d) (stripForms d) →
        TransportSign (fun τ => (r (τ * t)).operator (J (τ * t))) (stripSections d)
          (stripTargets d) (stripForms d) f g ρ →
          IsInducedBy f (σ • μ 0) → IsInducedBy g ((σ * ρ) • μ t) := by
  have hJt : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (J τ) := fun τ hτ => hT _ (hr τ hτ).1
  exact forall_isContinuousAt_iff (R := realisation d) (D := fun τ => (r τ).operator (J τ))
    (L := fun τ => FloerAnalysis.TR.linOperator (lead (r τ) (J τ)) (r τ).potential)
    (fun τ hτ => (hJt τ hτ).realises two_lt_four four_ne_top hF (hr τ hτ).2)
    (fun τ hτ => (hJt τ hτ).isFredholm two_lt_four four_ne_top hF (hr τ hτ).2)
    (continuousOn_linOperator_family (g := fun τ => τ) continuousOn_id (mapsTo_id _)
      (fun τ hτ => (hr τ hτ).2) hc
      (continuousOn_coefficients_of_continuousOn hJ fun τ hτ => (hJt τ hτ).1) isCompact_Icc
      fun τ hτ => (hJt τ hτ).1)

/-- A change of frame and of the origin of time carries framings to framings. -/
theorem isFraming_reframe {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r q : StripRep d X} {c : ℝ}
    {b : StripBorder d} (hJ : J ∈ 𝒥) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - c))
    (hop : ∀ ξ ∈ stripSections d, ∀ p ∈ strip,
      q.operator J (r.reframe q c ξ) p = r.reframe q c (r.operator J ξ) p)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    (b.transport (r.reframe q c) (q.reframe r (-c))).IsFraming (q.operator J) (stripSections d)
      (stripTargets d) (stripForms d) := by
  have h := intertwines_scaledRep (hT J hJ) hF hr hq hm hop (right_mem_Icc.2 zero_le_one)
  rw [scaledRep_one, (hT J hJ).scalingOperator_one, (hT J hJ).scalingOperator_one] at h
  exact (reframeChange hr hq hm).isFraming h hb

variable [T2Space X]

/-- The orientations of a coherent system are coherent. -/
theorem LineSection.IsOf.isCoherent (h : ν.IsOf o) : ν.IsCoherent where
  isContinuousAt x y φ J r hr hJ hc := (forall_isContinuousAt_iff_transport hF hT hr hJ hc _).2
    fun t f g σ ρ hf hg htr hσ => by
      have hk : ContinuousOn (fun τ : ℝ => τ * t) (Icc 0 1) := by fun_prop
      have hm : MapsTo (fun τ : ℝ => τ * t) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
        ⟨mul_nonneg hτ.1 t.2.1, mul_le_one₀ hτ.2 t.2.1 t.2.2⟩
      have hs := o.sign_transport φ (fun τ => J (τ * t)) (fun τ => r (τ * t)) f g ρ
        (fun τ hτ => hr _ (hm hτ)) (hJ.comp hk hm) (isContinuousFamily_comp hc hk hm)
        (by rwa [zero_mul]) (by rwa [one_mul]) htr
      simp only [zero_mul, one_mul] at hs
      have h0 : o.sign φ (J 0) (r 0) f = σ := (h φ _ _ f _ _ hf σ).2 hσ
      rw [h0, ← Units.val_mul, mul_comm] at hs
      exact (h φ _ _ g _ _ hg _).1 hs
  reframe x y φ J r q c b hJ hr hq σ hm hop hb hσ :=
    (h φ J q _ hJ hq (isFraming_reframe hF hT hJ hr hq hm hop hb) σ).1
      ((o.sign_reframe φ J r (q, c) b hJ hr hq hm hop hb).trans ((h φ J r b hJ hr hb σ).2 hσ))
  glue x y z φ φ' J r r' b b' R hJ hr hr' σ σ' hs hs' hseam hb hb' hσ hσ' := by
    obtain ⟨T₀, hT₀⟩ := o.sign_glue φ φ' J r r' b b' R hJ hr hr' hs hs' hseam hb hb'
    obtain ⟨T₁, hT₁⟩ := FarFloer.Signs.exists_isFraming_glue hF (hT J hJ) hr hr' hs hs' hseam hb hb'
    refine ⟨max T₀ T₁, fun T hTm ψ hψ =>
      (h ψ J _ _ hJ hψ (hT₁ T (le_of_max_le_right hTm)) _).1 ?_⟩
    refine (hT₀ T (le_of_max_le_left hTm) ψ hψ).trans ?_
    rw [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd
      (isLinearMap_operator r' J) hb',
      (h φ J r b hJ hr hb σ).2 hσ, (h φ' J r' b' hJ hr' hb' σ').2 hσ']
    push_cast
    rfl
  sphereSum x y φ φ' J r r' b n M p v Q hJ hr hr' σ hsum hQ hb hb' hσ :=
    (h φ' J r' _ hJ hr' hb' σ).1 ((o.sign_sphereSum φ φ' J r r' b n M p v Q hJ hr hr' hsum hQ hb
      hb').trans ((h φ J r b hJ hr hb σ).2 hσ))

/-- Coherent orientations of the determinant lines are those of a coherent system. -/
theorem LineSection.IsCoherent.exists_isOf (h : ν.IsCoherent) :
    ∃ o : CoherentOrientation 𝒥 Tα Tβ, ν.IsOf o := by
  classical
  let s ⦃x y : ↥(Tα ∩ Tβ)⦄ (φ : WhitneyClass Tα Tβ (x : X) y)
      (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) (b : StripBorder d) : ℤ :=
    if ∃ (hJ : J ∈ 𝒥) (hr : r.IsOver φ), IsInducedBy b (ν φ J r hJ hr) then 1 else -1
  have key ⦃x y : ↥(Tα ∩ Tβ)⦄ {φ : WhitneyClass Tα Tβ (x : X) y}
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {b : StripBorder d} (hJ : J ∈ 𝒥)
      (hr : r.IsOver φ)
      (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) (σ : ℤˣ) :
      s φ J r b = σ ↔ IsInducedBy b (σ • ν φ J r hJ hr) := by
    obtain ⟨ρ, hρ⟩ := exists_isInducedBy_smul hb (ν φ J r hJ hr)
    have h1 := isInducedBy_smul_iff_eq hb hρ 1
    rw [one_smul] at h1
    rw [isInducedBy_smul_iff_eq hb hρ]
    have h2 : s φ J r b = if 1 = ρ then 1 else -1 := if_congr
      ⟨fun ⟨_, _, h⟩ => h1.1 h, fun h => ⟨hJ, hr, h1.2 h⟩⟩ rfl rfl
    have h3 : ∀ σ ρ : ℤˣ, (if 1 = ρ then (1 : ℤ) else -1) = σ ↔ σ = ρ := by decide
    rw [h2, h3]
  have hex ⦃x y : ↥(Tα ∩ Tβ)⦄ {φ : WhitneyClass Tα Tβ (x : X) y}
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : StripRep d X} {b : StripBorder d} (hJ : J ∈ 𝒥)
      (hr : r.IsOver φ)
      (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
      ∃ σ : ℤˣ, s φ J r b = σ ∧ IsInducedBy b (σ • ν φ J r hJ hr) := by
    obtain ⟨ρ, hρ⟩ := exists_isInducedBy_smul hb (ν φ J r hJ hr)
    exact ⟨ρ, (key hJ hr hb ρ).2 hρ, hρ⟩
  refine ⟨
    { sign := s
      sign_eq_one_or := fun x y φ J r b hJ hr hb => ?_
      sign_mul_relSign := fun x y φ J r b b' hJ hr hb hb' => ?_
      sign_transport := fun x y φ J r b b' σ hr hJ hc hb hb' htr => ?_
      sign_reframe := fun x y φ J r q b hJ hr hq hm hop hb => ?_
      sign_glue := fun x y z φ φ' J r r' b b' R hJ hr hr' hs hs' hseam hb hb' => ?_
      sign_sphereSum := fun x y φ φ' J r r' b n M p v Q hJ hr hr' hsum hQ hb hb' => ?_ },
    fun x y φ J r b hJ hr hb σ => key hJ hr hb σ⟩
  · obtain ⟨σ, hσ, -⟩ := hex hJ hr hb
    rw [hσ]
    exact Int.isUnit_iff.1 σ.isUnit
  · obtain ⟨σ, hσ, h1⟩ := hex hJ hr hb
    obtain ⟨ρ, hρ⟩ := isUnit_relSign (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (isLinearMap_operator r J) hb hb'
    have h2 := (isInducedBy_smul_iff hb hb' h1 ρ).2 hρ.symm
    rw [smul_smul, mul_comm] at h2
    rw [(key hJ hr hb' _).2 h2, hσ, Units.val_mul]
    exact congrArg (fun z => (σ : ℤ) * z) hρ
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    obtain ⟨ρ, rfl⟩ := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
      (fun τ _ => isLinearMap_operator (r τ) (J τ)) htr hb hb'
    obtain ⟨σ, hσ, h2⟩ := hex (hr 0 h0).1 (hr 0 h0).2 hb
    have h3 := (forall_isContinuousAt_iff_transport hF hT hr hJ hc _).1
      (h.isContinuousAt φ J r hr hJ hc) 1 b b' σ ρ hb hb' (by
        simpa only [Icc.coe_one, mul_one] using htr) h2
    rw [hσ, mul_comm]
    exact (key (hr 1 h1).1 (hr 1 h1).2 hb' _).2 h3
  · obtain ⟨σ, hσ, h1⟩ := hex hJ hr hb
    rw [hσ]
    exact (key hJ hq (isFraming_reframe hF hT hJ hr hq hm hop hb) σ).2
      (h.reframe φ J r q.1 q.2 b hJ hr hq σ hm hop hb h1)
  · obtain ⟨σ, hσ, h1⟩ := hex hJ hr hb
    obtain ⟨σ', hσ', h1'⟩ := hex hJ hr' hb'
    obtain ⟨T₀, hT₀⟩ := h.glue φ φ' J r r' b b' R hJ hr hr' σ σ' hs hs' hseam hb hb' h1 h1'
    obtain ⟨T₁, hT₁⟩ := FarFloer.Signs.exists_isFraming_glue hF (hT J hJ) hr hr' hs hs' hseam hb hb'
    refine ⟨max T₀ T₁, fun T hTm ψ hψ => ?_⟩
    refine ((key hJ hψ (hT₁ T (le_of_max_le_right hTm)) _).2
      (hT₀ T (le_of_max_le_left hTm) ψ hψ)).trans ?_
    rw [gluingSign_eq_pow fun hd => IsFraming.even_of_dim_zero hd (isLinearMap_operator r' J) hb',
      hσ, hσ']
    push_cast
    rfl
  · obtain ⟨σ, hσ, h1⟩ := hex hJ hr hb
    rw [hσ]
    exact (key hJ hr' hb' σ).2 (h.sphereSum φ φ' J r r' b n M p v Q hJ hr hr' σ hsum hQ hb hb' h1)

/-- **The coherent systems of orientations are the coherent orientations of the determinant line
bundles.** -/
theorem LineSection.isCoherent_iff_exists :
    ν.IsCoherent ↔ ∃ o : CoherentOrientation 𝒥 Tα Tβ, ν.IsOf o :=
  ⟨fun h => h.exists_isOf hF hT, fun ⟨_, h⟩ => h.isCoherent hF hT⟩

end HeegaardFloer

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The coherent systems of orientations of a Heegaard diagram** are the coherent orientations of
the determinant lines over its classes of Whitney disks: each system has exactly one choice of
orientations, and these choices are the coherent ones. -/
theorem isCoherent_iff_exists (D : AnalyticDiagram o) :
    (∀ w : D.Orientations, ∃! ν : LineSection _ _ _, ν.IsOf w) ∧
      ∀ ν : LineSection {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal
          D.metric J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)),
        ν.IsCoherent ↔ ∃ w : D.Orientations, ν.IsOf w := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  exact ⟨fun w => CoherentOrientation.existsUnique_lineSection hF (fun _ hJ => D.isTamedPath hJ) w,
    fun ν => LineSection.isCoherent_iff_exists hF fun _ hJ => D.isTamedPath hJ⟩

end HeegaardFloer.AnalyticDiagram
