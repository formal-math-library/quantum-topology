/-
The sign of the equation at a point of a disc, in the direction in which it grows.
-/
import Canon.Lemmas.FloerApplications.Signs.KernelSign
import Canon.Lemmas.FloerApplications.Signs.OrbitEvalDisc
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.DiscCut
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.GluingData

/-!
# The sign of the equation at a disc at an infinite end

A form at a point of a regular disc of index one whose value changes with speed `v ≠ 0` as the
disc is moved in time completes the linearised equation, and its border has the sign of `v` times
the sign of the orbit.  The disc cut off late has the same sign at the representative that stands
still.  In the data of an infinite end the form grows as the disc is moved in the frame of the
rectangle, so its speed along the translates is positive above and negative below (Ozsváth and
Szabó, proof of Theorem 8.16, with signs).

## Main results

* `FloerTheory.RectangleSigns.bijective_of_hasDerivAt`: the completed equation.
* `FloerTheory.RectangleSigns.bijective_and_familySign_of_hasDerivAt`: the sign at the disc.
* `FloerTheory.RectangleSigns.exists_cut_disc_sign`: the sign at the disc cut off late.
* `FloerTheory.RectangleSigns.IsVertexData.exists_hasDerivAt_translate`: the speed at an end.
* `FloerTheory.RectangleSigns.IsVertexData.isDecayingSection_disc`: the piece of the disc decays.
* `FloerTheory.RectangleSigns.IsVertexData.exists_cut_disc_sign`: the sign at an end.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FarFloer.Signs

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The sign of a positive speed turned at the lower end. -/
theorem coe_sign_cond (j : Bool) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    (SignType.sign ((bif j then (-1 : ℝ) else 1) * w₀) : ℤ) = bif j then -1 else 1 := by
  cases j <;> simp [sign_pos hw₀, sign_neg (neg_lt_zero.2 hw₀)]

section Chart

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Kj : ℝ}
  {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {S : ℝ} {φ : WhitneyClass Tα Tβ (a : X) b}
  {u : C(closedBall (0 : ℂ) 1, X)} {O : Set C(closedBall (0 : ℂ) 1, X)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
  {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {v : ℝ}
  (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
  (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) J ∈ 𝒥)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
  (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
  (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ q q', u q ≠ u q')
  (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
  (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) (hr₀ : 0 < r) (hr : r < ρ)
  {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) (hb : ∀ q, ‖CR.rep ξ q‖ ≤ r / 2)
  (hreg : ∀ (C : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
      (Fin d → ℂ)), GLUB.IsClampedChart C Φ J R r →
    ∀ (w : StripSections d p) (h : C.InBall hW.jets w),
    (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => Ψ (q, stripForm u q)) →
    Function.Surjective (C.deriv hW.jets h) ∧ Module.finrank ℝ (C.deriv hW.jets h).ker = 1)
  (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  (hv : HasDerivAt (fun s => ℓ (Ψ (p₀, stripForm u (p₀.1, p₀.2 + s)))) v 0) (hv0 : v ≠ 0)
section Piece

include hp hp' hu hsm hends hne hc hr₀ hr hξ hb hreg

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The piece of the disc** with its zero at the section and a line as kernel. -/
theorem exists_piece_regularDisc :
    ∃ P : GLUA.Piece hW, P.sol = ξ ∧ IsFamilyCoefficients P.coeff Φ (fun _ => J) r ∧
      Function.Surjective (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ) ∧
      Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ).ker = 1 := by
  obtain ⟨hJc, hwu, -, hhol⟩ := id hu
  obtain ⟨P, Φc, hP⟩ := GLUA.exists_centredPiece (hW := hW)
    (S := (univ : Set C(closedBall (0 : ℂ) 1, X))) hp hp' hc hr₀ hr hJc hwu hhol hsm hends hne
    (fun q hq => ⟨(hξ.eq_inverse hc hq).1, (hξ.eq_inverse hc hq).2.symm ▸ hb q⟩) hreg
  have hco := isFamilyCoefficients_of_isClampedChart hc hr hP.isClamped
  obtain rfl : P.sol = ξ :=
    Orientation.eq_of_rep_eqOn fun q hq => (hP.rep_sol hq).trans (hξ.eq_inverse hc hq).2
  obtain ⟨hsur, hker⟩ := hreg P.coeff hP.isClamped P.sol P.inBall (by
    filter_upwards [hW.coeFn_jets P.sol, CR.rep_ae_eq P.sol,
      ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z h₁ h₂ hz
    exact h₁.1.trans (h₂.trans (hP.rep_sol hz)))
  rw [← fderiv_equation_sol P hco] at hsur hker
  exact ⟨P, rfl, hco, hsur, hker⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The velocity of the disc spans the kernel, and a form has on it the speed of its value along
the translates. -/
theorem exists_kernel_speed :
    ∃ k : StripSections d p, fderiv ℝ (equation (p := p) Φ fun _ => J) ξ k = 0 ∧
      ∀ q ∈ HeegaardFloer.strip, ∀ (g : (Fin d → ℂ) →L[ℝ] ℝ) (c : ℝ),
        HasDerivAt (fun s => g (Ψ (q, stripForm u (q.1, q.2 + s)))) c 0 → g (CR.rep k q) = c := by
  obtain ⟨P, rfl, hco, -, -⟩ := exists_piece_regularDisc hp hp' hu hsm hends hne hc hr₀ hr hξ hb
    hreg
  obtain ⟨hJc, hwu, -, hhol⟩ := id hu
  obtain ⟨k, hk, hkrep⟩ := exists_velocity_section hc hr hJc hwu hhol hsm hends P hco hξ
  refine ⟨k, hk, fun q hq g c hg => ?_⟩
  rw [hkrep hq]
  exact (g.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((GLUB.contDiffOn_chartVelocity hc
    (TR.contMDiffOn_stripForm_of_smooth hsm) fun q hq => (hξ.eq_inverse hc hq).1).2 q hq).1).unique
    hg

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **A form with a speed along the translates completes the linearised equation.** -/
theorem bijective_of_hasDerivAt (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (hv : HasDerivAt (fun s => ℓ (Ψ (p₀, stripForm u (p₀.1, p₀.2 + s)))) v 0) (hv0 : v ≠ 0) :
    Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w, ℓ (CR.rep w p₀)) := by
  obtain ⟨P, rfl, -, hsur, hker⟩ := exists_piece_regularDisc hp hp' hu hsm hends hne hc hr₀ hr hξ
    hb hreg
  obtain ⟨k, hk, hval⟩ := exists_kernel_speed hp hp' hu hsm hends hne hc hr₀ hr hξ hb hreg
  have hv₀ : ℓ (CR.rep k p₀) = v := hval p₀ hp₀ ℓ v hv
  set L := fderiv ℝ (equation (p := p) Φ fun _ => J) P.sol
  have : Module.Free ℝ L.ker := Module.Free.of_divisionRing ℝ _
  have hk0 : k ≠ 0 := fun h0 => hv0 (by simp [← hv₀, h0])
  have hspan : ∀ w, L w = 0 → ∃ c : ℝ, c • k = w := fun w hw =>
    ((finrank_eq_one_iff_of_nonzero' ⟨k, hk⟩ fun h0 => hk0 (congrArg Subtype.val h0)).1 hker
      ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h
  exact bijective_prod_of_ne_zero L.toLinearMap
    (Orientation.evalForm hp hp' (⟨p₀, hp₀⟩ : HeegaardFloer.strip) ℓ).toLinearMap hsur hk
    hspan (by simpa [hv₀] using hv0)

end Piece

include hI hF hp hp' hL hJm hs hu hsm hends hne hO huO hc hr₀ hr hξ hb hreg hp₀ hv hv0

/-- **The sign at a disc.**  A form whose value changes with speed `v ≠ 0` along the translates of
a regular disc of index one completes the linearised equation, with the sign of `v` times the sign
of the orbit. -/
theorem bijective_and_familySign_of_hasDerivAt :
    (Function.Bijective fun w : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun _ => J) ξ w, ℓ (CR.rep w p₀))) ∧
    Orientation.familySign o φ (memberRep Φ (fun _ => J) (CR.rep ξ)) (fun _ => J)
      (evalBorder p₀ ℓ) = (SignType.sign v : ℤ) * o.diskSign J φ O := by
  obtain ⟨-, hwu, hφ, -⟩ := id hu
  obtain ⟨P, rfl, hco, hsur, hker⟩ := exists_piece_regularDisc hp hp' hu hsm hends hne hc hr₀ hr hξ
    hb hreg
  have hnx : ∃ z, u z ≠ (a : X) := by
    obtain ⟨z, z', hz⟩ := hne
    by_contra! h
    exact hz (by rw [h z, h z'])
  obtain ⟨p₁, hp₁, ℓ₁, v₁, hv₁, hder₁, hb₁, e₁⟩ := exists_diskSign_eq_familySign (o := o)
    hI hF hp hp' hL hJm hs hc hr hu hsm hends hnx hO huO P hco hξ hsur hker
  obtain ⟨k, hk, hval⟩ := exists_kernel_speed hp hp' hu hsm hends hne hc hr₀ hr hξ hb hreg
  have hf := isDecayingSection_rep hc hsm hends hξ
  obtain ⟨hks, hDk⟩ := kernel_mem_stripSections hp hp' hF hL hc hwu hf hξ.2 hk
  have hp₀s : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
  have hp₁s : p₁ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₁.1, mem_univ _⟩
  have hv₀ : ℓ (CR.rep k p₀) = v := hval p₀ hp₀s ℓ v hv
  have hv₁' : ℓ₁ (CR.rep k p₁) = v₁ := hval p₁ hp₁s ℓ₁ v₁ (hder₁.congr_of_eventuallyEq
    (Eventually.of_forall fun s => by
      simp [coordinate, FloerAnalysis.Continuation.stripForm_translate s u hp₁s]))
  have hbij := bijective_of_hasDerivAt hp hp' hu hsm hends hne hc hr₀ hr hξ hb hreg hp₀s hv hv0
  refine ⟨hbij, ?_⟩
  have hover : (memberRep Φ (fun _ => J) (CR.rep P.sol)).IsOver φ :=
    hφ ▸ hL.isOver hc hf hwu hξ.2
  have hfr₀ := hL.isFraming_memberRep_eval hp hp' hF hc hwu hf hξ.2 hp₀s hbij
  have hfr₁ := hL.isFraming_memberRep_eval hp hp' hF hc hwu hf hξ.2 hp₁s hb₁
  have hT := hL.toIsTamedJoining
  have hlin : IsLinearMap ℝ fun w : Orientation.sectionSubmodule d =>
      Orientation.fieldOperator (Orientation.familyLead
        (memberRep Φ (fun _ => J) (CR.rep P.sol)) fun _ => J)
        (memberRep Φ (fun _ => J) (CR.rep P.sol)).potential w :=
    (hT.realises (p := 4) Orientation.two_lt_four Orientation.four_ne_top hF hover).isLinearMap
  have hrel : relSign (Orientation.fieldOperator (Orientation.familyLead
      (memberRep Φ (fun _ => J) (CR.rep P.sol)) fun _ => J)
      (memberRep Φ (fun _ => J) (CR.rep P.sol)).potential)
      (stripSections d) (stripTargets d) (stripForms d) (evalBorder p₁ ℓ₁) (evalBorder p₀ ℓ) =
      (SignType.sign ((ℓ (CR.rep k p₀))⁻¹ * ℓ₁ (CR.rep k p₁)) : ℤ) :=
    relSign_eq_sign_of_kernel (U0 := Orientation.sectionSubmodule d)
      (T0 := Orientation.targetSubmodule d) hlin hfr₁ hfr₀ rfl rfl rfl rfl hks hDk
      (0 : Fin 1) (0 : Fin 1) (show ℓ (CR.rep k p₀) ≠ 0 by rwa [hv₀])
  rw [Orientation.familySign_mul_relSign (o := o) hI hF hT hover hfr₁ hfr₀, ← e₁, hrel]
  rw [hv₀, hv₁', mul_comm, sign_mul, sign_pos hv₁, mul_one]
  rcases lt_or_gt_of_ne hv0 with h | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
  · rw [sign_pos h, sign_pos (inv_pos.2 h)]

/-- **The sign at the disc cut off late.**  Late cuts are as close as wished to the disc, and at
their representatives that stand still, for any extension off the strip, the border has the sign
of the speed times that of the orbit. -/
theorem exists_cut_disc_sign {C : Finset ℝ} {hC : IsSpaced C} (hC₀ : C = ∅)
    {η : Punctured.PuncturedSections d hC p}
    (hη : EqOn (Punctured.rep η) (CR.rep ξ) HeegaardFloer.strip) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ f : ℝ × ℝ → Fin d → ℂ,
      EqOn f (fun q => middleCutoff N q.2 • CR.rep ξ q) HeegaardFloer.strip →
      ∃ η₂ : Punctured.PuncturedSections d hC p,
        EqOn (Punctured.rep η₂) f HeegaardFloer.strip ∧ IsDecayingSection ρ f ∧
        (∀ q ∈ HeegaardFloer.strip, N + 1 ≤ |q.2| → f q = 0) ∧
        (∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ r / 2) ∧ ‖η₂ - η‖ ≤ δ ∧
        (memberRep Φ (fun _ => J) f).IsOver φ ∧
        ∀ R', N + 1 < R' → R + 1 ≤ R' →
          (stillRep (memberRep Φ (fun _ => J) f) R').IsOver φ ∧
          (evalBorder p₀ ℓ).IsFraming ((stillRep (memberRep Φ (fun _ => J) f) R').operator J)
            (stripSections d) (stripTargets d) (stripForms d) ∧
          o.sign φ J (stillRep (memberRep Φ (fun _ => J) f) R') (evalBorder p₀ ℓ) =
            (SignType.sign v : ℤ) * o.diskSign J φ O := by
  obtain ⟨hbij, hsign⟩ := bijective_and_familySign_of_hasDerivAt (o := o) hI hF hp hp' hL hJm hs
    hu hsm hends hne hO huO hc hr₀ hr hξ hb hreg hp₀ hv hv0
  obtain ⟨-, hwu, hφ, -⟩ := id hu
  have hp₀s : p₀ ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp₀.1, mem_univ _⟩
  obtain ⟨N₀, hN₀⟩ := exists_cut_disc (o := o) hI hF hp hp' hL hc
    (isDecayingSection_rep hc hsm hends hξ) ⟨u, hwu⟩ hξ.2 hφ hp₀s hbij hC₀ hη hδ
  refine ⟨N₀, fun N hN f hf => ?_⟩
  obtain ⟨η₂, g, hef, hdec, hzero, hle, hclose, hover, hfr, hfs, hcut⟩ := hN₀ N hN
  have hfg : EqOn f g HeegaardFloer.strip := hf.trans hcut.symm
  have hag : ∀ q ∈ HeegaardFloer.strip,
      AgreeAt (memberRep Φ (fun _ => J) f) (memberRep Φ (fun _ => J) g) q q := fun q hq =>
    ⟨congrArg (fun e => Φ (q, e)) (hfg hq),
      congrArg (fun e => GLUB.fibreDeriv Φ (q, e)) (hfg hq),
      congrArg (fun e => (GLUB.fibreDeriv Φ (q, e)).inverse) (hfg hq),
      by rw [potential_memberRep, potential_memberRep, hfg hq,
        fderivWithin_congr hfg (hfg hq)]⟩
  have hzero' : ∀ q ∈ HeegaardFloer.strip, N + 1 ≤ |q.2| → f q = 0 := fun q hq h =>
    (hfg hq).trans (hzero q hq h)
  refine ⟨η₂, hef.trans hfg.symm, isDecayingSection_congr hdec hfg, hzero',
    fun q hq => (hfg hq).symm ▸ (hle q hq).trans (hb q), hclose, isOver_congr_strip hover hag,
    fun R' hN' hR' => ?_⟩
  have hQ : ∀ η η' : ℝ × ℝ → Fin d → ℂ, EqOn η η' HeegaardFloer.strip →
      (evalBorder p₀ ℓ).Q η = (evalBorder p₀ ℓ).Q η' := fun η η' h =>
    funext fun i => congrArg ℓ (h hp₀s)
  have hop : (memberRep Φ (fun _ => J) f).operator J = (memberRep Φ (fun _ => J) g).operator J := by
    rw [← Orientation.fieldOperator_familyLead_const, ← Orientation.fieldOperator_familyLead_const]
    exact fieldOperator_congr_strip hag
  obtain ⟨hover', -, -, hfr', hsig⟩ := sign_stillRep_memberRep (o := o) hI hF hL hJm hs hc hzero'
    (isOver_congr_strip hover hag) hN' hR' (g := evalBorder p₀ ℓ) rfl hQ (hop.symm ▸ hfr)
  refine ⟨hover', hfr', ?_⟩
  rw [hsig, familySign_congr_strip hI hF hL.toIsTamedJoining hover hag rfl hQ
    (by rwa [Orientation.fieldOperator_familyLead_const]), hfs, hsign]

end Chart

section End

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)] {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, X)} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
variable {j : Bool} {Ta Tb Tc Td : Set X} {x y z v' w : X}
  {q : ℝ × C(closedBall (0 : ℂ) 1, X)}
  {Jr : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {h c₀ : ℝ} {Φe : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψe : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {Ve : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {We : Bool → Set ((ℝ × ℝ) × X)}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {m : Bool → ℕ}
  {P : ∀ k, Punctured.PuncturedPiece (CR.realSubspace d) (hC k) p (Fin (m k) → ℝ)}
  (H : IsVertexData j Ta Tb Tc Td x y z v' w q u Jr J h c₀ ρ R Φe Ψe Ve We P p₀ ℓ)
include H

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The speed along the translates at an end** has the sign of the end. -/
theorem IsVertexData.exists_hasDerivAt_translate :
    ∃ w₀ > 0, HasDerivAt (fun s => ℓ (Ψe (!j) (p₀, stripForm u (p₀.1, p₀.2 + s))))
      ((bif j then (-1 : ℝ) else 1) * w₀) 0 := by
  obtain ⟨w₀, hw₀, hg⟩ := H.grows
  refine ⟨w₀, hw₀, ?_⟩
  have hlin : HasDerivAt (fun s : ℝ => (bif j then (-1 : ℝ) else 1) * s)
      (bif j then (-1 : ℝ) else 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (bif j then (-1 : ℝ) else 1)
  have h0 := hg.comp_of_eq (0 : ℝ) hlin (mul_zero _).symm
  rw [mul_comm w₀] at h0
  refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  have e : frameMove j (frameMove j p₀ + (0, (bif j then (-1 : ℝ) else 1) * s)) =
      (p₀.1, p₀.2 + s) := by
    cases j <;> ext <;> simp [frameMove, StripTurn.turn_apply]
    ring
  simp only [Function.comp_apply, e]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The piece of the disc at an end is a section of it** of norm at most a quarter of the
radius. -/
theorem IsVertexData.isSectionOf_disc :
    ∃ ξ : StripSections d p, IsSectionOf (Φe !j) ρ ξ u ∧ (∀ a, ‖CR.rep ξ a‖ ≤ ρ / 2 / 2) ∧
      EqOn (Punctured.rep (P !j).sol) (CR.rep ξ) HeegaardFloer.strip := by
  obtain ⟨hrad, hdisc⟩ := H.radius (!j), H.disc
  have hρ : 0 < ρ := (H.joined.disc).radius_pos
  have hle : ∀ a, ‖Punctured.rep (P !j).sol a‖ ≤ ρ / 2 / 2 :=
    Punctured.norm_rep_le_of_ae_norm_le _ (by positivity) (by
      filter_upwards [(P !j).ae_norm_sol_le, (P !j).isStoredJets (P !j).sol] with a h₁ h₂
      rw [← h₂.1]
      exact h₁.trans_eq (by rw [hrad]))
  have e : C (!j) = ∅ := H.punctures_disc
  generalize hC (!j) = hC', (P !j).sol = η at hle hdisc ⊢
  revert η hle hdisc
  revert hC'
  rw [e]
  intro hC' η hle hdisc
  have hrep : ∀ a ∈ HeegaardFloer.strip,
      CR.rep (Punctured.stripEquiv (d := d) (p := p) η) a = Punctured.rep η a :=
    fun a ha => (Punctured.rep_eq_rep_stripEquiv η ha).symm
  have hb' : ∀ a, ‖CR.rep (Punctured.stripEquiv (d := d) (p := p) η) a‖ ≤ ρ / 2 / 2 := fun a => by
    by_cases ha : a ∈ HeegaardFloer.strip
    · exact (hrep a ha).symm ▸ hle a
    · rw [CR.rep_of_notMem _ ha, norm_zero]
      positivity
  exact ⟨_, ⟨⟨ρ / 2 / 2, by linarith, hb'⟩, fun a ha => (hrep a ha).symm ▸ hdisc a ha⟩, hb',
    fun a ha => (hrep a ha).symm⟩

/-- **The piece of the disc at an end decays.** -/
theorem IsVertexData.isDecayingSection_disc {Tα Tβ : Set X} {a b : ↥(Tα ∩ Tβ)}
    (hc : IsDiscChart Tα Tβ (a : X) b (Φe !j) (Ψe !j) (Ve !j) (We !j) ρ R)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) :
    IsDecayingSection ρ (Punctured.rep (P !j).sol) := by
  obtain ⟨ξ, hξ, -, hsol⟩ := H.isSectionOf_disc
  exact isDecayingSection_congr (isDecayingSection_rep hc hsm hends hξ) hsol

/-- **The sign at an end.**  Late cuts of the piece of the disc are as close as wished to it, and
at their representatives that stand still the border of the form has the sign of the orbit, with
a minus at the lower end. -/
theorem IsVertexData.exists_cut_disc_sign [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Kj S : ℝ}
    {hW : GLUA.IsJetSpace (StripSections d p) GLUA.isTimeInvariant_strip Kj} {Tα Tβ : Set X}
    {F : Orientation.FramedTori (d := d) Tα Tβ}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
    {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b}
    (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : IsStraightJoining Tα Tβ (fun _ => J) S) (hJm : J ∈ 𝒥)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => t) J ∈ 𝒥)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u (a : X) b) (hne : ∃ q q', u q ≠ u q')
    {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) b φ) (huO : u ∈ O)
    (hc : IsDiscChart Tα Tβ (a : X) b (Φe !j) (Ψe !j) (Ve !j) (We !j) ρ R)
    (hreg : ∀ (C : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p
        (Fin d → ℂ)), GLUB.IsClampedChart C (Φe !j) J R (ρ / 2) →
      ∀ (w : StripSections d p) (h : C.InBall hW.jets w),
      (⇑(hW.jets.val w) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
        fun q => Ψe (!j) (q, stripForm u q)) →
      Function.Surjective (C.deriv hW.jets h) ∧ Module.finrank ℝ (C.deriv hW.jets h).ker = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ f : ℝ × ℝ → Fin d → ℂ,
      EqOn f (fun q => middleCutoff N q.2 • Punctured.rep (P !j).sol q) HeegaardFloer.strip →
      ∃ η₂ : Punctured.PuncturedSections d (hC !j) p,
      EqOn (Punctured.rep η₂) f HeegaardFloer.strip ∧ IsDecayingSection ρ f ∧
      (∀ q ∈ HeegaardFloer.strip, N + 1 ≤ |q.2| → f q = 0) ∧
      (∀ q ∈ HeegaardFloer.strip, ‖f q‖ ≤ ρ / 4) ∧ ‖η₂ - (P !j).sol‖ ≤ δ ∧
      (memberRep (Φe !j) (fun _ => J) f).IsOver φ ∧
      ∀ R', N + 1 < R' → R + 1 ≤ R' →
        (stillRep (memberRep (Φe !j) (fun _ => J) f) R').IsOver φ ∧
        (evalBorder p₀ ℓ).IsFraming ((stillRep (memberRep (Φe !j) (fun _ => J) f) R').operator J)
          (stripSections d) (stripTargets d) (stripForms d) ∧
        o.sign φ J (stillRep (memberRep (Φe !j) (fun _ => J) f) R') (evalBorder p₀ ℓ) =
          (bif j then -1 else 1) * o.diskSign J φ O := by
  obtain ⟨w₀, hw₀, hv⟩ := H.exists_hasDerivAt_translate
  obtain ⟨ξ, hξ, hb, hsol⟩ := H.isSectionOf_disc
  have hρ := hc.radius_pos
  obtain ⟨N₀, hN₀⟩ := RectangleSigns.exists_cut_disc_sign (o := o) hI hF hp hp' hL hJm hs hu hsm
    hends hne hO huO hc (half_pos hρ) (half_lt_self hρ) hξ hb hreg ⟨H.point, mem_univ _⟩ hv
    (mul_ne_zero (by cases j <;> norm_num) hw₀.ne') H.punctures_disc hsol hδ
  refine ⟨N₀, fun N hN f hf => ?_⟩
  obtain ⟨η₂, hef, hdec, hzero, hle, hclose, hover, hsign⟩ :=
    hN₀ N hN f fun q hq => (hf hq).trans (by simp only [hsol hq])
  refine ⟨η₂, hef, hdec, hzero, fun q hq => (hle q hq).trans_eq (by ring), hclose,
    hover, fun R' h₁ h₂ => ?_⟩
  simpa only [coe_sign_cond j hw₀] using hsign R' h₁ h₂

end End

end FloerTheory.RectangleSigns

end
