/-
Stages with one filled suture have onto germs if a filling has.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FilledLayers
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedGerms
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.NullSheetGerms

/-!
# The germs of stages with one filled suture

A stage of a hierarchy with one filled suture is cut into layers.  Their fillings have onto germs
and no more classes than the filling of the stage.  A layer with a filled suture has a sheet of
necks, and the stages beneath have fillings with fewer classes, so they have onto germs by
induction.

## Main results

* `FurtherTheorems.ZeroSurgery.isGermOnto_of_isStage`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {γ : ℝ → M}
  {P₀ : Piece SphereThree}

/-- **The recursion over stages.**  A stage with one filled suture has onto germs if a filling has,
provided that the stages without further classes do and the others have layerings. -/
theorem isGermOnto_of_isStage (oM : Canon.ManifoldOrientation (𝓡 3) M)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M)) (h₀ : P₀.IsTaut) (hE₀ : IsConnected P₀.edge)
    (hbase : ∀ P (ι : SphereThree → M) Q, IsStage P₀ P → IsConnected P.filled →
      ¬ HasClassOffFilled P → IsFilling ι γ P Q → Q.HasClassOutside →
      IsGermOnto Q.height Q.sign → IsGermOnto P.height P.sign)
    (hclaim : ∀ P, IsStage P₀ P → Claim γ P)
    (hlayer : ∀ P (ι : SphereThree → M) Q, IsStage P₀ P → IsConnected P.filled →
      HasClassOffFilled P → IsFilling ι γ P Q → Q.HasClassOutside →
      IsGermOnto Q.height Q.sign → ∀ r > (0 : ℝ), ∃ δ ∈ Ioc 0 r,
        ∃ φ ψ ε, P.IsSheet φ ∧ ¬ IsNullSheet P φ ∧ IsLayering P δ φ ψ ε)
    {P : Piece SphereThree} {ι : SphereThree → M} {Q : Piece M} (hP : IsStage P₀ P)
    (hf : IsConnected P.filled) (hQ : IsFilling ι γ P Q) (hI : Q.HasClassOutside)
    (hG : IsGermOnto Q.height Q.sign) : IsGermOnto P.height P.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have hN := isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3)
  suffices key : ∀ p : ℕ ×ₗ ℕ, ∀ (P : Piece SphereThree) (ι : SphereThree → M) (Q : Piece M),
      IsStage P₀ P → IsConnected P.filled → IsFilling ι γ P Q → Q.HasClassOutside →
      IsGermOnto Q.height Q.sign → toLex (Q.classRank ∅, Q.classRank Q.sutures) = p →
      IsGermOnto P.height P.sign from key _ P ι Q hP hf hQ hI hG rfl
  intro p
  induction p using WellFoundedLT.induction with | ind p ih => ?_
  rintro P ι Q hP hf hQ hI hG rfl
  by_cases hoff : HasClassOffFilled P
  swap
  · exact hbase P ι Q hP hf hoff hQ hI hG
  obtain ⟨r, hr, hlay⟩ := exists_filledLayers (Canon.ManifoldOrientation.sphere 3) oM hf hoff hQ hI
    hG (hclaim P hP)
  obtain ⟨δ, hδ, φ, ψ, ε, hφ, hne, hl⟩ := hlayer P ι Q hP hf hoff hQ hI hG r hr.1
  have hst : ∀ P', P.IsChild ψ P' → IsStage P₀ P' := fun P' h =>
    hP.child hl.isSheet hl.meetsEdge hl.hasNormalRim hl.hasBandRim hl.isTaut_child
      hl.nonempty_sutures_child h
  have hnull : IsNullSheet P ψ := by
    obtain ⟨o, n, -, -, -, a, b, u, -, -, hu, hψu, -⟩ := hl.exists_isShifted
    refine ⟨fun x => π + 2 * π * u x, continuousOn_const.add (continuousOn_const.mul hu),
      fun x hx => ?_⟩
    rw [hψu x hx, Circle.coe_exp, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine isGermOnto_of_isNullSheet hl.isSheet hnull hl.isAdmissibleWidth fun P' hP' => ?_
  obtain ⟨ι', Q', hQ', hI', hG', hr₁, hr₂, hL⟩ :=
    hlay δ hδ φ ψ ε hl (fun P' h => hclaim P' (hst P' h)) P' hP'
  have ht := hl.isTaut_child P' ⟨ε, hP'⟩
  have hs := hl.nonempty_sutures_child P' ⟨ε, hP'⟩
  rcases P'.filled.eq_empty_or_nonempty with h0 | h0
  · exact eventually_isGroupoidEquiv_sideGerms hN ht hs h0
      (isGermOnto_of_filled_eq_empty hQ' h0 hG')
  obtain ⟨σ, θ, hσ, hθ, hσφ, hneck⟩ := hl.exists_necks P' hP' h0
  have hsub : P'.side ⊆ P.side := fun x hx =>
    (show 0 < P.height x from (hP'.side_subset hx).1).le
  -- the class of the sheet of necks is not zero
  have hσn : ¬ IsNullSheet P' σ := by
    rintro ⟨θ', hθ', he⟩
    have hnorm (x) (hx : x ∈ P.filled) : ‖φ x‖ = 1 := hφ.norm_eq_one x (P.filled_subset hx).1.ge
    have harg (x) (hx : x ∈ P.filled) : Complex.exp (Complex.arg (-φ x) * Complex.I) = -φ x := by
      simpa [hnorm x hx] using Complex.norm_mul_exp_arg_mul_I (-φ x)
    have hfl : HasLiftOn (sheetClass φ) P.filled := by
      refine ⟨fun x => Complex.arg (-φ x) + π, fun x hx => ?_, fun x hx => Circle.ext ?_⟩
      · refine (ContinuousAt.add (ContinuousAt.comp (f := fun x => -φ x) (Complex.continuousAt_arg
          (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hφ.ne_one_of_filled x hx ?_, fun h => ?_⟩))
          hφ.contMDiff.continuous.neg.continuousAt) continuousAt_const).continuousWithinAt
        · simpa [h, Complex.exp_pi_mul_I] using (harg x hx).symm
        · exact one_ne_zero ((hnorm x hx).symm.trans (by rw [neg_eq_zero.1 h, norm_zero]))
      · rw [coe_sheetClass (hnorm x hx), Circle.coe_exp]
        push_cast
        rw [add_mul, Complex.exp_add, harg x hx, Complex.exp_pi_mul_I]
        ring
    obtain ⟨τ, hτ, hτg⟩ := hL (sheetClass φ) hφ.continuousOn_sheetClass hfl
      ⟨fun x => θ' x - θ x, hθ'.sub hθ, fun x hx => Circle.ext (by
        rw [coe_sheetClass (hφ.norm_eq_one x (hsub hx)), Circle.exp_sub, Circle.coe_div,
          Circle.coe_exp, he x hx, hσφ x hx, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)])⟩
    refine hne ⟨τ, hτ, fun x hx => ?_⟩
    rw [← Circle.coe_exp, hτg x hx, coe_sheetClass (hφ.norm_eq_one x hx)]
  have hg := isGermOnto_of_necks oM hM h₀ hE₀ hclaim (hst P' ⟨ε, hP'⟩)
    ⟨h0, hl.isPreconnected_filled P' hP'⟩ hQ' hI' hG' hσ hσn hneck
    fun P'' ι'' Q'' h1 h2 h3 h4 h5 h6 => ih _ (Prod.Lex.toLex_lt_toLex.2 (by
      dsimp only; omega)) P'' ι'' Q'' h1 h2 h3 h4 h5 rfl
  -- its germs do not depend on what is filled
  let R : Piece SphereThree := { P' with
    filled := ∅
    filled_subset := empty_subset _
    filled_components := fun _ h => h.elim }
  have hR : IsDemotion P' R := ⟨rfl, rfl, empty_ssubset.2 h0⟩
  exact eventually_isGroupoidEquiv_sideGerms (P := R) hN (hR.isTaut ht) hs rfl hg

end FurtherTheorems.ZeroSurgery
