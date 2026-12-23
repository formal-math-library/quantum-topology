/-
Discs in the upper end of a cobordism are regular.
-/
import Canon.Lemmas.Supplements.KnotContact.DiscShape
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions

/-!
# Discs in the upper end of a cobordism

A disc of a cobordism that stays in the upper end has no negative punctures, and the cotangent lift
carries it to a disc of the upper data.  The linearised equations of the two discs are one equation
in two frames, which agree near the ends, so the disc is regular if its image is.

## Main results

* `KnotContact.exists_mem_discSections_of_gauge`: solutions in another frame.
* `KnotContact.Cobordism.Disc.isRegular_of_upper`: discs in the upper end are regular.
-/

open Set Filter
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

section Gauge

variable {k m : ℕ} {x : Fin k → ℝ} {Φ : ℂ → Vec →L[ℂ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec}

/-- A change of frame intertwines the operators on the half plane with punctures. -/
theorem dbarOperator_gauge (hΦ : ContDiffOn ℝ ∞ Φ (puncturedHalf x))
    (hb : ∀ z ∈ puncturedHalf x, Function.Bijective (Φ z))
    (hB : ∀ z ∈ puncturedHalf x, B' z = gaugePotential Φ B z) {ξ : ℂ → Vec}
    (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf x)) (z : ℂ) :
    dbarOperator x B (fun w => Φ w (ξ w)) z = Φ z (dbarOperator x B' ξ z) := by
  by_cases hz : z ∈ puncturedHalf x
  swap
  · rw [dbarOperator, dbarOperator, if_neg hz, if_neg hz, map_zero]
  have h1 : HasFDerivWithinAt (fun w => (Φ w).restrictScalars ℝ)
      (fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z) upperHalf z :=
    (((((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn hΦ) z
      hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (puncturedHalf_mem_nhdsWithin hz)).hasFDerivWithinAt
  have h2 : fderivWithin ℝ (fun w => Φ w (ξ w)) upperHalf z = _ :=
    (h1.clm_apply (differentiableWithinAt_upperHalf hξ hz).hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_upperHalf z hz.1)
  have h3 : ∀ v, Φ z ((Φ z).inverse v) = v :=
    (isInvertible_of_bijective (hb z hz)).self_apply_inverse
  rw [dbarOperator, dbarOperator, if_pos hz, if_pos hz, hB z hz, h2]
  simp [gaugePotential, h3]
  module

/-- **Solutions in another frame.**  If an equation with added unknowns is solvable in one frame, it
is solvable in every frame that agrees with it near the ends. -/
theorem exists_mem_discSections_of_gauge {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec}
    {ψ ψ' : Fin m → ℂ → Vec} (hΦ : ContDiffOn ℝ ∞ Φ (puncturedHalf x))
    (hb : ∀ z ∈ puncturedHalf x, Function.Bijective (Φ z))
    (hends : ∀ i, ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ -1 * w.re → Φ (x i + Complex.exp w) = .id ℂ Vec)
    (htop : ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ 1 * w.re → Φ (Complex.exp w) = .id ℂ Vec)
    (hB : ∀ z ∈ puncturedHalf x, B' z = gaugePotential Φ B z)
    (hF : ∀ s : ℝ, (∀ i, s ≠ x i) → ∀ e, Φ s (F' s e) ∈ range (F s))
    (hψ' : ∀ j, ContDiffOn ℝ ∞ (ψ' j) (puncturedHalf x)) (hψ : ∀ j z, ψ j z = Φ z (ψ' j z))
    (h : ∀ f ∈ discTargets x, ∃ ξ ∈ discSections x F' r, ∃ v : Fin m → ℝ,
      dbarOperator x B' ξ + ∑ j, v j • dbarOperator x B' (ψ' j) = f) {f : ℂ → Vec}
    (hf : f ∈ discTargets x) : ∃ ξ ∈ discSections x F r, ∃ v : Fin m → ℝ,
      dbarOperator x B ξ + ∑ j, v j • dbarOperator x B (ψ j) = f := by
  have hs := (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff (n := ∞)
  have hΦ' : ContDiffOn ℝ ∞ (fun z => (Φ z).restrictScalars ℝ) (puncturedHalf x) :=
    hs.comp_contDiffOn hΦ
  have hi : ContDiffOn ℝ ∞ (fun z => (Φ z).inverse.restrictScalars ℝ) (puncturedHalf x) :=
    hs.comp_contDiffOn fun z hz => ContDiffAt.comp_contDiffWithinAt
      (g := ContinuousLinearMap.inverse) z ((isInvertible_of_bijective
        (hb z hz)).contDiffAt_map_inverse.restrict_scalars ℝ) (hΦ z hz)
  obtain ⟨hf0, hfs, hfe, hft⟩ := hf
  have hg : (fun z => (Φ z).inverse (f z)) ∈ discTargets x := by
    refine ⟨fun z hz => ?_, hi.clm_apply hfs, fun i => ?_, ?_⟩
    · simp only [hf0 z hz, map_zero]
    · obtain ⟨R, hR⟩ := hends i
      exact (hfe i).congr (R := R) fun w hw hw' => by
        simp only [hR w hw hw'.le, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
    · obtain ⟨R, hR⟩ := htop
      exact hft.congr (R := R) fun w hw hw' => by
        simp only [hR w hw hw'.le, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
  obtain ⟨ξ, ⟨h1, h2, h3, h4, a, h5⟩, v, hv⟩ := h _ hg
  refine ⟨fun z => Φ z (ξ z), ⟨fun z hz => ?_, hΦ'.clm_apply h2, fun s hs => ?_, fun i => ?_, a,
    ?_⟩, v, funext fun z => ?_⟩
  · simp only [h1 z hz, map_zero]
  · obtain ⟨e, he⟩ := h3 s hs
    exact (he ▸ hF s hs e :)
  · obtain ⟨R, hR⟩ := hends i
    exact (h4 i).congr (R := R) fun w hw hw' => by
      simp only [hR w hw hw'.le, ContinuousLinearMap.id_apply]
  · obtain ⟨R, hR⟩ := htop
    exact h5.congr (R := R) fun w hw hw' => by
      simp only [hR w hw hw'.le, ContinuousLinearMap.id_apply]
  · have h6 : ∀ j, dbarOperator x B (ψ j) z = Φ z (dbarOperator x B' (ψ' j) z) := fun j => by
      rw [funext (hψ j), dbarOperator_gauge hΦ hb hB (hψ' j)]
    have h7 := congrArg (Φ z) (congrFun hv z)
    have h8 : Φ z ((Φ z).inverse (f z)) = f z := by
      by_cases hz : z ∈ puncturedHalf x
      · exact (isInvertible_of_bijective (hb z hz)).self_apply_inverse _
      · simp only [hf0 z hz, map_zero]
    rw [h8] at h7
    rw [← h7]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, h6,
      dbarOperator_gauge hΦ hb hB h2, map_add, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    exact (map_smul ((Φ z).restrictScalars ℝ) _ _).symm

end Gauge

section Lifted

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {J J' : Phase → Phase →L[ℝ] Phase}

/-- The target with the structure `J` whose frame comes from horizontal vectors, carried back by the
cotangent lift. -/
def liftedTarget (J : Phase → Phase →L[ℝ] Phase) : FramedTarget where
  acs := J
  frame := complexify J fun y => (fderiv ℝ (cotangentLift φ) y).inverse.comp horizontalFrame
  boundary := 0

theorem isComplex_liftedTarget (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (ht : ∀ x : Phase, x.2 ≠ 0 → IsTamed (J x)) : (liftedTarget φ J).IsComplex := by
  have hi := isInvertible_fderiv_cotangentLift φ
  refine .of_eq_complexify rfl hJ ht ((contDiffOn_inverse ((contDiff_cotangentLift φ).fderiv_right
    (by simp)).contDiffOn fun x _ => hi x).clm_comp contDiffOn_const) (fun x _ e e' h => ?_)
      fun x e e' => ?_
  · have h1 := (hi x).inverse.bijective.injective h
    exact injective_toSpace (congrArg Prod.fst h1)
  · rw [← liouvillePairing_fderiv_cotangentLift φ x]
    simp only [ContinuousLinearMap.comp_apply, (hi x).self_apply_inverse, horizontalFrame_apply]
    simp [liouvillePairing]

/-- Where the structure is pulled back, the lift carries the frame to the complex frame. -/
theorem complexFrame_cotangentLift {y : Phase} (h : J y = pullBack (cotangentLift φ) J' y) :
    complexFrame J' (cotangentLift φ y) =
      (fderiv ℝ (cotangentLift φ) y).comp ((liftedTarget φ J).frame y) := by
  have hi := isInvertible_fderiv_cotangentLift φ y
  rw [complexFrame_eq]
  refine complexify_eq_comp (fun e => (hi.self_apply_inverse _).symm) fun v => ?_
  rw [h]
  exact (hi.self_apply_inverse _).symm

/-- Maps that agree where the covectors have length at least `r` have the same derivatives there. -/
theorem fderiv_eq_of_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Phase → E}
    {r : ℝ} {y : Phase} (h0 : y.2 ≠ 0) (hy : r ≤ ‖y.2‖) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (h : ∀ x : Phase, r ≤ ‖x.2‖ → f x = g x) :
    fderiv ℝ f y = fderiv ℝ g y := by
  have h2 := norm_pos_iff.2 h0
  let A : Phase →L[ℝ] ℝ := (innerSL ℝ y.2).comp (.snd ℝ Space Space)
  have hA : A y = ‖y.2‖ ^ 2 := real_inner_self_eq_norm_sq y.2
  have h1 : ∀ x : Phase, ‖y.2‖ ^ 2 ≤ A x → r ≤ ‖x.2‖ := fun x hx => by
    have h3 : ‖y.2‖ ^ 2 ≤ ‖y.2‖ * ‖x.2‖ := hx.trans (real_inner_le_norm y.2 x.2)
    nlinarith
  have hS : UniqueDiffWithinAt ℝ {x | ‖y.2‖ ^ 2 ≤ A x} y := by
    refine uniqueDiffWithinAt_convex (convex_halfSpace_ge A.toLinearMap.isLinear _) ⟨(2 : ℝ) • y,
      mem_interior.2 ⟨{x | ‖y.2‖ ^ 2 < A x}, fun x hx => le_of_lt (α := ℝ) hx,
        isOpen_lt continuous_const A.continuous, ?_⟩⟩ (subset_closure hA.ge)
    rw [mem_ofPred_eq, map_smul, hA, smul_eq_mul]
    nlinarith
  rw [← hf.fderivWithin hS, ← hg.fderivWithin hS]
  exact fderivWithin_congr (fun x hx => h x (h1 x hx)) (h y hy)

/-- **The linearised equation in the upper end.**  Where the structure is pulled back, the term of
order zero is that of the image of the map under the lift. -/
theorem potential_liftedTarget {K : SpaceKnot} {p : Space} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    {r : ℝ} (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hJ' : IsCylindrical J')
    (hup : ∀ y : Phase, r ≤ ‖y.2‖ → J y = pullBack (cotangentLift φ) J' y)
    (hu : ContDiffOn ℝ ∞ u (puncturedHalf x)) (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0)
    (hr : ∀ z ∈ puncturedHalf x, r ≤ ‖(u z).2‖) {z : ℂ} (hz : z ∈ puncturedHalf x)
    (hol : fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) :
    (liftedTarget φ J).potential u z =
      (linkTarget K p J').potential (fun w => cotangentLift φ (u w)) z := by
  have hP := contDiffOn_pullBack φ hJ'.contDiffOn
  have hn : IsOpen {y : Phase | y.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  let T := liftedTarget φ (pullBack (cotangentLift φ) J')
  have h1 : fderiv ℝ (liftedTarget φ J).acs (u z) = fderiv ℝ T.acs (u z) :=
    fderiv_eq_of_le_norm (h0 z hz) (hr z hz)
      ((hJ.contDiffAt (hn.mem_nhds (h0 z hz))).differentiableAt (by simp))
      ((hP.contDiffAt (hn.mem_nhds (h0 z hz))).differentiableAt (by simp)) hup
  have h2 : ∀ w ∈ puncturedHalf x, (liftedTarget φ J).frame (u w) = T.frame (u w) := fun w hw => by
    simp only [T, liftedTarget, complexify, hup _ (hr w hw)]
  have h3 : (liftedTarget φ J).potential u z = T.potential u z := by
    have h4 : fderivWithin ℝ (fun w => (liftedTarget φ J).frame (u w)) upperHalf z =
        fderivWithin ℝ (fun w => T.frame (u w)) upperHalf z :=
      Filter.EventuallyEq.fderivWithin_eq
        (mem_of_superset (puncturedHalf_mem_nhdsWithin hz) h2) (h2 z hz)
    have h5 : (liftedTarget φ J).acs (u z) = T.acs (u z) := hup _ (hr z hz)
    rw [FramedTarget.potential, FramedTarget.potential, h4, h2 z hz, h1, h5]
  have hi := isInvertible_fderiv_cotangentLift φ
  rw [h3, FramedTarget.potential_eq, FramedTarget.potential_eq]
  refine (FramedTarget.termOn_comp (isComplex_liftedTarget φ hP fun y hy => isTamed_pullBack φ
    (hJ'.isTamed (cotangentLift_snd_ne_zero φ hy))) (isComplex_linkTarget hJ')
      (uniqueDiffOn_upperHalf z hz.1) (((hu z hz).differentiableWithinAt
        (by simp)).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin hz)) (h0 z hz)
        (cotangentLift_snd_ne_zero φ (h0 z hz)) (contDiff_cotangentLift φ).contDiffAt
          (.of_forall fun y => ?_) (.of_forall fun y => complexFrame_cotangentLift φ rfl) ?_).symm
  · exact ContinuousLinearMap.ext fun v => ((hi y).self_apply_inverse _).symm
  · rwa [hup _ (hr z hz)] at hol

end Lifted

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁}

/-- The tangent spaces of the upper cone, carried back, are boundary spaces of the target. -/
theorem inverse_linkFrame_mem (hC : C.IsShort) (hp : ∀ s, K₀ 0 s ≠ p₀) {y : Phase}
    (hy : y ∈ conormalCone K₀ ∪ fibreCone p₀) (e : Fin 3 → ℝ) :
    (fderiv ℝ (cotangentLift C.map) y).inverse (linkFrame K₁ p₁ (cotangentLift C.map y) e) ∈
      range (C.target.boundary y) := by
  obtain ⟨V₀⟩ := nonempty_linkField hp
  obtain ⟨V₁⟩ : Nonempty (LinkField K₁ p₁) := nonempty_linkField fun s h =>
    hp s (C.map.injective ((C.map_knot s).trans (h.trans C.map_point.symm)))
  obtain ⟨e', he⟩ := (V₁.range_linkFrame ((Set.ext_iff.1 C.preimage_union y).2 hy)).le ⟨e, rfl⟩
  rw [C.range_boundary V₀ hC hy, ← he]
  exact C.inverse_frame_mem V₀ V₁ hy e'

namespace Disc

variable (D : C.Disc)

/-- At a positive puncture the lift carries a disc to a map that tends to the cylinder over the
chord. -/
theorem isAsymptoticToCylinder_lift {c : LinkChord K₁ p₁} {b : Bool} {a σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : IsAsymptoticToCylinder D.toFun a σ (C.upperCylinder c b)) :
    IsAsymptoticToCylinder (fun z => cotangentLift C.map (D.toFun z)) a σ (c.cylinder b) := by
  obtain ⟨R, -, hus⟩ := D.isDisc.exists_contDiffOn_exp a (σ := σ)
    (by rcases hσ with rfl | rfl <;> simp)
  have h1 := IsAsymptoticToCylinder.lift C.map ((c.isCylinderMap b).lift C.map.symm) hσ hus h
  simp only [Compactness.cotangentLift_apply_symm] at h1
  exact h1

/-- A disc that stays away from the zero section has no negative punctures. -/
theorem exists_chord_eq_inr {r : ℝ} (hr : 0 < r)
    (hDr : ∀ z ∈ puncturedHalf D.puncture, r ≤ ‖(D.toFun z).2‖) (i : Fin D.arity) :
    ∃ a, D.chord i = .inr a := by
  rcases hc : D.chord i with c | a
  · have h1 := D.isDisc.asymptotic i
    rw [hc] at h1
    obtain ⟨R, hR⟩ := h1.exists_norm_lt hr
    obtain ⟨R', hR', -⟩ := D.isDisc.exists_contDiffOn_exp (D.puncture i) (σ := -1) (by simp)
    have hw : ((-max R R' : ℝ) : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
    exact ((hR _ hw (by simp)).not_ge (hDr _ (hR' _ hw (by simp)))).elim
  · exact ⟨a, rfl⟩

/-- **Discs in the upper end** of a cobordism are regular if the discs of the upper data are. -/
theorem isRegular_of_upper (hC : C.IsShort) (hJ₁ : IsCylindrical J₁) (hp : ∀ s, K₀ 0 s ≠ p₀)
    (hD : D.IsCountedShape) (h : ∀ E : LinkDisc K₁ p₁ J₁, E.top = D.top →
      E.arity = 0 ∨ E.arity = 1 ∧ E.IsProductShape → E.IsRegular) {r : ℝ} (hr : 0 < r)
    (hup : ∀ x : Phase, r ≤ ‖x.2‖ → C.acs x = pullBack (cotangentLift C.map) J₁ x)
    (hDr : ∀ z ∈ puncturedHalf D.puncture, r ≤ ‖(D.toFun z).2‖) : D.problem.IsRegular := by
  have hu := D.isDisc
  have hT := C.isComplex_target hC
  have hi := isInvertible_fderiv_cotangentLift C.map
  choose a ha using D.exists_chord_eq_inr hr hDr
  let v : ℂ → Phase := fun z => cotangentLift C.map (D.toFun z)
  have hv : ∀ z ∈ puncturedHalf D.puncture, fderivWithin ℝ v upperHalf z =
      (fderiv ℝ (cotangentLift C.map) (D.toFun z)).comp (fderivWithin ℝ D.toFun upperHalf z) :=
    fun z hz => Compactness.fderivWithin_cotangentLift_comp C.map (uniqueDiffOn_upperHalf z hz.1)
      (((hu.contDiffOn z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (puncturedHalf_mem_nhdsWithin hz))
  have h0 : D.arity = 0 ∨ D.arity = 1 ∧ D.top.IsToKnot ∧ ∀ i, (a i).IsFromKnot := by
    have h1 : ∀ i, ¬(D.chord i).isLeft := fun i => by simp [ha i]
    rcases hD with hD | ⟨ht, h0, ⟨b, hb, hcb⟩, hl⟩
    · exact .inl (by_contra fun h0 => h1 ⟨0, Nat.pos_of_ne_zero h0⟩ (hD _))
    · have h2 : D.arity = 1 := by_contra fun h2 => h1 ⟨0, h0⟩ (hl _ (by simp; omega))
      refine .inr ⟨h2, ht, fun i => ?_⟩
      rw [show (⟨D.arity - 1, _⟩ : Fin D.arity) = i from Fin.ext (by simp; omega), ha] at hcb
      exact Sum.inr.inj hcb ▸ hb
  -- the image of the disc under the lift
  let E : LinkDisc K₁ p₁ J₁ :=
    { arity := D.arity
      puncture := D.puncture
      puncture_strictMono := hu.strictMono
      isPositive := fun _ => true
      toFun := v
      top := D.top
      chord := a
      shape := Supplements.linkDiscShape_iff.2 fun i _ => by
        obtain h0 | ⟨h0, h1, h2⟩ := h0
        · exact absurd i.2 (by simp [h0])
        · exact ⟨by omega, h1, h2 i, fun j hj => absurd (Fin.ext (by omega)) hj⟩
      contDiffOn := (contDiff_cotangentLift C.map).comp_contDiffOn hu.contDiffOn
      fibre_ne_zero := fun z hz => cotangentLift_snd_ne_zero C.map (hu.fibre_ne_zero z hz)
      holomorphic := fun z hz => by
        have h1 := congrArg (fderiv ℝ (cotangentLift C.map) (D.toFun z)) (hu.holomorphic z hz)
        rw [hup _ (hDr z hz), map_add, fderiv_pullBack_apply C.map, map_zero] at h1
        rw [hv z hz]
        exact h1
      boundary := fun s hs => (Set.ext_iff.1 C.preimage_union _).2 (hu.boundary s hs)
      asymptotic_top := D.isAsymptoticToCylinder_lift (.inl rfl) hu.asymptotic_top
      asymptotic := fun i => D.isAsymptoticToCylinder_lift (.inr rfl) (by
        have h1 := hu.asymptotic i
        rwa [ha i] at h1)
      cylindrical := hJ₁ }
  have hE : E.IsRegular := h E rfl (h0.imp_right fun ⟨h1, ht, h2⟩ =>
    ⟨h1, ht, by simp [E, h1], rfl, h2 _, fun i hi => absurd hi (by simp [E, h1])⟩)
  -- the change of frame
  obtain ⟨Φ, hΦs, hΦ⟩ := FramedTarget.exists_gauge hT (isComplex_liftedTarget C.map C.contDiffOn
    fun _ => C.isTamed) rfl hu.contDiffOn hu.fibre_ne_zero
  have hF : ∀ z ∈ puncturedHalf D.puncture, ∀ ζ, complexFrame J₁ (v z) ζ =
      fderiv ℝ (cotangentLift C.map) (D.toFun z) (C.target.frame (D.toFun z) (Φ z ζ)) :=
    fun z hz ζ => by
      rw [← (hΦ z hz).2.1, complexFrame_cotangentLift C.map (hup _ (hDr z hz))]
      rfl
  have hend {c : LinkChord K₁ p₁} {b : Bool} {s σ : ℝ} (hσ : σ = bif b then -1 else 1)
      (hs : IsAsymptoticToCylinder D.toFun s σ (C.upperCylinder c b)) :
      ∃ R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re → Φ (s + Complex.exp w) = .id ℂ Vec := by
    obtain ⟨R, hR⟩ := D.exists_frame_eq hσ hs
    obtain ⟨R', hR', -⟩ := hu.exists_contDiffOn_exp s (σ := σ) (by cases b <;> simp [hσ])
    refine ⟨max R R', fun w hw hr => ContinuousLinearMap.ext fun ζ => ?_⟩
    have hz := hR' w hw ((le_max_right _ _).trans hr)
    refine (hT.isInvertible (hu.fibre_ne_zero _ hz)).bijective.injective ?_
    conv_rhs => rw [hR w hw ((le_max_left _ _).trans hr)]
    exact ((hi _).inverse_apply_eq.2 (hF _ hz ζ)).symm
  have key : ∀ z ∈ puncturedHalf D.puncture, ∀ V : Phase,
      Φ z ((complexFrame J₁ (v z)).inverse (fderiv ℝ (cotangentLift C.map) (D.toFun z) V)) =
        (C.target.frame (D.toFun z)).inverse V := fun z hz V => by
    refine ((hT.isInvertible (hu.fibre_ne_zero z hz)).inverse_apply_eq.2
      ((hi (D.toFun z)).bijective.injective ?_)).symm
    rw [← hF z hz]
    exact (((isComplex_linkTarget (K := K₁) (p := p₁) hJ₁).isInvertible
      (E.fibre_ne_zero z hz)).self_apply_inverse _).symm
  have hfield (V V' : ℂ → Phase) (hV : ∀ z ∈ puncturedHalf D.puncture,
      V' z = fderiv ℝ (cotangentLift C.map) (D.toFun z) (V z)) (z : ℂ) :
      C.target.field D.puncture D.toFun V z =
        Φ z ((linkTarget K₁ p₁ J₁).field D.puncture v V' z) := by
    by_cases hz : z ∈ puncturedHalf D.puncture
    · rw [FramedTarget.field, FramedTarget.field, if_pos hz, if_pos hz, hV z hz]
      exact (key z hz _).symm
    · rw [FramedTarget.field, FramedTarget.field, if_neg hz, if_neg hz, map_zero]
  intro f hf
  refine exists_mem_discSections_of_gauge (B := C.target.potential D.toFun)
    (B' := (linkTarget K₁ p₁ J₁).potential v) (F' := (linkTarget K₁ p₁ J₁).boundaryFrame v)
    (ψ' := (linkTarget K₁ p₁ J₁).endVariation D.puncture v) hΦs (fun z hz => (hΦ z hz).1)
    (fun i => ?_) ?_ (fun z hz => ?_) (fun s hs e => ?_) (fun j => ?_) (fun j z => ?_) hE hf
  · have h1 := hu.asymptotic i
    rw [ha i] at h1
    exact hend (b := true) rfl h1
  · have h1 := hend (b := false) rfl hu.asymptotic_top
    simpa using h1
  · exact (potential_liftedTarget C.map C.contDiffOn hJ₁ hup hu.contDiffOn hu.fibre_ne_zero hDr hz
      (hu.holomorphic z hz)).symm.trans (hΦ z hz).2.2
  · have hs' : (s : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    obtain ⟨e', he⟩ := inverse_linkFrame_mem hC hp (hu.boundary s hs) e
    have h1 := key s hs' (C.target.boundary (D.toFun s) e')
    rw [← (hi _).inverse_apply_eq.1 he.symm] at h1
    exact ⟨e', h1.symm⟩
  · exact E.isDisc.contDiffOn_endVariation (T := linkTarget K₁ p₁ J₁) (isComplex_linkTarget hJ₁) j
  · have h1 := hfield (fun z => (0, (D.toFun z).2)) (fun z => (0, (v z).2))
      (fun z _ => (fderiv_cotangentLift_radial C.map _).symm) z
    have h2 := hfield (fun z => fderivWithin ℝ D.toFun upperHalf z 1)
      (fun z => fderivWithin ℝ v upperHalf z 1) (fun z hz => by rw [hv z hz]; rfl) z
    have h3 := map_smul ((Φ z).restrictScalars ℝ)
    rw [FramedTarget.endVariation, FramedTarget.endVariation]
    split_ifs
    exacts [(congrArg _ h1).trans (h3 _ _).symm, (congrArg _ h2).trans (h3 _ _).symm]

end Disc

end Cobordism

end KnotContact

end
