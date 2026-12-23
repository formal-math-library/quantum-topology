/-
The constant strips of a tamed family over the strip.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.StripSignUnique
import Canon.Lemmas.FloerTheory.ContinuationTests.ConstantFamily
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Ratio
import Canon.Lemmas.FloerAnalysis.TR.TurnedBijective

/-!
# The constant strips of a tamed family

At a crossing of two tori the constant strip has a representative that does not depend on the time
and linearises the equation of every family over the strip.  Where one form at the crossing tames
all structures of the family, the linearisation is invertible, and it stays so along the cuts of the
family.  So the constant strip has the sign one in every system of orientations.  Where the strips
in the classes of index zero are constant, the signed count of the family is the identity.

## Main definitions

* `FurtherNotions.SignedEdges.IsCommonForm`: a form that tames a family at a crossing.
* `FurtherNotions.SignedEdges.staticRep F x`: the representative of the constant strip.

## Main results

* `FurtherNotions.SignedEdges.isFraming_staticRep`: it has an invertible operator.
* `FurtherNotions.SignedEdges.hasStripSign_unique`: a strip of a tamed family has at most one sign.
* `FurtherNotions.SignedEdges.hasStripSign_const_iff`: the sign of the constant strip.
* `FurtherNotions.SignedEdges.signedStripCount_eq`: the signed count.
* `FurtherNotions.SignedEdges.signedStripCount_const`: that of the family that stays at a path.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence (HasStripSign signedStripCount stripSign cutClock familyPaths
  sweepTime cutPath cutFamily emptyBorder isTamedJoining_cutClock isSupContinuous_cut
  familySign_eq_mul_of_cutPath familyOperator_familyPaths cutClock_le cutClock_of_le le_cutClock)

noncomputable section

namespace FurtherNotions.SignedEdges

section Static

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The constant disc at a crossing. -/
theorem isWhitneyDisk_const (x : ↥(Tα ∩ Tβ)) :
    IsWhitneyDisk Tα Tβ (x : X) x (ContinuousMap.const (closedBall (0 : ℂ) 1) (x : X)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩

/-- The class of the constant disc at a crossing. -/
abbrev constantClass (x : ↥(Tα ∩ Tβ)) : WhitneyClass Tα Tβ (x : X) x :=
  Quot.mk _ ⟨_, isWhitneyDisk_const x⟩

/-- The constant disc is a strip of every family of almost complex structures. -/
theorem const_mem_continuationModuli (x : ↥(Tα ∩ Tβ)) {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) :
    ContinuousMap.const _ (x : X) ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ (x : X) x
      (constantClass x) := by
  have hev : ∀ w ∈ ball (0 : ℂ) 1,
      diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) (x : X)) w = x := fun w hw => by
    simp [diskExtension, dif_pos (ball_subset_closedBall hw)]
  refine ⟨hK, isWhitneyDisk_const x, rfl, contMDiffOn_const.congr hev, fun w hw => ?_⟩
  rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hev).mfderiv_eq, mfderiv_const]
  exact (map_zero (K _ _ _)).symm

/-- The form `β` tames the structures of all the paths at the crossing `x`, and the tangent vectors
of either subset are isotropic for it. -/
structure IsCommonForm (x : ↥(Tα ∩ Tβ)) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) : Prop extends IsTamingForm β where
  /-- The structures are tamed. -/
  tames : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < β v (GLUB.flatPath (K t) s x v)
  /-- The first subset is isotropic. -/
  isotropic_lower : ∀ v ∈ tangentVectors Tα (x : X), ∀ w ∈ tangentVectors Tα (x : X), β v w = 0
  /-- The second subset is isotropic. -/
  isotropic_upper : ∀ v ∈ tangentVectors Tβ (x : X), ∀ w ∈ tangentVectors Tβ (x : X), β v w = 0

variable (F : FramedTori (d := d) Tα Tβ)

/-- The representative of the constant strip at a crossing that does not depend on the time. -/
def staticRep (x : X) : StripRep d X :=
  frameRep (fun _ => x) (fun q => (F.frameβ x).restrictScalars ℝ * TR.endRotation (F.angle x) q.1)
    fun _ => diagI (F.angle x)

/-- Its frames are complex linear isomorphisms. -/
theorem isUnit_frame_staticRep (x : ↥(Tα ∩ Tβ)) (q : ℝ × ℝ) :
    IsUnit ((staticRep F (x : X)).frame q) ∧
      Commute ((staticRep F (x : X)).frame q) (Gauge.mulI d) := by
  have hB : IsUnit ((F.frameβ (x : X)).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β _ x.2.2)
  exact ⟨hB.mul (isUnit_endRotation _ _),
    (commute_mulI_iff.2 fun z => map_smul (F.frameβ (x : X)) Complex.I z).mul_left
      (commute_endRotation _ _)⟩

/-- It lies over the class of the constant disc. -/
theorem isOver_staticRep (x : ↥(Tα ∩ Tβ)) : (staticRep F (x : X)).IsOver (constantClass x) := by
  have hend : ∀ σ : ℤˣ, (staticRep F (x : X)).HasEnd (x : X) σ := fun σ =>
    hasEnd_frameRep (R := 0) (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β _ x.2.2))
      (chartDeriv_self _) (fun q _ _ => ⟨rfl, rfl⟩) (EndLimit.const _ σ)
  exact isOver_frameRep (isUnit_frame_staticRep F x) contMDiff_const
    (fun q z _ => (contDiff_const.mul
      (contDiff_const.mul ((TR.contDiff_endRotation _).comp contDiff_fst))).contDiffAt)
    contDiffOn_const ⟨_, isWhitneyDisk_const x, rfl, fun q _ => by simp [diskExtension]⟩
    (fun _ => image_crossingFrame F x.2) (hend _) (hend _)

/-- It gives the linearised equation of every path. -/
theorem isLinearization_staticRep (x : ↥(Tα ∩ Tβ)) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    (staticRep F (x : X)).IsLinearization J := by
  intro ξ hξ p hp
  set a : Fin d → ℝ := F.angle (x : X)
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ (x : X)).restrictScalars ℝ
  set Ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => B * TR.endRotation a q.1 with hΨ
  set r : StripRep d X := staticRep F (x : X)
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hnhds : HeegaardFloer.strip ∈ nhds p :=
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) fun q hq =>
      ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hξp : HasFDerivAt ξ (fderiv ℝ ξ p) p :=
    ((hξ.1.2.1.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  have hΨp : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ψ p * diagI a)) p := by
    have h : HasDerivAt (fun s => B * TR.endRotation a s) (Ψ p * diagI a) p.1 := by
      rw [hΨ, mul_assoc]
      exact (TR.hasDerivAt_endRotation a p.1).const_mul B
    refine (h.hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp
  have hchart : ∀ q, r.frameInChart (r.map p) q = Ψ q := fun q => by
    show (chartDeriv (x : X) (x : X)).comp (Ψ q) = Ψ q
    rw [chartDeriv_self]
    rfl
  have hd := (hΨp.clm_apply hξp).fderiv
  have hcons : fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p = 0 :=
    fderiv_const_apply (extChartAt 𝓘(ℝ, Fin d → ℂ) (x : X) (x : X))
  have hinv : ∀ v, Ψ p (Ring.inverse (Ψ p) v) = v :=
    fun v => DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_frame_staticRep F x p).1) v
  simp only [hchart, hcons]
  rw [hd]
  simp only [StripRep.operator, if_pos hps, fderivWithin_of_mem_nhds hnhds]
  have e1 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ψ p * diagI a)).flip (ξ p) (1, 0) =
      Ψ p (diagI a (ξ p)) := by simp
  have e2 : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Ψ p * diagI a)).flip (ξ p) (0, 1) = 0 := by
    simp
  rw [add_apply, add_apply, e1, e2, add_zero]
  show Ψ p (fderiv ℝ ξ p (1, 0) + Ring.inverse (Ψ p) (show Fin d → ℂ from
    J p.1 x (Ψ p (fderiv ℝ ξ p (0, 1)))) + diagI a (ξ p)) = Ψ p (fderiv ℝ ξ p (1, 0)) +
      Ψ p (diagI a (ξ p)) + (show Fin d → ℂ from J p.1 x (Ψ p (fderiv ℝ ξ p (0, 1)))) + _
  rw [map_add, map_add, hinv, zero_apply, map_zero, add_zero]
  abel

variable {F} [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hF : F.ExtendsLocally)

include hF in
/-- **For every family tamed by one form at the crossing its operator is invertible.** -/
theorem isFraming_staticRep (x : ↥(Tα ∩ Tβ)) {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    (hK : IsTamedJoining Tα Tβ K T) {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hβ : IsCommonForm x K β) :
    (noBorder d).IsFraming
      (fieldOperator (familyLead (staticRep F (x : X)) K) (staticRep F (x : X)).potential)
      (stripSections d) (stripTargets d) (stripForms d) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  set a : Fin d → ℝ := F.angle (x : X)
  set B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (F.frameβ (x : X)).restrictScalars ℝ
  set r : StripRep d X := staticRep F (x : X)
  have hr := isOver_staticRep F x
  refine Continuation.isFraming_noBorder hp hp' hF hK hr ?_
  have hBI : ∀ v, B (Complex.I • v) = Complex.I • B v := fun v => map_smul (F.frameβ (x : X)) _ v
  have hB0 : ∀ v, v ≠ 0 → B v ≠ 0 := fun v hv h => hv ((F.bijective_β _ x.2.2).1 (h.trans
    (map_zero B).symm))
  refine TR.bijective_linOperator_of_turned (β := β.bilinearComp B B) (T := |T|)
    (fun v w => hβ.skew _ _)
    (fun v w => by simpa only [ContinuousLinearMap.bilinearComp_apply, hBI] using hβ.map_smul_I _ _)
    (fun v hv => by
      simpa only [ContinuousLinearMap.bilinearComp_apply, hBI] using hβ.pos _ (hB0 v hv))
    (fun v w hv hw => ⟨?_, ?_⟩) (hK.hasBoundedDeriv_lead hr).1 ?_ ?_ hp hp' (F.isGeneric _ x.2)
    (abs_nonneg T) ?_ ?_
  · exact hβ.isotropic_upper _ (F.image_β _ x.2.2 ▸ mem_image_of_mem _ hv) _
      (F.image_β _ x.2.2 ▸ mem_image_of_mem _ hw)
  · show β (F.frameβ x (TR.endRotation a 1 v)) (F.frameβ x (TR.endRotation a 1 w)) = 0
    rw [← F.rotation _ x.2, ← F.rotation _ x.2]
    exact hβ.isotropic_lower _ (F.image_α _ x.2.1 ▸ mem_image_of_mem _ hv) _
      (F.image_α _ x.2.1 ▸ mem_image_of_mem _ hw)
  · exact fun q hq v => hK.familyLead_familyLead hr hq v
  · intro q hq v hv
    have e : B (TR.endRotation a q.1 (familyLead r K q v)) =
        GLUB.flatPath (K q.2) q.1 x (B (TR.endRotation a q.1 v)) := by
      have hu := (isUnit_frame_staticRep F x q).1
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) _
    show 0 < β (B (TR.endRotation a q.1 v)) (B (TR.endRotation a q.1 (familyLead r K q v)))
    rw [e]
    exact hβ.tames _ _ hq.1 _ (hB0 _ fun h => hv
      ((ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_endRotation a q.1)).1
        (h.trans (map_zero _).symm)))
  · intro s _ t ht
    have h : K t = K |T| := (hK.eq_top t ((le_abs_self T).trans ht)).trans
      (hK.eq_top _ (le_abs_self T)).symm
    simp only [familyLead, h]
    rfl
  · intro s _ t ht
    have h : K t = K (-|T|) := (hK.eq_bot t (ht.trans (neg_le_neg (le_abs_self T)))).trans
      (hK.eq_bot _ (neg_le_neg (le_abs_self T))).symm
    simp only [familyLead, h]
    rfl


omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The cuts of a family have the operators of its paths, read at the times of the cut clock. -/
theorem familyOperator_cutPath (r : StripRep d X) (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (T τ : ℝ) :
    familyOperator r (fun s t => familyPaths K J (cutClock (sweepTime T τ) t) s) =
      familyOperator r (cutPath K T τ) := by
  funext ξ p
  simp only [familyOperator, StripRep.operator, cutPath, cutFamily, cutClock]
  split
  · next hp => simp only [familyPaths, if_pos hp.1]
  · rfl

include hF in
/-- A border that frames all the cuts of a tamed family is transported to itself along them. -/
theorem transportSign_cutPath {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {r : StripRep d X} (hr : r.IsOver φ)
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    (hK : IsTamedJoining Tα Tβ (familyPaths K J) (|T| + 1))
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1, (noBorder d).IsFraming (familyOperator r (cutPath K T τ))
      (stripSections d) (stripTargets d) (stripForms d)) :
    SingularInstanton.TransportSign (fun τ => familyOperator r (cutPath K T τ))
      (stripSections d) (stripTargets d) (stripForms d) (noBorder d) (noBorder d) 1 := by
  set P := familyPaths K J
  let L : ℝ → ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ t =>
    P (cutClock (sweepTime T τ) t)
  have hL : ∀ τ, IsTamedJoining Tα Tβ (L τ) (|(|T| + 1)| + |sweepTime T τ| + 1) := fun τ =>
    isTamedJoining_cutClock hK _
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let A : ℝ × ℝ → StripW d →L[ℝ] StripE d := fun z =>
    TR.linOperator (familyLead r fun t => Scaling.scaledPath (fun _ _ => z.2) (L z.1 t))
      r.potential
  have hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hB := (hasUniformDerivBounds_coefficients hr (hK.tamed 0).1).2
    refine continuousOn_linOperator_of_isSupContinuous
      (fun z hz => (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).1.continuousOn)
      (fun _ _ => (hB.1 ()).continuousOn) (fun z hz => ?_) (isSupContinuous_cut hK hr)
      (isSupContinuous_potential (r := fun _ => r) (g := fun _ => (0 : ℝ)) continuousOn_const
        (fun _ _ => left_mem_Icc.2 zero_le_one) (isContinuousFamily_const hr))
    obtain ⟨C, -, hC⟩ := (((hL z.1).scaled hz.2).hasBoundedDeriv_lead hr).uniform.exists_norm_le
    obtain ⟨C', -, hC'⟩ := hB.exists_norm_le
    exact ⟨max C C', fun q hq => ⟨(hC () q hq).trans (le_max_left _ _),
      (hC' () q hq).trans (le_max_right _ _)⟩⟩
  have hop : ∀ τ, familyScaling r (L τ) 1 = familyOperator r (cutPath K T τ) := fun τ => by
    rw [(hL τ).familyScaling_one, ← familyOperator_eq_fieldOperator]
    exact familyOperator_cutPath r K J T τ
  have key := (realisation d).transportSign_of_varying (m := 0) (n := 0)
    (Dt := fun τ => familyScaling r (L τ) 1) (Lt := fun τ => A (τ, 1))
    (ψ := fun _ => (noBorder d).ψ) (Q := fun _ => (noBorder d).Q) (M := fun _ => (noBorder d).M)
    (eψ := fun _ => Fin.elim0) (ℓ := fun _ => Fin.elim0)
    (fun τ _ => ((hL τ).scaled h1).realises two_lt_four four_ne_top hF hr)
    (fun τ _ => ((hL τ).scaled h1).isFredholm two_lt_four four_ne_top hF hr)
    (hA.comp (f := fun τ : ℝ => (τ, (1 : ℝ))) (continuous_id.prodMk continuous_const).continuousOn
      fun τ hτ => ⟨hτ, h1⟩) (fun τ hτ => by rw [hop]; exact hb τ hτ) (fun _ _ j => j.elim0)
    continuousOn_const (fun _ _ i => i.elim0) continuousOn_const continuousOn_const
  simp only [hop] at key
  exact key

section Sign

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  (hI : complexPath d X ∈ 𝒥)
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  (hK : IsTamedJoining Tα Tβ (familyPaths K J) (|T| + 1))
  (hbot : ∀ t ≤ -(|T| + 1), familyPaths K J t = J)
  (hs : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥)

include hF hI hK hbot hs in
/-- **A strip of a tamed family has at most one sign.** -/
theorem hasStripSign_unique {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {u : C(closedBall (0 : ℂ) 1, X)} {ε ε' : ℤ} (h : HasStripSign o J K T φ u ε)
    (h' : HasStripSign o J K T φ u ε') : ε = ε' := by
  obtain ⟨hJ, -, r, f, σ, hr, hm, hl, hb, hf, hσ, rfl⟩ := h
  obtain ⟨-, -, r', f', σ', hr', hm', hl', hb', hf', hσ', rfl⟩ := h'
  set L := familyPaths K J
  have hop : ∀ q : StripRep d X, familyOperator q (fun s t => L t s) = familyOperator q K :=
    fun q => familyOperator_familyPaths q K J
  have hlin : ∀ q : StripRep d X, IsFamilyLinearization q K →
      IsFamilyLinearization q fun s t => L t s := by
    intro q hq ξ hξ p hp
    have hs : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
    have := hq ξ hξ p hp
    rw [hop]
    simpa only [L, familyPaths, if_pos hs, pathInChart] using this
  have hfr : ∀ {q : StripRep d X}, (emptyBorder d).IsFraming (familyOperator q K) (stripSections d)
      (stripTargets d) (stripForms d) → (emptyBorder d).IsFraming
        (fieldOperator (familyLead q L) q.potential) (stripSections d) (stripTargets d)
        (stripForms d) := fun {q} hq => by
    rw [← familyOperator_eq_fieldOperator, hop]
    exact hq
  have hsweep : ∀ q : StripRep d X, ∀ τ,
      familyOperator q (cutPath (fun s t => L t s) T τ) = familyOperator q (cutPath K T τ) :=
    fun q τ => by
      funext ξ p
      simp only [familyOperator, StripRep.operator, cutPath, cutFamily]
      split
      · next hp => simp only [L, familyPaths, if_pos hp.1]
      · rfl
  rw [← familySign_eq_mul_of_cutPath (o := o) hI hF hK hbot hJ hs hr hf (hfr hb)
      (transportSign_congr (fun τ _ v _ => by rw [hsweep]) hσ),
    ← familySign_eq_mul_of_cutPath (o := o) hI hF hK hbot hJ hs hr' hf' (hfr hb')
      (transportSign_congr (fun τ _ v _ => by rw [hsweep]) hσ')]
  have key := Continuation.familySign_eq_of_isFamilyLinearization (o := o) (c := 0) hI hF hK hr hr'
    (fun p hp => by rw [sub_zero, hm p hp, hm' p hp]) (hlin r hl) (by simpa using hlin r' hl')
    (hfr hb)
  have e : (emptyBorder d).transport (r.reframe r' 0) (r'.reframe r (-0)) = emptyBorder d :=
    (eq_noBorder rfl rfl).trans (eq_noBorder rfl rfl).symm
  rw [e] at key
  simpa only [sub_zero] using key.symm

include hF hI hK hbot hs in
/-- **The constant strip at a crossing has the sign one in every system** when one form there tames
the family. -/
theorem hasStripSign_const_iff (x : ↥(Tα ∩ Tβ)) (hKa : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (hJ : J ∈ 𝒥) {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hβ : IsCommonForm x (familyPaths K J) β) (ε : ℤ) :
    HasStripSign o J K T (constantClass x) (ContinuousMap.const _ (x : X)) ε ↔ ε = 1 := by
  set r := staticRep F (x : X)
  have hr : r.IsOver (constantClass x) := isOver_staticRep F x
  have hb : ∀ τ, (noBorder d).IsFraming (familyOperator r (cutPath K T τ)) (stripSections d)
      (stripTargets d) (stripForms d) := fun τ => by
    have h := isFraming_staticRep hF x (isTamedJoining_cutClock hK (sweepTime T τ))
      (β := β) ⟨hβ.toIsTamingForm, fun t => hβ.tames _, hβ.isotropic_lower, hβ.isotropic_upper⟩
    rwa [← familyOperator_eq_fieldOperator, familyOperator_cutPath] at h
  have e₀ : familyOperator r (cutPath K T 0) = r.operator J := by
    rw [← familyOperator_cutPath r K J]
    refine funext fun ξ => funext fun p => ?_
    simp only [familyOperator]
    rw [show familyPaths K J (cutClock (sweepTime T 0) p.2) = J from
      hbot _ ((cutClock_le _ _).trans (by unfold sweepTime; linarith [le_abs_self T]))]
  have e₁ : familyOperator r (cutPath K T 1) = familyOperator r K := by
    rw [← familyOperator_cutPath r K J, ← familyOperator_familyPaths r K J]
    refine funext fun ξ => funext fun p => ?_
    have h1 : |T| + 1 ≤ sweepTime T 1 := by
      unfold sweepTime
      linarith
    simp only [familyOperator]
    rcases le_total p.2 (sweepTime T 1) with ht | ht
    · rw [cutClock_of_le ht]
    · rw [show familyPaths K J (cutClock (sweepTime T 1) p.2) = familyPaths K J p.2 from
        (hK.eq_top _ (h1.trans (le_cutClock ht))).trans (hK.eq_top _ (h1.trans ht)).symm]
  have key : HasStripSign o J K T (constantClass x) (ContinuousMap.const _ (x : X)) 1 := by
    refine ⟨hJ, const_mem_continuationModuli x hKa, r, emptyBorder d, 1, hr,
      fun p _ => show (x : X) = _ by simp [diskExtension], fun ξ hξ p hp =>
        isLinearization_staticRep F x (fun s => K s p.2) ξ hξ p hp, e₁ ▸ hb 1, e₀ ▸ hb 0,
      transportSign_cutPath hF hr hK fun τ _ => hb τ, ?_⟩
    rw [one_mul]
    exact (sign_noBorder o hJ hr (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) (e₀ ▸ hb 0)).symm
  exact ⟨fun h => hasStripSign_unique hF hI hK hbot hs h key, fun h => h ▸ key⟩

end Sign

end Static

section Count

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {J : D.StructurePath}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct} {T : ℝ}

/-- **The signed count of a family whose strips of index zero are constant**: there is one strip
from each generator to itself, at multiplicity zero, and no other. -/
theorem signedStripCount_eq (or : D.Orientations)
    (hKa : IsAlmostComplexFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K)
    (hconst : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ z, u z = x.1)
    (hsign : ∀ (x : D.Generator) (ε : ℤ), HasStripSign or J K T (constantClass x)
      (ContinuousMap.const _ x.1) ε ↔ ε = 1) [DecidableEq D.Generator] (x y : D.Generator) (n : ℤ) :
    signedStripCount D.basepoint or J K T x y n = if y = x ∧ n = 0 then 1 else 0 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hz := fun j => DiagramClasses.basepoint_notMem D.isDiagram
    (a := D.lower) (b := D.upper) (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint)
    (fun _ => rfl) 0 j
  have hrefl := CPT.classEquiv_mk_of_forall_eq x.2 (isWhitneyDisk_const x) fun _ => rfl
  have hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (constantClass x) 0 := by
    have h := MaslovSplice.maslovIndex_refl ha hb hab x.2
    rwa [(Equiv.symm_apply_eq _).2 hrefl.symm] at h
  have hmult : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint (constantClass x) 0 :=
    hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (fun k => (hz k).1) x.2 hrefl
  -- a strip in a class of index zero is the constant disc
  have key : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) u,
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ →
      y = x ∧ u = ContinuousMap.const _ x.1 := by
    intro φ u h0 hu
    have hux := hconst x y φ h0 u hu
    exact ⟨Subtype.ext ((hu.2.1.2.1 StripPath.topPoint rfl).symm.trans (hux _)),
      ContinuousMap.ext hux⟩
  have hclass : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1),
      ContinuousMap.const _ x.1 ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 φ →
      φ = constantClass x := fun φ h => h.2.2.1.symm
  classical
  unfold signedStripCount
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have hset : continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 y.1 (constantClass y) =
        {ContinuousMap.const _ y.1} :=
      eq_singleton_iff_unique_mem.2 ⟨const_mem_continuationModuli y hKa,
        fun u hu => (key _ u hμ hu).2⟩
    have hcond : (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) (constantClass y) μ ↔ μ = 0) ∧
        ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint (constantClass y) m ↔ m = 0 :=
      ⟨fun μ => ⟨fun h' =>
          (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab _).unique h' hμ,
        fun e => e ▸ hμ⟩,
        fun m => ⟨fun h' => DiagramClasses.hasClassMultiplicity_unique (fun k => (hz k).1)
          (fun k => (hz k).2) h' hmult, fun e => e ▸ hmult⟩⟩
    refine (finsum_eq_single _ (constantClass y) fun φ hφ => ite_eq_right_iff.2 fun hc =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd ?_ hφ).trans ((if_pos hcond).trans ?_)
    · obtain ⟨-, rfl⟩ := key φ u ((hc.1 0).2 rfl) hu
      exact hclass φ hu
    · rw [hset, finsum_mem_singleton]
      unfold stripSign
      rw [show {ε : ℤ | HasStripSign or J K T (constantClass y) (ContinuousMap.const _ y.1) ε} = {1}
        from Set.ext fun ε => hsign y ε, finsum_mem_singleton]
  · refine finsum_eq_zero_of_forall_eq_zero fun φ => ite_eq_right_iff.2 fun hc =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu => absurd ?_ h
    obtain ⟨rfl, rfl⟩ := key φ u ((hc.1 0).2 rfl) hu
    obtain rfl := hclass φ hu
    exact ⟨rfl, ((hc.2 0).1 hmult).symm⟩

/-- The nearly symmetric paths contain the complex structure and the scaled paths. -/
theorem scaledPath_mem (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal
      D.metric J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
        (complexPath (D.genus + 1 - 1) D.SymProduct) ∧
      ∀ c ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal
        D.metric (Scaling.scaledPath (fun _ _ => c) J) := by
  obtain ⟨P₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := D.exists_isNearlySymmetric
  have h : ∀ c ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal
      D.metric (Scaling.scaledPath (fun _ _ => c) J) := fun c hc =>
    Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ contMDiffOn_const fun _ _ _ => hc
  exact ⟨scaledPath_zero (d := D.genus + 1 - 1) (X := D.SymProduct) J ▸
    h 0 (left_mem_Icc.2 zero_le_one), h⟩

/-- **The signed count of a family that stays at a path**: where the discs of the path in the
classes of index zero are constant, there is one strip from each generator to itself, at
multiplicity zero and with the sign one, and no other. -/
theorem signedStripCount_const
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    (hconst : FloerTheory.ContinuationTests.ConstantInIndexZero D J) (or : D.Orientations) (T : ℝ)
    [DecidableEq D.Generator] (x y : D.Generator) (n : ℤ) :
    signedStripCount D.basepoint or J (fun s _ => J s) T x y n =
      if y = x ∧ n = 0 then 1 else 0 := by
  obtain ⟨F, hF⟩ := exists_framedTori_of_analyticDiagram D
  have hP : familyPaths (fun s _ => J s) J = fun _ => J := by
    refine funext fun t => funext fun s => ?_
    simp [familyPaths]
  have hJt := D.isTamedPath hJ
  obtain ⟨hI, hs⟩ := scaledPath_mem hJ
  have hKa : IsAlmostComplexFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) fun s _ => J s :=
    GenericPaths.isAlmostComplexFamily_const_iff.2 hJ.1
  refine signedStripCount_eq or hKa (fun x y φ h0 u hu z => ?_) (fun x => ?_) x y n
  · exact (hconst x y φ h0 u ⟨hJ.1, hu.2⟩ z StripPath.bottomPoint).trans
      (hu.2.1.1 StripPath.bottomPoint rfl)
  · obtain ⟨β, hβ, hpos, hα, hβ'⟩ := hJt.2 x.1
    exact hasStripSign_const_iff hF hI (by rw [hP]; exact hJt.isTamedJoining _)
      (fun t _ => by rw [hP]) hs x hKa hJ
      (hP ▸ ⟨hβ, fun _ => hpos, hα x.2.1, hβ' x.2.2⟩ : IsCommonForm x _ β)

end Count

end FurtherNotions.SignedEdges

end
