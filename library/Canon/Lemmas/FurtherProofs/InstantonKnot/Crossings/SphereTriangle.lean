/-
Skein functions vanish on marked manifolds with a sphere that a circle off the surface crosses once.
-/
import Canon.Lemmas.FurtherTheory.NullMove.Existence
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CollapsedSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CurveChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.MeridianDisc
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SkeinFunction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereBetti
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SphereTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SurgeryClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SurgeryEmbedding

/-!
# Skein functions and spheres

Let a circle cross a sphere in a closed 3-manifold once.  The twist along the sphere turns the tube
of the circle once, so that the surgeries along two successive framings of the circle give the same
manifold.  Both lower the first Betti number, and the surgery triangle shows that a skein function
is zero on the manifold.

## Main results

* `FurtherProofs.InstantonKnot.Marked.IsSkeinFunction.apply_eq_zero_of_isDualTube`
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Knot Clasper FurtherTheory.NullMove

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [T2Space Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {o : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}

omit [T2Space Y] in
/-- Double covers are trivial on the new core of a surgery if the meridian bounds a disc off the old
one. -/
theorem hasSign_newCore {κ : ℝ × ℂ → Y} {f : Y → Z} {ν : ℝ × ℂ → Z}
    (h : IsFramedSurgery o (fun _ : Unit => κ) oZ f fun _ => ν) {D : ℂ → Y}
    (hD : ContinuousOn D (Metric.closedBall 0 1))
    (hDκ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, D z ∉ range fun t : ℝ => κ (t, 0))
    (hD1 : ∀ z, ‖z‖ = 1 → D z = κ (0, z)) (r : PathTransport Z ℤˣ) :
    HasSign r (range fun s : ℝ => ν (s, 0)) 1 := by
  have hexp : IsOpenQuotientMap Circle.exp := ⟨Circle.exp_surjective, Circle.exp.continuous,
    Circle.isCoveringMap_exp.isOpenMap⟩
  have hq : ∀ u : I, ‖((u / 2 : ℝ) : ℂ)‖ < 1 := fun u => by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [u.2.1])]
    linarith [u.2.2]
  have hν : ∀ (s t : ℝ) {w : ℂ}, ‖w‖ < 1 →
      (ν (s, w) = ν (t, w) ↔ Circle.exp s = Circle.exp t) := fun s t w hw => by
    rw [h.2.2.2.2.2.2.1 () () _ (by simpa using hw) _ (by simpa using hw), Circle.ext_iff]
    simp
  have harg : ∀ (t : ℝ) {w : ℂ}, ‖w‖ < 1 → ν (Complex.arg (Circle.exp t), w) = ν (t, w) :=
    fun t w hw => (hν _ _ hw).2 (Circle.exp_arg _)
  have hcore : (GraphClasper.tubeCores fun _ : Unit => κ) = range fun t : ℝ => κ (t, 0) := by
    simp only [GraphClasper.tubeCores, iUnion_const]
  have hinv : ∀ z : Circle, ‖((z⁻¹ : Circle) : ℂ)‖ = 1 := fun z => z⁻¹.norm_coe
  -- the new core, a circle in the new solid torus, the meridian and a point are homotopic
  let F : C(I × Circle, Z) := ⟨fun p => ν (Complex.arg p.2, ((p.1 / 2 : ℝ) : ℂ)), by
    rw [(IsOpenQuotientMap.id.prodMap hexp).isQuotientMap.continuous_iff]
    have h1 : Continuous fun p : I × ℝ => ν (p.2, ((p.1 / 2 : ℝ) : ℂ)) :=
      (h.2.2.2.2.1 ()).continuousOn.comp_continuous (by fun_prop) fun p => by simpa using hq p.1
    exact h1.congr fun p => (harg p.2 (hq p.1)).symm⟩
  let G : C(I × Circle, Z) := ⟨fun p => f (κ (0, (((1 + p.1) / 2 : ℝ) : ℂ) * (p.2⁻¹ : Circle))), by
    have h1 : ∀ p : I × Circle, ‖(((1 + p.1) / 2 : ℝ) : ℂ) * (p.2⁻¹ : Circle)‖ = (1 + p.1) / 2 :=
      fun p => by
        rw [norm_mul, hinv, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith [p.1.2.1])]
    refine h.2.1.continuousOn.comp_continuous ((h.1.2.1 ()).continuousOn.comp_continuous
      (by fun_prop) fun p => ⟨trivial, ?_⟩) fun p => h.1.notMem_tubeCores () 0 ?_ ?_
    · rw [mem_closedBall_zero_iff, h1]
      linarith [p.1.2.2]
    · rw [← norm_ne_zero_iff, h1]
      linarith [p.1.2.1]
    · rw [h1]
      linarith [p.1.2.2]⟩
  let E : C(I × Circle, Z) := ⟨fun p => f (D ((1 - p.1 : ℝ) * (p.2⁻¹ : Circle))), by
    have h1 : ∀ p : I × Circle, ((1 - p.1 : ℝ) : ℂ) * (p.2⁻¹ : Circle) ∈
        Metric.closedBall (0 : ℂ) 1 := fun p => by
      rw [mem_closedBall_zero_iff, norm_mul, hinv, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [p.1.2.2])]
      linarith [p.1.2.1]
    exact h.2.1.continuousOn.comp_continuous (hD.comp_continuous (by fun_prop) h1)
      fun p => hcore ▸ hDκ _ (h1 p)⟩
  let c (H : C(I × Circle, Z)) (u : I) : C(Circle, Z) := ⟨fun z => H (u, z), by fun_prop⟩
  have hc : ∀ H : C(I × Circle, Z), r.toFun (FundamentalGroup.circleLoop (c H 0)) =
      r.toFun (FundamentalGroup.circleLoop (c H 1)) := fun H =>
    r.toFun_circleLoop_eq_of_homotopic ⟨H, fun _ => rfl, fun _ => rfl⟩
  have e1 : c F 1 = c G 0 := by
    ext1 z
    have hz : ((z⁻¹ : Circle) : ℂ) = Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) := by
      rw [← Circle.coe_exp, Circle.exp_neg, Circle.exp_arg]
    have h1 := h.2.2.2.2.2.2.2.2.2 () 0 (-Complex.arg z) (1 / 2) (by norm_num)
    rw [← hz] at h1
    simpa [c, F, G] using h1.symm
  have e2 : c G 1 = c E 0 := by
    ext1 z
    have h1 := congrArg f (hD1 _ (hinv z))
    simpa [c, G, E] using h1.symm
  have e3 : r.toFun (FundamentalGroup.circleLoop (c E 1)) = 1 :=
    (r.toFun_congr _ (Path.refl (f (D 0))) fun t => by
      show f (D _) = f (D 0)
      simp).trans (r.map_refl _)
  refine ⟨1, fun _ => c F 0, fun _ => ?_, fun k l hkl => absurd (Subsingleton.elim k l) hkl, ?_, ?_⟩
  · refine ((c F 0).continuous.isClosedEmbedding fun z z' e => ?_).isEmbedding
    have h1 : ν (Complex.arg z, 0) = ν (Complex.arg z', 0) := by simpa [c, F] using e
    rw [← Circle.exp_arg z, ← Circle.exp_arg z', (hν _ _ (by simp)).1 h1]
  · rw [iUnion_const, ← Circle.exp_surjective.range_comp (c F 0)]
    refine congrArg range (funext fun t => ?_)
    simpa [c, F] using (harg t (w := 0) (by simp)).symm
  · rw [Finset.univ_unique, Finset.prod_singleton, hc, e1, hc, e2, hc, e3]

open LaurentPolynomial in
private theorem apply_eq_zero_of_surface {χ : Marked → ℤ[T;T⁻¹]} (hχ : Marked.IsSkeinFunction χ)
    {A : Marked} {β : EuclideanSpace ℝ (Fin 3) → A.Y} {δ ε ρ : ℝ}
    (hβ : IsSphereShell A.orientation β δ) {K : Link (𝓡 3) A.Y 1} {T : Tube K}
    (hTo : T.PreservesOrientation A.orientation) (hT : IsDualTube β T δ ε ρ)
    (hs : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → A.surface (T 0 p) = -1)
    (hg : ∃ g : ℝ → ℝ, Continuous g ∧ g.Periodic (2 * Real.pi) ∧
      ∀ t, A.grading (K 0 t) = Complex.exp (g t * Complex.I))
    (hw : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 → T 0 p ∉ A.curve) : χ A = 0 := by
  obtain ⟨Θ, hΘo, hΘT, hΘη, H, hH, hH1⟩ := hT.exists_turn hβ
  obtain ⟨D, hD, hDK, hD1⟩ := hT.exists_meridianDisc hβ
  have hdis : Disjoint A.curve (solidTorus (T 0)) := disjoint_right.2 <| by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact hw p (by linarith [mem_closedBall_zero_iff.1 hp])
  have htw : T.twist (fun _ => 1) 0 = turnedTube (T 0) 1 := funext fun p => by
    rw [show p = (p.1, p.2) from rfl, Tube.twist_apply, turnedTube, mul_comm]
    push_cast
    rfl
  have hturn : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → turnedTube (T 0) 1 p ∈ solidTorus (T 0) := fun p hp =>
    ⟨_, ⟨trivial, by
      rwa [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]⟩, rfl⟩
  -- the two surgeries
  obtain ⟨B, f, ν, hB, -, -, hBc, hBg⟩ := A.exists_isSurgery T hTo hs hg hdis True
  obtain ⟨C, f', ν', hC, -, -, hCc, hCg⟩ := A.exists_isSurgery (T.twist fun _ => 1)
    (fun i => Tube.twist_preserves _ (hTo i))
    (fun p hp => by
      obtain ⟨q, hq, e⟩ := hturn p hp
      rw [htw, ← e]
      exact hs q (mem_closedBall_zero_iff.1 hq.2))
    hg (hdis.mono_right (by
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      rw [htw]
      exact hturn p (mem_closedBall_zero_iff.1 hp))) False
  rw [htw] at hC
  have hb := finrank_integralH1_of_meridianDisc T hD hDK hD1 0
    (by rw [turnedTube_zero]; exact hB.isFramedSurgery)
  replace hBc : B.curve = f '' A.curve ∪ range fun s : ℝ => ν (s, 0) :=
    hBc.trans (congrArg (f '' A.curve ∪ ·) (Set.ext fun _ => and_iff_right trivial))
  replace hCc : C.curve = f' '' A.curve := by simpa using hCc
  have htri : A.IsTriangle B C := ⟨T 0, f, ν, f', ν', hB, hC, hBc, hCc⟩
  rw [← hχ.triangle_fst htri hb, sub_eq_zero]
  -- they are diffeomorphic
  obtain ⟨j, hj1, hj2, hjinj, hjloc, hjo⟩ := exists_surgeryEmbedding hB.isFramedSurgery
    isCompact_empty (incl := Θ) Θ.injective.injOn (fun x _ => Θ.contMDiff x) (fun x _ => hΘo x) (by simp)
    (isFramedSurgery_congr hC.isFramedSurgery fun _ t w hw => hΘT (t, w) hw)
  simp only [mem_empty_iff_false, not_false_eq_true, image_empty, compl_empty,
    forall_const] at hj1 hj2 hjinj hjloc hjo
  have hjd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := fun y => hjloc y
  have hjs : Function.Surjective j := by
    have h1 : IsClopen (range j) :=
      ⟨(isCompact_range hjd.contMDiff.continuous).isClosed, hjd.isOpen_range⟩
    exact range_eq_univ.1 (h1.eq_univ (range_nonempty j))
  let F : B.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ C.Y := hjd.diffeomorphOfBijective ⟨injOn_univ.1 hjinj, hjs⟩
  have hcores : (GraphClasper.tubeCores fun _ : Unit => T 0) = range (K 0) := by
    simp only [GraphClasper.tubeCores, T.core, iUnion_const]
  have hcores' : (GraphClasper.tubeCores fun _ : Unit => turnedTube (T 0) 1) = range (K 0) := by
    simp only [GraphClasper.tubeCores, turnedTube, zero_mul, T.core, iUnion_const]
  have hFf : ∀ y ∉ range (K 0), F (f y) = f' (Θ y) := fun y hy => hj1 y (hcores ▸ hy)
  have hclass : ∀ {η : A.Y → ℂ} {ηB : B.Y → ℂ} {ηC : C.Y → ℂ}, SameClassOn univ η (η ∘ Θ) →
      Continuous ηB → (∀ y, ‖ηB y‖ = 1) → Continuous ηC → (∀ y, ‖ηC y‖ = 1) →
      SameClassOn (solidTorus (T 0))ᶜ η (ηB ∘ f) →
      SameClassOn (solidTorus (turnedTube (T 0) 1))ᶜ η (ηC ∘ f') →
      SameClassOn univ ηB (ηC ∘ F) := fun {η ηB ηC} h0 hB1 hB2 hC1 hC2 h1 h2 => by
    refine sameClassOn_univ_of_isFramedSurgery T hB.isFramedSurgery hB1 hB2
      (hC1.comp F.continuous) (fun y => hC2 _) ?_
    have h3 := h2.comp (t := (solidTorus (T 0))ᶜ) Θ.continuous.continuousOn (by
      rintro y hy ⟨p, hp, e⟩
      rw [← hΘT p (mem_closedBall_zero_iff.1 hp.2)] at e
      exact hy ⟨p, hp, Θ.injective e⟩)
    refine (h1.symm.trans ((h0.mono (subset_univ _)).trans h3)).congr (fun _ _ => rfl)
      fun y hy => (congrArg ηC (hFf y fun hK => hy ?_)).symm
    obtain ⟨t, rfl⟩ := hK
    exact ⟨(t, 0), ⟨trivial, by simp⟩, T.core 0 t⟩
  refine Marked.apply_eq_of_hasSign hχ.isDiffeo (hBg.trans hCg.symm) F hjo
    (hclass (hΘη _ A.contMDiff_surface.continuous A.norm_surface ⟨fun _ => Real.pi,
      continuous_const, fun _ => rfl, fun t => ?_⟩) B.contMDiff_surface.continuous B.norm_surface
      C.contMDiff_surface.continuous C.norm_surface hB.surface hC.surface)
    (hclass (hΘη _ A.contMDiff_grading.continuous A.norm_grading hg) B.contMDiff_grading.continuous
      B.norm_grading C.contMDiff_grading.continuous C.norm_grading hB.grading hC.grading)
    fun r e hr => ?_
  · rw [Complex.exp_pi_mul_I, ← T.core]
    exact hs _ (by simp)
  -- the curves have the same signs
  let X : Set A.Y := (T 0 '' {p | ‖p.2‖ < 2})ᶜ
  have hXw : A.curve ⊆ X := fun y hy => by
    rintro ⟨p, hp, rfl⟩
    exact hw p (le_of_lt hp) hy
  have hwK : ∀ y ∈ A.curve, y ∉ range (K 0) := by
    rintro _ hy ⟨t, rfl⟩
    exact hw (t, 0) (by simp) (by rwa [T.core])
  have hf' : ContinuousOn f' (range (K 0))ᶜ := hcores' ▸ hC.isFramedSurgery.2.1.continuousOn
  have hi' : InjOn f' (range (K 0))ᶜ := hcores' ▸ hC.isFramedSurgery.2.2.1
  let P : C(I × X, C.Y) := ⟨fun p => f' (H (p.1, p.2)),
    hf'.comp_continuous (hH.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩)
      fun p => (hH1 _ p.2.2).2.2 _ p.1.2⟩
  let c (u : I) : C(X, C.Y) := ⟨fun y => P (u, y), by fun_prop⟩
  have hc0 : ∀ y : X, c 0 y = f' y := fun y => congrArg f' (hH1 _ y.2).1
  have hc1 : ∀ y : X, c 1 y = f' (Θ y) := fun y => congrArg f' (hH1 _ y.2).2.1
  have hΘK : ∀ y ∈ A.curve, Θ y ∉ range (K 0) := fun y hy =>
    (hH1 _ (hXw hy)).2.1 ▸ (hH1 _ (hXw hy)).2.2 1 (by simp)
  have hcurve : IsCompact A.curve := by
    obtain ⟨n, b, -, -, h, -⟩ := A.isTransverseCurve
    exact h ▸ isCompact_iUnion fun k => isCompact_range (b k).contMDiff.continuous
  have hsub : Subtype.val '' ((Subtype.val : X → A.Y) ⁻¹' A.curve) = A.curve := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hXw]
  have h0 : c 0 '' (Subtype.val ⁻¹' A.curve) = f' '' A.curve := by
    rw [← hsub, image_image]
    simp only [hc0, hsub]
  have h1 := HasSign.image_of_homotopic (ρ := r) (ε := e) (f := c 0) (g := c 1)
    (w := Subtype.val ⁻¹' A.curve) ⟨⟨P, fun _ => rfl, fun _ => rfl⟩⟩
    (Subtype.isCompact_iff.2 (hsub.symm ▸ hcurve))
    (fun x hx y hy e => Subtype.ext (hi' (hwK _ hx) (hwK _ hy)
      ((hc0 x).symm.trans (e.trans (hc0 y)))))
    (fun x hx y hy e => Subtype.ext (Θ.injective (hi' (hΘK _ hx) (hΘK _ hy)
      ((hc1 x).symm.trans (e.trans (hc1 y)))))) (by rwa [h0, ← hCc])
  have h2 := hasSign_newCore hC.isFramedSurgery hD (by simpa [turnedTube, T.core] using hDK)
    (fun z hz => by simpa [turnedTube] using hD1 z hz) r
  have h3 : c 1 '' (Subtype.val ⁻¹' A.curve) = F '' (f '' A.curve) := by
    rw [image_image, ← hsub, image_image]
    simp only [hsub]
    exact image_congr fun y hy => (hc1 y).trans (hFf _ (hwK _ hy)).symm
  have h4 : (range fun s : ℝ => ν' (s, 0)) = F '' range fun s : ℝ => ν (s, 0) := by
    rw [← range_comp]
    exact congrArg range (funext fun s => (hj2 (s, 0) (by simp)).symm)
  have hd : Disjoint (f '' A.curve) (range fun s : ℝ => ν (s, 0)) := disjoint_left.2 <| by
    rintro _ ⟨y, hy, rfl⟩ ⟨s, e⟩
    exact hB.isFramedSurgery.2.2.2.2.2.2.2.1 () s ⟨y, hcores ▸ hwK y hy, e.symm⟩
  rw [hBc, image_union, ← mul_one e]
  exact (h3 ▸ h1).union (h4 ▸ h2) (disjoint_image_of_injective F.injective hd)

open LaurentPolynomial in
/-- **Skein functions vanish on marked manifolds with a sphere** that a circle crosses once, if the
circle is off the surface and has degree zero for the grading. -/
theorem Marked.IsSkeinFunction.apply_eq_zero_of_isDualTube {χ : Marked → ℤ[T;T⁻¹]}
    (hχ : Marked.IsSkeinFunction χ) {A : Marked} {β : EuclideanSpace ℝ (Fin 3) → A.Y} {δ ε ρ : ℝ}
    (hβ : IsSphereShell A.orientation β δ) {K : Link (𝓡 3) A.Y 1} {T : Tube K}
    (hTo : T.PreservesOrientation A.orientation) (hT : IsDualTube β T δ ε ρ)
    (hs : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → A.surface (T 0 p) ≠ 1)
    (hg : ∃ g : ℝ → ℝ, Continuous g ∧ g.Periodic (2 * Real.pi) ∧
      ∀ t, A.grading (K 0 t) = Complex.exp (g t * Complex.I))
    (hw : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 2 → T 0 p ∉ A.curve) : χ A = 0 := by
  have hT0 : IsCompact (solidTorus (T 0)) := by
    have h := T.isCompact_closedTube
    rwa [Tube.closedTube, ← iSup_eq_iUnion, iSup_unique] at h
  obtain ⟨θ, hθ, hθ1, hθT, hθA, hθe, hθc⟩ := A.exists_collapsedSurface hT0 (by
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact hs p (mem_closedBall_zero_iff.1 hp))
  have hform : ∀ y, θ y = 1 →
      Manifold.angularForm (𝓡 3) θ y = Manifold.angularForm (𝓡 3) A.surface y := fun y hy => by
    have h1 := hθe y ((hθA y).1 hy)
    simp only [Manifold.angularForm, h1.self_of_nhds, h1.mfderiv_eq]
    rfl
  let A' : Marked := { A with
    surface := θ
    contMDiff_surface := hθ
    norm_surface := hθ1
    regular_surface := fun y hy => hform y hy ▸ A.regular_surface y ((hθA y).1 hy)
    isTransverseCurve := by
      obtain ⟨n, c, h1, h2, h3, h4⟩ := A.isTransverseCurve
      exact ⟨n, c, h1, h2, h3, fun k t =>
        ⟨(h4 k t).1, fun e => hform _ e ▸ (h4 k t).2 ((hθA _).1 e)⟩⟩
    odd_ncard := by simpa only [hθA] using A.odd_ncard }
  have h1 : χ A = χ A' := Marked.apply_eq_of_hasSign hχ.isDiffeo (A := A) (B := A') rfl
    (Diffeomorph.refl _ _ _) (.id _) hθc (.refl _ _) fun r e h => by
      rwa [Diffeomorph.coe_refl, image_id]
  rw [h1]
  exact apply_eq_zero_of_surface hχ (A := A') hβ hTo hT (fun p hp => hθT _ ⟨p, ⟨trivial, by
    rwa [mem_closedBall_zero_iff]⟩, rfl⟩) hg hw

end FurtherProofs.InstantonKnot

end
