/-
Tubes about closed curves in a page that cross one strip.
-/
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ArcField
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.TurnedStrip
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PageRing
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripOrientation
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TurningFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Tubes about curves in a page

A closed curve in a page of an open book has a tube: the flow of a field that is tangent to the
pages and crosses the curve gives the page about the curve, and the pages turn. Where the curve
crosses a strip the field is the first direction of the strip, so there the tube has the coordinates
of the strip.

## Main results

* `FurtherProofs.ContactClass.exists_stripDirection`: the first direction of a strip as a field.
* `FurtherProofs.ContactClass.IsStripBook.exists_ringField`: the field across the curve.
* `FurtherProofs.ContactClass.IsStripBook.exists_isPageRing_of_curve`: the tube.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ}

/-- **The direction of a strip.** The first direction of an embedded strip in a page goes on to a
smooth field near the strip that is tangent to the pages. -/
theorem exists_stripDirection
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x)
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hturn : IsPageTurn L ρ fun t => (H t).toHomeomorph) {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F U)
    (himm : ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p))
    (hpage : ∀ p ∈ U, ρ (F p) = -1 ∧ F p ∉ ⋃ i, range (L i)) (hinj : InjOn F U) :
    ∃ (O : Set M) (W : (x : M) → TangentSpace (𝓡 3) x), IsOpen O ∧ F '' U ⊆ O ∧
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) O ∧
      (∀ x ∈ O, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (W x)) = 0) ∧
      ∀ p ∈ U, W (F p) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p ((1 : ℝ), (0 : ℝ)) := by
  let G : ℝ × ℂ → M := fun q => H q.1 (F (q.2.re, q.2.im))
  let V : Set (ℝ × ℂ) := {q | q.1 ∈ Ioo (-Real.pi) Real.pi ∧ (q.2.re, q.2.im) ∈ U}
  have hV : IsOpen V := (isOpen_Ioo.preimage continuous_fst).inter (hU.preimage
    (f := fun q : ℝ × ℂ => (q.2.re, q.2.im)) (by fun_prop))
  have hloc : ∀ q ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G q := fun q hq =>
    HalfTwist.isLocalDiffeomorphAt_turnedStrip hsm hH hturn hU hF himm hpage hq.2
  have hρG : ∀ q ∈ V, ρ (G q) = -Complex.exp (q.1 * Complex.I) := fun q hq => by
    obtain ⟨h1, h2⟩ := hpage _ hq.2
    show ρ ((H q.1).toHomeomorph (F (q.2.re, q.2.im))) = _
    rw [hturn.2.2.2 _ _ h2, h1, Circle.coe_exp]
    ring
  have hGi : InjOn G V := by
    rintro ⟨a, z⟩ ha ⟨b, w⟩ hb h
    have h1 : a = b := by
      have h2 : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) :=
        neg_injective ((hρG _ ha).symm.trans ((congrArg ρ h).trans (hρG _ hb)))
      have h3 : Circle.exp a = Circle.exp b :=
        Circle.ext (by rw [Circle.coe_exp, Circle.coe_exp, h2])
      exact (Circle.arg_exp (x := a) ha.1.1 ha.1.2.le).symm.trans
        ((congrArg (fun c : Circle => (c : ℂ).arg) h3).trans (Circle.arg_exp hb.1.1 hb.1.2.le))
    subst h1
    have h2 := hinj ha.2 hb.2 ((H a).injective h)
    exact Prod.ext rfl (Complex.ext (Prod.ext_iff.1 h2).1 (Prod.ext_iff.1 h2).2)
  obtain ⟨Φ, hs, ht, hΦ⟩ := Manifold.exists_partialDiffeomorph_of_injOn hloc hGi hV
  have hGs : ∀ x ∈ G '' V, G (Φ.symm x) = x ∧ Φ.symm x ∈ V := fun x hx => by
    refine ⟨?_, hs.le (Φ.map_target' (ht.ge hx))⟩
    rw [← hΦ]
    exact Φ.right_inv' (ht.ge hx)
  let ι : ℝ × ℝ → ℝ × ℂ := fun p => (0, ⟨p.1, p.2⟩)
  have hι : ∀ p ∈ U, ι p ∈ V ∧ G (ι p) = F p := fun p hp =>
    ⟨⟨⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩, hp⟩, hturn.2.1 _⟩
  have hΦG : ∀ q ∈ V, Φ.symm (G q) = q := fun q hq => by
    rw [← hΦ]
    exact Φ.left_inv' (hs.ge hq)
  have key : ∀ q q', q = q' → (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q ((0 : ℝ), (1 : ℂ)) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q' ((0 : ℝ), (1 : ℂ)) := by
    rintro _ _ rfl
    rfl
  have hoff : ∀ q ∈ V, G q ∉ ⋃ i, range (L i) := fun q hq h => (hpage _ hq.2).2 <| by
    have h1 : H q.1 (G q) = G q := hturn.2.2.1 _ _ h
    rwa [← (H q.1).injective h1]
  have hGd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q := fun q hq =>
    (hloc q hq).mdifferentiableAt (by simp)
  refine ⟨G '' V, fun x => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G (Φ.symm x) ((0 : ℝ), (1 : ℂ)), ?_, ?_, ?_,
    fun x hx => ?_, fun p hp => ?_⟩
  · rw [← ht]
    exact Φ.open_target
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨ι p, (hι p hp).1, (hι p hp).2⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent ∞
        fun q : ℝ × ℂ => (⟨q, ((0 : ℝ), (1 : ℂ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℂ => ((0 : ℝ), (1 : ℂ)))).2
        contDiff_const
    have hGc : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G V := fun q hq =>
      (hloc q hq).contMDiffAt.contMDiffWithinAt
    have h2 := (hGc.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      hV.uniqueMDiffOn).comp (h1.contMDiffOn (s := V)) fun q hq => hq
    have h3 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ.symm (G '' V) :=
      Φ.contMDiffOn_invFun.mono ht.ge
    refine (h2.comp h3 fun x hx => (hGs x hx).2).congr fun x hx => ?_
    refine Bundle.TotalSpace.ext (hGs x hx).1.symm ?_
    rw [comp_apply, comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hV (hGs x hx).2]
    exact heq_of_eq rfl
  · obtain ⟨q, hq, rfl⟩ := hx
    have h1 : ρ ∘ G =ᶠ[𝓝 q] fun q => -Complex.exp (q.1 * Complex.I) :=
      eventually_of_mem (hV.mem_nhds hq) hρG
    have h2 := mfderiv_comp_apply q ((hsm (G q) (hoff q hq)).mdifferentiableAt (by simp)) (hGd q hq)
      ((0 : ℝ), (1 : ℂ))
    have h3 : HasFDerivAt (fun q : ℝ × ℂ => -Complex.exp (q.1 * Complex.I))
        (-(Complex.exp (q.1 * Complex.I) • (Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ))))) q :=
      ((((Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt).mul_const Complex.I).cexp).neg
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv, h3.fderiv] at h2
    have h4 : (0 : ℂ) = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (G q)
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q ((0 : ℝ), (1 : ℂ))) := by
      refine Eq.trans ?_ h2
      show (0 : ℂ) = -(Complex.exp (q.1 * Complex.I) • (Complex.I • ((0 : ℝ) : ℂ)))
      simp
    have h5 := key _ q (hΦG q hq)
    exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (G q)) h5).trans h4.symm
  · have h1 : HasFDerivAt ι ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) p :=
      (hasFDerivAt_const _ _).prodMk Complex.equivRealProdCLM.symm.hasFDerivAt
    have h2 := mfderiv_comp_apply p (hGd _ (hι p hp).1) h1.differentiableAt.mdifferentiableAt
      ((1 : ℝ), (0 : ℝ))
    have h3 : G ∘ ι =ᶠ[𝓝 p] F := eventually_of_mem (hU.mem_nhds hp) fun q hq => (hι q hq).2
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, h1.fderiv] at h2
    have h4 : Φ.symm (F p) = ι p := by
      rw [← (hι p hp).2]
      exact hΦG _ (hι p hp).1
    refine (key _ _ h4).trans (Eq.trans ?_ h2.symm)
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G (ι p))
      (Prod.ext rfl (Complex.equivRealProdCLM.symm_apply_apply 1).symm)

variable {o : Manifold.Orientation (𝓡 3) M}

/-- Cyclic permutations keep positive triples. -/
private theorem cycle_smul {x : M} {u v w : TangentSpace (𝓡 3) x} {c : ℝ}
    (hc : 0 < c) (h : IsPositiveTriple o x w u v) : IsPositiveTriple o x (c • u) v w := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, lt_of_lt_of_eq (mul_pos hc h) ?_⟩
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  ring

/-- A curve that is run backwards has the other side. -/
private theorem swap_smul_iff {x : M} {u v w : TangentSpace (𝓡 3) x} {c : ℝ}
    (hc : 0 < c) : IsPositiveTriple o x v (-c • u) w ↔ IsPositiveTriple o x u v w := by
  obtain ⟨b, hb⟩ := exists_positiveBasis o x
  have h : b.det ![v, -c • u, w] = c * b.det ![u, v, w] := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply]
    ring
  rw [isPositiveTriple_iff hb, isPositiveTriple_iff hb, h, mul_pos_iff_of_pos_left hc]

variable [T2Space M] [CompactSpace M] {T : Knot.Tube L} {δ : ℝ} {F : Fin d → ℝ × ℝ → M}

/-- **A field across a ring.**  A closed curve in the page of angle `π` that crosses one strip along
a line has a field tangent to the pages on its positive side, which is the given field `W` near that
line. -/
theorem IsStripBook.exists_ringField (h : IsStripBook o T ρ δ F) {K : Knot.Link (𝓡 3) M 1}
    (hK : range (K 0) ⊆ openPage L ρ) {i : Fin d} {s₀ : ℝ} (hs : s₀ ∈ Ioo (0 : ℝ) 1)
    (hstrip : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), K 0 β = F i (s₀, 2 * β))
    {τ : (x : M) → TangentSpace (𝓡 3) x}
    (hτ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, τ x⟩ : TangentBundle (𝓡 3) M))
    (hτρ : ∀ x ∉ ⋃ i, range (L i), (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (τ x)) = Complex.I * ρ x)
    {O₀ : Set M} (hO₀ : IsOpen O₀) {W : (x : M) → TangentSpace (𝓡 3) x}
    (hFO : F i '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ⊆ O₀)
    (hW : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) O₀)
    (hWρ : ∀ x ∈ O₀, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (W x)) = 0)
    (hWF : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
      W (F i p) = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) p ((1 : ℝ), (0 : ℝ))) :
    ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x ∉ ⋃ i, range (L i), (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (v x)) = 0) ∧
      (∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ᶠ x in 𝓝 (K 0 β), v x = W x) ∧
      ∀ β, IsPositiveTriple o (K 0 β) (arcVelocity (K 0) β) (τ (K 0 β)) (v (K 0 β)) := by
  have hsm := h.isOpenBook.1
  have hS := h.isStripSystem
  have hKs := K.contMDiff 0
  have hKc : Continuous (K 0) := hKs.continuous
  let B : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-1) 1
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), (s₀, 2 * β) ∈ B := fun β hβ =>
    ⟨hs, by linarith [hβ.1], by linarith [hβ.2]⟩
  -- the field of the strip is on the right side of the curve
  let R : (x : M) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Prop := fun x u w =>
    IsPositiveTriple o x u (τ x) w
  have hR : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), R (K 0 β) (arcVelocity (K 0) β) (W (K 0 β)) := by
    intro β hβ
    have hp := hB β hβ
    have hg : HasDerivAt (fun r : ℝ => (s₀, 2 * r)) ((0 : ℝ), (2 : ℝ)) β :=
      (hasDerivAt_const β s₀).prodMk (by simpa using (hasDerivAt_id β).const_mul (2 : ℝ))
    have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) (s₀, 2 * β) :=
      ((hS.contMDiffOn i).contMDiffAt (hBo.mem_nhds hp)).mdifferentiableAt (by simp)
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) (s₀, 2 * β)
    have hv : arcVelocity (K 0) β = (2 : ℝ) • D (0, 1) := by
      have h2 := mfderiv_comp_apply β hFd hg.differentiableAt.mdifferentiableAt (1 : ℝ)
      rw [mfderiv_eq_fderiv] at h2
      have h3 := (uniqueDiffOn_Icc (by norm_num : (-1 / 4 : ℝ) < 1 / 4) β hβ).uniqueMDiffWithinAt
      have h4 := mfderivWithin_eq_mfderiv h3 (hKs.mdifferentiable (by simp) β)
      have h5 := mfderivWithin_eq_mfderiv h3 (hFd.comp β hg.differentiableAt.mdifferentiableAt)
      have h6 := h4.symm.trans ((mfderivWithin_congr hstrip (hstrip β hβ)).trans h5)
      refine (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h6).trans
        (h2.trans ((congrArg D hg.deriv).trans ?_))
      rw [← map_smul]
      simp
    have key : ∀ x, x = F i (s₀, 2 * β) → R x ((2 : ℝ) • D (0, 1)) (W x) := by
      rintro _ rfl
      rw [hWF _ hp]
      refine cycle_smul two_pos (h.isPositiveTriple i hp ?_)
      rw [hτρ _ (hS.mem_page i _ ⟨hp.1, Ioo_subset_Icc_self hp.2⟩).2,
        (hS.mem_page i _ ⟨hp.1, Ioo_subset_Icc_self hp.2⟩).1]
      simp
    rw [hv]
    exact key _ (hstrip β hβ)
  -- the times near which it stays there
  let S : Set ℝ := {β | ∀ᶠ r in 𝓝 β, R (K 0 r) (arcVelocity (K 0) r) (W (K 0 r))}
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hKO : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), K 0 β ∈ O₀ := fun β hβ => by
    rw [hstrip β hβ]
    exact hFO (mem_image_of_mem _ (hB β hβ))
  have hIS : Icc (-1 / 4 : ℝ) (1 / 4) ⊆ S := fun β hβ =>
    IsPositiveTriple.eventually (continuousAt_arcVelocity isOpen_univ hKs.contMDiffOn (mem_univ β))
      (hτ.continuous.continuousAt.comp hKc.continuousAt)
      ((hW.continuousOn.continuousAt (hO₀.mem_nhds (hKO β hβ))).comp hKc.continuousAt) (hR β hβ)
  have hvel : Periodic (arcVelocity (K 0)) (2 * Real.pi) := fun β => by
    have h1 : HasDerivAt (fun r : ℝ => r + 2 * Real.pi) 1 β := (hasDerivAt_id β).add_const _
    have h2 := mfderiv_comp_apply β (hKs.mdifferentiable (by simp) (β + 2 * Real.pi))
      h1.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [show K 0 ∘ (fun r => r + 2 * Real.pi) = K 0 from funext (K.periodic 0),
      mfderiv_eq_fderiv] at h2
    exact (h2.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (β + 2 * Real.pi)) h1.deriv)).symm
  have hper : ∀ w : (x : M) → TangentSpace (𝓡 3) x,
      Periodic (fun β => R (K 0 β) (arcVelocity (K 0) β) (w (K 0 β))) (2 * Real.pi) := fun w β => by
    show R (K 0 (β + 2 * Real.pi)) (arcVelocity (K 0) (β + 2 * Real.pi))
      (w (K 0 (β + 2 * Real.pi))) = R (K 0 β) (arcVelocity (K 0) β) (w (K 0 β))
    rw [hvel β, K.periodic 0 β]
  let C : Set M := K 0 '' (Icc (1 / 8) (2 * Real.pi - 1 / 8) \
    (S ∪ (fun β => β - 2 * Real.pi) ⁻¹' S))
  have hC : IsCompact C := (isCompact_Icc.diff (hSo.union (hSo.preimage (by fun_prop)))).image hKc
  have hKC : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), K 0 β ∉ C := by
    rintro β hβ ⟨γ, ⟨hγ, hγS⟩, he⟩
    obtain ⟨-, k, hk⟩ := K.injective he
    have hk1 : (-1 : ℝ) < k := by
      by_contra! h
      nlinarith [hγ.1, hβ.2, Real.pi_gt_three]
    have hk2 : (k : ℝ) < 2 := by
      by_contra! h
      nlinarith [hγ.2, hβ.1, Real.pi_gt_three]
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have h1 : -1 < k := by exact_mod_cast hk1
      have h2 : k < 2 := by exact_mod_cast hk2
      omega
    · refine hγS (Or.inl (hIS ?_))
      rwa [show γ = β by simpa [sub_eq_zero] using hk]
    · refine hγS (Or.inr (hIS ?_))
      have h1 : γ - 2 * Real.pi = β := by
        rw [Int.cast_one, one_mul] at hk
        exact le_antisymm (sub_le_comm.1 hk.le) (le_sub_comm.1 hk.ge)
      show γ - 2 * Real.pi ∈ _
      rwa [h1]
  have hO : IsOpen (O₀ ∩ Cᶜ) := hO₀.inter hC.isClosed.isOpen_compl
  obtain ⟨A, hA, hKA, hAO⟩ := exists_compact_between
    ((isCompact_Icc (a := (-1 / 4 : ℝ)) (b := 1 / 4)).image hKc) hO (by
      rintro _ ⟨β, hβ, rfl⟩
      exact ⟨hKO β hβ, hKC β hβ⟩)
  -- the rest of the curve is an arc
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * Real.pi - 1 / 4 := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith [Real.pi_gt_three]
  let g : ℝ → ℝ := fun t => -1 / 8 - a * t
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (K 0 ∘ g) := hKs.comp hg.contMDiff
  have hcv : ∀ t, arcVelocity (K 0 ∘ g) t = -a • arcVelocity (K 0) (g t) := fun t => by
    have h1 : HasDerivAt g (-a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_sub (-1 / 8)
    have h2 := mfderiv_comp_apply t (hKs.mdifferentiable (by simp) (g t))
      h1.differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h2
    let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) (g t)
    refine h2.trans ((congrArg D h1.deriv).trans ?_)
    exact (congrArg D (by simp)).trans (D.map_smul (-a) 1)
  have hpage : ∀ β, ρ (K 0 β) = -1 ∧ K 0 β ∉ ⋃ i, range (L i) := fun β => hK ⟨β, rfl⟩
  have hswap : ∀ (w : (x : M) → TangentSpace (𝓡 3) x) t,
      IsPositiveTriple o ((K 0 ∘ g) t) (τ ((K 0 ∘ g) t)) (arcVelocity (K 0 ∘ g) t)
        (w ((K 0 ∘ g) t)) ↔ R (K 0 (g t)) (arcVelocity (K 0) (g t)) (w (K 0 (g t))) := fun w t => by
    rw [hcv t]
    exact swap_smul_iff ha0
  have hend : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), ∀ {x}, x = K 0 β → x ∈ O₀ ∩ Cᶜ := fun β hβ x hx =>
    hx ▸ ⟨hKO β hβ, hKC β hβ⟩
  obtain ⟨v, hv, hvρ, hvA, hvc⟩ := exists_arcField (o := o) (W := W) (c := K 0 ∘ g)
    L.isClosed_carrier (fun x hx => ⟨(hsm x hx).1, (hsm x hx).2.1⟩) hτ hτρ
    hcs.continuous.continuousOn hcs.contMDiffOn (fun t _ => by
      rw [hcv t]
      refine smul_ne_zero (neg_ne_zero.2 ha0.ne') fun h => K.mfderiv_ne_zero 0 (g t) ?_
      exact ContinuousLinearMap.ext_ring h) (fun t ht r hr he => by
      obtain ⟨-, k, hk⟩ := K.injective he
      have h1 : a * (r - t) = k * (2 * Real.pi) := by
        rw [← hk]
        ring
      have hk1 : (-1 : ℝ) < k := by
        by_contra! h
        nlinarith [ht.2, hr.1, Real.pi_gt_three]
      have hk2 : (k : ℝ) < 1 := by
        by_contra! h
        nlinarith [ht.1, hr.2, Real.pi_gt_three]
      obtain rfl : k = 0 := by
        have h1 : -1 < k := by exact_mod_cast hk1
        have h2 : k < 1 := by exact_mod_cast hk2
        omega
      rw [Int.cast_zero, zero_mul, mul_eq_zero, sub_eq_zero] at h1
      exact (h1.resolve_left ha0.ne').symm)
    (fun t _ => hpage _) hO hA.isClosed hAO (hend (-1 / 8) ⟨by norm_num, by norm_num⟩ (by simp [g]))
    (hend (1 / 8) ⟨by norm_num, by norm_num⟩ (by
      refine (K.periodic 0 (g 1)).symm.trans (congrArg (K 0) ?_)
      simp only [g, ha]
      ring)) (hW.mono inter_subset_left)
    (fun x hx _ => hWρ x hx.1) (fun t ht hx => by
      rw [hswap W t]
      by_contra hn
      refine hx.2 ⟨g t + 2 * Real.pi, ⟨⟨?_, ?_⟩, fun hS => hn ?_⟩, K.periodic 0 _⟩
      · show 1 / 8 ≤ -1 / 8 - a * t + 2 * Real.pi
        nlinarith [ht.2]
      · show -1 / 8 - a * t + 2 * Real.pi ≤ 2 * Real.pi - 1 / 8
        nlinarith [ht.1]
      · rcases hS with h1 | h1
        · exact (hper W (g t)).mp h1.self_of_nhds
        · have h2 : g t + 2 * Real.pi - 2 * Real.pi ∈ S := h1
          rw [add_sub_cancel_right] at h2
          exact h2.self_of_nhds)
  refine ⟨v, hv, hvρ, fun β hβ => ?_, fun β => ?_⟩
  · filter_upwards [mem_interior_iff_mem_nhds.1 (hKA ⟨β, hβ, rfl⟩)] with x hx using hvA x hx
  · obtain ⟨m, hm, -⟩ := existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos β (-1 / 8 - 2 * Real.pi)
    refine ((hper v).sub_zsmul_eq m).mp ?_
    set γ := β - m • (2 * Real.pi)
    by_cases hγ : γ ≤ 1 / 8 - 2 * Real.pi
    · have h1 : γ + 2 * Real.pi ∈ Icc (-1 / 4 : ℝ) (1 / 4) :=
        ⟨sub_le_iff_le_add.1 ((sub_le_sub (by norm_num) le_rfl).trans hm.1), le_sub_iff_add_le.1
            (hγ.trans (sub_le_sub (by norm_num) le_rfl))⟩
      refine (hper v γ).mp ?_
      show R _ _ (v (K 0 (γ + 2 * Real.pi)))
      rw [hvA _ (interior_subset (hKA ⟨_, h1, rfl⟩))]
      exact hR _ h1
    · have h1 : g ((-1 / 8 - γ) / a) = γ := by
        simp only [g]
        field_simp
        exact sub_sub_cancel _ _
      have h2 := (hswap v ((-1 / 8 - γ) / a)).1 (hvc _ ⟨div_pos
          (sub_pos.2 (hm.2.trans_le (le_sub_iff_add_le.1 le_rfl))) ha0, by
        rw [div_lt_one ha0]
        linarith⟩)
      rwa [h1] at h2

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The velocity of the image of a curve. -/
private theorem arcVelocity_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M}
    {c : ℝ → E} {w q : E} {r : ℝ} (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f q)
    (hc : HasDerivAt c w r) (hq : c r = q) :
    arcVelocity (f ∘ c) r = mfderiv 𝓘(ℝ, E) (𝓡 3) f q w := by
  subst hq
  have h := mfderiv_comp_apply r hf hc.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv] at h
  exact h.trans (congrArg (mfderiv 𝓘(ℝ, E) (𝓡 3) f (c r)) hc.deriv)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The velocity of an integral curve. -/
private theorem arcVelocity_eq {c : ℝ → M} {v : (x : M) → TangentSpace (𝓡 3) x}
    (hc : IsMIntegralCurve c v) (r : ℝ) : arcVelocity c r = v (c r) :=
  (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) (hc r).mfderiv).trans
    (one_smul ℝ (show EuclideanSpace ℝ (Fin 3) from v (c r)))

/-- **Tubes about curves in a page.**  Let a closed curve in the page of angle `π` cross one strip
along a line and miss the middle halves of the others. If it bounds a disc off itself when it is
pushed forward, it has a tube with the coordinates of the strip near that line. -/
theorem IsStripBook.exists_isPageRing_of_curve (h : IsStripBook o T ρ δ F)
    {K : Knot.Link (𝓡 3) M 1} (hK : range (K 0) ⊆ openPage L ρ) {i : Fin d} {s₀ : ℝ}
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) (hstrip : ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4), K 0 β = F i (s₀, 2 * β))
    (hmem : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2), ∀ β, F j p = K 0 β →
      j = i ∧ p.1 = s₀)
    {N : (x : M) → TangentSpace (𝓡 3) x}
    (hN : ∀ x ∈ range (K 0),
      0 < (conj (ρ x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (N x))).im)
    (hNK : IsNullField K N) :
    ∃ Λ, IsPageRing o L ρ F i s₀ Λ ∧ ∀ β, Λ (β, 0) = K 0 β := by
  have hsm := h.isOpenBook.1
  have hS := h.isStripSystem
  have hKs := K.contMDiff 0
  obtain ⟨τ, hτ, hτT, hτρ⟩ := exists_turningField hsm h.apply_tube
  obtain ⟨H, hHs, -, hH, -, hHτ⟩ := exists_turningFlow hτ hτT
    (fun x hx => (hsm x hx).1.mdifferentiableAt (by simp)) hτρ
  have hBo : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨O₀, W, hO₀, hFO, hW, hWρ, hWF⟩ := exists_stripDirection (fun x hx => (hsm x hx).1) hHs hH
    hBo (hS.contMDiffOn i) (hS.mfderiv_injective i)
    (fun p hp => hS.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)
    ((hS.injOn i).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨v, hv, hvρ, hvW, hpos⟩ := h.exists_ringField hK hs hstrip hτ hτρ hO₀ hFO hW hWρ hWF
  obtain ⟨Θ, hΘ, hΘ0, hΘv, -, -, -, huniq⟩ := Manifold.exists_contMDiff_flow hv isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hpage : ∀ β, ρ (K 0 β) = -1 ∧ K 0 β ∉ ⋃ i, range (L i) := fun β => hK ⟨β, rfl⟩
  let Λ : ℝ × ℂ → M := fun q => H q.2.re (Θ q.2.im (K 0 q.1))
  have hΛs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Λ := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun q : ℝ × ℂ => Θ q.2.im (K 0 q.1) :=
      hΘ.comp ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.contMDiff.prodMk
        (hKs.comp (ContinuousLinearMap.fst ℝ ℝ ℂ).contDiff.contMDiff))
    exact hHs.comp ((Complex.reCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).contDiff.contMDiff.prodMk h1)
  have hΛ0 : ∀ β, Λ (β, 0) = K 0 β := fun β => (hH.2.1 _).trans (hΘ0 _)
  have hΛp : ∀ β z, Λ (β + 2 * Real.pi, z) = Λ (β, z) := fun β z => by
    show H z.re (Θ z.im (K 0 (β + 2 * Real.pi))) = H z.re (Θ z.im (K 0 β))
    rw [K.periodic 0 β]
  have hd1 : ∀ β, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0) ((1, 0) : ℝ × ℂ) :
      EuclideanSpace ℝ (Fin 3)) = arcVelocity (K 0) β := fun β =>
    (arcVelocity_comp (c := fun r => (r, 0)) (hΛs.mdifferentiable (by simp) _)
      ((hasDerivAt_id β).prodMk (hasDerivAt_const β 0)) rfl).symm.trans
        (congrArg (fun f => arcVelocity f β) (funext hΛ0))
  have hturn : ∀ β, (fun r : ℝ => Λ (β, (r : ℂ))) = fun r => H r (K 0 β) := fun β =>
    funext fun r => by
      show H (r : ℂ).re (Θ (r : ℂ).im (K 0 β)) = _
      rw [Complex.ofReal_re, Complex.ofReal_im, hΘ0]
  have hturn' : ∀ β, arcVelocity (fun r => H r (K 0 β)) 0 = τ (K 0 β) := fun β =>
    (arcVelocity_eq (hHτ (K 0 β)) 0).trans
      (congrArg (fun x => (show EuclideanSpace ℝ (Fin 3) from τ x)) (hH.2.1 _))
  have hd2 : ∀ β, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0) ((0, 1) : ℝ × ℂ) :
      EuclideanSpace ℝ (Fin 3)) = τ (K 0 β) := fun β =>
    (arcVelocity_comp (c := fun r : ℝ => (β, (r : ℂ))) (r := 0) (hΛs.mdifferentiable (by simp) _)
      ((hasDerivAt_const 0 β).prodMk (Complex.ofRealCLM.hasDerivAt (x := 0)))
      (by simp)).symm.trans ((congrArg (fun f => arcVelocity f 0) (hturn β)).trans (hturn' β))
  have hd3 : ∀ β, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Λ (β, 0) ((0, Complex.I) : ℝ × ℂ) :
      EuclideanSpace ℝ (Fin 3)) = v (K 0 β) := fun β => by
    have h1 : Λ ∘ (fun r : ℝ => (β, (r : ℂ) * Complex.I)) = fun r => Θ r (K 0 β) :=
      funext fun r => by
        show H ((r : ℂ) * Complex.I).re (Θ ((r : ℂ) * Complex.I).im (K 0 β)) = _
        rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero,
          mul_one]
        exact hH.2.1 _
    refine (arcVelocity_comp (c := fun r : ℝ => (β, (r : ℂ) * Complex.I)) (r := 0)
      (hΛs.mdifferentiable (by simp) _) ((hasDerivAt_const 0 β).prodMk (by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I))
        (by simp)).symm.trans ?_
    rw [h1, arcVelocity_eq (hΘv (K 0 β))]
    exact congrArg (fun x => (show EuclideanSpace ℝ (Fin 3) from v x)) (hΘ0 _)
  refine ⟨Λ, ⟨⟨hΛs, hΛp, fun β β' he => ?_, fun β => ?_, ?_⟩, fun β => ?_, ?_, ?_,
    fun j p hp β he => hmem j p hp β (he.trans (hΛ0 β))⟩, hΛ0⟩
  · rw [hΛ0, hΛ0] at he
    exact (K.injective he).2
  · rw [hd1, hd2, hd3]
    have key : ∀ x, x = K 0 β → IsPositiveTriple o x (arcVelocity (K 0) β) (τ (K 0 β))
        (v (K 0 β)) := by
      rintro _ rfl
      exact hpos β
    exact key _ (hΛ0 β)
  · obtain ⟨A, hA, hpA, hA0, hAN, hA'⟩ := hNK
    have hBs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => Λ (p.1, (p.2 : ℂ)) :=
      hΛs.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))).contDiff.contMDiff
    refine hA'.of_sameSide (t := arcVelocity (K 0)) (v := fun u => N (K 0 u))
      (w := fun u => τ (K 0 u)) hA hBs hpA (fun u s => hΛp u s)
      (fun u => (congrArg (fun z : ℂ => Λ (u, z)) Complex.ofReal_zero).trans
        ((hΛ0 u).trans (hA0 u).symm)) (fun u u' he => (K.injective ((hA0 u).symm.trans
          (he.trans (hA0 u')))).2) (fun u => ?_) (fun u h => ?_) hAN (fun u => ?_)
      fun u a ha b he => ?_
    · refine (arcVelocity_comp (c := fun r : ℝ => (r, (0 : ℝ))) (hA.mdifferentiable (by simp) _)
        ((hasDerivAt_id u).prodMk (hasDerivAt_const u 0)) rfl).symm.trans ?_
      exact congrArg (fun f => arcVelocity f u) (funext hA0)
    · exact K.mfderiv_ne_zero 0 u (ContinuousLinearMap.ext_ring h)
    · exact (arcVelocity_comp (c := fun r : ℝ => (u, r)) (hBs.mdifferentiable (by simp) _)
        ((hasDerivAt_const 0 u).prodMk (hasDerivAt_id 0)) rfl).symm.trans
          ((congrArg (fun f => arcVelocity f 0) (hturn u)).trans (hturn' u))
    · -- the angle grows along both fields and not along the curve
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (K 0 u)
      have h1 : D (arcVelocity (K 0) u) = 0 := by
        have h2 := mfderiv_comp_apply u ((hsm _ (hpage u).2).1.mdifferentiableAt (by simp))
          (hKs.mdifferentiable (by simp) u) (1 : ℝ)
        rw [show ρ ∘ K 0 = fun _ => -1 from funext fun r => (hpage r).1, mfderiv_const] at h2
        exact h2.symm
      let y : EuclideanSpace ℝ (Fin 3) := N (K 0 u)
      let z : EuclideanSpace ℝ (Fin 3) := τ (K 0 u)
      have h2 : 0 < (conj (ρ (K 0 u)) * D y).im := hN _ ⟨u, rfl⟩
      have h3 : D z = Complex.I * ρ (K 0 u) := hτρ _ (hpage u).2
      have h4 : D ((1 - a) • y + a • z) = D (b • arcVelocity (K 0) u) := congrArg D he
      rw [map_add, map_smul, map_smul, map_smul, h1, h3, smul_zero] at h4
      have h5 := congrArg Complex.im h4
      rw [(hpage u).1] at h2 h5
      simp at h2 h5
      have h6 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha.2) h2.le
      obtain rfl : a = 0 := le_antisymm ((sub_nonneg.1 h5.ge).trans h6) ha.1
      linarith
  · rw [hΛ0]
    exact (hpage β).2
  · have hflow : ∀ᶠ y : ℝ in 𝓝 0, ∀ β, ρ (Θ y (K 0 β)) = -1 ∧ Θ y (K 0 β) ∉ ⋃ i, range (L i) := by
      have hmid : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ x ∈ range (K 0), Θ y x ∈ (⋃ i, range (L i))ᶜ :=
        ((K.periodic 0).compact_of_continuous Real.two_pi_pos.ne'
          hKs.continuous).eventually_forall_of_forall_eventually fun x hx => by
            obtain ⟨β, rfl⟩ := hx
            refine (hΘ.continuous.tendsto ((0 : ℝ), K 0 β)).eventually_mem ?_
            show _ ∈ 𝓝 (Θ 0 (K 0 β))
            rw [hΘ0]
            exact L.isClosed_carrier.isOpen_compl.mem_nhds (hpage β).2
      obtain ⟨ε, hε, hE⟩ := Metric.eventually_nhds_iff.1 hmid
      simp only [Real.dist_0_eq_abs] at hE
      filter_upwards [Metric.ball_mem_nhds 0 hε] with y hy β
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at hy
      refine ⟨?_, hE hy _ ⟨β, rfl⟩⟩
      have hd : ∀ r ∈ Ioo (-ε) ε, HasDerivAt (fun r => ρ (Θ r (K 0 β))) 0 r := fun r hr => by
        have hr' := hE (abs_lt.2 hr) _ ⟨β, rfl⟩
        have h1 := ((hsm _ hr').1.mdifferentiableAt (by simp)).hasMFDerivAt.comp r (hΘv (K 0 β) r)
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ (Θ r (K 0 β))
        let u : EuclideanSpace ℝ (Fin 3) := v (Θ r (K 0 β))
        have h2 : HasFDerivAt (fun r => ρ (Θ r (K 0 β))) (D ∘L (1 : ℝ →L[ℝ] ℝ).smulRight u) r :=
          h1.hasFDerivAt
        refine h2.hasDerivAt.congr_deriv ?_
        exact (congrArg D (one_smul ℝ u)).trans (hvρ _ hr')
      have h1 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hd r hr).deriv) (abs_lt.1 hy)
        (⟨neg_neg_of_pos hε, hε⟩ : (0 : ℝ) ∈ Ioo (-ε) ε)
      exact h1.trans ((congrArg ρ (hΘ0 _)).trans (hpage β).1)
    filter_upwards [(Complex.continuous_im.tendsto' 0 0 rfl).eventually hflow] with z hz β
    show ρ ((H z.re).toHomeomorph (Θ z.im (K 0 β))) = _
    rw [hH.2.2.2 _ _ (hz β).2, (hz β).1, Circle.coe_exp]
    ring
  · have hnear : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ β ∈ Icc (-1 / 4 : ℝ) (1 / 4),
        (s₀ + y, 2 * β) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∧
          v (F i (s₀ + y, 2 * β)) = W (F i (s₀ + y, 2 * β)) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun β hβ => ?_
      have h1 : (s₀, 2 * β) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
        ⟨hs, by linarith [hβ.1], by linarith [hβ.2]⟩
      have h2 : Tendsto (fun z : ℝ × ℝ => (s₀ + z.1, 2 * z.2)) (𝓝 (0, β)) (𝓝 (s₀, 2 * β)) :=
        (by fun_prop : Continuous fun z : ℝ × ℝ => (s₀ + z.1, 2 * z.2)).tendsto' _ _ (by simp)
      have h3 := ((hS.contMDiffOn i).contMDiffAt (hBo.mem_nhds h1)).continuousAt.tendsto
      rw [← hstrip β hβ] at h3
      exact (h2.eventually_mem (hBo.mem_nhds h1)).and ((h3.comp h2).eventually (hvW β hβ))
    obtain ⟨ε, hε, hE⟩ := Metric.eventually_nhds_iff.1 hnear
    simp only [Real.dist_0_eq_abs] at hE
    filter_upwards [Metric.ball_mem_nhds 0 hε] with y hy β hβ
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt] at hy
    have h1 := huniq (fun r => F i (s₀ + r, 2 * β)) (-ε) ε ⟨neg_neg_of_pos hε, hε⟩ (fun r hr => by
      obtain ⟨h1, h2⟩ := hE (abs_lt.2 hr) β hβ
      have h3 : HasDerivAt (fun r : ℝ => (s₀ + r, 2 * β)) ((1 : ℝ), (0 : ℝ)) r :=
        ((hasDerivAt_id r).const_add s₀).prodMk (hasDerivAt_const r _)
      have h4 := (((hS.contMDiffOn i).contMDiffAt (hBo.mem_nhds h1)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp r h3.hasFDerivAt.hasMFDerivAt
      refine (h4.hasMFDerivWithinAt (s := Ioo (-ε) ε)).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun x : ℝ => ?_
      let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) (s₀ + r, 2 * β)
      exact (D.map_smul x (1, 0)).trans
        (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => x • u) (h2.trans (hWF _ h1)).symm)) y hy
    simp only [add_zero, ← hstrip β hβ] at h1
    show H ((y : ℂ) * Complex.I).re (Θ ((y : ℂ) * Complex.I).im (K 0 β)) = _
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      h1]
    exact hH.2.1 _

end FurtherProofs.ContactClass
