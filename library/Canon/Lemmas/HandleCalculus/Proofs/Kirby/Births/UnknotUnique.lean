/-
The uniqueness of a distant 0-framed unknot in a diagram.
-/
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.StandardPair
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideModel

/-!
# A distant unknot is added in one way

In models in space of two diagrams that add a distant `0`-framed unknot to isotopic diagrams, an
isotopy of the old components is followed by one that fixes them and carries the edge of one disc
to the edge of the other.

## Main results

* `HandleCalculus.KirbyDiagram.IsIsotopic.of_isUnknotAddition`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An ambient isotopy carrying the components of one framed link along a bijection onto those of
another with the same framing numbers is an isotopy of framed links along this bijection, once
some components are reversed. -/
theorem exists_isIsotopicVia_of_image {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (ψ : Canon.AmbientIsotopy)
    (him : ∀ k, ψ.toFun 1 '' range (F.curve k) = range (G.curve (e k)))
    (hnum : ∀ k, G.framingNumber (e k) = F.framingNumber k) :
    ∃ r : Fin F.numComponents → Bool, (F.reverseComponents r).IsIsotopicVia G e := by
  choose r g hg using fun k => Canon.exists_circleReparam ((F.stage ψ 1).smooth k)
    (G.smooth (e k)) ((F.stage ψ 1).periodic k) (G.periodic _) ((F.stage ψ 1).deriv_ne_zero k)
    (G.deriv_ne_zero _) (fun s t h => ((F.stage ψ 1).eq_imp k k s t h).2)
    (fun s t h => (G.eq_imp _ _ s t h).2)
    ((range_comp (ψ.toFun 1) (F.curve k)).trans (him k)).subset
  refine ⟨r, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := F.reverseComponents r) e ψ g
    (fun k t => ?_) fun k => (hnum k).trans (F.framingNumber_reverseComponents r k).symm⟩
  exact (congrArg (ψ.toFun 1) (apply_ite (F.curve k) (r k = true) (-t) t).symm).trans (hg k t)

/-- A diagram with a distant `0`-framed unknot in space: the old components, and a disc off them
bounded by the new one. -/
private theorem exists_spatial_addition {D D' : KirbyDiagram} (h : D.IsUnknotAddition D') :
    ∃ (U A : SpatialFramedLink) (q : Fin D'.numComponents ≃ Fin U.numComponents)
      (p : Fin D.numComponents ≃ Fin A.numComponents)
      (ec : Option (Fin D.numComponents) ≃ Fin D'.numComponents) (d : ℂ → E3),
      SpatialModel D'.link U q ∧ SpatialModel D.link A p ∧ ec none ∉ D'.dotted ∧
      (∀ k, ec (some k) ∈ D'.dotted ↔ k ∈ D.dotted) ∧ U.framingNumber (q (ec none)) = 0 ∧
      (∀ k, U.curve (q (ec (some k))) = A.curve (p k) ∧
        U.framingNumber (q (ec (some k))) = A.framingNumber (p k)) ∧
      ContDiff ℝ ∞ d ∧ (∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) ∧ InjOn d (closedBall 0 1) ∧
      range (U.curve (q (ec none))) = d '' sphere 0 1 ∧
      ∀ z, ‖z‖ ≤ 1 → d z ∉ A.toLink.image := by
  obtain ⟨a, ι, hnd, hι, hsub, hfr, hdot, hf0, hk⟩ := h
  obtain ⟨ec, hec, hec'⟩ := Kirby.exists_optionEquiv_of_range_eq hι
  obtain ⟨U, q, hU⟩ := exists_spatialModel D'.link
  obtain ⟨A, p, hA⟩ := U.exists_embedding_components (ι.trans q.toEmbedding)
  have hAm : SpatialModel D.link A p := by
    refine ⟨?_, fun k => (hfr k).symm.trans ((hU.framing (ι k)).trans (hA k).2.2.symm)⟩
    refine (Knot.Link.IsotopicB.of_eq hsub.symm).trans ((hU.isotopic.sublink ι).trans
      (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_)))
    exact congrArg Knot.stereoInv (congrFun (hA k).1 _).symm
  -- the disc follows the isotopy and then leaves the point at infinity
  obtain ⟨ψ, -, -, hψ⟩ := hU.isotopic.exists_diffeomorph_family_sphere
  obtain ⟨d₀, h1, h2, h3, h4, h5⟩ := hk
  have hs : Kirby.IsSplitUnknot (Knot.Link.ofPeriodOne U.toLink q).toSphere a := by
    refine ⟨ψ 1 ∘ d₀, (ψ 1).contMDiff.comp h1, (ψ 1).injective.comp_injOn h2, fun w hw => ?_,
      fun t => (congrArg (ψ 1) (h4 t)).trans (hψ a t), fun j hj t ⟨w, hw, hwt⟩ =>
      h5 j hj t ⟨w, hw, (ψ 1).injective (hwt.trans (hψ j t).symm)⟩⟩
    rw [mfderiv_comp w ((ψ 1).contMDiff.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))]
    exact (((ψ 1).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp (h3 w hw)
  obtain ⟨d, hd, hinj, himm, hb, hmiss⟩ := (Kirby.isSplitUnknot_toSphere_iff _ a).1 hs
  have hper : ∀ x : ℝ, (2 * Real.pi)⁻¹ * (2 * Real.pi * x) = x := fun x =>
    inv_mul_cancel_left₀ (by positivity) x
  refine ⟨U, A, q, p, ec, d, hU, hAm, hec ▸ hnd, fun k => by rw [hec']; exact hdot k, ?_,
    fun k => by rw [hec']; exact ⟨(hA k).1.symm, (hA k).2.2.symm⟩,
    contMDiff_iff_contDiff.1 hd, fun z hz => ?_, hinj, ?_, fun z hz hm => ?_⟩
  · rw [hec]
    exact (hU.framing a).symm.trans hf0
  · rw [← mfderiv_eq_fderiv]
    exact himm z (mem_closedBall_zero_iff.2 hz)
  · rw [hec]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)), ?_⟩
      exact (hb _).trans (congrArg (U.curve (q a)) (hper t))
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 (mem_sphere_zero_iff_norm.1 hz)
      exact ⟨_, (hb θ).symm⟩
  · obtain ⟨l, s, hs'⟩ := mem_iUnion.1 hm
    obtain ⟨k, rfl⟩ := p.surjective l
    have hne : ι k ≠ a := fun e => hι.subset (mem_range_self k) e
    refine hmiss (ι k) hne (2 * Real.pi * s) ⟨z, mem_closedBall_zero_iff.2 hz, ?_⟩
    rw [← hs', (hA k).1]
    exact (congrArg (U.curve (q (ι k))) (hper s)).symm

/-- **A distant `0`-framed unknot is unique**: diagrams that arise from isotopic diagrams by
adding one are isotopic. -/
theorem KirbyDiagram.IsIsotopic.of_isUnknotAddition {D D₁ D' D₂ : KirbyDiagram}
    (hi : D.IsIsotopic D₁) (h : D.IsUnknotAddition D') (h₁ : D₁.IsUnknotAddition D₂) :
    D'.IsIsotopic D₂ := by
  obtain ⟨U, A, q, p, ec, d, hU, hA, hnd, hdot, hf0, hold, hd, himm, hinj, hrim, hmiss⟩ :=
    exists_spatial_addition h
  obtain ⟨U₁, A₁, q₁, p₁, ec₁, d₁, hU₁, hA₁, hnd₁, hdot₁, hf1, hold₁, hd₁, himm₁, hinj₁, hrim₁,
    hmiss₁⟩ := exists_spatial_addition h₁
  obtain ⟨e₀, ε₀, hiso, hfr, hdd⟩ := hi
  -- the old components
  have hvia := (hA.transport (L' := D₁.link) e₀ ε₀ hiso hfr).isIsotopicVia hA₁
  set r : Fin A.numComponents → Bool := fun i => ε₀ (e₀.symm (p.symm i))
  obtain ⟨ψ, g, H, -⟩ := hvia
  have hψA : ∀ k, ψ.toFun 1 '' range (A.curve (p (e₀ k))) = range (A₁.curve (p₁ k)) := fun k => by
    have hrev : range ((A.reverseComponents r).curve (p (e₀ k))) = range (A.curve (p (e₀ k))) := by
      show range (fun t => if r (p (e₀ k)) then A.curve (p (e₀ k)) (-t) else A.curve (p (e₀ k)) t)
        = _
      cases r (p (e₀ k))
      · rfl
      · exact (Equiv.neg ℝ).surjective.range_comp (A.curve (p (e₀ k)))
    rw [← hrev, ← range_comp]
    refine (congrArg range (funext (H (p (e₀ k))))).trans
      (((g (p (e₀ k))).strictMono.orderIsoOfSurjective _ (g _).surjective).surjective.range_comp
        (A₁.curve _) |>.trans ?_)
    exact congrArg (fun l => range (A₁.curve (p₁ l))) ((e₀.trans p).symm_apply_apply k)
  -- the new circles
  have hψi : ∀ y, Injective (fderiv ℝ (ψ.toFun 1) y) := fun y => by
    refine LeftInverse.injective (g := fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 y)) fun v => ?_
    have h1 := ((ψ.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp y
      ((ψ.smooth_at 1).differentiable (by simp) y).hasFDerivAt
    rw [show ψ.invFun 1 ∘ ψ.toFun 1 = id from funext (ψ.left_inv 1)] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
  obtain ⟨φ, hφ, hφd⟩ := A₁.toLink.exists_ambientIsotopy_discs (d := fun z => ψ.toFun 1 (d z))
    ((ψ.smooth_at 1).comp hd) (fun z hz => by
      rw [fderiv_fun_comp z ((ψ.smooth_at 1).differentiable (by simp) _)
        (hd.differentiable (by simp) _)]
      exact (hψi _).comp (himm z hz))
    ((ψ.injective_at 1).comp_injOn hinj) (fun z hz hm => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      obtain ⟨k, rfl⟩ := p₁.surjective l
      rw [← hψA] at hl
      obtain ⟨y, hy, hye⟩ := hl
      exact hmiss z hz (mem_iUnion.2 ⟨_, ψ.injective_at 1 hye ▸ hy⟩))
    hd₁ himm₁ hinj₁ hmiss₁
  -- together
  let π : Fin D'.numComponents ≃ Fin D₂.numComponents :=
    ec.symm.trans ((Equiv.optionCongr e₀.symm).trans ec₁)
  have hπn : π (ec none) = ec₁ none := by simp [π]
  have hπs : ∀ k, π (ec (some (e₀ k))) = ec₁ (some k) := fun k =>
    congrArg ec₁ ((congrArg (Equiv.optionCongr e₀.symm) (ec.symm_apply_apply _)).trans
      (congrArg some (e₀.symm_apply_apply k)))
  have hQ : ∀ x, (ψ.trans φ).toFun 1 '' range (U.curve (q x)) = range (U₁.curve (q₁ (π x))) ∧
      U₁.framingNumber (q₁ (π x)) = U.framingNumber (q x) := fun x => by
    show (φ.toFun 1 ∘ ψ.toFun 1) '' _ = _ ∧ _
    obtain ⟨o, rfl⟩ := ec.surjective x
    rcases o with - | k
    · rw [hπn, hrim, hrim₁, image_comp, ← hφd, hf0, hf1]
      exact ⟨congrArg (φ.toFun 1 '' ·) (image_image _ _ _), rfl⟩
    · obtain ⟨k, rfl⟩ := e₀.surjective k
      rw [hπs, (hold _).1, (hold _).2, (hold₁ _).1, (hold₁ _).2, image_comp, hψA, ← hA.framing,
        ← hA₁.framing, hfr]
      exact ⟨(image_congr fun y hy => hφ y (mem_iUnion.2 ⟨_, hy⟩)).trans (image_id _), rfl⟩
  obtain ⟨s, hs⟩ := exists_isIsotopicVia_of_image (q.symm.trans (π.trans q₁)) (ψ.trans φ)
    (fun l => by simpa using (hQ (q.symm l)).1) fun l => by simpa using (hQ (q.symm l)).2
  have hm : HasModel D'.link U q :=
    ⟨fun _ => false, ⟨(Knot.Link.IsotopicB.of_eq
      (Knot.Link.ext fun k t => by simp)).trans hU.isotopic, hU.framing⟩⟩
  obtain ⟨b, hb, hbf⟩ := hm.isotopicVia hs
  refine ⟨π.symm, b ∘ π.symm, ?_, fun j => ?_, fun j => ?_⟩
  · refine ((Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_)).trans
      ((hb.sublink π.symm.toEmbedding).trans
        (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => ?_)))).trans hU₁.isotopic.symm
    · simp
    · show Knot.stereoInv (U₁.curve _ _) = Knot.stereoInv (U₁.curve (q₁ k) _)
      simp
  · refine ((hU₁.framing j).trans ?_).trans (hbf (π.symm j)).symm
    simp
  · obtain ⟨x, rfl⟩ := π.surjective j
    rw [π.symm_apply_apply]
    obtain ⟨o, rfl⟩ := ec.surjective x
    rcases o with - | k
    · rw [hπn]
      exact iff_of_false hnd₁ hnd
    · obtain ⟨k, rfl⟩ := e₀.surjective k
      rw [hπs, hdot₁, hdot, hdd]

end HandleCalculus

end
