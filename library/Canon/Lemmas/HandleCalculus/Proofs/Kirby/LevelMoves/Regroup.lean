/-
Components regrouped between surgery links and loops.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.CoreBand
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideModel
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SqueezeDerivative
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Coordinates

/-!
# Loops that join the surgery link

A model of a framed link split in two parts stays a model when some components of the second part
pass to the first.  When surgery on a framed link is followed by an exchange along tubes whose
framed cores come from framed loops of space, the result is surgery on the link and the loops
together.

## Main results

* `HandleCalculus.exists_isApart_parts`
* `HandleCalculus.hasModel_regroup`
* `HandleCalculus.exists_gluing_join`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two sets of components of the second part of a split link are apart from the first part and
from each other. -/
theorem exists_isApart_parts {K L A B : SpatialFramedLink} (h : K.IsApart L)
    (E : Fin A.numComponents ⊕ Fin B.numComponents ≃ Fin L.numComponents)
    (hA : ∀ x, A.curve x = L.curve (E (.inl x))) (hB : ∀ y, B.curve y = L.curve (E (.inr y))) :
    ∃ hKA : K.IsApart A, (K.join A hKA).IsApart B := by
  refine ⟨fun k x s t e => h k (E (.inl x)) s t (by rw [← hA]; exact e), fun i y s t e => ?_⟩
  induction i using Fin.addCases with
  | left k =>
    erw [SpatialFramedLink.join_curve_left, hB] at e
    exact h k _ s t e
  | right x =>
    erw [SpatialFramedLink.join_curve_right, hA, hB] at e
    exact Sum.inl_ne_inr (E.injective (L.eq_imp _ _ s t e).1)

variable {m : ℕ} {D : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A model in two parts stays a model when components pass from the second part to the first and
take fields with the same framing numbers. -/
theorem hasModel_regroup {K L A B : SpatialFramedLink} {h : K.IsApart L}
    {q : Fin m ≃ Fin (K.join L h).numComponents} (hm : HasModel D (K.join L h) q)
    (E : Fin A.numComponents ⊕ Fin B.numComponents ≃ Fin L.numComponents)
    (hA : ∀ x, A.curve x = L.curve (E (.inl x))) (hB : ∀ y, B.curve y = L.curve (E (.inr y)))
    (hnA : ∀ x, A.framingNumber x = L.framingNumber (E (.inl x)))
    (hnB : ∀ y, B.framingNumber y = L.framingNumber (E (.inr y)))
    {hKA : K.IsApart A} (hKAB : (K.join A hKA).IsApart B) :
    ∃ q₂, HasModel D ((K.join A hKA).join B hKAB) q₂ ∧
      ∀ i, ((q₂ i).val < K.numComponents + A.numComponents ↔ (q i).val < K.numComponents ∨
        ∃ x, q i = Fin.natAdd K.numComponents (E (.inl x))) := by
  let P : Fin (K.numComponents + L.numComponents) ≃
      Fin ((K.numComponents + A.numComponents) + B.numComponents) :=
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr E.symm).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)))
  have hl : ∀ k, P (Fin.castAdd _ k) =
      Fin.castAdd B.numComponents (Fin.castAdd A.numComponents k) := fun k => by simp [P]
  have hi : ∀ x, P (Fin.natAdd _ (E (.inl x))) = Fin.castAdd B.numComponents (Fin.natAdd _ x) :=
    fun x => by simp [P]
  have hr : ∀ y, P (Fin.natAdd _ (E (.inr y))) = Fin.natAdd _ y := fun y => by simp [P]
  set U := (K.join A hKA).join B hKAB
  have key : ∀ i : Fin (K.numComponents + L.numComponents),
      U.curve (P i) = (K.join L h).curve i ∧
        U.framingNumber (P i) = (K.join L h).framingNumber i := fun i => by
    induction i using Fin.addCases with
    | left k =>
      rw [hl]
      exact ⟨((SpatialFramedLink.join_curve_left hKAB _).trans
        (SpatialFramedLink.join_curve_left hKA k)).trans
          (SpatialFramedLink.join_curve_left h k).symm,
        ((SpatialFramedLink.framingNumber_join_left hKAB _).trans
          (SpatialFramedLink.framingNumber_join_left hKA k)).trans
            (SpatialFramedLink.framingNumber_join_left h k).symm⟩
    | right l =>
      obtain ⟨x | y, rfl⟩ := E.surjective l
      · rw [hi]
        exact ⟨(((SpatialFramedLink.join_curve_left hKAB _).trans
          (SpatialFramedLink.join_curve_right hKA x)).trans (hA x)).trans
            (SpatialFramedLink.join_curve_right h _).symm,
          (((SpatialFramedLink.framingNumber_join_left hKAB _).trans
            (SpatialFramedLink.framingNumber_join_right hKA x)).trans (hnA x)).trans
              (SpatialFramedLink.framingNumber_join_right h _).symm⟩
      · rw [hr]
        exact ⟨((SpatialFramedLink.join_curve_right hKAB y).trans (hB y)).trans
            (SpatialFramedLink.join_curve_right h _).symm,
          ((SpatialFramedLink.framingNumber_join_right hKAB y).trans (hnB y)).trans
            (SpatialFramedLink.framingNumber_join_right h _).symm⟩
  have hvia : ((K.join L h).reverseComponents fun _ => false).IsIsotopicVia U P :=
    SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
      (F := (K.join L h).reverseComponents fun _ => false) (G := U) P .refl (fun _ => .id)
      (fun i t => (congrFun (key i).1 t).symm)
      fun i => (key i).2.trans ((K.join L h).framingNumber_reverseComponents _ i).symm
  refine ⟨q.trans P, hm.isotopicVia hvia, fun i => ?_⟩
  show (P (q i)).val < _ ↔ _
  generalize q i = j
  induction j using Fin.addCases with
  | left k =>
    rw [hl]
    exact iff_of_true (Fin.castAdd A.numComponents k).isLt (.inl k.isLt)
  | right l =>
    obtain ⟨x | y, rfl⟩ := E.surjective l
    · rw [hi]
      exact iff_of_true (Fin.natAdd K.numComponents x).isLt (.inr ⟨x, rfl⟩)
    · rw [hr]
      refine iff_of_false (by simp) (not_or.2 ⟨by simp, fun ⟨x, e⟩ => ?_⟩)
      exact Sum.inr_ne_inl (E.injective (Fin.natAdd_injective _ _ e))

/-- **Surgery followed by an exchange along loops is surgery on both.**  Tubes of a surgered
manifold whose framed cores come from framed loops of space with given framing numbers, exchanged,
give surgery on the link together with the loops. -/
theorem exists_gluing_join {K A : SpatialFramedLink} (hKA : K.IsApart A)
    {Z Y : ClosedOrientedManifold 3} {τ : Fin K.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → Z.carrier} {σ : Fin K.numComponents → ℝ × ℂ → Z.carrier}
    (hτ : K.toLink.HasTubeFramings τ K.framingNumber)
    (g : K.toLink.IsSurgeryGluing Z.orientation τ ψ σ)
    {θ : Fin A.numComponents → ℝ × ℂ → Z.carrier} {ρ : Fin A.numComponents → ℝ × ℂ → Y.carrier}
    {χ : Z.carrier → Y.carrier}
    (H : Canon.IsSurgeryExchange Z.orientation Y.orientation θ ρ χ)
    {W : Fin A.numComponents → ℝ → E3} {hW : ∀ j, Canon.IsFraming (A.curve j) (W j)}
    (hnum : ∀ j, (⟨A.toLink, W, hW⟩ : SpatialFramedLink).framingNumber j = A.framingNumber j)
    (hθ : ∀ j t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (⟨A.curve j t, W j t⟩ : TangentBundle (𝓡 3) E3) =
        ⟨θ j (t, 0), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0) ((0 : ℝ), (1 : ℂ))⟩) :
    ∃ τ' σ', (K.join A hKA).toLink.HasTubeFramings τ' (K.join A hKA).framingNumber ∧
      (K.join A hKA).toLink.IsSurgeryGluing Y.orientation τ' (χ ∘ ψ) σ' := by
  have hproj : ∀ j t, ψ (toSphereThree (A.curve j t)) = θ j (t, 0) := fun j t =>
    congrArg Bundle.TotalSpace.proj (hθ j t)
  have hoffK : ∀ j t, A.curve j t ∉ K.toLink.image := fun j t hm => by
    obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
    exact hKA i j s t e
  obtain ⟨δ, δ₂, T, σT, hδ, hδ₂, hT, G, hl, hr, -, -, -⟩ :=
    g.exists_combinedGluing H fun j t => ⟨A.curve j t, hoffK j t, hproj j t⟩
  have hl' : (fun i p => T (Fin.castAdd A.numComponents i) p) =
      fun i p => τ i (p.1, Canon.squeeze δ₂ p.2) := funext₂ hl
  have hshr := hτ.shrink (δ := fun _ => δ₂) fun _ => hδ₂
  -- off the link the new tubes have the loops as cores
  have hoffT : ∀ j t, T (Fin.natAdd _ j) (t, 0) ∉ K.toLink.image := fun j t hm => by
    obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
    rw [show K.curve i s = T (Fin.castAdd _ i) (s, 0) by rw [hl, Canon.squeeze_zero, hτ.1.core]]
      at e
    have := congrArg Fin.val (hT.eq_imp _ _ _ _ e).1
    simp at this
    omega
  have hcore : ∀ j t, T (Fin.natAdd _ j) (t, 0) = A.curve j t := fun j t =>
    injOn_gluing g (hoffT j t) (hoffK j t) (by
      show ψ (toSphereThree _) = ψ (toSphereThree _)
      rw [hr, hproj, Canon.squeeze_zero])
  have hfam : (K.join A hKA).toLink.IsOpenTubeFamily T :=
    { smooth := hT.isOpenTubeFamily.smooth
      periodic := hT.periodic
      deriv_bijective := hT.isOpenTubeFamily.deriv_bijective
      eq_imp := hT.eq_imp
      core := fun i t => by
        induction i using Fin.addCases with
        | left i =>
          rw [SpatialFramedLink.join_curve_left, hl, Canon.squeeze_zero, hτ.1.core]
        | right j => rw [SpatialFramedLink.join_curve_right, hcore] }
  refine ⟨T, σT, Canon.Link.hasTubeFramings_of_hasPushOffLinking hfam fun i => ?_,
    hfam.isSurgeryGluing_of_isSurgeryExchange G⟩
  induction i using Fin.addCases with
  | left i =>
    have h := hshr.hasPushOffLinking i
    rw [SpatialFramedLink.framingNumber_join_left, SpatialFramedLink.join_curve_left]
    convert h using 1
    funext t
    show fderiv ℝ (T (Fin.castAdd A.numComponents i)) (t, 0) (0, 1) = _
    rw [show T (Fin.castAdd A.numComponents i) = fun p => τ i (p.1, Canon.squeeze δ₂ p.2) from
      funext (hl i)]
    rfl
  | right j =>
    have hv : ∀ t, fderiv ℝ (T (Fin.natAdd K.numComponents j)) (t, 0) (0, 1) = δ • W j t :=
      fun t => by
      have hoff := hoffK j t
      have hev : (ψ ∘ toSphereThree) ∘ T (Fin.natAdd _ j) =
          θ j ∘ fun p : ℝ × ℂ => (p.1, Canon.squeeze δ p.2) := funext fun p => hr j p
      have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (A.curve j t) :=
        (isLocalDiffeomorphAt_gluing g hoff).mdifferentiableAt (by simp)
      have hTd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.natAdd _ j)) (t, 0)
          (fderiv ℝ (T (Fin.natAdd _ j)) (t, 0)) :=
        (((hfam.smooth _).differentiable (by simp)) _).hasFDerivAt.hasMFDerivAt
      have hsd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, Canon.squeeze δ p.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (δ • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
        (hasFDerivAt_fst.prodMk ((Canon.hasFDerivAt_squeeze_zero hδ).comp (t, (0 : ℂ))
          hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
      have hθd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0) :=
        ((H.source_tubes.isLocalDiffeomorph j) (t, 0)).mdifferentiableAt (by simp)
      have h2 : mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (A.curve j t)
          (fderiv ℝ (T (Fin.natAdd _ j)) (t, 0) (0, 1)) =
          mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (A.curve j t) (δ • W j t) := by
        rw [← hcore j t] at hψd ⊢
        have e1 := (HasMFDerivAt.comp (t, (0 : ℂ)) hψd.hasMFDerivAt hTd).mfderiv
        have e2 := (HasMFDerivAt.comp (t, (0 : ℂ))
          (g := θ j) (f := fun p : ℝ × ℂ => (p.1, Canon.squeeze δ p.2))
          (g' := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0))
          (by rw [Canon.squeeze_zero]; exact hθd.hasMFDerivAt) hsd.hasMFDerivAt).mfderiv
        rw [hev] at e1
        have e := DFunLike.congr_fun (e1.symm.trans e2) ((0 : ℝ), (1 : ℂ))
        have k1 : (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (T (Fin.natAdd _ j) (t, 0))
            (δ • W j t : E3) : E3) =
            δ • (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (T (Fin.natAdd _ j) (t, 0)) (W j t) :
              E3) := ContinuousLinearMap.map_smul _ δ (W j t)
        have k2 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0) (δ • ((0 : ℝ), (1 : ℂ)) : ℝ × ℂ) : E3) =
            δ • (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0) ((0 : ℝ), (1 : ℂ)) : E3) :=
          ContinuousLinearMap.map_smul _ δ ((0 : ℝ), (1 : ℂ))
        refine e.trans (Eq.trans ?_ k1.symm)
        refine Eq.trans ?_ (k2.trans ?_)
        · refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0)) ?_
          show (((0 : ℝ), δ • (1 : ℂ)) : ℝ × ℂ) = δ • ((0 : ℝ), (1 : ℂ))
          simp
        refine congrArg (δ • ·) ?_
        rw [hcore j t]
        exact (eq_of_heq (Bundle.TotalSpace.mk.inj (hθ j t)).2).symm
      exact ((isLocalDiffeomorphAt_gluing g hoff).mfderivToContinuousLinearEquiv
        (by simp)).injective h2
    rw [SpatialFramedLink.framingNumber_join_right, SpatialFramedLink.join_curve_right, ← hnum j]
    convert ((⟨A.toLink, W, hW⟩ : SpatialFramedLink).hasPushOffLinking_framingNumber j).smul_pos
      hδ using 1
    exact funext hv

end HandleCalculus

end
