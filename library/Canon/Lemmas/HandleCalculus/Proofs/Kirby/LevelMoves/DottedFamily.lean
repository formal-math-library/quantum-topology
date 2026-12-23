/-
A family of cores in the surgery on some dots changes the diagram read on a node.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ExchangeReparam
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.DottedPart
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Regroup
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Relevel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.SelectComponents
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Node.Isotopy

/-!
# Families of cores in a surgery on dots

In the surgery on some dotted circles of a diagram read on a node, let a family of cores carry
the remaining components of a model of the diagram, framed with their framing numbers, to those
of a model of a second diagram with the same dots.  An isotopy of the surgered manifold follows
the family, so surgery on all the dots gives one manifold for the two models, and in it the
framed circles of the two correspond.  So the second diagram is read on a node with the same
handles.

## Main results

* `HandleCalculus.exists_thin_family`: an isotopy follows thin tubes of a family of cores.
* `HandleCalculus.exists_reading_of_coresFamily`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Some tubes with the framed cores of the first member of a family of cores have their framed
cores carried to those of the last member by an orientation preserving diffeomorphism. -/
theorem exists_thin_family {Z : ClosedOrientedManifold 3} {m : ℕ}
    {H : ℝ → Fin m → ℝ × ℂ → Z.carrier}
    (hH : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun p : ℝ × ℝ × ℂ => H p.1 l p.2)
    (hper : ∀ u l t w, H u l (t + 2 * Real.pi, w) = H u l (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, Cerf.IsCores (H u)) :
    ∃ (φ : Z.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Z.carrier) (T : Fin m → ℝ × ℂ → Z.carrier),
      Canon.IsOrientationPreserving Z.orientation Z.orientation φ ∧ Cerf.IsTubes T ∧
        (∀ l t, coreBand T l t = coreBand (H 0) l t) ∧
        ∀ l t, tangentMap (𝓡 3) (𝓡 3) φ (coreBand T l t) = coreBand (H 1) l t := by
  obtain ⟨U, -, hU, r, hr, hreg⟩ := Cerf.exists_radius hH hper isCompact_Icc hcores
  set δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hball : ∀ w, Cerf.squeezeMix 0 δ w ∈ Metric.ball (0 : ℂ) r := fun w =>
    mem_ball_zero_iff.2 ((Cerf.norm_squeezeMix_zero_lt hδ w).trans_eq
      (mul_div_cancel₀ r two_ne_zero))
  set σ := Real.smoothTransition
  set K : ℝ → Fin m → ℝ × ℂ → Z.carrier := fun u l p =>
    H (σ u) l (p.1, Cerf.squeezeMix 0 δ p.2)
  have hK : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 l q.2 := fun l =>
    Cerf.contMDiff_mix hH Real.smoothTransition.contDiff contDiff_const contDiff_const l
  have hKt : ∀ u, Cerf.IsTubes (K u) := fun u => by
    obtain ⟨hb, hi⟩ := hreg (σ u)
      (hU ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)
    exact Cerf.isTubes_squeezeMix
      (fun l => (hH l).comp (contMDiff_const.prodMk contMDiff_id)) (hper (σ u)) hb hi le_rfl hδ.le
      (by linarith) hball
  obtain ⟨φ, hφ, hfol⟩ := exists_diffeomorph_of_tubeFamily K hK
    (fun u l w s => (hKt u).periodic l s w) (fun u l p => ((hKt u).mfderiv_bijective l p).1)
    fun u l k s s' v v' e => (hKt u).injective l k s s' v v' e
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (δ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hAi : Injective A := fun p q e => by
    simp only [A, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at e
    exact Prod.ext e.1 (smul_right_injective ℂ (inv_ne_zero hδ.ne') e.2)
  set T : Fin m → ℝ × ℂ → Z.carrier := fun l => K 0 l ∘ A
  have hT : Cerf.IsTubes T := Cerf.isTubes_comp (Ψ := fun _ => A) (hKt 0).contMDiff
    (hKt 0).periodic (S := univ) (fun l s w _ => (hKt 0).mfderiv_bijective l (s, w))
    (fun i j s t w _ w' _ => (hKt 0).injective i j s t w w') (fun _ => A.contDiff)
    (fun _ t w => by simp [A]) (fun _ => hAi)
    (fun _ p => by
      rw [A.fderiv]
      exact ⟨hAi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hAi⟩)
    fun _ _ => mem_univ _
  have hnear : ∀ (l : Fin m) (s : ℝ), ∀ᶠ p in 𝓝 (s, (0 : ℂ)),
      T l p = H 0 l p ∧ φ (T l p) = H 1 l p := fun l s => by
    filter_upwards [(continuous_snd.norm.continuousAt (x := (s, (0 : ℂ)))).eventually
      (Iic_mem_nhds (show ‖(0 : ℂ)‖ < δ by simpa using hδ))] with p hp
    have hA : ‖δ⁻¹ • p.2‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_le_iff₀ hδ, mul_one]
      exact hp
    have he : Cerf.squeezeMix 0 δ (δ⁻¹ • p.2) = p.2 := by
      rw [Cerf.squeezeMix_zero, Cerf.squeeze_of_norm_le hA, smul_inv_smul₀ hδ.ne']
    refine ⟨?_, ?_⟩
    · show H (σ 0) l (p.1, Cerf.squeezeMix 0 δ (δ⁻¹ • p.2)) = _
      rw [he, show σ 0 = 0 by simp [σ]]
    · show φ (K 0 l (p.1, δ⁻¹ • p.2)) = _
      rw [hfol l _ _ hA]
      show H (σ 1) l (p.1, Cerf.squeezeMix 0 δ (δ⁻¹ • p.2)) = _
      rw [he, show σ 1 = 1 by simp [σ]]
  refine ⟨φ, T, (Manifold.Orientation.preserves_ofOther_iff _ _ φ).1 hφ, hT, fun l t => ?_,
    fun l t => ?_⟩
  · have h : T l =ᶠ[𝓝 (2 * Real.pi * t, (0 : ℂ))] H 0 l := (hnear l _).mono fun p hp => hp.1
    exact Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (by rw [coreBand, h.mfderiv_eq]; rfl))
  · have h : (fun p => φ (T l p)) =ᶠ[𝓝 (2 * Real.pi * t, (0 : ℂ))] H 1 l :=
      (hnear l _).mono fun p hp => hp.2
    rw [tangentMap_coreBand hT φ.contMDiff]
    exact Bundle.TotalSpace.ext h.self_of_nhds (heq_of_eq (by rw [h.mfderiv_eq]; rfl))

/-- Some of the tubes, with parameters of period one, form a system of tubes with the same framed
cores. -/
private theorem exists_periodOne {Z : ClosedOrientedManifold 3} {m a : ℕ}
    {T : Fin m → ℝ × ℂ → Z.carrier} (hT : Cerf.IsTubes T) (d : Fin a ↪ Fin m) :
    ∃ θ : Fin a → ℝ × ℂ → Z.carrier, Canon.IsTubeSystem θ ∧
      (∀ j p, θ j p = T (d j) (2 * Real.pi * p.1, p.2)) ∧
      ∀ j t, (⟨θ j (t, 0), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ j) (t, 0) ((0 : ℝ), (1 : ℂ))⟩ :
        TangentBundle (𝓡 3) Z.carrier) = coreBand T (d j) t := by
  let A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hA : Bijective A := by
    refine ⟨fun p q e => ?_, fun p => ⟨(p.1 / (2 * Real.pi), p.2), ?_⟩⟩
    · simp only [A, ContinuousLinearMap.prod_apply, Prod.mk.injEq] at e
      exact Prod.ext (mul_left_cancel₀ Real.two_pi_pos.ne' e.1) e.2
    · simp only [A, ContinuousLinearMap.prod_apply]
      exact Prod.ext (mul_div_cancel₀ _ Real.two_pi_pos.ne') rfl
  have hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T (d j) ∘ A) := fun j =>
    (contMDiff_modelProd (hT.contMDiff _)).comp A.contMDiff
  refine ⟨fun j => T (d j) ∘ A, ⟨fun j p => ?_, fun j t z => ?_, fun i j p q e => ?_⟩,
    fun j p => rfl, fun j t => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall (hs j)) ?_
    have h := Cerf.bijective_mfderiv_comp_prod (hT.contMDiff (d j)) A.contDiff (p := p)
      (hT.mfderiv_bijective _ _) (by rw [A.fderiv]; exact hA)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  · show T (d j) (2 * Real.pi * (t + 1), z) = _
    rw [mul_add, mul_one, hT.periodic]
    rfl
  · obtain ⟨hij, hw, k, hk⟩ := hT.injective _ _ _ _ _ _ e
    refine ⟨d.injective hij, hw, -k, ?_⟩
    have : 2 * Real.pi * (q.1 - (p.1 + ((-k : ℤ) : ℝ))) = 0 := by
      simp at hk
      push_cast
      linarith
    have := (mul_eq_zero.1 this).resolve_left Real.two_pi_pos.ne'
    linarith
  · have h := ((contMDiff_modelProd (hT.contMDiff (d j))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (t, (0 : ℂ)) A.hasFDerivAt.hasMFDerivAt
    rw [h.mfderiv]
    have e : A (t, 0) = (2 * Real.pi * t, 0) := by simp [A]
    refine Bundle.TotalSpace.ext (congrArg (T (d j)) e) (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (d j)) (A (t, 0)) (A (0, 1)) = _
    rw [e, show A (0, 1) = ((0 : ℝ), (1 : ℂ)) by simp [A]]
    simp only [coreBand]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M']
  [IsManifold (𝓡 4) ∞ M'] {o' : Manifold.Orientation (𝓡 4) M'}
  {N : Cerf.Node M} {N' : Cerf.Node M'} {D D' : KirbyDiagram}

/-- The dots of a regrouped model. -/
private theorem dotted_iff {D : KirbyDiagram} {k n a b : ℕ}
    (q : Fin D.numComponents ≃ Fin (k + n)) (hK : ∀ i, (q i).val < k → i ∈ D.dotted)
    (E : Fin a ⊕ Fin b ≃ Fin n)
    (hl : ∀ x, q.symm (Fin.natAdd k (E (.inl x))) ∈ D.dotted)
    (hr : ∀ y, q.symm (Fin.natAdd k (E (.inr y))) ∉ D.dotted) (i : Fin D.numComponents) :
    i ∈ D.dotted ↔ (q i).val < k ∨ ∃ x, q i = Fin.natAdd k (E (.inl x)) := by
  refine ⟨fun hi => ?_, ?_⟩
  · by_contra hc
    rw [not_or, not_exists] at hc
    generalize hj : q i = j at hc
    induction j using Fin.addCases with
    | left j => exact hc.1 j.isLt
    | right l =>
      obtain ⟨x | y, rfl⟩ := E.surjective l
      · exact hc.2 x rfl
      · exact hr y (by rwa [← hj, q.symm_apply_apply])
  · rintro (h | ⟨x, h⟩)
    · exact hK i h
    · simpa [← h] using hl x

open Classical in
/-- **A family of cores in the surgery on some of the dots changes the diagram read.** -/
theorem exists_reading_of_coresFamily [T2Space M] (hN : N.IsRegular) (hD : IsReading N o D)
    (hD' : IsReading N' o' D') {K L L' : SpatialFramedLink} {hKL : K.IsApart L}
    {hKL' : K.IsApart L'} {q : Fin D.numComponents ≃ Fin (K.join L hKL).numComponents}
    {q' : Fin D'.numComponents ≃ Fin (K.join L' hKL').numComponents}
    (hm : HasModel D.link (K.join L hKL) q) (hm' : HasModel D'.link (K.join L' hKL') q')
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (hK : ∀ k, (q k).val < K.numComponents → k ∈ D.dotted)
    (hK' : ∀ k, (q' k).val < K.numComponents → k ∈ D'.dotted)
    (hdot : ∀ l, q.symm (Fin.natAdd K.numComponents l) ∈ D.dotted ↔
      q'.symm (Fin.natAdd K.numComponents (e l)) ∈ D'.dotted)
    {Z : ClosedOrientedManifold 3} {τ : Fin K.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → Z.carrier} {σ : Fin K.numComponents → ℝ × ℂ → Z.carrier}
    (hτ : K.toLink.HasTubeFramings τ K.framingNumber)
    (g : K.toLink.IsSurgeryGluing Z.orientation τ ψ σ)
    {H : ℝ → Fin L.numComponents → ℝ × ℂ → Z.carrier}
    (hH : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun p : ℝ × ℝ × ℂ => H p.1 l p.2)
    (hper : ∀ u l t w, H u l (t + 2 * Real.pi, w) = H u l (t, w))
    (hcores : ∀ u ∈ Icc (0 : ℝ) 1, Cerf.IsCores (H u))
    {V : Fin L.numComponents → ℝ → E3} {V' : Fin L'.numComponents → ℝ → E3}
    (hV : ∀ l, Canon.IsFraming (L.curve l) (V l)) (hV' : ∀ l, Canon.IsFraming (L'.curve l) (V' l))
    (hnum : ∀ l, (⟨L.toLink, V, hV⟩ : SpatialFramedLink).framingNumber l = L.framingNumber l)
    (hnum' : ∀ l, (⟨L'.toLink, V', hV'⟩ : SpatialFramedLink).framingNumber l = L'.framingNumber l)
    (h0 : ∀ l t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (⟨L.curve l t, V l t⟩ : TangentBundle (𝓡 3) E3) = coreBand (H 0) l t)
    (h1 : ∀ l t, tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      (⟨L'.curve (e l) t, V' (e l) t⟩ : TangentBundle (𝓡 3) E3) = coreBand (H 1) l t) :
    ∃ X : Cerf.Node M, X.IsRegular ∧ HaveSameHandles N X ∧ IsReading X o D' := by
  obtain ⟨φ, T, hφ, hT, hT0, hT1⟩ := exists_thin_family hH hper hcores
  -- the remaining components, the dotted ones first
  set p : Fin L.numComponents → Prop := fun l =>
    q.symm (Fin.natAdd K.numComponents l) ∈ D.dotted
  let E : Fin (Fintype.card {l // p l}) ⊕ Fin (Fintype.card {l // ¬p l}) ≃ Fin L.numComponents :=
    ((Fintype.equivFin _).symm.sumCongr (Fintype.equivFin _).symm).trans (Equiv.sumCompl p)
  have hEl : ∀ x, p (E (.inl x)) := fun x => by
    simpa [E] using ((Fintype.equivFin {l // p l}).symm x).2
  have hEr : ∀ y, ¬p (E (.inr y)) := fun y => by
    simpa [E] using ((Fintype.equivFin {l // ¬p l}).symm y).2
  set fl := Embedding.inl.trans E.toEmbedding
  set fr := Embedding.inr.trans E.toEmbedding
  set fl' := fl.trans e.toEmbedding
  set fr' := fr.trans e.toEmbedding
  set A := L.selectComponents fl
  set B := (⟨L.toLink, V, hV⟩ : SpatialFramedLink).selectComponents fr
  set A' := L'.selectComponents fl'
  set B' := (⟨L'.toLink, V', hV'⟩ : SpatialFramedLink).selectComponents fr'
  obtain ⟨hKA, hAB⟩ := exists_isApart_parts (A := A) (B := B) hKL E (fun _ => rfl) fun _ => rfl
  obtain ⟨hKA', hAB'⟩ :=
    exists_isApart_parts (A := A') (B := B') hKL' (E.trans e) (fun _ => rfl) fun _ => rfl
  obtain ⟨q₁, hm₁, hq₁⟩ := hasModel_regroup (A := A) (B := B) hm E (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun y => hnum (fr y)) hAB
  obtain ⟨q₂, hm₂, hq₂⟩ := hasModel_regroup (A := A') (B := B') hm' (E.trans e) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun y => hnum' (fr' y)) hAB'
  have hd₁ : ∀ i, i ∈ D.dotted ↔ (q₁ i).val < (K.join A hKA).numComponents := fun i =>
    (dotted_iff q hK E hEl hEr i).trans (hq₁ i).symm
  have hd₂ : ∀ i, i ∈ D'.dotted ↔ (q₂ i).val < (K.join A' hKA').numComponents := fun i =>
    (dotted_iff q' hK' (E.trans e) (fun x => (hdot _).1 (hEl x))
      (fun y h => hEr y ((hdot _).2 h)) i).trans (hq₂ i).symm
  -- one manifold is surgery on both dotted parts
  obtain ⟨θ, hθ, hθT, hθb⟩ := exists_periodOne hT fl
  obtain ⟨Y, ρ, χ, hx⟩ := hθ.exists_isSurgeryExchange Z.orientation
  have hsymm : Canon.IsOrientationPreserving Z.orientation Z.orientation φ.symm := fun y => by
    have h : Canon.PreservesOrientationAt Z.orientation Z.orientation φ (φ.symm y) := hφ _
    refine h.of_comp_left ?_ (φ.contMDiff.mdifferentiableAt (by simp))
      (φ.symm.contMDiff.mdifferentiableAt (by simp))
    exact (Canon.preservesOrientationAt_id y).congr (.of_forall φ.apply_symm_apply)
  obtain ⟨τ₁, σ₁, hτ₁, g₁⟩ := exists_gluing_join (A := A) hKA hτ g hx
    (W := fun j => V (fl j)) (hW := fun j => hV (fl j)) (fun j => hnum (fl j))
    fun j t => (h0 (fl j) t).trans ((hT0 (fl j) t).symm.trans (hθb j t).symm)
  obtain ⟨τ₂, σ₂, hτ₂, g₂⟩ := exists_gluing_join (A := A') hKA' hτ g
    (hx.precomp_diffeomorph φ.symm hsymm)
    (W := fun j => V' (fl' j)) (hW := fun j => hV' (fl' j)) (fun j => hnum' (fl' j))
    fun j t => by
      refine (h1 (fl j) t).trans ((hT1 (fl j) t).symm.trans ?_)
      rw [← hθb j t, show φ.symm.symm ∘ θ j = φ ∘ θ j from rfl,
        mfderiv_comp (t, (0 : ℂ)) (φ.contMDiff.mdifferentiableAt (by simp))
          ((hθ.isLocalDiffeomorph j (t, 0)).mdifferentiableAt (by simp))]
      rfl
  obtain ⟨j', eN, hj', hrel⟩ := hD.exists_relevel hN (KirbyDiagram.isIsotopic_refl D) hAB hm₁
    hd₁ hτ₁ g₁
  -- the framed components in that manifold
  let k : Fin N.count → Fin L.numComponents := fun i => fr (eN i)
  have hk : Injective k := fun i l h => eN.injective (fr.injective h)
  have hoff : ∀ i w, T (k i) w ∉ Canon.tubeCores θ := fun i w hm => by
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hm
    change θ j (t, 0) = _ at ht
    rw [hθT] at ht
    exact Sum.inl_ne_inr (E.injective (hT.injective _ _ _ _ _ _ ht).1)
  have hχd : ∀ i w, MDifferentiableAt (𝓡 3) (𝓡 3) χ (T (k i) w) := fun i w =>
    (hx.isLocalDiffeomorphAt _ (hoff i w)).mdifferentiableAt (by simp)
  let S : Fin N.count → ℝ × ℂ → Y.carrier := fun i w => χ (T (k i) w)
  have hS : Cerf.IsTubes S :=
    { contMDiff := fun i w => (hx.isLocalDiffeomorphAt _ (hoff _ w)).contMDiffAt.comp w
        ((hT.contMDiff _).contMDiffAt)
      periodic := fun i t w => congrArg χ (hT.periodic _ t w)
      mfderiv_bijective := fun i w => by
        rw [show S i = χ ∘ T (k i) from rfl,
          mfderiv_comp w (hχd _ w) ((hT.contMDiff _).mdifferentiableAt (by simp))]
        exact ((hx.isLocalDiffeomorphAt _ (hoff _ w)).mfderivToContinuousLinearEquiv
          (by simp)).bijective.comp (hT.mfderiv_bijective _ w)
      injective := fun i l s t w w' h => by
        obtain ⟨h1, h2, h3⟩ :=
          hT.injective _ _ s t w w' (hx.injOn (hoff _ (s, w)) (hoff _ (t, w')) h)
        exact ⟨hk h1, h2, h3⟩ }
  have hband : ∀ i t, coreBand S i t =
      tangentMap (𝓡 3) (𝓡 3) χ (coreBand T (k i) t) := fun i t => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv _ (𝓡 3) (χ ∘ T (k i)) (2 * Real.pi * t, 0) _ = _
    rw [mfderiv_comp _ (hχd _ _) ((hT.contMDiff _).mdifferentiableAt (by simp))]
    rfl
  have hoffL : ∀ l t, L.curve l t ∉ K.toLink.image := fun l t hm => by
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
    exact hKL k l s t hs
  have hsame := hrel S B.framing B.isFraming hS (fun _ => rfl) fun i t => by
    rw [hband, hT0, ← h0]
    exact tangentMap_comp_at (f := ψ ∘ toSphereThree) (g := χ)
      (⟨L.curve (k i) t, V (k i) t⟩ : TangentBundle (𝓡 3) E3)
      (by
        rw [show (ψ ∘ toSphereThree) (L.curve (k i) t) =
          T (k i) (2 * Real.pi * t, 0) from
            congrArg Bundle.TotalSpace.proj ((h0 _ t).trans (hT0 _ t).symm)]
        exact hχd _ _)
      ((isLocalDiffeomorphAt_gluing g (hoffL _ t)).mdifferentiableAt (by simp))
  have hX := hN.withTube (hj'.isTubeSystem hS)
  refine ⟨_, hX, hsame, Y, j', fun i t => coreBand S i t, K.join A' hKA', B', eN, hAB', ?_⟩
  have hzero := hD'.linkingMatrix_eq_zero hm₂ hd₂
  obtain ⟨b, hm₂'⟩ := hm₂
  refine ⟨b, q₂, hj'.of_low_eq hN hX rfl rfl, fun i t => tangentMap_coreBand hS hj'.1 i t,
    ⟨?_, τ₂, _, σ₂, hτ₂, g₂, fun i t => ?_⟩, hzero, hm₂', hd₂⟩
  · rw [disjoint_left]
    intro x hB hA
    rw [image_toFramedLink] at hB hA
    obtain ⟨y, t, rfl⟩ := mem_iUnion.1 hB
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 hA
    exact hAB' k y s t hs
  · show tangentMap (𝓡 3) (𝓡 3) ((χ ∘ φ.symm) ∘ (ψ ∘ toSphereThree))
      (⟨L'.curve (e (k i)) t, V' (e (k i)) t⟩ : TangentBundle (𝓡 3) E3) = _
    have hoff' : L'.curve (e (k i)) t ∉ K.toLink.image := fun hm => by
      obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
      exact hKL' k _ s t hs
    have hpt : (ψ ∘ toSphereThree) (L'.curve (e (k i)) t) =
        φ (T (k i) (2 * Real.pi * t, 0)) :=
      congrArg Bundle.TotalSpace.proj ((h1 _ t).trans (hT1 _ t).symm)
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (χ ∘ φ.symm) (φ (T (k i) (2 * Real.pi * t, 0))) :=
      MDifferentiableAt.comp _ (by rw [φ.symm_apply_apply]; exact hχd _ _)
        (φ.symm.contMDiff.mdifferentiableAt (by simp))
    rw [tangentMap_comp_at _ (by rw [hpt]; exact hd)
      ((isLocalDiffeomorphAt_gluing g hoff').mdifferentiableAt (by simp)), h1, ← hT1]
    refine Eq.trans ?_ (hband i t).symm
    rw [← tangentMap_comp_at (f := φ) (g := χ ∘ φ.symm) _ hd
        (φ.contMDiff.mdifferentiableAt (by simp)),
      show (χ ∘ φ.symm) ∘ φ = χ from funext fun x => congrArg χ (φ.symm_apply_apply x)]

end HandleCalculus

end
