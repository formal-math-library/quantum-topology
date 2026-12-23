/-
Every transverse pair of attaching systems is realised by a Heegaard diagram.
-/
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FloerTheory.GradingAgreement.Realised
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.OneBasepoint
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists.Core
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.FlowDiagram
import Canon.Bridge.Proofs.Export.Invariant.CutVertexOfCircles
import Canon.Bridge.Proofs.Export.Surgery.SideExtension

/-!
# Realisations of a pair of systems exist

Two transverse systems of attaching circles on a pointed surface are the two systems of a Heegaard
diagram of some closed connected oriented three-manifold: the surface is the middle surface of a
flow with the two systems at the saddles.  Either orientation sign can be had, by changing the
orientation of the manifold and exchanging the systems twice.  The manifold is a rational
homology sphere exactly when the matrix of intersection numbers of the systems is non-singular.

See more: Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 2.

## Main results

* `FloerTheory.GradingAgreement.exists_realisation`: the realisation.
* `FloerTheory.GradingAgreement.IsAdmissiblePair.exists_realisation`: that of an admissible pair is
  a rational homology sphere.
* `FloerTheory.GradingAgreement.IsAdmissiblePair.vanishesSomewhere`: vanishing at all realisations
  of an admissible pair gives vanishing at some.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.GradingAgreement

open HeegaardFloer FloerAnalysis

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {a b : Fin g → Circle → S} {z : S}

/-- A diffeomorphism of connected Riemann surfaces has one orientation sign. -/
theorem exists_sign_det_mfderiv [ConnectedSpace S] {S' : Type} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x, 0 < σ * (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det := by
  set J : S → ℝ := fun x => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det
  have hs : ∀ x, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e y := fun _ =>
    Eventually.of_forall fun y => e.contMDiff y
  have hP : IsOpen {x | 0 < J x} :=
    isOpen_iff_mem_nhds.2 fun x hx => eventually_det_mfderiv_pos (hs x) hx
  have hN : IsOpen {x | J x < 0} :=
    isOpen_iff_mem_nhds.2 fun x hx => MOV.eventually_det_mfderiv_neg (hs x) hx
  rcases isPreconnected_univ.subset_or_subset hP hN
    (disjoint_left.2 fun x (h : 0 < J x) h' => h.asymm h')
    (fun x _ => (MOV.det_mfderiv_ne_zero e x).lt_or_gt.symm) with h | h
  · exact ⟨1, .inl rfl, fun x => by rw [one_mul]; exact h (mem_univ x)⟩
  · exact ⟨-1, .inr rfl, fun x => by rw [neg_one_mul, neg_pos]; exact h (mem_univ x)⟩

/-- Two transverse attaching systems and the point are carried by a diffeomorphism onto the two
systems and the basepoint of a diagram. -/
private theorem exists_diagram (hS : _root_.Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o)
      (hg : g = D.genus + 1 - 1) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface),
      (∀ i, range (e ∘ a i) = range (D.lower (Fin.cast hg i))) ∧
      (∀ i, range (e ∘ b i) = range (D.upper (Fin.cast hg i))) ∧ e z = D.basepoint := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  obtain ⟨T, d, hconn, -⟩ := MOV.exists_closedSurface_diffeomorph S hS
  have hT : Canon.IsSurfaceOfType g 0 T.carrier :=
    (hS.of_homeomorph d.toHomeomorph).isSurfaceOfType_other
  -- the systems on the model surface and their cut vertices
  have himg : ∀ c : Fin g → Circle → S,
      (⋃ i, range (d ∘ c i)) = d '' ⋃ i, range (c i) := fun c => by
    simp only [image_iUnion, range_comp]
  have hemb : ∀ {c : Fin g → Circle → S}, IsAttachingFamily c z → ∀ i,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ c i) := fun hc i =>
    Surgery.isSmoothEmbedding_symm_comp d (hc.1 i)
  have hdis : ∀ {c : Fin g → Circle → S}, IsAttachingFamily c z →
      Pairwise fun i k => Disjoint (range (d ∘ c i)) (range (d ∘ c k)) := fun hc i k hik => by
    simp only [range_comp]
    exact disjoint_image_of_injective d.injective (hc.2.1 hik)
  have hcon : ∀ {c : Fin g → Circle → S}, IsAttachingFamily c z →
      IsConnected (⋃ i, range (d ∘ c i))ᶜ := fun {c} hc => by
    rw [himg, ← image_compl_eq (f := ⇑d) d.bijective]
    exact IsConnected.image ⟨⟨z, hc.2.2.2⟩, hc.2.2.1⟩ _ d.continuous.continuousOn
  obtain ⟨A, hA⟩ := _root_.Surface.exists_cutVertex_of_circles hT
    (Diffeomorph.refl (𝓡 2) T.carrier ∞) (hemb ha) (hdis ha) (hcon ha)
  obtain ⟨B, hB⟩ := _root_.Surface.exists_cutVertex_of_circles hT
    (Diffeomorph.refl (𝓡 2) T.carrier ∞) (hemb hb) (hdis hb) (hcon hb)
  obtain ⟨M, N, φ, -, hNg, ⟨eA, heA⟩, ⟨eB, heB⟩⟩ := A.exists_splittingNode B
  subst hNg
  -- the collar and the sides
  let C : T.carrier × ℝ → M.carrier := fun x => N.middle.collar (φ x.1, x.2)
  have hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C :=
    (φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
      N.middle.isLocalDiffeomorph
  have hinj : Injective C := fun x y h => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (N.middle.injective h)
    exact Prod.ext (φ.injective e₁) e₂
  have h₁ : ∀ p t, C (p, t) ∈ N.middle.sideBelow 0 ↔ t ≤ 0 := fun p t =>
    N.middle.collar_mem_sideBelow_iff
  have h₂ : ∀ p t, C (p, t) ∈ N.middle.reverse.sideBelow 0 ↔ 0 ≤ t := fun p t => by
    rw [show C (p, t) = N.middle.reverse.collar (φ p, -t) by rw [N.middle.reverse_collar, neg_neg]]
    exact N.middle.reverse.collar_mem_sideBelow_iff.trans neg_nonpos
  have hr : range (Diag.level C) = N.middle.sideBelow 0 ∩ N.middle.reverse.sideBelow 0 := by
    rw [show N.middle.sideBelow 0 ∩ N.middle.reverse.sideBelow 0 =
        N.middle.collar '' (univ ×ˢ {0}) by
        simpa using N.middle.sideBelow_inter_reverse 0,
      prod_singleton, image_image, image_univ,
      show Diag.level C = (fun y => N.middle.collar (y, 0)) ∘ φ from rfl,
      (show Surjective φ from φ.surjective).range_comp]
  have hsplit : Manifold3.IsHeegaardSplitting N.genus (N.middle.sideBelow 0)
      (N.middle.reverse.sideBelow 0) := by
    refine Bridge.isHeegaardSplitting_ofOther ?_
    have h := N.middle.isHeegaardSplitting 0
    rwa [neg_zero] at h
  have : ConnectedSpace M.carrier := hsplit.connectedSpace
  have hlev : IsEmbedding (Diag.level C) := (Continuous.isClosedEmbedding
    (hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ h => congrArg Prod.fst (hinj h)).isEmbedding
  -- discs on the sides
  have hdisc : ∀ {U V : Set M.carrier} {c : Fin N.genus → Set M.carrier},
      Canon.Floer.Heegaard.BoundsDiscSystem U (U ∩ V) c → ∀ i (γ : Circle → T.carrier),
      IsEmbedding γ → range (Diag.level C ∘ γ) = c i →
      ∃ F : closedBall (0 : ℂ) 1 → M.carrier, Continuous F ∧ range F ⊆ U ∧
        ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = Diag.level C (γ u) := by
    intro U V c h i γ hγ hγr
    obtain ⟨F, hF, hFU, -, hFb⟩ :=
      Manifold3.exists_disc_of_boundsDiscSystem h i (hlev.comp hγ) hγr
    exact ⟨F, hF.continuous, hFU, hFb⟩
  have hA' : ∀ i, range (Diag.level C ∘ d ∘ a i) =
      (fun p => N.middle.collar (p, 0)) '' N.middle.comingFrom (eA i).1 := fun i => by
    rw [heA, hA, range_comp, Diffeomorph.coe_refl, image_id, image_image]
  have hB' : ∀ i, range (Diag.level C ∘ d ∘ b i) =
      (fun p => N.middle.collar (p, 0)) '' N.middle.reverse.comingFrom (eB i).1 := fun i => by
    rw [heB, hB, range_comp, Diffeomorph.coe_refl, image_id, image_image]
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar
    (Manifold.Orientation.ofOther T.orientation) (Manifold.Orientation.ofOther M.orientation) hC
  have hvel : ∀ c : Circle → S, d.symm ∘ d ∘ c = c := fun c =>
    funext fun u => d.symm_apply_apply (c u)
  have hz : d z ∉ (⋃ i, range (d ∘ a i)) ∪ ⋃ i, range (d ∘ b i) := by
    rw [himg, himg, ← image_union, Injective.mem_set_image (f := ⇑d) d.injective]
    exact fun h => h.elim ha.2.2.2 hb.2.2.2
  have hD := Diag.isSmoothDiagram_one (oX := oX) (a := fun i => d ∘ a i) (b := fun i => d ∘ b i)
    hsplit hC hinj hoX h₁ h₂ hr (hemb ha) (hemb hb) (hdis ha) (hdis hb) (hcon ha) (hcon hb)
    (fun i => hdisc (N.middle.boundsDiscSystem_sideBelow eA) i _ (hemb ha i).isEmbedding (hA' i))
    (fun i => hdisc (V := N.middle.sideBelow 0)
      (by rw [inter_comm]; exact N.middle.boundsDiscSystem_sideBelow_reverse eB) i _
      (hemb hb i).isEmbedding (hB' i))
    (fun i k s t hst => Surgery.exists_axesChart_of_velocity d (hemb ha i) (hemb hb k) hst
      (by
        rw [hvel, hvel]
        intro h0
        exact hab i k s t (d.injective hst) (by simp [crossingSign, h0])))
    hz
  obtain ⟨D, hDg, hQ, -⟩ := hD.exists_analyticDiagram_over
  -- what the diagram keeps from the smooth one
  set j : S → M.carrier := Diag.level C ∘ d with hj
  obtain ⟨hg, hlow, hup, hbase, hmid⟩ : ∃ hn : N.genus = D.genus + 1 - 1,
      (∀ i, range (D.inclusion ∘ D.lower (Fin.cast hn i)) = range (j ∘ a i)) ∧
      (∀ i, range (D.inclusion ∘ D.upper (Fin.cast hn i)) = range (j ∘ b i)) ∧
      D.inclusion D.basepoint = j z ∧ D.lowerBody ∩ D.upperBody = range j := by
    refine hQ (fun n H H' A B w => ∃ hn : N.genus = n,
      (∀ i, range (A (Fin.cast hn i)) = range (j ∘ a i)) ∧
      (∀ i, range (B (Fin.cast hn i)) = range (j ∘ b i)) ∧ w = j z ∧ H ∩ H' = range j)
      ⟨by omega, fun i => rfl, fun i => rfl, rfl, ?_⟩
    rw [hj, (show Surjective d from d.surjective).range_comp, hr]
  have hjs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ j :=
    (hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).comp d.contMDiff
  have hje : IsEmbedding j := hlev.comp d.toHomeomorph.isEmbedding
  have hji : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) j x) := fun x => by
    have hC₀ : MDifferentiableAt (𝓡 2) (𝓡 3) (Diag.level C) (d x) :=
      ((hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
    rw [hj, mfderiv_comp x hC₀ (d.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv (𝓡 2) (𝓡 3) (Diag.level C) (d x)) ?_
      ((d.isLocalDiffeomorph x).bijective_mfderiv (by simp)).1
    have hd : HasMFDerivAt (𝓡 2) (𝓡 3) (Diag.level C) (d x)
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (d x, 0)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) :=
      (hC.mdifferentiable (by simp) ((d x, 0) : T.carrier × ℝ)).hasMFDerivAt.comp (d x)
        (f := fun p => ((p, 0) : T.carrier × ℝ))
        ((hasMFDerivAt_id (I := 𝓡 2) (d x)).prodMk
          (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (0 : ℝ) (d x)))
    rw [hd.mfderiv]
    refine Injective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (d x, 0)) ?_
      fun u v h => congrArg Prod.fst h
    exact ((hC (d x, 0)).bijective_mfderiv (by simp)).1
  -- the two embeddings of the surfaces identify them
  have hS₂ := D.isDiagram.complexStructure
  let e₀ : S ≃ₜ D.Surface := hje.toHomeomorph.trans
    ((Homeomorph.setCongr (hmid.symm.trans hS₂.range_eq.symm)).trans
      hS₂.isEmbedding.toHomeomorph.symm)
  have he₀ : ∀ x, D.inclusion (e₀ x) = j x := fun x =>
    congrArg Subtype.val (hS₂.isEmbedding.toHomeomorph.apply_symm_apply _)
  let e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface :=
    { toEquiv := e₀.toEquiv
      contMDiff_toFun := (ContMDiff.iff_comp_isImmersion
        (Manifold.isImmersion_of_injective_mfderiv (by simp) hS₂.contMDiff
          hS₂.injective_mfderiv)).2 ⟨e₀.continuous, hjs.congr he₀⟩
      contMDiff_invFun := (ContMDiff.iff_comp_isImmersion
        (Manifold.isImmersion_of_injective_mfderiv (by simp) hjs hji)).2
          ⟨e₀.symm.continuous, hS₂.contMDiff.congr fun y => by
            show j (e₀.symm y) = _
            rw [← he₀, e₀.apply_symm_apply]⟩ }
  have hrange : ∀ (c : Circle → S) (c' : Circle → D.Surface),
      range (D.inclusion ∘ c') = range (j ∘ c) → range (e ∘ c) = range c' := fun c c' h => by
    refine hS₂.isEmbedding.injective.image_injective ?_
    rw [← range_comp, ← range_comp, h]
    exact congrArg range (funext fun u => he₀ (c u))
  exact ⟨M.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.Orientation.ofOther M.orientation, D, hg, e,
    fun i => hrange _ _ (hlow i), fun i => hrange _ _ (hup i),
    hS₂.isEmbedding.injective ((he₀ z).trans hbase.symm)⟩

/-- **Realisation.**  Two transverse attaching systems on a pointed closed surface are realised
with either sign by a diagram of a closed connected oriented manifold, which is a rational
homology sphere exactly when their matrix of intersection numbers is non-singular. -/
theorem exists_realisation (hS : _root_.Surface.IsOfType S g 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o),
      IsRealisedBy a b z ε D ∧
        (Manifold3.IsRationalHomologySphere (𝓡 3) Y ↔ (intersectionMatrix a b).det ≠ 0) := by
  obtain ⟨Y, _, _, _, _, _, _, o, D, hg, e, hea, heb, hez⟩ := exists_diagram hS ha hb hab
  have := hS.connectedSpace
  obtain ⟨σ, hσ, he⟩ := exists_sign_det_mfderiv e
  have hgen : D.genus = g := by omega
  have hq := isRationalHomologySphere_iff_det_ne_zero D hg e.toHomeomorph ha hb hab hea heb
  have hsur := (finCongr hg).surjective
  have hl : range (fun i => range (e ∘ a i)) = range (range ∘ D.lower) := by
    rw [← hsur.range_comp (range ∘ D.lower)]
    exact congrArg range (funext hea)
  have hu : range (fun i => range (e ∘ b i)) = range (range ∘ D.upper) := by
    rw [← hsur.range_comp (range ∘ D.upper)]
    exact congrArg range (funext heb)
  rcases eq_or_ne σ ε with rfl | hne
  · exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, o, D, ⟨hgen, e, he, hl, hu, hez⟩, hq⟩
  obtain rfl : ε = -σ := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  have hrev : IsRealisedBy b a z σ (Reversal.reversedDiagram D) := ⟨hgen, e, he, hu, hl, hez⟩
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, -o, _, hrev.conjugate, hq⟩

/-- An admissible pair is realised with either sign by a rational homology sphere. -/
theorem IsAdmissiblePair.exists_realisation (h : IsAdmissiblePair a b z)
    (hS : _root_.Surface.IsOfType S g 0 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (o : Manifold.Orientation (𝓡 3) Y) (D : AnalyticDiagram o),
      Manifold3.IsRationalHomologySphere (𝓡 3) Y ∧ IsRealisedBy a b z ε D := by
  obtain ⟨Y, _, _, _, _, _, _, o, D, hD, hq⟩ :=
    GradingAgreement.exists_realisation hS h.lower h.upper h.transverse hε
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, o, D, hq.2 h.det_ne_zero, hD⟩

/-- A family that vanishes at all realisations of an admissible pair vanishes at some. -/
theorem IsAdmissiblePair.vanishesSomewhere {f : DegreeFamily}
    (h : IsAdmissiblePair a b z) (hS : _root_.Surface.IsOfType S g 0 0) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hv : VanishesAt f a b z ε) : VanishesSomewhere f a b z ε := by
  obtain ⟨Y, _, _, _, _, _, _, o, D, hY, hD⟩ := h.exists_realisation hS hε
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, D, hY,
    hD, hv hY D hD⟩

end FloerTheory.GradingAgreement

end
