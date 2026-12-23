/-
Diagrams of one manifold from homotopic systems of upper circles.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.OneSurface
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Realisation
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar

/-!
# Homotopic systems present one manifold

If a diagram of an oriented manifold realises the systems `a` and `b`, then it has, with the same
orientation sign, a diagram realising `a`, `b'` at any point off them, for every attaching system
`b'` transverse to `a` whose circles are freely homotopic to circles of `b`: on the Heegaard
surface of the diagram the new circles bound discs in the upper handlebody, and the discs of the
lower circles stay.  The sign is kept because both surfaces are oriented as the boundary of the
lower handlebody, which is read at a crossing of a circle with a dual one.

## Main results

* `FloerTheory.TorsionNonvanishing.det_mfderiv_pos_of_comp_eq`: two complex structures on one
  Heegaard surface differ by an orientation preserving diffeomorphism.
* `FloerTheory.TorsionNonvanishing.exists_diagram_over`: another upper system on the surface of a
  diagram.
* `FloerTheory.TorsionNonvanishing.exists_isRealisedBy_of_bounds`: the diagram.
* `FloerTheory.TorsionNonvanishing.exists_isRealisedBy_of_homotopic`: for homotopic circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer FloerAnalysis FloerTheory.GradingAgreement

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A map between two complex structures on one Heegaard surface over the manifold preserves
orientation where two curves cross with a sign. -/
theorem det_mfderiv_pos_of_comp_eq {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
    {g : ℕ} {H₁ H₂ : Set Y} {ι : S → Y} {ι' : T → Y}
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) (h' : IsSurfaceComplexStructure o g H₁ H₂ ι')
    {f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T} (hf : ι' ∘ f = ι) {c c' : Circle → S} {s t : Circle}
    {ε : ℤˣ} (hv : velocity c s ≠ 0) (hv' : velocity c' t ≠ 0)
    (hx : Manifold3.IsHeegaardCrossing o H₁ H₂ (ι ∘ c) (ι ∘ c') s t ε) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s) : ℂ →L[ℝ] ℂ).det := by
  have hs : c' t = c s := by
    obtain ⟨-, -, -, -, -, ψ, -, -, -, h0, h0', -⟩ := id hx
    exact (h.isEmbedding.injective (h0.symm.trans h0')).symm
  have hc : Continuous c := h.isEmbedding.continuous_iff.2 hx.2.1.continuous
  have hc' : Continuous c' := h.isEmbedding.continuous_iff.2 hx.2.2.1.continuous
  have hd : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f := f.mdifferentiable (by simp)
  have hL : ∀ (p : S) (_ : p = c s),
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s) := by
    rintro p rfl
    rfl
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s) with hLdef
  have hinj : Injective L := fun u v huv =>
    (f.mfderivToContinuousLinearEquiv (n := ∞) (by simp) (c s)).injective huv
  have e₁ : velocity (f ∘ c) s = L (velocity c s) :=
    GradingDefect.velocity_comp_of_ne_zero hd hc hv
  have e₂ : velocity (f ∘ c') t = L (velocity c' t) :=
    (GradingDefect.velocity_comp_of_ne_zero hd hc' hv').trans
      (congrArg (fun A : ℂ →L[ℝ] ℂ => A (velocity c' t)) (hL _ hs))
  have hne : ∀ {v : ℂ}, v ≠ 0 → L v ≠ 0 := fun {v} hw h0 =>
    hw (hinj (h0.trans (map_zero L).symm))
  have h1 := h.frame c c' s t ε hv hv' hx
  have h2 := h'.frame (f ∘ c) (f ∘ c') s t ε (e₁ ▸ hne hv) (e₂ ▸ hne hv')
    (by rw [← comp_assoc, ← comp_assoc, hf]; exact hx)
  rw [e₁, e₂, im_conj_map_mul, mul_left_comm] at h2
  exact pos_of_mul_pos_left h2 h1.le

variable {g : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {a b b' : Fin g → Circle → S} {z z' : S} {ε : ℝ} {D : AnalyticDiagram o}

/-- **Another upper system on the surface of a diagram.**  If the circles of `b` bound discs in the
upper handlebody and those of `a` are the lower ones, the two systems are those of a diagram with
the same handlebodies. -/
theorem exists_diagram_over (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) {a b : Fin D.genus → Circle → S}
    (hl : range (fun i => range (e ∘ a i)) = range (range ∘ D.lower)) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    (hup : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ D.upperBody ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = D.inclusion (e (b j u))) :
    ∃ (D' : AnalyticDiagram o) (f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface),
      D'.genus = D.genus ∧ D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody ∧
      (∀ x, D'.inclusion (f x) = D.inclusion x) ∧ IsOrientationPreservingOn f univ ∧
      range (fun i => range (f ∘ e ∘ a i)) = range (range ∘ D'.lower) ∧
      range (fun i => range (f ∘ e ∘ b i)) = range (range ∘ D'.upper) ∧
      f (e z) = D'.basepoint := by
  have hι := D.isDiagram.complexStructure
  have hDT : _root_.Surface.IsOfType D.Surface D.genus 0 0 := isOfType_surface D
  have := hDT.connectedSpace
  have := hDT.compactSpace
  have := hDT.t2Space
  have hS : _root_.Surface.IsOfType S D.genus 0 0 := hDT.of_homeomorph e.toHomeomorph.symm
  have := hS.connectedSpace
  have := hS.compactSpace
  -- the surface over the plane and its collar
  obtain ⟨oS, -⟩ := Diag.exists_complexPositive_orientation D.Surface
  obtain ⟨Z, _, _, _, oZ, Ψ, -⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  have : CompactSpace Z := Ψ.toHomeomorph.compactSpace
  have : T2Space Z := Ψ.toHomeomorph.t2Space
  have : ConnectedSpace Z := Ψ.toHomeomorph.surjective.connectedSpace Ψ.toHomeomorph.continuous
  have hsplit := hι.isHeegaardSplitting
  have hrange : range (D.inclusion ∘ Ψ.symm) = D.lowerBody ∩ D.upperBody := by
    rw [(show Surjective Ψ.symm from Ψ.symm.surjective).range_comp, hι.range_eq]
  have hsd : ∀ p, Injective (mfderiv (𝓡 2) (𝓡 3) (D.inclusion ∘ Ψ.symm) p) := fun p => by
    rw [mfderiv_comp p (hι.contMDiff.mdifferentiable (by simp) _)
      (Ψ.symm.contMDiff.mdifferentiable (by simp) _)]
    exact (hι.injective_mfderiv _).comp
      ((Ψ.symm.isLocalDiffeomorph p).bijective_mfderiv (by simp)).1
  obtain ⟨C, hC, hinj, hC0, h₁, h₂⟩ := MOV.exists_surfaceCollar hsplit
    (hι.contMDiff.comp Ψ.symm.contMDiff) (hι.isEmbedding.comp Ψ.symm.toHomeomorph.isEmbedding)
    hsd hrange
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar oZ o hC
  let d : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Z := e.trans Ψ
  have hlev : ∀ x, Diag.level C (d x) = D.inclusion (e x) := fun x =>
    (hC0 _).trans (congrArg D.inclusion (Ψ.symm_apply_apply (e x)))
  have hr : range (Diag.level C) = D.lowerBody ∩ D.upperBody := by
    rw [← hrange]
    exact congrArg range (funext hC0)
  have hmem : ∀ x, D.inclusion x ∈ D.lowerBody ∩ D.upperBody := fun x =>
    hι.range_eq.le (mem_range_self x)
  have hsm : ∀ {c : Fin D.genus → Circle → S}, IsAttachingFamily c z → ∀ i,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d ∘ c i) := fun hc i =>
    Surgery.isSmoothEmbedding_symm_comp d (hc.1 i)
  have hdis : ∀ {c : Fin D.genus → Circle → S}, IsAttachingFamily c z →
      Pairwise fun i k => Disjoint (range (d ∘ c i)) (range (d ∘ c k)) := fun hc i k hik => by
    simp only [range_comp]
    exact disjoint_image_of_injective d.injective (hc.2.1 hik)
  have himg : ∀ c : Fin D.genus → Circle → S,
      (⋃ i, range (d ∘ c i)) = d '' ⋃ i, range (c i) := fun c => by
    simp only [image_iUnion, range_comp]
  have hcon : ∀ {c : Fin D.genus → Circle → S}, IsAttachingFamily c z →
      IsConnected (⋃ i, range (d ∘ c i))ᶜ := fun {c} hc => by
    rw [himg, ← image_compl_eq (f := ⇑d) d.bijective]
    exact IsConnected.image ⟨⟨z, hc.2.2.2⟩, hc.2.2.1⟩ _ d.continuous.continuousOn
  have hchart : ∀ {c c' : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c' → ∀ s t, crossingSign c c' s t ≠ 0 →
      (d ∘ c) s = (d ∘ c') t → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Z,
        (d ∘ c) s ∈ φ.source ∧ φ ((d ∘ c) s) = 0 ∧
          (∀ᶠ y in 𝓝 ((d ∘ c) s), y ∈ range (d ∘ c) ↔ φ y 1 = 0) ∧
          ∀ᶠ y in 𝓝 ((d ∘ c) s), y ∈ range (d ∘ c') ↔ φ y 0 = 0 :=
    fun {c c'} hc hc' s t hst he =>
      Surgery.exists_axesChart_of_velocity d (Surgery.isSmoothEmbedding_symm_comp d hc)
        (Surgery.isSmoothEmbedding_symm_comp d hc') he (by
          rw [show d.symm ∘ d ∘ c = c from funext fun u => d.symm_apply_apply _,
            show d.symm ∘ d ∘ c' = c' from funext fun u => d.symm_apply_apply _]
          intro h0
          exact hst (by simp [crossingSign, h0]))
  -- discs: the lower ones stay, the upper ones follow the homotopies
  have hlow : ∀ i, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ D.lowerBody ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = Diag.level C (d (a i u)) := by
    intro i
    obtain ⟨k, hk⟩ := hl.subset ⟨i, rfl⟩
    obtain ⟨F, hF, hFs, -, hFu⟩ := D.isDiagram.isPointed.lower_bounds k
    refine MOV.exists_disc_of_range_eq (D.isDiagram.isPointed.lower_isEmbedding k)
      (g := fun u => Diag.level C (d (a i u))) ?_ ?_ ⟨⟨F, hF.continuous⟩, hFs, hFu⟩
    · simp only [hlev]
      exact hι.isEmbedding.continuous.comp (e.continuous.comp (ha.1 i).isEmbedding.continuous)
    · simp only [hlev]
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hk.ge (mem_range_self u)
      exact ⟨v, congrArg D.inclusion hv⟩
  have hup : ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ D.upperBody ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u →
        F w = Diag.level C (d (b j u)) := by
    simp only [hlev]
    exact hup
  have hz : d z ∉ (⋃ i, range (d ∘ a i)) ∪ ⋃ i, range (d ∘ b i) := by
    rw [himg, himg, ← image_union, Injective.mem_set_image (f := ⇑d) d.injective]
    exact fun h => h.elim ha.2.2.2 hb.2.2.2
  have hsmooth := Diag.isSmoothDiagram_one (oX := oX) (a := fun i => d ∘ a i)
    (b := fun i => d ∘ b i) hsplit hC hinj hoX h₁ h₂ hr (hsm ha) (hsm hb) (hdis ha) (hdis hb)
    (hcon ha) (hcon hb)
    (fun i => let ⟨F, h⟩ := hlow i; ⟨F, F.continuous, h⟩)
    (fun i => let ⟨F, h⟩ := hup i; ⟨F, F.continuous, h⟩)
    (fun i j s t hst => hchart (ha.1 i) (hb.1 j) s t (hab i j s t (d.injective hst)) hst) hz
  obtain ⟨D', hgen, hQ, -⟩ := hsmooth.exists_analyticDiagram_over
  obtain ⟨hcast, hbodies, hl', hu', hbase⟩ : ∃ hn : D.genus = D'.genus + 1 - 1,
      (D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody) ∧
      (∀ i, range (D'.inclusion ∘ D'.lower (Fin.cast hn i)) = range (D.inclusion ∘ e ∘ a i)) ∧
      (∀ i, range (D'.inclusion ∘ D'.upper (Fin.cast hn i)) = range (D.inclusion ∘ e ∘ b i)) ∧
      D'.inclusion D'.basepoint = D.inclusion (e z) := by
    refine hQ (fun n H H' A B w => ∃ hn : D.genus = n,
      (H = D.lowerBody ∧ H' = D.upperBody) ∧
      (∀ i, range (A (Fin.cast hn i)) = range (D.inclusion ∘ e ∘ a i)) ∧
      (∀ i, range (B (Fin.cast hn i)) = range (D.inclusion ∘ e ∘ b i)) ∧
      w = D.inclusion (e z))
      ⟨by omega, ⟨rfl, rfl⟩, fun i => congrArg range (funext fun u => hlev _),
        fun i => congrArg range (funext fun u => hlev _), hlev z⟩
  -- the two surfaces
  have hι' := D'.isDiagram.complexStructure
  have hr' : range D'.inclusion = range D.inclusion := by
    rw [hι'.range_eq, hι.range_eq, hbodies.1, hbodies.2]
  have : CompactSpace D'.Surface := (isOfType_surface D').compactSpace
  let f₀ : D.Surface ≃ₜ D'.Surface := hι.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hr'.symm).trans hι'.isEmbedding.toHomeomorph.symm)
  have hf₀ : ∀ x, D'.inclusion (f₀ x) = D.inclusion x := fun x =>
    congrArg Subtype.val (hι'.isEmbedding.toHomeomorph.apply_symm_apply _)
  let f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface :=
    { toEquiv := f₀.toEquiv
      contMDiff_toFun := (ContMDiff.iff_comp_isImmersion
        (Manifold.isImmersion_of_injective_mfderiv (by simp) hι'.contMDiff
          hι'.injective_mfderiv)).2 ⟨f₀.continuous, hι.contMDiff.congr hf₀⟩
      contMDiff_invFun := (ContMDiff.iff_comp_isImmersion
        (Manifold.isImmersion_of_injective_mfderiv (by simp) hι.contMDiff
          hι.injective_mfderiv)).2 ⟨f₀.symm.continuous, hι'.contMDiff.congr fun y => by
            show D.inclusion (f₀.symm y) = _
            rw [← hf₀, f₀.apply_symm_apply]⟩ }
  have hf : D'.inclusion ∘ f = D.inclusion := funext hf₀
  -- its sign, read at a crossing with a dual circle
  have hpos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
    obtain ⟨σ, hσ, hdet⟩ := exists_sign_det_mfderiv f
    obtain ⟨η, hη, haη⟩ := exists_dual_system hS ha
    obtain ⟨p, hp⟩ := haη.meet_once ⟨0, hg⟩
    obtain ⟨⟨s, hs⟩, t, ht⟩ := hp.ge (mem_singleton p)
    have hst := haη.transverse _ _ s t (hs.trans ht.symm)
    obtain ⟨φ, hφ, hsrc, h0, hA, hB⟩ := hchart (ha.1 _) (hη.1 _) s t hst
      (congrArg d (hs.trans ht.symm))
    obtain ⟨δ, hδ⟩ := Diag.exists_isHeegaardCrossing_of_chart o hC hinj hsplit h₁ h₂
      (hsm ha _).isEmbedding (hsm hη _).isEmbedding (congrArg d (ht.trans hs.symm)) hφ hsrc h0 hA hB
    have hcomp : ∀ c : Circle → S,
        (fun u => C ((d ∘ c) u, 0)) = D.inclusion ∘ (e ∘ c) := fun c => funext fun u => hlev _
    rw [hcomp, hcomp] at hδ
    have hvel : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c → ∀ u,
        velocity c u ≠ 0 → velocity (e ∘ c) u ≠ 0 := fun {c} hc u hu h' => by
      rw [GradingDefect.velocity_comp_of_ne_zero (e.mdifferentiable (by simp))
        hc.isEmbedding.continuous hu] at h'
      exact hu ((e.mfderivToContinuousLinearEquiv (n := ∞) (by simp) (c u)).injective
        (h'.trans (map_zero _).symm))
    have hx := det_mfderiv_pos_of_comp_eq hι (hbodies.1 ▸ hbodies.2 ▸ hgen ▸ hι') hf
      (hvel (ha.1 _) s fun h => hst (by simp [crossingSign, h]))
      (hvel (hη.1 _) t fun h => hst (by simp [crossingSign, h])) hδ
    rcases hσ with rfl | rfl
    · simpa using hdet
    · exact absurd (hdet _) (by simpa using hx.le)
  refine ⟨D', f, hgen, hbodies.1, hbodies.2, hf₀, fun x _ => hpos x, ?_, ?_,
    hι'.isEmbedding.injective ((hf₀ _).trans hbase.symm)⟩
  · have key : ∀ i, range (f ∘ e ∘ a i) = range (D'.lower (Fin.cast hcast i)) := fun i => by
      refine hι'.isEmbedding.injective.image_injective ?_
      rw [← range_comp, ← range_comp, hl']
      exact congrArg range (funext fun u => hf₀ _)
    rw [← (finCongr hcast).surjective.range_comp (range ∘ D'.lower)]
    exact congrArg range (funext key)
  · have key : ∀ i, range (f ∘ e ∘ b i) = range (D'.upper (Fin.cast hcast i)) := fun i => by
      refine hι'.isEmbedding.injective.image_injective ?_
      rw [← range_comp, ← range_comp, hu']
      exact congrArg range (funext fun u => hf₀ _)
    rw [← (finCongr hcast).surjective.range_comp (range ∘ D'.upper)]
    exact congrArg range (funext key)

/-- **Upper systems bounding discs together present one manifold.**  It is enough that in every
placing of the surface at a set in which the circles of `b` bound discs those of `b'` do too. -/
theorem exists_isRealisedBy_of_bounds (hg : 0 < g) (hD : IsRealisedBy a b z ε D)
    (ha : IsAttachingFamily a z') (hb : IsAttachingFamily b' z') (hab : IsTransversePair a b')
    (hup : ∀ ι : S → Y, Topology.IsEmbedding ι → ∀ T : Set Y, (∀ x, ι x ∈ T) →
      (∀ i, Continuous (b i) → ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ T ∧
        ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (b i u)) →
      ∀ j, ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ T ∧
        ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (b' j u)) :
    ∃ D' : AnalyticDiagram o, IsRealisedBy a b' z' ε D' := by
  obtain ⟨rfl, e, hε, hl, hu, -⟩ := hD
  have hι := D.isDiagram.complexStructure
  have hdisc : ∀ i, Continuous (b i) → ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ D.upperBody ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = D.inclusion (e (b i u)) :=
    fun i hbc => by
      obtain ⟨k, hk⟩ := hu.subset ⟨i, rfl⟩
      obtain ⟨F, hF, hFs, -, hFu⟩ := D.isDiagram.isPointed.upper_bounds k
      refine MOV.exists_disc_of_range_eq (D.isDiagram.isPointed.upper_isEmbedding k)
        (g := fun u => D.inclusion (e (b i u)))
        (hι.isEmbedding.continuous.comp (e.continuous.comp hbc)) ?_
        ⟨⟨F, hF.continuous⟩, hFs, hFu⟩
      rintro _ ⟨u, rfl⟩
      obtain ⟨v, hv⟩ := hk.ge (mem_range_self u)
      exact ⟨v, congrArg D.inclusion hv⟩
  obtain ⟨D', f, hgen, -, -, -, hpos, hl', hu', hz⟩ := exists_diagram_over D hg e hl ha hb hab
    (hup (D.inclusion ∘ e) (hι.isEmbedding.comp e.toHomeomorph.isEmbedding) _
      (fun x => (hι.range_eq.le (mem_range_self (e x))).2) hdisc)
  refine ⟨D', hgen, e.trans f, fun x => ?_, hl', hu', hz⟩
  rw [show ⇑(e.trans f) = f ∘ e from rfl,
    mfderiv_comp x (f.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) _)]
  have key : ∀ L M : ℂ →L[ℝ] ℂ, 0 < L.det → 0 < ε * M.det → 0 < ε * (L.comp M).det :=
    fun L M hL hM => by
      show 0 < ε * LinearMap.det (L.toLinearMap.comp M.toLinearMap)
      rw [LinearMap.det_comp, mul_left_comm]
      exact mul_pos hL hM
  exact key _ _ (hpos _ (mem_univ _)) (hε x)

/-- **Homotopic upper systems present one manifold.** -/
theorem exists_isRealisedBy_of_homotopic (hg : 0 < g) (hD : IsRealisedBy a b z ε D)
    (ha : IsAttachingFamily a z') (hb : IsAttachingFamily b' z') (hab : IsTransversePair a b')
    (hhom : ∀ j, ∃ i, ∃ H : ℝ × Circle → S,
      Continuous H ∧ (∀ u, H (0, u) = b i u) ∧ ∀ u, H (1, u) = b' j u) :
    ∃ D' : AnalyticDiagram o, IsRealisedBy a b' z' ε D' := by
  refine exists_isRealisedBy_of_bounds hg hD ha hb hab fun ι hι T hT hd j => ?_
  obtain ⟨i, H, hH, hH0, hH1⟩ := hhom j
  have hbi : Continuous (b i) :=
    (hH.comp (continuous_const.prodMk continuous_id)).congr hH0
  have hstart : ∃ F : C(closedBall (0 : ℂ) 1, Y), range F ⊆ T ∧
      ∀ (w : closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u → F w = ι (H (0, u)) := by
    simpa only [hH0] using hd i hbi
  obtain ⟨F, hF, hFu⟩ := MOV.exists_disc_of_homotopy (G := fun p => ι (H p))
    (hι.continuous.comp hH) (fun _ _ _ => hT _) hstart
  exact ⟨F, hF, fun w u hw => (hFu w u hw).trans (congrArg ι (hH1 u))⟩

end FloerTheory.TorsionNonvanishing

end
