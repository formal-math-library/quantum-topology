/-
The least generator of the cores on the surface of a surgery on a binding.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Proofs.TripleTransport
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.BasepointClass
import Canon.Lemmas.FloerAnalysis.Diagram.Basepoint
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleStep
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.Birth
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.BumpProduct
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.VertexCycles
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# The least generator of the cores

Let a third family on the surface of a surgery on a binding bound the same discs as the cores of a
frame, and let the class on the middles of its strips be non-zero at every vertex.  If the
triangles from the middles lead to the least generator of the cores only, then this generator has
the same structure and is a cycle that is no boundary, for generic complex structures.

## Main results

* `FurtherProofs.ContactClass.LeadsOnlyTo.transport`: triangles on a diffeomorphic surface.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.isGeneratorSpinClass_band`: the structure at the
  points of the free part of the band of the meridian.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_hasCoreClass`: the least generator.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real ENNReal Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- Upper circles of two diagrams at one side are equivalent. -/
theorem areEquivalentFamilies_of_isPlaced {M : BasedThreeManifold} {D : MultiDiagram 3}
    (hk : D.k = 1) {U : Set M.carrier} {e : D.Surface → M.carrier}
    (hU : MOV.IsSide (M := M.toClosed) U) (hUo : IsOpen U)
    (h1 : MOV.IsPlaced (M := M.toClosed) (D.pair 0 1 (by decide)) ∅ U e)
    (h2 : MOV.IsPlaced (M := M.toClosed) (D.pair 0 2 (by decide)) ∅ U e) (m : Fin D.k) :
    AreEquivalentFamilies (D.w m) (D.curve 1) (D.curve 2) := by
  let A : MOV.Stage M.toClosed := ⟨D.pair 0 1 (by decide), hk, U, hUo, e, h1⟩
  let A' : MOV.Stage M.toClosed := ⟨D.pair 0 2 (by decide), hk, U, hUo, e, h2⟩
  have h1 := MOV.isSystem_upper (D := D.pair 0 1 (by decide)) (z := ∅) hk fun _ => disjoint_empty _
  have h2 := MOV.isSystem_upper (D := D.pair 0 2 (by decide)) (z := ∅) hk fun _ => disjoint_empty _
  rw [union_empty] at h1 h2
  exact (areEquivalent_of_boundsIn (A := A) hU h1 h2
    (.inr ⟨A.boundsIn_upper, A'.boundsIn_upper⟩) m).1

/-- The structure of a generator is the same for all basepoints in one region of a diagram. -/
theorem isGeneratorSpinClass_of_region {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {H₁ H₂ : Set M}
    {a b : Fin (g + 1 - 1) → Circle → S} {w : Fin 1 → M} {ι : S → M}
    (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w ι)
    {q : Fin (g + 1 - 1) → S} (ha : SymmetricProductSpace.mk q ∈ torus (range ∘ a))
    (hb : SymmetricProductSpace.mk q ∈ torus (range ∘ b)) {R : Set S} (hR : IsPreconnected R)
    (hRa : ∀ p ∈ R, p ∉ circleSet a ∪ circleSet b) {p p' : S} (hp : p ∈ R) (hp' : p' ∈ R)
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (h : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι p) (ι ∘ q) s) :
    IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) (ι p') (ι ∘ q) s := by
  have hC := hD.complexStructure
  obtain ⟨w, hw⟩ := SpinClass.exists_isCompatibleField_of_isComplexHeegaardDiagram hD
  obtain ⟨e, he⟩ := SpinClass.exists_isLocalFrameOn o
  obtain ⟨a', ha, hax⟩ := ha
  obtain ⟨b', hb, hbx⟩ := hb
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a' q).1 hax
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff b' q).1 hbx
  refine (SpinClass.isGeneratorSpinClass_iff_of_isPreconnected he hw
    hC.isHeegaardSplitting.union_eq_univ
    (fun i => (hD.lower_isSmoothEmbedding i).contMDiff.continuous)
    (fun i => (hD.upper_isSmoothEmbedding i).contMDiff.continuous) σ τ
    (fun k => (ha (σ k)).imp fun c hc => congrArg ι (hc.trans (congrFun hσ k).symm))
    (fun k => (hb (τ k)).imp fun c hc => congrArg ι (hc.trans (congrFun hτ k).symm))
    (hR.image ι hC.isEmbedding.continuous.continuousOn)
    (fun _ ⟨q, _, hq⟩ => hC.range_eq ▸ ⟨q, hq⟩) ?_ ?_
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hp') s).1 h
  · rintro i _ ⟨q, hq, rfl⟩ ⟨c, hc⟩
    exact hRa q hq (.inl (mem_iUnion.2 ⟨i, c, hC.isEmbedding.injective hc⟩))
  · rintro i _ ⟨q, hq, rfl⟩ ⟨c, hc⟩
    exact hRa q hq (.inr (mem_iUnion.2 ⟨i, c, hC.isEmbedding.injective hc⟩))

/-- The property is carried along. -/
theorem LeadsOnlyTo.transport {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d : ℕ} {a b c : Fin d → Circle → S} {w : S}
    {G : Set (SymmetricProductSpace S d)} {v₀ : SymmetricProductSpace S d}
    (h : LeadsOnlyTo a b c w G v₀) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) :
    LeadsOnlyTo (fun i => φ ∘ a i) (fun i => φ ∘ b i) (fun i => φ ∘ c i) (φ w)
      (SymFamily.symmetricMap φ.symm ⁻¹' G) (SymFamily.symmetricMap φ v₀) := by
  intro x y v ψ hx hxt hyt hvt hw hpos
  have hfam : ∀ e : Fin d → Circle → S,
      MapsTo (SymFamily.symmetricMap φ.symm) (torus (range ∘ fun i => φ ∘ e i))
        (torus (range ∘ e)) := fun e => SymFamily.mapsTo_symmetricMap φ.symm fun k => by
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (φ.symm_apply_apply _).symm⟩
  have hφ' : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm x : ℂ →L[ℝ] ℂ).det :=
    BP.det_mfderiv_symm_pos φ hφ
  have hm := fun {p : S'} {k : ℤ} (hk : IsTriangleMultiplicity p ψ k) =>
    FloerTheory.AbsoluteGrading.isTriangleMultiplicity_mapTriangleClass (g := φ.symm) hφ'
      (hα := hfam a) (hβ := hfam b) (hγ := hfam c) hk
  have := h _ _ _ (FloerTheory.AbsoluteGrading.mapTriangleClass (SymFamily.symmetricMap φ.symm)
    (hfam a) (hfam b) (hfam c) ψ) hx ⟨hfam _ hxt.1, hfam _ hxt.2⟩
    ⟨hfam _ hyt.1, hfam _ hyt.2⟩ ⟨hfam _ hvt.1, hfam _ hvt.2⟩
    (by simpa only [φ.symm_apply_apply] using hm hw) fun q hq k hk => by
      have hq' : φ q ∉ circleSet (fun i => φ ∘ a i) ∪ circleSet (fun i => φ ∘ b i) ∪
          circleSet fun i => φ ∘ c i := fun h' => hq (by
        simpa only [HS.circleSet_diffeomorph_comp, mem_union,
          Injective.mem_set_image (f := ⇑φ) φ.injective] using h')
      simp only [mem_union, not_or, circleSet, mem_iUnion, not_exists] at hq hq'
      obtain ⟨m, hm'⟩ := exists_isTriangleMultiplicity hq'.1.1 hq'.1.2 hq'.2 ψ
      have hm'' := hm hm'
      rw [φ.symm_apply_apply] at hm''
      rw [isTriangleMultiplicity_unique (fun k => ⟨hq.1.1 k, hq.1.2 k, hq.2 k⟩) hk hm'']
      exact hpos (φ q) (by simp only [mem_union, not_or, circleSet, mem_iUnion, not_exists]
                           exact hq') m hm'
  rw [← this]
  exact (SymFamily.symmetricMap_symm_apply φ.symm v).symm

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The diagram of the lower circles and the cores. -/
theorem BookFrame.IsFrame.isComplexHeegaardDiagram_core (hF : B.IsFrame F) {w : B.Surface}
    (hw : w ∉ circleSet F.lower ∪ circleSet F.core) :
    IsComplexHeegaardDiagram (-X.orientation) (B.number + 1) 1
      (tunnelExterior (backTube B.tube) B.tunnel) (tunnelBody (backTube B.tube) B.tunnel)
      (fun i => B.inclusion ∘ F.lower i) (fun i => B.inclusion ∘ F.core i)
      (fun _ => B.inclusion w) B.inclusion := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hb : Diag.level B.collar ∘ ![B.toLevel w] = fun _ => B.inclusion w :=
    funext fun m => by rw [Subsingleton.elim m 0]; rfl
  exact hb ▸ (hT.isSmoothDiagram_core B.isCollar B.preservesOrientation_backTube B.isTunnelCharts
    B.isSmoothHandlebody (p := w) hw).isComplexHeegaardDiagram B.complexOrientation_eq B.preserves

/-- The structures of the generators of the cores are the same at all points of the free part of the
band of the meridian. -/
theorem BookFrame.IsFrame.isGeneratorSpinClass_band (hF : B.IsFrame F) {i₀ : Fin (B.number + 1)}
    {A : C(B.Surface, Circle)} (hA : IsFrameAngle F i₀ A) {c : Fin (B.number + 1) → Circle}
    (hc : IsCrossingTuple (range ∘ F.lower) F.core c) {n : ℕ} (hn : 1 < n)
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (h : IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n 1))
      (fun j => B.inclusion (F.core j (c j))) s) {x t : ℝ} (hx : x ∈ Ico (F.s₀ - 2 * π) 0)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.band F.μ (x, t)))
      (fun j => B.inclusion (F.core j (c j))) s := by
  obtain ⟨hb1, -⟩ := bumpPoint_height hn
  have hM := F.bumpPoint_notMem hn
  simp only [mem_union, not_or] at hM
  let Q : Set (ℝ × ℝ) := Ico (F.s₀ - 2 * π) 0 ×ˢ Ioo 0 1
  have hQ : ∀ q ∈ Q, |q.2| < 1 := fun q hq => abs_lt.2 ⟨by linarith [hq.2.1], hq.2.2⟩
  have hbp : F.bumpPoint n 1 = F.band F.μ (F.s₀ - 2 * π, returnHeight n ((1 : ℕ) + 1 / 2)) := by
    rw [← (F.isBand F.μ).periodic, sub_add_cancel]
    rfl
  refine isGeneratorSpinClass_of_region
    (hF.isComplexHeegaardDiagram_core (w := F.bumpPoint n 1) (by simp [hM]))
    (q := fun j => F.core j (c j)) (mk_mem_torus_iff.2 hc) (mk_mem_torus _ c)
    (R := F.band F.μ '' Q) ((isPreconnected_Ico.prod isPreconnected_Ioo).image _
      (F.isBand F.μ).contMDiff.continuous.continuousOn) ?_
    ⟨_, ⟨⟨le_rfl, by linarith [hA.s₀_mem.2]⟩, by linarith [hb1.1], by linarith [hb1.2]⟩,
      hbp.symm⟩ ⟨_, ⟨hx, ht⟩, rfl⟩ h
  rintro _ ⟨q, hq, rfl⟩ (h | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hi := ((F.isRadial F.μ).mem_iff i q (hQ q hq)).1 hi
    rcases hq.1.1.eq_or_lt with h' | h'
    · exact F.level_ne i hi (-2) (by rw [← h']; push_cast; ring)
    · exact hA.notMem_level i _ ⟨h', hq.1.2⟩ hi
  · exact F.band_notMem_core (hQ q hq) hq.2.1.ne' h

/-- **The least generator of the cores** has the structure of the middles of a third family, and is
a cycle that is no boundary on all generic surfaces. -/
theorem BookFrame.IsFrame.exists_hasCoreClass [Fact (1 ≤ (3 : ℝ≥0∞))] (hF : B.IsFrame F)
    {A : C(B.Surface, Circle)} {c : Fin (B.number + 1) → Circle} (hc : IsLeastTuple F A c) {n : ℕ}
    (hn : 1 < n) {V : Fin (B.number + 1) → Circle → B.Surface} (h : IsThirdFamily F n V)
    (hadm : (h.triple (F.bumpPoint_notMem hn)).IsAdmissible) {p : B.Surface}
    (hp : p ∈ connectedComponentIn (circleSet F.lower ∪ circleSet V)ᶜ (F.bumpPoint n 1))
    (hpc : p ∉ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hD : IsComplexHeegaardDiagram (-X.orientation) (B.number + 1) 1
      (tunnelExterior (backTube B.tube) B.tunnel) (tunnelBody (backTube B.tube) B.tunnel)
      (fun i => B.inclusion ∘ F.lower i) (fun i => B.inclusion ∘ V i) (fun _ => B.inclusion p)
      B.inclusion)
    {s : X.SpinClass} {κ : Type*} {G : κ → ℂ → X.carrier}
    (hC : ∀ v : FloerVertex (reversedBased X.orientation (B.inclusion p)) Flavour.hat s,
      v.diagram.lowerBody = tunnelExterior (backTube B.tube) B.tunnel →
      v.diagram.upperBody = tunnelBody (backTube B.tube) B.tunnel →
      (range fun i => range (v.diagram.inclusion ∘ v.diagram.lower i)) =
        (range fun i => range (B.inclusion ∘ F.lower i)) →
      (range fun i => range (v.diagram.inclusion ∘ v.diagram.upper i)) =
        (range fun i => range (B.inclusion ∘ V i)) →
      ∃ e, IsVertexClassOn v (middles v.diagram G) e ∧ e ≠ 0)
    (hlead : LeadsOnlyTo F.lower V F.core (F.bumpPoint n 1)
      {x | ∀ k, ∃ p ∈ SymmetricProductSpace.points x, B.inclusion p = G k (1 / 2)}
      (SymmetricProductSpace.mk fun j => F.core j (c j))) :
    IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
        (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
        (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n 1))
        (fun j => B.inclusion (F.core j (c j))) s ∧
      ∃ Z : Set B.Surface, Z.Finite ∧
        ∀ (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
          (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
          (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det),
          IsGenericAt (B.number + 1) φ Z → HasCoreClass (F.transport φ hφ) c n := by
  have hcr := fun j (hj : (0 : Fin 3) ≠ j) => (h.triple (F.bumpPoint_notMem hn)).finite_inter hj
  have hM := F.bumpPoint_notMem hn
  simp only [mem_union, not_or] at hM
  have hD₂ := hF.isComplexHeegaardDiagram_core (w := F.bumpPoint n 1) (by simp [hM])
  have hV := h.notMem 1 one_lt_two
  have hD₁ := isComplexHeegaardDiagram_basepoint hD (z := F.bumpPoint n 1) fun i =>
    ⟨fun hi => hM.1.1 (mem_iUnion.2 ⟨i, hi⟩), fun hi => hV (mem_iUnion.2 ⟨i, hi⟩)⟩
  -- a class of the generator
  obtain ⟨w, hw⟩ := SpinClass.exists_isCompatibleField_of_isComplexHeegaardDiagram hD₂
  obtain ⟨e₀, he₀⟩ := hc.isCrossingTuple
  obtain ⟨v, hv, hball⟩ := SpinClass.exists_isBallChange hw
    hD.isPointed.isHeegaardSplitting.union_eq_univ
    (x := fun j => B.inclusion (F.core j (c j))) e₀ (Equiv.refl _)
    (fun j => (he₀ j).imp fun u hu => congrArg B.inclusion hu) (fun j => ⟨c j, rfl⟩)
    (hD₂.isPointed.basepoint_mem 0).1
    (fun i hi => (hD₂.isPointed.basepoint_mem 0).2 (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))
    fun i hi => (hD₂.isPointed.basepoint_mem 0).2 (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  have ht := SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩
  have he : AreEquivalentFamilies (F.bumpPoint n 1) V F.core := by
    exact areEquivalentFamilies_of_isPlaced (M := TurnedTwoHandleTriple.reversed X)
      (D := h.triple (F.bumpPoint_notMem hn)) rfl
      (MOV.Stage.isSide_ofDiagram (M := (TurnedTwoHandleTriple.reversed X).toClosed)
        (D := (h.triple (F.bumpPoint_notMem hn)).pair 0 2 (by decide)) rfl hD₂) isOpen_interior
      (MOV.isPlaced_of_isComplexHeegaardDiagram (M := (TurnedTwoHandleTriple.reversed X).toClosed)
        (D := (h.triple (F.bumpPoint_notMem hn)).pair 0 1 (by decide)) hD₁)
      (MOV.isPlaced_of_isComplexHeegaardDiagram (M := (TurnedTwoHandleTriple.reversed X).toClosed)
        (D := (h.triple (F.bumpPoint_notMem hn)).pair 0 2 (by decide)) hD₂) ⟨0, one_pos⟩
  suffices key : ∀ (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
      [Nonempty T] (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
      (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det),
      IsGenericAt (B.number + 1) φ _ → HasCoreClass (F.transport φ hφ) c n ∧
        IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
          (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
          (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n 1))
          (fun j => B.inclusion (F.core j (c j))) s by
    obtain ⟨T, _, _, _, _, φ, hφ, hgen⟩ :=
      FloerTheory.GradingDefect.exists_diffeomorph_generic_of_isOfType B.isOfType (hcr 1 (by decide))
    exact ⟨(key T φ hφ hgen).2, _, hcr 1 (by decide), fun T _ _ _ _ φ hφ hgen =>
      (key T φ hφ hgen).1⟩
  intro T _ _ _ _ φ hφ hgen
  let F' := F.transport φ hφ
  have h' : IsThirdFamily F' n fun i => φ ∘ V i := h.transport φ hφ
  have hw' := F'.bumpPoint_notMem hn
  let ι : T → X.carrier := B.inclusion ∘ φ.symm
  have hι : ∀ x, ι (φ x) = B.inclusion x := fun x => congrArg B.inclusion (φ.symm_apply_apply x)
  have hιl : ∀ i, ι ∘ F'.lower i = B.inclusion ∘ F.lower i := fun i => funext fun u => hι _
  have hιV : ∀ i, (ι ∘ φ ∘ V i) = B.inclusion ∘ V i := fun i => funext fun u => hι _
  have hD' : IsComplexHeegaardDiagram (-X.orientation) (B.number + 1) 1
      (tunnelExterior (backTube B.tube) B.tunnel) (tunnelBody (backTube B.tube) B.tunnel)
      (fun i => ι ∘ F'.lower i) (fun i => ι ∘ φ ∘ V i) (fun _ => ι (φ p)) ι := by
    simp only [hιl, hιV, hι]
    exact { isPointed := hD.isPointed
            complexStructure := FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph
              φ.symm (BP.det_mfderiv_symm_pos φ hφ) hD.complexStructure
            lower_isSmoothEmbedding := hD.lower_isSmoothEmbedding
            upper_isSmoothEmbedding := hD.upper_isSmoothEmbedding
            exists_crossing := hD.exists_crossing }
  have hs := hgen F.lower V F.isCurveFamily_lower.disjoint fun i k =>
    inter_subset_inter (subset_iUnion (fun i => range (F.lower i)) i)
      (subset_iUnion (fun k => range (V k)) k)
  have hcar : IsCarriedMulti (h'.triple hw') (h.triple (F.bumpPoint_notMem hn)) id φ.symm := by
    have hφs : ∀ a : Circle → B.Surface, φ.symm ∘ φ ∘ a = a := fun a =>
      funext fun u => φ.symm_apply_apply _
    refine ⟨surjective_id, rfl, rfl, rfl, fun i => ?_, fun _ _ => φ.symm_apply_apply _⟩
    fin_cases i
    · exact congrArg range (funext fun k => congrArg range (hφs (F.lower k)))
    · exact congrArg range (funext fun k => congrArg range (hφs (V k)))
    · exact congrArg range (funext fun k => congrArg range (hφs (F.core k)))
  have hadm' : (h'.triple hw').IsAdmissible := isAdmissible_of_isCarriedMulti injective_id
    (fun x _ => BP.det_mfderiv_symm_pos φ hφ x) hcar hadm
  -- the basepoint of the vertices
  have hcs : ∀ a : Fin (B.number + 1) → Circle → B.Surface, ∀ q,
      φ q ∈ circleSet (fun i => φ ∘ a i) ↔ q ∈ circleSet a := fun a q => by
    rw [HS.circleSet_diffeomorph_comp, Injective.mem_set_image (f := ⇑φ) φ.injective]
  let R := φ '' connectedComponentIn (circleSet F.lower ∪ circleSet V)ᶜ (F.bumpPoint n 1)
  have hR : IsPreconnected R :=
    isPreconnected_connectedComponentIn.image _ φ.continuous.continuousOn
  have hRw : F'.bumpPoint n 1 ∈ R :=
    ⟨_, mem_connectedComponentIn (not_or.2 ⟨hM.1.1, hV⟩), rfl⟩
  have hRp : φ p ∈ R := ⟨p, hp, rfl⟩
  have hRo : ∀ q ∈ R, q ∉ circleSet F'.lower ∪ circleSet fun i => φ ∘ V i := by
    rintro _ ⟨q, hq, rfl⟩ (h | h)
    exacts [connectedComponentIn_subset _ _ hq (.inl ((hcs F.lower q).1 h)),
      connectedComponentIn_subset _ _ hq (.inr ((hcs V q).1 h))]
  have hp' := not_or.1 (hRo _ hRp)
  obtain ⟨h₁, x, ⟨-, q, hq, hqs⟩, y, hy, hψ⟩ := hasCoreClass_of_related h' (by omega) hadm'
    (Conjugation.areEquivalentFamilies_map he φ) (hc.transport φ hφ).isCrossingTuple (G := {x |
      (∀ k, ∃ q ∈ SymmetricProductSpace.points x.1, ι q = G k (1 / 2)) ∧
      ∃ q, SymmetricProductSpace.mk q = x.1 ∧
        IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
        (tunnelBody (backTube B.tube) B.tunnel) (fun i => ι ∘ F'.lower i) (fun i => ι ∘ φ ∘ V i)
        (ι (φ p)) (ι ∘ q) s}) (p := φ p) (by
      rw [wound_transport F φ hφ (isShift_bumpShift n)]
      rintro ((h | h) | h)
      exacts [hp'.1 h, hpc (.inl ((hcs _ p).1 h)), hpc (.inr ((hcs _ p).1 h))]) hp'.2
    (exists_cycle_of_vertices (Y := reversedBased X.orientation (B.inclusion p)) h' hadm'
      (hR.subset_connectedComponentIn hRw hRo hRp) hD' hs (hι _) fun v h₁ h₂ h₃ h₄ =>
        hC v h₁ h₂ (by simpa only [hιl] using h₃) (by simpa only [hιV] using h₄))
    fun x hx y hy v ψ _ hw0 hpos =>
          (hlead.transport φ hφ _ _ _ ψ (fun k => by
            obtain ⟨q, hq, hqk⟩ := hx.1 k
            exact ⟨φ.symm q, (SymmetricProductSpace.points_map φ.symm x.1).symm ▸
              Multiset.mem_map_of_mem _ hq, hqk⟩) x.2 y.2 v.2 hw0 fun q hq => hpos q fun hq' => by
                obtain ⟨a, ha⟩ := mem_iUnion.1 hq'
                fin_cases a
                exacts [hq (.inl (.inl ha)), hq (.inl (.inr ha)), hq (.inr ha)]).trans
            (SymFamily.symmetricMap_mk φ _)
  refine ⟨h₁, ?_⟩
  obtain ⟨e, he'⟩ := SpinClass.exists_isLocalFrameOn X.orientation
  have hC := hD'.complexStructure
  have hιq : ι ∘ (fun j => F'.core j (c j)) = fun j => B.inclusion (F.core j (c j)) :=
    funext fun j => hι _
  have hιc : ∀ i, ι ∘ F'.core i = B.inclusion ∘ F.core i := fun i => funext fun u => hι _
  have hb : ι (F'.bumpPoint n 1) = B.inclusion (F.bumpPoint n 1) := hι _
  have key : ∀ t, IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => ι ∘ F'.lower i) (fun i => ι ∘ F'.core i)
      (ι (F'.bumpPoint n 1)) (ι ∘ fun j => F'.core j (c j)) t ↔
      IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
        (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
        (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n 1))
        (fun j => B.inclusion (F.core j (c j))) t := fun t => by
    simp only [hιl, hιc, hb, hιq]
  exact (key _).1 (isGeneratorSpinClass_of_torsion (T := h'.triple hw') (i := 0) (j := 1) (l := 2)
    he' hD.isPointed.isHeegaardSplitting.union_eq_univ hC.contMDiff hC.isEmbedding
    hC.injective_mfderiv hC.range_eq rfl ⟨0, one_pos⟩ (by decide) (by decide) (by decide)
    (FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies
      (Conjugation.areEquivalentFamilies_map he φ)) hy (p := q) (q := fun j => F'.core j (c j))
      (by rw [hq]; exact hψ) (isGeneratorSpinClass_of_region hD'
        (mem_of_eq_of_mem hq x.2.1) (mem_of_eq_of_mem hq x.2.2) hR hRo hRp hRw hqs) ((key _).2 ht))

end FurtherProofs.ContactClass

end
