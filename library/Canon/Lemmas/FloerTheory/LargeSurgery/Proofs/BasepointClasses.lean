/-
A function of structures which does not see the base point of a diagram is constant.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.ClassesOfDegrees
import Canon.Lemmas.FloerTheory.InfinityRank.Translation
import Canon.Lemmas.FloerTheory.NegativeDefinite.Third.Proofs.SpinClassCard
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diagram.Basepoint
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.SpinClass.BallChangeExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Structures of tuples for two base points

Each structure of a rational homology sphere has tuples for every base point of a diagram.  The
transition factor of a field along the surface, read in degrees along the upper circles modulo the
classes of degree zero along the lower ones, separates the structures, and there are as many
readings as structures.  Moving the base point across an upper circle translates the reading by
that circle, and these translations reach every reading.  So a function of structures with one
value on the two structures of each tuple for two base points is constant.

Ozsváth–Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Lemma
2.19.

## Main results

* `FloerTheory.LargeSurgery.forall_eq_of_tuples`: such a function is constant.
-/

open scoped Manifold ContDiff
open Set Module Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass FloerAnalysis
  FloerAnalysis.SpinClass PoleDegree EulerVect

noncomputable section

namespace FloerTheory.LargeSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- A field has lifts on the two sides, with a transition factor on the level. -/
private theorem exists_reading {e : Fin 3 → (q : Y) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {g g' : ℕ}
    {w w' : ∀ q : Y, TangentSpace (𝓡 3) q} (F : LowerFlow w g) (G : LowerFlow w' g')
    (hint : F.below ∩ G.below = F.level) {u : ∀ q : Y, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) :
    ∃ (s₁ s₂ : Y → ℂ × ℂ) (c : C(F.level, Circle)), ContinuousOn s₁ F.below ∧
      ContinuousOn s₂ G.below ∧
      (∀ q ∈ F.below, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0) ∧
      (∀ q ∈ G.below, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0) ∧
      ∀ q : F.level, spinorFactor (s₁ q) (s₂ q) = ‖spinorFactor (s₁ q) (s₂ q)‖ * c q := by
  have hn : ∀ q, frameCoord he q (u q) ≠ 0 := fun q => frameCoord_ne_zero he (hu.2.1 q)
  have hc := continuous_frameCoord he hu.1
  obtain ⟨s₁, hs₁, l₁⟩ := F.exists_lift_below hc hn
  obtain ⟨s₂, hs₂, l₂⟩ := G.exists_lift_below hc hn
  have hm : ∀ q ∈ F.level, q ∈ F.below ∧ q ∈ G.below := fun q hq => hint.ge hq
  let φ : Y → ℂ := fun q => spinorFactor (s₁ q) (s₂ q)
  have hφ : ContinuousOn φ F.level :=
    continuousOn_spinorFactor (hs₁.mono fun q hq => (hm q hq).1)
      (hs₂.mono fun q hq => (hm q hq).2) fun q hq => (l₁ q (hm q hq).1).2
  have h0 : ∀ q : F.level, φ q ≠ 0 := fun q h => (l₂ q (hm q q.2).2).2 (by
    rw [eq_spinorFactor (hn q) (l₁ q (hm q q.2).1).1 (l₁ q (hm q q.2).1).2 (l₂ q (hm q q.2).2).1,
      show spinorFactor (s₁ q) (s₂ q) = 0 from h]
    simp)
  refine ⟨s₁, s₂, ⟨fun q => ⟨φ q / (‖φ q‖ : ℂ), mem_sphere_zero_iff_norm.2 ?_⟩,
    ((hφ.domRestrict.div (Complex.continuous_ofReal.comp hφ.domRestrict.norm) fun q =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 q))).subtype_mk _)⟩,
    hs₁, hs₂, l₁, l₂, fun q => ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 q))]
  · exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 q)))).symm

/-- **Such a function is constant.** -/
theorem forall_eq_of_tuples (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {X : Type*}
    (R : Manifold.VectorFieldClass (𝓡 3) Y → X)
    (h : ∀ z z' : D.Surface, (∀ i, z ∉ range (D.lower i) ∧ z ∉ range (D.upper i)) →
      (∀ i, z' ∉ range (D.lower i) ∧ z' ∉ range (D.upper i)) →
      ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
        SymmetricProductSpace.mk p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) →
        ∀ s s' : Manifold.VectorFieldClass (𝓡 3) Y,
          IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
            (fun i => D.inclusion ∘ D.upper i) (D.inclusion z) (D.inclusion ∘ p) s →
          IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
            (fun i => D.inclusion ∘ D.upper i) (D.inclusion z') (D.inclusion ∘ p) s' →
          R s = R s')
    (s t : Manifold.VectorFieldClass (𝓡 3) Y) : R s = R t := by
  classical
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨e, he⟩ := SpinClass.exists_isLocalFrameOn o
  obtain ⟨w, hw⟩ := SpinClass.exists_isCompatibleField D
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
  have hH : D.lowerBody ∪ D.upperBody = univ :=
    D.isDiagram.isPointed.isHeegaardSplitting.union_eq_univ
  have hmemι : ∀ q : D.Surface, D.inclusion q ∈ D.lowerBody ∩ D.upperBody := fun q =>
    D.isDiagram.complexStructure.range_eq ▸ mem_range_self q
  have hinj := D.isDiagram.complexStructure.isEmbedding.injective
  have : PreconnectedSpace D.Surface := by
    have hd : 0 < D.genus + 1 - 1 := by omega
    exact (AnalyticBridge.pointed D hd).isOfType.connectedSpace.toPreconnectedSpace
  have : CompactSpace D.Surface := INV.compactSpace_surface D.isDiagram
  have hp : Manifold3.firstHomologyOrder Y ≠ 0 :=
    haveI := hY.2.2.2.2.2
    Nat.card_pos.ne'
  -- every structure has tuples at every base point
  have hgen : ∀ z : D.Surface, (∀ i, z ∉ range (D.lower i) ∧ z ∉ range (D.upper i)) → ∀ s,
      ∃ (σ : Equiv.Perm (Fin (D.genus + 1 - 1))) (x : Fin (D.genus + 1 - 1) → D.Surface)
        (v : ∀ q : Y, TangentSpace (𝓡 3) q)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
        (∀ k, x k ∈ range (D.lower k)) ∧ (∀ k, x (σ k) ∈ range (D.upper k)) ∧
          SpinBalls.IsBallChange w (D.inclusion z) (D.inclusion ∘ x) v ∧
          Manifold.VectorFieldClass.mk v hv = s := fun z hz s => by
    obtain ⟨B, V, η, hzB, hmeet, hV, hJ⟩ := Diag.exists_analyticData ha hb hab
      (finite_singleton z) (disjoint_singleton_left.2 fun hm => by
        obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
        exacts [(hz k).1 hk, (hz k).2 hk])
    let E : AnalyticDiagram o := KnotFloer.SurgeryFormula.analyticDiagramOfData
      (FloerAnalysis.isComplexHeegaardDiagram_basepoint D.isDiagram hz) D.sphere_eq_const hJ
      hmeet (hzB rfl) hV
    obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty E hY hg s
    obtain ⟨q, hq, hqy⟩ := y.2.1
    obtain ⟨q', hq', hqy'⟩ := y.2.2
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q q').1 (hqy.trans hqy'.symm)
    have hxb : ∀ k, q (π k) ∈ range (D.upper k) := fun k => by
      have := hq' k
      rw [hπ] at this
      exact this
    obtain ⟨v, hv, hball⟩ := SpinClass.exists_isBallChange (x := D.inclusion ∘ q)
      (z := D.inclusion z) hw hH (Equiv.refl _) π.symm
      (fun k => (hq k).imp fun r hr => congrArg D.inclusion hr)
      (fun k => by
        obtain ⟨r, hr⟩ := hxb (π.symm k)
        rw [Equiv.apply_symm_apply] at hr
        exact ⟨r, congrArg D.inclusion hr⟩)
      (hmemι z) (fun i h => (hz i).1 (h.imp fun _ hr => hinj hr))
      fun i h => (hz i).2 (h.imp fun _ hr => hinj hr)
    refine ⟨π, q, v, hv, hq, hxb, hball, ?_⟩
    exact (SpinClass.existsUnique_mem_spinGenerators E y).unique
      (show y ∈ E.spinGenerators (Manifold.VectorFieldClass.mk v hv) from
        ⟨q, hqy, SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩⟩) hy
  -- the flows and the circles on their level
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  obtain ⟨a, b, θ, -, hab₀, hnull, -, hcard, -, -⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  let ι : D.Surface ≃ₜ F.level := D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (D.isDiagram.complexStructure.range_eq.trans hFl.symm))
  let A : Fin D.genus → C(Circle, F.level) := fun i => (ι : C(D.Surface, F.level)).comp (a i)
  let B : Fin D.genus → C(Circle, F.level) := fun i => (ι : C(D.Surface, F.level)).comp (b i)
  have hA : ∀ i r, (A i r : Y) = D.inclusion (D.lower i r) := fun i r =>
    congrArg D.inclusion (congrFun (hab₀ i).1 r)
  have hB : ∀ i r, (B i r : Y) = D.inclusion (D.upper i r) := fun i r =>
    congrArg D.inclusion (congrFun (hab₀ i).2.1 r)
  -- the readings
  let dB : Bruschlinsky.H1 F.level →ₗ[ℤ] Fin D.genus → ℤ :=
    LinearMap.pi fun i => Bruschlinsky.degree (B i)
  set L := (degreeKer A).map dB with hL
  let π := L.mkQ
  have hsep : ∀ {u u' : ∀ q : Y, TangentSpace (𝓡 3) q}
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u') {s₁ s₂ t₁ t₂ : Y → ℂ × ℂ}
      {c c' : C(F.level, Circle)},
      ContinuousOn s₁ F.below → ContinuousOn s₂ G.below →
      ContinuousOn t₁ F.below → ContinuousOn t₂ G.below →
      (∀ q ∈ F.below, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0) →
      (∀ q ∈ G.below, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0) →
      (∀ q ∈ F.below, IsSpinor (frameCoord he q (u' q)) (t₁ q) ∧ t₁ q ≠ 0) →
      (∀ q ∈ G.below, IsSpinor (frameCoord he q (u' q)) (t₂ q) ∧ t₂ q ≠ 0) →
      (∀ q : F.level, spinorFactor (s₁ q) (s₂ q) = ‖spinorFactor (s₁ q) (s₂ q)‖ * c q) →
      (∀ q : F.level, spinorFactor (t₁ q) (t₂ q) = ‖spinorFactor (t₁ q) (t₂ q)‖ * c' q) →
      π (dB (Bruschlinsky.cls c)) = π (dB (Bruschlinsky.cls c')) →
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu' := by
    intro u u' hu hu' s₁ s₂ t₁ t₂ c c' h₁ h₂ h₁' h₂' l₁ l₂ l₁' l₂' hc hc' heq
    obtain ⟨x, hx, hxd⟩ := (Submodule.Quotient.eq L).1 heq
    exact FarFloer.Cosmetic.mk_eq_mk_of_degreeKer he F G (by rw [hFb, hGb, hH])
      (by rw [hFb, hGb, hFl]) (by rw [hGl, hFl, inter_comm]) (a := A) (b := B)
      (fun i => ι.injective.comp (hab₀ i).2.2.1) (fun i => ι.injective.comp (hab₀ i).2.2.2)
      (fun i => (congrArg range (funext (hA i))).trans (hFc i).symm)
      (fun i => (congrArg range (funext (hB i))).trans (hGc i).symm)
      (z := D.inclusion D.basepoint) (hFl ▸ hmemι _)
      (fun i hi => hpa i ((hFc i ▸ hi).imp fun _ hr => hinj hr))
      (fun i hi => hpb i ((hGc i ▸ hi).imp fun _ hr => hinj hr))
      hu hu' h₁ h₂ h₁' h₂' l₁ l₂ l₁' l₂' hc hc' hx (show dB (_ - _ - x) = 0 by
        rw [map_sub, map_sub, hxd, sub_self])
  -- there are as many readings as structures
  have hN : Submodule.span ℤ (range (CrossingRing.degreeMatrix θ b).transpose) ≤ L := by
    refine Submodule.span_le.2 (range_subset_iff.2 fun m => ?_)
    have e : ∀ c : C(Circle, D.Surface), ((θ m).comp (ι.symm : C(F.level, D.Surface))).comp
        ((ι : C(D.Surface, F.level)).comp c) = (θ m).comp c := fun c =>
      ContinuousMap.ext fun r => congrArg (θ m) (ι.symm_apply_apply (c r))
    exact ⟨Bruschlinsky.cls ((θ m).comp (ι.symm : C(F.level, D.Surface))),
      mem_degreeKer.2 fun k => (congrArg Circle.degree (e (a k))).trans (hnull m k),
      funext fun i => (Bruschlinsky.degree_cls _ _).trans (congrArg Circle.degree (e (b i)))⟩
  have hcardN : Nat.card ((Fin D.genus → ℤ) ⧸
      Submodule.span ℤ (range (CrossingRing.degreeMatrix θ b).transpose)) =
        Manifold3.firstHomologyOrder Y :=
    (Matrix.natCard_quotient_span_range _).trans (by
      rw [Matrix.det_transpose, ← Matrix.natCard_quotient_span_range, hcard])
  have := Nat.finite_of_card_ne_zero (hcardN.trans_ne hp)
  have hfac := Submodule.factor_surjective hN
  have : Finite ((Fin D.genus → ℤ) ⧸ L) := Finite.of_surjective _ hfac
  have hle : Nat.card ((Fin D.genus → ℤ) ⧸ L) ≤
      Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) :=
    (Nat.card_le_card_of_surjective _ hfac).trans
      (hcardN.trans (NegativeDefinite.finite_and_natCard_vectorFieldClass o hY).2.symm).le
  -- the reading of a structure
  have hrep : ∀ s : Manifold.VectorFieldClass (𝓡 3) Y, ∃ (u : ∀ q : Y, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      Manifold.VectorFieldClass.mk u hu = s :=
    fun s => Quotient.inductionOn s fun u => ⟨u.1, u.2, rfl⟩
  choose u hu hus using hrep
  have hint : F.below ∩ G.below = F.level := by rw [hFb, hGb, hFl]
  choose r₁ r₂ cr hr₁ hr₂ lr₁ lr₂ hcr using fun s => exists_reading he F G hint (hu s)
  let φ : Manifold.VectorFieldClass (𝓡 3) Y → (Fin D.genus → ℤ) ⧸ L :=
    fun s => π (dB (Bruschlinsky.cls (cr s)))
  have hφ : Bijective φ := Injective.bijective_of_nat_card_le (fun s s' heq => by
    rw [← hus s, ← hus s']
    exact hsep (hu s) (hu s') (hr₁ s) (hr₂ s) (hr₁ s') (hr₂ s') (lr₁ s) (lr₂ s) (lr₁ s')
      (lr₂ s') (hcr s) (hcr s') heq) hle
  -- the base point moves across an upper circle
  have hmove : ∀ k : Fin D.genus, ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ s, ∃ s', R s = R s' ∧ φ s = φ s' + ε • π (Pi.single k 1) := by
    intro k
    have : Nonempty D.Surface := ⟨D.basepoint⟩
    obtain ⟨z, z', ε, hε, hz, hz', htr⟩ := InfinityRank.exists_translation_class he
      D.isDiagram.complexStructure.contMDiff D.isDiagram.complexStructure.isEmbedding
      D.isDiagram.complexStructure.injective_mfderiv D.isDiagram.complexStructure.range_eq
      ha hb hab hw F G hFl hFc hGl hGc (a' := A) (b' := B) hA hB k
    refine ⟨ε, hε, fun s => ?_⟩
    obtain ⟨σ, x, v, hv, hxa, hxb, hball, rfl⟩ := hgen z hz s
    obtain ⟨v', hv', hball'⟩ := SpinClass.exists_isBallChange (x := D.inclusion ∘ x)
      (z := D.inclusion z') hw hH (Equiv.refl _) σ.symm
      (fun i => (hxa i).imp fun r hr => congrArg D.inclusion hr)
      (fun i => by
        obtain ⟨r, hr⟩ := hxb (σ.symm i)
        rw [Equiv.apply_symm_apply] at hr
        exact ⟨r, congrArg D.inclusion hr⟩)
      (hmemι z') (fun i hi => (hz' i).1 (hi.imp fun _ hr => hinj hr))
      fun i hi => (hz' i).2 (hi.imp fun _ hr => hinj hr)
    obtain ⟨v₀, v₀', hv₀, hv₀', e₀, e₀', hdeg⟩ := htr σ x hxa hxb hv hv' hball hball'
    refine ⟨Manifold.VectorFieldClass.mk v' hv', h z z' hz hz' x
      ⟨⟨x, hxa, rfl⟩, ⟨x ∘ σ, hxb, Transport.mk_comp_perm x σ⟩⟩ _ _
      (SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v, hv, hball, rfl⟩)
      (SpinBalls.isGeneratorSpinClass_iff.2 ⟨w, hw, v', hv', hball', rfl⟩), ?_⟩
    obtain ⟨p₁, p₂, c, hp₁, hp₂, l₁, l₂, hc⟩ := exists_reading he F G hint hv₀
    obtain ⟨q₁, q₂, c', hq₁, hq₂, l₁', l₂', hc'⟩ := exists_reading he F G hint hv₀'
    -- a structure has one reading
    have hone : ∀ {v : ∀ q : Y, TangentSpace (𝓡 3) q}
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) {s₁ s₂ : Y → ℂ × ℂ}
        {c : C(F.level, Circle)}, ContinuousOn s₁ F.below → ContinuousOn s₂ G.below →
        (∀ q ∈ F.below, IsSpinor (frameCoord he q (v q)) (s₁ q) ∧ s₁ q ≠ 0) →
        (∀ q ∈ G.below, IsSpinor (frameCoord he q (v q)) (s₂ q) ∧ s₂ q ≠ 0) →
        (∀ q : F.level, spinorFactor (s₁ q) (s₂ q) = ‖spinorFactor (s₁ q) (s₂ q)‖ * c q) →
        φ (Manifold.VectorFieldClass.mk v hv) = π (dB (Bruschlinsky.cls c)) := by
      intro v hv s₁ s₂ c h₁ h₂ l₁ l₂ hc
      obtain ⟨s', hs'⟩ := hφ.2 (π (dB (Bruschlinsky.cls c)))
      rw [show Manifold.VectorFieldClass.mk v hv = s' from
        ((hsep (hu s') hv (hr₁ s') (hr₂ s') h₁ h₂ (lr₁ s') (lr₂ s') l₁ l₂ (hcr s') hc
          hs').symm).trans (hus s')]
      exact hs'
    obtain ⟨y, hy, hyd⟩ := hdeg hp₁ hp₂ hq₁ hq₂ l₁ l₂ l₁' l₂' c c' hc hc'
    rw [← e₀, ← e₀', hone hv₀ hp₁ hp₂ l₁ l₂ hc, hone hv₀' hq₁ hq₂ l₁' l₂' hc',
      ← map_zsmul π, ← map_add]
    refine (Submodule.Quotient.eq L).2 ⟨y, hy, funext fun i => ?_⟩
    have hi := hyd i
    simp only [dB, LinearMap.pi_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, map_sub] at hi ⊢
    split_ifs at hi ⊢ <;> linarith
  -- the translations that keep the value
  let K : AddSubgroup ((Fin D.genus → ℤ) ⧸ L) :=
    { carrier := {v | ∀ s s', φ s' = φ s + v → R s' = R s}
      zero_mem' := fun s s' e => congrArg R (hφ.1 (e.trans (add_zero _)))
      add_mem' := fun {v v'} hv hv' s s' e => by
        obtain ⟨r, hr⟩ := hφ.2 (φ s + v)
        exact (hv' r s' (by rw [e, hr, add_assoc])).trans (hv s r hr)
      neg_mem' := fun {v} hv s s' e =>
        (hv s' s (by rw [e, neg_add_cancel_right])).symm }
  have hsingle : ∀ k, π (Pi.single k 1) ∈ K := fun k => by
    obtain ⟨ε, hε, hk⟩ := hmove k
    have hk' : -(ε • π (Pi.single k 1)) ∈ K := fun s s' e => by
      obtain ⟨r, hr, hφr⟩ := hk s
      rw [hr, hφ.1 (e.trans (by rw [hφr, add_neg_cancel_right]) : φ s' = φ r)]
    rcases hε with rfl | rfl <;> simpa using hk'
  have hK : ∀ v, v ∈ K := fun v => by
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective L v
    rw [← Finset.univ_sum_single f, map_sum]
    refine sum_mem fun k _ => ?_
    rw [show Pi.single k (f k) = f k • (Pi.single k (1 : ℤ) : Fin D.genus → ℤ) by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_zsmul]
    exact zsmul_mem (hsingle k) _
  exact hK (φ s - φ t) t s (by rw [add_sub_cancel])

end FloerTheory.LargeSurgery

end
