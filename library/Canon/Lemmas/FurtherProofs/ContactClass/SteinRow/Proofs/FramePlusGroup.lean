/-
Lemmas only: a diagram with two generators on the surface of a frame with an angle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameGenerators
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.FrameAngle

/-!
# The diagram with two generators

The lower circles of a winding frame with an angle and the longitude that winds once forth and back
are a Heegaard diagram.  With the basepoint in the tip of the longitude and negative pairings, the
class of the least generator has an infinite cyclic plus group on some diagram with analytic data.

## Main results

* `FurtherProofs.ContactClass.IsFrameAngle.transport`: frames with an angle carried along.
* `FurtherProofs.ContactClass.exists_diagram_plusGroup_equiv`: the diagram and its plus group.
-/

open scoped Manifold ContDiff Real
open Set Function Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

section Transport

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {d : ℕ} (F : WindingFrame S d)
  (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
  (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)

/-- The wound family of a frame carried along. -/
theorem wound_transport {δ : ℝ} {f : ℝ → ℝ} (hf : IsShift δ f) :
    (F.transport e he).wound f = fun j => e ∘ F.wound f j := by
  funext j u
  rcases F.wound_cases hf j u with ⟨hj, s, rfl, h⟩ | ⟨rfl, θ, hθ, rfl, h⟩ | ⟨rfl, hu, h⟩
  · rw [comp_apply, h]
    exact (F.transport e he).wound_exp f hj s
  · rw [comp_apply, h]
    exact (F.transport e he).wound_self_exp f hθ
  · rw [comp_apply, h]
    exact (F.transport e he).wound_self_eq_long hf fun θ hθ => hu θ (hθ.trans hf.lt_one)

variable {F}

/-- The angle of a frame carried along. -/
theorem IsFrameAngle.transport {i₀ : Fin d} {A : C(S, Circle)} (h : IsFrameAngle F i₀ A) :
    IsFrameAngle (F.transport e he) i₀ (A.comp ⟨e.symm, e.symm.continuous⟩) := by
  obtain ⟨Ψ, r, hΨ, hΨ0, hΨ1, hΨ2, hr, hr2, hmap⟩ := h.exists_deformation
  have hs : ∀ x, e.symm (e x) = x := e.symm_apply_apply
  have hs' : ∀ x, e (e.symm x) = x := e.apply_symm_apply
  have hA : ∀ x, A.comp ⟨e.symm, e.symm.continuous⟩ (e x) = A x := fun x => congrArg A (hs x)
  refine ⟨fun p => ?_, fun j hj u => (hA _).trans_ne (h.core_ne j hj u),
    fun u => (hA _).trans (h.core_self u), h.s₀_mem, h.notMem_level, fun u hu => ?_,
    fun p => e (Ψ (p.1, e.symm p.2)), r, e.continuous.comp (hΨ.comp (continuous_fst.prodMk
      (e.symm.continuous.comp continuous_snd))), fun p => (congrArg e (hΨ0 _)).trans (hs' p),
    fun t p hp => (congrArg e (hΨ1 t _ hp)).trans (hs' p),
    fun t p hp => (hA _).trans_ne (hΨ2 t _ hp), hr, hr2,
    fun p s hp => hmap _ s ((hA _).symm.trans hp)⟩
  · show A (e.symm p) = 1 ↔ p ∈ range (e ∘ F.lower i₀)
    rw [h.eq_one_iff, range_comp, mem_image]
    exact ⟨fun hp => ⟨_, hp, hs' p⟩, fun ⟨q, hq, hqp⟩ => by rwa [← hqp, hs]⟩
  · obtain ⟨v, hv⟩ := hu
    exact h.long_notMem u ⟨v, e.injective hv⟩

/-- The least generator of a frame carried along. -/
theorem IsLeastTuple.transport {A : C(S, Circle)} {c : Fin d → Circle} (h : IsLeastTuple F A c) :
    IsLeastTuple (F.transport e he) (A.comp ⟨e.symm, e.symm.continuous⟩) c := by
  have hA : ∀ x, A.comp ⟨e.symm, e.symm.continuous⟩ (e x) = A x := fun x =>
    congrArg A (e.symm_apply_apply x)
  have hcore : ∀ j u, (F.transport e he).core j u = e (F.core j u) := fun _ _ => rfl
  refine ⟨h.isCrossingTuple.imp fun p hp j => (hp j).imp fun v hv => congrArg e hv, fun j hj => ?_,
    fun j hj i u ⟨v, hv⟩ hu => h.eq_of_im_neg j hj i u ⟨v, e.injective hv⟩ ?_⟩
  · rw [hcore, hA]
    exact h.im_neg j hj
  · rwa [hcore, hA] at hu

end Transport

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The diagram with two generators.**  Let `c` be the least generator of the cores, let the
pairings be negative with the basepoint in the tip of the wound longitude, and let one of the two
generators over `c` have the class `s`.  Then on some diagram with
analytic data the plus group of `s` is infinite cyclic. -/
theorem exists_diagram_plusGroup_equiv {g : ℕ} {H₁ H₂ : Set Y} {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (g + 1 - 1)}
    {i₀ : Fin (g + 1 - 1)} {A : C(S, Circle)} (hA : IsFrameAngle F i₀ A) {x : ℝ}
    (hx : x ∈ Ioo (F.s₀ - 2 * π) 0)
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift 1) i) (fun _ => ι (F.band F.μ (x, 1 / 2))) ι)
    {c : Fin (g + 1 - 1) → Circle} (hc : IsLeastTuple F A c)
    {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hneg : HasNegativePairings o H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift 1) i) (ι (F.band F.μ (x, 1 / 2))) s)
    {τ : Fin (g + 1 - 1) → Circle} (hτ : τ = F.fallTuple 1 c 0 ∨ τ = F.returnTuple 1 c 0)
    (hs : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ F.lower i)
      (fun i => ι ∘ F.wound (bumpShift 1) i) (ι (F.band F.μ (x, 1 / 2)))
      (fun j => ι (F.wound (bumpShift 1) j (τ j))) s) :
    ∃ D₁ : AnalyticDiagram o, 0 < D₁.genus ∧ D₁.IsAdmissibleFor Flavour.plus s ∧
      ∀ P, D₁.HoldsForGenericPath P → ∃ J₁, P J₁ ∧ ∀ or₁ : D₁.Orientations,
        Nonempty (D₁.integralHomology or₁ J₁ Flavour.plus (D₁.spinGenerators s) ≃+ ℤ) := by
  obtain ⟨D, F', e, he, rfl, rfl, rfl, hι, hF', hl, hu, hw⟩ := exists_analyticDiagram_of_frame h
  obtain rfl := eq_of_heq hF'
  replace hu := eq_of_heq hu
  have hf := isShift_bumpShift 1
  set F' := F.transport e he with hF'd
  have hlow : ∀ i, D.inclusion ∘ D.lower i = ι ∘ F.lower i := fun i => by
    rw [hl]
    exact funext fun u => hι _
  have hupp : ∀ i, D.inclusion ∘ D.upper i = ι ∘ F.wound (bumpShift 1) i := fun i => by
    rw [hu]
    exact funext fun u => hι _
  have hbase : D.inclusion D.basepoint = ι (F.band F.μ (x, 1 / 2)) := by rw [hw, hι]
  have hneg' : HasNegativePairings o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s := by
    simp only [hlow, hupp, hbase]
    exact hneg
  have hu' : D.upper = F'.wound (bumpShift 1) := hu.trans (wound_transport F e he hf).symm
  have hA' := hA.transport e he
  obtain ⟨Hb, H, hW⟩ := F'.isWindingData
  obtain ⟨M, hM⟩ := WindingFrame.exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := WindingFrame.exists_woundLifts hM 1
  have hc' := hc.transport e he
  obtain ⟨huniq, hout⟩ := hA'.eq_of_label_eq hM hHw hc'
  have hlev : (0 : ℝ) ∈ F'.level F'.μ i₀ := by
    refine ((F.isRadial F.μ).mem_iff i₀ (0, 0) (by simp)).1 ((hA.eq_one_iff _).1 ?_)
    rw [← F.core_exp, hA.core_self, Circle.exp_zero]
  -- the generator of the diagram
  have hmem : SymmetricProductSpace.mk (fun j => F'.wound (bumpShift 1) j (τ j)) ∈
      torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) := by
    rw [hl, hu']
    exact ⟨mk_mem_torus_iff.2 (F'.isCrossingTuple_wound_iff.2
      (Or.inl ⟨c, 0, hc'.isCrossingTuple, one_pos, hτ⟩)),
      _, fun j => mem_range_self _, rfl⟩
  let mkW : (Fin (D.genus + 1 - 1) → Circle) → D.SymProduct := fun t =>
    SymmetricProductSpace.mk fun j => F'.wound (bumpShift 1) j (t j)
  refine ⟨D, by have := F.μ.pos; omega, ⟨fun h => ?_, fun _ => hneg'.isWeaklyAdmissible⟩,
    fun P hP => exists_plusGroup_equiv_of_frame F.μ.pos hl hu' hM hHw
      (s₁ := 0) ⟨sub_neg.2 hA.s₀_mem.2, hA.s₀_mem.1⟩ hlev hA.notMem_level hx hw
      hc'.isCrossingTuple ((hA.apply_eq_one hc.isCrossingTuple hc.im_neg).trans
        Circle.exp_zero.symm) huniq hout hneg' (g := ⟨_, hmem⟩)
      ⟨_, rfl, ?_⟩ (hτ.imp (congrArg mkW) (congrArg mkW)) hP⟩
  · exact absurd h (show ¬(0 : ℤ) ≤ -1 by norm_num)
  · simp only [hlow, hupp, hbase]
    convert hs using 2 with j
    rw [hF'd, wound_transport F e he hf]
    exact hι _

end FurtherProofs.ContactClass
