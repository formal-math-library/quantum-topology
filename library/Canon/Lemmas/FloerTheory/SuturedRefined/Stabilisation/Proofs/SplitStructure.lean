/-
The complex structure of a split stabilisation on the given curves.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.Structure
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Lemmas.Sutured.Isotopy.SurfaceIdentification

/-!
# A split structure on the same curves

`FarFloer.Sutured.exists_splitStructure` gives a diagram diffeomorphic to a stabilisation in which
the overlap outside the ball is biholomorphic and the new circles are axes.  Its charts outside a
compact neighbourhood of the crossing, carried to the stabilisation over the inclusions, and a
positive coordinate at the crossing there give such a diagram with the curves of the
stabilisation, so that the class of a generator can be read on either.

## Main results

* `FarFloer.Sutured.exists_splitStructure_sameCurves`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured Sutured.BalancedDiagram

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} {B : Set M}

/-- **The split structure on the same curves.**  A stabilisation inside a ball has a diffeomorphic
diagram with the same surface and circles in the manifold in which the overlap outside the ball is
biholomorphic and the new circles are the axes of a holomorphic coordinate. -/
theorem exists_splitStructure_sameCurves {h : D'.size = D.size + 1} (hB : IsInteriorBall B)
    (hd : IsDiscReplacement (range D.inclusion) (range D'.inclusion) B)
    {a b : Fin (D.size + 1) ≃ Fin (D.size + 1)}
    (hold : ∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
      Disjoint (range (D.upperInM i)) B ∧
      range (D'.lowerInM (Fin.cast h.symm (a i.castSucc))) = range (D.lowerInM i) ∧
      range (D'.upperInM (Fin.cast h.symm (b i.castSucc))) = range (D.upperInM i))
    (hnew : MeetOnceInside B (range (D'.lowerInM (Fin.cast h.symm (a (Fin.last _)))))
      (range (D'.upperInM (Fin.cast h.symm (b (Fin.last _)))))) :
    ∃ (D₁ : BalancedDiagram γ) (h₁ : D₁.size = D.size + 1),
      D'.AreDiffeomorphic D₁ ∧ D'.SameCurves D₁ ∧
      IsDiscReplacement (range D.inclusion) (range D₁.inclusion) B ∧
      (∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
        Disjoint (range (D.upperInM i)) B ∧
        range (D₁.lowerInM (Fin.cast h₁.symm (a i.castSucc))) = range (D.lowerInM i) ∧
        range (D₁.upperInM (Fin.cast h₁.symm (b i.castSucc))) = range (D.upperInM i)) ∧
      MeetOnceInside B (range (D₁.lowerInM (Fin.cast h₁.symm (a (Fin.last _)))))
        (range (D₁.upperInM (Fin.cast h₁.symm (b (Fin.last _))))) ∧
      ∃ j : OpenPartialHomeomorph D.Surface D₁.Surface, j.source = D.inclusion ⁻¹' Bᶜ ∧
        j.target = D₁.inclusion ⁻¹' Bᶜ ∧ (∀ x ∈ j.source, D₁.inclusion (j x) = D.inclusion x) ∧
        ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j j.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j.symm j.target ∧
        ∃ (c : D₁.Surface) (φ : OpenPartialHomeomorph D₁.Surface ℂ),
          FloerAnalysis.Stab.IsCrossingCoord φ univ
            (range (D₁.lower (Fin.cast h₁.symm (a (Fin.last _)))))
            (range (D₁.upper (Fin.cast h₁.symm (b (Fin.last _))))) c := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D'.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨D₀, -, -, hrange₀, -, -, -, j₀, hj₀s, hj₀t, hj₀ι, hj₀, hj₀', -⟩ :=
    exists_splitStructure (h := h) hB hd hold hnew
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D₀.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨ψ, hψdet, hψι⟩ := exists_diffeomorph_of_range_eq D' D₀ hrange₀
  -- the coordinate at the crossing and a compact neighbourhood of it
  obtain ⟨q, hq⟩ := hnew.2.2
  set la := Fin.cast h.symm (a (Fin.last _))
  set lb := Fin.cast h.symm (b (Fin.last _))
  obtain ⟨⟨s, hs⟩, t, ht⟩ : q ∈ range (D'.lowerInM la) ∧ q ∈ range (D'.upperInM lb) :=
    hq.symm.subset rfl
  obtain ⟨φ₀, hcφ, hφ0, hφs, hax⟩ :=
    exists_positive_axesChart D' (D'.isEmbedding.injective (ht.trans hs.symm))
  set c := D'.lower la s
  set Bi := D'.inclusion ⁻¹' interior B
  have hBio : IsOpen Bi := isOpen_interior.preimage D'.isEmbedding.continuous
  have hcB : c ∈ Bi := hnew.1 ⟨s, rfl⟩
  set φ := φ₀.restrOpen Bi hBio
  have : T2Space D'.Surface := D'.t2Space_surface
  have : LocallyCompactSpace D'.Surface := ChartedSpace.locallyCompactSpace ℂ D'.Surface
  obtain ⟨K, hK, hcK, hKφ⟩ := exists_compact_subset φ.open_source (x := c) ⟨hcφ, hcB⟩
  have hKc : IsClosed K := hK.isClosed
  -- the charts
  let G : D'.Surface → OpenPartialHomeomorph D'.Surface ℂ := fun x =>
    (ψ.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt ℂ (ψ x))).restrOpen Kᶜ
      hKc.isOpen_compl
  let ch : D'.Surface → OpenPartialHomeomorph D'.Surface ℂ := fun x =>
    if x ∈ K then φ else G x
  have hGs : ∀ x p, p ∈ (G x).source → ψ p ∈ (chartAt ℂ (ψ x)).source ∧ p ∉ K :=
    fun x p hp => ⟨hp.1.2, hp.2⟩
  have hch : ∀ x, x ∈ (ch x).source ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x) (ch x).source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ch x).symm (ch x).target ∧
      ∀ p ∈ (ch x).source, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ch x) p : ℂ →L[ℝ] ℂ).det := fun x => by
    by_cases hx : x ∈ K
    · rw [show ch x = φ from if_pos hx]
      exact ⟨hKφ hx, hφs.1.mono inter_subset_left, hφs.2.1.mono inter_subset_left,
        fun p hp => hφs.2.2 p hp.1⟩
    · rw [show ch x = G x from if_neg hx]
      refine ⟨⟨⟨mem_univ _, mem_chart_source ℂ (ψ x)⟩, hx⟩, ?_, ?_, fun p hp => ?_⟩
      · exact contMDiffOn_chart.comp ψ.contMDiff.contMDiffOn fun p hp => hp.1.2
      · exact ψ.symm.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm.mono fun z hz => hz.1.1)
      · exact FloerAnalysis.BP.det_mfderiv_comp_pos
          (f := ψ) (g := chartAt ℂ (ψ x)) ((ψ.contMDiff p).mdifferentiableAt (by simp))
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hp.1.2) (hψdet p (mem_univ _))
          (FloerAnalysis.det_mfderiv_chartAt_pos hp.1.2)
  have hchK : ∀ x p, p ∈ (ch x).source → p ∈ K → ch x = φ := fun x p hp hpK => by
    by_cases hx : x ∈ K
    · exact if_pos hx
    · rw [show ch x = G x from if_neg hx] at hp
      exact absurd hpK (hGs x p hp).2
  have hchB : ∀ x p, p ∈ (ch x).source → D'.inclusion p ∉ B → ch x = G x := fun x p hp hpB => by
    by_cases hx : x ∈ K
    · rw [show ch x = φ from if_pos hx] at hp
      exact absurd (interior_subset hp.2) hpB
    · exact if_neg hx
  have hallB : ∀ p, D'.inclusion p ∉ B → ∀ x x', p ∈ (ch x).source → p ∈ (ch x').source →
      DifferentiableAt ℂ (ch x' ∘ (ch x).symm) (ch x p) := fun p hp x x' hpx hpx' => by
    have hx₁ := hchB x p hpx hp
    have hx₂ := hchB x' p hpx' hp
    rw [hx₁] at hpx ⊢
    rw [hx₂] at hpx' ⊢
    set χ := chartAt ℂ (ψ x)
    set χ' := chartAt ℂ (ψ x')
    have hd : DifferentiableAt ℂ (χ' ∘ χ.symm) (χ (ψ p)) :=
      mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _)
          (by rw [χ.left_inv (hGs x p hpx).1]; exact (hGs x' p hpx').1))
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) (χ.map_source (hGs x p hpx).1)))
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show χ' (ψ (ψ.symm (χ.symm w))) = χ' (χ.symm w)
    rw [ψ.apply_symm_apply]
  have hallK : ∀ p ∈ K, ∀ x x', p ∈ (ch x).source → p ∈ (ch x').source →
      DifferentiableAt ℂ (ch x' ∘ (ch x).symm) (ch x p) := fun p hp x x' hpx hpx' => by
    rw [hchK x p hpx hp, hchK x' p hpx' hp]
    exact differentiableAt_id.congr_of_eventuallyEq (eventually_of_mem
      (φ.open_target.mem_nhds (φ.map_source (hKφ hp))) fun w hw => φ.right_inv hw)
  obtain ⟨D₁, e, h', hdiffeo, heι, hcirc, hconf⟩ :=
    exists_recharted D' ch (fun x => (hch x).1) fun x => (hch x).2
  -- the curves
  have hrange : range D₁.inclusion = range D'.inclusion := by
    rw [← e.surjective.range_comp D₁.inclusion]
    exact congrArg range (funext heι)
  have hlowM : ∀ i : Fin D'.size, D₁.lowerInM (Fin.cast h'.symm i) = D'.lowerInM i :=
    fun i => funext fun u => by
      show D₁.inclusion (D₁.lower _ u) = _
      rw [(hcirc i).1]
      exact heι _
  have huppM : ∀ i : Fin D'.size, D₁.upperInM (Fin.cast h'.symm i) = D'.upperInM i :=
    fun i => funext fun u => by
      show D₁.inclusion (D₁.upper _ u) = _
      rw [(hcirc i).2]
      exact heι _
  have hset : D'.SameCurves D₁ := by
    refine ⟨hrange, ?_, ?_⟩
    · rw [Manifold3.circleSet, Manifold3.circleSet, image_iUnion, image_iUnion,
        ← (finCongr h'.symm).surjective.iUnion_comp fun i => D₁.inclusion '' range (D₁.lower i)]
      refine iUnion_congr fun i => ?_
      rw [← range_comp, ← range_comp]
      exact congrArg range (hlowM i)
    · rw [Manifold3.circleSet, Manifold3.circleSet, image_iUnion, image_iUnion,
        ← (finCongr h'.symm).surjective.iUnion_comp fun i => D₁.inclusion '' range (D₁.upper i)]
      refine iUnion_congr fun i => ?_
      rw [← range_comp, ← range_comp]
      exact congrArg range (huppM i)
  -- the identification with the first structure
  set θ : D₀.Surface ≃ₜ D₁.Surface := ψ.toHomeomorph.symm.trans e
  have hθι : ∀ z, D₁.inclusion (θ z) = D₀.inclusion z := fun z => by
    show D₁.inclusion (e (ψ.symm z)) = _
    rw [heι, ← hψι, ψ.apply_symm_apply]
  have hθ : ∀ z, D₀.inclusion z ∉ B →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) θ z ∧ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) θ.symm (θ z) := fun z hz => by
    set p := ψ.symm z
    have hp : D'.inclusion p ∉ B := by rwa [← hψι p, ψ.apply_symm_apply]
    have hψp : ψ p = z := ψ.apply_symm_apply z
    obtain ⟨h1, h2⟩ := hconf p p (hch p).1 fun i k hi hk => hallB p hp i k hi hk
    rw [hchB p p (hch p).1 hp] at h1 h2
    set χ := chartAt ℂ (ψ p)
    have hzχ : z ∈ χ.source := hψp ▸ mem_chart_source ℂ (ψ p)
    have h2' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ (G p).symm) (χ z) := hψp ▸ h2
    refine ⟨(h2'.comp z (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hzχ)).congr_of_eventuallyEq
      ?_, ?_⟩
    · filter_upwards [χ.open_source.mem_nhds hzχ] with w hw
      show e (ψ.symm w) = e (ψ.symm (χ.symm (χ w)))
      rw [χ.left_inv hw]
    · have hχp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) χ.symm ((G p ∘ e.symm) (e p)) := by
        rw [comp_apply, e.symm_apply_apply]
        exact mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _)
          (χ.map_source (mem_chart_source ℂ (ψ p)))
      refine (MDifferentiableAt.comp (e p) (g := χ.symm) (f := G p ∘ e.symm) hχp
        h1).congr_of_eventuallyEq ?_
      filter_upwards [(ψ.continuous.comp e.symm.continuous).continuousAt.preimage_mem_nhds
        (χ.open_source.mem_nhds (x := ψ (e.symm (e p)))
          (by rw [e.symm_apply_apply]; exact mem_chart_source ℂ (ψ p)))] with w hw
      exact (χ.left_inv hw).symm
  refine ⟨D₁, h'.trans h, hdiffeo, hset, ⟨hd.1, by rw [hrange]; exact hd.2⟩,
    fun i => ⟨(hold i).1, (hold i).2.1, ?_, ?_⟩, ?_,
    j₀.trans θ.toOpenPartialHomeomorph, ?_, ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · exact (congrArg range (hlowM _)).trans (hold i).2.2.1
  · exact (congrArg range (huppM _)).trans (hold i).2.2.2
  · exact (congrArg₂ (MeetOnceInside B) (congrArg range (hlowM la))
      (congrArg range (huppM lb))).mpr hnew
  · show j₀.source ∩ _ = _
    rw [hj₀s]
    exact inter_eq_left.2 fun _ _ => mem_univ _
  · ext w
    show w ∈ univ ∩ θ.symm ⁻¹' j₀.target ↔ D₁.inclusion w ∉ B
    rw [hj₀t, univ_inter]
    show D₀.inclusion (θ.symm w) ∉ B ↔ _
    rw [← hθι, θ.apply_symm_apply]
  · show D₁.inclusion (θ (j₀ x)) = _
    rw [hθι, hj₀ι x hx.1]
  · refine StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
      (OpenPartialHomeomorph.open_source _) fun x hx => MDifferentiableAt.mdifferentiableWithinAt ?_
    have hz : D₀.inclusion (j₀ x) ∉ B := hj₀t.subset (j₀.map_source hx.1)
    exact (hθ _ hz).1.comp x (((hj₀.contMDiffAt
      (j₀.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)))
  · refine StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
      (OpenPartialHomeomorph.open_target _) fun w hw => MDifferentiableAt.mdifferentiableWithinAt ?_
    have hz : θ.symm w ∈ j₀.target := hw.2
    have h2 := (hθ _ (hj₀t.subset hz)).2
    rw [θ.apply_symm_apply] at h2
    exact ((hj₀'.contMDiffAt (j₀.open_target.mem_nhds hz)).mdifferentiableAt (by simp)).comp w h2
  -- the coordinate at the crossing
  set φ₁ := e.symm.toOpenPartialHomeomorph.trans (φ.restrOpen (interior K) isOpen_interior)
  have hφ₁ : ∀ p ∈ φ.source ∩ interior K,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.symm) (e p) ∧
        MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ φ.symm) (φ p) := fun p hp => by
    have h := hconf p p (hch p).1 fun i k hi hk => hallK p (interior_subset hp.2) i k hi hk
    rwa [hchK p p (hch p).1 (interior_subset hp.2)] at h
  refine ⟨e c, φ₁,
    { mem_source := ⟨mem_univ _, show e.symm (e c) ∈ φ.source ∩ interior K by
        rw [e.symm_apply_apply]; exact ⟨⟨hcφ, hcB⟩, hcK⟩⟩
      apply_self := show φ₀ (e.symm (e c)) = 0 by rw [e.symm_apply_apply, hφ0]
      source_subset := subset_univ _
      contMDiffOn := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
        φ₁.open_source fun w hw => ?_
      contMDiffOn_symm := StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn
        φ₁.open_target fun z hz => ?_
      mem_left_iff := fun w hw => ?_
      mem_right_iff := fun w hw => ?_ }⟩
  · have hw' : e.symm w ∈ φ.source ∩ interior K := hw.2
    have h := (hφ₁ _ hw').1
    rw [e.apply_symm_apply] at h
    exact h.mdifferentiableWithinAt
  · have h := (hφ₁ _ ((φ.restrOpen (interior K) isOpen_interior).map_target hz.1)).2
    rw [show φ ((φ.restrOpen (interior K) isOpen_interior).symm z) = z from
      (φ.restrOpen (interior K) isOpen_interior).right_inv hz.1] at h
    exact h.mdifferentiableWithinAt
  · refine Iff.trans ?_ (hax _ hw.2.1.1).1
    rw [show D₁.lower (Fin.cast (h'.trans h).symm (a (Fin.last _))) = e ∘ D'.lower la from
      (hcirc la).1, range_comp]
    exact e.image_eq_preimage_symm _ ▸ Iff.rfl
  · refine Iff.trans ?_ (hax _ hw.2.1.1).2
    rw [show D₁.upper (Fin.cast (h'.trans h).symm (b (Fin.last _))) = e ∘ D'.upper lb from
      (hcirc lb).2, range_comp]
    exact e.image_eq_preimage_symm _ ▸ Iff.rfl

end FarFloer.Sutured

end
