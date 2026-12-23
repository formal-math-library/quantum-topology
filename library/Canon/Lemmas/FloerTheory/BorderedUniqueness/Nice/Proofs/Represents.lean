/-
The bordered diagrams of the stages represent the manifold of the diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.PantsNull
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Bordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.ProperDisc

/-!
# Stages and the represented manifold

A diagram of a bordered manifold maps the side of the diagram into its β-handlebody, where its
β-circles bound discs, so they are the free circles of a stage.  The circles of every stage for
this map are null homotopic there, so they bound proper discs, and the bordered diagram of the
stage represents the same manifold.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.exists_isFreeSystem_of_represents`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing BorderedFloer.AnalyticDiagramTest

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

universe u

attribute [local implicit_reducible] cappedFrame

variable {H : AnalyticBorderedDiagram torusCircle} {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : torusCircle.Surface → Y}

/-- **The stages of a represented manifold.**  There is a stage for a map into the β-handlebody,
and the bordered diagram of every stage for this map represents the manifold. -/
theorem exists_isFreeSystem_of_represents (hH : H.Represents o φ) :
    ∃ (Hβ : Set Y) (Θ : C(outer H, Hβ)) (b : Fin H.genus → Circle → Capped H),
      IsFreeSystem b Θ ∧ ∀ b' (hb' : IsFreeSystem b' Θ), hb'.bordered.Represents o φ := by
  obtain ⟨hφ, e, Hα, Hβ, turn, hreg, hemb, hturn, hcont, hun, hint, ⟨hαb, hβb⟩, ⟨fβ, hfβ⟩, hfα,
    hdβ, hdα, hdarc, hco⟩ := hH
  set S : Set Y :=
    e '' {H.puncture}ᶜ ∪ range fun t => φ (PointedMatchedCircle.Surface.markedCircle torusCircle t)
  set disc : Set Y := φ '' PointedMatchedCircle.Surface.markedDisc torusCircle
  have hec : ContinuousOn e {H.puncture}ᶜ :=
    continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have heinj : InjOn e {H.puncture}ᶜ := injOn_iff_injective.2 hemb.injective
  have hmemS : ∀ {x}, x ≠ H.puncture → e x ∈ S := fun hx => .inl (mem_image_of_mem e hx)
  have hback : ∀ z ∈ outer H, (right cap H).symm z ≠ H.puncture := by
    rintro _ ⟨y, hy, rfl⟩ hp
    rw [(right cap H).left_inv (outside_subset_source H hy)] at hp
    exact hy (hp ▸ image_mono ball_subset_closedBall (puncture_mem H (by norm_num)))
  let Θ : C(outer H, Hβ) :=
    ⟨fun z => ⟨e ((right cap H).symm z), (hint.ge (hmemS (hback z z.2))).2⟩,
      (hec.comp_continuous (((right cap H).continuousOn_symm.mono (image_subset_iff.2 fun _ hy =>
        (right cap H).map_source (outside_subset_source H hy))).domRestrict)
          fun z => hback z z.2).subtype_mk _⟩
  have hbeta : ∀ j t, H.beta j t ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ := fun j t =>
    notMem_disc H (beta_notMem H j t) (closedBall_subset_ball (by norm_num))
  set b : Fin H.genus → Circle → Capped H := fun j => right cap H ∘ H.beta j
  have hout : ∀ j t, b j t ∈ outer H := fun j t => mem_image_of_mem _ (hbeta j t)
  have hpre : ∀ j t, (right cap H).symm (b j t) = H.beta j t := fun j t =>
    (right cap H).left_inv (outside_subset_source H (hbeta j t))
  refine ⟨Hβ, Θ, b, ?_, fun b' hb' => ?_⟩
  · refine
      { isSmoothEmbedding := fun j => (upperCircle_spec cap H).1 (.inr j)
        disjoint := fun j j' hjj => (upperCircle_spec cap H).2 (Sum.inr_injective.ne hjj)
        mem_outer := hout
        crosses := fun i j => crosses cap H i (.inr j)
        isPreconnected := ?_
        nullhomotopic := fun j => ?_ }
    · have hrange : (⋃ j, range (b j)) = right cap H '' H.betaSet :=
        (iUnion_congr fun j => range_comp (right cap H) (H.beta j)).trans (image_iUnion).symm
      have himage : outer H \ (⋃ j, range (b j)) =
          right cap H '' ((H.endChart.symm '' closedBall 0 (1 / 2))ᶜ \ H.betaSet) := by
        rw [hrange, outer]
        exact (((right cap H).injOn.mono (outside_subset_source H)).image_sdiff_subset
          (iUnion_subset fun j => range_subset_iff.2 (hbeta j))).symm
      rw [himage]
      exact (isPreconnected_outer H (betaSet_radial H) H.connected.2.isPreconnected).image _
        ((right cap H).continuousOn.mono fun _ hy => outside_subset_source H hy.1)
    · -- the loop runs along the rim of the disc of the β-circle
      obtain ⟨F, hF, hFr, -, hFb⟩ := hdβ j
      let G : C(closedBall (0 : ℂ) 1, Hβ) :=
        ⟨fun z => ⟨F z, hFr (mem_range_self z)⟩, hF.continuous.subtype_mk _⟩
      have hGe : IsEmbedding (G.comp Circle.toClosedBall) :=
        (hF.codRestrict Hβ fun z => hFr (mem_range_self z)).comp
          (Continuous.isClosedEmbedding Circle.toClosedBall.continuous fun u v h =>
            Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)).isEmbedding
      obtain ⟨f, hf⟩ := exists_eq_comp_of_range_subset (δ := Θ.comp
        ⟨fun t => ⟨b j t, hout j t⟩,
          ((upperCircle_spec cap H).1 (.inr j)).isEmbedding.continuous.subtype_mk _⟩) hGe <| by
        rintro _ ⟨t, rfl⟩
        obtain ⟨z, hz, hzx⟩ := hFb.ge (mem_image_of_mem e (mem_range_self t))
        refine ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext ?_⟩
        show F _ = e ((right cap H).symm (b j t))
        rw [hpre, ← hzx]
        exact congrArg F (Subtype.ext rfl)
      exact hf ▸ ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2
        ⟨G, fun u => rfl⟩).comp_left f
  refine ⟨hφ, e, Hα, Hβ, turn, hreg, hemb, hturn, ?_, hun, hint, ⟨hαb, hβb⟩, ⟨fβ, hfβ⟩, hfα,
    fun j => ?_, hdα, hdarc, hco⟩
  · have hmaps : MapsTo (fun v : ℝ × ℝ => (v.1, 1 / 2 * v.2)) (Icc 0 1 ×ˢ Ico 0 1)
        (Icc 0 1 ×ˢ Ico 0 1) := fun v hv =>
      ⟨hv.1, mul_nonneg (by norm_num) hv.2.1, by linarith [hv.2.1, hv.2.2]⟩
    refine (hcont.comp (by fun_prop) hmaps).congr fun v _ => ?_
    show _ = (if (1 / 2 : ℝ) * v.2 = 0 then _ else _)
    simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
      Complex.ofReal_mul, mul_assoc]
    split_ifs
    · rfl
    · refine congrArg e ((H.shrunkChart_symm_apply (r := 1 / 2) (by norm_num) _).trans
        (congrArg _ ?_))
      push_cast
      ring
  have hne : ∀ t, pulled b' j t ≠ H.puncture := fun t => hback _ (hb'.mem_outer j t)
  let γ : C(Circle, Hβ) := Θ.comp ⟨fun t => ⟨b' j t, hb'.mem_outer j t⟩,
    (hb'.isSmoothEmbedding j).isEmbedding.continuous.subtype_mk _⟩
  have hγi : Injective γ := fun t t' he => (hb'.pulled_circles.1 j).1.isEmbedding.injective
    (heinj (hne t) (hne t') (congrArg Subtype.val he))
  obtain ⟨F, hF, hFr, hFm, hFγ⟩ := exists_properDisc fβ hfβ
    (γ.continuous.isClosedEmbedding hγi).isEmbedding (fun u => .inl (hmemS (hne u)))
    (hb'.nullhomotopic j)
  refine ⟨F, hF, hFr, hFm, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h := hFγ z ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ rfl
    exact h ▸ mem_image_of_mem e (mem_range_self _)
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Circle.toClosedBall t, Circle.norm_coe t, hFγ _ t rfl⟩

end FloerTheory.BorderedUniqueness.Nice
