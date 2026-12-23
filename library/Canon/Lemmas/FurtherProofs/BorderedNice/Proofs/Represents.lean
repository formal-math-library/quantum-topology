/-
The bordered diagrams of the stages represent the manifold of the diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.PantsNull
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Bordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.ProperDisc

/-!
# Stages and the represented manifold

The β-circles of a diagram are the free circles of a stage.  A diagram of a bordered manifold maps
the side of the diagram into its β-handlebody, where its β-circles bound discs.  Fingers keep them
null homotopic there, so the circles of every stage reached from them bound proper discs, and the
bordered diagram of the stage represents the same manifold.

## Main results

* `FurtherProofs.BorderedNice.isFreeSystem_betaFamily`: the first stage.
* `FurtherProofs.BorderedNice.represents_bordered`: the represented manifold.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice

noncomputable section

namespace FurtherProofs.BorderedNice

universe u

attribute [local implicit_reducible] cappedFrame

variable {k : ℕ} {Z : PointedMatchedCircle k} (C : AnalyticBorderedDiagram Z.reverse)
  (H : AnalyticBorderedDiagram Z) {γ : Fin C.genus → Circle → Capped C H}

/-- The β-circles of the diagram in the capped surface. -/
def betaFamily (j : Fin H.genus) : Circle → Capped C H :=
  right C H ∘ H.beta j

variable {C H}

/-- The β-circles are outside the closed disc of radius `1/2`. -/
theorem beta_mem_compl (j : Fin H.genus) (t : Circle) :
    H.beta j t ∈ (H.endChart.symm '' closedBall 0 (1 / 2))ᶜ :=
  notMem_disc H (beta_notMem H j t) (closedBall_subset_ball (by norm_num))

/-- **The β-circles of a diagram are a stage.** -/
theorem isFreeSystem_betaFamily (hγ : IsCapSystem C H γ) :
    IsFreeSystem γ (betaFamily C H) (betaFamily C H) where
  isCapSystem := hγ
  isSmoothEmbedding j := (upperCircle_spec C H).1 (.inr j)
  disjoint _ _ hjj := (upperCircle_spec C H).2 (Sum.inr_injective.ne hjj)
  mem_outer j t := mem_image_of_mem _ (beta_mem_compl j t)
  crosses i j := crosses C H i (.inr j)
  isPreconnected := by
    have hrange : (⋃ j, range (betaFamily C H j)) = right C H '' H.betaSet :=
      (iUnion_congr fun j => range_comp (right C H) (H.beta j)).trans (image_iUnion).symm
    have himage : outer C H \ (⋃ j, range (betaFamily C H j)) =
        right C H '' ((H.endChart.symm '' closedBall 0 (1 / 2))ᶜ \ H.betaSet) := by
      rw [hrange, outer]
      exact (((right C H).injOn.mono (outside_subset_source C H)).image_sdiff_subset
        (iUnion_subset fun j => range_subset_iff.2 (beta_mem_compl j))).symm
    rw [himage]
    exact (isPreconnected_outer H (betaSet_radial H) H.connected.2.isPreconnected).image _
      ((right C H).continuousOn.mono fun _ hy => outside_subset_source C H hy.1)
  reached := .refl

/-- Circles on the side of the diagram that are null homotopic after a map. -/
def IsNull {T : Type*} [TopologicalSpace T] (Θ : C(outer C H, T))
    (b : Fin H.genus → Circle → Capped C H) : Prop :=
  ∃ (hm : ∀ j t, b j t ∈ outer C H) (hc : ∀ j, Continuous (b j)),
    ∀ j, (Θ.comp ⟨fun t => ⟨b j t, hm j t⟩, (hc j).subtype_mk _⟩).Nullhomotopic

/-- After a finger circles are still null homotopic. -/
theorem IsNull.of_isFinger {T : Type*} [TopologicalSpace T] {Θ : C(outer C H, T)}
    {b b' : Fin H.genus → Circle → Capped C H} (hb : IsNull Θ b) (hf : IsFinger b b') :
    IsNull Θ b' := by
  obtain ⟨hm, hc, hn⟩ := hb
  obtain ⟨c, Φ, K, -, -, hco, -, -, hKc, hΦ, h0, hout, hΦb⟩ := hf
  obtain rfl : b' = fun j => Φ 1 ∘ b j := funext hΦb
  have hmem : ∀ t j s, Φ t (b j s) ∈ outer C H := fun t j s =>
    IsFreeSystem.apply_mem Φ (hKc.trans hco) hout t (hm j s)
  refine ⟨hmem 1, fun j => (Φ 1).continuous.comp (hc j), fun j => ?_⟩
  obtain ⟨y, hy⟩ := hn j
  refine ⟨y, ?_⟩
  let F : ContinuousMap.Homotopy
      (Θ.comp ⟨fun s => ⟨b j s, hm j s⟩, (hc j).subtype_mk _⟩)
      (Θ.comp ⟨fun s => ⟨Φ 1 (b j s), hmem 1 j s⟩,
        ((Φ 1).continuous.comp (hc j)).subtype_mk _⟩) :=
    { toContinuousMap := Θ.comp ⟨fun p : unitInterval × Circle =>
          ⟨Φ (p.1 : ℝ) (b j p.2), hmem _ j p.2⟩,
        (hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          ((hc j).comp continuous_snd))).subtype_mk _⟩
      map_zero_left := fun s => congrArg Θ (Subtype.ext (h0 _))
      map_one_left := fun s => rfl }
  exact (ContinuousMap.Homotopic.symm ⟨F⟩).trans hy

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- **The diagrams of all stages reached from the β-circles represent the same manifold.** -/
theorem represents_bordered {b' : Fin H.genus → Circle → Capped C H}
    (hb' : IsFreeSystem γ (betaFamily C H) b') (hH : H.Represents o φ) :
    hb'.bordered.Represents o φ := by
  obtain ⟨hφ, e, Hα, Hβ, turn, hreg, hemb, hturn, hcont, hun, hint, ⟨hαb, hβb⟩, ⟨fβ, hfβ⟩, hfα,
    hdβ, hdα, hdarc, hco⟩ := hH
  set S : Set Y :=
    e '' {H.puncture}ᶜ ∪ range fun t => φ (PointedMatchedCircle.Surface.markedCircle Z t)
  set disc : Set Y := φ '' PointedMatchedCircle.Surface.markedDisc Z
  have hec : ContinuousOn e {H.puncture}ᶜ :=
    continuousOn_iff_continuous_domRestrict.2 hemb.continuous
  have heinj : InjOn e {H.puncture}ᶜ := injOn_iff_injective.2 hemb.injective
  have hmemS : ∀ {x}, x ≠ H.puncture → e x ∈ S := fun hx => .inl (mem_image_of_mem e hx)
  have hback : ∀ z ∈ outer C H, (right C H).symm z ≠ H.puncture := by
    rintro _ ⟨y, hy, rfl⟩ hp
    rw [(right C H).left_inv (outside_subset_source C H hy)] at hp
    exact hy (hp ▸ image_mono ball_subset_closedBall (puncture_mem H (by norm_num)))
  let Θ : C(outer C H, Hβ) :=
    ⟨fun z => ⟨e ((right C H).symm z), (hint.ge (hmemS (hback z z.2))).2⟩,
      (hec.comp_continuous (((right C H).continuousOn_symm.mono (image_subset_iff.2 fun _ hy =>
        (right C H).map_source (outside_subset_source C H hy))).domRestrict)
          fun z => hback z z.2).subtype_mk _⟩
  have hnull : IsNull Θ b' := by
    refine hb'.reached.rec ?_ fun _ s ih => ih.of_isFinger s
    refine ⟨fun j t => mem_image_of_mem _ (beta_mem_compl j t),
      fun j => ((upperCircle_spec C H).1 (.inr j)).isEmbedding.continuous, fun j => ?_⟩
    -- the loop runs along the rim of the disc of the β-circle
    obtain ⟨F, hF, hFr, -, hFb⟩ := hdβ j
    let G : C(closedBall (0 : ℂ) 1, Hβ) :=
      ⟨fun z => ⟨F z, hFr (mem_range_self z)⟩, hF.continuous.subtype_mk _⟩
    have hGe : IsEmbedding (G.comp Circle.toClosedBall) :=
      (hF.codRestrict Hβ fun z => hFr (mem_range_self z)).comp
        (Continuous.isClosedEmbedding Circle.toClosedBall.continuous fun u v h =>
          Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) h)).isEmbedding
    obtain ⟨f, hf⟩ := exists_eq_comp_of_range_subset (δ := Θ.comp
      ⟨fun t => ⟨betaFamily C H j t, mem_image_of_mem _ (beta_mem_compl j t)⟩,
        ((upperCircle_spec C H).1 (.inr j)).isEmbedding.continuous.subtype_mk _⟩) hGe <| by
      rintro _ ⟨t, rfl⟩
      obtain ⟨z, hz, hzx⟩ := hFb.ge (mem_image_of_mem e (mem_range_self t))
      refine ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext ?_⟩
      show F _ = e ((right C H).symm (right C H (H.beta j t)))
      rw [(right C H).left_inv (outside_subset_source C H (beta_mem_compl j t)), ← hzx]
      exact congrArg F (Subtype.ext rfl)
    exact hf ▸ ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨G, fun u => rfl⟩).comp_left f
  obtain ⟨_, _, hnull⟩ := hnull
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
  let c : C(Circle, Hβ) := Θ.comp ⟨fun t => ⟨b' j t, hb'.mem_outer j t⟩,
    (hb'.isSmoothEmbedding j).isEmbedding.continuous.subtype_mk _⟩
  have hci : Injective c := fun t t' he => (hb'.pulled_circles.1 j).1.isEmbedding.injective
    (heinj (hne t) (hne t') (congrArg Subtype.val he))
  obtain ⟨F, hF, hFr, hFm, hFc⟩ := FloerTheory.BorderedUniqueness.exists_properDisc fβ hfβ
    (c.continuous.isClosedEmbedding hci).isEmbedding (fun u => .inl (hmemS (hne u)))
    (hnull j)
  refine ⟨F, hF, hFr, hFm, subset_antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h := hFc z ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩ rfl
    exact h ▸ mem_image_of_mem e (mem_range_self _)
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Circle.toClosedBall t, Circle.norm_coe t, hFc _ t rfl⟩

end FurtherProofs.BorderedNice
