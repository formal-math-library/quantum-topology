/-
A twisted curve is known from its image: the homeomorphism of two sources.
-/
import Canon.Lemmas.BorderedFloer.CurveImage.Source
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveImage.Basic

/-!
# Twisted curves with the same image

Two twisted curves with the same image in `Σ × [0, 1] × ℝ` differ by a homeomorphism of their
sources that matches the projections and the three kinds of punctures.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsCurve.exists_homeomorph_of_image_eq`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.TwistedDiagram.IsCurve

open BorderedFloer.AnalyticBorderedDiagram.IsEmbeddedCurve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {X X' : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {J J' : H.StructureFamily}
  {x y x' y' : H.Generator} {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
  {Pm' Pp' E' : Set X'} {u' : X' → H.Surface} {v' : X' → ℂ}

/-- A map between sources matching both projections is continuous off the punctures. -/
theorem continuousOn_of_comp_eq (h : H.IsCurve J x y ρs Pm Pp E u v)
    (h' : H.IsCurve J' x' y' ρs' Pm' Pp' E' u' v') {φ : X → X'}
    (hm : MapsTo φ (Pm ∪ Pp ∪ E)ᶜ (Pm' ∪ Pp' ∪ E')ᶜ)
    (hφ : ∀ r ∉ Pm ∪ Pp ∪ E, u' (φ r) = u r ∧ v' (φ r) = v r) :
    ContinuousOn φ (Pm ∪ Pp ∪ E)ᶜ := by
  intro q hq
  have := h'.source.1
  have := h'.source.2
  refine le_nhds_of_unique_clusterPt fun z (hz : MapClusterPt z _ φ) => ?_
  obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 hz
  have hP : (Pm ∪ Pp ∪ E)ᶜ ∈ (U : Filter X) := hU self_mem_nhdsWithin
  have hUq : Tendsto id (U : Filter X) (𝓝 q) := hU.trans nhdsWithin_le_nhds
  have hvU : Tendsto v (U : Filter X) (𝓝 (v q)) :=
    ((h.continuous.2.mono (compl_subset_compl.2 subset_union_left)) q hq).tendsto.mono_left hU
  have hu : u' z = u q := tendsto_nhds_unique_of_eventuallyEq
    ((h'.continuous.1.tendsto z).comp hUz) ((h.continuous.1.tendsto q).comp hUq)
    (mem_of_superset hP fun r hr => (hφ r hr).1)
  have hzE : z ∉ E' := fun hz' => hq (Or.inr ((h.eq_puncture_iff q).1
    (hu.symm.trans ((h'.eq_puncture_iff z).2 hz'))))
  have hzP : z ∉ Pm' ∪ Pp' := fun hz' => by
    have hUz' : Tendsto φ (U : Filter X) (𝓝[≠] z) := tendsto_nhdsWithin_iff.2
      ⟨hUz, mem_of_superset hP fun r hr (e : φ r = z) => hm hr (e ▸ Or.inl hz')⟩
    have him : Tendsto (fun r => (v' (φ r)).im) (U : Filter X) (𝓝 (v q).im) :=
      ((Complex.continuous_im.tendsto _).comp hvU).congr'
        (mem_of_superset hP fun r hr => congrArg Complex.im (hφ r hr).2.symm)
    rcases hz' with hz' | hz'
    · exact not_tendsto_nhds_of_tendsto_atBot ((h'.tendsto.1 z hz').comp hUz') _ him
    · exact not_tendsto_nhds_of_tendsto_atTop ((h'.tendsto.2 z hz').comp hUz') _ him
  have hv : v' z = v q := tendsto_nhds_unique_of_eventuallyEq
    (((h'.continuous.2 z hzP).continuousAt
      ((h'.punctures.1.subset subset_union_left).isClosed.isOpen_compl.mem_nhds hzP)).tendsto.comp
        hUz) hvU (mem_of_superset hP fun r hr => (hφ r hr).2)
  exact h'.embedded (fun hz' => hz'.elim hzP hzE) (hm hq)
    (Prod.ext (hu.trans (hφ q hq).1.symm) (hv.trans (hφ q hq).2.symm))

/-- A puncture of a curve goes to one of the same kind. -/
theorem image_puncture_subset (h : H.IsCurve J x y ρs Pm Pp E u v)
    (h' : H.IsCurve J' x' y' ρs' Pm' Pp' E' u' v') {Φ : X ≃ₜ X'}
    (hP : Φ '' (Pm ∪ Pp ∪ E) = Pm' ∪ Pp' ∪ E') (hu : ∀ r, u' (Φ r) = u r)
    (hv : ∀ r ∉ Pm ∪ Pp ∪ E, v' (Φ r) = v r) :
    Φ '' Pm ⊆ Pm' ∧ Φ '' Pp ⊆ Pp' ∧ Φ '' E ⊆ E' := by
  have := h.source.2
  have := h'.source.2
  have hE : ∀ p, Φ p ∈ E' → p ∈ E := fun p hp =>
    (h.eq_puncture_iff p).1 ((hu p).symm.trans ((h'.eq_puncture_iff _).2 hp))
  have hpn : ∀ p, Tendsto Φ (𝓝[≠] p) (𝓝[≠] (Φ p)) := fun p => (Φ.map_punctured_nhds_eq p).le
  have hne : ∀ p : X, (𝓝[≠] p).NeBot := fun p => (Filter.frequently_true_iff_neBot _).1
    ((frequently_mem_interior p).mono fun _ _ => trivial)
  have hev : ∀ p, (fun r => (v r).im) =ᶠ[𝓝[≠] p] fun r => (v' (Φ r)).im := fun p =>
    (TopologicalSpace.eventually_notMem_of_finite h.punctures.1 p).mono fun r hr =>
      congrArg Complex.im (hv r hr).symm
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rcases (hP ▸ mem_image_of_mem Φ (.inl (.inl hp)) : Φ p ∈ Pm' ∪ Pp' ∪ E') with (hp' | hp') | hp'
    · exact hp'
    · have := hne p
      obtain ⟨r, hr, hr'⟩ := (((h.tendsto.1 p hp).congr' (hev p)).eventually_lt_atBot 0).and
        (((h'.tendsto.2 _ hp').comp (hpn p)).eventually_gt_atTop 0) |>.exists
      exact absurd (hr.trans hr') (lt_irrefl _)
    · exact absurd (hE p hp') fun hp'' =>
        Set.disjoint_left.1 h.punctures.2.2.2 (Or.inl hp) hp''
  · rintro _ ⟨p, hp, rfl⟩
    rcases (hP ▸ mem_image_of_mem Φ (.inl (.inr hp)) : Φ p ∈ Pm' ∪ Pp' ∪ E') with (hp' | hp') | hp'
    · have := hne p
      obtain ⟨r, hr, hr'⟩ := (((h.tendsto.2 p hp).congr' (hev p)).eventually_gt_atTop 0).and
        (((h'.tendsto.1 _ hp').comp (hpn p)).eventually_lt_atBot 0) |>.exists
      exact absurd (hr.trans hr') (lt_irrefl _)
    · exact hp'
    · exact absurd (hE p hp') fun hp'' =>
        Set.disjoint_left.1 h.punctures.2.2.2 (Or.inr hp) hp''
  · rintro _ ⟨p, hp, rfl⟩
    exact (h'.eq_puncture_iff _).1 ((hu p).trans ((h.eq_puncture_iff p).2 hp))

/-- **A curve is known from its image.**  Two curves with the same image differ by a
homeomorphism of the sources with the punctures filled in, which matches the projections and the
three kinds of punctures. -/
theorem exists_homeomorph_of_image_eq (h : H.IsCurve J x y ρs Pm Pp E u v)
    (h' : H.IsCurve J' x' y' ρs' Pm' Pp' E' u' v')
    (hC : (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (u' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ) :
    ∃ Φ : X ≃ₜ X', Φ '' Pm = Pm' ∧ Φ '' Pp = Pp' ∧ Φ '' E = E' ∧ (∀ q, u' (Φ q) = u q) ∧
      ∀ q ∉ Pm ∪ Pp ∪ E, v' (Φ q) = v q := by
  have := h.source.1
  have := h.source.2
  have := h'.source.1
  have := h'.source.2
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty X' := ⟨fun q => by
      obtain ⟨r, hr⟩ := (frequently_mem_interior q).exists
      obtain ⟨s, -, -⟩ := hC.symm ▸ mem_image_of_mem (fun q => (u' q, v' q))
        (h'.notMem_of_mem_interior hr : r ∈ (Pm' ∪ Pp' ∪ E')ᶜ)
      exact hX.false s⟩
    exact ⟨Homeomorph.empty, by simp [eq_empty_of_isEmpty], by simp [eq_empty_of_isEmpty],
      by simp [eq_empty_of_isEmpty], fun q => (hX.false q).elim, fun q => (hX.false q).elim⟩
  have hXne : Nonempty X' := by
    obtain ⟨r, hr⟩ := (frequently_mem_interior hX.some).exists
    obtain ⟨s, -, -⟩ := hC ▸ mem_image_of_mem (fun q => (u q, v q))
      (h.notMem_of_mem_interior hr : r ∈ (Pm ∪ Pp ∪ E)ᶜ)
    exact ⟨s⟩
  set P := Pm ∪ Pp ∪ E
  set P' := Pm' ∪ Pp' ∪ E'
  choose! f hfP hf using fun r (hr : r ∈ Pᶜ) => (hC ▸ mem_image_of_mem _ hr :
    (u r, v r) ∈ (fun q => (u' q, v' q)) '' P'ᶜ)
  choose! g hgP hg using fun r (hr : r ∈ P'ᶜ) => (hC.symm ▸ mem_image_of_mem _ hr :
    (u' r, v' r) ∈ (fun q => (u q, v q)) '' Pᶜ)
  have hgf : LeftInvOn g f Pᶜ := fun r hr =>
    h.embedded (hgP _ (hfP r hr)) hr ((hg _ (hfP r hr)).trans (hf r hr))
  have hfg : LeftInvOn f g P'ᶜ := fun r hr =>
    h'.embedded (hfP _ (hgP r hr)) hr ((hf _ (hgP r hr)).trans (hg r hr))
  have hfc := h.continuousOn_of_comp_eq h' hfP fun r hr =>
    ⟨congrArg Prod.fst (hf r hr), congrArg Prod.snd (hf r hr)⟩
  have hgc := h'.continuousOn_of_comp_eq h hgP fun r hr =>
    ⟨congrArg Prod.fst (hg r hr), congrArg Prod.snd (hg r hr)⟩
  obtain ⟨Φ, hΦf, hΦg, hΦP⟩ := TopologicalSpace.exists_homeomorph_of_compl_finite h.punctures.1
    h.hasConnectedPunctures h'.punctures.1 h'.hasConnectedPunctures hfc hfP hgc hgP hgf hfg
  have hu : ∀ r, u' (Φ r) = u r := congrFun <| Continuous.ext_on h.dense_compl_punctures
    (h'.continuous.1.comp Φ.continuous) h.continuous.1 fun r hr => by
      simpa [hΦf hr] using congrArg Prod.fst (hf r hr)
  have hv : ∀ r ∉ P, v' (Φ r) = v r := fun r hr => by
    simpa [hΦf hr] using congrArg Prod.snd (hf r hr)
  obtain ⟨hm, hp, hE⟩ := h.image_puncture_subset h' hΦP hu hv
  obtain ⟨hm', hp', hE'⟩ := h'.image_puncture_subset h (Φ := Φ.symm)
    (by rw [Homeomorph.image_symm, ← hΦP, Φ.preimage_image]) (fun r => by
      simpa using (hu (Φ.symm r)).symm) fun r hr => by
      simpa [hΦg hr] using congrArg Prod.snd (hg r hr)
  have key : ∀ {A : Set X} {A' : Set X'}, Φ.symm '' A' ⊆ A → A' ⊆ Φ '' A := fun {A A'} hA z hz =>
    ⟨Φ.symm z, hA (mem_image_of_mem _ hz), Φ.apply_symm_apply z⟩
  exact ⟨Φ, hm.antisymm (key hm'), hp.antisymm (key hp'), hE.antisymm (key hE'), hu, hv⟩

/-- The homeomorphism between two sources of one curve keeps the interior. -/
theorem mapsTo_interior (h : H.IsCurve J x y ρs Pm Pp E u v)
    (h' : H.IsCurve J' x' y' ρs' Pm' Pp' E' u' v') {Φ : X ≃ₜ X'}
    (hP : Φ '' (Pm ∪ Pp ∪ E) = Pm' ∪ Pp' ∪ E') (hv : ∀ r ∉ Pm ∪ Pp ∪ E, v' (Φ r) = v r) :
    MapsTo Φ ((𝓡∂ 2).interior X) ((𝓡∂ 2).interior X') := fun r hr => by
  have hrP := h.notMem_of_mem_interior hr
  have hrP' : Φ r ∉ Pm' ∪ Pp' ∪ E' := by
    rw [← hP, Φ.injective.mem_set_image]
    exact hrP
  rw [h'.mem_interior_iff hrP', hv r hrP]
  exact h.re_mem_Ioo hr

end BorderedFloer.Isotopy.TwistedDiagram.IsCurve
