/-
The chords and the generators of a twisted curve are known from its tautological map.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Transport
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Tautological
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveImage.Source
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.ChordsAtHeight

/-!
# The chords of a twisted curve are known from its tautological map

A twisted curve with the same image has the same punctures at the same heights, each with one
chord, so the same list of sets of chords.  So the tautological map of an embedded curve knows the
chords and the generators.

## Main results

* `BorderedFloer.Isotopy.chords_eq_of_image_eq`: the image of a curve knows the chords.
* `BorderedFloer.Isotopy.eq_of_mem_tautMaps`: the tautological map knows chords and generators.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X X' : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {u : X → H.Surface} {u' : X' → H.Surface} {v : X → ℂ} {v' : X' → ℂ}
  {J J' : H.StructureFamily} {x y x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {Pm' Pp' E' : Set X'}

/-- **The image of a curve knows the chords.** -/
theorem chords_eq_of_image_eq (h : H.IsCurve J x y ρs Pm Pp E u v)
    (h' : H.IsCurve J' x' y' ρs' Pm' Pp' E' u' v')
    (hC : (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun q => (u' q, v' q)) '' (Pm' ∪ Pp' ∪ E')ᶜ) : ρs = ρs' := by
  have := h.source.2
  have := h'.source.2
  obtain ⟨Φ, hm, hp, hE, hu, hv⟩ := h.exists_homeomorph_of_image_eq h' hC
  have hP : Φ '' (Pm ∪ Pp ∪ E) = Pm' ∪ Pp' ∪ E' := by rw [image_union, image_union, hm, hp, hE]
  have hi := h.mapsTo_interior h' hP hv
  have hP' : Φ.symm '' (Pm' ∪ Pp' ∪ E') = Pm ∪ Pp ∪ E := by
    rw [← hP, Φ.image_symm, Φ.preimage_image]
  have hv' : ∀ r ∉ Pm' ∪ Pp' ∪ E', v (Φ.symm r) = v' r := fun r hr => by
    have := hv (Φ.symm r) fun hq => hr (hP ▸ ⟨_, hq, Φ.apply_symm_apply r⟩)
    rwa [Φ.apply_symm_apply, eq_comm] at this
  have hi' := h'.mapsTo_interior h hP' hv'
  have hb : ∀ r, Φ r ∈ (𝓡∂ 2).boundary X' ↔ r ∈ (𝓡∂ 2).boundary X := fun r => by
    rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior, mem_compl_iff,
      mem_compl_iff, not_iff_not]
    exact ⟨fun hr => Φ.symm_apply_apply r ▸ hi' hr, fun hr => hi hr⟩
  -- the projection at the punctures at east infinity
  have hnot : ∀ {q}, q ∈ E → q ∈ (Pm ∪ Pp)ᶜ := fun hq hq' =>
    disjoint_left.1 h.punctures.2.2.2 hq' hq
  have hvE : ∀ q ∈ E, v' (Φ q) = v q := fun q hq => by
    have hΦq : Φ q ∈ (Pm' ∪ Pp')ᶜ := fun hq' =>
      disjoint_left.1 h'.punctures.2.2.2 hq' (hE ▸ mem_image_of_mem Φ hq)
    have hopen : IsOpen (Pm ∪ Pp)ᶜ :=
      (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
    have hopen' : IsOpen (Pm' ∪ Pp')ᶜ :=
      (h'.punctures.1.subset subset_union_left).isClosed.isOpen_compl
    have hc : ContinuousAt (v' ∘ Φ) q :=
      (h'.continuous.2.continuousAt (hopen'.mem_nhds hΦq)).comp Φ.continuous.continuousAt
    have hc' : ContinuousAt v q := h.continuous.2.continuousAt (hopen.mem_nhds (hnot hq))
    have : (𝓝[≠] q).NeBot := (Filter.frequently_true_iff_neBot _).1
      ((BorderedRiemannSurface.frequently_mem_interior q).mono fun _ _ => trivial)
    exact tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds)
      ((hc'.mono_left nhdsWithin_le_nhds).congr'
        ((TopologicalSpace.eventually_notMem_of_finite h.punctures.1 q).mono fun r hr =>
          (hv r hr).symm))
  obtain ⟨t, lab, ht, hlab, hspec⟩ := h.chords
  obtain ⟨t', lab', ht', hlab', hspec'⟩ := h'.chords
  let Ψ : E → E' := fun q => ⟨Φ q, hE ▸ mem_image_of_mem Φ q.2⟩
  have hΨ : Function.Surjective Ψ := fun r => by
    obtain ⟨q, hq, e⟩ := (hE ▸ r.2 : (r : X') ∈ Φ '' E)
    exact ⟨⟨q, hq⟩, Subtype.ext e⟩
  have key : ∀ q : E, t' (lab' (Ψ q)).1 = t (lab q).1 ∧ (lab' (Ψ q)).2 = (lab q).2 := fun q => by
    obtain ⟨e₁, c₁⟩ := hspec q
    obtain ⟨e₂, c₂⟩ := hspec' (Ψ q)
    refine ⟨by simpa using congrArg Complex.im ((e₂.symm.trans (hvE q q.2)).trans e₁), ?_⟩
    have hfun : u' ∘ Φ = u := funext hu
    refine (isSimpleCurve_of_isCurve h).eq_of_hasChord ?_ c₁
    exact Strips.HasChord.comp_openPartialHomeomorph Φ.toOpenPartialHomeomorph (fun r _ => hb r)
      (fun r _ => (congrFun hfun r).symm) (mem_univ _) c₂
  have hr : ∀ {X : Type} {E : Set X} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
      {t : Fin ρs.length → ℝ} {lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))},
      (∀ ρ ∈ ρs, ρ.Nonempty) → BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} →
      range t = range fun q : E => t (lab q).1 := by
    intro X E ρs t lab hne hlab
    refine subset_antisymm ?_ (range_comp_subset_range (fun q => (lab q).1) t)
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := hne _ (List.getElem_mem i.2)
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show (i, c) ∈ _ from hc)
    exact ⟨q, congrArg t (congrArg Prod.fst hq)⟩
  have hrange : range t = range t' := by
    rw [hr h.nonempty_chords hlab, hr h'.nonempty_chords hlab', ← hΨ.range_comp]
    exact congrArg range (funext fun q => ((key q).1).symm)
  have hlen : ρs.length = ρs'.length := by
    have := congrArg Set.ncard hrange
    rwa [ncard_range_of_injective ht.injective, ncard_range_of_injective ht'.injective,
      Nat.card_fin, Nat.card_fin] at this
  have htt : t = t' ∘ Fin.cast hlen := by
    refine (StrictMono.range_inj ht (ht'.comp (Fin.cast_strictMono hlen))).1 ?_
    rw [show t' ∘ Fin.cast hlen = t' ∘ finCongr hlen from rfl,
      (finCongr hlen).surjective.range_comp,
      hrange]
  have hfst : ∀ q : E, (lab' (Ψ q)).1 = Fin.cast hlen (lab q).1 := fun q =>
    ht'.injective ((key q).1.trans (congrFun htt _))
  refine List.ext_getElem hlen fun i hi hi' => ?_
  ext c
  constructor
  · intro hc
    obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ _ from hc)
    have := hlab'.mapsTo (mem_univ (Ψ q))
    simpa [mem_ofPred_eq, hfst q, (key q).2, hq] using this
  · intro hc
    obtain ⟨r, -, hr⟩ := hlab'.surjOn (show ((⟨i, hi'⟩ : Fin ρs'.length), c) ∈ _ from hc)
    obtain ⟨q, rfl⟩ := hΨ r
    have := hlab.mapsTo (mem_univ q)
    have e₁ : ((lab q).1 : ℕ) = i := by
      simpa [hr] using (congrArg Fin.val (hfst q)).symm
    have e₂ : (lab q).2 = c := by rw [← (key q).2, hr]
    simpa [mem_ofPred_eq, e₁, e₂] using this

/-- **The tautological map knows chords and generators.** -/
theorem eq_of_mem_tautMaps {n n' : H.Surface → ℤ}
    {w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : w ∈ tautMaps H J x y n ρs) (h' : w ∈ tautMaps H J' x' y' n' ρs') :
    ρs = ρs' ∧ x = x' ∧ y = y' := by
  obtain ⟨-, X, _, _, Pm, Pp, E, u, v, hc, hw⟩ := h
  obtain ⟨-, X', _, _, Pm', Pp', E', u', v', hc', hw'⟩ := h'
  have hC := (graph_eq_image hc hw).symm.trans (graph_eq_image hc' hw')
  obtain ⟨Φ, hm, hp, -, hu, -⟩ := hc.exists_homeomorph_of_image_eq hc' hC
  have key : ∀ S : Set X, u' '' (Φ '' S) = u '' S := fun S => by
    rw [image_image]
    exact image_congr fun q _ => hu q
  refine ⟨chords_eq_of_image_eq hc hc' hC, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [← hc.asymptotic.1.2, ← hc'.asymptotic.1.2, ← hm, key]
  · rw [← hc.asymptotic.2.2, ← hc'.asymptotic.2.2, ← hp, key]

end BorderedFloer.Isotopy
