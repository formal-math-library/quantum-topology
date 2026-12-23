/-
Dots moved along the facets of foams.
-/
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedLineMove
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.FurtherTheorems.DottedFoams.DottedFoam

/-!
# Dots moved along facets

A point of a set which looks like a subspace near it is moved to each point of the set near it by a
family of diffeomorphisms that keep the set.  So a dot of a foam is moved along its facet by an
isotopy.  On the cylinder of a web it is moved to every place over its edge.

## Main results

* `FurtherTheorems.DottedFoams.exists_isSupportedFamily_keep`: points of a connected part of a set.
* `FurtherTheorems.DottedFoams.isIsotopic_of_isEdgeDot`: the place of the dot over an edge.
-/

open Set Filter InstantonWeb Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K O A : Set E} {L : Submodule ℝ E} {x y : E}

/-- A point at which a set looks like a subspace is moved to each point of the set near it by a
family that keeps the set. -/
private theorem eventually_exists_isSupportedFamily_keep (hO : IsOpen O) (hx : x ∈ O)
    (h : HasLocalModel K x L) : ∀ᶠ y in 𝓝[K] x, ∃ Θ, IsSupportedFamily O Θ ∧
      (∀ t z, Θ t z ∈ K ↔ z ∈ K) ∧ Θ 1 x = y := by
  obtain ⟨φ, hxφ, h0, hs, ht, hK⟩ := h
  let G : Set E := φ.target ∩ φ.symm ⁻¹' O
  have hG : IsOpen G := φ.symm.isOpen_inter_preimage hO
  have h0s : φ.symm 0 = x := h0 ▸ φ.left_inv hxφ
  have h0G : (0 : E) ∈ G := ⟨h0 ▸ φ.map_source hxφ, by rwa [mem_preimage, h0s]⟩
  have h1 := eventually_exists_isSupportedFamily_add hG h0G
  rw [← h0] at h1
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((φ.continuousAt hxφ).eventually h1), eventually_nhdsWithin_of_eventually_nhds
    (φ.open_source.mem_nhds hxφ)] with y hyK ⟨Θ, hΘ, hΘ1, hΘv⟩ hy
  rw [h0, zero_add] at hΘ1
  have hd {f : E → E} {U : Set E} {z : E} (hU : IsOpen U) (hz : z ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
      DifferentiableAt ℝ f z := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj hG (ht.mono inter_subset_left)
    (φ.symm.injOn.mono inter_subset_left) fun z hz => by
      rw [← mfderiv_eq_fderiv]
      refine bijective_mfderiv_of_leftInverse (g := φ)
        (hd φ.open_target hz.1 ht).mdifferentiableAt
        (hd φ.open_source (φ.map_target hz.1) hs).mdifferentiableAt ?_ rfl
      filter_upwards [φ.open_target.mem_nhds hz.1] with w hw using φ.right_inv hw
  have hKG {w : E} (hw : w ∈ G) : φ.symm w ∈ K ↔ w ∈ L := by
    rw [hK _ (φ.map_target hw.1), φ.right_inv hw.1]
    rfl
  refine ⟨R, hR.mono (image_subset_iff.2 inter_subset_right), fun t z => ?_, ?_⟩
  · by_cases hz : z ∈ φ.symm '' G
    · obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨a, ha⟩ := hΘv t w
      rw [hRΘ t w hw, hKG (hΘ.mapsTo t hw), hKG hw, ha]
      exact L.add_mem_iff_left (L.smul_mem a ((hK y hy).1 hyK))
    · rw [hR.eq_of_notMem t hz]
  · have h2 := hRΘ 1 0 h0G
    rwa [h0s, hΘ1, φ.left_inv hy] at h2

/-- **Points of a connected part** of a set which looks like a subspace there are moved to each
other by families that keep the set. -/
theorem exists_isSupportedFamily_keep (hO : IsOpen O) (hA : IsPreconnected A) (hAO : A ⊆ O)
    (hAK : A ⊆ K) (h : ∀ x ∈ A, HasLocalModel K x L) (hx : x ∈ A) (hy : y ∈ A) :
    ∃ Θ, IsSupportedFamily O Θ ∧ (∀ t z, Θ t z ∈ K ↔ z ∈ K) ∧ Θ 1 x = y := by
  refine hA.induction₂' (fun a b => ∃ Θ, IsSupportedFamily O Θ ∧ (∀ t z, Θ t z ∈ K ↔ z ∈ K) ∧
    Θ 1 a = b) (fun a ha => ?_) (fun a b c _ _ _ ⟨Θ, hΘ, hK, hab⟩ ⟨Θ', hΘ', hK', hbc⟩ =>
      ⟨fun t z => Θ' t (Θ t z), hΘ'.comp hΘ, fun t z => (hK' t _).trans (hK t z),
        by simp only [hab, hbc]⟩) hx hy
  filter_upwards [nhdsWithin_mono a hAK (eventually_exists_isSupportedFamily_keep hO (hAO ha)
    (h a ha))] with b ⟨Θ, hΘ, hK, hab⟩
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  exact ⟨⟨Θ, hΘ, hK, hab⟩, Θ', hΘ', fun t z => by rw [← hK t, (hinv t z).2],
    hab ▸ (hinv 1 a).1⟩

/-- The plane of a facet. -/
private def facetPlane : Submodule ℝ SpaceTime where
  carrier := facetModel
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' h h' := ⟨by simp [h.1, h'.1], by simp [h.2, h'.2]⟩
  smul_mem' r _ h := ⟨by simp [h.1], by simp [h.2]⟩

variable {K₀ K₁ : Web}

/-- **A dot moved along its facet:** a foam with one dot is isotopic to the same foam with one dot
in another place, if the two are joined by a connected set of points of facets. -/
theorem isIsotopic_of_dots_eq_singleton {F F' : DottedFoam K₀ K₁} (h : F.foam = F'.foam)
    {A : Set SpaceTime} (hA : IsPreconnected A) (hAF : ∀ q ∈ A, q.1 ∈ Ioo 0 1 ∧
      q ∈ F.foam.carrier ∧ HasLocalModel F.foam.carrier q facetModel) {q q' : SpaceTime}
    (hq : q ∈ A) (hq' : q' ∈ A) (hd : F.dots = {q}) (hd' : F'.dots = {q'}) : F.IsIsotopic F' := by
  have hO : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hs : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ Foam.slab :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  obtain ⟨Θ, hΘ, hF, h1⟩ := exists_isSupportedFamily_keep (L := facetPlane) hO hA
    (fun r hr => ⟨(hAF r hr).1, mem_univ _⟩) (fun r hr => (hAF r hr).2.1)
      (fun r hr => (hAF r hr).2.2) hq hq'
  obtain ⟨Θ', hΘ', hi⟩ := hΘ.exists_inverse
  have hm {Ξ : ℝ → SpaceTime → SpaceTime} (hΞ : IsSupportedFamily (Ioo 0 1 ×ˢ univ) Ξ) (s : ℝ) :
      MapsTo (Ξ s) Foam.slab Foam.slab := fun r hr => by
    by_cases hr' : r ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)
    · exact hs (hΞ.mapsTo s hr')
    · rwa [hΞ.eq_of_notMem s hr']
  refine ⟨fun p => Θ p.1 p.2, fun p => Θ' p.1 p.2, hΘ.1.contDiffOn, hΘ'.1.contDiffOn,
    fun s => ⟨hm hΘ s, hm hΘ' s, fun r _ => ⟨(hi s r).1, (hi s r).2, fun hr => ?_⟩⟩,
    fun r _ => hΘ.2.1 r, ?_, ?_⟩
  · exact hΘ.eq_of_notMem s fun h => hr.elim h.1.1.ne' h.1.2.ne
  · rw [← h]
    exact Subset.antisymm (image_subset_iff.2 fun r hr => (hF 1 r).2 hr) fun r hr =>
      ⟨Θ' 1 r, (hF 1 _).1 (by rwa [(hi 1 r).2]), (hi 1 r).2⟩
  · rw [hd, hd', image_singleton]
    exact congrArg _ h1

/-- **The place of the dot over an edge** does not matter: the cylinders with one dot over the edge
are isotopic. -/
theorem isIsotopic_of_isEdgeDot {K : Web} {e : K.Edge} {F F' : DottedFoam K K}
    (hF : F.IsEdgeDot e) (hF' : F'.IsEdgeDot e) : F.IsIsotopic F' := by
  obtain ⟨hc, q, hq, hd⟩ := hF
  obtain ⟨hc', q', hq', hd'⟩ := hF'
  have h0 : q.1 ∈ Ioo 0 1 := (F.isFacetPoint q (by simp [hd])).imp_right And.left
  have h1 : q'.1 ∈ Ioo 0 1 := (F'.isFacetPoint q' (by simp [hd'])).imp_right And.left
  have he : IsPreconnected e.points := points_eq e hq ▸ isPreconnected_connectedComponentIn
  refine isIsotopic_of_dots_eq_singleton (hc.trans hc'.symm) (isPreconnected_Ioo.prod he)
    (fun r hr => ?_) (mk_mem_prod h0 hq) (mk_mem_prod h1 hq') hd hd'
  have h2 : r.2 ∈ K.carrier \ K.vertices :=
    connectedComponentIn_subset _ _ (points_eq e hq ▸ hr.2)
  exact ⟨hr.1, hc ▸ ⟨Ioo_subset_Icc_self hr.1, h2.1⟩, hc ▸ cylinder_facet h2 hr.1⟩

end FurtherTheorems.DottedFoams
