import Canon.Lemmas.GromovWitten.PointSurface.NodesFinite
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Components

/-!
# The places over a point of a nodal curve

The branches of a nodal curve at a closed point are the places of its components with centre at the
point. There are at most two, and rational functions on the components with the same value at all of
them are a regular function near the point.

## Main results

* `GromovWitten.encard_branchesAt_le`: there are at most two places.
* `GromovWitten.exists_section_of_branchesAt`: functions with one value at them are regular.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet IsLocalRing
open FurtherNotions.StableMap

noncomputable section

namespace GromovWitten

section Component

variable {C E : Scheme.{0}} [IsIntegral E] (i : E ⟶ C) {x : C} (h : i (genericPoint E) ⤳ x)

/-- The restriction of the functions at a point to a component through it, as rational functions. -/
def restrictToComponent : C.presheaf.stalk x ⟶ E.functionField :=
  C.presheaf.stalkSpecializes h ≫ i.stalkMap (genericPoint E)

theorem restrictToComponent_apply (y : E) (h : i (genericPoint E) ⤳ i y)
    (a : C.presheaf.stalk (i y)) :
    restrictToComponent i h a = algebraMap (E.presheaf.stalk y) E.functionField (i.stalkMap y a) :=
  congr($(i.stalkSpecializes_stalkMap _ _ (genericPoint_specializes y)) a)

theorem restrictToComponent_germ {U : C.Opens} (hx : x ∈ U) (s : Γ(C, U)) [Nonempty (i ⁻¹ᵁ U)] :
    restrictToComponent i h (C.presheaf.germ U x hx s) =
      E.germToFunctionField (i ⁻¹ᵁ U) (i.app U s) := by
  have h1 : C.presheaf.germ U x hx ≫ restrictToComponent i h =
      i.app U ≫ E.germToFunctionField (i ⁻¹ᵁ U) := by
    rw [restrictToComponent, C.presheaf.germ_stalkSpecializes_assoc, i.germ_stalkMap]
  exact congr($h1 s)

/-- The functions that vanish on a component are its generic point. -/
theorem fromSpecStalk_ker_restrictToComponent :
    C.fromSpecStalk x ⟨RingHom.ker (restrictToComponent i h).hom, RingHom.ker_isPrime _⟩ =
      i (genericPoint E) := by
  have h1 : Spec.map (restrictToComponent i h) ≫ C.fromSpecStalk x =
      E.fromSpecStalk (genericPoint E) ≫ i := by
    rw [restrictToComponent, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]
  let b : Spec E.functionField := closedPoint E.functionField
  have h2 := congr($h1 b)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] at h2
  refine Eq.trans (congrArg _ (PrimeSpectrum.ext ?_)) h2
  exact congrArg (Ideal.comap _) (maximalIdeal_eq_bot (R := E.functionField)).symm

end Component

/-- The preimage of a closed point is a closed point. -/
theorem isClosed_singleton_of_apply {C E : Scheme.{0}} (i : E ⟶ C) [IsClosedImmersion i] {y : E}
    (hy : IsClosed {i y}) : IsClosed {y} := by
  have h := hy.preimage i.continuous
  rwa [← Set.image_singleton, Set.preimage_image_eq _ i.isEmbedding.injective] at h

variable {C : Scheme.{0}} {p : C ⟶ Spec (.of ℂ)} [IsProper p] (hp : ∀ x, HasAxesChart p x)
  {E : irreducibleComponents C → Scheme.{0}} [∀ Z, IsIntegral (E Z)] {i : ∀ Z, E Z ⟶ C}
  [∀ Z, IsClosedImmersion (i Z)] (hi : ∀ Z, Set.range (i Z) = Z)

include hp hi

/-- **There are at most two places over a closed point.** -/
theorem encard_branchesAt_le {x : C} (hx : IsClosed {x}) : (branchesAt p i x).encard ≤ 2 := by
  have hi' Z : Set.range (i Z) ∈ irreducibleComponents C := hi Z ▸ Z.2
  have hcl {Z} {y : E Z} (hy : i Z y = x) : IsClosed {y} :=
    isClosed_singleton_of_apply (i Z) (hy ▸ hx)
  by_cases h : ∃ Z, ∃ y : E Z, i Z y = x ∧ y ∉ specialPoints (i Z)
  · obtain ⟨Z, y, rfl, hy⟩ := h
    have hn := (isNodalCurve_component (i Z) hp (hi' Z)).isNodalAt y (hcl rfl)
    let _ := functionFieldAlgebra (i Z ≫ p)
    refine (Set.encard_le_encard fun b hb => ?_).trans
      ((Set.encard_image_le (Sigma.mk Z) (placesAt _ y)).trans hn.encard_le)
    obtain ⟨Z', v⟩ := b
    obtain ⟨y', hy', hb⟩ := hb
    obtain rfl : Z' = Z := by_contra fun h => hy ⟨Z', Z'.2, fun h' =>
      h (Subtype.ext (h'.trans (hi Z))), hi Z' ▸ ⟨y', hy'⟩⟩
    obtain rfl := (i Z').isEmbedding.injective hy'
    exact ⟨v, hb, rfl⟩
  · push Not at h
    obtain ⟨V, _, _, _, r, hr⟩ := exists_isBranches (hp x) hx
    let W (j : Fin 2) : Set C :=
      closure {C.fromSpecStalk x ⟨RingHom.ker (r j), RingHom.ker_isPrime _⟩}
    have h1 : Set.InjOn (fun b => (b.1 : Set C)) (branchesAt p i x) := by
      rintro ⟨Z, v⟩ ⟨y, rfl, hv⟩ ⟨Z', v'⟩ ⟨y', hy', hv'⟩ hZ
      obtain rfl : Z = Z' := Subtype.ext hZ
      obtain rfl := (i Z).isEmbedding.injective hy'
      have := ((isDiscreteValuationRing_or (i Z) hp (hi' Z) (hcl rfl)).resolve_right fun h' =>
        h'.1 (h Z _ rfl)).1
      exact congrArg (Sigma.mk Z) (subsingleton_placesAt _ _ hv hv')
    have h2 : Set.MapsTo (fun b => (b.1 : Set C)) (branchesAt p i x) (Set.range W) := by
      rintro b ⟨y, hy, -⟩
      obtain ⟨q, hq, hqZ⟩ := exists_closure_fromSpecStalk_eq (x := x) b.1.2 (hi b.1 ▸ ⟨y, hy⟩)
      obtain ⟨j, hj⟩ := hr.minimalPrimes_eq.le hq
      exact ⟨j, (congrArg (fun q => closure {C.fromSpecStalk x q}) (PrimeSpectrum.ext hj)).trans
        hqZ⟩
    refine (Set.encard_le_encard_of_injOn h2 h1).trans ?_
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)

/-- Rational functions on the components with the same value at all places over a closed point come
from a function at the point. -/
theorem exists_stalk_of_branchesAt {x : C} (hx : IsClosed {x}) :
    letI := fun Z => functionFieldAlgebra (i Z ≫ p)
    ∀ (z : ∀ Z, (E Z).functionField) (c : ℂ),
      (∀ b ∈ branchesAt p i x, z b.1 - algebraMap ℂ _ c ∈ b.2.ring.nonunits) →
      ∃ a : C.presheaf.stalk x, ∀ Z (h : i Z (genericPoint (E Z)) ⤳ x),
        restrictToComponent (i Z) h a = z Z := by
  classical
  let _ := fun Z => functionFieldAlgebra (i Z ≫ p)
  intro z c hz
  have hi' Z : Set.range (i Z) ∈ irreducibleComponents C := hi Z ▸ Z.2
  have key Z (h : i Z (genericPoint (E Z)) ⤳ x) : ∃ b : C.presheaf.stalk x,
      restrictToComponent (i Z) h b = z Z - algebraMap ℂ _ c ∧
      ∀ Z' (h' : i Z' (genericPoint (E Z')) ⤳ x), Z' ≠ Z →
        restrictToComponent (i Z') h' b = 0 := by
    obtain ⟨y, rfl⟩ := h.mem_closed (i Z).isClosedEmbedding.isClosed_range ⟨_, rfl⟩
    have hy := isClosed_singleton_of_apply (i Z) hx
    have hN := isNodalCurve_component (i Z) hp (hi' Z)
    obtain ⟨v, hv⟩ := hN.nonempty_placesAt hy
    obtain ⟨e, he⟩ := (hN.isNodalAt y hy).mem_range (z Z) c fun v hv => hz ⟨Z, v⟩ ⟨y, rfl, hv⟩
    obtain ⟨c', hc'⟩ := algebraMap_mem_range_stalk (f := i Z ≫ p) y c
    have hval : algebraMap _ (E Z).functionField (e - c') = z Z - algebraMap ℂ _ c := by
      rw [map_sub, he, hc']
    have hm := mem_maximalIdeal_of_mem_placesAt (i Z ≫ p) (e - c') v hv
      (hval ▸ hz ⟨Z, v⟩ ⟨y, rfl, hv⟩)
    obtain ⟨a, ha⟩ := (i Z).stalkMap_surjective y (e - c')
    obtain ⟨-, hext⟩ | ⟨hsp, -⟩ := isDiscreteValuationRing_or (i Z) hp (hi' Z) hy
    · obtain ⟨b, hb, hb'⟩ := hext a
        ((map_mem_nonunits_iff ((i Z).stalkMap y).hom a).1 (ha.symm ▸ hm))
      refine ⟨b, by rw [restrictToComponent_apply, hb, ha, hval], fun Z' h' hne => ?_⟩
      refine hb' (RingHom.ker (restrictToComponent (i Z') h').hom)
        (mem_minimalPrimes_of_mem_irreducibleComponents ⟨_, RingHom.ker_isPrime _⟩ ?_) fun h0 => ?_
      · rw [fromSpecStalk_ker_restrictToComponent, closure_image_genericPoint]
        exact hi' Z'
      · have h1 := fromSpecStalk_ker_restrictToComponent (i Z') h'
        have h2 := fromSpecStalk_stalkKernel (i Z) y
        refine hne (Subtype.ext ?_)
        rw [← hi, ← hi, ← closure_image_genericPoint, ← closure_image_genericPoint, ← h1, ← h2]
        exact congrArg (fun q => closure {C.fromSpecStalk _ q}) (PrimeSpectrum.ext h0)
    · refine ⟨a, by rw [restrictToComponent_apply, ha, hval], fun Z' h' hne => absurd ?_ hsp⟩
      exact ⟨Z', Z'.2, fun h0 => hne (Subtype.ext (h0.trans (hi Z))), hi Z' ▸
        h'.mem_closed (i Z').isClosedEmbedding.isClosed_range ⟨_, rfl⟩⟩
  have := noetherianSpace_of_isProper p
  have : Finite (irreducibleComponents C) := NoetherianSpace.finite_irreducibleComponents
  have := Fintype.ofFinite (irreducibleComponents C)
  choose b hb hb' using key
  refine ⟨C.presheaf.germ ⊤ x (Opens.mem_top x) (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop) c) +
    ∑ Z, if h : i Z (genericPoint (E Z)) ⤳ x then b Z h else 0, fun Z h => ?_⟩
  have hc : restrictToComponent (i Z) h
      (C.presheaf.germ ⊤ x (Opens.mem_top x) (((Scheme.ΓSpecIso (.of ℂ)).inv ≫ p.appTop) c)) =
        algebraMap ℂ (E Z).functionField c := by
    have : Nonempty (i Z ⁻¹ᵁ ⊤) := ⟨⟨genericPoint (E Z), trivial⟩⟩
    rw [restrictToComponent_germ]
    have h1 : p.appTop ≫ (i Z).appTop = (i Z ≫ p).appTop := (Scheme.Hom.comp_appTop _ _).symm
    exact congr((E Z).presheaf.germ ⊤ (genericPoint (E Z)) (Opens.mem_top _)
      ($h1 ((Scheme.ΓSpecIso (.of ℂ)).inv c)))
  rw [map_add, map_sum, hc, Finset.sum_eq_single Z, dif_pos h, hb, add_sub_cancel]
  · intro Z' _ hne
    split_ifs with h'
    · exact hb' Z' h' Z h hne.symm
    · exact map_zero _
  · simp

/-- **Rational functions on the components with the same value at all places over a closed point**
are a regular function near the point. -/
theorem exists_section_of_branchesAt {x : C} (hx : IsClosed {x}) :
    letI := fun Z => functionFieldAlgebra (i Z ≫ p)
    ∀ (z : ∀ Z, (E Z).functionField) (c : ℂ),
      (∀ b ∈ branchesAt p i x, z b.1 - algebraMap ℂ _ c ∈ b.2.ring.nonunits) →
      ∃ (U : C.Opens) (s : Γ(C, U)), x ∈ U ∧ ∀ Z (_ : Nonempty (i Z ⁻¹ᵁ U)),
        (E Z).germToFunctionField (i Z ⁻¹ᵁ U) ((i Z).app U s) = z Z := by
  intro z c hz
  obtain ⟨a, ha⟩ := exists_stalk_of_branchesAt hp hi hx z c hz
  obtain ⟨U, hU, s, rfl⟩ := C.presheaf.exists_germ_eq a
  have := noetherianSpace_of_isProper p
  have : Finite (irreducibleComponents C) := NoetherianSpace.finite_irreducibleComponents
  let F : Set C := ⋃ Z ∈ {Z : irreducibleComponents C | x ∉ (Z : Set C)}, (Z : Set C)
  have hF : IsClosed F := (Set.toFinite _).isClosed_biUnion fun Z _ =>
    isClosed_of_mem_irreducibleComponents _ Z.2
  have hxF : x ∈ U ⊓ ⟨Fᶜ, hF.isOpen_compl⟩ := ⟨hU, fun hxF => by
    obtain ⟨Z, hZ, hxZ⟩ := Set.mem_iUnion₂.1 hxF
    exact hZ hxZ⟩
  refine ⟨_, C.presheaf.map (homOfLE inf_le_left).op s, hxF, fun Z hne => ?_⟩
  have hxZ : x ∈ Set.range (i Z) := by
    obtain ⟨y, hy⟩ := hne
    rw [hi]
    by_contra hxZ
    exact hy.2 (Set.mem_biUnion hxZ (hi Z ▸ ⟨y, rfl⟩))
  have h : i Z (genericPoint (E Z)) ⤳ x := by
    obtain ⟨y, rfl⟩ := hxZ
    exact (genericPoint_specializes y).map (i Z).continuous
  rw [← restrictToComponent_germ (i Z) h hxF, C.presheaf.germ_res_apply, ha]

end GromovWitten
