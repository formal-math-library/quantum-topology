import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Centres
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.FiniteFieldAutomorphisms
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.FunctionFieldMaps
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.InfiniteFieldAutomorphisms
import Mathlib.Tactic.ENatToNat

/-!
# Automorphisms of an integral nodal curve with marked points

## Main results

* `FurtherNotions.StableMap.IsNodalCurve.finite_automorphisms`
* `FurtherNotions.StableMap.IsNodalCurve.infinite_automorphisms`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet Checks.IdealPointModel

noncomputable section

namespace FurtherNotions.StableMap

/-- The number of elements of a disjoint union of sets of the same size. -/
theorem ncard_biUnion_eq {α β : Type*} {T : Set α} (hT : T.Finite) {F : α → Set β} {n : ℕ}
    (hF : ∀ x ∈ T, (F x).encard = n) (hd : T.PairwiseDisjoint F) :
    (⋃ x ∈ T, F x).encard = n * T.ncard := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert a T ha hT ih =>
    rw [Set.biUnion_insert, Set.encard_union_eq, hF a (Set.mem_insert _ _),
      ih (fun x hx => hF x (Set.mem_insert_of_mem _ hx)) (hd.subset (Set.subset_insert _ _)),
      Set.ncard_insert_of_notMem ha hT]
    · push_cast
      ring
    · exact Set.disjoint_iUnion₂_right.2 fun x hx => hd (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ hx) fun h => ha (h ▸ hx)

variable {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of ℂ)} (h : IsNodalCurve f)

include h

/-- There is one place at each smooth point. -/
theorem IsNodalCurve.encard_placesAt {x : X} (hx : IsClosed {x}) (hn : x ∉ nodes f) :
    (placesAt f x).encard = 1 := by
  have h2 := (h.isNodalAt x hx).encard_le
  have h3 : (placesAt f x).encard ≠ 2 := hn
  have h4 := Set.encard_ne_zero.2 (h.nonempty_placesAt hx)
  generalize (placesAt f x).encard = n at *
  enat_to_nat
  omega

variable {S : Set X} (hS : S.Finite) (hcl : ∀ x ∈ S, IsClosed {x}) (hd : Disjoint S (nodes f))

include hS hcl hd

/-- The number of places at the marked points and at the nodes. -/
theorem IsNodalCurve.encard_places :
    (⋃ x ∈ S ∪ nodes f, placesAt f x).encard = (S.ncard + 2 * (nodes f).ncard : ℕ) := by
  have hp : (Set.univ : Set X).PairwiseDisjoint (placesAt f) := fun x _ y _ hxy =>
    Set.disjoint_left.2 fun v hx hy => hxy ((h.existsUnique_mem_placesAt v).unique hx hy)
  have h1 : ∀ x ∈ S, (placesAt f x).encard = (1 : ℕ) := fun x hx =>
    h.encard_placesAt (hcl x hx) (Set.disjoint_left.1 hd hx)
  rw [Set.biUnion_union, Set.encard_union_eq,
    ncard_biUnion_eq hS h1 (hp.subset (Set.subset_univ _)),
    ncard_biUnion_eq h.finite_nodes (n := 2) (fun x hx => hx) (hp.subset (Set.subset_univ _))]
  · simp
  · exact Set.disjoint_iUnion₂_left.2 fun x hx => Set.disjoint_iUnion₂_right.2 fun y hy =>
      hp trivial trivial fun e => Set.disjoint_left.1 hd hx (e ▸ hy)

/-- **An integral nodal curve with sufficiently many marked points** has only finitely many
automorphisms that preserve them. -/
theorem IsNodalCurve.finite_automorphisms
    (hlt : letI := functionFieldAlgebra f
      2 < 2 * CurveField.genus ℂ X.functionField + S.ncard + 2 * (nodes f).ncard) :
    {e : X ≅ X | e.hom ≫ f = f ∧ ∀ x ∈ S, e.hom x ∈ S}.Finite := by
  let _ := functionFieldAlgebra f
  have := h.isCurveField
  have := h.isProper
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have hB := h.encard_places hS hcl hd
  set B := ⋃ x ∈ S ∪ nodes f, placesAt f x
  have hBf : B.Finite := Set.finite_of_encard_eq_coe hB
  have hBc : B.ncard = S.ncard + 2 * (nodes f).ncard := by rw [Set.ncard, hB, ENat.toNat_natCast]
  have := (finite_algEquiv hBf (hBc ▸ by omega)).to_subtype
  choose σ hσ using fun e : {e : X ≅ X | e.hom ≫ f = f ∧ ∀ x ∈ S, e.hom x ∈ S} =>
    exists_isFunctionPullback e.1 e.2.1
  have himage (e) := IsFunctionPullback.placeMap_image e.1 (σ e) (hσ e)
  have hinj (e : X ≅ X) : Function.Injective e.hom := e.hom.homeomorph.injective
  refine Set.finite_coe_iff.1 (Finite.of_injective (fun e => (⟨σ e, fun v hv => ?_⟩ :
    {σ : X.functionField ≃ₐ[ℂ] X.functionField | ∀ v ∈ B, placeMap σ v ∈ B})) fun d e hde => ?_)
  · obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.1 hv
    obtain ⟨x, rfl⟩ := e.1.hom.surjective x
    have hv' : placeMap (σ e) v ∈ placesAt f x := (himage e x).le ⟨v, hv, rfl⟩
    refine Set.mem_biUnion (hx.imp (fun hx => ?_) fun hx => ?_) hv'
    · have h1 : e.1.hom '' S = S := Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.2 e.2.2)
        (Set.ncard_image_of_injective S (hinj e.1)).ge hS
      exact (hinj e.1).mem_set_image.1 (h1.ge hx)
    · exact (congrArg Set.encard (himage e x)).symm.trans
        (((placeMap_bijective (σ e)).1.injOn.encard_image).trans hx)
  · have h1 : σ d = σ e := congrArg Subtype.val hde
    exact Subtype.ext (Iso.ext ((hσ d).unique (h1 ▸ hσ e)))

/-- **An integral nodal curve with few marked points** has infinitely many automorphisms that fix
them. -/
theorem IsNodalCurve.infinite_automorphisms
    (hle : letI := functionFieldAlgebra f
      2 * CurveField.genus ℂ X.functionField + S.ncard + 2 * (nodes f).ncard ≤ 2) :
    {e : X ≅ X | e.hom ≫ f = f ∧ ∀ x ∈ S, e.hom x = x}.Infinite := by
  let _ := functionFieldAlgebra f
  have := h.isCurveField
  have hB := h.encard_places hS hcl hd
  set B := ⋃ x ∈ S ∪ nodes f, placesAt f x
  have hBf : B.Finite := Set.finite_of_encard_eq_coe hB
  have hBc : B.ncard = S.ncard + 2 * (nodes f).ncard := by rw [Set.ncard, hB, ENat.toNat_natCast]
  have hinf := (infinite_algEquiv hBf (hBc ▸ by omega)).to_subtype
  have hiso (σ : {σ : X.functionField ≃ₐ[ℂ] X.functionField | ∀ v ∈ B, placeMap σ v = v}) :
      ∃ e : X ≅ X, e.hom ≫ f = f ∧ IsFunctionPullback e.hom (σ.1 : _ →+* _) := by
    refine h.exists_iso h σ.1 fun y hy => ?_
    by_cases hyS : y ∈ S ∪ nodes f
    · exact ⟨y, (Set.image_congr fun v hv => σ.2 v (Set.mem_biUnion hyS hv)).trans
        (Set.image_id' _)⟩
    · obtain ⟨v, hv⟩ := Set.encard_eq_one.1 (h.encard_placesAt hy fun hn => hyS (Or.inr hn))
      obtain ⟨x, hx, -⟩ := h.existsUnique_mem_placesAt (placeMap σ.1 v)
      have hn : x ∉ nodes f := fun hn => hyS <| by
        have h1 : placeMap σ.1 v = v := (placeMap_bijective σ.1).1
          (σ.2 _ (Set.mem_biUnion (Or.inr hn) hx))
        rw [(h.existsUnique_mem_placesAt v).unique (hv ▸ rfl : v ∈ placesAt f y) (h1 ▸ hx)]
        exact Or.inr hn
      obtain ⟨w, hw⟩ := Set.encard_eq_one.1
        (h.encard_placesAt (h.isClosed_singleton_of_mem _ hx) hn)
      rw [hw] at hx
      exact ⟨x, by rw [hv, hw, Set.image_singleton, hx]⟩
  choose e he hσ using hiso
  refine Set.infinite_coe_iff.1 (Infinite.of_injective (fun σ => (⟨e σ, he σ, fun x hx => ?_⟩ :
    {e : X ≅ X | e.hom ≫ f = f ∧ ∀ x ∈ S, e.hom x = x})) fun σ τ hστ => ?_)
  · obtain ⟨v, hv⟩ := h.nonempty_placesAt (hcl x hx)
    obtain ⟨w, hw, hwv⟩ := (IsFunctionPullback.placeMap_image (e σ) σ.1 (hσ σ) x).ge hv
    have h1 : w = v := (placeMap_bijective σ.1).1
      (hwv.trans (σ.2 v (Set.mem_biUnion (Or.inl hx) hv)).symm)
    exact (h.existsUnique_mem_placesAt v).unique (h1 ▸ hw) hv
  · have h1 : e σ = e τ := congrArg Subtype.val hστ
    have h2 := (hσ σ).symm.trans ((congrArg (_ ≫ Iso.hom ·) h1).trans (hσ τ))
    refine Subtype.ext (AlgEquiv.ext fun z => ?_)
    exact congr($(Spec.map_injective ((cancel_mono _).1 h2)).hom z)

end FurtherNotions.StableMap
