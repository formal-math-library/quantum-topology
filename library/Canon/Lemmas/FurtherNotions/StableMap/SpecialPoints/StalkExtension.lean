import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Components
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Endomorphisms of a component near a point on another component

An endomorphism of a component of a nodal curve that fixes a point on another component is the
restriction of an endomorphism of the local ring of the curve that is the identity on the other
components, since components meet transversally.

## Main results

* `FurtherNotions.StableMap.exists_stalkHom`
-/

open CategoryTheory AlgebraicGeometry IsLocalRing

noncomputable section

namespace FurtherNotions.StableMap

/-- An endomorphism of a quotient of a ring lifts to an endomorphism of the ring that is the
identity modulo a second ideal if each element has such a lift and the two ideals have only zero in
common. -/
theorem exists_ringHom_of_forall_exists {R S : Type*} [CommRing R] [CommRing S] {π : R →+* S}
    {σ : S →+* S} {J : Ideal R} (hJ : ∀ r ∈ J, π r = 0 → r = 0)
    (h : ∀ s, ∃ t, π t = σ (π s) ∧ t - s ∈ J) :
    ∃ φ : R →+* R, ∀ s, π (φ s) = σ (π s) ∧ φ s - s ∈ J := by
  choose φ hφ hφJ using h
  have hu {s t : R} (h1 : π t = σ (π s)) (h2 : t - s ∈ J) : φ s = t :=
    sub_eq_zero.1 (hJ _ (by simpa using sub_mem (hφJ s) h2) (by rw [map_sub, hφ, h1, sub_self]))
  exact ⟨{  toFun := φ
            map_one' := hu (by simp) (by simp)
            map_zero' := hu (by simp) (by simp)
            map_add' := fun a b => hu (by simp [hφ]) (by
              convert add_mem (hφJ a) (hφJ b) using 1; ring)
            map_mul' := fun a b => hu (by simp [hφ]) (by
              convert add_mem (Ideal.mul_mem_left _ (φ a) (hφJ b))
                (Ideal.mul_mem_left _ b (hφJ a)) using 1; ring) }, fun s => ⟨hφ s, hφJ s⟩⟩

/-- A function has a value at a closed point. -/
theorem exists_sub_mem_maximalIdeal {C : Scheme.{0}} {p : C ⟶ Spec (.of ℂ)} [LocallyOfFiniteType p]
    {x : C} (hx : IsClosed {x}) {κ : .of ℂ ⟶ C.presheaf.stalk x}
    (hκ : Spec.map κ = C.fromSpecStalk x ≫ p) (s : C.presheaf.stalk x) :
    ∃ c : ℂ, s - κ c ∈ maximalIdeal (C.presheaf.stalk x) := by
  have h : (residueFieldIsoBase p x hx).inv = κ ≫ C.residue x := Spec.map_injective (by
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp, hκ, Scheme.fromSpecResidueField,
      Category.assoc])
  refine ⟨(residueFieldIsoBase p x hx).hom (C.residue x s), (residue_eq_zero_iff _).1 ?_⟩
  rw [map_sub, sub_eq_zero]
  exact ((residueFieldIsoBase p x hx).hom_inv_id_apply (C.residue x s)).symm.trans
    congr($h ((residueFieldIsoBase p x hx).hom (C.residue x s)))

variable {C E : Scheme.{0}} (i : E ⟶ C) {p : C ⟶ Spec (.of ℂ)} [IsProper p]
  (hp : ∀ x, HasAxesChart p x) [IsIntegral E] [IsClosedImmersion i]
  (hi : Set.range i ∈ irreducibleComponents C)

include hp hi

/-- **An endomorphism of a component near a point on another component** extends to the local ring
so that it is the identity on the other components. -/
theorem exists_stalkHom {e : E ⟶ E} (he : e ≫ i ≫ p = i ≫ p) {y : E} (hy : y ∈ specialPoints i)
    (hey : e y = y) : ∃ φ : C.presheaf.stalk (i y) ⟶ C.presheaf.stalk (i y),
      Spec.map (i.stalkMap y) ≫ Spec.map φ ≫ C.fromSpecStalk (i y) = E.fromSpecStalk y ≫ e ≫ i ∧
      (∀ q ∈ minimalPrimes (C.presheaf.stalk (i y)), q ≠ RingHom.ker (i.stalkMap y).hom →
        ∀ s, φ s - s ∈ q) ∧
      Spec.map φ ≫ C.fromSpecStalk (i y) ≫ p = C.fromSpecStalk (i y) ≫ p := by
  have := isReduced_of_hasAxesChart hp
  have hcl : IsClosed {i y} := by
    simpa using i.isClosedEmbedding.isClosedMap _ (isClosed_of_mem_specialPoints i hp hi hy)
  obtain ⟨κ, hκ⟩ := Spec.map_surjective (C.fromSpecStalk (i y) ≫ p)
  let σ : E.presheaf.stalk y ⟶ E.presheaf.stalk y :=
    E.presheaf.stalkSpecializes (specializes_of_eq hey) ≫ e.stalkMap y
  have hσ : Spec.map σ ≫ E.fromSpecStalk y = E.fromSpecStalk y ≫ e := by
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hσκ : κ ≫ i.stalkMap y ≫ σ = κ ≫ i.stalkMap y := Spec.map_injective (by
    simp only [Spec.map_comp, Category.assoc, hκ, Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]
    rw [reassoc_of% hσ, he])
  have hσκ' (c : ℂ) : σ (i.stalkMap y (κ c)) = i.stalkMap y (κ c) := congr($hσκ c)
  let J : Ideal (C.presheaf.stalk (i y)) :=
    sInf {q ∈ minimalPrimes _ | q ≠ RingHom.ker (i.stalkMap y).hom}
  have hJ (r) (hr : r ∈ J) (h0 : i.stalkMap y r = 0) : r = 0 := by
    have h1 : r ∈ (⊥ : Ideal (C.presheaf.stalk (i y))).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro q hq
      by_cases hqi : q = RingHom.ker (i.stalkMap y).hom
      · exact hqi ▸ h0
      · exact Submodule.mem_sInf.1 hr q ⟨hq, hqi⟩
    exact IsReduced.eq_zero r (Ideal.mem_radical_iff.1 h1)
  have hex (s) : ∃ t, i.stalkMap y t = σ (i.stalkMap y s) ∧ t - s ∈ J := by
    obtain ⟨c, hc⟩ := exists_sub_mem_maximalIdeal hcl hκ s
    obtain ⟨a, ha⟩ := i.stalkMap_surjective y (σ (i.stalkMap y s) - i.stalkMap y s)
    have ham : a ∈ maximalIdeal _ := by
      have h1 : i.stalkMap y (s - κ c) ∈ maximalIdeal _ :=
        (map_mem_nonunits_iff (i.stalkMap y).hom _).2 hc
      have : IsIso (E.presheaf.stalkSpecializes (specializes_of_eq hey)) :=
        (E.presheaf.stalkCongr (.of_eq hey.symm)).isIso_hom
      have : IsLocalHom σ.hom := CommRingCat.isLocalHom_comp _ _
      have h2 : σ (i.stalkMap y (s - κ c)) ∈ maximalIdeal _ :=
        (map_mem_nonunits_iff σ.hom _).2 h1
      have h3 := sub_mem h2 h1
      refine (map_mem_nonunits_iff (i.stalkMap y).hom _).1 ?_
      rw [map_sub, map_sub, hσκ' c, sub_sub_sub_cancel_right] at h3
      exact ha ▸ h3
    obtain ⟨b, hb, hbq⟩ := exists_extension i hp hi hy ham
    refine ⟨s + b, ?_, ?_⟩
    · rw [map_add, hb, ha, add_sub_cancel]
    · rw [add_sub_cancel_left]
      exact Submodule.mem_sInf.2 fun q hq => hbq q hq.1 hq.2
  obtain ⟨φ, hφ⟩ : ∃ φ : C.presheaf.stalk (i y) ⟶ C.presheaf.stalk (i y),
      ∀ s, i.stalkMap y (φ s) = σ (i.stalkMap y s) ∧ φ s - s ∈ J :=
    let ⟨φ, hφ⟩ := exists_ringHom_of_forall_exists (π := (i.stalkMap y).hom) (σ := σ.hom) hJ hex
    ⟨CommRingCat.ofHom φ, hφ⟩
  have h1 : φ ≫ i.stalkMap y = i.stalkMap y ≫ σ := by
    ext s
    exact (hφ s).1
  have h2 : κ ≫ φ = κ := by
    ext c
    refine sub_eq_zero.1 (hJ _ (hφ _).2 ?_)
    rw [map_sub, sub_eq_zero]
    exact (hφ _).1.trans (hσκ' c)
  refine ⟨φ, ?_, fun q hq hqi s => (Submodule.mem_sInf.1 (hφ s).2) q ⟨hq, hqi⟩, ?_⟩
  · rw [← Spec.map_comp_assoc, h1, Spec.map_comp_assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      reassoc_of% hσ]
  · rw [← hκ, ← Spec.map_comp, h2]

end FurtherNotions.StableMap
