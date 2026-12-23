import Canon.Bridge.Proofs.Manifold3.Ohtsuki.KillExpansion
import Canon.Lemmas.Links3.Proofs.Braid.MagnusExpansion
import Canon.Lemmas.Links3.Proofs.Braid.VassilievMaps

/-!
# Elements of ring states and desingularizations

A ring state (`Canon.BraidGroup.RingState`) has a pure braid and `K` packets, each with two pure
braids as values. Its element in the group ring is the product of the braid and of the differences
of the packets. A singular braid gives an element of the group ring as well, its desingularization
(`Braid.SingularBraidMonoid.desingularize`), with the difference of two crossings for each double
point. The two values of a packet have the same linking numbers, unlike the two crossings.

## Main results

* `Published3.Links.RingElements.toBraids_element_mem`: the element of a ring state with `K` packets
  is a combination of desingularizations of pure singular braids with `2 K` double points.
* `Published3.Links.RingElements.toBraids_element_ne_desingularize`: it is not a desingularization
  itself, unless there are no packets.
-/

open MonoidAlgebra Braid.SingularBraidMonoid
open Canon (augmentationPower)
open Canon.BraidGroup (RingState pureBraidGroup crossingCount pureCrossingCount)

noncomputable section

namespace Published3.Links.RingElements

variable {K : ℕ} (s : RingState K)

/-- A homomorphism to an abelian group on the word of a choice. -/
private theorem map_word {A : Type*} [CommGroup A] (χ : pureBraidGroup s.size →* A)
    (U : Fin K → Bool) : χ (s.base * (List.ofFn fun k => s.packet k (U k)).prod) =
      χ s.base * ∏ k, χ (s.packet k (U k)) := by
  rw [map_mul, map_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

/-- The two values of a packet have the same linking numbers. -/
theorem crossingCount_packet (k : Fin K) {z : Sym2 (Fin s.size)} (hz : ¬ z.IsDiag) :
    crossingCount (s.packet k true : Canon.BraidGroup s.size) id z =
      crossingCount (s.packet k false : Canon.BraidGroup s.size) id z := by
  have h : ∀ U : Fin K → Bool, pureCrossingCount id z s.base *
      ∏ j, pureCrossingCount id z (s.packet j (U j)) =
        pureCrossingCount id z s.base * ∏ j, pureCrossingCount id z (s.packet j true) := by
    intro U
    rw [← map_word, ← map_word s _ fun _ => true]
    induction z using Sym2.ind with
    | _ p q =>
      exact congrArg Multiplicative.ofAdd ((s.crossingCount_eq U p q (by simpa using hz)).trans
        (s.crossingCount_eq _ p q (by simpa using hz)).symm)
  have h' := mul_left_cancel (h (Function.update (fun _ => true) k false))
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => pureCrossingCount id z (s.packet j true))
      (Finset.mem_univ k), Function.update_self,
    Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h'
  exact (congrArg Multiplicative.toAdd (mul_right_cancel h')).symm

/-- The two values of a packet agree modulo commutators. -/
theorem packet_inv_mul_mem (k : Fin K) :
    (s.packet k true)⁻¹ * s.packet k false ∈ commutator (pureBraidGroup s.size) := by
  have h := Canon.BraidGroup.inv_mul_mem_commutator fun z hz => crossingCount_packet s k hz
  rw [← Subgroup.map_subtype_commutator] at h
  obtain ⟨g, hg, e⟩ := h
  rwa [← Subtype.ext e]

/-- A packet gives an element of the square of the augmentation ideal. -/
private theorem packet_sub_mem (k : Fin K) :
    of ℚ _ (s.packet k true) - of ℚ _ (s.packet k false) ∈
      augmentationPower ℚ (pureBraidGroup s.size) 2 := by
  have h := Canon.groupDelta_mem_of_mem_lowerCentralSeries (R := ℚ) 1
    (show _ ∈ (⊤ : Subgroup (pureBraidGroup s.size)).lowerCentralSeries 1 from by
      simpa [commutator_def] using packet_inv_mul_mem s k)
  have e : of ℚ _ (s.packet k true) - of ℚ _ (s.packet k false) =
      -(of ℚ _ (s.packet k true) *
        Canon.groupDelta ((s.packet k true)⁻¹ * s.packet k false)) := by
    simp [Canon.groupDelta, mul_sub, single_mul_single]
  rw [e]
  exact neg_mem (Canon.mul_mem_augmentationPower_of_mem _ h)

/-- With `K` packets, the element lies in the power `2 K` of the augmentation ideal. -/
theorem element_mem : s.element ∈ augmentationPower ℚ (pureBraidGroup s.size) (2 * K) := by
  have h := SetLike.list_prod_ofFn_mem_graded (A := augmentationPower ℚ (pureBraidGroup s.size))
    (fun _ : Fin K => 2) _ (packet_sub_mem s)
  rw [List.ofFn_const, List.sum_replicate, smul_eq_mul, mul_comm] at h
  exact Canon.mul_mem_augmentationPower_of_mem _ h

/-- The homomorphism from the pure braids to the official braid group that keeps the words. -/
def toBraids (n : ℕ) : pureBraidGroup n →* Braid.BraidGroup n :=
  (Braid.PureBraidGroup n).subtype.comp (pureEquiv n).symm.toMonoidHom

/-- **Ring states and singular braids.** The element of a ring state with `K` packets is a
combination of desingularizations of pure singular braids with `2 K` double points. -/
theorem toBraids_element_mem :
    mapDomainAlgHom ℚ ℚ (toBraids s.size) s.element ∈ Submodule.span ℚ
      {z | ∃ x : Braid.SingularBraidMonoid s.size, toPerm s.size x = 1 ∧ x.doublePoints = 2 * K ∧
        z = desingularize ℚ s.size x} := by
  have h := Canon.mapDomain_mem_augmentationPower (pureEquiv s.size).symm.toMonoidHom
    (element_mem s)
  rw [augmentationPower_eq] at h
  refine Eq.subst ?_ (Braid.subgroupIncl_mem_singularSpan h)
  simp only [toBraids, GroupAlgebra.subgroupIncl]
  generalize s.element = y
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g r => simp

/-- **The element of a ring state with a packet is no desingularization.** -/
theorem toBraids_element_ne_desingularize (hK : 0 < K) (x : Braid.SingularBraidMonoid s.size) :
    mapDomainAlgHom ℚ ℚ (toBraids s.size) s.element ≠ desingularize ℚ s.size x := by
  intro h
  -- all terms of the first element have the same exponent sum
  have h0 : mapDomainAlgHom ℚ ℚ (Braid.BraidGroup.exponentSum s.size)
      (mapDomainAlgHom ℚ ℚ (toBraids s.size) s.element) = 0 := by
    rw [RingState.element, map_mul, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
      List.map_ofFn]
    refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_ofFn.2 ⟨⟨0, hK⟩, ?_⟩))
    have e := Abelianization.commutator_subset_ker
      ((Braid.BraidGroup.exponentSum s.size).comp (toBraids s.size))
      (packet_inv_mul_mem s ⟨0, hK⟩)
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at e
    simp only [Function.comp_apply, map_sub, of_apply, mapDomainAlgHom_apply, mapDomain_single,
      sub_eq_zero]
    exact congrArg (single · 1) e
  have h1 : ∀ x : Braid.SingularBraidMonoid s.size,
      mapDomainAlgHom ℚ ℚ (Braid.BraidGroup.exponentSum s.size) (desingularize ℚ s.size x) ≠ 0 := by
    intro x
    induction x using Braid.SingularBraidMonoid.induction_on with
    | one => simp
    | braid b x ih =>
      rw [map_mul, map_mul]
      refine mul_ne_zero ?_ ih
      simp
    | tau i x ih =>
      rw [map_mul, map_mul]
      refine mul_ne_zero ?_ ih
      rw [desingularize_τ, map_sub, sub_ne_zero, mapDomainAlgHom_apply, mapDomainAlgHom_apply,
        mapDomain_single, mapDomain_single, map_inv, Braid.BraidGroup.exponentSum_σ]
      exact fun e => absurd (single_left_injective one_ne_zero e) (by decide)
  exact h1 x (h ▸ h0)

end Published3.Links.RingElements

end
