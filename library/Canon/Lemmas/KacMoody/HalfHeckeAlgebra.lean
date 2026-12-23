import Canon.KacMoody.Half
import Canon.Lemmas.KacMoody.HalfKLRCorner

/-!
# Rouquier's category `B` and the quiver Hecke algebras

The arrows of `B` between the words with the letters of a multiset `ν` make up the quiver Hecke
algebra of `ν`.

## Main results

* `KacMoody.B.exists_bijective_sum`: the isomorphism of Rouquier.
-/

universe u w

open CategoryTheory Bicategory KLRAlgebra

namespace KacMoody.B

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- **The quiver Hecke algebra is the algebra of the arrows of `B`**: the sum of the modules of the
arrows from `E_i` to `E_j`, over all sequences `i` and `j` with the letters of `ν`, is isomorphic to
the quiver Hecke algebra of `ν`. Composites go to products, the identity of `E_i` to `1_i`, a dot on
the strand `a` of `E_i` to `x_{a,i}`, and a crossing of its strands `a` and `a + 1` to `τ_{a,i}`. -/
theorem exists_bijective_sum (ν : Multiset I) :
    ∃ Φ : ∀ x y : obj k Q ⟶ obj k Q, (x ⟶ y) →ₗ[k] KLRAlgebra Q ν,
      (Function.Bijective fun η : ∀ i j : Seq ν, word k Q (.ofFn i.1) ⟶ word k Q (.ofFn j.1) ↦
        ∑ i, ∑ j, Φ _ _ (η i j)) ∧
      (∀ x y z (η : x ⟶ y) (θ : y ⟶ z), Φ x z (η ≫ θ) = Φ y z θ * Φ x y η) ∧
      (∀ i : Seq ν, Φ _ _ (𝟙 (word k Q (.ofFn i.1))) = idem Q i) ∧
      (∀ (i : Seq ν) (a : Fin ν.card), Φ _ _ (word k Q ((List.ofFn i.1).drop (a + 1)) ◁
        dot k Q (i.1 a) ▷ word k Q ((List.ofFn i.1).take a)) = KLRAlgebra.dot Q a i) ∧
      ∀ (i : Seq ν) (a : Fin (ν.card - 1)), Φ _ _ (word k Q ((List.ofFn i.1).drop (a + 2)) ◁
        cross k Q (i.1 (lo a)) (i.1 (hi a)) ▷ word k Q ((List.ofFn i.1).take a)) =
          KLRAlgebra.cross Q a i := by
  let W (i : Seq ν) : obj k Q ⟶ obj k Q := word k Q (.ofFn i.1)
  let Φ (i j : Seq ν) : (W i ⟶ W j) →ₗ[k] KLRAlgebra Q ν := halfKLR Q ν (W i) (W j)
  have hid (i : Seq ν) : Φ i i (𝟙 _) = idem Q i := (halfKLR_id _).trans (wordIdem_ofFn i)
  have inj (i j : Seq ν) : Function.Injective (Φ i j) := homKLR_injective i.coe_ofFn j.coe_ofFn
  have surj (r : KLRAlgebra Q ν) (i j : Seq ν) : ∃ η, Φ i j η = idem Q j * r * idem Q i := by
    obtain ⟨η, h⟩ := exists_homKLR_eq (Q := Q) i.coe_ofFn j.coe_ofFn r
    exact ⟨η, h.trans (by rw [wordIdem_ofFn, wordIdem_ofFn])⟩
  have corner (i j : Seq ν) (η : W i ⟶ W j) : idem Q j * Φ i j η * idem Q i = Φ i j η := by
    rw [← hid, ← hid]
    exact (congrArg (· * _) (halfKLR_comp η (𝟙 _)).symm).trans ((halfKLR_comp (𝟙 _) _).symm.trans
      (congrArg (Φ i j) ((Category.id_comp _).trans (Category.comp_id _))))
  have cut (η : ∀ i j : Seq ν, W i ⟶ W j) (i j : Seq ν) :
      idem Q j * (∑ i, ∑ j, Φ i j (η i j)) * idem Q i = Φ i j (η i j) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_eq_single j, corner]
    · intro j' _ h
      rw [← corner i j', ← mul_assoc, ← mul_assoc, idem_mul_idem_of_ne Q h.symm, zero_mul, zero_mul,
        zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · intro i' _ h
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      rw [← corner i' j', mul_assoc, mul_assoc, idem_mul_idem_of_ne Q h, mul_zero, mul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  refine ⟨fun x y ↦ halfKLR Q ν x y, ⟨fun η θ h ↦ funext fun i ↦ funext fun j ↦ inj i j
    ((cut η i j).symm.trans ((congrArg (idem Q j * · * idem Q i) h).trans (cut θ i j))),
    fun r ↦ ?_⟩, fun _ _ _ ↦ halfKLR_comp, hid,
    fun i a ↦ (halfKLR_dot _ _ _).trans (layerKLR_ofFn_dot i a),
    fun i a ↦ (halfKLR_cross _ _ _ _).trans (layerKLR_ofFn_cross i a)⟩
  choose η hη using surj r
  refine ⟨η, (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hη i j).trans ?_⟩
  calc ∑ i, ∑ j, idem Q j * r * idem Q i = (∑ j, idem Q j) * r * ∑ i, idem Q i := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = r := by rw [sum_idem, one_mul, mul_one]

end KacMoody.B
