import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.RestrictionSequence
import Canon.Lemmas.FurtherNotions.WebsterBox.Coordinate

/-!
# Two diagrams beside each other can be read off again

The diagrams of all strands are a free module over those of two blocks, with the diagrams in which
the strands of the blocks do not mix as a summand.

## Main results

* `KLR.Extremal.exists_retraction`: the part in which the strands of the blocks do not mix.
-/

open scoped TensorProduct

namespace KLR.Extremal

open KLRAlgebra FurtherNotions.Webster

variable {I k : Type*} [Field k] (c : I → I → ℤ) {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ a b, a ≠ b → Q a b ≠ 0 ∧ Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))
  {ν g : Multiset I}
include hpos hQ

/-- The part in which the strands do not mix, above given vertical strands. -/
theorem exists_retraction_append (i : Seq ν) (t : Seq g) :
    ∃ E : KLRAlgebra Q (ν + g) →ₗ[k] KLRAlgebra Q ν ⊗[k] KLRAlgebra Q g,
      (∀ b x, E (juxt Q ν g b * x) = b * E x) ∧
        E (idem Q (i.append t)) = idem Q i ⊗ₜ idem Q t ∧
          ∀ x, E (x * idem Q (i.append t)) = E x := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = i.append t := ⟨_, rfl⟩
  have hle : Multiset.card ν ≤ Multiset.card (ν + g) := by
    rw [Multiset.card_add]
    omega
  have hmark : u.IsMarking (markOf (Multiset.card ν) 1) :=
    Seq.isMarking_markOf (i' := i) (i'' := t) hu
  have hone : shuffleWord (markOf (Multiset.card ν)
      (1 : Equiv.Perm (Fin (Multiset.card (ν + g))))) = [] := shuffleWord_markOf_one hle
  have hi : u.markedLeft _ hmark = i ∧ u.markedRight _ hmark = t := by
    refine Seq.append_inj ((Seq.markedLeft_append_markedRight hmark).trans ?_)
    rw [← wordPerm_shuffleWord, hone, ← hu]
    rfl
  have hred : ∀ {m : ℕ} (v : Equiv.Perm (Fin m)),
      Garside.Perm.invCount (wordPerm m (permWord v)) = (permWord v).length := fun v => by
    rw [wordPerm_permWord, length_permWord]
  have hli := linearIndependent_juxt_mul_tauWord_shuffleWord (k := k) Q hQ u
    (α := {s // u.IsMarking s}) Subtype.val Subtype.val_injective (fun a => a.2.markCount_eq)
    (fun a => u.markedLeft a.1 a.2) (fun a => u.markedRight a.1 a.2)
    (fun a => Seq.markedLeft_append_markedRight a.2)
    (fun v : Equiv.Perm (Fin (Multiset.card ν)) => permWord v)
    (fun v : Equiv.Perm (Fin (Multiset.card g)) => permWord v)
    (fun v => lt_of_mem_permWord v) (fun v => lt_of_mem_permWord v) (fun v => hred v)
    (fun v => hred v) (fun v w h => by simpa only [wordPerm_permWord] using h)
    (fun v w h => by simpa only [wordPerm_permWord] using h)
  let a₀ : {s // u.IsMarking s} := ⟨_, hmark⟩
  obtain ⟨E, hE⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr k fun p =>
    if p.1 = a₀ then (dotMonomial Q p.2.1.2 * tauWord Q (permWord p.2.1.1) *
        idem Q (u.markedLeft p.1.1 p.1.2)) ⊗ₜ[k]
      (dotMonomial Q p.2.2.2 * tauWord Q (permWord p.2.2.1) *
        idem Q (u.markedRight p.1.1 p.1.2)) else 0)
  let B : ({s // u.IsMarking s}) → KLRAlgebra Q ν →ₗ[k] KLRAlgebra Q g →ₗ[k]
      KLRAlgebra Q ν ⊗[k] KLRAlgebra Q g :=
    fun a => (TensorProduct.mk k _ _).compr₂ (E ∘ₗ
        LinearMap.mulRight k (tauWord Q (shuffleWord a.1) * idem Q u) ∘ₗ
          (juxt Q ν g : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q g →ₗ[k] _)) -
      if a = a₀ then TensorProduct.mk k _ _ else 0
  have hB : ∀ a x y, x * idem Q (u.markedLeft a.1 a.2) = x →
      y * idem Q (u.markedRight a.1 a.2) = y → B a x y = 0 := fun a x y hx hy => by
    refine (Submodule.mem_bot k).1 (LinearMap.BilinMap.apply_apply_mem_of_mem_span ⊥ _ _ (B a) ?_
      x y (mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem c Q hpos hQ _ hx)
      (mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem c Q hpos hQ _ hy))
    rintro _ ⟨p, rfl⟩ _ ⟨r, rfl⟩
    have h := LinearMap.congr_fun hE (Module.Basis.span hli ⟨a, p, r⟩)
    rw [Module.Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply,
      Module.Basis.span_apply] at h
    refine (Submodule.mem_bot k).2 (sub_eq_zero.2 (h.trans ?_))
    dsimp only
    split_ifs <;> rfl
  have hB' : ∀ a x y, x * idem Q (u.markedLeft a.1 a.2) = x →
      y * idem Q (u.markedRight a.1 a.2) = y →
        E (juxt Q ν g (x ⊗ₜ[k] y) * (tauWord Q (shuffleWord a.1) * idem Q u)) =
          if a = a₀ then x ⊗ₜ y else 0 := fun a x y hx hy => by
    refine (sub_eq_zero.1 (hB a x y hx hy)).trans ?_
    split_ifs <;> rfl
  have hJ : ∀ b y, splitIdem Q ν g * y = y → y * idem Q u = y →
      E (juxt Q ν g b * y) = b * E y := fun b y hy hy' => by
    have h := mem_span_juxt_mul_tauWord_shuffleWord c Q hpos hQ u hy' hy
    clear hy hy'
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_mul, zero_mul, map_zero]
    | add b b' hb hb' => rw [map_add, add_mul, map_add, hb, hb', add_mul]
    | tmul b b' =>
      induction h using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, v', e', v'', e'', rfl⟩ := hy
        rw [← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          hB' ⟨s, hs⟩ _ _ (by rw [mul_assoc, mul_assoc, idem_mul_idem, ← mul_assoc])
            (by rw [mul_assoc, mul_assoc, idem_mul_idem, ← mul_assoc]),
          hB' ⟨s, hs⟩ _ _ (by rw [mul_assoc, idem_mul_idem]) (by rw [mul_assoc, idem_mul_idem]),
          mul_ite, mul_zero, Algebra.TensorProduct.tmul_mul_tmul]
      | zero => simp
      | add y y' _ _ hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | smul r y _ hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
  have hE1 : E (idem Q u) = idem Q i ⊗ₜ idem Q t := by
    have h := hB' a₀ (idem Q i) (idem Q t) (by rw [hi.1, idem_mul_idem])
      (by rw [hi.2, idem_mul_idem])
    rw [if_pos rfl, hone, tauWord_nil, one_mul, juxt_idem_tmul_idem, ← hu, idem_mul_idem] at h
    exact h
  refine ⟨E ∘ₗ LinearMap.mulLeft k (splitIdem Q ν g) ∘ₗ LinearMap.mulRight k (idem Q u),
    fun b x => ?_, ?_, fun x => ?_⟩
  · show E (splitIdem Q ν g * (juxt Q ν g b * x * idem Q u)) =
      b * E (splitIdem Q ν g * (x * idem Q u))
    have h : splitIdem Q ν g * (juxt Q ν g b * x * idem Q u) =
        juxt Q ν g b * (splitIdem Q ν g * (x * idem Q u)) := by
      simp only [← mul_assoc]
      rw [splitIdem_mul_juxt, juxt_mul_splitIdem]
    rw [h, hJ b _ (by rw [← mul_assoc, splitIdem_mul_self])
      (by rw [mul_assoc, mul_assoc, idem_mul_idem])]
  · show E (splitIdem Q ν g * (idem Q (i.append t) * idem Q u)) = _
    rw [← hu, idem_mul_idem, hu, splitIdem_mul_idem_append, ← hu, hE1]
  · show E (splitIdem Q ν g * (x * idem Q (i.append t) * idem Q u)) =
      E (splitIdem Q ν g * (x * idem Q u))
    rw [← hu, mul_assoc, idem_mul_idem]

/-- **The part in which the strands of two blocks do not mix**, for diagrams above. -/
theorem exists_retraction :
    ∃ E : KLRAlgebra Q (ν + g) →ₗ[k] KLRAlgebra Q ν ⊗[k] KLRAlgebra Q g,
      (∀ b x, E (juxt Q ν g b * x) = b * E x) ∧ E (splitIdem Q ν g) = 1 := by
  choose E h1 h2 h3 using fun p : Seq ν × Seq g =>
    exists_retraction_append c hpos hQ p.1 p.2
  refine ⟨∑ p, E p, fun b x => ?_, ?_⟩
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => h1 p b x
  · have h4 : ∀ p, E p (splitIdem Q ν g) = idem Q p.1 ⊗ₜ idem Q p.2 := fun p => by
      rw [← h3, splitIdem_mul_idem_append, h2]
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun p _ => h4 p, Fintype.sum_prod_type]
    simp only [← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, sum_idem]
    rfl

end KLR.Extremal
