/-
A diagram placed beside vertical strands can be read off again.
-/
import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.RestrictionSequence

/-!
# Diagrams beside vertical strands

The diagrams of all strands are a free module over those of two blocks, with the diagrams in which
the strands do not mix as a summand. So a left ideal of the diagrams of the second block is found
again in the left ideal that it spans.

## Main results

* `FurtherNotions.Webster.exists_coordinate`: the part in which strands do not mix.
* `FurtherNotions.Webster.mem_of_juxtSecond_mul_mem`: ideals are found again.
-/

open scoped TensorProduct

namespace FurtherNotions.Webster

open KLRAlgebra

variable {I k : Type*} [Field k] (c : I → I → ℤ) {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ a b, a ≠ b → Q a b ≠ 0 ∧ Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))
  {ν g : Multiset I}

/-- The shuffle that leaves all strands in their places has no crossings. -/
theorem shuffleWord_markOf_one {m p : ℕ} (hp : p ≤ m) :
    shuffleWord (markOf p (1 : Equiv.Perm (Fin m))) = [] := by
  have h := invCount_mul_shufflePerm (s := markOf p (1 : Equiv.Perm (Fin m)))
    (u := blockPart p 1) (by
      rw [markCount_markOf hp]
      exact isBlockPerm_blockPart hp 1)
  rw [← eq_blockPart_mul_shufflePerm, Garside.Perm.invCount_one] at h
  rw [← List.length_eq_zero_iff, shuffleWord, length_permWord]
  omega

include hpos hQ

/-- **The part in which the strands of two blocks do not mix**, for vertical strands on the left. -/
theorem exists_coordinate (i : Seq ν) (t : Seq g) :
    ∃ E : KLRAlgebra Q (ν + g) →ₗ[k] KLRAlgebra Q g,
      (∀ b x, E (juxtSecond Q ν g b * x) = b * E x) ∧ (∀ x, E (splitIdem Q ν g * x) = E x) ∧
        E (idem Q (i.append t)) = idem Q t := by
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
  have hne : idem Q i ≠ 0 := by
    have h := (linearIndependent_dotMonomial_mul_tauWord_mul_idem (k := k) Q hQ
      (fun _ : Unit => []) (fun _ _ h => absurd h List.not_mem_nil)
      (fun _ => Garside.Perm.invCount_one)
      (Function.injective_of_subsingleton _)).ne_zero ((), 0, i)
    simpa [dotMonomial, tauWord_nil] using h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k hne
  let a₀ : {s // u.IsMarking s} := ⟨_, hmark⟩
  obtain ⟨E, hE⟩ := LinearMap.exists_extend ((Module.Basis.span hli).constr k fun p =>
    if p.1 = a₀ then f (dotMonomial Q p.2.1.2 * tauWord Q (permWord p.2.1.1) *
        idem Q (u.markedLeft p.1.1 p.1.2)) •
      (dotMonomial Q p.2.2.2 * tauWord Q (permWord p.2.2.1) *
        idem Q (u.markedRight p.1.1 p.1.2)) else 0)
  let B : ({s // u.IsMarking s}) → KLRAlgebra Q ν →ₗ[k] KLRAlgebra Q g →ₗ[k] KLRAlgebra Q g :=
    fun a => (TensorProduct.mk k _ _).compr₂ (E ∘ₗ
        LinearMap.mulRight k (tauWord Q (shuffleWord a.1) * idem Q u) ∘ₗ
          (juxt Q ν g : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q g →ₗ[k] _)) -
      if a = a₀ then (LinearMap.lsmul k (KLRAlgebra Q g)).comp f else 0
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
          if a = a₀ then f x • y else 0 := fun a x y hx hy => by
    refine (sub_eq_zero.1 (hB a x y hx hy)).trans ?_
    split_ifs <;> rfl
  have hJ : ∀ b y, splitIdem Q ν g * y = y → y * idem Q u = y →
      E (juxtSecond Q ν g b * y) = b * E y := fun b y hy hy' => by
    have h := mem_span_juxt_mul_tauWord_shuffleWord c Q hpos hQ u hy' hy
    clear hy hy'
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, v', e', v'', e'', rfl⟩ := hy
      rw [← mul_assoc, ← juxt_one_tmul_eq_juxtSecond, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        hB' ⟨s, hs⟩ _ _ (by rw [mul_assoc, idem_mul_idem])
          (by rw [← mul_assoc, mul_assoc _ (idem Q _), idem_mul_idem]),
        hB' ⟨s, hs⟩ _ _ (by rw [mul_assoc, idem_mul_idem]) (by rw [mul_assoc, idem_mul_idem]),
        mul_ite, mul_zero, mul_smul_comm]
    | zero => simp
    | add y y' _ _ hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | smul r y _ hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
  have hE1 : E (idem Q u) = f (idem Q i) • idem Q t := by
    have h := hB' a₀ (idem Q i) (idem Q t) (by rw [hi.1, idem_mul_idem])
      (by rw [hi.2, idem_mul_idem])
    rw [if_pos rfl, hone, tauWord_nil, one_mul, juxt_idem_tmul_idem, ← hu, idem_mul_idem] at h
    exact h
  refine ⟨(f (idem Q i))⁻¹ • (E ∘ₗ LinearMap.mulLeft k (splitIdem Q ν g) ∘ₗ
    LinearMap.mulRight k (idem Q u)), fun b x => ?_, fun x => ?_, ?_⟩
  · have h : splitIdem Q ν g * (juxtSecond Q ν g b * x * idem Q u) =
        juxtSecond Q ν g b * (splitIdem Q ν g * (x * idem Q u)) := by
      rw [mul_assoc, ← mul_assoc, splitIdem_mul_juxtSecond,
        ← mul_assoc (juxtSecond Q ν g b) (splitIdem Q ν g), ← juxtSecond_one, ← map_mul, mul_one]
    show (f (idem Q i))⁻¹ • E (splitIdem Q ν g * (juxtSecond Q ν g b * x * idem Q u)) =
      b * (f (idem Q i))⁻¹ • E (splitIdem Q ν g * (x * idem Q u))
    rw [h, hJ b _ (by rw [← mul_assoc, splitIdem_mul_self])
      (by rw [mul_assoc, mul_assoc, idem_mul_idem]), mul_smul_comm]
  · show (f (idem Q i))⁻¹ • E (splitIdem Q ν g * (splitIdem Q ν g * x * idem Q u)) =
      (f (idem Q i))⁻¹ • E (splitIdem Q ν g * (x * idem Q u))
    rw [mul_assoc, ← mul_assoc (splitIdem Q ν g) (splitIdem Q ν g), splitIdem_mul_self]
  · show (f (idem Q i))⁻¹ • E (splitIdem Q ν g * (idem Q (i.append t) * idem Q u)) = idem Q t
    rw [← hu, idem_mul_idem, hu, splitIdem_mul_idem_append, ← hu, hE1, smul_smul,
      inv_mul_cancel₀ hf, one_smul]

/-- **A left ideal of the diagrams of the second block is found again** in the one that it spans. -/
theorem mem_of_juxtSecond_mul_mem {J : Ideal (KLRAlgebra Q g)} (i : Seq ν) {d : KLRAlgebra Q g}
    (h : juxtSecond Q ν g d * juxtFirst Q ν g (idem Q i) ∈
      Ideal.span (juxtSecond Q ν g '' J ∪ {1 - splitIdem Q ν g})) : d ∈ J := by
  have key : ∀ t : Seq g, idem Q t * d ∈ J := fun t => by
    obtain ⟨E, h1, h2, h3⟩ := exists_coordinate c hpos hQ i t
    have h4 : ∀ x ∈ Ideal.span (juxtSecond Q ν g '' J ∪ {1 - splitIdem Q ν g}), ∀ r,
        psi Q g (E (psi Q _ (r * x))) ∈ J := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro r
        rcases hx with ⟨b, hb, rfl⟩ | rfl
        · rw [psi_mul, psi_juxtSecond, h1, psi_mul, psi_psi]
          exact J.mul_mem_left _ hb
        · rw [psi_mul, map_sub, psi_one, psi_splitIdem, sub_mul, one_mul, map_sub, h2, sub_self,
            map_zero]
          exact J.zero_mem
      | zero => simp
      | add x y _ _ hx hy =>
        intro r
        rw [mul_add, map_add, map_add, map_add]
        exact J.add_mem (hx r) (hy r)
      | smul a x _ hx =>
        intro r
        rw [smul_eq_mul, ← mul_assoc]
        exact hx _
    have h5 := h4 _ h (idem Q (i.append t))
    rw [← juxtFirst_commute_juxtSecond, ← mul_assoc, ← juxt_idem_tmul_idem,
      ← juxt_tmul_one_eq_juxtFirst, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, idem_mul_idem,
      mul_one, juxt_idem_tmul_idem, psi_mul, psi_juxtSecond, h1, psi_idem, h3, psi_mul, psi_psi,
      psi_idem] at h5
    exact h5
  have h6 := J.sum_mem (t := Finset.univ) fun t _ => key t
  rwa [← Finset.sum_mul, sum_idem, one_mul] at h6

end FurtherNotions.Webster
