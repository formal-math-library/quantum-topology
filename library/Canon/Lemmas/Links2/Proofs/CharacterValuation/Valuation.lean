/-
The valuations of real characters in the proofs on virtual fibring and the official ones.
-/
import Canon.Lemmas.GroupTheory.VirtualFibring.Valuation
import Canon.Lemmas.Links2.CharacterValuation.Valuation
import Canon.Lemmas.Links2.Proofs.HughesFree.CosetIndependent

/-!
# The valuation of a real character

The proofs on virtual fibring start from a coset independent homomorphism from a group to a division
ring and give every real character of a subgroup a valuation, read off quotients with the
denominator on the right.  The official valuation starts from a strongly Hughes-free homomorphism
from the group ring of the subgroup, and the denominator is on the left.  Over a prime field they
have the same values, on the whole division ring.

## Main definitions

* `Published2.Links.CharacterValuation.charEquiv`: the characters, as functions and homomorphisms.

## Main results

* `Published2.Links.CharacterValuation.val_eq_valuation`: the valuations agree.
-/

open MonoidAlgebra Published2.HughesFree Published2.CharacterValuation VirtualFibring

namespace Published2.Links.CharacterValuation

variable {K Γ D : Type*} [DivisionRing K] [Group Γ] [DivisionRing D] {ι : Γ →* D} {H : Subgroup Γ}

/-- The real characters of a subgroup, as functions and as homomorphisms. -/
def charEquiv (H : Subgroup Γ) : RealChars H ≃ (H →* Multiplicative ℝ) where
  toFun ψ := MonoidHom.mk' (fun h => .ofAdd (ψ.1 h)) ψ.2
  invFun φ := ⟨fun h => (φ h).toAdd, fun a b => congrArg _ (map_mul φ a b)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The division closure of a subgroup of `H` is that of its image in the ambient group. -/
theorem divClosure_comp (N : Subgroup H) :
    divClosure (ι.comp H.subtype) N = divClosure ι (N.map H.subtype) :=
  congrArg Subfield.closure (Set.image_comp ι H.subtype N)

/-- The restriction of a coset independent homomorphism to a subgroup is coset independent. -/
theorem cosetIndependent_comp (hι : CosetIndependent ι) : CosetIndependent (ι.comp H.subtype) := by
  classical
  intro N s x hx hs h0 g hg
  let y : Γ → D := fun k => if hk : k ∈ H then x ⟨k, hk⟩ else 0
  have hy : ∀ k : H, y k = x k := fun k => dif_pos k.2
  rw [← hy]
  refine hι (N.map H.subtype) (s.map (.subtype _)) y ?_ ?_ ?_ g (Finset.mem_map_of_mem _ hg)
  · simp only [Finset.mem_map, Function.Embedding.subtype_apply, forall_exists_index, and_imp]
    rintro _ k hk rfl
    rw [← divClosure_comp]
    exact (hy k).symm ▸ hx k hk
  · simp only [Finset.mem_map, Function.Embedding.subtype_apply, forall_exists_index, and_imp]
    rintro _ k hk rfl _ k' hk' rfl ⟨n, hn, he⟩
    exact congrArg Subtype.val (hs k hk k' hk' ((Subtype.ext he : n = k⁻¹ * k') ▸ hn))
  · rw [Finset.sum_map, ← h0]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (hy k)

/-- The kernel of a character of `H`, seen in the ambient group. -/
theorem map_ker_charEquiv (ψ : RealChars H) : (charEquiv H ψ).ker.map H.subtype = charKer ψ := by
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.2, hh⟩
  · rintro ⟨hg, h0⟩
    exact ⟨⟨g, hg⟩, h0, rfl⟩

variable {f : MonoidAlgebra K H →+* D}

/-- A term of the proofs, with the coefficient on the right, is an official one, with the
coefficient on the left. -/
private theorem exists_eq_mul (hK : (⊥ : Subfield K) = ⊤)
    (hf : (f : MonoidAlgebra K H →* D).comp (of K H) = ι.comp H.subtype) (ψ : RealChars H) (h : H)
    {a : D} (ha : a ∈ divClosure ι (charKer ψ)) :
    ∃ d ∈ divisionClosure f (charEquiv H ψ).ker, ι h * a = d * f (single h 1) := by
  refine ⟨ι h * a * ι (h : Γ)⁻¹, ?_, ?_⟩
  · rw [HughesFree.divisionClosure_eq hK, hf, divClosure_comp, map_ker_charEquiv]
    exact conj_mem_divClosure (fun n hn => normalisedBy_charKer ψ h h.2 n hn) ha
  · have : f (single h 1) = ι h := DFunLike.congr_fun hf h
    rw [this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- An element with a lowest part has the official order. -/
private theorem hasOrder_of_isLow (hK : (⊥ : Subfield K) = ⊤)
    (hf : (f : MonoidAlgebra K H →* D).comp (of K H) = ι.comp H.subtype) {ψ : RealChars H}
    {p y : D} {r : ℝ} (h : IsLow ι ψ p r y) : HasOrder f (charEquiv H ψ) p r := by
  obtain ⟨hy, hy0, hp⟩ := h
  obtain ⟨s, c, hs, -, -, he⟩ := exists_sum_eq hy
  obtain ⟨g, hg⟩ : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at he
    exact hy0 he.symm
  obtain ⟨a, ha, rfl⟩ := exists_eq_of_mem_gradedPart_singleton (hs g hg) hy
  obtain ⟨hgH, hgr⟩ := hs g hg
  obtain ⟨d, hd, hda⟩ := exists_eq_mul hK hf ψ ⟨g, hgH⟩ ha
  refine ⟨d, hd, fun h0 => hy0 (hda.trans (by rw [h0, zero_mul])), ⟨g, hgH⟩, hgr, ?_⟩
  rw [← hda]
  refine (AddSubgroup.closure_le _).2 ?_ hp
  rintro _ ⟨k, ⟨hk, hkr⟩, b, hb, rfl⟩
  obtain ⟨e, he, heb⟩ := exists_eq_mul hK hf ψ ⟨k, hk⟩ hb
  exact AddSubgroup.subset_closure ⟨e, he, ⟨k, hk⟩, hkr, heb⟩

/-- **The valuations of a real character agree.**  Let `ι` be a coset independent homomorphism from
a group to a division ring, and let `f` extend it from a subgroup `H` to the group ring of `H` over
a prime field.  For every real character of `H` the valuation of the proofs, given by `ι`, is the
official one, given by `f`, at every element of the division ring. -/
theorem val_eq_valuation (hK : (⊥ : Subfield K) = ⊤) (hι : CosetIndependent ι)
    (hf : (f : MonoidAlgebra K H →* D).comp (of K H) = ι.comp H.subtype) (ψ : RealChars H) (x : D) :
    val ι ψ x = valuation f (charEquiv H ψ) x := by
  have hs : IsStronglyHughesFree f :=
    (HughesFree.isStronglyHughesFree_iff hK f).2 (hf ▸ cosetIndependent_comp hι)
  by_cases hx : ∃ r y, IsLead ι ψ x r y
  · obtain ⟨r, y, hx⟩ := hx
    rw [hx.val_eq hι]
    obtain ⟨p, q, u, v, a, b, hp, hq, rfl, rfl, -⟩ := hx
    have hq0 := hq.ne_zero hι
    have hp := hasOrder_of_isLow hK hf hp
    have hq := hasOrder_of_isLow hK hf hq
    have h1 : HasOrder f (charEquiv H ψ) 1 0 := by
      have := hasOrder_single f (charEquiv H ψ) 1
      rwa [← MonoidAlgebra.one_def, map_one, map_one] at this
    obtain ⟨w, hw⟩ := exists_addValuation hs (charEquiv H ψ)
    have hpm := hp.mem_divisionClosure
    have hqm := hq.mem_divisionClosure
    have key := w.map_mul ⟨p * q⁻¹, mul_mem hpm (inv_mem hqm)⟩ ⟨q, hqm⟩
    rw [show (⟨p * q⁻¹, _⟩ * ⟨q, hqm⟩ : divisionClosure f ⊤) = ⟨p, hpm⟩ from
      Subtype.ext (inv_mul_cancel_right₀ hq0 p), hw, hw, hw,
      valuation_eq hs hp h1 (one_mul p), valuation_eq hs hq h1 (one_mul q), sub_zero,
      sub_zero] at key
    refine WithTop.add_right_cancel (WithTop.coe_ne_top (a := b)) ?_
    rw [← WithTop.coe_add, sub_add_cancel]
    exact key
  · rw [val, dif_neg hx]
    by_cases h0 : x = 0
    · rw [h0, valuation_zero hs]
    · refine (valuation_of_notMem hs fun hm => hx (exists_isLead hι ?_ h0)).symm
      rw [HughesFree.divisionClosure_eq hK, hf, divClosure_comp] at hm
      exact divClosure_mono (Subgroup.map_subtype_le _) hm

end Published2.Links.CharacterValuation
