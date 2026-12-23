/-
Characters with one dominant monomial and special modules.
-/
import Canon.Published2.QCharacter.Special
import Canon.QuantumGroup.QuantumAffineQCharacter.Proofs.Algorithm

/-!
# Special modules

The proof that the algorithm of Frenkel and Mukhin gives the q-character uses a structure on a
character: its decompositions at the nodes, and a top monomial which is its only dominant one.  The
q-character of a module of type one has this structure exactly when the module is special in the
official sense.

## Main results

* `Published2.Links.QuantumAffine.exists_special_iff`: the top monomials that occur.
* `Published2.Links.QuantumAffine.isSpecial_iff`: special modules.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The top monomial in the structure of the proof is dominant. -/
theorem isDominant_top {L : I → (I × ℂˣ →₀ ℤ) → (I × ℂˣ →₀ ℤ) →₀ ℕ} {top : I × ℂˣ →₀ ℤ}
    {χ : (I × ℂˣ →₀ ℤ) → ℕ} {supp : Finset (I × ℂˣ →₀ ℤ)} {coeff : I → (I × ℂˣ →₀ ℤ) → ℕ}
    (h : Special C q L top χ supp coeff) : IsDominant top := by
  classical
  have ht : top ∈ supp := (h.mem_supp top).2 (by simp [h.top_one])
  obtain ⟨x, hx, hmax⟩ := h.exists_highest ⟨top, ht⟩
  have hdom : IsDominant x := fun p => by
    have h1 := h.eq_add p.1 x
    rw [Finset.sum_eq_zero fun m hm => absurd (Finset.mem_filter.1 hm).2
      (hmax m (Finset.mem_filter.1 hm).1), add_zero] at h1
    exact (h.coeff_dom p.1 x (h1 ▸ (h.mem_supp x).1 hx)).1 p.2
  exact h.unique_dom x hx hdom ▸ hdom

/-- **Characters with one dominant monomial.**  For a Cartan matrix of finite type and `q` not a
root of unity, the q-character of a module of type one has the structure of the proof with the top
monomial `top` exactly when `top` is dominant with coefficient one and no other dominant monomial
occurs. -/
theorem exists_special_iff (hfin : C.IsFiniteType) (hq : ¬IsOfFinOrder q) (V : TypeOneModule C q)
    (top : I × ℂˣ →₀ ℤ) :
    (∃ L coeff, Special C q L top (fun m => ((qCharacter C q V).coeff m).toNat)
      (qCharacter C q V).coeff.support coeff) ↔
      IsDominant top ∧ (qCharacter C q V).coeff top = 1 ∧
        ∀ m, IsDominant m → (qCharacter C q V).coeff m ≠ 0 → m = top := by
  classical
  constructor
  · rintro ⟨L, coeff, h⟩
    exact ⟨isDominant_top h, by have := h.top_one; omega,
      fun m hm hne => h.unique_dom m (Finsupp.mem_support_iff.2 hne) hm⟩
  · rintro ⟨-, hone, hunique⟩
    choose E hE using fun j m (hm : IsDominantAt j m) => exists_isSl2Expansion (C := C) hq hm
    have hL {j m} (hm : IsDominantAt j m) : (if hm : IsDominantAt j m then E j m hm else 0) =
      E j m hm := dif_pos hm
    choose coeff hdom hdec using fun j => exists_expansion_decomposition (C := C) hfin hq V j
      (fun m => if hm : IsDominantAt j m then E j m hm else 0) fun m hm => by
        rw [hL hm]; exact hE j m hm
    refine ⟨fun j m => if hm : IsDominantAt j m then E j m hm else 0, fun j => coeff j,
      { below_trans := fun _ _ _ hab hbc => hab.trans hfin hq hbc
        mem_supp := fun n => ?_
        expansion_eq := fun j m L' hL' => by rw [hL hL'.1]; exact hL'.eq hq (hE j m hL'.1)
        expansion_self := fun j m hm => by rw [hL hm]; exact ((hE j m hm).spec hq).1
        expansion_lt := fun j m n hm hne hn => ?_
        coeff_dom := fun j m hm => ⟨(hdom j m hm).1, Finsupp.mem_support_iff.2 (hdom j m hm).2⟩
        decomposition := fun j n => by rw [hdec j n, Int.toNat_natCast]
        top_one := by simp [hone]
        unique_dom := fun n hn h => hunique n h (Finsupp.mem_support_iff.1 hn) }⟩
    · rw [Finsupp.mem_support_iff, coeff_qCharacter V.typeOne hq]
      simp
    · rw [hL hm] at hn
      obtain ⟨β, rfl⟩ := ((hE j m hm).spec hq).2.1 n hn
      exact ⟨hne, β.mapDomain (Prod.mk j), sub_sum_add_aProduct β⟩

/-- **Special modules.**  For a Cartan matrix of finite type and `q` not a root of unity, a module
of type one is special exactly when its q-character has the structure of the proof, for some top
monomial and some decompositions at the nodes. -/
theorem isSpecial_iff (hfin : C.IsFiniteType) (hq : ¬IsOfFinOrder q) (V : TypeOneModule C q) :
    QCharacter.IsSpecial C q V ↔
      ∃ top L coeff, Special C q L top (fun m => ((qCharacter C q V).coeff m).toNat)
        (qCharacter C q V).coeff.support coeff :=
  exists_congr fun top => (exists_special_iff hfin hq V top).symm

end Published2.Links.QuantumAffine
