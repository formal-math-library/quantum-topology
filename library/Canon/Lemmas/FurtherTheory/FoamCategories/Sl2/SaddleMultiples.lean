/-
Foams of the degree of a saddle are multiples of the saddle.
-/
import Canon.Lemmas.FoamCategories.Sl2.ThickMoves
import Canon.Lemmas.FoamCategories.Sl2.WebComplex

/-!
# Saddles generate the foams of their degree

A foam from the identity web to two opposite rungs is the creation of these rungs followed by an
endomorphism of one of them. In the degree of the creation this endomorphism has degree zero, so it
is a scalar, as rungs are rigid. The same holds for the annihilation.

* `FurtherTheory.Sl2Foam.exists_sub_smul_create_mem`, `FurtherTheory.Sl2Foam.exists_smul_create`:
  the creation.
* `FurtherTheory.Sl2Foam.exists_sub_smul_annihilate_mem`,
  `FurtherTheory.Sl2Foam.exists_smul_annihilate`: the annihilation.
-/

open CategoryTheory PresentedBicategory
open FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Foam

variable {m : ℕ} {ℓ ν : Labels m} {b : Step m} {c : Cell m} {d t t' : ℤ}

/-- A foam that creates two opposite rungs and has the degree of their creation is a multiple of
the creation, modulo the relations. -/
theorem exists_sub_smul_create_mem (hν : (Rung.single b.reverse).act (some ℓ) = some ν)
    (hd : d = unitShift b.reverse ℓ)
    (hc : c ∈ cellsDeg (some ℓ) [] [.single b, .single b.reverse] d) :
    ∃ n : ℤ, c - n • foamCell (some ℓ) [] (.create b) [] ∈
      foamIdeal (some ℓ) [] [.single b, .single b.reverse] := by
  obtain ⟨a, rfl⟩ : ∃ a : Step m, a.reverse = b := ⟨b.reverse, b.reverse_reverse⟩
  simp only [Step.reverse_reverse] at hν hc hd ⊢
  subst hd
  obtain ⟨n, hn⟩ := (rigid_single hν).1 (topMateBack (some ℓ) a [.single a] c)
    (topMateBack_mem (u := []) rfl (by rwa [zero_add]))
  refine ⟨n, ?_⟩
  have e : c - n • foamCell (some ℓ) [] (.create a.reverse) [] =
      topMate (some ℓ) a [] (topMateBack (some ℓ) a [.single a] c - n • 1) -
        (topMate (some ℓ) a [] (topMateBack (some ℓ) a [.single a] c) - c) := by
    simp only [topMate, map_sub, map_zsmul, map_one, mul_sub, mul_smul_comm, mul_one]
    abel
  rw [e]
  exact sub_mem (topMate_mem_foamIdeal hn) (topMate_topMateBack hc.1)

/-- A foam that annihilates two opposite rungs and has the degree of their annihilation is a
multiple of the annihilation, modulo the relations. -/
theorem exists_sub_smul_annihilate_mem (hν : (Rung.single b.reverse).act (some ℓ) = some ν)
    (hd : d = -unitShift b ν)
    (hc : c ∈ cellsDeg (some ℓ) [.single b, .single b.reverse] [] d) :
    ∃ n : ℤ, c - n • foamCell (some ℓ) [] (.annihilate b) [] ∈
      foamIdeal (some ℓ) [.single b, .single b.reverse] [] := by
  subst hd
  obtain ⟨n, hn⟩ := (rigid_single hν).1 (topMate (some ℓ) b [.single b.reverse] c)
    (cellsDeg_of_eq (topMate_mem hν hc) (neg_add_cancel _))
  refine ⟨n, ?_⟩
  have e : c - n • foamCell (some ℓ) [] (.annihilate b) [] =
      topMateBack (some ℓ) b [] (topMate (some ℓ) b [.single b.reverse] c - n • 1) -
        (topMateBack (some ℓ) b [] (topMate (some ℓ) b [.single b.reverse] c) - c) := by
    simp only [topMateBack, map_sub, map_zsmul, map_one, sub_mul, smul_mul_assoc, one_mul]
    abel
  rw [e]
  exact sub_mem (topMateBack_mem_foamIdeal hn) (topMateBack_topMate hc.1)

/-- Every morphism from the identity web to two opposite rungs in shifts that fit their creation is
an integral multiple of the creation. -/
theorem exists_smul_create (hν : (Rung.single b.reverse).act (some ℓ) = some ν)
    (hd : t - t' = unitShift b.reverse ℓ)
    {h : wordAct Rung.act [] (some ℓ) = some ℓ}
    {h' : wordAct Rung.act [.single b, .single b.reverse] (some ℓ) = some ℓ}
    (hb : foamCell (some ℓ) [] (.create b) [] ∈
      cellsDeg (some ℓ) [] [.single b, .single b.reverse] (t - t'))
    (f : FoamZero.web [] t h ⟶ FoamZero.web [.single b, .single b.reverse] t' h') :
    ∃ n : ℤ, f = n • webHom hb := by
  obtain ⟨c, hc, rfl⟩ := exists_webHom f
  obtain ⟨n, hn⟩ := exists_sub_smul_create_mem hν hd hc
  refine ⟨n, ?_⟩
  rw [webHom_zsmul]
  exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal hn)

/-- Every morphism from two opposite rungs to the identity web in shifts that fit their annihilation
is an integral multiple of the annihilation. -/
theorem exists_smul_annihilate (hν : (Rung.single b.reverse).act (some ℓ) = some ν)
    (hd : t - t' = -unitShift b ν)
    {h : wordAct Rung.act [] (some ℓ) = some ℓ}
    {h' : wordAct Rung.act [.single b, .single b.reverse] (some ℓ) = some ℓ}
    (hb : foamCell (some ℓ) [] (.annihilate b) [] ∈
      cellsDeg (some ℓ) [.single b, .single b.reverse] [] (t - t'))
    (f : FoamZero.web [.single b, .single b.reverse] t h' ⟶ FoamZero.web [] t' h) :
    ∃ n : ℤ, f = n • webHom hb := by
  obtain ⟨c, hc, rfl⟩ := exists_webHom f
  obtain ⟨n, hn⟩ := exists_sub_smul_annihilate_mem hν hd hc
  refine ⟨n, ?_⟩
  rw [webHom_zsmul]
  exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal hn)

end FurtherTheory.Sl2Foam

end
