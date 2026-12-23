import Canon.Lemmas.Hecke.Seminormal.SignSpecht
import Canon.Lemmas.KazhdanWenzl.DetLine
import Canon.Lemmas.KazhdanWenzl.HeckeDatum
import Canon.Lemmas.KazhdanWenzl.HeckePlace
import Canon.Lemmas.KazhdanWenzl.Theta
import Canon.Lemmas.KazhdanWenzl.WordBlocks
import Canon.Lemmas.KazhdanWenzl.WordComoduleHecke
import Canon.Lemmas.KazhdanWenzl.WordEndomorphisms
import Canon.Lemmas.KazhdanWenzl.WordSemisimple
import Canon.Lemmas.KazhdanWenzl.YoungChains

/-!
# The Hecke algebras on the tensor powers of the vector comodule of `O_q(SL_n)`

Let `q` be a unit of a field `k` whose square is a generic parameter, and `V` the vector
comodule of `O_q(SL_n)`. The Hecke algebras with the parameter `q ^ 2` act on the tensor powers
of `V` (`QuantumGroup.OqSL.lpowHecke`), and this file collects what the comparison with another
tensor category of the type of `SL_n` uses (`KazhdanWenzl.HeckeDatum`).

* `QuantumGroup.OqSL.lpowHecke_eq_zero_iff`: an element of the Hecke algebra on `m` strands acts
  by zero on the `m`-th tensor power exactly when it acts by zero on the Specht modules of the
  Young diagrams with `m` cells and at most `n` rows.
* `QuantumGroup.OqSL.lpowHecke_eq_lpowHecke_signIdem`: the elements of the Hecke algebra on `n`
  strands that act as the identity on the Specht module of the column with `n` cells and by
  zero on the Specht modules of the other diagrams with at most `n` rows all act on the `n`-th
  tensor power as the sign idempotent.
* `QuantumGroup.OqSL.exists_heckeData`: from a splitting `ν`, `ν'` of the sign idempotent of
  the words of length `n` through the unit comodule, the data of
  `KazhdanWenzl.HeckeDatum.exists_hom` that do not involve the scalar `θ`.
* `QuantumGroup.OqSL.exists_heckeDatum`: the vector comodule has Hecke data `(n, q ^ 2, θ)` for
  a nonzero scalar `θ`, with respect to the column with `n` cells and the braid element
  `T_(n-1) ⋯ T_0`.
-/

universe u

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.Seminormal YoungDiagram
  KazhdanWenzl

namespace KazhdanWenzl

/-- The label of level `n` of the column chain is the shape of the column tableau. -/
theorem YDn.colChain_c_self_eq_shape_column {n : ℕ} (hn : 2 ≤ n) :
    ((YDn.colChain n hn).c n).1 = (Std.column n).shape := by
  ext x
  rw [mem_cells, mem_cells, YDn.colChain_c_cells hn le_rfl, Std.mem_shape_column]

end KazhdanWenzl

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-- An element of the Hecke algebra acts by zero on a tensor power of the vector comodule
exactly when it acts by zero on the comodule of the words of the same length. -/
theorem lpowHecke_eq_zero_iff_heckeEnd (m : ℕ)
    (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    lpowHecke q n m x = 0 ↔ heckeEnd q n m x = 0 := by
  rw [lpowHecke_apply]
  constructor
  · intro h
    have h2 : heckeEnd q n m x = (wordLpowIso q n m).hom ≫
        ((wordLpowIso q n m).inv ≫ heckeEnd q n m x ≫ (wordLpowIso q n m).hom) ≫
          (wordLpowIso q n m).inv := by
      simp
    rw [h2, h, Limits.zero_comp, Limits.comp_zero]
  · intro h
    rw [h, Limits.zero_comp, Limits.comp_zero]

/-- **The kernel of the action on the tensor powers of the vector comodule.** For `q ^ 2`
generic, an element of the Hecke algebra with the parameter `q ^ 2` on `m` strands acts by zero
on the `m`-th tensor power of the vector comodule of `O_q(SL_n)` if and only if it acts by zero
on the Specht modules of the Young diagrams with `m` cells and at most `n` rows. -/
theorem lpowHecke_eq_zero_iff (hgen : IsGeneric ((q : k) ^ 2)) (m : ℕ)
    (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    lpowHecke q n m x = 0 ↔ ∀ (μ : YDn n m) (v : Specht hgen μ.toYD), x • v = 0 := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hgen
  rw [lpowHecke_eq_zero_iff_heckeEnd, heckeEnd_eq_zero_iff q n ht]
  constructor
  · intro h μ
    refine (Specht.forall_smul_eq_zero_iff_seminormalRep ht hgen μ.toYD x).2
      fun U V hU _ => h U V ?_
    rw [hU]
    exact μ.2.2
  · intro h U V hU
    by_cases hUV : U.shape = V.shape
    · exact (Specht.forall_smul_eq_zero_iff_seminormalRep ht hgen ⟨U.shape, U.card_shape⟩ x).1
        (h ⟨U.shape, U.card_shape, hU⟩) U V rfl hUV.symm
    · exact ContentRep.seminormalRep_apply_of_shape_ne ht x U V hUV

/-- For `q ^ 2` generic, an element of the Hecke algebra on `n` strands that acts as the
identity on the Specht module of the column with `n` cells, and by zero on the Specht modules
of the other Young diagrams with `n` cells and at most `n` rows, acts on the `n`-th tensor
power of the vector comodule of `O_q(SL_n)` as the sign idempotent. -/
theorem lpowHecke_eq_lpowHecke_signIdem (hgen : IsGeneric ((q : k) ^ 2)) {c : YDn n n}
    (hc : c.1 = (Std.column n).shape)
    (z : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n)
    (h1 : ∀ v : Specht hgen c.toYD, z • v = v)
    (h0 : ∀ μ : YDn n n, μ ≠ c → ∀ v : Specht hgen μ.toYD, z • v = 0) :
    lpowHecke q n n z = lpowHecke q n n
      (ContentRep.signIdem ((isGeneric_iff_admissible (q ^ 2)).1 hgen) n) := by
  rw [← sub_eq_zero, ← map_sub, lpowHecke_eq_zero_iff q n hgen]
  intro μ v
  rw [sub_smul]
  by_cases hμ : μ = c
  · subst hμ
    rw [h1, Specht.signIdem_smul_of_eq _ hgen _ hc, sub_self]
  · rw [h0 μ hμ, Specht.signIdem_smul_of_ne _ hgen _
      (fun h => hμ (Subtype.ext (h.trans hc.symm))), sub_self]

/-- **The Hecke data of the vector comodule.** Let `q ^ 2` be generic, `n ≥ 2`, and let the
unit comodule be a retract of the comodule of the words of length `n` in `n` letters through
morphisms `ν`, `ν'` with `ν' ≫ ν` the action of the sign idempotent. Then the vector comodule
`V` of `O_q(SL_n)` has the data of `KazhdanWenzl.HeckeDatum.exists_hom` that do not involve the
scalar `θ`, for the parameter `q ^ 2` and the column with `n` cells: the projection `e` of
`V ⊗ V` onto its antisymmetric part, the surjections `φ m` from the Hecke algebras onto the
endomorphism algebras of the tensor powers of `V`, sending the generators to
`q ^ 2 - (1 + q ^ 2) e`, with kernel the elements that act by zero on the Specht modules of the
diagrams with at most `n` rows, and a retraction of the `n`-th tensor power onto the unit
comodule whose idempotent is the image of every element that acts as the identity on the
Specht module of the column and by zero on the others. -/
theorem exists_heckeData (hn : 2 ≤ n) (hgen : IsGeneric ((q : k) ^ 2))
    (ν : 𝟙_ (FDComod k (OqSL k q n).1) ⟶ wordComodule q n n)
    (ν' : wordComodule q n n ⟶ 𝟙_ (FDComod k (OqSL k q n).1))
    (hν : ν ≫ ν' = 𝟙 (𝟙_ (FDComod k (OqSL k q n).1)))
    (hz : ν' ≫ ν = heckeEnd q n n
      (ContentRep.signIdem ((isGeneric_iff_admissible (q ^ 2)).1 hgen) n)) :
    ∃ (e : vectorComodule q n ⊗ vectorComodule q n ⟶ vectorComodule q n ⊗ vectorComodule q n)
      (φ : ∀ m, HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m →ₐ[k]
        End (lpow (vectorComodule q n) m))
      (μ : 𝟙_ (FDComod k (OqSL k q n).1) ⟶ lpow (vectorComodule q n) n)
      (μ' : lpow (vectorComodule q n) n ⟶ 𝟙_ (FDComod k (OqSL k q n).1)),
      (∀ m, Function.Surjective (φ m)) ∧
      (∀ (m : ℕ) (i : Fin (m - 1)),
        φ m (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) i) =
          (q : k) ^ 2 • 𝟙 (lpow (vectorComodule q n) m) -
            (1 + (q : k) ^ 2) • ePlace e m i) ∧
      (∀ (m : ℕ) (x : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m),
        φ m x = 0 ↔ ∀ (μ : YDn n m) (v : Specht hgen μ.toYD), x • v = 0) ∧
      μ ≫ μ' = 𝟙 (𝟙_ (FDComod k (OqSL k q n).1)) ∧
      ∀ z : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) n,
        (∀ v : Specht hgen ((YDn.colChain n hn).c n).toYD, z • v = v) →
        (∀ μ : YDn n n, μ ≠ (YDn.colChain n hn).c n → ∀ v : Specht hgen μ.toYD, z • v = 0) →
        μ' ≫ μ = φ n z := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hgen
  have h1 : 1 + (q : k) ^ 2 ≠ 0 := ht.one_add_ne_zero
  refine ⟨vectorAntisym q n, lpowHecke q n, ν ≫ (wordLpowIso q n n).hom,
    (wordLpowIso q n n).inv ≫ ν', lpowHecke_surjective q n ht, lpowHecke_T_eq q n h1,
    lpowHecke_eq_zero_iff q n hgen, ?_, fun z hz1 hz0 => ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, hν]
  · rw [lpowHecke_eq_lpowHecke_signIdem q n hgen (YDn.colChain_c_self_eq_shape_column hn) z
      hz1 hz0, lpowHecke_apply, ← hz]
    simp only [Category.assoc]

/-- **The vector comodule has Hecke data.** For `q ^ 2` generic and `n ≥ 2`, the vector
comodule of `O_q(SL_n)` has Hecke data `(n, q ^ 2, θ)` for a nonzero scalar `θ`, with respect to
the column with `n` cells and the braid element `T_(n-1) ⋯ T_0` of the Hecke algebra on `n + 1`
strands: the Hecke algebras with the parameter `q ^ 2` map onto the endomorphism algebras of
the tensor powers, with kernels given by the Specht modules of the diagrams with at most `n`
rows; the determinant vector and the determinant functional split the sign idempotent through
the unit comodule; tensor powers with exponents not congruent modulo `n` have no nonzero
morphisms between them; and every simple comodule is a retract of a tensor power. -/
theorem exists_heckeDatum (hn : 2 ≤ n) (hgen : IsGeneric ((q : k) ^ 2)) :
    ∃ θ : k, θ ≠ 0 ∧ HeckeDatum hgen n ((YDn.colChain n hn).c n)
      (HeckeAlgebraB.braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2) n) θ (vectorComodule q n) := by
  have ht : ContentRep.Admissible (q ^ 2) := (isGeneric_iff_admissible (q ^ 2)).1 hgen
  obtain ⟨e, φ, ν, ν', hφ, hT, hker, hν, hz⟩ := exists_heckeData q n hn hgen (detIn q n)
    (detOut q n) (detIn_detOut ht) (detOut_detIn ht)
  obtain ⟨z, hz1, hz0⟩ := HeckeDatum.exists_smul_eq hgen ((YDn.colChain n hn).c n)
  have hend : ∀ f : lpow (vectorComodule q n) 1 ⟶ lpow (vectorComodule q n) 1,
      ∃ c : k, f = c • 𝟙 (lpow (vectorComodule q n) 1) := by
    intro f
    obtain ⟨x, rfl⟩ := hφ 1 f
    have hx : x ∈ Algebra.adjoin k
        (Set.range (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 1))) := by
      rw [HeckeAlgebraB.adjoin_range_T]
      exact Algebra.mem_top
    have hempty : Set.range (HeckeAlgebraB.T ((q : k) ^ 2 - 1) ((q : k) ^ 2) (n := 1)) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ => i.elim0
    rw [hempty, Algebra.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    refine ⟨c, ?_⟩
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    rfl
  have h1 : 𝟙 (lpow (vectorComodule q n) 1) ≠ 0 := by
    intro h0
    have h2 : φ 1 1 = 0 := by
      rw [map_one]
      exact h0
    obtain ⟨v, hv⟩ := exists_ne (0 : Specht hgen ((YDn.colChain n hn).c 1).toYD)
    have h3 := (hker 1 1).1 h2 ((YDn.colChain n hn).c 1) v
    rw [one_smul] at h3
    exact hv h3
  obtain ⟨θ, hθ, hrel⟩ := KazhdanWenzl.exists_theta
    (fun m => HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m))
    (fun m => HeckeAlgebraB.shiftOne ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) φ
    (hom_incl_of_ePlace _ hT) (hom_shiftOne_of_ePlace _ hT) hν (hz z hz1 hz0)
    (HeckeAlgebraB.isUnit_braidElt ((q : k) ^ 2 - 1) ((q : k) ^ 2)
      (isUnit_iff_ne_zero.mpr hgen.ne_zero) n)
    (HeckeAlgebraB.braidElt_mul_shiftOne ((q : k) ^ 2 - 1) ((q : k) ^ 2) n z) hend h1
  exact ⟨θ, hθ, ⟨⟨e, φ, ν, ν', hφ, hT, hker, hν, hz, hrel⟩,
    fun m m' hmm f => hom_lpow_vectorComodule_eq_zero q n hmm f,
    fun S hS => exists_retract_lpow_vectorComodule q n ht S hS⟩⟩

end OqSL

end QuantumGroup
