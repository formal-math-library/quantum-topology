import Canon.Lemmas.KazhdanWenzl.BraidRel
import Canon.Lemmas.KazhdanWenzl.HeckeDatumBraid
import Canon.Lemmas.KazhdanWenzl.HeckeSpecht
import Canon.Lemmas.KazhdanWenzl.PieriSLnType
import Canon.Lemmas.KazhdanWenzl.PieriTower
import Canon.Lemmas.KazhdanWenzl.PowerTowerHecke

/-!
# The Hecke data of a Pieri system of type `SL_n`

Let `P` be a Pieri system for `X` of the type of `SL_n` (`KazhdanWenzl.IsSLnType`), with the
column with `n` cells as determinant label, in a semisimple tensor category over an
algebraically closed field.

* `KazhdanWenzl.IsSLnType.exists_heckeDatum_of_tower`: for a tower on the endomorphism algebras
  of the tensor powers with the idempotent of the column chain, and a generic parameter `q`
  with `τ (1 + q) ^ 2 = q`, the object `X` has Hecke data `(n, q, θ)` with respect to the braid
  element `T_(n-1) ⋯ T_0` of the Hecke algebra on `n + 1` strands, for a nonzero scalar `θ`.
* `KazhdanWenzl.IsSLnType.exists_heckeDatum_of_braidRel`: the same Hecke data for every
  generic `q` with `τ (1 + q) ^ 2 = q`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat HeckeAlgebraB HeckeAlgebraB.Seminormal

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {n : ℕ}
  {hn : 2 ≤ n} {P : PieriSystem k X (YDn n) (YDn.edge n)}

/-- **The Hecke data of a Pieri system of the type of `SL_n`, from a tower.** Let `P` be a
Pieri system of the type of `SL_n`, `n ≥ 2`, with the column with `n` cells as determinant
label. Let `T` be a tower on the endomorphism algebras of the tensor powers with the idempotent
of the column chain, whose complement is the idempotent of the row chain, with partial traces
`η ≠ d` and `η ≠ 0`, and `q` a generic parameter with `τ (1 + q) ^ 2 = q`. Then `X` has Hecke
data `(n, q, θ)` with respect to the braid element `T_(n-1) ⋯ T_0` of the Hecke algebra on
`n + 1` strands, for a nonzero scalar `θ`: the Hecke homomorphisms are those of the tower. -/
theorem IsSLnType.exists_heckeDatum_of_tower
    (h : IsSLnType n ((YDn.colChain n hn).c n) P)
    (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.e m = lastTwo (P.chainIdem (YDn.colChain n hn)) (lpow X m))
    (hrow : P.chainIdem (YDn.rowChain n hn) = 𝟙 (X ⊗ X) - P.chainIdem (YDn.colChain n hn))
    (hηd : T.η ≠ T.d) (hη : T.η ≠ 0) {q : k} (hq : T.τ * (1 + q) ^ 2 = q)
    (hgen : IsGeneric q) :
    ∃ θ : k, θ ≠ 0 ∧ HeckeDatum hgen n ((YDn.colChain n hn).c n)
      (HeckeAlgebraB.braidElt (q - 1) q n) θ X := by
  obtain ⟨ν, ν', hν, hνz⟩ := h.exists_det
  exact HeckeDatum.exists_of_hom hgen _ (P.chainIdem (YDn.colChain n hn)) (T.heckeHom q hq) ν ν'
    (P.heckeHom_surjective hn T hι hTe hrow hηd hη hq hgen)
    (fun m i => T.heckeHom_T_eq_ePlace _ (fun _ _ => hι _ _) hTe q hq m i)
    (fun m x => P.heckeHom_eq_zero_iff hn T hι hTe hrow hηd hη hq hgen m x) hν
    (fun z h1 h0 => by
      rw [hνz, P.heckeHom_eq_ladder_z hn T hι hTe hrow hηd hη hq hgen le_rfl z h1 h0])
    (fun m m' hmm f => h.hom_lpow_eq_zero f hmm) h.exists_retract_lpow

/-- **The Hecke data of a Pieri system of the type of `SL_n`.** Let `P` be a Pieri system of
the type of `SL_n`, `n ≥ 2`, with the column with `n` cells as determinant label, for an object
`X` of a semisimple tensor category over an algebraically closed field. Let `τ` be the scalar of
the relation `P Q P - τ P = Q P Q - τ Q` between the two copies of the idempotent of the column
chain on `(X ⊗ X) ⊗ X`, and `q` a generic scalar with `τ (1 + q) ^ 2 = q`. Then `X` has Hecke
data `(n, q, θ)` with respect to the braid element `T_(n-1) ⋯ T_0` of the Hecke algebra on
`n + 1` strands, for a nonzero scalar `θ`. -/
theorem IsSLnType.exists_heckeDatum_of_braidRel [IsAlgClosed k] [IsTensor k C] [IsSemisimple C]
    (hn : 2 ≤ n) (h : IsSLnType n ((YDn.colChain n hn).c n) P) {τ : k}
    (hτ : BraidRel (P.chainIdem (YDn.colChain n hn)) τ) {q : k} (hq : τ * (1 + q) ^ 2 = q)
    (hgen : IsGeneric q) :
    ∃ θ : k, θ ≠ 0 ∧ HeckeDatum hgen n ((YDn.colChain n hn).c n)
      (HeckeAlgebraB.braidElt (q - 1) q n) θ X := by
  have := h.simple hn
  obtain ⟨T, hι, hTe, hrow, hηd, hη, -, -⟩ := P.exists_tower hn (YDn.colChain n hn)
    (YDn.rowChain n hn) (YDn.rowChain_c_one hn) (YDn.rowChain_c_two hn)
  have e1 : τ = T.τ :=
    P.tau_eq_of_braid (YDn.colChain n hn) T hι hTe (by exact_mod_cast hn) hηd hτ
  exact h.exists_heckeDatum_of_tower T hι hTe hrow hηd hη (e1 ▸ hq) hgen

end KazhdanWenzl
