/-
The endomorphism `b_n` of Rouquier's monoidal category of quiver Hecke algebras and the
idempotent of the nil Hecke ring.
-/
import Canon.Lemmas.KacMoody.HalfKLRCorner
import Canon.Lemmas.KLR.NilHeckePoints
import Canon.Lemmas.KLR.Flip

/-!
# The endomorphism `b_n` of `B` and the idempotent of the nil Hecke ring

The arrows of Rouquier's category `B` from the word of `n` letters `s` to itself are the nil
Hecke ring `R(n s) = KLRAlgebra Q (Multiset.replicate n s)`. Under this comparison, which
reverses the order of the factors, the arrow `b_n` (the staircase of dots followed by the
crossing of all the strands) is the flip of the element `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` of
Khovanov and Lauda.

## Main results

* `KacMoody.diagFlip`: the flip of the element of `R(ν)` of a span of diagrams, a
  multiplicative map.
* `KacMoody.diagKLR_halfStair_mul_halfLong`: the element of `b_n`.
* `KacMoody.exists_linearEquiv_end_replicate`: the arrows from `n` strands of one colour to
  themselves are the nil Hecke ring, and `b_n` goes to the flip of `KLRAlgebra.nilIdem`.
* `KacMoody.halfDivCell_ne_zero`: over `ℚ`, `b_n` is not zero for any `n`.
-/

universe u w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody

open KLRAlgebra

section Flip

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (ν : Multiset I)

/-- The flip of the element of `R(ν)` of a span of diagrams of `B`: it takes a product of
diagrams to the product of their elements in the same order. -/
noncomputable def diagFlip : PreCell k I (HalfGen I) →* KLRAlgebra Q ν where
  toFun m := psi Q ν (diagKLR Q ν m)
  map_one' := by rw [diagKLR_one, psi_one]
  map_mul' m n := by rw [diagKLR_mul, psi_mul]

theorem diagFlip_apply (m : PreCell k I (HalfGen I)) :
    diagFlip Q ν m = psi Q ν (diagKLR Q ν m) := rfl

end Flip

section Replicate

variable {I : Type u} {k : Type w} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (s : I) (n : ℕ)

theorem forall_eq_replicate :
    ∀ x ∈ Multiset.replicate n s, ∀ y ∈ Multiset.replicate n s, x = y :=
  fun _ hx _ hy => (Multiset.eq_of_mem_replicate hx).trans (Multiset.eq_of_mem_replicate hy).symm

theorem diagFlip_halfDot {r : ℕ} (hr : r < n) :
    diagFlip Q (Multiset.replicate n s)
        (halfDot k (List.replicate r s) s (List.replicate (n - 1 - r) s)) =
      dotAt Q (Multiset.replicate n s) r := by
  have := Seq.subsingleton_of_forall_eq (forall_eq_replicate s n)
  have hw : ((List.replicate n s : List I) : Multiset I) = Multiset.replicate n s :=
    Multiset.coe_replicate n s
  have hx : List.replicate r s ++ s :: List.replicate (n - 1 - r) s = List.replicate n s := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  have hb : r < Multiset.card (Multiset.replicate n s) := by
    rw [Multiset.card_replicate]
    exact hr
  rw [diagFlip_apply, halfDot, diagKLR_dot hw hx ⟨r, hb⟩ (by simp), psi_dot, dotAt_of_lt Q hb,
    dotSum, Fintype.sum_subsingleton _ (Seq.ofWord _ hw)]

theorem diagFlip_halfCross {j r : ℕ} (hj : j < n) (hr : r < j) :
    diagFlip Q (Multiset.replicate n s)
        (halfCross k (List.replicate (j - 1 - r) s) s s (List.replicate (n - 1 - (j - r)) s)) =
      crossAt Q (Multiset.replicate n s) (j - 1 - r) := by
  have := Seq.subsingleton_of_forall_eq (forall_eq_replicate s n)
  have hw : ((List.replicate n s : List I) : Multiset I) = Multiset.replicate n s :=
    Multiset.coe_replicate n s
  have hx : List.replicate (j - 1 - r) s ++ s :: s :: List.replicate (n - 1 - (j - r)) s =
      List.replicate n s := by
    rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  have ha : j - 1 - r < Multiset.card (Multiset.replicate n s) - 1 := by
    rw [Multiset.card_replicate]
    omega
  rw [diagFlip_apply, halfCross, diagKLR_cross hw hx ⟨j - 1 - r, ha⟩ (by simp), psi_cross,
    crossAt_of_lt Q ha, crossSum, Fintype.sum_subsingleton _ ((Seq.ofWord _ hw).swap _)]

/-- The flip of the element of the staircase of dots of `B` is the staircase of dots of
`R(n s)`. -/
theorem diagFlip_halfStair :
    diagFlip Q (Multiset.replicate n s) (halfStair k s n) =
      stairDots Q (Multiset.replicate n s) := by
  have h1 := stairDots_eq (Q := Q) (ν := Multiset.replicate n s)
  rw [Multiset.card_replicate] at h1
  rw [h1, nilStair_eq_prod (dotAt Q (Multiset.replicate n s)) n (fun a b ha hb =>
    (isNilHecke Q (forall_eq_replicate s n)).dot_comm a b
      (by rw [Multiset.card_replicate]; exact ha) (by rw [Multiset.card_replicate]; exact hb))
    n le_rfl, halfStair, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  rw [Function.comp_apply, map_pow, diagFlip_halfDot Q s n (List.mem_range.1 hr)]

/-- The flip of the element of the crossing of all the strands of `B` is the crossing
`τ_{w_0}` of `R(n s)`. -/
theorem diagFlip_halfLong :
    diagFlip Q (Multiset.replicate n s) (halfLong k s n) =
      longCross Q (Multiset.replicate n s) := by
  have h1 := longCross_eq (Q := Q) (ν := Multiset.replicate n s)
  rw [Multiset.card_replicate] at h1
  rw [h1, nilLong_eq_prod, halfLong, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  rw [Function.comp_apply, nilCyc_eq_prod, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  rw [Function.comp_apply, diagFlip_halfCross Q s n (List.mem_range.1 hj) (List.mem_range.1 hr)]

/-- The element of `R(n s)` of the diagram `b_n` of `B`, the staircase of dots followed by the
crossing of all the strands, is the flip of `x_1^{n-1} ⋯ x_{n-1} τ_{w_0}`. -/
theorem diagKLR_halfStair_mul_halfLong :
    diagKLR Q (Multiset.replicate n s) (halfStair k s n * halfLong k s n) =
      psi Q _ (stairDots Q (Multiset.replicate n s) * longCross Q (Multiset.replicate n s)) := by
  rw [← diagFlip_halfStair, ← diagFlip_halfLong, ← map_mul, diagFlip_apply, psi_psi]

theorem wordIdem_replicate :
    wordIdem Q (Multiset.replicate n s) (List.replicate n s) = 1 := by
  rw [wordIdem_of_eq (Multiset.coe_replicate n s)]
  exact idem_eq_one_of_forall_eq Q (forall_eq_replicate s n) _

theorem congr_psi_stairDots_mul_longCross {ν μ : Multiset I} (h : ν = μ) :
    KLRAlgebra.congr Q h (psi Q ν (stairDots Q ν * longCross Q ν)) =
      psi Q μ (stairDots Q μ * longCross Q μ) := by
  subst h
  rfl

/-- The arrows of `B` from the word of `n` letters `s` to itself are the ring `R(n s)`, the
nil Hecke ring of `n` strands: the comparison is a linear bijection which sends the identity to
`1`, a composite to the product, the arrow applied last on the left, and the arrow `b_n`, the
staircase of dots followed by the crossing of all the strands, to the flip of the idempotent
`e_{s,n} = x_1^{n-1} ⋯ x_{n-1} τ_{w_0}` of Khovanov and Lauda. -/
theorem exists_linearEquiv_end_replicate :
    ∃ e : HalfHom Q (List.replicate n s) (List.replicate n s) ≃ₗ[k]
        KLRAlgebra Q (n • ({s} : Multiset I)),
      e (Hom₂.one _ () _) = 1 ∧ (∀ η θ, e (Hom₂.comp η θ) = e θ * e η) ∧
        e (Hom₂.mk _ (halfStair k s n * halfLong k s n)
            (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n))) =
          psi Q _ (nilIdem Q s n) := by
  have hw : ((List.replicate n s : List I) : Multiset I) = Multiset.replicate n s :=
    Multiset.coe_replicate n s
  have h1 := wordIdem_replicate Q s n
  have hν : Multiset.replicate n s = n • ({s} : Multiset I) := (Multiset.nsmul_singleton s n).symm
  have hb : Function.Bijective (homKLR Q (Multiset.replicate n s) (List.replicate n s)
      (List.replicate n s)) := by
    refine ⟨homKLR_injective hw hw, fun r => ?_⟩
    obtain ⟨η, hη⟩ := exists_homKLR_eq (Q := Q) hw hw r
    exact ⟨η, by rw [hη, h1, one_mul, mul_one]⟩
  have e1 : homKLR Q (Multiset.replicate n s) _ _ (Hom₂.one _ () (List.replicate n s)) = 1 :=
    (homKLR_mk _).trans (by rw [diagKLR_one, mul_one, h1])
  have e3 : homKLR Q (Multiset.replicate n s) _ _
      (Hom₂.mk _ (halfStair k s n * halfLong k s n)
        (mul_mem_cells (halfStair_mem_cells s n) (halfLong_mem_cells s n))) =
      psi Q _ (stairDots Q (Multiset.replicate n s) * longCross Q (Multiset.replicate n s)) :=
    (homKLR_mk _).trans (by rw [h1, one_mul, diagKLR_halfStair_mul_halfLong])
  refine ⟨(LinearEquiv.ofBijective _ hb).trans (KLRAlgebra.congr Q hν).toLinearEquiv, ?_, ?_, ?_⟩
  · change KLRAlgebra.congr Q hν (homKLR Q _ _ _ (Hom₂.one _ () _)) = 1
    rw [e1, map_one]
  · intro η θ
    change KLRAlgebra.congr Q hν (homKLR Q _ _ _ (Hom₂.comp η θ)) =
      KLRAlgebra.congr Q hν (homKLR Q _ _ _ θ) * KLRAlgebra.congr Q hν (homKLR Q _ _ _ η)
    rw [homKLR_comp, map_mul]
  · change KLRAlgebra.congr Q hν (homKLR Q _ _ _ (Hom₂.mk _ _ _)) = _
    rw [e3]
    exact congr_psi_stairDots_mul_longCross Q hν

end Replicate

section Rat

variable {I : Type u}

/-- Over `ℚ`, the arrow `b_n` of `B` is not zero for any `n`: its element in the nil Hecke ring
is the flip of the idempotent of Khovanov and Lauda, which does not vanish in the polynomial
representation. -/
theorem halfDivCell_ne_zero (Q : I → I → MvPolynomial (Fin 2) ℚ) (s : I) (n : ℕ) :
    (halfDivCell s n : (halfWord (List.replicate n s) : ((PresentedBicategory.mk ()) :
        PresentedBicategory ℚ
      (fun (_ : I) (a : Unit) => a) (fun _ : HalfGen I => ()) HalfGen.dom HalfGen.cod
      fun _ x y => halfRel ℚ Q x y) ⟶ (PresentedBicategory.mk ())) ⟶ halfWord (List.replicate n s))
        ≠ 0 := by
  intro h
  have h1 := congrArg (halfKLR Q (Multiset.replicate n s) _ _) h
  rw [halfDivCell, halfKLR_cell, map_zero] at h1
  have h2 : wordIdem Q (Multiset.replicate n s) (List.replicate n s) *
      diagKLR Q (Multiset.replicate n s) (halfStair ℚ s n * halfLong ℚ s n) = 0 := h1
  rw [wordIdem_replicate, one_mul, diagKLR_halfStair_mul_halfLong] at h2
  have h3 := congrArg (psi Q _) h2
  rw [psi_psi, map_zero] at h3
  exact stairDots_mul_longCross_ne_zero Q (forall_eq_replicate s n) h3

end Rat

end KacMoody
