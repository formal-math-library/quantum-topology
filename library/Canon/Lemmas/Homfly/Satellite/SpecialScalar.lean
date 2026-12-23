/-
The scalar of the element of Aiston and Morton in two fields at once.
-/
import Canon.Lemmas.Homfly.AistonMorton

/-!
# The scalar `α` of a diagram is universal

Over every field of characteristic zero in which `s` is transcendental the element `e` of a
diagram satisfies `e * e = α • e` for the image `α ≠ 0` of one element of the universal admissible
ring, under the homomorphism that sends the indeterminate to `s ^ 2`.

## Main results

* `HeckeAlgebraB.ContentRep.UAdm.map_lift`: homomorphisms commute with these images.
* `Homfly.exists_mul_self_eq_lift`: the scalar, in two fields at once.
-/

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

namespace HeckeAlgebraB.ContentRep.UAdm

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism carries the universal homomorphism at a unit to the one at its image. -/
theorem map_lift (f : R →+* S) {t : Rˣ} (ht : Admissible t) {t' : Sˣ} (ht' : Admissible t')
    (e : f (t : R) = t') (a : UAdm) : f (lift ht a) = lift ht' a := by
  have h : f.comp (lift ht) = lift ht' := IsLocalization.ringHom_ext submonoid
    (Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by
      simp [lift_algebraMap, e]))
  exact RingHom.congr_fun h a

end HeckeAlgebraB.ContentRep.UAdm

namespace Homfly

/-- Two tableaux of one shape that list their cells in the same strict order are equal. -/
theorem std_eq_of_strictMono {n : ℕ} {P P' : Std n} (h : P.shape = P'.shape)
    (g : ℕ × ℕ ≃ ℕ × ℕ)
    (hP : ∀ i j : Fin n, i < j → toLex (g (P.box i)) < toLex (g (P.box j)))
    (hP' : ∀ i j : Fin n, i < j → toLex (g (P'.box i)) < toLex (g (P'.box j))) : P = P' := by
  have e : (fun a => toLex (g (P.box a))) = fun a => toLex (g (P'.box a)) := by
    have h₁ : StrictMono fun a => toLex (g (P.box a)) := fun i j hij => hP i j hij
    have h₂ : StrictMono fun a => toLex (g (P'.box a)) := fun i j hij => hP' i j hij
    refine (h₁.range_inj h₂).1 (Set.ext fun c => ?_)
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := Std.mem_shape.1 (h ▸ Std.mem_shape.2 ⟨i, rfl⟩ : P.box i ∈ P'.shape)
      exact ⟨j, congrArg (fun b => toLex (g b)) hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := Std.mem_shape.1 (h.symm ▸ Std.mem_shape.2 ⟨i, rfl⟩ : P'.box i ∈ P.shape)
      exact ⟨j, congrArg (fun b => toLex (g b)) hj⟩
  exact Std.ext fun a => g.injective (toLex.injective (congrFun e a))

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] (x s : Kˣ) (y r : Lˣ)

/-- **The scalar of a diagram in two fields**: it is the image of one universal element. -/
theorem exists_mul_self_eq_lift {z : K} {w : L} (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K))
    (hw : w = (r : L) - ((r⁻¹ : Lˣ) : L)) (hs : Transcendental ℤ (s : K))
    (hr : Transcendental ℤ (r : L)) (ht : Admissible (s * s)) (ht' : Admissible (r * r))
    (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    ∃ a : UAdm, UAdm.lift ht a ≠ 0 ∧ UAdm.lift ht' a ≠ 0 ∧
      braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) *
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) =
        UAdm.lift ht a • braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s μ h) ∧
      braidSkeinClass ((y⁻¹ : Lˣ) : L) w n (aistonMortonAt y r μ h) *
          braidSkeinClass ((y⁻¹ : Lˣ) : L) w n (aistonMortonAt y r μ h) =
        UAdm.lift ht' a • braidSkeinClass ((y⁻¹ : Lˣ) : L) w n (aistonMortonAt y r μ h) := by
  cases n with
  | zero =>
    refine ⟨1, ?_, ?_, ?_, ?_⟩
    · rw [map_one]; exact one_ne_zero
    · rw [map_one]; exact one_ne_zero
    · rw [map_one, one_smul, aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h, mul_one]
    · rw [map_one, one_smul, aistonMortonAt, braidSkeinClass_aistonMortonAt_zero y r μ h, mul_one]
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, hPr, hQr, hβ, hY, he⟩ := exists_youngElt x s hz μ h
    obtain ⟨P', Q', β', Y', hP', hPQ', hPr', hQr', hβ', hY', he'⟩ := exists_youngElt y r hw μ h
    have eP : P' = P := std_eq_of_strictMono (hP'.trans hP.symm) (Equiv.refl _)
      (fun i j hij => Prod.Lex.toLex_lt_toLex.2 (hPr' i j hij))
      fun i j hij => Prod.Lex.toLex_lt_toLex.2 (hPr i j hij)
    subst eP
    have eQ : Q' = Q := std_eq_of_strictMono (hPQ'.symm.trans hPQ) (Equiv.prodComm ℕ ℕ)
      (fun i j hij => Prod.Lex.toLex_lt_toLex.2 (hQr' i j hij))
      fun i j hij => Prod.Lex.toLex_lt_toLex.2 (hQr i j hij)
    subst eQ
    have eβ : β' = β := Equiv.ext fun a => P'.isStdSeq.1 ((hβ' a).trans (hβ a).symm)
    subst eβ
    obtain ⟨u, hu⟩ := isUnit_permT UAdm.tau β'
    have hY₀ : permT UAdm.tau β' * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
    obtain ⟨-, htr⟩ := admissible_and_injective_eval₂ hs
    obtain ⟨-, htr'⟩ := admissible_and_injective_eval₂ hr
    have ha := youngScalar_eq_lift (P := P') (Q := Q') ht β' Y hY hY₀
    have ha' := youngScalar_eq_lift (P := P') (Q := Q') ht' β' Y' hY' hY₀
    refine ⟨youngScalar UAdm.admissible_tau P' Q' β' ↑u⁻¹, ?_, ?_, ?_, ?_⟩
    · rw [← ha]
      exact youngScalar_ne_zero ht hPr hQr hPQ β' Y htr hβ hY
    · rw [← ha']
      exact youngScalar_ne_zero ht' hPr' hQr' hPQ' β' Y' htr' hβ' hY'
    · rw [← ha, aistonMortonAt, ← he, ← map_mul, ← rev_mul,
        youngElt_mul_self ht hPr hQr hPQ β' Y, map_smul, map_smul]
    · rw [← ha', aistonMortonAt, ← he', ← map_mul, ← rev_mul,
        youngElt_mul_self ht' hPr' hQr' hPQ' β' Y', map_smul, map_smul]

end Homfly
