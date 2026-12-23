/-
Self-dual local idempotents of `U` have almost orthonormal classes.
-/
import Canon.Lemmas.CategoryTheory.PositiveEvaluation
import Canon.Lemmas.KacMoody.Canonical.Form.UPairing
import Canon.Lemmas.KacMoody.Canonical.HomCategory
import Canon.Lemmas.KacMoody.Canonical.SortEvaluation

/-!
# Almost orthonormal classes

When evaluations in positive algebras control the 2-morphisms between two weights of `U`, the
shifts fixed by the symmetry of two local idempotents have no 2-morphisms between them in
negative degrees, and in degree zero only scalars or isomorphisms. So elements of `AU̇` fixed by
the bar involution with these classes are almost orthonormal for Lusztig's form.

* `KacMoody.U.exists_powerSeries_form_self`: the square length lies in `1 + q ℤ[[q]]`.
* `KacMoody.U.exists_powerSeries_form_of_ne`: different classes pair into `q ℚ[[q]]`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory
open scoped RatFunc

namespace CategoryTheory.Bicategory.Grading

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b : B} {f g : a ⟶ b}

/-- Mutually inverse homogeneous 2-morphisms of opposite degrees between two idempotents
identify the classes of their shifts. -/
theorem classOfShiftedIdem_eq_of_inverse {e : f ⟶ f} {e' : g ⟶ g} (hi : e ≫ e = e)
    (hi' : e' ≫ e' = e') (he : e ∈ deg f f 0) (he' : e' ∈ deg g g 0) {s t : ℤ} {x : f ⟶ g}
    {y : g ⟶ f} (hx : x ∈ deg f g (s - t)) (hy : y ∈ deg g f (t - s)) (hxy : x ≫ y = e)
    (hyx : y ≫ x = e') :
    SplitGrothendieck.classOfShiftedIdem f s e hi he =
      SplitGrothendieck.classOfShiftedIdem g t e' hi' he' :=
  SplitGrothendieck.classOfIdem_eq_of_factor _ _
    (⟨x, hx⟩ : (Shifted.Hom.mk f s : Shifted.mk a ⟶ Shifted.mk b) ⟶ Shifted.Hom.mk g t)
    ⟨y, hy⟩ (Subtype.ext hxy) (Subtype.ext hyx)

end CategoryTheory.Bicategory.Grading

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)] (C : QuantumGroup.CartanDatum I)
  (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
  (γ' : ∀ lam mu : X,
    letI := grading k α h Q c C hα hQ0 hQ
    QuantumGroup.AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ((SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu))))
  (hcomp : letI := grading k α h Q c C hα hQ0 hQ
    ∀ (lam mu nu : X) (x : QuantumGroup.AUdot.Hom C α h mu nu)
      (y : QuantumGroup.AUdot.Hom C α h lam mu),
      γ' lam nu (QuantumGroup.AUdot.comp C α h lam mu nu x y) = γ' lam mu y ≫ γ' mu nu x)
  (hdiv : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + QuantumGroup.Udot.wtDiv α w = mu),
    γ' lam mu (QuantumGroup.AUdot.divWord C α h w lam mu hw) =
      divClass k α h Q c C hα hQ0 hQ w lam mu hw)
  (hhalf : letI := grading k α h Q c C hα hQ0 hQ
    ∀ (lam mu : X) (w w' : List I)
      (hw : lam + QuantumGroup.Udot.wtDiv α (w.map fun i => ((-1 : ℤˣ), i, 1)) = mu)
      (hw' : lam + QuantumGroup.Udot.wtDiv α (w'.map fun i => ((-1 : ℤˣ), i, 1)) = mu) (n : ℤ),
      (Module.finrank k (Grading.HBar (k := k) (smul_mem_grading_deg C hα hQ0 hQ)
          (word k α h Q c (w.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw)
          (word k α h Q c (w'.map fun i => ((-1 : ℤˣ), i, 1)) lam mu hw') n) : ℚ) =
        (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (QuantumGroup.LusztigFree.form C
          (QuantumGroup.LusztigFree.word w) (QuantumGroup.LusztigFree.word w'))).coeff n)
  {lam mu : X} {κ : Type*} {l : Filter κ} [l.NeBot] {A : κ → Type*} [∀ m, Ring (A m)]
  [∀ m, Algebra k (A m)] {𝒜 : ∀ m, ℤ → Submodule k (A m)}
  (E : GradedPieces.Evaluations k (C := obj k α h Q c lam ⟶ obj k α h Q c mu)
    (fun f g => degreeSubmodule C hα hQ0 hQ f g) κ l A 𝒜)

include hQsymm ht hcomp hdiv hhalf E in
/-- A bar invariant element with the class of a self-dual shift of a local idempotent has square
length in `1 + q ℤ[[q]]`. -/
theorem exists_powerSeries_form_self [CharZero k] {β : QuantumGroup.AUdot.Hom C α h lam mu}
    (hbar : QuantumGroup.Udot.bar C α h lam mu β.1 = β.1)
    {f : obj k α h Q c lam ⟶ obj k α h Q c mu} {e : f ⟶ f} {s : ℤ}
    (hloc : GradedPieces.IsLocalIdem k (fun f g => degreeSubmodule C hα hQ0 hQ f g) e)
    (hs : GradedPieces.IsSelfDual k (fun f g => degreeSubmodule C hα hQ0 hQ f g) E.dual e s)
    (hβ : letI := grading k α h Q c C hα hQ0 hQ
      γ' lam mu β = SplitGrothendieck.classOfShiftedIdem f s e hloc.2.1 hloc.1) :
    ∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (QuantumGroup.Udot.form C α h lam mu β.1 β.1) =
        1 + HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have hcut : ∀ {m : ℤ}, ∀ x ∈ Grading.deg f f m, e ≫ x ≫ e ∈ Grading.deg f f m :=
    fun x hx => Grading.mem_of_eq (by ring) (Grading.comp_mem hloc.1 (Grading.comp_mem hx hloc.1))
  have hfix : ∀ x : f ⟶ f, e ≫ (e ≫ x ≫ e) ≫ e = e ≫ x ≫ e := fun x => by
    simp [reassoc_of% hloc.2.1, hloc.2.1]
  have hzero : ∀ m < 0, ∀ x ∈ Grading.deg f f m, e ≫ x ≫ e = 0 := fun m hm x hx =>
    E.eq_zero_of_neg hloc hloc hs hs (n := m) (by omega) (hcut x hx) (hfix x)
  refine exists_powerSeries_form_eq C hα hQ0 hQ hQsymm ht γ' hcomp hdiv hhalf hbar s hloc.2.1
    hloc.1 hβ (fun m hm x hx => (hzero m hm x hx).symm ▸ zero_mem _) (fun x hx => ?_) fun he => ?_
  · obtain ⟨r, hr⟩ := E.exists_smul hloc hs (hcut x hx) (hfix x)
    exact ⟨r, by rw [hr, sub_self]; exact zero_mem _⟩
  · have h0 := Grading.comp_comp_eq_zero_of_mem_divisible he e e hzero
    rw [hloc.2.1, hloc.2.1] at h0
    exact hloc.2.2.1 h0

include hQsymm ht hcomp hdiv hhalf E in
/-- Bar invariant elements with different classes of self-dual shifts of local idempotents pair
into `q ℚ[[q]]`. -/
theorem exists_powerSeries_form_of_ne [CharZero k] {β β' : QuantumGroup.AUdot.Hom C α h lam mu}
    (hbar : QuantumGroup.Udot.bar C α h lam mu β.1 = β.1)
    {f g : obj k α h Q c lam ⟶ obj k α h Q c mu} {e : f ⟶ f} {e' : g ⟶ g} {s t : ℤ}
    (hloc : GradedPieces.IsLocalIdem k (fun f g => degreeSubmodule C hα hQ0 hQ f g) e)
    (hs : GradedPieces.IsSelfDual k (fun f g => degreeSubmodule C hα hQ0 hQ f g) E.dual e s)
    (hloc' : GradedPieces.IsLocalIdem k (fun f g => degreeSubmodule C hα hQ0 hQ f g) e')
    (hs' : GradedPieces.IsSelfDual k (fun f g => degreeSubmodule C hα hQ0 hQ f g) E.dual e' t)
    (hβ : letI := grading k α h Q c C hα hQ0 hQ
      γ' lam mu β = SplitGrothendieck.classOfShiftedIdem f s e hloc.2.1 hloc.1)
    (hβ' : letI := grading k α h Q c C hα hQ0 hQ
      γ' lam mu β' = SplitGrothendieck.classOfShiftedIdem g t e' hloc'.2.1 hloc'.1)
    (hne : γ' lam mu β ≠ γ' lam mu β') :
    ∃ p : PowerSeries ℚ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (QuantumGroup.Udot.form C α h lam mu β.1 β'.1) =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * p) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  have hcut : ∀ {m : ℤ}, ∀ x ∈ Grading.deg f g m, e ≫ x ≫ e' ∈ Grading.deg f g m :=
    fun x hx => Grading.mem_of_eq (by ring) (Grading.comp_mem hloc.1 (Grading.comp_mem hx hloc'.1))
  have hfix : ∀ x : f ⟶ g, e ≫ (e ≫ x ≫ e') ≫ e' = e ≫ x ≫ e' := fun x => by
    simp [reassoc_of% hloc.2.1, hloc'.2.1]
  refine exists_powerSeries_eq_X_mul _ fun n hn => ?_
  rw [coeff_form_eq_finrank C hα hQ0 hQ hQsymm ht γ' hcomp hdiv hhalf hbar s t hloc.2.1
    hloc'.2.1 hloc.1 hloc'.1 hβ hβ' n, Nat.cast_eq_zero]
  refine Grading.finrank_range_sandwich_eq_zero _ hloc.1 hloc'.1 rfl fun x hx => ?_
  by_cases h0 : e ≫ x ≫ e' = 0
  · exact h0.symm ▸ zero_mem _
  rcases hn.lt_or_eq with hn | rfl
  · exact absurd (E.eq_zero_of_neg hloc hloc' hs hs' (n := n + s - t) (by omega) (hcut x hx)
      (hfix x)) h0
  obtain ⟨y, hy, -, hxy, hyx⟩ := E.exists_inverse hloc hloc' hs hs' (x := e ≫ x ≫ e')
    (Grading.mem_of_eq (by ring) (hcut x hx)) (hfix x) h0
  exact absurd (hβ.trans ((Grading.classOfShiftedIdem_eq_of_inverse hloc.2.1 hloc'.2.1 hloc.1
    hloc'.1 (Grading.mem_of_eq (by ring) (hcut x hx)) hy hxy hyx).trans hβ'.symm)) hne

end KacMoody.U
