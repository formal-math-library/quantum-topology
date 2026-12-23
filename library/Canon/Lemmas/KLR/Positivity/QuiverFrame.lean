/-
Positive frames of the algebras of an acyclic quiver.
-/
import Canon.Lemmas.KLR.Positivity.Descent
import Canon.Lemmas.KLR.Positivity.RealFrame
import Canon.Lemmas.KLR.Positivity.Relabel
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Positive frames for acyclic quivers

Let the arrows of a quiver increase a function to an ordered set. The vertices that occur in `ν` are
finitely many, and after a renaming the arrows between them go upwards in an order, so over the
reals and hence over every field of characteristic zero `R(ν)` has a positive frame.

* `KLRAlgebra.hasPositiveFrame_orientedDatum`
-/

open QuantumGroup QuantumGroup.PositivityRoute

universe u v w

namespace KLRAlgebra

variable {I : Type u}

/-- The matrix of a quiver in other labels is the matrix of the renamed quiver. -/
theorem orientedDatum_comp_embedding {J : Type*} {k : Type v} [CommRing k] (e : J ↪ I)
    (Γ : Quiver.{w} I) :
    orientedDatum (k := k) (⟨fun x y => Γ.Hom (e x) (e y)⟩ : Quiver.{w} J) =
      fun x y => orientedDatum Γ (e x) (e y) := by
  funext x y
  rcases eq_or_ne x y with rfl | h
  · simp [orientedDatum]
  · simp [orientedDatum, h, e.injective.ne h]

/-- **`R(ν)` of a quiver without oriented cycles has a positive frame** over every field of
characteristic zero. -/
theorem hasPositiveFrame_orientedDatum {O : Type*} [LinearOrder O] (Γ : Quiver.{w} I) (r : I → O)
    (hr : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → r i < r j) (c : I → I → ℤ) (hc : ∀ i, c i i = 2)
    (hc' : ∀ i j, i ≠ j →
      c i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ))
    (k : Type v) [Field k] [CharZero k] (ν : Multiset I) :
    Submodule.HasPositiveFrame (grading c (orientedDatum (k := k) Γ) ν) := by
  classical
  -- the vertices of `ν` in an order in which the arrows go upwards
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin {i // i ∈ ν}
  set e : Fin n ↪ I := ((Tuple.sort fun a => r (e₀.symm a)).trans e₀.symm).toEmbedding.trans
    (Function.Embedding.subtype _)
  have he : ∀ i ∈ ν, ∃ x, e x = i := fun i hi =>
    ⟨(Tuple.sort fun a => r (e₀.symm a)).symm (e₀ ⟨i, hi⟩), by simp [e]⟩
  let Γ' : Quiver.{w} (Fin n) := ⟨fun x y => Γ.Hom (e x) (e y)⟩
  have hup : ∀ x y : Fin n, x ≠ y → Nat.card (Γ.Hom (e x) (e y)) ≠ 0 → x < y := fun x y hxy h => by
    by_contra hle
    exact (hr _ _ (e.injective.ne hxy) h).not_ge
      (Tuple.monotone_sort (fun a => r (e₀.symm a)) (not_lt.1 hle))
  have hsym : ∀ i j, c i j = c j i := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · rfl
    · rw [hc' i j h, hc' j i h.symm, add_comm]
  let C : CartanDatum (Fin n) :=
    { cartan := Matrix.of fun x y => c (e x) (e y)
      d := fun _ => 1
      cartan_diag := fun x => hc (e x)
      cartan_nonpos := fun x y h => by
        change c (e x) (e y) ≤ 0
        rw [hc' _ _ (e.injective.ne h)]
        simp
      d_pos := fun _ => Nat.one_pos
      symm := fun x y => by
        simp only [Nat.cast_one, one_mul, Matrix.of_apply]
        exact hsym _ _ }
  have hCc : ∀ x y, c (e x) (e y) = C.pairing x y := fun x y => by
    simp [C, CartanDatum.pairing]
  have hΓ : ∀ x y, x ≠ y → Nat.card (Γ'.Hom x y) = arrows C x y := fun x y h => by
    change Nat.card (Γ.Hom (e x) (e y)) = _
    unfold arrows
    split_ifs with hlt
    · have h0 : Nat.card (Γ.Hom (e y) (e x)) = 0 :=
        by_contra fun h0 => hlt.not_gt (hup y x h.symm h0)
      rw [← hCc, hc' _ _ (e.injective.ne h), h0]
      simp
    · exact by_contra fun h0 => hlt (hup x y h h0)
  have hC : ∀ x, C.pairing x x = 2 := fun x => by rw [← hCc]; exact hc (e x)
  have : Fact (IsHomogeneous (fun x y => c (e x) (e y)) (orientedDatum (k := ℝ) Γ')) :=
    ⟨isHomogeneous_orientedDatum_pairing Γ' _ C hΓ hC hCc⟩
  have hreal := fun μ => hasPositiveFrame_real Γ' (ν := μ) C hΓ hC _ hCc
  rw [orientedDatum_comp_embedding e Γ] at hreal
  exact hasPositiveFrame_of_hasPositiveFrame c Γ hsym (fun i => by rw [hc]; exact two_pos)
    (isHomogeneous_orientedDatum Γ c hc hc') ℝ (hasPositiveFrame_relabel e _ c he hreal) k

end KLRAlgebra
