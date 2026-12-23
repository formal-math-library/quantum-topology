import Canon.Lemmas.Soergel.Coloured.Finite
import Canon.Lemmas.Soergel.Yified.Lefschetz.Values

/-!
# Finiteness of reduced homology over any field

The parts of the Rouquier complex of a braid word are finite-dimensional and vanish outside bounded
homological degrees and in small internal degrees.  So every part of reduced homology is
finite-dimensional, and in each quantum degree only finitely many parts are not zero, over a field
of any characteristic.

## Main results

* `FurtherTheory.pieceBound_rouquierEH`: the bounds for the Rouquier complex.
* `FurtherTheory.moduleFinite_reducedPiece`: the parts of reduced homology are finite-dimensional.
* `FurtherTheory.finite_reducedPiece`: finitely many of them are not zero in a quantum degree.
-/

open Soergel BimoduleComplex

noncomputable section

namespace FurtherTheory

section Complex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The bounds for the bimodule `B i`. -/
theorem pieceBound_soergel (i : Fin (n - 1)) : PieceBound (soergel k n i) 1 := by
  have h := pieceBound_subalgebraTensor (invariants k n i) (proj_mem_invariants k n i)
  exact ⟨fun p q => h.finite (p + 1) q, fun p q hpq => h.eq_bot (p + 1) q (by omega)⟩

/-- The bounds for a cone. -/
theorem pieceBound_cone {A B : BimoduleComplex k n} {c : ℤ} (hA : PieceBound A c)
    (hB : PieceBound B c) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) : PieceBound (cone A B f hf hd) c where
  finite p q := PieceBound.prod_finite _ _ (hA.finite p q) (hB.finite p q)
  eq_bot p q hpq := by
    change (A.piece p q).prod (B.piece p q) = ⊥
    rw [hA.eq_bot p q hpq, hB.eq_bot p q hpq, Submodule.prod_bot]

/-- The bounds for the Rouquier complex of a braid word grow with its length. -/
theorem pieceBound_rouquierEH (w : List (Fin (n - 1) × Bool)) :
    PieceBound (rouquierEH k n w) w.length := by
  induction w with
  | nil => exact PieceBound.regular k n
  | cons x w ih =>
    have hx : PieceBound (if x.2 then positiveEH k n x.1 else negativeEH k n x.1) 1 := by
      have hr := PieceBound.regular k n
      split_ifs
      · exact pieceBound_cone (pieceBound_soergel x.1)
          (hr.shift (-1) 1 1 (by omega) (by omega) (by omega)) _ _ _
      · exact pieceBound_cone (hr.shift 1 (-1) 1 (by omega) (by omega) (by omega))
          (pieceBound_soergel x.1) _ _ _
    have h := hx.tensor ih
    rwa [List.length_cons, Nat.cast_succ, add_comm]

end Complex

section Field

variable {k : Type} [Field k] {n : ℕ}

/-- The intersection of a finite-dimensional subspace with another one is finite-dimensional. -/
theorem moduleFinite_submoduleOf {V : Type} [AddCommGroup V] [Module k V] (N P : Submodule k V)
    [Module.Finite k ↥N] : Module.Finite k ↥(N.submoduleOf P) :=
  Module.Finite.of_injective
    ((P.subtype ∘ₗ (N.submoduleOf P).subtype).codRestrict N fun x => x.2)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ↥N => (z : V)) h))

/-- The parts at a base point are finite-dimensional when those of the complex are. -/
theorem moduleFinite_basepointPiece {M : BimoduleComplex k n} {c : ℤ} (hM : PieceBound M c)
    (S : Finset (Fin n)) (r : Fin n) (a j b : ℤ) :
    Module.Finite k ↥(M.basepointPiece S r a j b) := by
  have := hM.finite (a + 2 * j) b
  have : Module.Finite k ↥(M.koszulPiece S a j b) := Module.Finite.of_injective
    (LinearMap.pi fun I => (LinearMap.proj I ∘ₗ (M.koszulPiece S a j b).subtype).codRestrict
      (M.piece (a + 2 * j) b) fun φ => ((M.mem_koszulPiece S).1 φ.2 I).1)
    fun φ ψ h => Subtype.ext (funext fun I => congrArg Subtype.val (congrFun h I))
  have := moduleFinite_submoduleOf (M.koszulPiece S a j b) (LinearMap.ker (M.koszulOn S))
  have : Module.Finite k ↥(M.hochschildPiece S a j b) := Module.Finite.map _ _
  have : Module.Finite k ↥((M.hochschildPiece S a j b).map
    (LinearMap.range (TwistedAction.hochschildX M S r)).mkQ) := Module.Finite.map _ _
  have := moduleFinite_submoduleOf ((M.hochschildPiece S a j b).map
    (LinearMap.range (TwistedAction.hochschildX M S r)).mkQ)
    (LinearMap.ker (TwistedAction.basepointD M S r))
  exact Module.Finite.map _ _

/-- A part at a base point is zero when the part of the complex is. -/
theorem basepointPiece_eq_bot {M : BimoduleComplex k n} (S : Finset (Fin n)) (r : Fin n)
    {a j b : ℤ} (h : M.piece (a + 2 * j) b = ⊥) : M.basepointPiece S r a j b = ⊥ := by
  have hK : M.koszulPiece S a j b = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ => funext fun I => by
    have hI := ((M.mem_koszulPiece S).1 hφ I).1
    rw [h] at hI
    exact hI
  have hb : ∀ {V : Type} [AddCommGroup V] [Module k V] (P : Submodule k V),
      (⊥ : Submodule k V).submoduleOf P = ⊥ := fun P =>
    (Submodule.comap_bot _).trans P.ker_subtype
  have hH : M.hochschildPiece S a j b = ⊥ := by
    rw [hochschildPiece, hK, hb]
    exact Submodule.map_bot _
  rw [basepointPiece, hH, Submodule.map_bot, hb]
  exact Submodule.map_bot _

variable (w : List (Fin (n - 1) × Bool)) (r : Fin n)

/-- Every part of reduced homology is finite-dimensional, over any field. -/
theorem moduleFinite_reducedPiece (a q t : ℤ) :
    Module.Finite k ↥(reducedPiece k n w r a q t) := by
  obtain ⟨e, he⟩ : ∃ e, Multiplicative.toAdd
    (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e := ⟨_, rfl⟩
  by_cases ha : ∃ j : ℤ, 2 * j - n + e + 1 = a
  · obtain ⟨j, hj⟩ := ha
    rw [reducedPiece_eq_basepointPiece r he (a' := q - 2 * j - n + 1) (b := j + e - t) hj
      (by ring) (by ring)]
    exact moduleFinite_basepointPiece (pieceBound_rouquierEH w) _ _ _ _ _
  · rw [reducedPiece_eq_bot_of_parity r he fun j hj => ha ⟨j, hj⟩]
    infer_instance

/-- In each quantum degree only finitely many parts of reduced homology are not zero, over any
field. -/
theorem finite_reducedPiece (q : ℤ) :
    {x : ℤ × ℤ | reducedPiece k n w r x.1 q x.2 ≠ ⊥}.Finite := by
  obtain ⟨e, he⟩ : ∃ e, Multiplicative.toAdd
    (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) = e := ⟨_, rfl⟩
  refine (((Finset.Icc (0 : ℤ) (n - 1) ×ˢ Finset.Icc (-w.length : ℤ) w.length).image fun y =>
    (2 * y.1 - n + e + 1, y.1 - y.2 + e)).finite_toSet).subset fun x hx => ?_
  by_contra hc
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc,
    Prod.exists, not_exists, not_and] at hc
  refine hx ?_
  simp only [reducedPiece, iSup_eq_bot, he]
  intro a j b h1 _ h3
  by_cases hj : 0 ≤ j ∧ j ≤ n - 1
  · refine basepointPiece_eq_bot _ r ((pieceBound_rouquierEH w).eq_bot _ b ?_)
    by_contra hb
    exact hc j b ⟨hj, by omega⟩ (Prod.ext h1 h3)
  · exact basepointPiece_erase_eq_bot r a j b (by omega)

end Field

end FurtherTheory
