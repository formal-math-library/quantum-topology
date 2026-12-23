import Canon.Lemmas.GeometricCanonicalBasis.SequencePoints
import Mathlib.Algebra.Field.ZMod

/-!
# The number of exact sequences of representations over the field with two elements

* `RepSequence.natCard_eq`: if the middle term of an exact sequence `0 → W → V → T → 0` of
  representations of a graph has dimension one at every vertex, then it is given by the arrows, and
  only those from `W` to `T` have to be zero.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis.RepSequence

variable {I Ω : Type} {out inn : Ω → I} {t w : I → ℕ}

/-- If `V` has dimension one at every vertex, the number of exact sequences over the field with two
elements is `2 ^ n`, where `n` is the number of arrows that do not lead from `W` to `T`. -/
theorem natCard_eq [Finite Ω] (h : ∀ i, t i + w i = 1) :
    Nat.card (RepSequence out inn (ZMod 2) t w (Spec (.of (ZMod 2)))) =
      2 ^ Nat.card {h // t (out h) ≠ 0 ∨ w (inn h) ≠ 0} := by
  let S := Spec (.of (ZMod 2))
  have e : Γ(S, ⊤) ≃+* ZMod 2 := (Scheme.ΓSpecIso (.of (ZMod 2))).commRingCatIsoToRingEquiv
  have h₁ (a : Γ(S, ⊤)) (ha : a ≠ 0) : a = 1 := by
    refine e.injective ?_
    have := e.map_ne_zero_iff.2 ha
    revert this
    rw [map_one]
    generalize e a = b
    revert b
    decide
  let s : S := (default : PrimeSpectrum (ZMod 2))
  let v := (S.evaluation ⊤ s trivial).hom
  have hs (i) : Subsingleton (Fin ((t + w) i)) := by
    rw [Pi.add_apply, h]
    infer_instance
  have hinc (q : RepSequence out inn (ZMod 2) t w S) (i) : q.inc i = .of fun _ _ => 1 := by
    refine Matrix.ext fun a b => h₁ _ fun h₀ => ?_
    have := q.injective i s (a₁ := 0) (a₂ := Pi.single b 1) (by
      rw [Matrix.mulVec_zero, Matrix.mulVec_single_one]
      refine funext fun a' => ?_
      obtain rfl := Subsingleton.elim a a'
      exact (map_zero v).symm.trans (congrArg v h₀.symm))
    exact zero_ne_one ((congrFun this b).trans (Pi.single_eq_same _ _))
  have hproj (q : RepSequence out inn (ZMod 2) t w S) (i) : q.proj i = .of fun _ _ => 1 := by
    refine Matrix.ext fun a b => h₁ _ fun h₀ => ?_
    obtain ⟨u, hu⟩ := q.surjective i s (Pi.single a 1)
    have := (congrFun hu a).trans (Pi.single_eq_same _ _)
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_zero fun b' _ => ?_] at this
    · exact zero_ne_one this
    obtain rfl := Subsingleton.elim b b'
    exact mul_eq_zero_of_left ((congrArg v h₀).trans (map_zero v)) _
  let z (i) : Fin ((t + w) i) := ⟨0, (h i).ge⟩
  have hmul {m m' : Type} (i) (A : Matrix m (Fin ((t + w) i)) Γ(S, ⊤))
      (B : Matrix (Fin ((t + w) i)) m' Γ(S, ⊤)) (a b) : (A * B) a b = A a (z i) * B (z i) b := by
    exact (Matrix.mul_apply.trans (Finset.sum_eq_single (z i)
      (fun j _ hj => absurd (Subsingleton.elim j _) hj) fun hi => absurd (Finset.mem_univ _) hi))
  have hzero (q : RepSequence out inn (ZMod 2) t w S) (h₁ : Ω) (h₂ : t (out h₁) = 0)
      (h₃ : w (inn h₁) = 0) : pointMatrix q.mid h₁ (z _) (z _) = 0 := by
    have h₄ := congrFun (congrFun (q.mid_mul_inc h₁) (z _)) ⟨0, by have := h (out h₁); omega⟩
    have : IsEmpty (Fin (w (inn h₁))) := by rw [h₃]; infer_instance
    rw [hmul, hinc, Matrix.of_apply, mul_one, Matrix.mul_apply, Fintype.sum_empty] at h₄
    exact h₄
  refine (Nat.card_eq_of_bijective (β := {h // t (out h) ≠ 0 ∨ w (inn h) ≠ 0} → Γ(S, ⊤))
    (fun q h => pointMatrix q.mid h.1 (z _) (z _)) ⟨fun q q' hq => ?_, fun f => ?_⟩).trans ?_
  · refine (existsUnique q.mid q.inc q.proj q.proj_mul_inc q.injective q.surjective
      fun h => by rw [q.proj_mul_mid, Matrix.mul_assoc, q.proj_mul_inc, Matrix.mul_zero]).unique
      ⟨rfl, rfl, rfl⟩ ⟨hom_repSpace_ext (Spec.homEquiv.injective (CommRingCat.hom_ext
        (Subsingleton.elim _ _))) fun h₁ => Matrix.ext fun a b => ?_,
        funext fun i => (hinc _ _).trans (hinc _ _).symm,
        funext fun i => (hproj _ _).trans (hproj _ _).symm⟩
    obtain rfl := Subsingleton.elim (z _) a
    obtain rfl := Subsingleton.elim (z _) b
    by_cases h₂ : t (out h₁) ≠ 0 ∨ w (inn h₁) ≠ 0
    · exact (congrFun hq ⟨h₁, h₂⟩).symm
    · rw [not_or, not_not, not_not] at h₂
      rw [hzero q' h₁ h₂.1 h₂.2, hzero q h₁ h₂.1 h₂.2]
  · classical
    let x : S ⟶ repSpace out inn (ZMod 2) (t + w) :=
      AffineSpace.homOfVector (𝟙 S) fun p => if h₂ : _ then f ⟨p.1, h₂⟩ else 0
    have hx (h₁ a b) : pointMatrix x h₁ a b = if h₂ : _ then f ⟨h₁, h₂⟩ else 0 :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    obtain ⟨q, ⟨hq, -⟩, -⟩ := existsUnique x (fun _ => .of fun _ _ => 1)
      (fun _ => .of fun _ _ => 1) (fun i => Matrix.ext fun a b => by
        have := h i
        have := a.2
        have := b.2
        omega)
      (fun i => injective_mulVec_of_mul_eq_one (B := .of fun _ _ => 1) (Matrix.ext fun a b => by
        obtain rfl : a = b := Fin.ext (by have := h i; omega)
        rw [hmul, Matrix.one_apply_eq]
        exact mul_one _))
      (fun i => surjective_mulVec_of_mul_eq_one (B := .of fun _ _ => 1) (Matrix.ext fun a b => by
        obtain rfl : a = b := Fin.ext (by have := h i; omega)
        rw [hmul, Matrix.one_apply_eq]
        exact mul_one _)) fun h₁ => Matrix.ext fun a b => by
        rw [hmul, hmul, hx, dif_neg, mul_zero, zero_mul, Matrix.zero_apply]
        have := h (out h₁)
        have := h (inn h₁)
        have := a.2
        have := b.2
        omega
    exact ⟨q, funext fun h₁ => (congrArg (pointMatrix · h₁.1 _ _) hq).trans
      ((hx _ _ _).trans (dif_pos h₁.2))⟩
  · rw [Nat.card_fun, Nat.card_congr e.toEquiv, Nat.card_zmod]

end ComparisonTheorems.GeometricCanonicalBasis.RepSequence
