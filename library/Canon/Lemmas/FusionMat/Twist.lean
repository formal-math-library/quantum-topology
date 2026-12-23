import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.Realization
import Canon.TensorCat.Ribbon

/-!
# Twists of the matrix model

* `FusionMat.scalarAut`: units `c s`, one for each label, give an automorphism of the identity
  functor of the matrix model, which multiplies every summand of label `s` by `c s`.
* `FusionMat.scalarAut_app_unitObj`: on the object of the label `s` it is `c s` times the
  identity.
* `FusionMat.isTwist_scalarAut`: it is a twist of the braided matrix model when
  `c u = R s t u * R t s u * c s * c t` for every channel `u` of `s ⊗ t`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace FusionMat

open scoped Classical

attribute [local instance] Obj.fintype

variable {k : Type v} [CommRing k] {S : Type u}

/-- The diagonal matrix with the entry `c s` at the indices of label `s`. -/
noncomputable def scalarMat (c : S → k) (X : Obj k S) : Matrix X.1 X.1 k :=
  fun i j => if i = j then (X.2.2 i).elim 0 c else 0

/-- The entries of the diagonal matrix of a scalar function. -/
theorem scalarMat_apply (c : S → k) (X : Obj k S) (i j : X.1) :
    scalarMat c X i j = if i = j then (X.2.2 i).elim 0 c else 0 := rfl

/-- The diagonal matrix of a scalar function is a morphism. -/
theorem scalarMat_mem (c : S → k) (X : Obj k S) : scalarMat c X ∈ homSubmodule X X := by
  intro i j h
  rw [scalarMat_apply]
  split_ifs with hij
  · subst hij
    rw [not_and, ne_eq, not_not] at h
    rw [h rfl]
    rfl
  · rfl

/-- The endomorphism that multiplies every summand of label `s` by `c s`. -/
noncomputable def scalarEnd (c : S → k) (X : Obj k S) : X ⟶ X :=
  ⟨scalarMat c X, scalarMat_mem c X⟩

/-- Composition on the right with a scalar endomorphism multiplies the columns. -/
theorem comp_scalarEnd_val (c : S → k) {X Y : Obj k S} (f : X ⟶ Y) (i : X.1) (j : Y.1) :
    (f ≫ scalarEnd c Y).1 i j = f.1 i j * (Y.2.2 j).elim 0 c := by
  rw [comp_val, Finset.sum_eq_single j]
  · exact congrArg _ (if_pos rfl)
  · intro l _ hl
    rw [show (scalarEnd c Y).1 l j = _ from scalarMat_apply c Y l j, if_neg hl, mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

/-- Composition on the left with a scalar endomorphism multiplies the rows. -/
theorem scalarEnd_comp_val (c : S → k) {X Y : Obj k S} (f : X ⟶ Y) (i : X.1) (j : Y.1) :
    (scalarEnd c X ≫ f).1 i j = (X.2.2 i).elim 0 c * f.1 i j := by
  rw [comp_val, Finset.sum_eq_single i]
  · exact congrArg (· * _) (if_pos rfl)
  · intro l _ hl
    rw [show (scalarEnd c X).1 i l = _ from scalarMat_apply c X i l, if_neg (Ne.symm hl), zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Scalar endomorphisms compose by multiplying their scalar functions. -/
theorem scalarEnd_comp_scalarEnd {c c' : S → k} (h : ∀ s, c s * c' s = 1) (X : Obj k S) :
    scalarEnd c X ≫ scalarEnd c' X = 𝟙 X := by
  apply hom_ext
  intro i j
  rw [comp_scalarEnd_val, id_val, show (scalarEnd c X).1 i j = _ from scalarMat_apply c X i j]
  by_cases hij : i = j
  · subst hij
    rcases hi : X.2.2 i with _ | s
    · simp
    · simp [h s]
  · simp [hij]

/-- The automorphism of the identity functor of the matrix model that multiplies every summand
of label `s` by the unit `c s`. -/
noncomputable def scalarAut (c : S → kˣ) : 𝟭 (Obj k S) ≅ 𝟭 (Obj k S) :=
  NatIso.ofComponents
    (fun X => ⟨scalarEnd (fun s => (c s : k)) X, scalarEnd (fun s => (↑(c s)⁻¹ : k)) X,
      scalarEnd_comp_scalarEnd (fun s => (c s).mul_inv) X,
      scalarEnd_comp_scalarEnd (fun s => (c s).inv_mul) X⟩)
    fun {X Y} f => by
      apply hom_ext
      intro i j
      change (f ≫ scalarEnd _ Y).1 i j = (scalarEnd _ X ≫ f).1 i j
      rw [comp_scalarEnd_val, scalarEnd_comp_val]
      by_cases h : X.2.2 i = Y.2.2 j ∧ X.2.2 i ≠ none
      · rw [← h.1, mul_comm]
      · rw [val_eq_zero f h, zero_mul, mul_zero]

/-- On the object of a label the scalar automorphism is that multiple of the identity. -/
theorem scalarAut_app_unitObj (c : S → kˣ) (s : S) :
    (scalarAut c).hom.app (unitObj s) = (c s : k) • 𝟙 (unitObj (k := k) s) := by
  apply hom_ext
  intro i j
  rw [unitObj_smul_id_val]
  exact if_pos ((eq_star i).trans (eq_star j).symm)

variable [Fintype S] [DecidableEq S] {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
  {F G : S → S → S → S → S → S → k} {e : S}

/-- A scalar automorphism is a twist of the braided matrix model when the scalar of every
channel is the monodromy times the scalars of the two factors. -/
theorem isTwist_scalarAut (h : Coherent N F G e) (hN : SymmFusion N) {R R' : S → S → S → k}
    (hR : FSymbol.IsInverseBraiding N R R') (hH : FSymbol.HexagonForward F R)
    (hH' : FSymbol.HexagonForward F R') (c : S → kˣ)
    (hc : ∀ s t u, N s t u → (c u : k) = R s t u * R t s u * ((c s : k) * c t)) :
    letI := monoidalCategory N F G e h
    letI := braidedCategory h hN hR hH hH'
    TensorCat.IsTwist (scalarAut c) := by
  intro X Y
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  change scalarMat (fun s => (c s : k)) (tensorObj N X Y) (i, j, u) (i', j', u') =
    (braidHom hN R X Y ≫ braidHom hN R Y X ≫
      tensorHom N (scalarEnd (fun s => (c s : k)) X) (scalarEnd (fun s => (c s : k)) Y)).1
        (i, j, u) (i', j', u')
  rw [braidHom_comp_val, braidHom_comp_val, tensorHom_val, tensorMat_apply,
    show (scalarEnd (fun s => (c s : k)) X).1 i i' = _ from scalarMat_apply _ X i i',
    show (scalarEnd (fun s => (c s : k)) Y).1 j j' = _ from scalarMat_apply _ Y j j',
    scalarMat_apply, tensorObj_lbl]
  by_cases hc' : i = i' ∧ j = j' ∧ u = u'
  swap
  · rw [if_neg (fun h' => hc' (by simpa using h'))]
    by_cases h1 : i = i'
    · by_cases h2 : j = j'
      · have h3 : u ≠ u' := fun h3 => hc' ⟨h1, h2, h3⟩
        simp [h3]
      · simp [h2]
    · simp [h1]
  obtain ⟨rfl, rfl, rfl⟩ := hc'
  rw [if_pos rfl, if_pos rfl, if_pos rfl]
  rcases hX : X.2.2 i with _ | s
  · simp [tensorLabel, admR_none_left]
  rcases hY : Y.2.2 j with _ | t
  · simp [tensorLabel, admR_none_right]
  by_cases hst : N s t u
  · simp [tensorLabel, admR_some, hst, hN s t u hst, hc s t u hst, mul_assoc]
  · simp [tensorLabel, admR_some, hst]

end FusionMat
