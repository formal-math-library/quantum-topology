/-
The graded polynomial representation at symmetric powers and at the halves of the Kirby colour.
-/
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.UnknotRanks
import Canon.Lemmas.FurtherNotions.SymColoured
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The colours of an unknot of framing zero

The polynomial representation, graded as the homology of the cables of the unknot of framing zero,
takes the colour `q^t Symᵐ` to a space of graded rank `q^t (q^m + q^(m-2) + … + q^(-m))` and each
half of the Kirby colour to the space with one line in each of the bidegrees `(0, 0)`, `(0, -2)`,
`(0, -4)` and so on (Hogancamp–Rose–Wedrich, §3.5).

## Main results

* `FurtherNotions.KirbyColour.finrank_symmetrizedPart_unknot`: the ranks at symmetric powers.
* `FurtherNotions.KirbyColour.finrank_colimit_unknot`: the ranks of the colimit of the stages.
* `FurtherNotions.KirbyColour.finrank_half_unknot`: the ranks of the value at a half.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat FoamCat.KirbyColour LaurentPolynomial

namespace FurtherNotions.KirbyColour

variable {k : Type} [Field k]

/-- At `q^t cᵐ` the monomials of degree `d` have `(d + m - t) / 2` variables. -/
theorem weight_of_mem_unknotPart {t : ℤ} {m : ℕ} {p : ℤ × ℤ}
    {F : (DottedTL.pol k).obj (DottedTL.obj k m)}
    (hF : F ∈ unknotPart (ShiftedDottedTL.obj k t m) p) {x : Fin m → Bool}
    (hx : DottedTL.flat m F x ≠ 0) : p.1 = 0 ∧ p.2 = 2 * (Kirby.Pol.weight x : ℤ) - m + t := by
  unfold unknotPart at hF
  split_ifs at hF with h
  · exact ⟨h, (mem_polPart_obj.1 hF x hx).symm⟩
  · rw [(Submodule.mem_bot k).1 hF, map_zero] at hx
    exact absurd rfl hx

/-- A colimit of zero spaces is zero. -/
theorem subsingleton_colimit {F : ℕ ⥤ ModuleCat.{0} k} (h : ∀ i, Subsingleton (F.obj i)) :
    Subsingleton ↑(colimit F) := by
  refine ModuleCat.subsingleton_of_isZero
    ((IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun i => ?_))
  have := h i
  exact (ModuleCat.isZero_of_subsingleton _).eq_of_src _ _

variable [CharZero k]

/-- The signed count of the monomials with `r` variables on the symmetrised vectors of a
bidegree. -/
def symCount (p : ℤ × ℤ) (t : ℤ) (m r : ℕ) :
    symmetrizedPart (unknotFunctor (k := k)) p (fun _ => t) (fun _ => m) →ₗ[k] k :=
  DottedTL.count m r ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _

/-- In the bidegree of the monomials with `r` variables the count is a coordinate. -/
theorem bijective_symCount {p : ℤ × ℤ} {t : ℤ} {m r : ℕ} (hr : r ≤ m) (h₁ : p.1 = 0)
    (h₂ : p.2 = 2 * (r : ℤ) - m + t) : Function.Bijective (symCount (k := k) p t m r) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun c => ?_⟩
  · rintro ⟨⟨g, hg⟩, F, hF⟩ h0
    refine Subtype.ext (Subtype.ext ?_)
    have hfix : (DottedTL.pol k).map (dottedSymmetrizer k t m).1 g = g := by
      obtain rfl := congrArg Subtype.val hF
      exact symmetrised_idem _ _ F.1
    refine eq_zero_of_count _ hfix fun r' hr' => ?_
    by_cases hrj : r' = r
    · subst hrj
      exact h0
    · refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · have hx0 : DottedTL.flat m g x = 0 := by
          by_contra hne
          have := (weight_of_mem_unknotPart hg hne).2
          simp only at this
          omega
        simp [hx0]
      · rfl
  · let x₀ : Fin m → Bool := fun l => decide ((l : ℕ) < r)
    have hx₀ : Kirby.Pol.weight x₀ = r := by
      simp only [Kirby.Pol.weight, x₀, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id]
      exact Fin.card_filter_val_lt.trans (min_eq_right hr)
    obtain ⟨F, hF⟩ := (DottedTL.flat_bijective (k := k) m).2
      (Pi.single x₀ (c * Kirby.Pol.sign k x₀))
    have hmem : F ∈ unknotPart (ShiftedDottedTL.obj k t m) p := by
      simp only [unknotPart, if_pos h₁]
      refine mem_polPart_obj.2 fun x hx => ?_
      obtain rfl : x = x₀ := by
        by_contra hne
        exact hx (by rw [hF, Pi.single_eq_of_ne hne])
      simp only [monomialDegree, hx₀, h₂]
    refine ⟨⟨_, ⟨F, hmem⟩, rfl⟩, ?_⟩
    change DottedTL.count _ _ ((DottedTL.pol k).map (dottedSymmetrizer k t m).1 F) = c
    rw [count_dottedSymmetrizer]
    change Kirby.Pol.signedCount k _ (DottedTL.flat m F) = c
    rw [hF]
    simp only [Kirby.Pol.signedCount]
    refine (Finset.sum_eq_single x₀ (fun x _ hx => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · rw [Pi.single_eq_of_ne hx, mul_zero, ite_self]
    · rw [if_pos hx₀, Pi.single_eq_same, mul_left_comm, Kirby.Pol.sign_mul_self, mul_one]

omit [CharZero k] in
omit [CharZero k] in
/-- In the other bidegrees there are no symmetrised vectors. -/
theorem subsingleton_symmetrizedPart {p : ℤ × ℤ} {t : ℤ} {m : ℕ}
    (h : ∀ r ≤ m, ¬ (p.1 = 0 ∧ p.2 = 2 * (r : ℤ) - m + t)) :
    Subsingleton (symmetrizedPart (unknotFunctor (k := k)) p (fun _ => t) (fun _ => m)) := by
  have hz : ∀ F : unknotPart (ShiftedDottedTL.obj k t m) p, F = 0 := fun F =>
    Subtype.ext ((DottedTL.flat_bijective m).1 (by
      rw [Submodule.coe_zero, map_zero]
      funext x
      by_contra hne
      exact h _ (weight_le x) (weight_of_mem_unknotPart F.2 hne)))
  exact ⟨fun x y => Subtype.ext ((hz x.1).trans (hz y.1).symm)⟩

/-- **The graded rank of the symmetrised vectors of `q^t cᵐ` is `q^t (q^m + … + q^(-m))`**, all in
homological degree `0`. -/
theorem finrank_symmetrizedPart_unknot (p : ℤ × ℤ) (t : ℤ) (m : ℕ) :
    (Module.finrank k
        (symmetrizedPart (unknotFunctor (k := k)) p (fun _ => t) (fun _ => m)) : ℤ) =
      if p.1 = 0 then
        ((∑ r ∈ Finset.range (m + 1), T (2 * (r : ℤ) - m + t) : LaurentPolynomial ℤ)).coeff p.2
      else 0 := by
  have hc : (∑ r ∈ Finset.range (m + 1), T (2 * (r : ℤ) - m + t) : LaurentPolynomial ℤ).coeff p.2 =
      ∑ r ∈ Finset.range (m + 1), if 2 * (r : ℤ) - m + t = p.2 then 1 else 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun r _ => T_apply _ _
  rw [hc]
  by_cases h : ∃ r ≤ m, p.1 = 0 ∧ p.2 = 2 * (r : ℤ) - m + t
  · obtain ⟨r, hr, h₁, h₂⟩ := h
    rw [(LinearEquiv.ofBijective _ (bijective_symCount hr h₁ h₂)).finrank_eq, Module.finrank_self,
      if_pos h₁, Finset.sum_eq_single r (fun r' _ hne => if_neg (by omega))
        fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hr)) h, if_pos h₂.symm, Nat.cast_one]
  · push Not at h
    have := subsingleton_symmetrizedPart (k := k) (p := p) (t := t) (m := m)
      fun r hr h' => h r hr h'.1 h'.2
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
    split_ifs with h₁
    · exact (Finset.sum_eq_zero fun r hr =>
        if_neg (h r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) h₁).symm).symm
    · rfl

/-- The count on a stage of a half in bidegree `(0, -2 j)`, of the monomials of all but `j` of the
strands. -/
def stageCount (a j i : ℕ) :
    (symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ)) fun _ : Fin 1 => a).obj i →ₗ[k]
      k :=
  symCount (0, -2 * (j : ℤ)) (-((a + 2 * i : ℕ) : ℤ)) (a + 2 * i) (a + 2 * i - j)

/-- On stages with at least `j` strands the count identifies the stage with the line. -/
theorem bijective_stageCount {a j i : ℕ} (h : j ≤ a + 2 * i) :
    Function.Bijective (stageCount (k := k) a j i) :=
  bijective_symCount (Nat.sub_le _ _) rfl (by push_cast [h]; ring)

/-- A map of the system changes the count by a sign. -/
theorem stageCount_map {a j i : ℕ} (h : j ≤ a + 2 * i)
    (x : (symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ)) fun _ : Fin 1 => a).obj i) :
    stageCount a j (i + 1) (((symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ))
      fun _ : Fin 1 => a).map (homOfLE (Nat.le_succ i))).hom x) = -stageCount a j i x := by
  unfold symmetrizedSystem
  rw [Functor.ofSequence_map_homOfLE_succ]
  have := count_transition (k := k) (t := -((a + 2 * i : ℕ) : ℤ))
    (s := -((a + 2 * (i + 1) : ℕ) : ℤ)) (a + 2 * i) (a + 2 * i - j) (by push_cast; ring) x.1.1
  rw [show a + 2 * i - j + 2 = a + 2 * (i + 1) - j by omega] at this
  exact this

/-- A map between stages with at least `j` strands is an isomorphism. -/
theorem isIso_unknotSystem_succ {a j i : ℕ} (h : j ≤ a + 2 * i) :
    IsIso ((symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ))
      fun _ : Fin 1 => a).map (homOfLE (Nat.le_succ i))) := by
  have h' : j ≤ a + 2 * (i + 1) := by omega
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun y => ?_⟩
  · refine (bijective_stageCount h).1 (neg_injective ?_)
    rw [← stageCount_map h, ← stageCount_map h]
    exact congrArg _ hxy
  · obtain ⟨x, hx⟩ := (bijective_stageCount (k := k) h).2 (-stageCount a j (i + 1) y)
    refine ⟨x, (bijective_stageCount h').1 ?_⟩
    rw [show stageCount a j (i + 1) _ = _ from stageCount_map h x, hx, neg_neg]

/-- From the stage with at least `j` strands on the maps of the system are isomorphisms. -/
theorem isEventuallyConstantFrom_unknotSystem {a j i : ℕ} (h : j ≤ a + 2 * i) :
    (symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ))
      fun _ : Fin 1 => a).IsEventuallyConstantFrom i := by
  intro i' f
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
  rw [Subsingleton.elim f (homOfLE (Nat.le_add_right i d))]
  induction d with
  | zero =>
    rw [Subsingleton.elim (homOfLE (Nat.le_add_right i 0)) (𝟙 i), CategoryTheory.Functor.map_id]
    infer_instance
  | succ d ih =>
    have := ih (homOfLE (Nat.le_add_right i d))
    have := isIso_unknotSystem_succ (k := k) (h.trans (by omega : a + 2 * i ≤ a + 2 * (i + d)))
    rw [← homOfLE_comp (Nat.le_add_right i d) (Nat.le_succ (i + d)), Functor.map_comp]
    exact IsIso.comp_isIso

/-- **Each half of the Kirby colour has one line on the unknot in each of the bidegrees
`(0, -2 j)`**, and nothing in the others. -/
theorem finrank_colimit_unknot (a : ℕ) (p : ℤ × ℤ) :
    Module.finrank k
        ↑(colimit (symmetrizedSystem (unknotFunctor (k := k)) p fun _ : Fin 1 => a)) =
      if p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2 then 1 else 0 := by
  split_ifs with hp
  · obtain ⟨h₁, h₂, h₃⟩ := hp
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = (0, -2 * (j : ℤ)) := by
      obtain ⟨r, hr⟩ := h₃
      exact ⟨r.natAbs, Prod.ext h₁ (by simp only; omega)⟩
    have hj : j ≤ a + 2 * j := by omega
    have : IsIso (colimit.ι (symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ))
        fun _ : Fin 1 => a) j) :=
      (isEventuallyConstantFrom_unknotSystem hj).isIso_ι_of_isColimit (colimit.isColimit _)
    rw [← (asIso (colimit.ι (symmetrizedSystem (unknotFunctor (k := k)) (0, -2 * (j : ℤ))
        fun _ : Fin 1 => a) j)).toLinearEquiv.finrank_eq,
      (LinearEquiv.ofBijective _ (bijective_stageCount hj)).finrank_eq, Module.finrank_self]
  · have h : ∀ i : ℕ, Subsingleton
        ((symmetrizedSystem (unknotFunctor (k := k)) p fun _ : Fin 1 => a).obj i) := fun i =>
      subsingleton_symmetrizedPart fun r hr h => hp ⟨h.1, by omega, by
        rw [Int.even_iff]
        omega⟩
    have := subsingleton_colimit h
    exact Module.finrank_zero_of_subsingleton

/-- **The polynomial representation of a half of the Kirby colour**: one line in each of the
bidegrees `(0, 0)`, `(0, -2)`, `(0, -4)` and so on. -/
theorem finrank_half_unknot {Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension (unknotFunctor (k := k)).toFunctor Ψ) (a : ℕ) (p : ℤ × ℤ) :
    Module.finrank k (Ψ.obj (fun _ => kirbyColourPart k a) p) =
      if p.1 = 0 ∧ p.2 ≤ 0 ∧ Even p.2 then 1 else 0 :=
  (nonempty_partsValue_iso hΨ p fun _ => a).some.toLinearEquiv.finrank_eq.trans
    (finrank_colimit_unknot a p)

end FurtherNotions.KirbyColour

end
