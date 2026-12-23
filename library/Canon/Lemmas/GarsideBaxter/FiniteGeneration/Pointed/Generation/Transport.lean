import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.CartanTypeDatum
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.LowerBound
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Maximal
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Relations.Serre

/-!
# Braidings with the same diagram and families in maximal families

A braiding over a finite abelian group is large when no prime below eleven divides its order.  A
braiding with the same diagram as one of finite Cartan type, such as its transpose, has the same
datum and the same dimension of the Nichols algebra.  The strings of a family contained in a
maximal one are those of the maximal one, so they satisfy the Serre and linking relations.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Datum.isLargeBraiding`: largeness.
* `GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum.exists_of_hasSameDiagram`: the datum.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.exists_maximal_of_injective`: maximal
  families over a group of group-like elements.
* `GarsideBaxter.FiniteGeneration.Pointed.SkewFamily.exists_string_eq_smul`: the relations of any
  family.
-/

noncomputable section

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k Γ ι : Type*} [Field k] [CommGroup Γ]

/-- A braiding over a finite group without small prime factors in its order is large. -/
theorem Datum.isLargeBraiding [Finite Γ]
    (h : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ) (D : Datum k Γ ι) :
    IsLargeBraiding D.braiding :=
  ⟨Nat.card Γ, Nat.card_pos, h, fun i j => by
    rw [Datum.braiding, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
      Units.val_one]⟩

section Transport

variable [Fintype ι] [DecidableEq ι] {q q' : ι → ι → k}

/-- **A braiding with the same diagram has the same datum**, with the same orders of the roots. -/
theorem CartanTypeDatum.exists_of_hasSameDiagram (T : CartanTypeDatum q)
    (hq : IsLargeBraiding q') (h : HasSameDiagram q' q) :
    ∃ T' : CartanTypeDatum q', T'.C = T.C ∧ ∏ r, T'.rootOrder r = ∏ r, T.rootOrder r := by
  refine ⟨{
    T with
    cartan_eq := T.cartan_eq.trans (Matrix.ext fun i j => by
      simp only [stringMatrix, Matrix.of_apply, h.stringLength_eq])
    large := hq
    diag_ne_one := fun i => h.1 i ▸ T.diag_ne_one i
    isCartan :=
      { T.isCartan with edge := fun i j => by rw [h.2, T.isCartan.edge, h.1] }
    diag := fun i => (h.1 i).trans (T.diag i)
    orderOf_ζ := fun i => (T.orderOf_ζ i).trans (congrArg orderOf (h.1 i).symm) }, rfl, ?_⟩
  exact Finset.prod_congr rfl fun r _ => congrArg orderOf (h.1 _)

end Transport

variable {A : Type*} [Ring A] [Bialgebra k A]

namespace SkewFamily

/-- **Maximal families exist** over every group of group-like elements. -/
theorem exists_maximal_of_injective [IsAlgClosed k] [CharZero k] [Finite Γ] [FiniteDimensional k A]
    (group : Γ →* A) (hgl : ∀ a, IsGroupLikeElem k (group a)) (hinj : Function.Injective group) :
    ∃ (m : ℕ) (F : SkewFamily k A Γ (Fin m)), F.group = group ∧ F.IsMaximal := by
  let F₀ : SkewFamily k A Γ (Fin 0) :=
    { g := Fin.elim0
      χ := Fin.elim0
      group := group
      isGroupLikeElem := hgl
      x := Fin.elim0
      comul_x := fun i => i.elim0
      group_mul_x := fun _ i => i.elim0
      linearIndependent := by
        refine LinearIndependent.sum_type (linearIndependent_group hgl hinj)
          (linearIndependent_empty_type) ?_
        rw [Set.range_eq_empty (fun p : Γ × Fin 0 => group p.1 * p.2.elim0), Submodule.span_empty]
        exact disjoint_bot_right }
  obtain ⟨m, F, -, hF, hmax, -⟩ := F₀.exists_maximal
  exact ⟨m, F, hF, hmax⟩

/-- A family contained in another one has the same strings. -/
theorem string_eq_of_embedding {κ : Type*} (F : SkewFamily k A Γ ι) (F' : SkewFamily k A Γ κ)
    (e : ι → κ) (he : ∀ i, F'.x (e i) = F.x i ∧ F'.g (e i) = F.g i ∧ F'.χ (e i) = F.χ i)
    (i j : ι) (n : ℕ) : F'.string (e i) (e j) n = F.string i j n := by
  have hq : ∀ a b, F'.braiding (e a) (e b) = F.braiding a b := fun a b => by
    simp only [Datum.braiding, (he a).2.1, (he b).2.2]
  induction n with
  | zero => rw [string_zero, string_zero, (he j).1]
  | succ n ih => rw [string_succ, string_succ, ih, (he i).1, hq, hq]

variable [Fintype ι] [DecidableEq ι] [IsAlgClosed k] [CharZero k] [Finite Γ] [FiniteDimensional k A]

/-- **Serre and linking relations of any family** in a finite-dimensional bialgebra. -/
theorem exists_string_eq_smul (hΓ : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ)
    (F : SkewFamily k A Γ ι) (T : CartanTypeDatum F.braiding) {i j : ι} (hij : i ≠ j) :
    (T.C.cartan i j < 0 → F.string i j (1 - T.C.cartan i j).toNat = 0) ∧
      ∃ c : k, F.string i j ((-T.C.cartan i j).toNat + 1) =
          c • (1 - F.group (F.g i ^ ((-T.C.cartan i j).toNat + 1) * F.g j)) ∧
        (F.χ i ^ ((-T.C.cartan i j).toNat + 1) * F.χ j ≠ 1 →
          F.string i j ((-T.C.cartan i j).toNat + 1) = 0) := by
  have := Fintype.ofFinite Γ
  let e₀ := Fintype.equivFin ι
  let F₁ : SkewFamily k A Γ (Fin (Fintype.card ι)) :=
    { g := F.g ∘ e₀.symm
      χ := F.χ ∘ e₀.symm
      group := F.group
      isGroupLikeElem := F.isGroupLikeElem
      x := F.x ∘ e₀.symm
      comul_x := fun _ => F.comul_x _
      group_mul_x := fun a _ => F.group_mul_x a _
      linearIndependent := by
        have h := F.linearIndependent.comp _
          ((Equiv.refl Γ).sumCongr ((Equiv.refl Γ).prodCongr e₀.symm)).injective
        convert h using 1
        ext (a | ⟨a, b⟩) <;> rfl }
  obtain ⟨m, F', e₁, hg, hmax, hx⟩ := F₁.exists_maximal
  have := F'.moduleFinite_nullQuotient
  obtain ⟨T'⟩ := CartanTypeDatum.nonempty (F'.toDatum.isLargeBraiding hΓ)
  have he : ∀ a, F'.x (e₁ (e₀ a)) = F.x a ∧ F'.g (e₁ (e₀ a)) = F.g a ∧
      F'.χ (e₁ (e₀ a)) = F.χ a := fun a => by simpa [F₁] using hx (e₀ a)
  have hq : ∀ a b, F'.braiding (e₁ (e₀ a)) (e₁ (e₀ b)) = F.braiding a b := fun a b => by
    simp only [Datum.braiding, (he a).2.1, (he b).2.2]
  have hinj : e₁ (e₀ i) ≠ e₁ (e₀ j) := fun h => hij (e₀.injective (e₁.injective h))
  have ha : T'.C.cartan (e₁ (e₀ i)) (e₁ (e₀ j)) = T.C.cartan i j := by
    simp [T'.cartan_eq, T.cartan_eq, stringMatrix, stringLength, hij, hinj, hq]
  have hs := F.string_eq_of_embedding F' _ he i j
  refine ⟨fun hneg => ?_, ?_⟩
  · have h := hmax.string_eq_zero T'.large T'.isCartan T'.mul_le T'.diag_ne_one
      (i := e₁ (e₀ i)) (j := e₁ (e₀ j)) (ha.symm ▸ hneg)
    rwa [ha, hs] at h
  · obtain ⟨c, hc, hc0⟩ :=
      hmax.exists_string_eq_smul T'.large T'.isCartan T'.mul_le T'.diag_ne_one hinj
    rw [ha, hs, (he i).2.1, (he j).2.1, hg] at hc
    rw [ha, hs, (he i).2.2, (he j).2.2] at hc0
    exact ⟨c, hc, hc0⟩

end SkewFamily

end GarsideBaxter.FiniteGeneration.Pointed
