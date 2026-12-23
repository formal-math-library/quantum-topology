import Canon.Lemmas.Topology.FanMonoid
import Canon.FurtherNotions.OrthogonalRing

/-!
# Ring spectra with one space

A topological monoid `M` with zero, whose multiplication is continuous on compact sets, is the
space `A_0` of an orthogonal ring spectrum `A` whose other spaces are points.

## Main definitions

* `FurtherNotions.levelZero`: the ring spectrum.

## Main results

* `FurtherNotions.continuous_levelZero_iff`: its product is continuous if the multiplication of `M` is.
* `FurtherNotions.exists_orthogonalRing_not_continuous`: there is a ring spectrum whose product is not
  continuous for the product topology.
-/

open OnePoint Topology

noncomputable section

namespace FurtherNotions

variable (M : Type) [MonoidWithZero M] [TopologicalSpace M]
  (hM : KContinuous.{0} fun p : M × M => p.1 * p.2)

/-- The ring spectrum with the spaces `A_0 = M` and `A_n = {0}` for `n > 0`, and the multiplication
of `M`. -/
def levelZero : OrthogonalRing where
  X n := {a : M // 0 < n → a = 0}
  base n := ⟨0, fun _ => rfl⟩
  act n _ x := x
  σ n m k h x v := ⟨v.elim 0 fun _ => if m = 0 then x.1 else 0, fun hk => by
    cases v using OnePoint.rec with
    | infty => rfl
    | coe v => exact ite_eq_right_iff.2 fun hm => x.2 (by omega)⟩
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ n m k h := by
    refine Continuous.subtype_mk ?_ _
    rcases m with _ | m
    · refine continuous_prod_of_discrete_right.2 fun v => ?_
      cases v using OnePoint.rec with
      | infty => exact continuous_const
      | coe v => exact continuous_subtype_val
    · refine (continuous_const (y := (0 : M))).congr fun p => ?_
      obtain ⟨x, v⟩ := p
      cases v using OnePoint.rec <;> rfl
  σ_base n m k h v := Subtype.ext (by cases v using OnePoint.rec <;> simp)
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := rfl
  σ_assoc n m p k l h₁ h₂ x a b := Subtype.ext (by
    by_cases hp : p = 0 <;> by_cases hm : m = 0 <;> simp [hp, hm])
  σ_equivariant n m k h A B C hC x v := Subtype.ext (by cases v using OnePoint.rec <;> rfl)
  μ n m k h x y := ⟨x.1 * y.1, fun hk => by
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [y.2 (by omega), mul_zero]
    · rw [x.2 hn, zero_mul]⟩
  ι := ⟨1, nofun⟩
  kcont_μ n m k h := fun K f =>
    (hM ⟨fun t => ((f t).1.1, (f t).2.1), by fun_prop⟩).subtype_mk _
  μ_base n m k h x y := ⟨Subtype.ext (zero_mul _), Subtype.ext (mul_zero _)⟩
  μ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl
  μ_assoc _ _ _ _ _ _ _ x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  μ_unit _ x := ⟨Subtype.ext (one_mul x.1), Subtype.ext (mul_one x.1)⟩
  σ_eq_μ n m k h x v := Subtype.ext (by
    cases v using OnePoint.rec with
    | infty => exact (mul_zero x.1).symm
    | coe v => by_cases hm : m = 0 <;> simp [hm])
  central n C hC x t := Subtype.ext (by cases t using OnePoint.rec <;> simp)

/-- Its space `A_0` is `M`. -/
def levelZeroHomeomorph : (levelZero M hM).X 0 ≃ₜ M where
  toFun x := x.1
  invFun a := ⟨a, nofun⟩
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- Its other spaces are points. -/
theorem subsingleton_levelZero {n : ℕ} (hn : 0 < n) : Subsingleton ((levelZero M hM).X n) :=
  ⟨fun x y => Subtype.ext ((x.2 hn).trans (y.2 hn).symm)⟩

/-- Its product `A_0 × A_0 → A_0` is continuous for the product topology if and only if the
multiplication of `M` is. -/
theorem continuous_levelZero_iff :
    (Continuous fun p : (levelZero M hM).X 0 × (levelZero M hM).X 0 =>
      (levelZero M hM).μ 0 0 0 rfl p.1 p.2) ↔ Continuous fun p : M × M => p.1 * p.2 :=
  ⟨fun h => (levelZeroHomeomorph M hM).continuous.comp (h.comp
    ((levelZeroHomeomorph M hM).symm.prodCongr (levelZeroHomeomorph M hM).symm).continuous),
    fun h => (h.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _⟩

/-- If `M` is commutative, so is the product. -/
theorem levelZero_comm {M : Type} [CommMonoidWithZero M] [TopologicalSpace M]
    (hM : KContinuous.{0} fun p : M × M => p.1 * p.2) (n m k : ℕ) (h : n + m = k) (h' : m + n = k)
    (x : (levelZero M hM).X n) (y : (levelZero M hM).X m) :
    (levelZero M hM).μ n m k h x y = (levelZero M hM).μ m n k h' y x :=
  Subtype.ext (mul_comm x.1 y.1)

/-- The spaces of the ring spectrum are compactly generated if `M` is. -/
theorem compactlyGeneratedSpace_levelZero [CompactlyGeneratedSpace M] (n : ℕ) :
    CompactlyGeneratedSpace ((levelZero M hM).X n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have h := (levelZeroHomeomorph M hM).symm.isQuotientMap
    exact uCompactlyGeneratedSpace_of_coinduced h.continuous h.eq_coinduced
  · have := subsingleton_levelZero M hM hn
    infer_instance

/-- **A ring spectrum whose product is not continuous** for the product topology, although its
spaces are compactly generated and Hausdorff.  Its orthogonal groups act trivially and its product
is commutative. -/
theorem exists_orthogonalRing_not_continuous : ∃ A : OrthogonalRing,
    (∀ n, CompactlyGeneratedSpace (A.X n) ∧ T2Space (A.X n)) ∧ (∀ n g x, A.act n g x = x) ∧
      (∀ n m k h h' x y, A.μ n m k h x y = A.μ m n k h' y x) ∧
        ¬ Continuous fun p : A.X 0 × A.X 0 => A.μ 0 0 0 rfl p.1 p.2 := by
  obtain ⟨M, _, _, _, _, hM, h⟩ := FurtherTheory.exists_not_continuous_mul.{0}
  exact ⟨levelZero M hM, fun n => ⟨compactlyGeneratedSpace_levelZero M hM n,
    inferInstanceAs (T2Space {a : M // 0 < n → a = 0})⟩, fun _ _ _ => rfl, levelZero_comm hM,
    fun h' => h ((continuous_levelZero_iff M hM).1 h')⟩

end FurtherNotions
