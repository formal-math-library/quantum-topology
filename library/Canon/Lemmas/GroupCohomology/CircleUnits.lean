/-
Group cohomology of a finite group with values in the circle and in the units of `ℂ`.
-/
import Canon.TensorCat.Picard.LiftRealisation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Circle coefficients and coefficients in the units of `ℂ`

Cohomology in positive degree of a finite group with trivial coefficients on which the order of
the group is invertible vanishes, by averaging over the last variable.  As `ℂ^×` is the circle
times the positive reals, whose logarithms form such a module, the cohomology of a finite group in
positive degree is the same with values in the circle and in `ℂ^×`.

## Main results

* `groupCohomology.isZero_succ_of_smul_card`: the vanishing.
* `TensorCat.nonempty_groupCohomology_circle_iso_units`: the comparison.
-/

noncomputable section

open CategoryTheory

universe u

namespace groupCohomology

section Average

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G} {n : ℕ}

omit [Group G] in
/-- Shifting commutes with appending. -/
theorem snoc_comp_succ (g : Fin (n + 1) → G) (x : G) :
    (fun i => Fin.snoc (α := fun _ => G) g x i.succ) = Fin.snoc (fun i => g i.succ) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.succ_last, Fin.snoc_last]
  · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]

/-- Dropping the appended variable. -/
theorem contractNth_last_snoc (g : Fin (n + 1) → G) (x : G) :
    Fin.contractNth (Fin.last (n + 1)) (· * ·) (Fin.snoc (α := fun _ => G) g x) = g := by
  funext i
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using Nat.le_of_lt_succ i.isLt),
    Fin.snoc_castSucc]

/-- Multiplying two neighbours before the appended variable. -/
theorem contractNth_castSucc_castSucc_snoc (g : Fin (n + 1) → G) (x : G) (i : Fin n) :
    Fin.contractNth i.castSucc.castSucc (· * ·) (Fin.snoc (α := fun _ => G) g x) =
      Fin.snoc (Fin.contractNth i.castSucc (· * ·) g) x := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp), Fin.succ_last, Fin.snoc_last,
      Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    rcases lt_trichotomy (l : ℕ) i with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h), Fin.snoc_castSucc,
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h)]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h), Fin.succ_castSucc,
        Fin.snoc_castSucc, Fin.snoc_castSucc,
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h), Fin.succ_castSucc,
        Fin.snoc_castSucc, Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h)]

/-- Multiplying the last variable into the appended one. -/
theorem contractNth_castSucc_last_snoc (g : Fin (n + 1) → G) (x : G) :
    Fin.contractNth (Fin.last n).castSucc (· * ·) (Fin.snoc (α := fun _ => G) g x) =
      Fin.snoc (Fin.contractNth (Fin.last n) (· * ·) g) (g (Fin.last n) * x) := by
  funext k
  refine Fin.lastCases ?_ (fun l => ?_) k
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp), Fin.succ_last, Fin.snoc_last,
      Fin.snoc_last, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.contractNth_apply_of_lt _ _ _ _ (by simp),
      Fin.snoc_castSucc, Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]

variable [Fintype G]

/-- Averaging over the last variable is a homotopy from multiplication by the order of the group
to zero. -/
theorem d_sum_snoc (hρ : ∀ g a, A.ρ g a = a) {f : (Fin (n + 1) → G) → A}
    (hf : inhomogeneousCochains.d A (n + 1) f = 0) :
    inhomogeneousCochains.d A n (fun t => ∑ x, f (Fin.snoc t x)) =
      (-1 : k) ^ (n + 1) • (Fintype.card G • f) := by
  funext g
  have h : ∑ x, inhomogeneousCochains.d A (n + 1) f (Fin.snoc g x) = 0 :=
    Finset.sum_eq_zero fun x _ => congrFun hf _
  simp only [inhomogeneousCochains.d_hom_apply, hρ, Finset.sum_add_distrib] at h
  rw [Finset.sum_comm, Fin.sum_univ_castSucc, ← Finset.sum_congr rfl
    (fun x _ => congrArg f (snoc_comp_succ g x).symm)] at h
  simp only [Fin.val_castSucc, Fin.val_last, contractNth_last_snoc, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ] at h
  have key : ∀ j : Fin (n + 1), ∑ x, f (Fin.contractNth j.castSucc (· * ·) (Fin.snoc g x)) =
      ∑ x, f (Fin.snoc (Fin.contractNth j (· * ·) g) x) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [contractNth_castSucc_last_snoc]
      exact Fintype.sum_equiv (Equiv.mulLeft (g (Fin.last n))) _ _ fun x => rfl
    · simp only [contractNth_castSucc_castSucc_snoc]
  simp only [key] at h
  simp only [inhomogeneousCochains.d_hom_apply, hρ, Pi.smul_apply]
  rw [← add_assoc, pow_succ, mul_neg_one, neg_smul] at h
  exact add_neg_eq_zero.1 h

/-- Cohomology in positive degree vanishes for trivial coefficients on which multiplication by
the order of the group has an inverse. -/
theorem isZero_succ_of_smul_card (hρ : ∀ g a, A.ρ g a = a) (φ : A →ₗ[k] A)
    (hφ : ∀ a, φ (Fintype.card G • a) = a) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 1)) := by
  have h0 : ∀ x : groupCohomology A (n + 1), x = 0 := fun x => by
    induction x using groupCohomology_induction_on with
    | h z =>
      set f := iCocycles A (n + 1) z
      have hf : inhomogeneousCochains.d A (n + 1) f = 0 := by
        rw [← inhomogeneousCochains.d_def]
        exact LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom ((inhomogeneousCochains A).iCycles_d (n + 1) (n + 2))) z
      let b : (Fin n → G) → A := fun t => (-1 : k) ^ (n + 1) • φ (∑ x, f (Fin.snoc t x))
      have hb : inhomogeneousCochains.d A n b = f := by
        funext g
        have h := congrArg φ (congrFun (d_sum_snoc hρ hf) g)
        simp only [inhomogeneousCochains.d_hom_apply, hρ, Pi.smul_apply, map_add, map_sum,
          map_smul, hφ] at h ⊢
        simp only [b, smul_comm _ ((-1 : k) ^ (n + 1)), ← Finset.smul_sum, ← smul_add, map_sum]
        rw [h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
      have hz : toCocycles A n (n + 1) b = z := by
        refine (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance ?_
        rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i, inhomogeneousCochains.d_def,
          hb]
      rw [← hz]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1))) b
  have : Subsingleton (groupCohomology A (n + 1)) := ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

omit [Fintype G] in
/-- The map induced on cohomology is additive. -/
theorem functor_map_add {A B : Rep.{u} k G} (φ ψ : A ⟶ B) (n : ℕ) :
    (functor k G n).map (φ + ψ) = (functor k G n).map φ + (functor k G n).map ψ :=
  ((cochainsFunctor k G ⋙ HomologicalComplex.homologyFunctor (ModuleCat k) _ n).map_add :)

end Average

end groupCohomology

namespace TensorCat

open groupCohomology

/-- A map of trivial representations. -/
def trivialRepHom {G : Type 1} [Group G] {V W : Type 1} [AddCommGroup V] [AddCommGroup W]
    [Module (ULift.{1} ℤ) V] [Module (ULift.{1} ℤ) W] (f : V →+ W) :
    Rep.trivial (ULift.{1} ℤ) G V ⟶ Rep.trivial (ULift.{1} ℤ) G W :=
  Rep.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ULift.{1} ℤ) = c :=
          ⟨c.down, ULift.ext _ _ Int.cast_id⟩
        rw [RingHom.id_apply, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
      isIntertwining' := fun _ => rfl }

/-- A map of the lifts from a map of additive groups. -/
def uliftRepHom {G : Type 1} [Group G] {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (f : V →+ W) : Rep.trivial (ULift.{1} ℤ) G (ULift.{1} V) ⟶
      Rep.trivial (ULift.{1} ℤ) G (ULift.{1} W) :=
  trivialRepHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    (f.comp AddEquiv.ulift.toAddMonoidHom))

/-- The direction of a nonzero complex number. -/
def unitsDirection : ℂˣ →* Circle where
  toFun z := ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp)⟩
  map_one' := Circle.ext (by simp)
  map_mul' a b := Circle.ext (by
    show ((a * b : ℂˣ) : ℂ) / (‖((a * b : ℂˣ) : ℂ)‖ : ℂ) =
      (a : ℂ) / (‖(a : ℂ)‖ : ℂ) * ((b : ℂ) / (‖(b : ℂ)‖ : ℂ))
    simp [mul_div_mul_comm])

/-- The logarithm of the modulus of a nonzero complex number. -/
def unitsLogNorm : Additive ℂˣ →+ ℝ where
  toFun z := Real.log ‖(z.toMul : ℂ)‖
  map_zero' := by simp
  map_add' a b := by
    simp [Real.log_mul (norm_ne_zero_iff.2 a.toMul.ne_zero) (norm_ne_zero_iff.2 b.toMul.ne_zero)]

/-- The positive reals in `ℂ^×`. -/
def expUnits : ℝ →+ Additive ℂˣ where
  toFun t := Additive.ofMul (Units.mk0 (Real.exp t : ℂ)
    (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero t)))
  map_zero' := by
    apply Additive.toMul.injective
    exact Units.ext (by simp)
  map_add' a b := by
    apply Additive.toMul.injective
    exact Units.ext (by simp [Real.exp_add])

/-- **Circle and unit coefficients.**  A finite group has the same cohomology in positive degree
with values in `U(1)` and in `ℂ^×`, both acted on trivially. -/
theorem nonempty_groupCohomology_circle_iso_units (G : Type 1) [Group G] [Finite G] (n : ℕ)
    (hn : 1 ≤ n) :
    Nonempty (groupCohomology (Rep.trivial (ULift.{1} ℤ) G (ULift.{1} (Additive Circle))) n ≅
      groupCohomology (trivialUnitsModule.{0, 1} ℂ G) n) := by
  have := Fintype.ofFinite G
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
  let inv : ULift.{1} ℝ →+ ULift.{1} ℝ :=
    AddMonoidHom.mk' (fun a => ⟨(Fintype.card G : ℝ)⁻¹ * a.down⟩) fun a b =>
      ULift.ext _ _ (mul_add _ _ _)
  let φ : ULift.{1} ℝ →ₗ[ULift.{1} ℤ] ULift.{1} ℝ :=
    { inv with map_smul' := fun c x => map_zsmul inv c.down x }
  have hzero : Limits.IsZero
      ((functor (ULift.{1} ℤ) G (m + 1)).obj (Rep.trivial (ULift.{1} ℤ) G (ULift.{1} ℝ))) :=
    isZero_succ_of_smul_card (fun _ _ => rfl) φ (fun a => ULift.ext _ _ (by
      show (Fintype.card G : ℝ)⁻¹ * (Fintype.card G • a.down) = a.down
      rw [nsmul_eq_mul, inv_mul_cancel_left₀ (by simp)])) m
  let ι := uliftRepHom (G := G) (MonoidHom.toAdditive Circle.toUnits)
  let r := uliftRepHom (G := G) (MonoidHom.toAdditive unitsDirection)
  let p := uliftRepHom (G := G) unitsLogNorm
  let j := uliftRepHom (G := G) expUnits
  have hιr : ι ≫ r = 𝟙 _ := by
    ext z
    show (z.down.toMul : ℂ) / (‖(z.down.toMul : ℂ)‖ : ℂ) = (z.down.toMul : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  have hri : r ≫ ι + p ≫ j = 𝟙 _ := by
    ext z
    show (z.down.toMul : ℂ) / (‖(z.down.toMul : ℂ)‖ : ℂ) *
      ((Real.exp (Real.log ‖(z.down.toMul : ℂ)‖) : ℝ) : ℂ) = (z.down.toMul : ℂ)
    rw [Real.exp_log (norm_pos_iff.2 z.down.toMul.ne_zero),
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.down.toMul.ne_zero))]
  refine ⟨⟨(functor (ULift.{1} ℤ) G (m + 1)).map ι, (functor (ULift.{1} ℤ) G (m + 1)).map r,
    ?_, ?_⟩⟩
  · exact ((functor (ULift.{1} ℤ) G (m + 1)).map_comp ι r).symm.trans
      ((congrArg _ hιr).trans ((functor (ULift.{1} ℤ) G (m + 1)).map_id _))
  · have h := functor_map_add (r ≫ ι) (p ≫ j) (m + 1)
    rw [hri, Functor.map_comp _ p, hzero.eq_of_src ((functor (ULift.{1} ℤ) G (m + 1)).map j) 0,
      Limits.comp_zero, add_zero, Functor.map_comp, CategoryTheory.Functor.map_id] at h
    exact h.symm

end TensorCat

end
