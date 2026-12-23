import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.AxisPower
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.AxisRestriction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Universal
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Coaction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.GeneralLinear.Tower

/-!
# The universal classes on level one, and finite cohomology of every level

On level one the universal class `(v, l)` of level `r + 1` is the `p ^ r`th power of the class of
the member `(l, v)` of the central family: along the axis of direction zero the complex of all
directions maps to the complex of rows, where this is the computation of the powers.  So every
level has finite cohomology.

## Main statements

* `GarsideBaxter.FiniteGeneration.GeneralLinear.glMemberClass_pow_eq_comap_universalClass`: the
  restriction.
* `GarsideBaxter.FiniteGeneration.GeneralLinear.hasFiniteCohomology_distribution`: finite
  cohomology.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration.GeneralLinear

variable (k : Type u) [Field k] (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
  [CharP k p]

/-- The functionals on the coordinates restrict to the counit at one. -/
theorem isUnital_coaction (r : ℕ) : (coaction k ι p r).IsUnital :=
  fun _ => rfl

/-- The powers of the entries. -/
theorem coaction_matrix_pow (r : ℕ) (a b : ι) :
    (coaction k ι p r).matrix a b ^ p ^ r = (1 : Matrix ι ι (Coordinate k ι p r)) a b :=
  congrFun₂ (Coordinate.map_entry_pow (k := k) (ι := ι) (p := p) (r := r)) a b

/-- The universal class of level `r + 1` with the indices `(v, l)`. -/
abbrev levelClass (r : ℕ) (v l : ι) : EvenClass k (Distribution k ι p (r + 1)) :=
  universalClass (coaction k ι p (r + 1)) p (r + 1) (isUnital_coaction k ι p (r + 1))
    (coaction_matrix_pow k ι p (r + 1)) r.succ_pos v l

variable {k ι p}

/-- The component of a composed class under a change of rings. -/
theorem mapToComponent_comp {B B' : Type u} [Ring B] [Ring B'] [Algebra k B] [Algebra k B']
    (f : B →+* B') [(ModuleCat.restrictScalars.{u} f).Linear k] {X : ModuleCat.{u} B'}
    {Y : ModuleCat.{u} B} (e : (ModuleCat.restrictScalars f).obj X ≅ Y) {Z W : ModuleCat.{u} B'}
    {n : ℕ} (z : X ⟶ Z) (C : Ext.{u} Z W n) (θ : W ⟶ X) :
    ExtAlgebra.mapToComponent k (ModuleCat.restrictScalars f) e n
        (((Ext.mk₀ z).comp C (zero_add n)).comp (Ext.mk₀ θ) (add_zero n)) =
      (Ext.mk₀ (e.inv ≫ (ModuleCat.restrictScalars f).map z)).comp
        ((C.mapExactFunctor (ModuleCat.restrictScalars f)).comp
          (Ext.mk₀ ((ModuleCat.restrictScalars f).map θ ≫ e.hom)) (add_zero n)) (zero_add n) := by
  rw [ExtAlgebra.mapToComponent_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_third_deg_zero]
  exact (Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega)).symm

omit [Fintype ι] [DecidableEq ι] [CharP k p] in
/-- A cycle of degree zero read on the axis keeps the coefficient of `x(l, 0) ^ N`. -/
theorem coeff_axisHom_frobeniusPower (r : ℕ) (g : MvPolynomial ι k) (l : ι) :
    coeff (Finsupp.single (zeroVar p l) (p ^ (r + 1)))
        (axisHom k p ι r (frobeniusPower k p ι (r + 1) g)) =
      coeff (Finsupp.single (l, fun _ => ⟨0, (Fact.out : p.Prime).pos⟩) (p ^ (r + 1)))
        (frobeniusPower k p ι (r + 1) g) := by
  have hpos : p ^ (r + 1) ≠ 0 := (pow_pos (Fact.out : p.Prime).pos _).ne'
  have h : (axisHom k p ι r).comp (frobeniusPower k p ι (r + 1)) =
      (expand (p ^ (r + 1))).comp (rename fun i => zeroVar p i) :=
    MvPolynomial.algHom_ext fun i => by
      simp [axisHom_X]
      rfl
  rw [show axisHom k p ι r (frobeniusPower k p ι (r + 1) g) = _ from DFunLike.congr_fun h g,
    frobeniusPower_eq_expand, AlgHom.comp_apply]
  rw [show Finsupp.single (zeroVar p l) (p ^ (r + 1)) =
      p ^ (r + 1) • (Finsupp.single l 1).mapDomain fun i => zeroVar p i by simp,
    show Finsupp.single (l, fun _ => (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p)) (p ^ (r + 1)) =
      p ^ (r + 1) • (Finsupp.single l 1).mapDomain
        fun i => (i, fun _ : Fin (r + 1) => (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p)) by simp,
    coeff_expand_smul _ hpos, coeff_expand_smul _ hpos,
    coeff_rename_mapDomain _ (fun a b h => congrArg Prod.fst h),
    coeff_rename_mapDomain _ (fun a b h => congrArg Prod.fst h)]

/-- **The universal classes restrict to powers of the classes of the central family.** -/
theorem glMemberClass_pow_eq_comap_universalClass (r : ℕ) (v l : ι) :
    (glMemberClass (isQuotientBy_envelopingToDistribution (k := k) (ι := ι) (p := p))
        (l, v)).element ^ (p ^ (r + 1 - 1) * 1) =
      ((levelClass k ι p r v l).comap (Distribution.inclusion k ι p r.succ_pos)).element := by
  let c := coaction k ι p (r + 1)
  let c₁ := coaction k ι p 1
  let χ := Distribution.inclusion k ι p r.succ_pos
  let F := ModuleCat.restrictScalars.{u} (ringHomOf χ)
  let e := comapTrivialIso χ
  let q := p ^ (r + 1 - 1) * 1
  have hqp : q * p = p ^ (r + 1) * 1 := by
    simp only [q, Nat.add_sub_cancel, mul_one, pow_succ]
  let R := rowComplex c₁ p (envelopingToDistribution k ι p)
    functional_envelopingToDistribution_entry functional_envelopingToDistribution_mul q
  let R₁ := rowComplex c₁ p (envelopingToDistribution k ι p)
    functional_envelopingToDistribution_entry functional_envelopingToDistribution_mul 1
  let ψ : ∀ n, F.obj (Universal.T c p (r + 1) 1 n) →ₗ[k] MvPolynomial (ι × Fin p) k := fun n =>
    { toFun := fun x => axisValue k p ι r n (show Forms k p ι (r + 1) from
        Universal.form c p (r + 1) 1 n (show Universal.T c p (r + 1) 1 n from x))
      map_add' := fun x y => by
        exact (congrArg (axisValue k p ι r n)
          (map_add (Universal.form c p (r + 1) 1 n) _ _)).trans (map_add (axisValue k p ι r n) _ _)
      map_smul' := fun t x => by
        have h : (show Forms k p ι (r + 1) from Universal.form c p (r + 1) 1 n
            (show Universal.T c p (r + 1) 1 n from (t • x : F.obj (Universal.T c p (r + 1) 1 n)))) =
            t • (show Forms k p ι (r + 1) from Universal.form c p (r + 1) 1 n
              (show Universal.T c p (r + 1) 1 n from x)) := by
          refine (congrArg (Universal.form c p (r + 1) 1 n) (congrArg (· •
            (show Universal.T c p (r + 1) 1 n from x))
              ((χ : Distribution k ι p 1 →ₐ[k] Distribution k ι p (r + 1)).commutes t))).trans ?_
          exact ((Universal.form c p (r + 1) 1 n).restrictScalars k).map_smul t
            (show Universal.T c p (r + 1) 1 n from x)
        exact (congrArg (axisValue k p ι r n) h).trans (map_smul (axisValue k p ι r n) t _) }
  have hex := fun n => (Universal.shortExact c p (r + 1) 1 n).map_of_exact F
  let C : ∀ n, Ext.{u} (F.obj (Universal.Z c p (r + 1) 1 n)) (F.obj (Universal.Z c p (r + 1) 1 0))
      n := fun n => (Universal.iterated c p (r + 1) 1 n).mapExactFunctor F
  have key := of_comp_eq_glMemberClass_pow_of_map
    (isQuotientBy_envelopingToDistribution (k := k) (ι := ι) (p := p))
    counit_envelopingToDistribution_ι R R₁ (fun n => F.map (Universal.i c p (r + 1) 1 n))
    (fun n => F.map (Universal.d c p (r + 1) 1 n))
    (fun n => by rw [← F.map_comp, Universal.i_comp_d, F.map_zero]) hex ψ ?_ ?_ ?_ C ?_ ?_ v l
    (F.map (coefficientHom c p (r + 1) 1 (isUnital_coaction k ι p (r + 1))
      (coaction_matrix_pow k ι p (r + 1)) l) ≫ e.hom) ?_
    (e.inv ≫ F.map (cocycleHom c p (r + 1) 1 (isUnital_coaction k ι p (r + 1))
      (coaction_matrix_pow k ι p (r + 1)) r.succ_pos v)) ?_
  · rw [EvenClass.element, EvenClass.element]
    exact key.symm.trans (congrArg (ExtAlgebra.of (2 * q))
      (mapToComponent_comp (ringHomOf χ) e _ _ _).symm)
  · intro n x
    refine mem_rowPiece_iff.2 ?_
    have h := isWeightedHomogeneous_axisHom
      (((show Universal.T c p (r + 1) 1 n from x).2 (Pi.single 0 n)).1)
    show IsWeightedHomogeneous _ (axisHom k p ι r
      ((show Universal.T c p (r + 1) 1 n from x).1 (Pi.single 0 n))) _
    rw [hqp]
    simpa [pieceWeight, position] using h
  · intro n A x
    show axisHom k p ι r (c.act (Fin (r + 1) → Fin p)
      (χ (envelopingToDistribution k ι p (UniversalEnvelopingAlgebra.ι k A))) _) = _
    rw [act_inclusion, axisHom_act, act_eq_rowAction c₁ _
      functional_envelopingToDistribution_entry functional_envelopingToDistribution_mul]
    rfl
  · intro n x
    exact axisValue_differential n _
  · show (Universal.iterated c p (r + 1) 1 0).mapExactFunctor F = _
    rw [Universal.iterated_zero, Ext.mapExactFunctor_mk₀, F.map_id]
  · intro n
    show (Universal.iterated c p (r + 1) 1 (n + 1)).mapExactFunctor F = _
    rw [Universal.iterated_succ, Ext.mapExactFunctor_comp, Universal.connecting,
      Ext.mapExactFunctor_extClass]
    rfl
  · intro z
    refine (coefficientHom_apply c p (r + 1) 1 (isUnital_coaction k ι p (r + 1))
      (coaction_matrix_pow k ι p (r + 1)) l (show Universal.Z c p (r + 1) 1 0 from z)).trans ?_
    show _ = coeff _ (axisHom k p ι r ((show Universal.Z c p (r + 1) 1 0 from z).1
      (Pi.single 0 0)))
    obtain ⟨g, -, hgz⟩ := exists_eq_frobeniusPower
      (show Universal.Z c p (r + 1) 1 0 from z).2.1 (show Universal.Z c p (r + 1) 1 0 from z).2.2
    have h0 : (show Forms k p ι (r + 1) from (show Universal.Z c p (r + 1) 1 0 from z).1) 0 =
        frobeniusPower k p ι (r + 1) g := by
      rw [hgz]
      simp
    rw [Pi.single_zero, hqp]
    show coeff _ ((show Forms k p ι (r + 1) from _) 0) =
      coeff _ (axisHom k p ι r ((show Forms k p ι (r + 1) from _) 0))
    rw [h0, mul_one, coeff_axisHom_frobeniusPower]
    exact congrArg (coeff _) h0
  · show axisHom k p ι r ((show Forms k p ι (r + 1) from
      ((Bialgebra.counitAlgHom k (Distribution k ι p 1) 1) •
        cocycle c p (r + 1) 1 r.succ_pos v : Universal.Z c p (r + 1) 1 (2 * q)).1)
          (Pi.single 0 (2 * q))) = _
    rw [map_one, one_smul]
    show axisHom k p ι r (cocycleForm p (r + 1) 1 r.succ_pos v (Pi.single 0 (2 * q))) = _
    rw [hqp, cocycleForm, show Pi.single (0 : Fin (r + 1)) (2 * q) =
        cocyclePlace p (r + 1) 1 r.succ_pos from rfl, Pi.single_eq_same, pow_one, mul_one,
      expand_X, map_pow, axisHom_X, if_pos fun l => ?_]
    · simp [cocycleVariable]
    · simp [cocycleVariable, Fin.ext_iff]

variable (k ι p)

/-- **Every level has finite cohomology.** -/
theorem hasFiniteCohomology_distribution (r : ℕ) :
    HasFiniteCohomology k (Distribution k ι p r) :=
  hasFiniteCohomology_distribution_of_classes (fun r w =>
    ⟨levelClass k ι p r w.2 w.1, p ^ (r + 1 - 1) * 1, 1,
      Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) one_pos,
      Nat.mul_pos two_pos (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) one_pos),
      by rw [one_smul]; exact glMemberClass_pow_eq_comap_universalClass r w.2 w.1⟩) r

end GarsideBaxter.FiniteGeneration.GeneralLinear
