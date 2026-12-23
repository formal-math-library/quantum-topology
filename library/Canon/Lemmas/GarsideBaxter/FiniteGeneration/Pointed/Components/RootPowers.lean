import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.PositiveParts
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Regular
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Presentation.CoverBases
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Presentation.Kernel

/-!
# The powers of the root vectors over a covering lattice

For a datum of Cartan type the powers of the root vectors by the orders of the roots are root
powers of its linking, hence of every covering one.  Over a lattice they form, with the generators
of the kernel of the covering, a regular family, and all characters have finite `Ext`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum.rootPowers`: the root powers.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.RootPowers.cover`: those of a covering linking.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.CartanTypeDatum.regular_and_hasFiniteExt_cover`: the
  conditions on a lattice cover.
-/

noncomputable section

universe u

open FreeAlgebra

namespace GarsideBaxter.FiniteGeneration.Pointed

/-- The root powers of a covering linking. -/
def Linking.RootPowers.cover {k ι Γ L G : Type*} [Field k] [CommGroup Γ] [CommGroup L] [Group G]
    [DecidableEq ι] [Fintype ι] {q : Γ →* G} {p : L →* G} {D : Datum k Γ ι} {D' : Datum k L ι}
    {S : Linking D} {σ : Type*} [Fintype σ] [DecidableEq σ] {O : ℕ → Type*}
    [∀ n, AddCommMonoid (O n)] [∀ n, LinearOrder (O n)] {P : LeadingBases S σ O}
    (R : RootPowers P) (h : D.IsCover q p D') (hq : Function.Surjective q) :
    RootPowers (P.cover h hq) where
  l := R.l
  l_pos := R.l_pos
  Z := R.Z
  isEigen := R.isEigen
  lead := R.lead
  mul_ι r i hi := by
    simp only [h.braiding_eq]
    exact R.mul_ι r i hi
  leftD_eq_zero r a := (cover_componentMk_leftD_eq_zero_iff h hq _ a _).2 (R.leftD_eq_zero r a)
  rightD_eq_zero r a := (cover_componentMk_rightD_eq_zero_iff h hq _ a _).2 (R.rightD_eq_zero r a)

namespace CartanTypeDatum

variable {k : Type u} {ι : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
  {Γ : Type*} [CommGroup Γ] {D : Datum k Γ ι} (T : CartanTypeDatum D.braiding)
  (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1)

/-- **The root powers of a datum of Cartan type.** -/
def rootPowers : Linking.RootPowers (T.leadingBases lam hlam) where
  l := T.rootOrder
  l_pos r := by
    rw [rootOrder]
    have h := (T.large.orderOf_diag (T.diag_ne_one (T.w.get r))).1
    omega
  Z := T.rootPower
  isEigen r c := by
    rw [T.scaleHom_rootPower, Finset.prod_congr rfl fun a _ => ?_]
    rw [Linking.ComponentBases.weight_apply, Finset.sum_eq_single r]
    · simp [leadingBases, componentBases]
    · intro s _ hs
      simp [hs]
    · simp
  lead r := ⟨1, one_ne_zero, by
    have e : (T.leadingBases lam hlam).mono (Pi.single r (T.rootOrder r)) = T.rootPower r :=
      T.rootMonomial_single r _
    rw [one_smul, e, sub_self]
    exact Submodule.zero_mem _⟩
  mul_ι r i _ := by
    refine (T.componentMk_rootPower_mul lam hlam r (FreeAlgebra.ι k i)).trans ?_
    rw [scaleHom_ι, smul_mul_assoc, map_smul, powerScale, Finset.prod_congr rfl fun a _ => ?_]
    · rfl
    · rw [Linking.ComponentBases.weight_apply, Finset.sum_eq_single r]
      · simp [leadingBases, componentBases]
      · intro s _ hs
        simp [hs]
      · simp
  leftD_eq_zero := T.componentMk_leftD_rootPower lam hlam
  rightD_eq_zero := T.componentMk_rightD_rootPower lam hlam

/-- **Over a lattice cover the powers and the generators of the kernel are a regular family and
every character has finite `Ext`.** -/
theorem regular_and_hasFiniteExt_cover {G : Type*} [Group G] {q : Γ →* G} {d : ℕ}
    {p : Multiplicative (Fin d → ℤ) →* G} {D' : Datum k (Multiplicative (Fin d → ℤ)) ι}
    (h : D.IsCover q p D') (hq : Function.Surjective q) {N : ℕ}
    (hN : ∀ i, component T.C i < N) {m : Fin d → ℕ} (hm : ∀ t, 0 < m t)
    (hw : ∀ t, p (Multiplicative.ofAdd (Pi.single t (m t : ℤ))) = 1) :
    IsRegularNormalFamily (((T.linking lam hlam).cover h hq).presentationFamily N
        (fun r => T.rootVec r ^ T.rootOrder r)
        fun t => Multiplicative.ofAdd (Pi.single t (m t : ℤ))) ∧
      ∀ ε : ((T.linking lam hlam).cover h hq).LinkedAlgebra N →ₐ[k] k,
        ModuleCat.HasFiniteExt k ε.augmentationModule :=
  ⟨((T.rootPowers lam hlam).cover h hq).isRegularNormalFamily hN hm
      fun i t => h.χ_eq_one (hw t) i,
    ((T.leadingBases lam hlam).cover h hq).hasFiniteExt_augmentationModule hN⟩

end CartanTypeDatum

end GarsideBaxter.FiniteGeneration.Pointed
