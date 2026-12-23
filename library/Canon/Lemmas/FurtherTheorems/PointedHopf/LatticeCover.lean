import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.RootPowers
import Canon.Lemmas.FurtherTheorems.PointedHopf.Components

/-!
# The powers of the root vectors over a covering lattice

Over a lattice covering the group of a datum with positive components, the powers of the root
vectors and the generators of the kernel of the covering form a regular family of normal elements,
and the modules of all characters have finite `Ext`.

## Main statements

* `FurtherTheorems.PointedHopf.PositiveComponents.regular_and_hasFiniteExt_cover`.
-/

noncomputable section

universe u

open GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf.PositiveComponents

variable {k : Type u} {ι : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι]
  {Γ : Type*} [CommGroup Γ] {D : Datum k Γ ι} (C : PositiveComponents D)
  (lam : ι → ι → k) (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1)

/-- **Over a lattice cover the powers and the generators of the kernel are a regular family and
every character has finite `Ext`.** -/
theorem regular_and_hasFiniteExt_cover {G : Type*} [Group G] {q : Γ →* G} {d : ℕ}
    {p : Multiplicative (Fin d → ℤ) →* G} {D' : Datum k (Multiplicative (Fin d → ℤ)) ι}
    (h : D.IsCover q p D') (hq : Function.Surjective q) {m : Fin d → ℕ} (hm : ∀ t, 0 < m t)
    (hw : ∀ t, p (Multiplicative.ofAdd (Pi.single t (m t : ℤ))) = 1) :
    IsRegularNormalFamily (((C.linking lam hlam).cover h hq).presentationFamily C.bound
        C.rootPower fun t => Multiplicative.ofAdd (Pi.single t (m t : ℤ))) ∧
      ∀ ε : ((C.linking lam hlam).cover h hq).LinkedAlgebra C.bound →ₐ[k] k,
        ModuleCat.HasFiniteExt k ε.augmentationModule := by
  let : LinearOrder C.Position := LinearOrder.lift' _ (Fintype.equivFin C.Position).injective
  exact ⟨((C.rootPowers lam hlam).cover h hq).isRegularNormalFamily C.comp_lt_bound hm
        fun i t => h.χ_eq_one (hw t) i,
      ((C.leadingBases lam hlam).cover h hq).hasFiniteExt_augmentationModule C.comp_lt_bound⟩

end FurtherTheorems.PointedHopf.PositiveComponents

end
