import Canon.ClassicalLanglands.DModule.Holonomic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# A D-module on a point that is not coherent

On a scheme over a field that maps isomorphically to the base the operators act by scalars, so the
countable power of the structure module is not finitely generated.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite
  TopologicalSpace

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsIso X.hom]

/-- A countable power of `O` on a point is not coherent. -/
theorem not_isCoherentDModule_pi_structureModule :
    ¬ IsCoherentDModule (∏ᶜ fun _ : ULift.{u} ℕ => structureModule X) := by
  classical
  rintro ⟨-, h⟩
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hs : Subsingleton X.left := (Scheme.homeoOfIso (asIso X.hom)).injective.subsingleton
  let x : X.left := (Scheme.homeoOfIso (asIso X.hom)).symm (default : PrimeSpectrum k)
  obtain ⟨U, hxU, -, hfin⟩ := h x
  obtain rfl : U = ⊤ := Opens.ext (Set.eq_univ_of_forall fun y => hs.elim x y ▸ hxU)
  have hsurj : Function.Surjective (algebraMap k Γ(X.left, ⊤)) := by
    have key : ∀ {S T : Scheme.{u}} (f : S ⟶ T) [IsIso f] (e : (⊤ : S.Opens) ≤ f ⁻¹ᵁ ⊤),
        IsIso (f.appLE ⊤ ⊤ e) := fun {_ _} f _ e => by
      have h : IsIso (f.app ⊤) := inferInstance
      rw [show f.appLE ⊤ ⊤ e = f.app ⊤ from Scheme.Hom.appLE_eq_app (U := ⊤) f]
      exact h
    have : IsIso (X.hom.appLE ⊤ ⊤ le_top) := key X.hom _
    exact (ConcreteCategory.bijective_of_isIso (C := CommRingCat)
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ ⊤ le_top)).surjective
  have hmul : ∀ (P : differentialOperatorsOn X ⊤) (a : Γ(X.left, ⊤)),
      P.1 ⟨⊤, le_rfl⟩ a = P.1 ⟨⊤, le_rfl⟩ 1 * a := fun P a => by
    obtain ⟨c, rfl⟩ := hsurj a
    rw [Algebra.algebraMap_eq_smul_one, map_smul, mul_smul_comm, mul_one]
  obtain ⟨r, g, hg⟩ := hfin.exists_fin
  let π (i : ULift.{u} ℕ) : (∏ᶜ fun _ : ULift.{u} ℕ => structureModule X) ⟶ structureModule X :=
    Pi.π _ i
  let φ (i : ULift.{u} ℕ) : dSections (∏ᶜ fun _ : ULift.{u} ℕ => structureModule X) ⊤ →ₗ[
      differentialOperatorsOn X ⊤] dSections (structureModule X) ⊤ :=
    ((π i).val.app (op ⊤)).hom
  let q (l : ULift.{u} ℕ) : structureModule X ⟶ ∏ᶜ fun _ : ULift.{u} ℕ => structureModule X :=
    Pi.lift fun i => if i = l then 𝟙 _ else 0
  let e (l : ULift.{u} ℕ) : dSections (∏ᶜ fun _ : ULift.{u} ℕ => structureModule X) ⊤ :=
    (q l).val.app (op ⊤) (1 : Γ(X.left, ⊤))
  have hπ : ∀ i l, (show Γ(X.left, ⊤) from φ i (e l)) = if i = l then 1 else 0 := fun i l => by
    change (q l ≫ π i).val.app (op ⊤) (1 : Γ(X.left, ⊤)) = _
    rw [show q l ≫ π i = (if i = l then 𝟙 _ else 0) from Pi.lift_π _ _]
    split_ifs <;> rfl
  choose P hP using fun l : Fin (r + 1) => (Submodule.mem_span_range_iff_exists_fun _).1
    (hg ▸ trivial : e ⟨l.1⟩ ∈ Submodule.span (differentialOperatorsOn X ⊤) (Set.range g))
  let A : Matrix (Fin (r + 1)) (Fin r) Γ(X.left, ⊤) :=
    Matrix.of fun l j => (P l j).1 ⟨⊤, le_rfl⟩ 1
  let B : Matrix (Fin r) (Fin (r + 1)) Γ(X.left, ⊤) := Matrix.of fun j i => (show Γ(X.left, ⊤) from φ ⟨i.1⟩ (g j))
  have h1 : A * B = 1 := by
    ext l i
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans ?_ (((congrArg (φ ⟨i.1⟩) (hP l)).trans rfl).trans
      ((hπ ⟨i.1⟩ ⟨l.1⟩).trans (by simp [Fin.ext_iff, eq_comm])))
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (map_sum (φ ⟨i.1⟩) _ _).symm
    exact ((hmul (P l j) (φ ⟨i.1⟩ (g j))).symm).trans ((φ ⟨i.1⟩).map_smul (P l j) (g j)).symm
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨x, trivial⟩⟩
  have h2 := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)
  rw [h1, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at h2
  omega

end LanglandsStatement

end
