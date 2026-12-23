/-
Loops of a simplicial group that die along an orbit map.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Connected
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance

/-!
# Loops that die along an orbit map

Let a simplicial group act on a Kan complex and let `y` be a vertex. If a loop `F₂` of the group
at the unit bounds along the orbit of `y`, the products `F₁ * F₂` and the loops `F₁` bound along
the orbit at the same time: a triangle bounded by the orbit of `F₂` moves one to the other.

* `FusionFieldTheory.exists_orbit_filler_mul_iff`: the criterion.
* `FusionFieldTheory.exists_filler_of_comp`: bounding may be tested after a weak equivalence.
* `FusionFieldTheory.exists_triangle_diagonal_of_side`: a loop bounding as the first side of a
  triangle bounds as its diagonal.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

open scoped MonObj

namespace FusionFieldTheory

/-- The vertex `0` of the boundary of a triangle. -/
def triangleBase : (∂Δ[2] : SSet.{u}) _⦋0⦌ :=
  (SSet.boundary.ι (2 : Fin 3)).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The contraction of the triangle onto its vertex `0`: the constant map at the end `0` of the
interval and the identity at the end `1`. -/
def triangleContraction : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app c := ↾fun p => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if SSet.stdSimplex.asOrderHom p.2 i = 0 then 0
      else SSet.stdSimplex.asOrderHom p.1 i, fun i j hij => by
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm ((SSet.stdSimplex.asOrderHom p.2).monotone hij |>.trans_eq
          (by assumption)) (Fin.zero_le _)) hi
      · exact (SSet.stdSimplex.asOrderHom p.1).monotone hij⟩)
  naturality c d θ := by
    ext p
    rfl

variable {G Y : SSet.{u}} [GrpObj G] [ModObj G Y]

/-- Along the orbit of `y`, a boundary of a triangle of the group multiplied on the right by one
that is based at the unit and bounds along the orbit bounds exactly when it does. -/
theorem exists_orbit_filler_mul_iff [SSet.KanComplex Y] (y : Y _⦋0⦌)
    (F₁ F₂ : (∂Δ[2] : SSet.{u}) ⟶ G) (h₀ : F₂.app _ triangleBase = oneApp G _)
    (h₂ : ∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = F₂ ≫ orbitAt G y) :
    (∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = (lift F₁ F₂ ≫ μ[G]) ≫ orbitAt G y) ↔
      ∃ s : Δ[2] ⟶ Y, ∂Δ[2].ι ≫ s = F₁ ≫ orbitAt G y := by
  obtain ⟨s, hs⟩ := h₂
  let H : (∂Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ Y :=
    lift (fst _ _ ≫ F₁) (∂Δ[2].ι ▷ Δ[1] ≫ triangleContraction ≫ s) ≫
      (ModObj.smul (M := G) (X := Y) : G ⊗ Y ⟶ Y)
  have hy : s.app _ triangleBase.1 = y := by
    refine (congrArg (fun ψ => ψ.app _ triangleBase) hs).trans ?_
    change (orbitAt G y).app _ (F₂.app _ triangleBase) = y
    rw [h₀, orbitAt_app_zero, oneApp_smulApp]
  have e₀ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H =
      F₁ ≫ orbitAt G y := by
    ext c z
    refine congrArg (smulApp G Y (F₁.app c z)) ?_
    refine Eq.trans ?_ (congrArg (Y.map (c.unop.const ⦋0⦌ 0).op) hy)
    refine Eq.trans ?_ (NatTrans.naturality_apply s (c.unop.const ⦋0⦌ 0).op triangleBase.1)
    exact congrArg (s.app c) rfl
  have e₁ : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H =
      (lift F₁ F₂ ≫ μ[G]) ≫ orbitAt G y := by
    ext c z
    refine Eq.trans ?_ (mulApp_smulApp G Y (F₁.app c z) (F₂.app c z) _).symm
    refine congrArg (smulApp G Y (F₁.app c z)) ?_
    refine Eq.trans ?_ (congrArg (fun ψ => ψ.app c z) hs)
    refine congrArg (s.app c) ?_
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change (if (1 : Fin 2) = 0 then (0 : Fin 3) else _) = _
    rw [if_neg (by decide)]
    rfl
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b', hb'⟩ := exists_comp_eq_of_cylinder ∂Δ[2].ι H 1 0 b (e₁.trans hb.symm)
    exact ⟨b', hb'.trans e₀⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b', hb'⟩ := exists_comp_eq_of_cylinder ∂Δ[2].ι H 0 1 b (e₀.trans hb.symm)
    exact ⟨b', hb'.trans e₁⟩

/-- Whether a map extends along a monomorphism into a Kan complex may be tested after a weak
equivalence of Kan complexes. -/
theorem exists_filler_of_comp {A B W K : SSet.{u}} (j : A ⟶ B) [Mono j] [SSet.KanComplex W]
    [SSet.KanComplex K] {Φ : W ⟶ K} (hΦ : IsWeakEquivalence Φ) (a : A ⟶ W)
    (h : ∃ b, j ≫ b = a ≫ Φ) : ∃ b, j ≫ b = a := by
  obtain ⟨g, hg, -⟩ := hΦ.exists_homotopyInverse
  obtain ⟨b, hb⟩ := h
  refine (exists_comp_eq_of_homotopyClass_eq j (a := (a ≫ Φ) ≫ g) ?_).1
    ⟨b ≫ g, by rw [← Category.assoc, hb]⟩
  rw [Category.assoc]
  exact (HomotopyClass.mk_comp_congr_right a hg).trans (by rw [Category.comp_id])

/-- In a Kan complex a loop that bounds as the first side of a triangle with the other two sides
constant also bounds as the diagonal of one. -/
theorem exists_triangle_diagonal_of_side {K : SSet.{u}} [SSet.KanComplex K] {x : K _⦋0⦌}
    {q : Δ[1] ⟶ K} (h : ∃ t : Δ[2] ⟶ K, SSet.stdSimplex.δ 2 ≫ t = q ∧
      SSet.stdSimplex.δ 0 ≫ t = SSet.const x ∧ SSet.stdSimplex.δ 1 ≫ t = SSet.const x) :
    ∃ t : Δ[2] ⟶ K, SSet.stdSimplex.δ 1 ≫ t = q ∧
      SSet.stdSimplex.δ 0 ≫ t = SSet.const x ∧ SSet.stdSimplex.δ 2 ≫ t = SSet.const x := by
  obtain ⟨t, a₂, a₀, a₁⟩ := h
  let f : ∀ (j : Fin 4) (_ : j ≠ 3), Δ[2] ⟶ K := fun j _ => if j = 1 then t else SSet.const x
  have hf : SSet.horn.IsCompatible f := by
    rw [SSet.horn.isCompatible_iff]
    intro j l hj hl hjl
    fin_cases j <;> fin_cases l <;> simp at hj hl hjl <;>
      simp [f, SSet.comp_const, a₀, a₁]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have f₀ : SSet.stdSimplex.δ 0 ≫ φ = SSet.const x := hφ 0 (by decide)
  have f₁ : SSet.stdSimplex.δ 1 ≫ φ = t := hφ 1 (by decide)
  have f₂ : SSet.stdSimplex.δ 2 ≫ φ = SSet.const x := hφ 2 (by decide)
  refine ⟨SSet.stdSimplex.δ 3 ≫ φ, ?_, ?_, ?_⟩
  · have e : (SSet.stdSimplex.δ 1 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 3 =
        SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 1 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 1) (j := 2) (by decide)
    rw [reassoc_of% e, f₁, a₂]
  · have e : (SSet.stdSimplex.δ 0 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 3 =
        SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 0 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 0) (j := 2) (by decide)
    rw [reassoc_of% e, f₀, SSet.comp_const]
  · have e : (SSet.stdSimplex.δ 2 : Δ[1] ⟶ Δ[2]) ≫ SSet.stdSimplex.δ 3 =
        SSet.stdSimplex.δ 2 ≫ SSet.stdSimplex.δ 2 :=
      SSet.stdSimplex.{u}.δ_comp_δ (n := 1) (i := 2) (j := 2) le_rfl
    rw [reassoc_of% e, f₂, SSet.comp_const]

end FusionFieldTheory
