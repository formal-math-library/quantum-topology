import Canon.Lemmas.HigherCat.HoPullbackHomotopy
import Canon.Lemmas.HigherCat.InvertibleArrow

/-!
# Homotopy fibres over the two ends of a path

Let `f` be a map of Kan complexes and `T` a simplicial set over its source which is the homotopy
fibre of `f` over the start of a path, by constant paths.  Then it is the homotopy fibre of `f` over
the end of the path too, by the given path.

## Main results

* `HigherCat.isWeakEquivalence_hoPullback_mk_ofHom`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {T A B : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]

/-- A simplicial set which is the homotopy fibre of `f` over the start of a path `ρ`, by constant
paths, is the homotopy fibre over the end of `ρ`, by the path `ρ`. -/
theorem isWeakEquivalence_hoPullback_mk_ofHom {f : A ⟶ B} {g g' : (Δ[0] : SSet.{u}) ⟶ B}
    (ρ : Δ[1] ⟶ B) (h₀ : intervalVertex 0 ≫ ρ = g) (h₁ : intervalVertex 1 ≫ ρ = g') {t : T ⟶ A}
    {s : T ⟶ Δ[0]} (w : t ≫ f = s ≫ g) (h : IsWeakEquivalence (hoPullback.lift w))
    (e₀ : t ≫ f = (s ≫ pathSpace.ofHom ρ) ≫ pathSpace.ev B 0)
    (e₁ : s ≫ g' = (s ≫ pathSpace.ofHom ρ) ≫ pathSpace.ev B 1) :
    IsWeakEquivalence (hoPullback.mk t s (s ≫ pathSpace.ofHom ρ) e₀ e₁) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_pathSpace B
  let φ : HoCospanMap f g f g' :=
    { left := 𝟙 A
      right := 𝟙 _
      base := 𝟙 B
      path := pathSpace.ofHom ρ
      left_comm := (Category.comp_id _).trans (Category.id_comp _).symm
      path_zero := (pathSpace.ofHom_ev ρ 0).trans (h₀.trans (Category.comp_id _).symm)
      path_one := (pathSpace.ofHom_ev ρ 1).trans (h₁.trans (Category.id_comp _).symm) }
  let Γ : Δ[1] ⟶ pathSpace B := MonoidalClosed.curry (intervalMin ≫ ρ)
  have hΓ : ∀ i, Γ ≫ pathSpace.ev B i = pathSpace.incl Δ[1] i ≫ intervalMin ≫ ρ := fun i => by
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
  have hΓ₀ : pathSpace.ofHom (Γ ≫ pathSpace.ev B 0) = g ≫ pathSpace.const B := by
    have : pathSpace.incl Δ[1] 0 ≫ intervalMin ≫ ρ = SSet.const (SSet.yonedaEquiv g) := by
      rw [pathSpace.incl, reassoc_of% lift_const_zero_id_intervalMin, SSet.const_comp, ← h₀,
        SSet.const_comp, SSet.yonedaEquiv_const]
    rw [hΓ, this, ← pathSpace.const_comp_const, ← SSet.yonedaEquiv_symm_zero,
      Equiv.symm_apply_apply]
  have hΓ₁ : Γ ≫ pathSpace.ev B 1 = ρ := by
    rw [hΓ, pathSpace.incl, reassoc_of% lift_const_one_id_intervalMin]
  have c₀ : t ≫ (f ≫ φ.base) ≫ pathSpace.const B =
      (s ≫ pathSpace.ofHom Γ) ≫ pathSpace.ev _ 0 := by
    rw [Category.assoc s, pathSpace.ofHom_ev, pathSpace.vertex_zero_comp_curry_intervalMin, h₀,
      Category.comp_id, reassoc_of% w]
  have c₁ : s ≫ φ.path = (s ≫ pathSpace.ofHom Γ) ≫ pathSpace.ev _ 1 := by
    rw [Category.assoc s, pathSpace.ofHom_ev, pathSpace.vertex_one_comp_curry_intervalMin]
  let r : T ⟶ φ.roof := hoPullback.mk t s (s ≫ pathSpace.ofHom Γ) c₀ c₁
  have hr : IsWeakEquivalence r := by
    have hb : IsWeakEquivalence φ.toBase :=
      isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
        (isWeakEquivalence_id _) (isWeakEquivalence_id B) _ _
    refine φ.isWeakEquivalence_start.of_comp_right ?_
    refine (congrArg IsWeakEquivalence (hoPullback.hom_ext ?_ ?_ ?_)).mp (h.comp hb)
    · simp [r, HoCospanMap.toBase, HoCospanMap.start]
    · simp [r, HoCospanMap.toBase, HoCospanMap.start]
    · simp [r, φ, HoCospanMap.toBase, HoCospanMap.start, pathSpace.ofHom_map, hΓ₀, reassoc_of% w]
  have hf : IsWeakEquivalence φ.finish :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev B 1) _ _
  refine (congrArg IsWeakEquivalence (hoPullback.hom_ext ?_ ?_ ?_)).mp (hr.comp hf)
  · simp [r, φ, HoCospanMap.finish]
  · simp [r, φ, HoCospanMap.finish]
  · simp [r, HoCospanMap.finish, pathSpace.ofHom_map, hΓ₁]

end HigherCat
