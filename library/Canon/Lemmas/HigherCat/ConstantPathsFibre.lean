import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.HoArrow

/-!
# Homotopy fibres of simplicial sets with only constant paths

When all simplicial sets in sight have only constant paths, as discrete ones do, the path-space
homotopy fibre product has only constant paths again, and a vertex of a homotopy fibre is a
vertex of the total space that lies over the base point. Applied level by level, the spaces of
arrows of a multi-simplicial space whose levels have only constant paths have such levels again.

## Main results

* `HigherCat.HasConstantPaths.hoPullback`: homotopy fibre products have only constant paths.
* `HigherCat.hoPullback.fst_app_injective`, `HigherCat.hoPullback.exists_fst_app_eq`: the
  vertices of a homotopy fibre.
* `HigherCat.NUpleSimplicialSpace.hasConstantPaths_homSpace`: the levels of spaces of arrows.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- The path space of a simplicial set with only constant paths has only constant paths. -/
theorem HasConstantPaths.pathSpace (hZ : HasConstantPaths Z) :
    HasConstantPaths (pathSpace Z) := by
  intro K Φ
  have h := hZ K (Φ ≫ pathSpace.ev Z 0)
  have h₁ : Φ = (Φ ≫ pathSpace.ev Z 0) ≫ pathSpace.const Z := by
    rw [Category.assoc, hZ.ev_comp_const, Category.comp_id]
  have h₂ : (snd Δ[1] K ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
      Φ ≫ pathSpace.ev Z 0) ≫ pathSpace.const Z =
      snd Δ[1] K ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ Φ := by
    rw [Category.assoc, Category.assoc, Category.assoc, hZ.ev_comp_const, Category.comp_id]
  exact h₁.trans ((congrArg (· ≫ pathSpace.const Z) h).trans h₂)

/-- The point has only constant paths. -/
theorem hasConstantPaths_point : HasConstantPaths (Δ[0] : SSet.{u}) :=
  fun _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The homotopy fibre product of simplicial sets with only constant paths has only constant
paths. -/
theorem HasConstantPaths.hoPullback (hX : HasConstantPaths X) (hY : HasConstantPaths Y)
    (hZ : HasConstantPaths Z) (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasConstantPaths (hoPullback f g) := by
  intro K Φ
  apply hoPullback.hom_ext
  · simpa only [Category.assoc] using hX K (Φ ≫ hoPullback.fst f g)
  · simpa only [Category.assoc] using hY K (Φ ≫ hoPullback.snd f g)
  · simpa only [Category.assoc] using hZ.pathSpace K (Φ ≫ hoPullback.path f g)

/-- Over a base with only constant paths, a vertex of a homotopy fibre is determined by its
image in the total space. -/
theorem hoPullback.fst_app_injective (hZ : HasConstantPaths Z) (f : X ⟶ Z) (z : Δ[0] ⟶ Z) :
    Function.Injective ((hoPullback.fst f z).app (op ⦋0⦌)) := by
  intro p q h
  obtain ⟨e, w, hp⟩ :=
    hoPullback.exists_eq_lift_of_hasConstantPaths hZ f z (SSet.yonedaEquiv.symm p)
  obtain ⟨e', w', hq⟩ :=
    hoPullback.exists_eq_lift_of_hasConstantPaths hZ f z (SSet.yonedaEquiv.symm q)
  have key : ∀ (r : (hoPullback f z) _⦋0⦌) (c : X _⦋0⦌) (v : SSet.const c ≫ f = 𝟙 Δ[0] ≫ z),
      SSet.yonedaEquiv.symm r = hoPullback.lift (a := SSet.const c) (b := 𝟙 Δ[0]) v →
      (hoPullback.fst f z).app (op ⦋0⦌) r = c := by
    intro r c v hr
    have h₁ := congrArg (fun φ : Δ[0] ⟶ hoPullback f z =>
      SSet.yonedaEquiv (φ ≫ hoPullback.fst f z)) hr
    simp only [hoPullback.lift_fst, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_const] at h₁
    exact h₁
  have hee : e = e' := (key p e w hp).symm.trans (h.trans (key q e' w' hq))
  subst hee
  exact SSet.yonedaEquiv.symm.injective (hp.trans hq.symm)

/-- A vertex of the total space that lies over the base point is the image of a vertex of the
homotopy fibre. -/
theorem hoPullback.exists_fst_app_eq (f : X ⟶ Z) (z : Δ[0] ⟶ Z) (e : X _⦋0⦌)
    (he : f.app (op ⦋0⦌) e = z.app (op ⦋0⦌) pointVertex) :
    ∃ p : (hoPullback f z) _⦋0⦌, (hoPullback.fst f z).app (op ⦋0⦌) p = e := by
  have hz : z = SSet.const (z.app (op ⦋0⦌) pointVertex) := by
    rw [← SSet.const_comp]
    exact (Category.id_comp z).symm.trans
      (congrArg (· ≫ z) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have w : (SSet.const e : Δ[0] ⟶ X) ≫ f = 𝟙 Δ[0] ≫ z := by
    rw [SSet.const_comp, he, Category.id_comp]
    exact hz.symm
  refine ⟨SSet.yonedaEquiv (hoPullback.lift (a := SSet.const e) (b := 𝟙 Δ[0]) w), ?_⟩
  rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst, SSet.yonedaEquiv_const]

namespace NUpleSimplicialSpace

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The levels of the spaces of arrows of a multi-simplicial space all of whose levels have
only constant paths have only constant paths. -/
theorem hasConstantPaths_homSpace (hX : ∀ K, HasConstantPaths (X.obj K)) (x y : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) : HasConstantPaths ((X.homSpace x y).obj K) :=
  HasConstantPaths.hoPullback (hX _) hasConstantPaths_point ((hX _).tensor (hX _)) _ _

end NUpleSimplicialSpace

end HigherCat
