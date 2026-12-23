import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Points of homotopy fibres from points of homotopy fibre products

A vertex of the homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` consists of a vertex `x` of
`X`, a vertex `y` of `Y` and a path from `f x` to `g y`.  So `x` and the path form a vertex of the
homotopy fibre of `f` over `g y`.

## Main definitions

* `HigherCat.hoPullback.toFibre v h`: the vertex of the homotopy fibre that `v` gives.

## Main results

* `HigherCat.hoPullback.exists_toFibre_eq`: every vertex of the homotopy fibre arises in this way.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {z : Δ[0] ⟶ Z}

/-- The vertex of the homotopy fibre of `f : X ⟶ Z` over the point `z` that a vertex `v` of the
homotopy fibre product of `f` with `g : Y ⟶ Z` gives when the component of `v` in `Y` lies over
`z`: the component of `v` in `X` with the path of `v`. -/
noncomputable def hoPullback.toFibre (v : (hoPullback f g) _⦋0⦌)
    (h : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) v) = z) : (hoPullback f z) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.mk (SSet.const ((hoPullback.fst f g).app (op ⦋0⦌) v)) (𝟙 Δ[0])
    (SSet.const ((hoPullback.path f g).app (op ⦋0⦌) v))
    (by rw [SSet.const_comp, SSet.const_comp, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply,
      hoPullback.condition₀])
    (by rw [Category.id_comp, SSet.const_comp, ← NatTrans.comp_app_apply, ← hoPullback.condition₁,
      h]))

/-- Every vertex of the homotopy fibre over the image `z` of a vertex `y` comes from a vertex of the
homotopy fibre product with component `y`. -/
theorem hoPullback.exists_toFibre_eq (y : Y _⦋0⦌) (hy : SSet.const (g.app (op ⦋0⦌) y) = z)
    (w : (hoPullback f z) _⦋0⦌) : ∃ (v : (hoPullback f g) _⦋0⦌)
      (h : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) v) = z),
      (hoPullback.snd f g).app (op ⦋0⦌) v = y ∧ hoPullback.toFibre v h = w := by
  subst hy
  obtain ⟨ψ, rfl⟩ := SSet.yonedaEquiv.surjective w
  let φ : Δ[0] ⟶ hoPullback f g := hoPullback.mk (ψ ≫ hoPullback.fst f _) (SSet.const y)
    (ψ ≫ hoPullback.path f _) (by rw [Category.assoc, Category.assoc, hoPullback.condition₀])
    (by rw [Category.assoc, ← hoPullback.condition₁, SSet.const_comp, SSet.comp_const,
      SSet.comp_const])
  have h : (hoPullback.snd f g).app (op ⦋0⦌) (SSet.yonedaEquiv φ) = y := by
    rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
  refine ⟨SSet.yonedaEquiv φ, ?_, h, ?_⟩
  · rw [NatTrans.comp_app_apply, h]
  · refine congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    · rw [hoPullback.mk_fst, ← SSet.yonedaEquiv_comp, hoPullback.mk_fst,
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [hoPullback.mk_path, ← SSet.yonedaEquiv_comp, hoPullback.mk_path,
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

end HigherCat
