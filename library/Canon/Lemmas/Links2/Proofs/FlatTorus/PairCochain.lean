import Canon.Lemmas.Duality.Support
import Canon.Lemmas.Manifold.TorusCubeCup
import Canon.Published2.FlatTorus.CoordinateCochain

/-!
# Two cochains for the class of `dxᵢ ∧ dxⱼ` on a torus

`Manifold.FlatTorus.pairCochain i j` is the product of integral winding numbers of paths that are
closed up by chosen paths to the base point.  The official
`Published2.FlatTorus.windingPairCochain i j` is the product of the real increments of the
coordinates.  They are different cocycles of the same class.

## Main result

* `Published2.Links.FlatTorus.pairCochain_sub_mem_singularCoboundaries`: their difference is a
  coboundary.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial SingularSimplex

namespace Published2.Links.FlatTorus

variable {d : ℕ}

/-- The value of the winding cochain on a singular simplex, from any real function along it. -/
theorem windingCochain_apply (i : Fin d)
    (σ : (TopCat.toSSet.obj (TopCat.of (Manifold.FlatTorus d))) _⦋1⦌)
    (x : C(stdSimplex ℝ (Fin 2), ℝ)) (hx : ∀ s, (x s : UnitAddCircle) = toMap σ s i) :
    Published2.FlatTorus.windingCochain i σ = x (stdSimplex.vertex 1) - x (stdSimplex.vertex 0) :=
  Published2.FlatTorus.lift_sub_eq (fun s => (Classical.choose_spec
    (Published2.FlatTorus.exists_coordinate_lift i (toMap σ)) s).trans (hx s).symm) _ _

/-- The winding cochains are cocycles. -/
theorem windingCochain_mem_oneCocycles (i : Fin d) :
    Published2.FlatTorus.windingCochain i ∈
      SingularCochain.oneCocycles (Manifold.FlatTorus d) ℝ := by
  intro σ
  obtain ⟨x, hx⟩ := Published2.FlatTorus.exists_coordinate_lift i (toMap σ)
  have h : ∀ k : Fin 3, Published2.FlatTorus.windingCochain i
      ((TopCat.toSSet.obj (TopCat.of (Manifold.FlatTorus d))).δ k σ) =
        x (stdSimplex.vertex (k.succAbove 1)) - x (stdSimplex.vertex (k.succAbove 0)) := fun k => by
    rw [windingCochain_apply i _ (x.comp
      ⟨stdSimplex.map k.succAbove, stdSimplex.continuous_map _⟩) fun s => ?_]
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex.map_vertex]
    · rw [toMap_δ_apply]
      exact hx _
  rw [h, h, h]
  simp [Fin.succAbove]

/-- On a loop at the origin the winding cochain is the winding number of the coordinate. -/
theorem windingCochain_ofPath (i : Fin d) (γ : Path (0 : Manifold.FlatTorus d) 0) :
    Published2.FlatTorus.windingCochain i (ofPath γ) =
      ((AddCircle.fundamentalGroupEquiv 1 (0 : UnitAddCircle) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map (continuous_apply i))))).toAdd : ℝ) := by
  obtain ⟨x, hx⟩ := Published2.FlatTorus.exists_coordinate_lift i (toMap (ofPath γ))
  have hγ : ∀ t, toMap (ofPath γ) (stdSimplexHomeomorphUnitInterval.symm t) = γ t := fun t => by
    rw [toMap_ofPath]
    exact congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
  have h := (AddCircle.fundamentalGroupEquiv_apply_eq_iff 1 (γ.map (continuous_apply i))
    ⟨fun t => x (stdSimplexHomeomorphUnitInterval.symm t), by fun_prop⟩
    (fun t => (hx _).trans (congrFun (hγ t) i)) _).1 rfl
  rw [windingCochain_apply i _ x hx]
  change x (stdSimplexHomeomorphUnitInterval.symm 1) =
    x (stdSimplexHomeomorphUnitInterval.symm 0) + _ at h
  rw [mul_one, ← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply,
    ← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply] at h
  exact sub_eq_iff_eq_add'.2 h

/-- A cocycle with the value of the winding cochain on loops differs from it by a coboundary. -/
theorem sub_windingCochain_mem (i : Fin d) {φ : singularCochain (Manifold.FlatTorus d) ℝ 1}
    (hφ : φ ∈ SingularCochain.oneCocycles (Manifold.FlatTorus d) ℝ)
    (h : ∀ γ : Path (0 : Manifold.FlatTorus d) 0,
      φ (ofPath γ) = Published2.FlatTorus.windingCochain i (ofPath γ)) :
    φ - Published2.FlatTorus.windingCochain i ∈
      singularCoboundariesB ℝ (Manifold.FlatTorus d) ℝ 1 := by
  have : PathConnectedSpace (Manifold.FlatTorus d) :=
    inferInstanceAs (PathConnectedSpace (Fin d → UnitAddCircle))
  have hm := sub_mem hφ (windingCochain_mem_oneCocycles i)
  obtain ⟨ψ, hψ⟩ := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero (0 : Manifold.FlatTorus d)
    ⟨_, hm⟩ (AddMonoidHom.ext fun p => by
      obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath p.toMul)
      change SingularCochain.pathValue _ (FundamentalGroup.toPath p.toMul) = 0
      rw [← hγ, SingularCochain.pathValue_mk]
      exact sub_eq_zero.2 (h γ))
  refine mem_singularCoboundaries_succ.2 ⟨ψ, funext fun σ => ?_⟩
  refine Eq.trans ?_ (hψ σ).symm
  rw [singularCoboundary_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

open TorusCup in
/-- **The two cochains have the same class.** For all coordinates `i` and `j` of a torus the cochain
`Manifold.FlatTorus.pairCochain i j` of the proofs, which is a cocycle by
`Manifold.FlatTorus.pairCochain_mem_singularCocycles`, and the official cochain
`Published2.FlatTorus.windingPairCochain i j` differ by a coboundary. -/
theorem pairCochain_sub_mem_singularCoboundaries (i j : Fin d) :
    Manifold.FlatTorus.pairCochain i j - Published2.FlatTorus.windingPairCochain i j ∈
      singularCoboundariesB ℝ (Manifold.FlatTorus d) ℝ 2 := by
  let F := TopCat.toSSet.map (TopCat.ofHom (Manifold.FlatTorus.coordPair i j))
  have key : ∀ (f : Additive (FundamentalGroup Torus base) →+ ℤ) (k : Fin d),
      (∀ γ : Path (0 : Manifold.FlatTorus d) 0, f (Additive.ofMul (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map (Manifold.FlatTorus.coordPair i j).continuous)))) =
        (AddCircle.fundamentalGroupEquiv 1 (0 : UnitAddCircle) (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (γ.map (continuous_apply k))))).toAdd) →
      (fun σ => ((SingularCochain.homCochain base f (F.app (op ⦋1⦌) σ) : ℤ) : ℝ)) -
        Published2.FlatTorus.windingCochain k ∈
          singularCoboundariesB ℝ (Manifold.FlatTorus d) ℝ 1 := by
    intro f k hf
    refine sub_windingCochain_mem k (fun s => ?_) fun γ => ?_
    · exact_mod_cast SingularCochain.homCochain_mem_oneCocycles base f (F.app (op ⦋2⦌) s)
    · rw [windingCochain_ofPath, ← hf γ]
      have e : F.app (op ⦋1⦌) (ofPath γ) =
          ofPath (γ.map (Manifold.FlatTorus.coordPair i j).continuous) := by
        refine ext_toMap fun s => ?_
        rw [toMap_ofPath]
        exact congrArg (Manifold.FlatTorus.coordPair i j) (toMap_ofPath γ s)
      rw [e, SingularCochain.homCochain_ofPath]
      exact congrArg _ (SingularCochain.conjValue_loop base f _)
  have h₁ := key windOne i fun _ => rfl
  have h₂ := key windTwo j fun _ => rfl
  set b : singularCochain (Manifold.FlatTorus d) ℝ 1 := fun σ =>
    ((SingularCochain.homCochain base windOne (F.app (op ⦋1⦌) σ) : ℤ) : ℝ)
  set c : singularCochain (Manifold.FlatTorus d) ℝ 1 := fun σ =>
    ((SingularCochain.homCochain base windTwo (F.app (op ⦋1⦌) σ) : ℤ) : ℝ)
  have hp : Manifold.FlatTorus.pairCochain i j = cochainCup (LinearMap.mul ℝ ℝ) 1 1 b c :=
    funext fun σ => Int.cast_mul _ _
  have ha (k : Fin d) : Published2.FlatTorus.windingCochain k ∈
      singularCocyclesB ℝ (Manifold.FlatTorus d) ℝ 1 := by
    refine mem_singularCocycles.2 (funext fun σ => ?_)
    rw [singularCoboundary_apply, Fin.sum_univ_three]
    simpa [sub_eq_add_neg] using windingCochain_mem_oneCocycles k σ
  have hc := add_mem (singularCoboundaries_le_singularCocycles 1 h₂) (ha j)
  rw [sub_add_cancel] at hc
  convert add_mem (cochainCup_mem_singularCoboundaries_left (LinearMap.mul ℝ ℝ) h₁ hc)
    (cochainCup_mem_singularCoboundaries_right (LinearMap.mul ℝ ℝ) (ha i) h₂) using 1
  rw [hp, Published2.FlatTorus.windingPairCochain, map_sub, map_sub, LinearMap.sub_apply,
    sub_add_sub_cancel]

end Published2.Links.FlatTorus
