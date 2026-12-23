import Canon.Lemmas.HigherCat.CoherentDiscrete

/-!
# Coherent natural transformations with discrete values

Let `F` be a diagram of simplicial sets and `V` a diagram of sets, viewed as a diagram of
discrete simplicial sets. A homotopy coherent natural transformation from `F` to `V` is a strict
one, and two of them that are joined by an edge are equal.

## Main results

* `HigherFusion.exists_natTrans_eq_of_discrete`: a point of the simplicial set of coherent
  transformations into a discrete diagram is the point of a natural transformation.
* `HigherFusion.natTrans_eq_of_π₀_mk_eq`: natural transformations whose points lie in one path
  component are equal.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace HigherFusion

variable {D : Type} [SmallCategory D] {F : D ⥤ SSet.{u}} {V : D ⥤ Type u}

/-- A vertex of a product of two simplicial sets is the pair of its coordinates. -/
theorem hom_app_eq_const_lift {A B C : SSet.{u}} (ψ : A ⊗ B ⟶ C) (a : A _⦋0⦌) (b : B _⦋0⦌) :
    (lift (SSet.const a) (𝟙 B) ≫ ψ).app (op ⦋0⦌) b = ψ.app (op ⦋0⦌) (a, b) := by
  refine congrArg (ψ.app (op ⦋0⦌)) (Prod.ext ?_ rfl)
  change A.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
  rw [SimplexCategory.const_eq_id]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A coherent family with values in a diagram of discrete simplicial sets is determined by its
values at the vertices of the source, whatever the source is. -/
theorem coherentFamily_ext_of_evalAt {K : SSet.{u}}
    {φ ψ : CoherentFamily F (V ⋙ discrete) K} (hφ : φ.IsCoherent) (hψ : ψ.IsCoherent)
    (h : ∀ (d : D) (x : F.obj d _⦋0⦌), φ.evalAt d x = ψ.evalAt d x) : φ = ψ := by
  funext n σ
  refine discrete_hom_ext fun p => ?_
  obtain ⟨x, a⟩ := p
  have e : ∀ χ : CoherentFamily F (V ⋙ discrete) K, χ.IsCoherent →
      lift (SSet.const x) (𝟙 (Δ[n] ⊗ K)) ≫ χ n σ =
        snd Δ[n] K ≫ χ.evalAt σ.right ((F.map σ.hom).app _ x) := by
    intro χ hχ
    refine (discrete_tensor_left_eq (C := Δ[n]) (K := K) (S := V.obj σ.right)
      (lift (SSet.const x) (𝟙 (Δ[n] ⊗ K)) ≫ χ n σ)
      ((SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0))).trans ?_
    exact congrArg (fun t => snd Δ[n] K ≫ t) (hχ.lift_const_last σ x)
  have key : lift (SSet.const x) (𝟙 (Δ[n] ⊗ K)) ≫ φ n σ =
      lift (SSet.const x) (𝟙 (Δ[n] ⊗ K)) ≫ ψ n σ := by
    rw [e φ hφ, e ψ hψ, h]
  have := congrArg (fun t => t.app (op ⦋0⦌) a) key
  erw [hom_app_eq_const_lift, hom_app_eq_const_lift] at this
  exact this

/-- The inclusion of a simplicial set into its product with two copies of the point. -/
noncomputable def pointPair (A : SSet.{u}) : A ⟶ A ⊗ (Δ[0] ⊗ Δ[0]) :=
  lift (𝟙 A) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))

/-- A point of the simplicial set of coherent transformations into a discrete diagram is the
point of a natural transformation. -/
theorem exists_natTrans_eq_of_discrete (φ : coherentNat F (V ⋙ discrete) _⦋0⦌) :
    ∃ α : F ⟶ V ⋙ discrete, coherentNat.ofNatTrans α = φ := by
  let comp : ∀ d, F.obj d ⟶ discrete.obj (V.obj d) := fun d =>
    pointPair (F.obj d) ≫ φ.1 0 (ComposableArrows.mk₀ d)
  have hval : ∀ (d : D) (x : F.obj d _⦋0⦌),
      (comp d).app (op ⦋0⦌) x = (coherentNat.evalAt d x).app (op ⦋0⦌) φ := by
    intro d x
    refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · symm
      change (F.obj d).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
      rw [SimplexCategory.const_eq_id]
      simp
    · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    · exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨{ app := comp, naturality := fun d d' g => discrete_hom_ext fun x => ?_ }, ?_⟩
  · change (comp d').app (op ⦋0⦌) ((F.map g).app _ x) = V.map g ((comp d).app (op ⦋0⦌) x)
    rw [hval, hval]
    exact congrArg (fun t => t.app (op ⦋0⦌) φ)
      (coherentNat.evalAt_map g (hasConstantPaths_discrete _) x)
  · refine Subtype.ext (coherentFamily_ext_of_evalAt (CoherentFamily.ofNatTrans_isCoherent _ _)
      φ.2 fun d x => ?_)
    refine SSet.yonedaEquiv.injective ?_
    exact (coherentNat.evalAt_ofNatTrans _ d x).trans (hval d x)

/-- Two natural transformations into a discrete diagram whose points lie in the same path
component are equal. -/
theorem natTrans_eq_of_π₀_mk_eq {α β : F ⟶ V ⋙ discrete}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans α) = SSet.π₀.mk (coherentNat.ofNatTrans β)) :
    α = β := by
  ext1
  funext d
  refine discrete_hom_ext fun x => ?_
  have h' := congrArg (discreteHomEquiv (coherentNat.evalAt (G := V ⋙ discrete) d x)) h
  rw [discreteHomEquiv_mk, discreteHomEquiv_mk] at h'
  erw [coherentNat.evalAt_ofNatTrans, coherentNat.evalAt_ofNatTrans] at h'
  exact h'

end HigherFusion
