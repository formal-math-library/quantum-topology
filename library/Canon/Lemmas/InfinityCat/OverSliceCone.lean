import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.OverSliceCocone

/-!
# Vertices and edges of the fat slice over a vertex

The vertices of the fat slice `W // x` of a simplicial set `W` over a vertex `x` are the edges
of `W` with target `x`, and every `2`-simplex of `W` with last vertex `x` gives an edge of the
slice between the vertices of two of its faces.

## Main definitions and results

* `InfinityCat.squareCone`: the contraction `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` of the square onto the
  triangle, with its restrictions to the sides of the square.
* `InfinityCat.altSliceOver.coneVertex x ε hε`: the vertex of the slice over `x` given by an
  edge `ε` with target `x`.
* `InfinityCat.altSliceOver.coneEdge x θ hθ`: the edge of the slice over `x` given by a
  `2`-simplex `θ` with last vertex `x`, from the vertex of the long edge of `θ` to the vertex
  of its last edge, over the first edge of `θ`.
* `InfinityCat.altSliceOver.cocone_app_coneVertex`: the edge of the tautological cocone at the
  vertex of an edge `ε` is `ε`.
* `InfinityCat.altSliceOver.exists_eq_coneVertex`: every vertex of the slice is the vertex of
  its edge of the tautological cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The contraction of the square onto the triangle: the map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` that sends
a pair of a simplex `t` and a simplex `s` of `Δ[1]` to the simplex of `Δ[2]` that is `t` where
`s` is `0` and the last vertex where `s` is `1`. -/
def squareCone : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if (stdSimplex.objEquiv x.2).toOrderHom i = 0
      then ((stdSimplex.objEquiv x.1).toOrderHom i).castSucc else Fin.last 2, by
      intro i j h
      have h2 := (stdSimplex.objEquiv x.2).toOrderHom.monotone h
      have h1 := (stdSimplex.objEquiv x.1).toOrderHom.monotone h
      dsimp only
      split_ifs with hi hj hj
      · exact Fin.castSucc_le_castSucc_iff.2 h1
      · exact Fin.le_last _
      · rw [hj] at h2
        exact absurd (le_antisymm h2 (Fin.zero_le _)) hi
      · exact le_rfl⟩)
  naturality m m' θ := by
    ext x
    rfl

/-- Over the vertex `0` of the second factor, the contraction of the square is the face of
the triangle opposite to its last vertex. -/
theorem ι₀_squareCone : (ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ squareCone =
    stdSimplex.map (SimplexCategory.δ 2) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((if (0 : Fin 2) = 0 then ((stdSimplex.objEquiv x).toOrderHom i).castSucc
    else Fin.last 2 : Fin 3) : ℕ) =
      ((Fin.succAbove (2 : Fin 3) ((stdSimplex.objEquiv x).toOrderHom i) : Fin 3) : ℕ)
  generalize (stdSimplex.objEquiv x).toOrderHom i = a
  fin_cases a <;> rfl

/-- Over the vertex `1` of the second factor, the contraction of the square is constant at
the last vertex of the triangle. -/
theorem ι₁_squareCone : (ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ squareCone =
    const (stdSimplex.obj₀Equiv.symm 2) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  rfl

/-- At the vertex `1` of the first factor, the contraction of the square is the face of the
triangle opposite to its first vertex. -/
theorem δ_zero_whiskerRight_squareCone :
    (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ▷ (Δ[1] : SSet.{u})) ≫ squareCone =
      snd _ _ ≫ stdSimplex.map (SimplexCategory.δ 0) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  obtain ⟨x₁, x₂⟩ := x
  change ((if (stdSimplex.objEquiv x₂).toOrderHom i = 0
    then (Fin.castSucc (Fin.succAbove (0 : Fin 2) ((stdSimplex.objEquiv x₁).toOrderHom i)))
    else Fin.last 2 : Fin 3) : ℕ) =
    ((Fin.succAbove (0 : Fin 3) ((stdSimplex.objEquiv x₂).toOrderHom i) : Fin 3) : ℕ)
  generalize (stdSimplex.objEquiv x₂).toOrderHom i = a
  generalize (stdSimplex.objEquiv x₁).toOrderHom i = c
  fin_cases a <;> fin_cases c <;> rfl

/-- At the vertex `0` of the first factor, the contraction of the square is the face of the
triangle opposite to its middle vertex. -/
theorem δ_one_whiskerRight_squareCone :
    (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ▷ (Δ[1] : SSet.{u})) ≫ squareCone =
      snd _ _ ≫ stdSimplex.map (SimplexCategory.δ 1) := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  obtain ⟨x₁, x₂⟩ := x
  change ((if (stdSimplex.objEquiv x₂).toOrderHom i = 0
    then (Fin.castSucc (Fin.succAbove (1 : Fin 2) ((stdSimplex.objEquiv x₁).toOrderHom i)))
    else Fin.last 2 : Fin 3) : ℕ) =
    ((Fin.succAbove (1 : Fin 3) ((stdSimplex.objEquiv x₂).toOrderHom i) : Fin 3) : ℕ)
  generalize (stdSimplex.objEquiv x₂).toOrderHom i = a
  generalize (stdSimplex.objEquiv x₁).toOrderHom i = c
  fin_cases a <;> fin_cases c <;> rfl


namespace altSliceOver

variable {W : SSet.{u}}

/-- The vertex of the fat slice over a vertex `x` given by an edge of `W` with target `x`. -/
noncomputable def coneVertex (x : W _⦋0⦌) (ε : W _⦋1⦌) (hε : W.δ 0 ε = x) :
    (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌ :=
  ⟨⟨snd _ _ ≫ yonedaEquiv.symm ε, yonedaEquiv.symm (W.δ 1 ε)⟩, by
    have hc : ∀ y : W _⦋0⦌, (yonedaEquiv.symm y : Δ[0] ⟶ W) = const y := fun y =>
      ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const y)).symm
    constructor
    · change ι₀ ≫ snd _ _ ≫ yonedaEquiv.symm ε = fst _ _ ≫ yonedaEquiv.symm (W.δ 1 ε)
      rw [ι₀_snd_yonedaEquiv_symm, hc, comp_const]
    · change ι₁ ≫ snd _ _ ≫ yonedaEquiv.symm ε = snd _ _ ≫ yonedaEquiv.symm x
      rw [ι₁_snd_yonedaEquiv_symm, hc, comp_const, hε]⟩

/-- The vertex of the slice given by an edge only depends on the edge. -/
theorem coneVertex_congr {x : W _⦋0⦌} {ε ε' : W _⦋1⦌} (h : ε = ε') (hε : W.δ 0 ε = x)
    (hε' : W.δ 0 ε' = x) : coneVertex x ε hε = coneVertex x ε' hε' := by
  subst h
  rfl

/-- The last vertex of a `2`-simplex, as the image of the last vertex of the triangle. -/
theorem yonedaEquiv_symm_app_two (θ : W _⦋2⦌) :
    (yonedaEquiv.symm θ).app _ (stdSimplex.obj₀Equiv.symm 2) = W.δ 0 (W.δ 0 θ) := by
  have h : (stdSimplex.obj₀Equiv.symm 2 : (Δ[2] : SSet.{u}) _⦋0⦌) =
      (Δ[2] : SSet.{u}).δ 0 ((Δ[2] : SSet.{u}).δ 0 (yonedaEquiv (𝟙 Δ[2]))) := by
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  rw [h, δ_naturality_apply, δ_naturality_apply, yonedaEquiv_symm_app_id]

/-- The edge of the fat slice over a vertex `x` given by a `2`-simplex of `W` with last
vertex `x`: the square that is the `2`-simplex on one triangle and is degenerate on the
other. -/
noncomputable def coneEdge (x : W _⦋0⦌) (θ : W _⦋2⦌) (hθ : W.δ 0 (W.δ 0 θ) = x) :
    (altSliceOver (yonedaEquiv.symm x)) _⦋1⦌ :=
  ⟨⟨(fst _ _ ▷ Δ[1]) ≫ squareCone ≫ yonedaEquiv.symm θ, yonedaEquiv.symm (W.δ 2 θ)⟩, by
    have hc : ∀ y : W _⦋0⦌, (yonedaEquiv.symm y : Δ[0] ⟶ W) = const y := fun y =>
      ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const y)).symm
    constructor
    · change ι₀ ≫ (fst _ _ ▷ Δ[1]) ≫ squareCone ≫ yonedaEquiv.symm θ =
        fst _ _ ≫ yonedaEquiv.symm (W.δ 2 θ)
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCone]
      exact congrArg (fst _ _ ≫ ·) (stdSimplex_δ_comp_yonedaEquiv_symm 2 θ)
    · change ι₁ ≫ (fst _ _ ▷ Δ[1]) ≫ squareCone ≫ yonedaEquiv.symm θ =
        snd _ _ ≫ yonedaEquiv.symm x
      rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCone, const_comp, comp_const, hc,
        comp_const, yonedaEquiv_symm_app_two, hθ]⟩

/-- The projection of the edge of the slice given by a `2`-simplex is the first edge of the
`2`-simplex. -/
theorem forget_app_coneEdge (x : W _⦋0⦌) (θ : W _⦋2⦌) (hθ : W.δ 0 (W.δ 0 θ) = x) :
    (forget (yonedaEquiv.symm x)).app _ (coneEdge x θ hθ) = W.δ 2 θ :=
  Equiv.apply_symm_apply _ _

/-- The projection of the vertex of the slice given by an edge is the source of the edge. -/
theorem forget_app_coneVertex (x : W _⦋0⦌) (ε : W _⦋1⦌) (hε : W.δ 0 ε = x) :
    (forget (yonedaEquiv.symm x)).app _ (coneVertex x ε hε) = W.δ 1 ε :=
  Equiv.apply_symm_apply _ _

/-- The target of the edge of the slice given by a `2`-simplex is the vertex given by the
last edge of the `2`-simplex. -/
theorem δ_zero_coneEdge (x : W _⦋0⦌) (θ : W _⦋2⦌) (hθ : W.δ 0 (W.δ 0 θ) = x) :
    (altSliceOver (yonedaEquiv.symm x)).δ 0 (coneEdge x θ hθ) = coneVertex x (W.δ 0 θ) hθ := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((stdSimplex.map (SimplexCategory.δ 0) ▷ Δ[0]) ▷ Δ[1]) ≫
      (fst _ _ ▷ Δ[1]) ≫ squareCone ≫ yonedaEquiv.symm θ =
        snd _ _ ≫ yonedaEquiv.symm (W.δ 0 θ)
    rw [← MonoidalCategory.comp_whiskerRight_assoc, whiskerRight_fst,
      MonoidalCategory.comp_whiskerRight_assoc, ← Category.assoc (_ ▷ Δ[1]) squareCone,
      δ_zero_whiskerRight_squareCone, Category.assoc, ← Category.assoc, whiskerRight_snd]
    exact congrArg (snd _ _ ≫ ·) (stdSimplex_δ_comp_yonedaEquiv_symm 0 θ)
  · change stdSimplex.map (SimplexCategory.δ 0) ≫ yonedaEquiv.symm (W.δ 2 θ) =
      yonedaEquiv.symm (W.δ 1 (W.δ 0 θ))
    refine (stdSimplex_δ_comp_yonedaEquiv_symm 0 (W.δ 2 θ)).trans (congrArg _ ?_)
    have h : (SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) : ⦋0⦌ ⟶ ⦋2⦌) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      ext i
      fin_cases i
      rfl
    change W.map (SimplexCategory.δ 0).op (W.map (SimplexCategory.δ 2).op θ) =
      W.map (SimplexCategory.δ 1).op (W.map (SimplexCategory.δ 0).op θ)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

/-- The source of the edge of the slice given by a `2`-simplex is the vertex given by the
long edge of the `2`-simplex. -/
theorem δ_one_coneEdge (x : W _⦋0⦌) (θ : W _⦋2⦌) (hθ : W.δ 0 (W.δ 0 θ) = x)
    (hθ' : W.δ 0 (W.δ 1 θ) = x) :
    (altSliceOver (yonedaEquiv.symm x)).δ 1 (coneEdge x θ hθ) = coneVertex x (W.δ 1 θ) hθ' := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((stdSimplex.map (SimplexCategory.δ 1) ▷ Δ[0]) ▷ Δ[1]) ≫
      (fst _ _ ▷ Δ[1]) ≫ squareCone ≫ yonedaEquiv.symm θ =
        snd _ _ ≫ yonedaEquiv.symm (W.δ 1 θ)
    rw [← MonoidalCategory.comp_whiskerRight_assoc, whiskerRight_fst,
      MonoidalCategory.comp_whiskerRight_assoc, ← Category.assoc (_ ▷ Δ[1]) squareCone,
      δ_one_whiskerRight_squareCone, Category.assoc, ← Category.assoc, whiskerRight_snd]
    exact congrArg (snd _ _ ≫ ·) (stdSimplex_δ_comp_yonedaEquiv_symm 1 θ)
  · change stdSimplex.map (SimplexCategory.δ 1) ≫ yonedaEquiv.symm (W.δ 2 θ) =
      yonedaEquiv.symm (W.δ 1 (W.δ 1 θ))
    refine (stdSimplex_δ_comp_yonedaEquiv_symm 1 (W.δ 2 θ)).trans (congrArg _ ?_)
    have h : (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) : ⦋0⦌ ⟶ ⦋2⦌) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext i
      fin_cases i
      rfl
    change W.map (SimplexCategory.δ 1).op (W.map (SimplexCategory.δ 2).op θ) =
      W.map (SimplexCategory.δ 1).op (W.map (SimplexCategory.δ 1).op θ)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]

/-- The edge of the tautological cocone at the vertex of the slice given by an edge `ε` is
`ε`. -/
theorem cocone_app_coneVertex (x : W _⦋0⦌) (ε : W _⦋1⦌) (hε : W.δ 0 ε = x) :
    (cocone x).app _ (((altSliceOver (yonedaEquiv.symm x)).σ 0 (coneVertex x ε hε),
      yonedaEquiv (𝟙 Δ[1])) : (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]) _⦋1⦌) = ε :=
  yonedaEquiv_symm_app_id ε

/-- A map out of the product with the interval of a simplicial set with at most one simplex in
each dimension is given by its edge at a vertex. -/
theorem eq_snd_comp_of_subsingleton {X : SSet.{u}} [∀ d, Subsingleton (X.obj d)]
    (G : X ⊗ Δ[1] ⟶ W) (z : X _⦋0⦌) :
    G = snd _ _ ≫ yonedaEquiv.symm
      (G.app _ ((X.σ 0 z, yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌)) := by
  ext d ⟨a, τ⟩
  induction d using Opposite.rec with | _ d => ?_
  have h2 := NatTrans.naturality_apply G (stdSimplex.objEquiv τ).op
    ((X.σ 0 z, yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌)
  have h3 : (X ⊗ Δ[1]).map (stdSimplex.objEquiv τ).op
      ((X.σ 0 z, yonedaEquiv (𝟙 Δ[1])) : (X ⊗ Δ[1]) _⦋1⦌) = (a, τ) :=
    Prod.ext (Subsingleton.elim _ _) (by
      change (Δ[1] : SSet.{u}).map (stdSimplex.objEquiv τ).op (yonedaEquiv (𝟙 Δ[1])) = τ
      apply stdSimplex.objEquiv.injective
      exact Category.comp_id (stdSimplex.objEquiv τ))
  change G.app _ (a, τ) = W.map (stdSimplex.objEquiv τ).op _
  rw [← h2, h3]

/-- The simplicial set `Δ[0] ⊗ Δ[0]` has at most one simplex in each dimension. -/
theorem subsingleton_stdSimplex_zero_tensor (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] ⊗ Δ[0] : SSet.{u}).obj d) := by
  have h : ∀ a b : (Δ[0] : SSet.{u}).obj d, a = b := fun a b =>
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _)))
  exact ⟨fun a b => Prod.ext (h _ _) (h _ _)⟩

/-- Every vertex of the fat slice over a vertex `x` is the vertex given by an edge with target
`x`, namely by its edge of the tautological cocone. -/
theorem exists_eq_coneVertex (x : W _⦋0⦌) (s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌) :
    ∃ h : W.δ 0 ((cocone x).app _ (((altSliceOver (yonedaEquiv.symm x)).σ 0 s,
      yonedaEquiv (𝟙 Δ[1])) : (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]) _⦋1⦌)) = x,
      s = coneVertex x _ h := by
  have h0 : W.δ 0 ((cocone x).app _ (((altSliceOver (yonedaEquiv.symm x)).σ 0 s,
      yonedaEquiv (𝟙 Δ[1])) : (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]) _⦋1⦌)) = x := by
    refine (homotopyEdge (cocone x) s).tgt_eq.trans ?_
    rw [ι₁_cocone]
    exact const_app_vertex x s
  have h1 : W.δ 1 ((cocone x).app _ (((altSliceOver (yonedaEquiv.symm x)).σ 0 s,
      yonedaEquiv (𝟙 Δ[1])) : (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]) _⦋1⦌)) =
      yonedaEquiv s.1.2 := by
    refine (homotopyEdge (cocone x) s).src_eq.trans ?_
    rw [ι₀_cocone]
    rfl
  refine ⟨h0, Subtype.ext (Prod.ext ?_ ?_)⟩
  · have := subsingleton_stdSimplex_zero_tensor.{u}
    let z : (Δ[0] ⊗ Δ[0] : SSet.{u}) _⦋0⦌ := (yonedaEquiv (𝟙 Δ[0]), yonedaEquiv (𝟙 Δ[0]))
    refine (eq_snd_comp_of_subsingleton s.1.1 z).trans ?_
    change _ = snd _ _ ≫ yonedaEquiv.symm _
    congr 2
    exact congrArg (s.1.1.app _) (Prod.ext (Subsingleton.elim _ _) rfl)
  · change s.1.2 = yonedaEquiv.symm _
    rw [h1, Equiv.symm_apply_apply]

end altSliceOver

end InfinityCat
