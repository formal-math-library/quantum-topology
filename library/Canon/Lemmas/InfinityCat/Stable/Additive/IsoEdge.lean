import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.Additive.Coproduct

/-!
# Pushouts of invertible edges

In a pushout square whose upper edge is invertible the lower edge is invertible: the square is
equivalent over its span to the square that is constant in the horizontal direction.

## Main results

* `InfinityCat.isIso_homMk_bottom`: the lower edge is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The contraction of the square onto its left column. -/
def squareFlatten : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ mapOfPair
    ⟨fun p => min p.1 p.2, fun _ _ h => min_le_min h.1 h.2⟩) (fst _ _ ≫ snd _ _)

/-- At the time `1` the contraction is the identity. -/
theorem ι₁_squareFlatten : ι₁ ≫ squareFlatten.{u} = 𝟙 _ := by
  ext d ⟨a, b⟩
  · exact SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)
  · rfl

/-- The edge of the contraction at a vertex. -/
theorem yonedaEquiv_squareFlatten (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (i j : Fin 2) :
    SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex i j)) (𝟙 Δ[1]) ≫ squareFlatten ≫ z) =
      ((unitSquareEdge 0 j i j (Fin.zero_le _) le_rfl).map z).edge := by
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  refine congrArg (z.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
    refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases i <;> fin_cases j <;>
    fin_cases l <;> rfl

variable [Quasicategory C]

/-- **In a pushout square with invertible upper edge the lower edge is invertible.** -/
theorem isIso_homMk_bottom (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (htop : IsIso (homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated)) :
    IsIso (homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated) := by
  let S : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let π := (MonoidalClosed.pre squareSpan.{u}.ι).app C
  have : Quasicategory ((ihom S).obj C) := inferInstance
  have : Quasicategory ((ihom (squareSpan : SSet.{u})).obj C) := inferInstance
  let z' : S ⟶ C := ι₀ ≫ squareFlatten ≫ z
  let g : Δ[1] ⟶ (ihom S).obj C := MonoidalClosed.curry (squareFlatten ≫ z)
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  have hg : ∀ i : Fin 2, g.app _ (stdSimplex.obj₀Equiv.symm i) = homVertexEquiv S C
      (lift (𝟙 S) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ squareFlatten ≫ z) := fun i =>
    (Equiv.symm_apply_eq _).1 ((homVertexEquiv_symm_app_eq_lift_comp_uncurry g _).trans
      (by rw [MonoidalClosed.uncurry_curry]))
  let F : Edge (homVertexEquiv S C z') (homVertexEquiv S C z) :=
    (q.map g).ofEq (hg 0) ((hg 1).trans (congrArg _
      (show ι₁ ≫ squareFlatten ≫ z = z by rw [← Category.assoc, ι₁_squareFlatten, Category.id_comp])))
  have hF : ∀ i j : Fin 2, (vertexEdge F (unitSquareVertex i j)).edge =
      ((unitSquareEdge 0 j i j (Fin.zero_le _) le_rfl).map z).edge := fun i j => by
    refine Eq.trans ?_ (yonedaEquiv_squareFlatten z i j)
    refine (congrArg (fun k : Δ[1] ⟶ C => k.app (op ⦋1⦌) q.edge)
      ((comp_evalAt g _).trans (by rw [MonoidalClosed.uncurry_curry]))).trans ?_
    exact (SSet.yonedaEquiv_comp (𝟙 Δ[1]) _).symm.trans (by rw [Category.id_comp])
  have vid : ∀ (j : Fin 2) (k : Edge (unitSquareVertex.{u} 0 j) (unitSquareVertex 0 j)),
      (k.map z).edge = (Edge.id (z.app _ (unitSquareVertex 0 j))).edge := fun j k => by
    refine Eq.trans ?_ (congrArg Edge.edge (Edge.map_id (unitSquareVertex 0 j) z))
    refine congrArg (z.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun l => by
        have h₀ := congrArg (fun x => stdSimplex.asOrderHom x.1 0) k.src_eq
        have h₁ := congrArg (fun x => stdSimplex.asOrderHom x.1 0) k.tgt_eq
        fin_cases l
        exacts [h₀, h₁]
    · exact SSet.stdSimplex.ext _ _ fun l => by
        have h₀ := congrArg (fun x => stdSimplex.asOrderHom x.2 0) k.src_eq
        have h₁ := congrArg (fun x => stdSimplex.asOrderHom x.2 0) k.tgt_eq
        fin_cases l
        exacts [h₀, h₁]
  -- the contraction is invertible over the span
  have hFinv : IsIso (homMk (V := (truncation 2).obj ((ihom (squareSpan : SSet.{u})).obj C))
      (F.map π).toTruncated) := by
    rw [← SSet.isInvertibleEdge_iff_isIso_homMk]
    have e : (F.map π).edge = SSet.yonedaEquiv
        (MonoidalClosed.curry (squareSpan.ι ▷ Δ[1] ≫ squareFlatten ≫ z)) := by
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
        ((MonoidalClosed.eq_curry_iff _ _).2 ((uncurry_comp_pre squareSpan.ι g).trans
          (by rw [MonoidalClosed.uncurry_curry]))))
      exact ((SSet.yonedaEquiv_comp (𝟙 _) (g ≫ π)).symm.trans (by rw [Category.id_comp]))
    rw [e]
    refine isInvertibleEdge_curry_of_components _ fun k => ?_
    have hk : lift (SSet.const k) (𝟙 Δ[1]) ≫ squareSpan.ι ▷ Δ[1] =
        lift (SSet.const k.1) (𝟙 _) := by
      ext d t <;> rfl
    rw [← Category.assoc, hk]
    rcases k.2 with hk' | hk'
    · obtain ⟨j, hj⟩ : ∃ j, k.1 = unitSquareVertex 0 j :=
        ⟨stdSimplex.asOrderHom k.1.2 0, Prod.ext (SSet.stdSimplex.ext _ _ fun l => by
          exact hk' l) (SSet.stdSimplex.ext _ _ fun l => by
          obtain rfl := Subsingleton.elim (α := Fin 1) l 0
          rfl)⟩
      rw [hj, yonedaEquiv_squareFlatten, vid]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
    · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (stdSimplex.asOrderHom k.1.1 0) with hi | hi
      · rw [show k.1 = unitSquareVertex 0 0 from Prod.ext (SSet.stdSimplex.ext _ _ fun l => by
          obtain rfl := Subsingleton.elim (α := Fin 1) l 0
          exact hi) (SSet.stdSimplex.ext _ _ fun l => hk' l), yonedaEquiv_squareFlatten, vid]
        exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
      · rw [show k.1 = unitSquareVertex 1 0 from Prod.ext (SSet.stdSimplex.ext _ _ fun l => by
          obtain rfl := Subsingleton.elim (α := Fin 1) l 0
          exact hi) (SSet.stdSimplex.ext _ _ fun l => hk' l), yonedaEquiv_squareFlatten]
        exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2 htop
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hFinv
  have hz : IsInitialOver π (homVertexEquiv S C z) :=
    isInitialExtension_squareSpan_of_isPushoutSquare z h
  obtain ⟨E, hE⟩ := hz.exists_edge (z' := homVertexEquiv S C z') I.inv
  obtain ⟨G, hG⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj ((ihom S).obj C)) E.toTruncated ≫
      homMk (V := (truncation 2).obj ((ihom S).obj C)) F.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff E F G).2 hG.symm
  have hEπ : E.map π = I.inv := Edge.ext hE
  have hGπ : homMk (V := (truncation 2).obj ((ihom (squareSpan : SSet.{u})).obj C))
      (G.map π).toTruncated = 𝟙 _ := by
    rw [← homMk_comp_homMk (s.map π).toTruncated, hEπ,
      homMk_comp_homMk I.invHomId.toTruncated]
    exact homMk_id _
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (π.app _ (homVertexEquiv S C z)))
    ((Edge.id (homVertexEquiv S C z)).map π) (G.map π)).2 (by
      rw [Edge.map_id, hGπ]
      exact (congrArg₂ (· ≫ ·) (homMk_id _) (homMk_id _)).trans (Category.id_comp _))
  have hGid : homMk G.toTruncated = 𝟙 _ :=
    (hz.homMk_eq (Edge.id _) G t).symm.trans (homMk_id _)
  -- read at the two lower corners
  obtain ⟨r⟩ := (TwoCells.nonempty_compStruct_iff E F (Edge.id (homVertexEquiv S C z))).2
    (hG.symm.trans (hGid.trans (homMk_id _).symm))
  have hc : ∀ v, homMk (vertexEdge E v).toTruncated ≫ homMk (vertexEdge F v).toTruncated =
      𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) (z.app _ v)) := fun v => by
    refine (homMk_vertexEdge_comp r v).trans ?_
    have e : vertexEdge (Edge.id (homVertexEquiv S C z)) v = Edge.id (z.app _ v) :=
      Edge.ext ((congrArg Edge.edge (Edge.map_id _ _)).trans
        (congrArg (C.σ 0) (evalAt_app_diagramVertex z v)))
    rw [e]
    exact homMk_id _
  have n := vertexEdge_naturality E (unitSquareEdge.{u} 0 1 1 1)
  have hz'01 : z'.app (op ⦋0⦌) (unitSquareVertex 0 1) = z.app _ (unitSquareVertex 0 1) :=
    congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => rfl) rfl)
  have hz'11 : z'.app (op ⦋0⦌) (unitSquareVertex 1 1) = z.app _ (unitSquareVertex 0 1) :=
    congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => rfl) rfl)
  let k : Edge (z.app _ (unitSquareVertex 1 1)) (z.app _ (unitSquareVertex 0 1)) :=
    (vertexEdge E (unitSquareVertex 1 1)).ofEq rfl hz'11
  let b : Edge (z.app _ (unitSquareVertex 0 1)) (z.app _ (unitSquareVertex 1 1)) :=
    (unitSquareEdge 0 1 1 1).map z
  refine ⟨homMk k.toTruncated, ?_, ?_⟩
  · obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 ((hc (unitSquareVertex 0 1)).trans
      (homMk_id _).symm)
    have hF₁ : (vertexEdge F (unitSquareVertex 0 1)).edge =
        (Edge.id (z.app _ (unitSquareVertex 0 1))).edge := (hF 0 1).trans (vid _ _)
    have hE₁ : homMk ((vertexEdge E (unitSquareVertex 0 1)).ofEq rfl hz'01).toTruncated = 𝟙 _ := by
      refine Eq.trans ?_ ((homMk_comp_homMk (Edge.CompStruct.mk
        (e₀₁ := (vertexEdge E (unitSquareVertex 0 1)).ofEq rfl hz'01)
        (e₁₂ := Edge.id (z.app _ (unitSquareVertex 0 1))) (e₀₂ := Edge.id _)
        t₁.simplex t₁.d₂ (t₁.d₀.trans hF₁) t₁.d₁).toTruncated).trans (homMk_id _))
      exact ((congrArg (_ ≫ ·) (homMk_id _)).trans (Category.comp_id _)).symm
    have hE₀ : ((unitSquareEdge.{u} 0 1 1 1).map z').edge =
        (Edge.id (z.app _ (unitSquareVertex 0 1))).edge := by
      refine Eq.trans ?_ (congrArg Edge.edge (Edge.map_id (unitSquareVertex 0 1) z))
      refine congrArg (z.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
        refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
    obtain ⟨D, hD⟩ := TwoCells.exists_homMk_eq (homMk b.toTruncated ≫
      homMk (vertexEdge E (unitSquareVertex 1 1)).toTruncated)
    obtain ⟨t₂⟩ := (TwoCells.nonempty_compStruct_iff _ _ D).2 hD.symm
    obtain ⟨t₃⟩ := (TwoCells.nonempty_compStruct_iff _ _ D).2 (n.trans hD.symm)
    refine ((homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := b) (e₁₂ := k)
      (e₀₂ := D.ofEq rfl hz'11) t₂.simplex t₂.d₂ t₂.d₀ t₂.d₁).toTruncated).trans
        (homMk_comp_homMk (Edge.CompStruct.mk
          (e₀₁ := (vertexEdge E (unitSquareVertex 0 1)).ofEq rfl hz'01)
          (e₁₂ := Edge.id (z.app _ (unitSquareVertex 0 1))) (e₀₂ := D.ofEq rfl hz'11)
          t₃.simplex t₃.d₂ (t₃.d₀.trans hE₀) t₃.d₁).toTruncated).symm).trans ?_
    rw [hE₁, Category.id_comp]
    exact homMk_id _
  · obtain ⟨t₁⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 ((hc (unitSquareVertex 1 1)).trans
      (homMk_id _).symm)
    exact (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := k) (e₁₂ := b) (e₀₂ := Edge.id _)
      t₁.simplex t₁.d₂ (t₁.d₀.trans ((hF 1 1).trans rfl)) t₁.d₁).toTruncated).trans (homMk_id _)

end InfinityCat
