import Canon.Lemmas.InfinityCat.EvalAtEdge
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.Stable.Additive.SquareEnds

/-!
# Null pushouts are coproducts

A pushout square whose first corner is a zero vertex exhibits its last corner as the coproduct of
its two middle corners in the homotopy category.

## Main results

* `InfinityCat.nonempty_isColimit_binaryCofan`: the universal property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct)

noncomputable section

namespace InfinityCat

variable {K C : SSet.{u}} {F G H : K ⟶ C}

/-- The component at a vertex of an edge between maps. -/
def vertexEdge (E : Edge (homVertexEquiv K C F) (homVertexEquiv K C G)) (v : K _⦋0⦌) :
    Edge (F.app _ v) (G.app _ v) :=
  (E.map (SSet.evalAt C v)).ofEq (evalAt_app_diagramVertex F v) (evalAt_app_diagramVertex G v)

/-- Components of composable edges between maps compose. -/
theorem homMk_vertexEdge_comp [Quasicategory C]
    {E : Edge (homVertexEquiv K C F) (homVertexEquiv K C G)}
    {E' : Edge (homVertexEquiv K C G) (homVertexEquiv K C H)}
    {E'' : Edge (homVertexEquiv K C F) (homVertexEquiv K C H)} (s : Edge.CompStruct E E' E'')
    (v : K _⦋0⦌) :
    homMk (vertexEdge E v).toTruncated ≫ homMk (vertexEdge E' v).toTruncated =
      homMk (vertexEdge E'' v).toTruncated :=
  homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := vertexEdge E v) (e₁₂ := vertexEdge E' v)
    (e₀₂ := vertexEdge E'' v) (s.map (SSet.evalAt C v)).simplex (s.map (SSet.evalAt C v)).d₂
    (s.map (SSet.evalAt C v)).d₀ (s.map (SSet.evalAt C v)).d₁).toTruncated

/-- The components of an edge between maps form a natural family in the homotopy category. -/
theorem vertexEdge_naturality [Quasicategory C]
    (E : Edge (homVertexEquiv K C F) (homVertexEquiv K C G)) {v w : K _⦋0⦌} (e : Edge v w) :
    homMk (vertexEdge E v).toTruncated ≫ homMk (e.map G).toTruncated =
      homMk (e.map F).toTruncated ≫ homMk (vertexEdge E w).toTruncated := by
  let q : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (yonedaEquiv (𝟙 _)) (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl)
  let φ := evalAtEdge C e
  have h₀ : ∀ X : K ⟶ C, φ.app _ (homVertexEquiv K C X, stdSimplex.obj₀Equiv.symm 0) =
      X.app _ v := fun X =>
    (congrArg (fun k => k.app (op ⦋0⦌) (homVertexEquiv K C X)) (ι₀_evalAtEdge C e)).trans
      (evalAt_app_diagramVertex X v)
  have h₁ : ∀ X : K ⟶ C, φ.app _ (homVertexEquiv K C X, stdSimplex.obj₀Equiv.symm 1) =
      X.app _ w := fun X =>
    (congrArg (fun k => k.app (op ⦋0⦌) (homVertexEquiv K C X)) (ι₁_evalAtEdge C e)).trans
      (evalAt_app_diagramVertex X w)
  let D : Edge (F.app _ v) (G.app _ w) := ((pairEdge E q).map φ).ofEq (h₀ F) (h₁ G)
  have e₀ : ((pairEdge E (Edge.id (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))).map φ).edge =
      (vertexEdge E v).edge :=
    Eq.trans (by exact congrArg (φ.app (op ⦋1⦌)) (Prod.ext rfl (const_app_edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) E.edge).symm))
      (congrArg (fun k => k.app (op ⦋1⦌) E.edge) (ι₀_evalAtEdge C e))
  have e₁ : ((pairEdge E (Edge.id (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))).map φ).edge =
      (vertexEdge E w).edge :=
    Eq.trans (by exact congrArg (φ.app (op ⦋1⦌)) (Prod.ext rfl (const_app_edge (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌) E.edge).symm))
      (congrArg (fun k => k.app (op ⦋1⦌) E.edge) (ι₁_evalAtEdge C e))
  have eX : ∀ X : K ⟶ C, ((pairEdge (Edge.id (homVertexEquiv K C X)) q).map φ).edge =
      (e.map X).edge := fun X => by
    refine (congrArg (φ.app (op ⦋1⦌)) (Prod.ext
      (const_app_edge (homVertexEquiv K C X) q.edge).symm rfl)).trans ?_
    refine ((SSet.yonedaEquiv_comp
      (lift (SSet.const (homVertexEquiv K C X)) (𝟙 Δ[1])) φ).symm.trans
        (component_evalAtEdge C e _)).trans ?_
    exact congrArg (fun k : K ⟶ C => k.app (op ⦋1⦌) e.edge)
      ((homVertexEquiv K C).symm_apply_apply X)
  let a := (pairCompStruct (Edge.CompStruct.compId E) (Edge.CompStruct.idComp q)).map φ
  let b := (pairCompStruct (Edge.CompStruct.idComp E) (Edge.CompStruct.compId q)).map φ
  exact (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := vertexEdge E v) (e₁₂ := e.map G)
      (e₀₂ := D) a.simplex (a.d₂.trans e₀) (a.d₀.trans (eX G)) a.d₁).toTruncated).trans
    (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := e.map F) (e₁₂ := vertexEdge E w)
      (e₀₂ := D) b.simplex (b.d₂.trans (eX F)) (b.d₀.trans e₁) b.d₁).toTruncated).symm

/-- The edge between maps given by a homotopy. -/
theorem exists_vertexEdge_of_homotopy (h : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) :
    ∃ E : Edge (homVertexEquiv K C F) (homVertexEquiv K C G),
      ∀ v, (vertexEdge E v).edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h) :=
  exists_edge_of_homotopy h h₀ h₁

variable [Quasicategory C]

/-- Edges out of a pushout square on a zero vertex with homotopic components at the middle
corners have homotopic components at the last corner. -/
theorem homMk_vertexEdge_eq {z t : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (E E' : Edge (homVertexEquiv _ C z) (homVertexEquiv _ C t))
    (h₁₀ : homMk (vertexEdge E (unitSquareVertex 1 0)).toTruncated =
      homMk (vertexEdge E' (unitSquareVertex 1 0)).toTruncated)
    (h₀₁ : homMk (vertexEdge E (unitSquareVertex 0 1)).toTruncated =
      homMk (vertexEdge E' (unitSquareVertex 0 1)).toTruncated) :
    homMk (vertexEdge E (unitSquareVertex 1 1)).toTruncated =
      homMk (vertexEdge E' (unitSquareVertex 1 1)).toTruncated := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (z.app _ (unitSquareVertex 1 0)))
    _ _).2 ((congrArg (· ≫ _) (homMk_id (V := (truncation 2).obj C) _)).trans
      ((Category.id_comp _).trans h₁₀))
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (z.app _ (unitSquareVertex 0 1)))
    _ _).2 ((congrArg (· ≫ _) (homMk_id (V := (truncation 2).obj C) _)).trans
      ((Category.id_comp _).trans h₀₁))
  have hid : ∀ v, (Edge.id (z.app (op ⦋0⦌) v)).edge =
      C.σ 0 ((SSet.evalAt C v).app _ (homVertexEquiv _ C z)) := fun v =>
    congrArg (C.σ 0) (evalAt_app_diagramVertex z v).symm
  let t' : Edge.CompStruct (Edge.id ((squareEnds C).app _ (homVertexEquiv _ C z)))
      (E.map (squareEnds C)) (E'.map (squareEnds C)) :=
    Edge.CompStruct.mk (X := C ⊗ C) (s.simplex, s'.simplex)
      (Prod.ext (s.d₂.trans (hid _)) (s'.d₂.trans (hid _))) (Prod.ext s.d₀ s'.d₀)
      (Prod.ext s.d₁ s'.d₁)
  have e := (isInitialOver_squareEnds z (isStronglyInitial_of_isHomInitial h₀.1) h).homMk_eq E E' t'
  obtain ⟨r⟩ := (TwoCells.nonempty_compStruct_iff (Edge.id (homVertexEquiv _ C z)) E E').2
    ((congrArg (· ≫ _) (homMk_id (V := (truncation 2).obj _) _)).trans
      ((Category.id_comp _).trans e))
  rw [← homMk_vertexEdge_comp r]
  have hi : vertexEdge (Edge.id (homVertexEquiv _ C z)) (unitSquareVertex 1 1) =
      Edge.id (z.app _ (unitSquareVertex 1 1)) :=
    Edge.ext ((congrArg Edge.edge (Edge.map_id _ _)).trans (hid _).symm)
  rw [hi]
  exact ((congrArg (· ≫ _) (homMk_id (V := (truncation 2).obj C) _)).trans
    (Category.id_comp _)).symm

/-- **A pushout square on a zero vertex is a coproduct in the homotopy category.** -/
theorem nonempty_isColimit_binaryCofan (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)))
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    Nonempty (IsColimit (BinaryCofan.mk
      (homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated :
        hoObj (z.app _ (unitSquareVertex 1 0)) ⟶ hoObj (z.app _ (unitSquareVertex 1 1)))
      (homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated :
        hoObj (z.app _ (unitSquareVertex 0 1)) ⟶ hoObj (z.app _ (unitSquareVertex 1 1))))) := by
  let S : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  have : Quasicategory ((ihom S).obj C) := inferInstance
  have hc : ∀ (x : C _⦋0⦌) {v w : S _⦋0⦌} (e : Edge v w),
      homMk ((e.map (SSet.const x : S ⟶ C)).ofEq (SSet.const_app_vertex x v)
        (SSet.const_app_vertex x w)).toTruncated = 𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x) :=
    fun x v w e => by
      refine (congrArg (fun d => homMk (V := (truncation 2).obj C) d) ?_).trans (homMk_id _)
      exact Truncated.Edge.ext (const_app_edge x e.edge)
  have hconj : ∀ {a b b' : C _⦋0⦌} (f : Edge a b) (hb : b = b'),
      homMk (f.ofEq rfl hb).toTruncated = homMk f.toTruncated ≫
        eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C)) hb) :=
    fun f hb => by
      subst hb
      exact (Category.comp_id _).symm
  have hconj' : ∀ {a a' b b' : C _⦋0⦌} (f : Edge a b) (ha : a = a') (hb : b = b'),
      homMk f.toTruncated ≫
          eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C)) hb) =
        eqToHom (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C)) ha) ≫
          homMk (f.ofEq ha hb).toTruncated := fun f ha hb => by
    subst ha hb
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  -- the edges with given component at the last corner
  have hlast : ∀ {x : C _⦋0⦌} (m : hoObj (z.app _ (unitSquareVertex 1 1)) ⟶ hoObj x),
      ∃ E : Edge (homVertexEquiv S C z) (homVertexEquiv S C (SSet.const x)),
        homMk ((vertexEdge E (unitSquareVertex 1 0)).ofEq rfl
            (SSet.const_app_vertex x _)).toTruncated =
          homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated ≫ m ∧
        homMk ((vertexEdge E (unitSquareVertex 0 1)).ofEq rfl
            (SSet.const_app_vertex x _)).toTruncated =
          homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated ≫ m ∧
        homMk ((vertexEdge E (unitSquareVertex 1 1)).ofEq rfl
            (SSet.const_app_vertex x _)).toTruncated = m := by
    intro x m
    obtain ⟨M, rfl⟩ := TwoCells.exists_homMk_eq m
    have hend : ∀ {a b : C _⦋0⦌} (M : Edge a b) (i : Fin 2) (c : C _⦋0⦌), C.δ i.rev M.edge = c →
        (SSet.yonedaEquiv.symm M.edge).app _ (stdSimplex.obj₀Equiv.symm i) = c := fun M i c hc => by
      refine Eq.trans ?_ hc
      refine congrArg (C.map · M.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun j => ?_))))
      obtain rfl := Subsingleton.elim (α := Fin 1) j 0
      fin_cases i <;> rfl
    obtain ⟨A, hA⟩ := exists_vertexEdge_of_homotopy (F := z)
      (G := SSet.const (z.app _ (unitSquareVertex 1 1))) (squareCollapse ≫ z)
      (by rw [← Category.assoc, ι₀_squareCollapse, Category.id_comp])
      (by rw [← Category.assoc, ι₁_squareCollapse, const_comp])
    obtain ⟨B, hB⟩ := exists_vertexEdge_of_homotopy
      (F := (SSet.const (z.app _ (unitSquareVertex 1 1)) : S ⟶ C)) (G := SSet.const x)
      (snd _ _ ≫ SSet.yonedaEquiv.symm M.edge)
      (by rw [ι₀_snd_assoc, const_comp]; exact congrArg SSet.const (hend M 0 _ M.src_eq))
      (by rw [ι₁_snd_assoc, const_comp]; exact congrArg SSet.const (hend M 1 _ M.tgt_eq))
    obtain ⟨E, hE⟩ := TwoCells.exists_homMk_eq
      (homMk (V := (truncation 2).obj ((ihom S).obj C)) A.toTruncated ≫
        homMk (V := (truncation 2).obj ((ihom S).obj C)) B.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff A B E).2 hE.symm
    have hB' : ∀ v, (vertexEdge B v).edge = M.edge := fun v => by
      rw [hB, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    have key : ∀ (v : S _⦋0⦌) (k : Edge v (unitSquareVertex 1 1)),
        (vertexEdge A v).edge = (k.map z).edge →
        homMk ((vertexEdge E v).ofEq rfl (SSet.const_app_vertex x v)).toTruncated =
          homMk (k.map z).toTruncated ≫ homMk M.toTruncated := fun v k hk =>
      (homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := k.map z) (e₁₂ := M)
        (e₀₂ := (vertexEdge E v).ofEq rfl (SSet.const_app_vertex x v))
        (s.map (SSet.evalAt C v)).simplex ((s.map (SSet.evalAt C v)).d₂.trans hk)
        ((s.map (SSet.evalAt C v)).d₀.trans (hB' v))
        (s.map (SSet.evalAt C v)).d₁).toTruncated).symm
    have hA' : ∀ i j : Fin 2,
        (vertexEdge A (unitSquareVertex i j)).edge =
          ((unitSquareEdge i j 1 1 (Fin.le_last _) (Fin.le_last _)).map z).edge := fun i j => by
      rw [hA, ← Category.assoc, SSet.yonedaEquiv_comp]
      refine congrArg (z.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
        refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases i <;> fin_cases j <;>
        fin_cases l <;> rfl
    refine ⟨E, key _ _ (hA' 1 0), key _ _ (hA' 0 1), (key _ _ (hA' 1 1)).trans ?_⟩
    have : (unitSquareEdge 1 1 1 1).map z = Edge.id (z.app _ (unitSquareVertex 1 1)) := by
      refine Edge.ext (Eq.trans ?_ (congrArg Edge.edge (Edge.map_id (unitSquareVertex 1 1) z)))
      refine congrArg (z.app (op ⦋1⦌)) (Prod.ext ?_ ?_) <;>
        refine SSet.stdSimplex.ext _ _ fun l => ?_ <;> fin_cases l <;> rfl
    rw [this]
    exact (congrArg (· ≫ _) (homMk_id (V := (truncation 2).obj C) _)).trans (Category.id_comp _)
  have hex : ∀ (T : hoFunctor.obj C) (p : hoObj (z.app _ (unitSquareVertex 1 0)) ⟶ T)
      (q : hoObj (z.app _ (unitSquareVertex 0 1)) ⟶ T),
      ∃! m : hoObj (z.app _ (unitSquareVertex 1 1)) ⟶ T,
        homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated ≫ m = p ∧
          homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated ≫ m = q := by
    intro T p q
    obtain ⟨x, rfl⟩ : ∃ x, hoObj x = T := ⟨T.as.as, rfl⟩
    obtain ⟨P, rfl⟩ := TwoCells.exists_homMk_eq p
    obtain ⟨Q, rfl⟩ := TwoCells.exists_homMk_eq q
    have hv : ∀ v, (SSet.evalAt C v).app _ (homVertexEquiv S C (SSet.const x)) = x := fun v =>
      (evalAt_app_diagramVertex _ v).trans (SSet.const_app_vertex x v)
    obtain ⟨E, hE⟩ := (isInitialOver_squareEnds z (isStronglyInitial_of_isHomInitial h₀.1)
      h).exists_edge (z' := homVertexEquiv S C (SSet.const x))
        ((pairEdge P Q).ofEq
          (Prod.ext (evalAt_app_diagramVertex z _).symm (evalAt_app_diagramVertex z _).symm)
          (Prod.ext (hv _).symm (hv _).symm))
    let c := fun v => homMk ((vertexEdge E v).ofEq rfl (SSet.const_app_vertex x v)).toTruncated
    have hP : c (unitSquareVertex 1 0) = homMk P.toTruncated :=
      congrArg (fun d => homMk (V := (truncation 2).obj C) d)
        (Truncated.Edge.ext (y := P.toTruncated) (congrArg Prod.fst hE))
    have hQ : c (unitSquareVertex 0 1) = homMk Q.toTruncated :=
      congrArg (fun d => homMk (V := (truncation 2).obj C) d)
        (Truncated.Edge.ext (y := Q.toTruncated) (congrArg Prod.snd hE))
    have hnat : ∀ {v w : S _⦋0⦌} (e : Edge v w), homMk (e.map z).toTruncated ≫ c w = c v := by
      intro v w e
      have k := hconj' (e.map (SSet.const x : S ⟶ C)) (SSet.const_app_vertex x v)
        (SSet.const_app_vertex x w)
      rw [hc x e, Category.comp_id] at k
      simp only [c, hconj]
      rw [← k, ← Category.assoc, ← Category.assoc, vertexEdge_naturality E e]
    refine ⟨c (unitSquareVertex 1 1), ⟨(hnat _).trans hP, (hnat _).trans hQ⟩, fun m hm => ?_⟩
    obtain ⟨E', h₁₀, h₀₁, h₁₁⟩ := hlast m
    have step : ∀ v, homMk (vertexEdge E v).toTruncated =
          homMk (vertexEdge E' v).toTruncated ↔
        c v = homMk ((vertexEdge E' v).ofEq rfl (SSet.const_app_vertex x v)).toTruncated := by
      intro v
      simp only [c, hconj]
      exact (cancel_mono _).symm
    exact h₁₁.symm.trans ((step _).1 (homMk_vertexEdge_eq h₀ h E E'
      ((step _).2 (hP.trans (hm.1.symm.trans h₁₀.symm)))
      ((step _).2 (hQ.trans (hm.2.symm.trans h₀₁.symm))))).symm
  exact ⟨BinaryCofan.IsColimit.mk _ (fun p q => (hex _ p q).choose)
    (fun p q => (hex _ p q).choose_spec.1.1) (fun p q => (hex _ p q).choose_spec.1.2)
    fun p q m h₁ h₂ => (hex _ p q).choose_spec.2 m ⟨h₁, h₂⟩⟩

end InfinityCat
