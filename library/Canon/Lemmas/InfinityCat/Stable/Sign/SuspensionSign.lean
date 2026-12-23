import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.Stable.Sign.Transposition
import Canon.Lemmas.InfinityCat.Stable.SuspensionSource

/-!
# Transposed suspension squares and identifications with suspension

Exchanging the coordinates is an involution of the suspension squares of a quasicategory that
keeps both corners.  In a stable quasicategory an identification of a functor with suspension
takes opposite values at a square and at its transpose (Lurie, *Higher algebra*, Lemma 1.1.2.10).

## Main results

* `InfinityCat.suspensionTransposition`: the involution.
* `InfinityCat.suspensionIso_hom_app_transposition`: the sign.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

variable {C : SSet.{u}} [Quasicategory C]

/-- The transpose of a suspension square is a suspension square. -/
theorem pre_transposition_mem_suspensionDiagrams {F : ((ihom (Δ[1] ⊗ Δ[1])).obj C) _⦋0⦌}
    (hF : IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)) :
    IsCoexactTriangle C (((MonoidalClosed.pre squareTransposition).app C).app _ F) ∧
      IsZeroVertex C
        (squareCorner C (((MonoidalClosed.pre squareTransposition).app C).app _ F) 1 0) := by
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := hF
  have e := homOfVertex_pre_app_vertex squareTransposition F
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [squareCorner, e]
    exact h₁₀
  · rw [e, isPushoutSquare_transposition_iff]
    exact hpo
  · rw [squareCorner, e]
    exact h₀₁

variable (C) in
/-- The involution of suspension squares that exchanges the coordinates. -/
def suspensionTransposition :
    (suspensionDiagrams C : SSet.{u}) ⟶ (suspensionDiagrams C : SSet.{u}) :=
  Subcomplex.lift ((suspensionDiagrams C).ι ≫ (MonoidalClosed.pre squareTransposition).app C)
    (range_le_fullSubcomplex (P := {F | IsCoexactTriangle C F ∧
        IsZeroVertex C (squareCorner C F 1 0)})
      ((suspensionDiagrams C).ι ≫ (MonoidalClosed.pre squareTransposition).app C)
      fun x : (suspensionDiagrams C : SSet.{u}) _⦋0⦌ =>
        pre_transposition_mem_suspensionDiagrams ((vertex_mem_fullSubcomplex_iff
          (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) _).1 x.2))

/-- The transposition keeps the first corner. -/
theorem suspensionTransposition_source :
    suspensionTransposition C ≫ suspensionSource C = suspensionSource C := by
  rw [suspensionSource]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt C _) (Subcomplex.lift_ι _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg ((suspensionDiagrams C).ι ≫ ·)
      (SSet.pre_app_comp_evalAt squareTransposition C (unitSquareVertex 0 0))))

/-- The transposition keeps the last corner. -/
theorem suspensionTransposition_target :
    suspensionTransposition C ≫ suspensionTarget C = suspensionTarget C := by
  rw [suspensionTarget]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ evalAt C _) (Subcomplex.lift_ι _ _))).trans
    ((Category.assoc _ _ _).trans (congrArg ((suspensionDiagrams C).ι ≫ ·)
      (SSet.pre_app_comp_evalAt squareTransposition C (unitSquareVertex 1 1))))

omit [Quasicategory C] in
/-- The value at a vertex of the simplex of a family of diagrams is its component. -/
theorem evalAt_app_mapEdge {K : SSet.{u}} {f g : K ⟶ C} (H : K ⊗ Δ[1] ⟶ C) (H₀ : ι₀ ≫ H = f)
    (H₁ : ι₁ ≫ H = g) (k : K _⦋0⦌) :
    (evalAt C k).app _ (MapEdge.mapEdge H H₀ H₁).edge = (component H H₀ H₁ k).edge := by
  refine (congrArg ((evalAt C k).app _) (TwoCells.funSimplex_eq_yonedaEquiv_curry H)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [comp_evalAt, MonoidalClosed.uncurry_curry]

omit [Quasicategory C] in
/-- The class of an edge, read between equal objects. -/
theorem hoFunctor_map_edgeHoClass {X : SSet.{u}} (F : X ⟶ C) {a b : X _⦋0⦌} (k : Edge a b)
    {x y : C _⦋0⦌} (e : Edge x y) (h : F.app _ k.edge = e.edge) :
    (hoFunctor.map F).toFunctor.map (edgeHoClass k) =
      eqToHom (congrArg hoObj ((k.map F).src_eq.symm.trans ((congrArg (C.δ 1) h).trans e.src_eq))) ≫
        edgeHoClass e ≫
      eqToHom (congrArg hoObj (e.tgt_eq.symm.trans ((congrArg (C.δ 0) h.symm).trans
        (k.map F).tgt_eq))) := by
  obtain rfl : x = F.app _ a :=
    e.src_eq.symm.trans ((congrArg (C.δ 1) h.symm).trans (k.map F).src_eq)
  obtain rfl : y = F.app _ b :=
    e.tgt_eq.symm.trans ((congrArg (C.δ 0) h.symm).trans (k.map F).tgt_eq)
  obtain rfl : e = k.map F := Edge.ext h.symm
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

omit [Quasicategory C] in
/-- An edge whose image is degenerate has an identity as image in the homotopy category. -/
theorem hoFunctor_map_edgeHoClass_of_degenerate {X : SSet.{u}} (F : X ⟶ C) {a b : X _⦋0⦌}
    (k : Edge a b) {x : C _⦋0⦌} (h : F.app _ k.edge = (Edge.id x).edge) :
    ∃ e, (hoFunctor.map F).toFunctor.map (edgeHoClass k) = eqToHom e := by
  rw [hoFunctor_map_edgeHoClass F k (Edge.id x) h,
    show edgeHoClass (Edge.id x) = 𝟙 _ from HomotopyCategory.homMk_id _, Category.id_comp,
    eqToHom_trans]
  exact ⟨_, rfl⟩

omit [Quasicategory C] in
/-- Edges with the same image have the same class in the homotopy category. -/
theorem hoFunctor_map_edgeHoClass_congr {X Y : SSet.{u}} (F : X ⟶ C) (G : Y ⟶ C) {a b : X _⦋0⦌}
    (k : Edge a b) {a' b' : Y _⦋0⦌} (k' : Edge a' b') (h : F.app _ k.edge = G.app _ k'.edge) :
    ∃ p q, (hoFunctor.map F).toFunctor.map (edgeHoClass k) =
      eqToHom p ≫ (hoFunctor.map G).toFunctor.map (edgeHoClass k') ≫ eqToHom q :=
  ⟨_, _, hoFunctor_map_edgeHoClass F k (k'.map G) h⟩

omit [Quasicategory C] in
/-- An identification with suspension is natural in edges of suspension squares. -/
theorem suspensionIso_naturality_of_degenerate {S : hoFunctor.obj C ⥤ hoFunctor.obj C}
    (φ : SuspensionIso C S) {a b : (suspensionDiagrams C : SSet.{u}) _⦋0⦌} (k : Edge a b)
    {x : C _⦋0⦌} (h : (suspensionSource C).app _ k.edge = (Edge.id x).edge) :
    ∃ e, eqToHom e ≫ φ.hom.app (hoObj b) =
      φ.hom.app (hoObj a) ≫
        (hoFunctor.map (suspensionTarget C)).toFunctor.map (edgeHoClass k) := by
  obtain ⟨e, he⟩ := hoFunctor_map_edgeHoClass_of_degenerate (suspensionSource C) k h
  refine ⟨congrArg S.obj e, ?_⟩
  have := φ.hom.naturality (edgeHoClass k)
  rw [Functor.comp_map, he, eqToHom_map] at this
  exact this

/-- Between two suspension squares there is an invertible edge over every equality of their first
corners. -/
theorem exists_invertible_edge_of_source_eq (a b : (suspensionDiagrams C : SSet.{u}) _⦋0⦌)
    (h : (suspensionSource C).app _ b = (suspensionSource C).app _ a) :
    ∃ k : Edge a b, (suspensionSource C).app _ k.edge =
        (Edge.id ((suspensionSource C).app _ a)).edge ∧ IsIso (edgeHoClass k) := by
  have : Quasicategory (suspensionDiagrams C : SSet.{u}) :=
    quasicategory_fullSubcomplex {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}
  obtain ⟨k, hk, hinv⟩ := IsInitialOver.exists_invertible_lift
    (isInitialOver_suspensionFirstCorner a) (isInitialOver_suspensionFirstCorner b)
    ((Edge.id ((suspensionSource C).app _ a)).ofEq rfl h.symm)
    ((Edge.InvStruct.invStructId _).ofEq rfl)
  exact ⟨k, hk, (SSet.isInvertibleEdge_iff_isIso_homMk k).1 hinv⟩

/-- Three naturality squares over identities: if a change `K` compares `φ` with `φ₀`, its
transpose compares `φt` with `φ₀t`, and `φ₀t` is `-φ₀`, then `φt` is `-φ`. -/
theorem eq_neg_of_squares {D : Type*} [Category D] [Preadditive D]
    {A A₀ At A₀t W W₀ W₁ Wt W₀t : D} (φ : A ⟶ W) (φt : At ⟶ Wt) (φ₀ : A₀ ⟶ W₀)
    (φ₀t : A₀t ⟶ W₀t) (K : W ⟶ W₀) [IsIso K] {a₁ : A = A₀} {a₂ : At = A₀t} {a₃ : A₀ = A₀t}
    {b : Wt = W} {b' : W₀ = W₀t} {c : W₀ = W₁} {c' : W₁ = W₀t}
    (n₁ : eqToHom a₁ ≫ φ₀ = φ ≫ K)
    (n₂ : eqToHom a₂ ≫ φ₀t = φt ≫ eqToHom b ≫ K ≫ eqToHom b')
    (n₃ : eqToHom a₃ ≫ φ₀t = φ₀ ≫ eqToHom c ≫ (-𝟙 W₁) ≫ eqToHom c') (h : At = A) :
    φt = eqToHom h ≫ (-φ) ≫ eqToHom b.symm := by
  subst a₁ a₂ a₃ b c c'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Preadditive.comp_neg] at *
  rw [← cancel_mono K, ← n₂, n₃, n₁, Preadditive.neg_comp]

omit [Quasicategory C] in
/-- The corners on both sides of a symmetric square are those of the row it comes from. -/
theorem app_vertex_of_symmetric (f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ squareTopRow ≫ f) (i : Fin 2) :
    z.app _ (unitSquareVertex 0 i) = f.app _ (unitSquareVertex i 0) ∧
      z.app _ (unitSquareVertex i 0) = f.app _ (unitSquareVertex i 0) := by
  obtain ⟨hzr, hzc⟩ := squareTopRow_comp_of_symmetric hz
  have h₀ : squareTopRow.app _ (stdSimplex.obj₀Equiv.symm i) = unitSquareVertex.{u} i 0 :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have h₁ : (squareColumn 0).app _ (stdSimplex.obj₀Equiv.symm i) = unitSquareVertex.{u} 0 i :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl
  have hr := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm i)) hzr
  have hc := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm i)) hzc
  simp only [comp_app, ConcreteCategory.comp_apply, h₀, h₁] at hr hc
  exact ⟨hc, hr⟩

/-- Every suspension square has the first corner of a symmetric one. -/
theorem exists_symmetric_suspensionSquare (hC : IsStableCategory C)
    (s : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :
    ∃ (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (e : (Δ[1] : SSet.{u}) ⟶ C)
      (s₀ : (suspensionDiagrams C : SSet.{u}) _⦋0⦌),
      squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ e ∧
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      s₀.1 = diagramVertex z ∧
      (suspensionSource C).app _ s₀ = (suspensionSource C).app _ s := by
  obtain ⟨⟨-, -⟩, hs₁₀⟩ := (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) _).1 s.2
  let e : (Δ[1] : SSet.{u}) ⟶ C := squareTopRow ≫ homOfVertex s.1
  obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_stable hC (squareSpan.ι ≫ squareMax ≫ e)
  obtain ⟨hzr, hzc⟩ := squareTopRow_comp_of_symmetric hz
  have hcol := app_vertex_of_symmetric (homOfVertex s.1) hz
  have hz₀₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) := (hcol 1).1.symm ▸ hs₁₀
  have hz₁₀ : IsZeroVertex C (z.app _ (unitSquareVertex 1 0)) := (hcol 1).2.symm ▸ hs₁₀
  have hmem : IsCoexactTriangle C (diagramVertex z) ∧
      IsZeroVertex C (squareCorner C (diagramVertex z) 1 0) := by
    unfold IsCoexactTriangle squareCorner
    rw [homOfVertex_diagramVertex_eq]
    exact ⟨⟨hz₀₁, hpo⟩, hz₁₀⟩
  refine ⟨z, e, ⟨diagramVertex z, (vertex_mem_fullSubcomplex_iff
    (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) _).2 hmem⟩,
    hz, hz₀₁, hpo, rfl, ?_⟩
  exact (evalAt_app_diagramVertex z _).trans
    ((hcol 0).1.trans (evalAt_app_eq_homOfVertex_app s.1 (unitSquareVertex 0 0)).symm)

/-- A symmetric suspension square has an edge to its transpose that is an identity at the first
corner and `-1` at the last. -/
theorem exists_edge_transposition_eq_neg_id [Preadditive (hoFunctor.obj C)]
    (hC : IsStableCategory C) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ e)
    (hz₀₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (s₀ : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) (hs₀ : s₀.1 = diagramVertex z) :
    ∃ (g : Edge s₀ ((suspensionTransposition C).app _ s₀))
      (θ : Edge (z.app _ (unitSquareVertex 1 1)) (z.app _ (unitSquareVertex 1 1))),
      (suspensionSource C).app _ g.edge = (Edge.id (z.app _ (unitSquareVertex 0 0))).edge ∧
        (suspensionTarget C).app _ g.edge = θ.edge ∧
        edgeHoClass θ = -𝟙 (hoObj (z.app _ (unitSquareVertex 1 1))) := by
  obtain ⟨B, B₀, B₁, θ, hB, hθ, hθ'⟩ := exists_transpositionFamily_eq_neg_id hC hz hz₀₁ hpo
  have hv : ∀ f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, MapEdge.mapVertex f = diagramVertex f := fun f => by
    rw [MapEdge.mapVertex, TwoCells.funSimplex_eq_yonedaEquiv_curry]
    rfl
  have ht : ((suspensionTransposition C).app _ s₀).1 = diagramVertex (squareTransposition ≫ z) :=
    (congrArg (fun v => ((MonoidalClosed.pre squareTransposition).app C).app _ v) hs₀).trans
      (pre_app_diagramVertex _ z)
  obtain ⟨g, hg⟩ := exists_map_ι_eq (C := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C)
    (P := {F | IsCoexactTriangle C F ∧ IsZeroVertex C (squareCorner C F 1 0)}) (x := s₀) (y := (suspensionTransposition C).app _ s₀)
    ((MapEdge.mapEdge B B₀ B₁).ofEq ((hv z).trans hs₀.symm) ((hv _).trans ht.symm))
  have hedge : (suspensionDiagrams C).ι.app _ g.edge = (MapEdge.mapEdge B B₀ B₁).edge :=
    congrArg Edge.edge hg
  refine ⟨g, θ, ?_,
    ((congrArg ((evalAt C _).app _) hedge).trans (evalAt_app_mapEdge B B₀ B₁ _)).trans hθ.symm, hθ'⟩
  refine ((congrArg ((evalAt C _).app _) hedge).trans (evalAt_app_mapEdge B B₀ B₁ _)).trans ?_
  let p : (squareSpan.{u} : SSet.{u}) _⦋0⦌ := ⟨unitSquareVertex 0 0, Or.inl fun _ => rfl⟩
  exact (component_whiskerRight_edge squareSpan.ι B (a := squareSpan.ι ≫ z)
    (b := squareSpan.ι ≫ squareTransposition ≫ z) (by rw [ι₀_comp_assoc, B₀])
    (by rw [ι₁_comp_assoc, B₁]) B₀ B₁ p).symm.trans
      ((congrArg (fun f => SSet.yonedaEquiv (lift (SSet.const p) (𝟙 _) ≫ f)) hB).trans
        (component_fst_comp (squareSpan.ι ≫ z) p))

/-- **The transpose of a suspension square has the opposite identification with suspension.** -/
theorem suspensionIso_hom_app_transposition [Preadditive (hoFunctor.obj C)]
    (hC : IsStableCategory C) {S : hoFunctor.obj C ⥤ hoFunctor.obj C} (φ : SuspensionIso C S)
    (s : (suspensionDiagrams C : SSet.{u}) _⦋0⦌) :
    φ.hom.app (hoObj ((suspensionTransposition C).app _ s)) =
      eqToHom (congrArg (fun v => S.obj (hoObj v))
          (congrArg (fun f => f.app _ s) suspensionTransposition_source)) ≫
        (-(φ.hom.app (hoObj s))) ≫
      eqToHom (congrArg hoObj
        (congrArg (fun f => f.app _ s) suspensionTransposition_target).symm) := by
  obtain ⟨z, e, s₀, hz, hz₀₁, hpo, hs₀, hsrc⟩ := exists_symmetric_suspensionSquare hC s
  obtain ⟨k, hk, hkiso⟩ := exists_invertible_edge_of_source_eq s s₀ hsrc
  obtain ⟨g, θ, hgs, hgt, hθ⟩ := exists_edge_transposition_eq_neg_id hC hz hz₀₁ hpo s₀ hs₀
  obtain ⟨a₁, n₁⟩ := suspensionIso_naturality_of_degenerate φ k hk
  obtain ⟨a₂, n₂⟩ := suspensionIso_naturality_of_degenerate φ (k.map (suspensionTransposition C))
    ((congrArg (fun f => f.app _ k.edge) suspensionTransposition_source).trans hk)
  obtain ⟨a₃, n₃⟩ := suspensionIso_naturality_of_degenerate φ g hgs
  obtain ⟨b, b', hkt⟩ := hoFunctor_map_edgeHoClass_congr (suspensionTarget C) (suspensionTarget C)
    (k.map (suspensionTransposition C)) k
    (congrArg (fun f => f.app _ k.edge) suspensionTransposition_target)
  refine eq_neg_of_squares (φ.hom.app (hoObj s)) _ (φ.hom.app (hoObj s₀))
    (φ.hom.app (hoObj ((suspensionTransposition C).app _ s₀)))
    ((hoFunctor.map (suspensionTarget C)).toFunctor.map (edgeHoClass k)) n₁
    (n₂.trans (congrArg (_ ≫ ·) hkt)) (n₃.trans (congrArg (_ ≫ ·)
      ((hoFunctor_map_edgeHoClass (suspensionTarget C) g θ hgt).trans
        (congrArg (fun x => eqToHom _ ≫ x ≫ eqToHom _) hθ)))) _

end InfinityCat

end
