import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.Stable.Sign.Families
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# The cube of a symmetric pushout square

A square with the same edge on both sides of its span is symmetric there, so it is the face of a
cube in three ways: two copies at `(1, 0, ·)` and `(0, 1, ·)`, one at `(·, ·, 0)`.  Such a cube is an
initial extension of its two vertical faces as soon as its horizontal faces are pushout squares, so
it has families to other cubes over families on these two faces.

## Main results

* `InfinityCat.exists_symmetricCube`: the cube.
* `InfinityCat.exists_cubeFamily`: families out of it.
* `InfinityCat.homMk_component_eq_comp`: their components commute with the edges of the cubes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

variable {C : SSet.{u}}

/-- The lower row of the square. -/
def squareBottomRow : (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- The larger coordinate along the upper row is the coordinate. -/
theorem squareTopRow_squareMax : squareTopRow.{u} ≫ squareMax = 𝟙 _ := by
  ext d a
  exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.zero_le _)

/-- The larger coordinate along the first column is the coordinate. -/
theorem squareColumn_squareMax : squareColumn.{u} 0 ≫ squareMax = 𝟙 _ := by
  ext d a
  exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.zero_le _)

/-- The upper row of the square, in the span. -/
def spanTopRow : (Δ[1] : SSet.{u}) ⟶ (squareSpan.{u} : SSet.{u}) :=
  Subcomplex.lift squareTopRow (by
    rintro d _ ⟨y, rfl⟩
    exact Or.inr fun _ => rfl)

/-- The first column of the square, in the span. -/
def spanColumn : (Δ[1] : SSet.{u}) ⟶ (squareSpan.{u} : SSet.{u}) :=
  Subcomplex.lift (squareColumn 0) (by
    rintro d _ ⟨y, rfl⟩
    exact Or.inl fun _ => rfl)

theorem spanTopRow_ι : spanTopRow.{u} ≫ squareSpan.ι = squareTopRow := rfl

theorem spanColumn_ι : spanColumn.{u} ≫ squareSpan.ι = squareColumn 0 := rfl

/-- The sides of a square with a symmetric span. -/
theorem squareTopRow_comp_of_symmetric {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {e : (Δ[1] : SSet.{u}) ⟶ C} (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ e) :
    squareTopRow ≫ z = e ∧ squareColumn 0 ≫ z = e := by
  refine ⟨?_, ?_⟩
  · rw [← spanTopRow_ι, Category.assoc, hz, ← Category.assoc, spanTopRow_ι,
      ← Category.assoc, squareTopRow_squareMax, Category.id_comp]
  · rw [← spanColumn_ι, Category.assoc, hz, ← Category.assoc, spanColumn_ι,
      ← Category.assoc, squareColumn_squareMax, Category.id_comp]

/-- The two vertical faces of the cube. -/
def verticalFaces : ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) : SSet.{u}).Subcomplex :=
  squareSpan.preimage (fst ((Δ[1] : SSet.{u}) ⊗ Δ[1]) Δ[1])

variable [Quasicategory C]

omit [Quasicategory C] in
/-- A family of initial extensions is an initial extension along the product with the base. -/
theorem isInitialExtension_preimage_fst {B Q : SSet.{u}} (S : B.Subcomplex) {z : B ⊗ Q ⟶ C}
    (hz : ∀ q : Q _⦋0⦌, IsInitialExtension S.ι (lift (𝟙 B) (SSet.const q) ≫ z)) :
    IsInitialExtension (S.preimage (fst B Q)).ι z := by
  rw [isInitialExtension_iff_unionProd]
  intro n f hf
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let P : (Q ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := D.preimage (snd Q Δ[n + 1])
  let r : (S.unionProd P : SSet.{u}) ⟶ ((S.preimage (fst B Q)).unionProd D : SSet.{u}) :=
    Subcomplex.lift ((S.unionProd P).ι ≫ (α_ B Q Δ[n + 1]).inv) (by
      rintro d _ ⟨⟨x, hx⟩, rfl⟩
      exact ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).elim
        (fun h => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
        fun h => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  obtain ⟨F, hF⟩ := IsInitialExtension.exists_extension (S := S) (Q := Q ⊗ Δ[n + 1]) P
    (fun q => by
      change q.2 ∈ D.obj (op ⦋0⦌)
      simp [D, boundary_obj_eq_univ]) (r ≫ f) (fun m b _ hb => by
      convert hz ((Q ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1
        using 1
      subst hf
      ext d x
      refine congrArg (f.app d) (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_)))
      obtain ⟨i, hi⟩ := not_not.1 hb 0
      exact le_antisymm
        (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _))
  refine ⟨(α_ B Q Δ[n + 1]).hom ≫ F, ?_⟩
  ext d ⟨⟨⟨b, q⟩, t⟩, hx⟩
  have hy : (b, (q, t)) ∈ (S.unionProd P).obj d :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 hx)
  exact congrArg (fun φ => φ.app d ⟨(b, (q, t)), hy⟩) hF

/-- A cube whose horizontal faces are pushout squares is an initial extension of its vertical
faces. -/
theorem isInitialExtension_verticalFaces {D : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    {z₀ z₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (D₀ : ι₀ ≫ D = z₀) (D₁ : ι₁ ≫ D = z₁)
    (h₀ : IsPushoutSquare ((unitSquareTriangle 0 1).map z₀) ((unitSquareTriangle 1 0).map z₀))
    (h₁ : IsPushoutSquare ((unitSquareTriangle 0 1).map z₁) ((unitSquareTriangle 1 0).map z₁)) :
    IsInitialExtension verticalFaces.ι D := by
  refine isInitialExtension_preimage_fst squareSpan fun q => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
  fin_cases i
  · exact (isPushoutSquare_iff_isInitialExtension _).1 (D₀.symm ▸ h₀ : IsPushoutSquare
      ((unitSquareTriangle 0 1).map (ι₀ ≫ D)) ((unitSquareTriangle 1 0).map (ι₀ ≫ D)))
  · exact (isPushoutSquare_iff_isInitialExtension _).1 (D₁.symm ▸ h₁ : IsPushoutSquare
      ((unitSquareTriangle 0 1).map (ι₁ ≫ D)) ((unitSquareTriangle 1 0).map (ι₁ ≫ D)))

/-- **The cube of a symmetric pushout square.**  Two symmetric pushout squares, the second on the
lower row of the first, are the horizontal faces of a cube whose vertical faces are both the first
square. -/
theorem exists_symmetricCube {z T : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ e)
    (hT : squareSpan.ι ≫ T = squareSpan.ι ≫ squareMax ≫ squareBottomRow ≫ z)
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ D : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₀ ≫ D = z ∧ ι₁ ≫ D = T ∧
      squareTopRow ▷ Δ[1] ≫ D = z ∧ squareColumn 0 ▷ Δ[1] ≫ D = z := by
  have h₀ : ι₀ ≫ squareSpan.ι ▷ Δ[1] ≫ squareMax ▷ Δ[1] ≫ z = squareSpan.ι ≫ z := by
    rw [ι₀_comp_assoc, ι₀_comp_assoc, hz, ← (squareTopRow_comp_of_symmetric hz).1]
    rfl
  have h₁ : ι₁ ≫ squareSpan.ι ▷ Δ[1] ≫ squareMax ▷ Δ[1] ≫ z = squareSpan.ι ≫ T := by
    rw [ι₁_comp_assoc, ι₁_comp_assoc, hT]
    rfl
  obtain ⟨D, D₀, D₁, hD⟩ :=
    ((isPushoutSquare_iff_isInitialExtension z).1 hpo).exists_family _ h₀ h₁
  refine ⟨D, D₀, D₁, ?_, ?_⟩
  · rw [← spanTopRow_ι, comp_whiskerRight_assoc, hD, ← comp_whiskerRight_assoc, spanTopRow_ι,
      ← comp_whiskerRight_assoc, squareTopRow_squareMax, id_whiskerRight, Category.id_comp]
  · rw [← spanColumn_ι, comp_whiskerRight_assoc, hD, ← comp_whiskerRight_assoc, spanColumn_ι,
      ← comp_whiskerRight_assoc, squareColumn_squareMax, id_whiskerRight, Category.id_comp]

omit [Quasicategory C] in
/-- **Families out of a cube.**  Families of squares on the two vertical faces that agree on the
common edge extend to a family of cubes. -/
theorem exists_cubeFamily {D z : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hD : IsInitialExtension verticalFaces.ι D)
    (F F' : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (F₀ : ι₀ ≫ F = squareTopRow ▷ Δ[1] ≫ D) (F₁ : ι₁ ≫ F = squareTopRow ▷ Δ[1] ≫ z)
    (F₀' : ι₀ ≫ F' = squareColumn 0 ▷ Δ[1] ≫ D) (F₁' : ι₁ ≫ F' = squareColumn 0 ▷ Δ[1] ≫ z)
    (h : squareColumn 0 ▷ Δ[1] ≫ F = squareColumn 0 ▷ Δ[1] ≫ F') :
    ∃ G : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₀ ≫ G = D ∧ ι₁ ≫ G = z ∧
      (squareTopRow ▷ Δ[1]) ▷ Δ[1] ≫ G = F ∧ (squareColumn 0 ▷ Δ[1]) ▷ Δ[1] ≫ G = F' := by
  classical
  let τ : (verticalFaces : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    { app := fun d => ↾fun p =>
        if ∀ l, stdSimplex.asOrderHom p.1.1.1.2 l = 0 then F.app d ((p.1.1.1.1, p.1.1.2), p.2)
        else F'.app d ((p.1.1.1.2, p.1.1.2), p.2)
      naturality := fun d d' φ => by
        ext p
        change (if ∀ l, stdSimplex.asOrderHom p.1.1.1.2 (φ.unop.toOrderHom l) = 0 then
            F.app d' ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).map φ ((p.1.1.1.1, p.1.1.2), p.2))
          else F'.app d' ((((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]).map φ ((p.1.1.1.2, p.1.1.2), p.2))) =
          C.map φ (if ∀ l, stdSimplex.asOrderHom p.1.1.1.2 l = 0 then
              F.app d ((p.1.1.1.1, p.1.1.2), p.2)
            else F'.app d ((p.1.1.1.2, p.1.1.2), p.2))
        by_cases hp : ∀ l, stdSimplex.asOrderHom p.1.1.1.2 l = 0
        · rw [if_pos hp, if_pos fun l => hp (φ.unop.toOrderHom l)]
          exact NatTrans.naturality_apply F φ _
        · have h₁ : ∀ l, stdSimplex.asOrderHom p.1.1.1.1 l = 0 := p.1.2.resolve_right hp
          rw [if_neg hp]
          by_cases hp' : ∀ l, stdSimplex.asOrderHom p.1.1.1.2 (φ.unop.toOrderHom l) = 0
          · rw [if_pos hp']
            refine Eq.trans ?_ (NatTrans.naturality_apply F' φ _)
            let c : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj d' :=
              ((Δ[1] : SSet.{u}).map φ p.1.1.2, (Δ[1] : SSet.{u}).map φ p.2)
            have hk := congrArg (fun ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => ψ.app d' c) h
            refine Eq.trans ?_ (hk.trans ?_)
            · exact congrArg (F.app d') (Prod.ext (Prod.ext
                (SSet.stdSimplex.ext _ _ fun l => h₁ (φ.unop.toOrderHom l)) rfl) rfl)
            · exact congrArg (F'.app d') (Prod.ext (Prod.ext
                (SSet.stdSimplex.ext _ _ fun l => (hp' l).symm) rfl) rfl)
          · rw [if_neg hp']
            exact NatTrans.naturality_apply F' φ _ }
  have hτ : ∀ (g : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (i : Fin 2),
      (∀ d x, F.app d (x, endSimplex d i) = (squareTopRow ▷ Δ[1] ≫ g).app d x) →
      (∀ d x, F'.app d (x, endSimplex d i) = (squareColumn 0 ▷ Δ[1] ≫ g).app d x) →
      ∀ d (x : (verticalFaces : SSet.{u}).obj d), τ.app d (x, endSimplex d i) = g.app d x.1 := by
    intro g i hF hF' d x
    change (if ∀ l, stdSimplex.asOrderHom x.1.1.2 l = 0 then _ else _) = _
    by_cases hp : ∀ l, stdSimplex.asOrderHom x.1.1.2 l = 0
    · rw [if_pos hp]
      exact (hF d (x.1.1.1, x.1.2)).trans (congrArg (g.app d) (Prod.ext (Prod.ext rfl
        (SSet.stdSimplex.ext _ _ fun l => (hp l).symm)) rfl))
    · rw [if_neg hp]
      exact (hF' d (x.1.1.2, x.1.2)).trans (congrArg (g.app d) (Prod.ext (Prod.ext
        (SSet.stdSimplex.ext _ _ fun l => ((x.2.resolve_right hp) l).symm) rfl) rfl))
  have τ₀ : ι₀ ≫ τ = verticalFaces.ι ≫ D := by
    ext d x
    exact hτ D 0 (fun d x => congrArg (fun φ => φ.app d x) F₀)
      (fun d x => congrArg (fun φ => φ.app d x) F₀') d x
  have τ₁ : ι₁ ≫ τ = verticalFaces.ι ≫ z := by
    ext d x
    exact hτ z 1 (fun d x => congrArg (fun φ => φ.app d x) F₁)
      (fun d x => congrArg (fun φ => φ.app d x) F₁') d x
  obtain ⟨G, G₀, G₁, hG⟩ := hD.exists_family τ τ₀ τ₁
  refine ⟨G, G₀, G₁, ?_, ?_⟩
  · ext d ⟨⟨a, k⟩, t⟩
    refine (congrArg (fun φ => φ.app d (⟨((squareTopRow.app d a), k), Or.inr fun _ => rfl⟩, t))
      hG).trans ?_
    exact (if_pos fun _ => rfl : (if ∀ l, stdSimplex.asOrderHom (squareTopRow.app d a).2 l = 0 then
      _ else _) = _)
  · ext d ⟨⟨b, k⟩, t⟩
    refine (congrArg (fun φ => φ.app d (⟨(((squareColumn.{u} 0).app d b), k), Or.inl fun _ => rfl⟩, t))
      hG).trans ?_
    change (if ∀ l, stdSimplex.asOrderHom b l = 0 then _ else _) = F'.app d ((b, k), t)
    by_cases hb : ∀ l, stdSimplex.asOrderHom b l = 0
    · rw [if_pos hb]
      refine Eq.trans (Eq.trans ?_ (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
        ψ.app d (k, t)) h)) ?_
      · exact congrArg (F.app d) (Prod.ext (Prod.ext rfl rfl) rfl)
      · exact congrArg (F'.app d) (Prod.ext (Prod.ext
          (SSet.stdSimplex.ext _ _ fun l => (hb l).symm) rfl) rfl)
    · rw [if_neg hb]
      rfl

/-- The components of a family of diagrams commute with the edges of its two ends, read with
other names for the vertices and edges. -/
theorem homMk_component_eq_comp {K : SSet.{u}} {G : K ⊗ Δ[1] ⟶ C} {D z : K ⟶ C}
    (G₀ : ι₀ ≫ G = D) (G₁ : ι₁ ≫ G = z) {k k' : K _⦋0⦌} (E : Edge k k') {a b a' c : C _⦋0⦌}
    {g : Edge a a'} {s : Edge a' c} {e : Edge a b} {P : Edge b c}
    (hg : g.edge = (component G G₀ G₁ k).edge) (hs : s.edge = z.app _ E.edge)
    (he : e.edge = D.app _ E.edge) (hP : P.edge = (component G G₀ G₁ k').edge) :
    HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk s.toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk P.toTruncated :=
  LocalizationExistence.comp_eq_of_edge_eq (p' := component G G₀ G₁ k) (q' := E.map z)
    (r' := E.map D) (s' := component G G₀ G₁ k') hg hs he hP (homMk_component_square G G₀ G₁ E)

end InfinityCat

end
