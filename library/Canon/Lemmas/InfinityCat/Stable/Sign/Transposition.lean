import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Stable.Sign.Cube
import Canon.Lemmas.InfinityCat.Stable.Additive.Coproduct
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# The transposition of a symmetric suspension square

In a stable quasicategory let `z` be a pushout square with the same edge to a zero object on both
sides of its span.  A family from `z` to its transpose that is constant on the span is `-1` at the
last corner (Lurie, *Higher algebra*, Lemma 1.1.2.10).

Three copies of `z` are faces at the first corner of a cube, the top face of which makes its last
corner a coproduct of two copies `u`, `v` of the last corner `W` of `z`, with a third `w`.  The
three collapses of the cube onto `z` send `(u, v, w)` to `(1, 0, 1)`, `(0, 1, θ)` and `(1, 1, 0)`,
so `w = u + θ v` and `1 + θ = 0`.

## Main results

* `InfinityCat.eq_neg_id_of_relations`: the computation.
* `InfinityCat.exists_transpositionFamily_eq_neg_id`: the family.
-/

universe u

open CategoryTheory CategoryTheory.Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite

noncomputable section

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

/-- Three maps out of a coproduct of two copies of an object that send the two injections and a
third map to `(1, 0, 1)`, `(0, 1, θ)` and `(1, 1, 0)` give `θ = -1`. -/
theorem eq_neg_id_of_relations {D : Type*} [Category D] [Preadditive D] {W V : D}
    {u v w : W ⟶ V} (hepi : ∀ f g : V ⟶ V, u ≫ f = u ≫ g → v ≫ f = v ≫ g → f = g)
    {p q r : V ⟶ W} {θ : W ⟶ W} (hup : u ≫ p = 𝟙 W) (hvp : v ≫ p = 0) (hwp : w ≫ p = 𝟙 W)
    (huq : u ≫ q = 0) (hvq : v ≫ q = 𝟙 W) (hwq : w ≫ q = θ)
    (hur : u ≫ r = 𝟙 W) (hvr : v ≫ r = 𝟙 W) (hwr : w ≫ r = 0) : θ = -𝟙 W := by
  have h : p ≫ u + q ≫ v = 𝟙 V := hepi _ _
    (by simp [← Category.assoc, hup, huq])
    (by simp [← Category.assoc, hvp, hvq])
  have hw : w = u + θ ≫ v := by
    calc w = w ≫ (p ≫ u + q ≫ v) := by rw [h, Category.comp_id]
      _ = u + θ ≫ v := by simp [← Category.assoc, hwp, hwq]
  have h0 : 𝟙 W + θ = 0 := by
    rw [← hwr, hw]
    simp [Category.assoc, hur, hvr]
  exact eq_neg_of_add_eq_zero_right h0

variable {C : SSet.{u}}

/-- The class of an edge, as a morphism of the homotopy category `hoFunctor.obj C`. -/
abbrev edgeHoClass {a b : C _⦋0⦌} (e : Edge a b) : hoObj a ⟶ hoObj b :=
  HomotopyCategory.homMk e.toTruncated

/-- The map of the cube onto the square that sends the third coordinate to the second. -/
def cubeCollapseRight : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ squareMax)

/-- The map of the cube onto the square that exchanges the first two coordinates and then sends
the third one to the second. -/
def cubeCollapseSwap : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  squareTransposition ▷ Δ[1] ≫ cubeCollapseRight

/-- The map of the cube onto the square that identifies the first two coordinates. -/
def cubeCollapseSame : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  squareMax ▷ Δ[1]

theorem squareTopRow_cubeCollapseRight :
    squareTopRow.{u} ▷ Δ[1] ≫ cubeCollapseRight = 𝟙 _ := by
  ext d ⟨a, k⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  · rfl
  · exact max_eq_right (Fin.zero_le _)

theorem squareColumn_cubeCollapseRight :
    squareColumn.{u} 0 ▷ Δ[1] ≫ cubeCollapseRight = squareMax ≫ squareColumn 0 := by
  ext d ⟨a, k⟩ <;> exact SSet.stdSimplex.ext _ _ fun l => rfl

theorem ι₀_cubeCollapseRight : ι₀ ≫ cubeCollapseRight.{u} = 𝟙 _ := by
  ext d ⟨a, b⟩ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_
  · rfl
  · exact max_eq_left (Fin.zero_le _)

theorem squareTopRow_cubeCollapseSwap :
    squareTopRow.{u} ▷ Δ[1] ≫ cubeCollapseSwap = squareMax ≫ squareColumn 0 := by
  rw [cubeCollapseSwap, ← comp_whiskerRight_assoc,
    show squareTopRow.{u} ≫ squareTransposition = squareColumn 0 by ext d a <;> rfl,
    squareColumn_cubeCollapseRight]

theorem squareColumn_cubeCollapseSwap :
    squareColumn.{u} 0 ▷ Δ[1] ≫ cubeCollapseSwap = 𝟙 _ := by
  rw [cubeCollapseSwap, ← comp_whiskerRight_assoc,
    show squareColumn.{u} 0 ≫ squareTransposition = squareTopRow by ext d a <;> rfl,
    squareTopRow_cubeCollapseRight]

theorem ι₀_cubeCollapseSwap : ι₀ ≫ cubeCollapseSwap.{u} = squareTransposition := by
  rw [cubeCollapseSwap, ι₀_comp_assoc, ι₀_cubeCollapseRight, Category.comp_id]

theorem squareTopRow_cubeCollapseSame :
    squareTopRow.{u} ▷ Δ[1] ≫ cubeCollapseSame = 𝟙 _ := by
  rw [cubeCollapseSame, ← comp_whiskerRight, squareTopRow_squareMax, id_whiskerRight]

theorem squareColumn_cubeCollapseSame :
    squareColumn.{u} 0 ▷ Δ[1] ≫ cubeCollapseSame = 𝟙 _ := by
  rw [cubeCollapseSame, ← comp_whiskerRight, squareColumn_squareMax, id_whiskerRight]

theorem ι₀_cubeCollapseSame : ι₀ ≫ cubeCollapseSame.{u} = squareMax ≫ squareTopRow := by
  ext d ⟨a, b⟩ <;> exact SSet.stdSimplex.ext _ _ fun l => rfl

/-- A family whose restrictions to the two arms of the span are constant is constant on the span. -/
theorem squareSpan_comp_eq_fst {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ e)
    {H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (h₁ : squareTopRow ▷ Δ[1] ≫ H = fst _ _ ≫ e) (h₂ : squareColumn 0 ▷ Δ[1] ≫ H = fst _ _ ≫ e) :
    squareSpan.ι ▷ Δ[1] ≫ H = fst _ _ ≫ squareSpan.ι ≫ z := by
  rw [hz]
  ext d ⟨⟨⟨a, b⟩, hab⟩, t⟩
  change H.app d ((a, b), t) = e.app d (squareMax.app d (a, b))
  rcases hab with h | h
  · refine Eq.trans ?_ ((congrArg (fun ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => ψ.app d (b, t)) h₂).trans
      (congrArg (e.app d) ?_))
    · exact congrArg (H.app d) (Prod.ext (Prod.ext
        (SSet.stdSimplex.ext _ _ fun l => h l) rfl) rfl)
    · refine SSet.stdSimplex.ext _ _ fun l => Eq.symm ?_
      exact (congrArg (fun c => max c (stdSimplex.asOrderHom b l)) (h l)).trans
        (max_eq_right (Fin.zero_le _))
  · refine Eq.trans ?_ ((congrArg (fun ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => ψ.app d (a, t)) h₁).trans
      (congrArg (e.app d) ?_))
    · exact congrArg (H.app d) (Prod.ext (Prod.ext rfl
        (SSet.stdSimplex.ext _ _ fun l => h l)) rfl)
    · refine SSet.stdSimplex.ext _ _ fun l => Eq.symm ?_
      exact (congrArg (fun c => max (stdSimplex.asOrderHom a l) c) (h l)).trans
        (max_eq_left (Fin.zero_le _))

variable [Quasicategory C]

omit [Quasicategory C] in
/-- The class of an edge with a degenerate simplex at the common endpoint is the identity. -/
theorem homMk_eq_id_of_edge_eq {a : C _⦋0⦌} (E : Edge a a) (h : E.edge = (Edge.id a).edge) :
    HomotopyCategory.homMk E.toTruncated = 𝟙 _ := by
  rw [show E = Edge.id a from Edge.ext h]
  exact HomotopyCategory.homMk_id _

/-- **The transpose of a symmetric suspension square is its negative.** -/
theorem exists_transpositionFamily_eq_neg_id [Preadditive (hoFunctor.obj C)]
    (hC : IsStableCategory C) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} {e : (Δ[1] : SSet.{u}) ⟶ C}
    (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ squareMax ≫ e)
    (hz₀₁ : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ∃ (B : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (B₀ : ι₀ ≫ B = z)
      (B₁ : ι₁ ≫ B = squareTransposition ≫ z) (θ : Edge (z.app _ (unitSquareVertex 1 1))
        (z.app _ (unitSquareVertex 1 1))),
      squareSpan.ι ▷ Δ[1] ≫ B = fst _ _ ≫ squareSpan.ι ≫ z ∧
        θ.edge = (component B B₀ B₁ (unitSquareVertex 1 1)).edge ∧
        edgeHoClass θ =
          -𝟙 (hoObj (z.app _ (unitSquareVertex 1 1))) := by
  obtain ⟨hzr, hzc⟩ := squareTopRow_comp_of_symmetric hz
  have hz₁₀ : IsZeroVertex C (z.app _ (unitSquareVertex 1 0)) := by
    have e₁ : z.app _ (unitSquareVertex 1 0) = z.app _ (unitSquareVertex 0 1) := by
      have a := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 1)) (hzr.trans hzc.symm)
      refine Eq.trans (congrArg (z.app _) ?_) (a.trans (congrArg (z.app _) ?_))
      · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
      · exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl
    exact e₁.symm ▸ hz₀₁
  -- the top face and the cube
  obtain ⟨T, hT, hTpo⟩ := exists_pushoutSquare_of_stable hC
    (squareSpan.ι ≫ squareMax ≫ squareBottomRow ≫ z)
  obtain ⟨D, D₀, D₁, Dr, Dc⟩ := exists_symmetricCube hz hT hpo
  have hD := isInitialExtension_verticalFaces D₀ D₁ hpo hTpo
  obtain ⟨hTr, hTc⟩ := squareTopRow_comp_of_symmetric hT
  have hT₁₀ : T.app _ (unitSquareVertex 1 0) = z.app _ (unitSquareVertex 1 1) := by
    refine Eq.trans (congrArg (T.app _) ?_) ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 1)) hTr).trans (congrArg (z.app _) ?_))
    · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hT₀₁ : T.app _ (unitSquareVertex 0 1) = z.app _ (unitSquareVertex 1 1) := by
    refine Eq.trans (congrArg (T.app _) ?_) ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 1)) hTc).trans (congrArg (z.app _) ?_))
    · exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl
    · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hT₀₀ : IsZeroVertex C (T.app _ (unitSquareVertex 0 0)) := by
    refine cast (congrArg (IsZeroVertex C) (Eq.symm ?_)) hz₀₁
    refine Eq.trans (congrArg (T.app _) ?_) ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hTr).trans (congrArg (z.app _) ?_))
    · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
    · exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  let W : hoFunctor.obj C := hoObj (z.app _ (unitSquareVertex 1 1))
  let V : hoFunctor.obj C := hoObj (T.app _ (unitSquareVertex 1 1))
  let u : Edge (z.app _ (unitSquareVertex 1 1)) (T.app _ (unitSquareVertex 1 1)) :=
    ((unitSquareEdge 1 0 1 1).map T).ofEq hT₁₀ rfl
  let v : Edge (z.app _ (unitSquareVertex 1 1)) (T.app _ (unitSquareVertex 1 1)) :=
    ((unitSquareEdge 0 1 1 1).map T).ofEq hT₀₁ rfl
  let w := component D D₀ D₁ (unitSquareVertex 1 1)
  -- the constant and the collapsing family on a face
  obtain ⟨κ, κ₀, κ₁, hκ⟩ := ((isPushoutSquare_iff_isInitialExtension z).1 hpo).exists_family
    (z' := squareMax ≫ e) (fst _ _ ≫ squareSpan.ι ≫ z) (ι₀_fst_assoc _ _)
    ((ι₁_fst_assoc _ _).trans hz)
  have harms : ∀ F : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
      squareSpan.ι ▷ Δ[1] ≫ F = fst _ _ ≫ squareSpan.ι ≫ z →
      squareTopRow ▷ Δ[1] ≫ F = fst _ _ ≫ e ∧ squareColumn 0 ▷ Δ[1] ≫ F = fst _ _ ≫ e := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [← spanTopRow_ι, comp_whiskerRight_assoc, hF, whiskerRight_fst_assoc,
        ← Category.assoc spanTopRow, spanTopRow_ι, hzr]
    · rw [← spanColumn_ι, comp_whiskerRight_assoc, hF, whiskerRight_fst_assoc,
        ← Category.assoc spanColumn, spanColumn_ι, hzc]
  have hconst : squareSpan.ι ▷ Δ[1] ≫ fst _ Δ[1] ≫ z = fst _ _ ≫ squareSpan.ι ≫ z :=
    whiskerRight_fst_assoc _ _ _
  -- a family out of the cube for each collapse
  have family : ∀ (π : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1])
      (F F' : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C),
      ι₀ ≫ F = z → ι₁ ≫ F = squareTopRow ▷ Δ[1] ≫ π ≫ z →
      squareSpan.ι ▷ Δ[1] ≫ F = fst _ _ ≫ squareSpan.ι ≫ z →
      ι₀ ≫ F' = z → ι₁ ≫ F' = squareColumn 0 ▷ Δ[1] ≫ π ≫ z →
      squareSpan.ι ▷ Δ[1] ≫ F' = fst _ _ ≫ squareSpan.ι ≫ z →
      ∃ G : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
        ι₀ ≫ G = D ∧ ι₁ ≫ G = π ≫ z ∧
        (squareTopRow ▷ Δ[1]) ▷ Δ[1] ≫ G = F ∧ (squareColumn 0 ▷ Δ[1]) ▷ Δ[1] ≫ G = F' ∧
        squareSpan.ι ▷ Δ[1] ≫ ι₀ ▷ Δ[1] ≫ G = fst _ _ ≫ squareSpan.ι ≫ z := by
    intro π F F' F₀ F₁ hF F₀' F₁' hF'
    obtain ⟨G, G₀, G₁, Gr, Gc⟩ := exists_cubeFamily hD F F' (F₀.trans Dr.symm) F₁
      (F₀'.trans Dc.symm) F₁' ((harms F hF).2.trans (harms F' hF').2.symm)
    refine ⟨G, G₀, G₁, Gr, Gc, squareSpan_comp_eq_fst hz ?_ ?_⟩
    · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, Gr,
        ← (harms F hF).1]
      congr 1
    · rw [← comp_whiskerRight_assoc, ← ι₀_comp, comp_whiskerRight_assoc, Gc,
        ← (harms F' hF').1]
      congr 1
  -- the edges of the cube into its last corner
  let top : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
    (ι₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _).app _ (unitSquareVertex 1 1)
  let vert : (Δ[1] : SSet.{u}) ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (SSet.const (unitSquareVertex 1 1)) (𝟙 _)
  have hvert : vert.app _ (stdSimplex.obj₀Equiv.symm 1) = top :=
    Prod.ext rfl rfl
  let Eu := (unitSquareEdge.{u} 1 0 1 1).map (ι₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _ ⊗ Δ[1])
  let Ev := (unitSquareEdge.{u} 0 1 1 1).map (ι₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _ ⊗ Δ[1])
  let Ew := (edgeOfHom vert).ofEq rfl hvert
  have hu : u.edge = D.app _ Eu.edge :=
    (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
      (unitSquareEdge 1 0 1 1).edge) D₁).symm
  have hv : v.edge = D.app _ Ev.edge :=
    (congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app (op ⦋1⦌)
      (unitSquareEdge 0 1 1 1).edge) D₁).symm
  have hw : w.edge = D.app _ Ew.edge := SSet.yonedaEquiv_comp vert D
  have hDtop : D.app _ top = T.app _ (unitSquareVertex 1 1) :=
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app _ (unitSquareVertex 1 1)) D₁
  -- at a vertex that collapses to the last corner
  have stay : ∀ {π : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      {G : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (G₀ : ι₀ ≫ G = D)
      (G₁ : ι₁ ≫ G = π ≫ z) (P : Edge (T.app _ (unitSquareVertex 1 1))
        (z.app _ (unitSquareVertex 1 1))), P.edge = (component G G₀ G₁ top).edge →
      ∀ {k} (E : Edge k top)
        (x : Edge (z.app _ (unitSquareVertex 1 1)) (T.app _ (unitSquareVertex 1 1))),
        x.edge = D.app _ E.edge →
      π.app _ E.edge = (Edge.id (unitSquareVertex 1 1)).edge →
      ∀ g : Edge (z.app _ (unitSquareVertex 1 1)) (z.app _ (unitSquareVertex 1 1)),
      g.edge = (component G G₀ G₁ k).edge →
      edgeHoClass x ≫ edgeHoClass P =
        edgeHoClass g := by
    intro π G G₀ G₁ P hP k E x hx hπ g hg
    have h := homMk_component_eq_comp G₀ G₁ E (g := g) (e := x) (P := P)
      (s := Edge.id (z.app _ (unitSquareVertex 1 1))) hg
      (((congrArg (z.app _) hπ).trans (SSet.σ_naturality_apply z 0 _)).symm) hx hP
    exact h.symm.trans ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))
  -- at a vertex that collapses to a zero object
  have vanish : ∀ {π : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]}
      {G : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (G₀ : ι₀ ≫ G = D)
      (G₁ : ι₁ ≫ G = π ≫ z) (P : Edge (T.app _ (unitSquareVertex 1 1))
        (z.app _ (unitSquareVertex 1 1))), P.edge = (component G G₀ G₁ top).edge →
      ∀ {k} (E : Edge k top)
        (x : Edge (z.app _ (unitSquareVertex 1 1)) (T.app _ (unitSquareVertex 1 1))),
        x.edge = D.app _ E.edge →
      π.app _ top = unitSquareVertex 1 1 →
      IsZeroVertex C (z.app _ (π.app _ k)) →
      edgeHoClass x ≫ edgeHoClass P =
        0 := by
    intro π G G₀ G₁ P hP k E x hx hπ hk
    have hDk : D.app _ k = z.app _ (unitSquareVertex 1 1) :=
      (E.map D).src_eq.symm.trans ((congrArg (C.δ 1) hx.symm).trans x.src_eq)
    have h := homMk_component_eq_comp G₀ G₁ E (e := x) (P := P)
      (g := (component G G₀ G₁ k).ofEq hDk rfl)
      (s := (E.map (π ≫ z)).ofEq rfl (congrArg (z.app _) hπ)) rfl rfl hx hP
    refine h.symm.trans ?_
    have hzero : edgeHoClass ((component G G₀ G₁ k).ofEq hDk rfl) = 0 :=
      (isZero_hoObj_of_isZeroVertex hk).eq_of_tgt _ _
    exact (congrArg (· ≫ edgeHoClass ((E.map (π ≫ z)).ofEq rfl (congrArg (z.app _) hπ))) hzero).trans
      zero_comp
  -- the edges onto the last corner
  have hzid : ∀ (f : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C), f = fst _ Δ[1] ≫ z →
      SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex 1 1)) (𝟙 _) ≫ f) =
        (Edge.id (z.app _ (unitSquareVertex 1 1))).edge := fun f hf =>
    hf ▸ component_fst_comp z _
  obtain ⟨Gp, Gp₀, Gp₁, Gpr, Gpc, Gpb⟩ := family cubeCollapseRight (fst _ _ ≫ z) κ
    (ι₀_fst_assoc _ _)
    (by rw [reassoc_of% squareTopRow_cubeCollapseRight, ι₁_fst_assoc]) hconst κ₀
    (by rw [κ₁, reassoc_of% squareColumn_cubeCollapseRight, hzc]) hκ
  obtain ⟨Gq, Gq₀, Gq₁, Gqr, Gqc, Gqb⟩ := family cubeCollapseSwap κ (fst _ _ ≫ z) κ₀
    (by rw [κ₁, reassoc_of% squareTopRow_cubeCollapseSwap, hzc]) hκ
    (ι₀_fst_assoc _ _)
    (by rw [reassoc_of% squareColumn_cubeCollapseSwap, ι₁_fst_assoc]) hconst
  obtain ⟨Gr, Gr₀, Gr₁, Grr, Grc, Grb⟩ := family cubeCollapseSame (fst _ _ ≫ z) (fst _ _ ≫ z)
    (ι₀_fst_assoc _ _)
    (by rw [reassoc_of% squareTopRow_cubeCollapseSame, ι₁_fst_assoc]) hconst (ι₀_fst_assoc _ _)
    (by rw [reassoc_of% squareColumn_cubeCollapseSame, ι₁_fst_assoc]) hconst
  have hk₁ : ∀ (π : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1]),
      π.app _ top = unitSquareVertex 1 1 →
      (π ≫ z).app _ top = z.app _ (unitSquareVertex 1 1) := fun π h => congrArg (z.app _) h
  have hp : cubeCollapseRight.{u}.app _ top = unitSquareVertex 1 1 :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hq : cubeCollapseSwap.{u}.app _ top = unitSquareVertex 1 1 :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hr : cubeCollapseSame.{u}.app _ top = unitSquareVertex 1 1 :=
    Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)
  let P := (component Gp Gp₀ Gp₁ top).ofEq hDtop (hk₁ _ hp)
  let Q := (component Gq Gq₀ Gq₁ top).ofEq hDtop (hk₁ _ hq)
  let R := (component Gr Gr₀ Gr₁ top).ofEq hDtop (hk₁ _ hr)
  let i₁ : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
    (ι₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _).app _ (unitSquareVertex 1 0)
  let i₂ : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
    (ι₁ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _).app _ (unitSquareVertex 0 1)
  have hi₁ : (squareTopRow.{u} ▷ (Δ[1] : SSet.{u})).app _ (unitSquareVertex 1 1) = i₁ :=
    Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hi₂ : (squareColumn.{u} 0 ▷ (Δ[1] : SSet.{u})).app _ (unitSquareVertex 1 1) = i₂ :=
    Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have const₁ : ∀ {π} {G : (((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (G₀ : ι₀ ≫ G = D)
      (G₁ : ι₁ ≫ G = π ≫ z) (j : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1])
      {k}, j.app _ (unitSquareVertex 1 1) = k → j ▷ Δ[1] ≫ G = fst _ _ ≫ z →
      (Edge.id (z.app _ (unitSquareVertex 1 1))).edge = (component G G₀ G₁ k).edge := by
    intro π G G₀ G₁ j k hk hG
    subst hk
    exact ((component_whiskerRight_edge j G (a := j ≫ D) (b := j ≫ π ≫ z)
      (by rw [ι₀_comp_assoc, G₀]) (by rw [ι₁_comp_assoc, G₁]) G₀ G₁ _).symm.trans
      (hzid _ hG)).symm
  have hid : edgeHoClass (Edge.id (z.app _ (unitSquareVertex 1 1))) = 𝟙 W := HomotopyCategory.homMk_id _
  -- the three relations at `u` and `v`
  have hup := (stay Gp₀ Gp₁ P rfl Eu u hu (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) _
      (const₁ Gp₀ Gp₁ _ hi₁ Gpr)).trans hid
  have hvp := vanish Gp₀ Gp₁ P rfl Ev v hv hp (by
    refine cast (congrArg (fun x => IsZeroVertex C (z.app _ x)) (Eq.symm ?_)) hz₀₁
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have huq := vanish Gq₀ Gq₁ Q rfl Eu u hu hq (by
    refine cast (congrArg (fun x => IsZeroVertex C (z.app _ x)) (Eq.symm ?_)) hz₀₁
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hvq := (stay Gq₀ Gq₁ Q rfl Ev v hv (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) _
      (const₁ Gq₀ Gq₁ _ hi₂ Gqc)).trans hid
  have hur := (stay Gr₀ Gr₁ R rfl Eu u hu (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) _
      (const₁ Gr₀ Gr₁ _ hi₁ Grr)).trans hid
  have hvr := (stay Gr₀ Gr₁ R rfl Ev v hv (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) _
      (const₁ Gr₀ Gr₁ _ hi₂ Grc)).trans hid
  -- the relations at `w`
  have hb : ι₀.app _ (unitSquareVertex.{u} 1 1) = vert.app _ (stdSimplex.obj₀Equiv.symm 0) :=
    Prod.ext rfl rfl
  have hwr := vanish Gr₀ Gr₁ R rfl Ew w hw hr (by
    refine cast (congrArg (fun x => IsZeroVertex C (z.app _ x)) (Eq.symm ?_)) hz₁₀
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have Bp₀ : ι₀ ≫ ι₀ ▷ Δ[1] ≫ Gp = z := by rw [ι₀_comp_assoc, Gp₀, D₀]
  have Bp₁ : ι₁ ≫ ι₀ ▷ Δ[1] ≫ Gp = z := by
    rw [ι₁_comp_assoc, Gp₁, reassoc_of% ι₀_cubeCollapseRight]
  have hBp := homMk_component_eq_of_cls_eq
    (((isPushoutSquare_iff_isInitialExtension z).1 hpo).cls_eq Bp₀ Bp₁ (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (by simp only [Gpb, hconst])) (unitSquareVertex 1 1)
  have hwp := (stay Gp₀ Gp₁ P rfl Ew w hw (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      (component (ι₀ ▷ Δ[1] ≫ Gp) Bp₀ Bp₁ (unitSquareVertex 1 1))
      ((component_whiskerRight_edge ι₀ Gp Bp₀ Bp₁ Gp₀ Gp₁ _).trans (by rw [hb]))).trans
    (hBp.trans (homMk_eq_id_of_edge_eq _ (hzid _ rfl)))
  let B := ι₀ ▷ Δ[1] ≫ Gq
  have B₀ : ι₀ ≫ B = z := by rw [ι₀_comp_assoc, Gq₀, D₀]
  have B₁ : ι₁ ≫ B = squareTransposition ≫ z := by
    rw [ι₁_comp_assoc, Gq₁, reassoc_of% ι₀_cubeCollapseSwap]
  let θ : Edge (z.app _ (unitSquareVertex 1 1)) (z.app _ (unitSquareVertex 1 1)) :=
    (component B B₀ B₁ (unitSquareVertex 1 1)).ofEq rfl
      (congrArg (z.app _) (Prod.ext rfl rfl))
  have hwq := stay Gq₀ Gq₁ Q rfl Ew w hw (Prod.ext
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
    (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)) θ
      ((component_whiskerRight_edge ι₀ Gq B₀ B₁ Gq₀ Gq₁ _).trans (by rw [hb]))
  refine ⟨B, B₀, B₁, θ, Gqb, rfl, eq_neg_id_of_relations (V := V) (fun f g h₁ h₂ => ?_)
    hup hvp hwp huq hvq hwq hur hvr hwr⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨hT⟩ := nonempty_isColimit_binaryCofan _ hT₀₀ hTpo
  refine BinaryCofan.IsColimit.hom_ext hT ?_ ?_
  · exact LocalizationExistence.comp_eq_of_edge_eq (p' := u) (q' := a) (r' := u) (s' := b)
      rfl rfl rfl rfl h₁
  · exact LocalizationExistence.comp_eq_of_edge_eq (p' := v) (q' := a) (r' := v) (s' := b)
      rfl rfl rfl rfl h₂

end InfinityCat

end
