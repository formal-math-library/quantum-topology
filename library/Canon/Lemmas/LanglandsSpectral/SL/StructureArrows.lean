import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Arrows from a coCartesian section to a section

Let `p : E ⟶ D` be an inner fibration with a section `s`, let `v : K ⟶ D` be a left fibration and
`B` a coCartesian section of `p` over `v`.  A structure map of `z : P ⟶ K` is a map over `K` from
`P` to the arrows `B k ⟶ s (v k)`.  If under each point `y` of `K` the points of `P` have an
initial one at which the composite `B y ⟶ B k ⟶ s (v k)` is initial among the arrows from `B y`
to values of `s`, composition with the structure map is an equivalence on all spaces of maps
over `K`.  With `p` the algebra of scalars of algebras in modules, `s` the algebras over
themselves and `z` an affine morphism, maps over the base are then the maps of algebras out of
the pushforward of the structure sheaf.

The initial arrow is found by lifting: a boundary at the point is filled after composing, and the
square is completed from its coCartesian side.

## Main definitions and results

* `LanglandsSpectral.StructureArrows.HasInitialComposites`: the condition at a point.
* `LanglandsSpectral.StructureArrows.hasInitialComposites_of_isUniversalArrow`: universal arrows
  satisfy it.
* `LanglandsSpectral.StructureArrows.isStronglyInitial`: it gives an initial point.
* `LanglandsSpectral.StructureArrows.isWeakEquivalence_postcomp`: the equivalence.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace LanglandsSpectral.StructureArrows

/-! ### The square read as a triangle -/

theorem endIncl_zero_squareCone :
    endIncl 0 (Δ[1] : SSet.{u}) ≫ squareCone = stdSimplex.δ 1 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((if (stdSimplex.objEquiv x).toOrderHom i = 0 then ((0 : Fin 2)).castSucc
    else Fin.last 2 : Fin 3) : ℕ) =
      ((Fin.succAbove (1 : Fin 3) ((stdSimplex.objEquiv x).toOrderHom i) : Fin 3) : ℕ)
  generalize (stdSimplex.objEquiv x).toOrderHom i = a
  fin_cases a <;> rfl

theorem endIncl_one_squareCone :
    endIncl 1 (Δ[1] : SSet.{u}) ≫ squareCone = stdSimplex.δ 0 := by
  ext m x
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ m => ?_
  ext i
  change ((if (stdSimplex.objEquiv x).toOrderHom i = 0 then ((1 : Fin 2)).castSucc
    else Fin.last 2 : Fin 3) : ℕ) =
      ((Fin.succAbove (0 : Fin 3) ((stdSimplex.objEquiv x).toOrderHom i) : Fin 3) : ℕ)
  generalize (stdSimplex.objEquiv x).toOrderHom i = a
  fin_cases a <;> rfl

/-- A square on `X` read as a triangle: its side over the second end is constant at the last
vertex. -/
abbrev toTriangle (X : SSet.{u}) : Δ[1] ⊗ (Δ[1] ⊗ X) ⟶ X ⊗ Δ[2] :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ squareCone)

variable (X : SSet.{u})

theorem whiskerLeft_endIncl_zero_toTriangle :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 X ≫ toTriangle X =
      (β_ _ _).hom ≫ X ◁ stdSimplex.δ 2 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  have h : (ι₀ : (Δ[1] : SSet.{u}) ⟶ _) ≫ squareCone = stdSimplex.δ 2 := ι₀_squareCone
  simp [← h]
  rfl

theorem whiskerLeft_endIncl_one_toTriangle :
    (Δ[1] : SSet.{u}) ◁ endIncl 1 X ≫ toTriangle X =
      snd _ _ ≫ ι₁ ≫ X ◁ stdSimplex.δ 0 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨m⟩⟩ x i
  rfl

theorem endIncl_zero_toTriangle :
    endIncl 0 (Δ[1] ⊗ X) ≫ toTriangle X = (β_ _ _).hom ≫ X ◁ stdSimplex.δ 1 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp [← endIncl_zero_squareCone]
  rfl

theorem endIncl_one_toTriangle :
    endIncl 1 (Δ[1] ⊗ X) ≫ toTriangle X = (β_ _ _).hom ≫ X ◁ stdSimplex.δ 0 := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  simp [← endIncl_one_squareCone]
  rfl

variable {X}

theorem whiskerLeft_toTriangle {X' : SSet.{u}} (j : X' ⟶ X) :
    (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ j) ≫ toTriangle X = toTriangle X' ≫ j ▷ Δ[2] := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨m⟩⟩ x i
  rfl

variable (X)

theorem δ_two_σ_one : X ◁ stdSimplex.δ (2 : Fin 3) ≫ X ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact (congrArg (X ◁ ·) (CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (1 : Fin 2)))).trans
    (MonoidalCategory.whiskerLeft_id _ _)

theorem δ_one_σ_one : X ◁ stdSimplex.δ (1 : Fin 3) ≫ X ◁ stdSimplex.σ (1 : Fin 2) = 𝟙 _ := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  exact (congrArg (X ◁ ·) (CosimplicialObject.δ_comp_σ_self stdSimplex (i := (1 : Fin 2)))).trans
    (MonoidalCategory.whiskerLeft_id _ _)

theorem δ_zero_σ_one :
    X ◁ stdSimplex.δ (0 : Fin 3) ≫ X ◁ stdSimplex.σ (1 : Fin 2) = fst _ _ ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨m⟩⟩ x i
  change ((Fin.predAbove (1 : Fin 2) (Fin.succAbove (0 : Fin 3) (x.2 i)) : Fin 2) : ℕ) = 1
  generalize x.2 i = a
  fin_cases a <;> rfl

theorem ι₀_δ_one : ι₀ ≫ X ◁ stdSimplex.δ (1 : Fin 3) = ι₀ ≫ X ◁ stdSimplex.δ (2 : Fin 3) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨m⟩⟩ x i
  rfl

theorem ι₁_δ_one : ι₁ ≫ X ◁ stdSimplex.δ (1 : Fin 3) = ι₁ ≫ X ◁ stdSimplex.δ (0 : Fin 3) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext ⟨⟨m⟩⟩ x i
  rfl

/-! ### The arrows under a point -/

/-- A homotopy of points between two vertices is an edge. -/
theorem exists_edge_of_homotopy {X : SSet.{u}} {a b : X _⦋0⦌}
    (F : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ F = SSet.const a) (h₁ : ι₁ ≫ F = SSet.const b) :
    ∃ e : Edge a b, snd _ _ ≫ SSet.yonedaEquiv.symm e.edge = F := by
  let r : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hr : snd (Δ[0] : SSet.{u}) Δ[1] ≫ r = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [r])
  have hend : ∀ (i : Fin 2) (j : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]),
      j ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm i) →
      (r ≫ F).app _ (stdSimplex.obj₀Equiv.symm i) = SSet.yonedaEquiv (j ≫ F) := fun i j hj => by
    have e : j = SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ r := by
      rw [← hj, Category.assoc, hr, Category.comp_id]
    rw [e, Category.assoc, const_comp, yonedaEquiv_const]
  refine ⟨⟨SSet.yonedaEquiv (r ≫ F), ?_, ?_⟩, ?_⟩
  · change X.δ 1 _ = a
    rw [δ_one_yonedaEquiv, hend 0 ι₀ (ι₀_snd _), h₀, yonedaEquiv_const]
  · change X.δ 0 _ = b
    rw [δ_zero_yonedaEquiv, hend 1 ι₁ (ι₁_snd _), h₁, yonedaEquiv_const]
  · show snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (r ≫ F)) = F
    rw [Equiv.symm_apply_apply, reassoc_of% hr]

variable {E D K : SSet.{u}} (p : E ⟶ D) (s : D ⟶ E) (v : K ⟶ D) (B : K ⟶ E) (y : K _⦋0⦌)

/-- The arrows out of values of `B` at the points under `y`. -/
abbrev arrowsUnder : SSet.{u} :=
  pullback (sectionArrows.proj p B (v ≫ s)) (underObjects.base (𝟙 K) y)

variable {p s v B y} {T : SSet.{u}}

/-- The images under `B` of the arrows from `y`. -/
abbrev first (c : T ⟶ arrowsUnder p s v B y) : T ⊗ Δ[1] ⟶ E :=
  underObjects.homotopy (c ≫ pullback.snd _ _) ≫ B

/-- The arrows out of the values of `B`. -/
abbrev second (c : T ⟶ arrowsUnder p s v B y) : T ⊗ Δ[1] ⟶ E :=
  (β_ T Δ[1]).hom ≫ sectionArrows.arrow (c ≫ pullback.fst _ _)

/-- A composite of the two, over the degenerate triangle of scalars. -/
structure IsComposite (c : T ⟶ arrowsUnder p s v B y) (π : T ⊗ Δ[2] ⟶ E) : Prop where
  /-- The first side. -/
  d₂ : T ◁ stdSimplex.δ 2 ≫ π = first c
  /-- The second side. -/
  d₀ : T ◁ stdSimplex.δ 0 ≫ π = second c
  /-- The scalars. -/
  comp : π ≫ p = T ◁ stdSimplex.σ 1 ≫ underObjects.homotopy (c ≫ pullback.snd _ _) ≫ v

/-- Every composite at a point is initial among the arrows from `B y` to values of `s`. -/
def HasInitialComposites (c : (Δ[0] : SSet.{u}) ⟶ arrowsUnder p s v B y) : Prop :=
  ∀ π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E, IsComposite c π → ∀ (g : (Δ[0] : SSet.{u}) ⟶ D)
    (h₀ : ι₀ ≫ (Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π = SSet.const (B.app _ y))
    (h₁ : ι₁ ≫ (Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π = g ≫ s),
    IsStronglyInitial (SSet.yonedaEquiv
      (underObjects.mk (G := s) g ((Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π) h₀ h₁))

/-- A composite restricts. -/
theorem IsComposite.restrict {T' : SSet.{u}} (i : T' ⟶ T) {c : T ⟶ arrowsUnder p s v B y}
    {π : T ⊗ Δ[2] ⟶ E} (h : IsComposite c π) : IsComposite (i ≫ c) (i ▷ _ ≫ π) where
  d₂ := by
    rw [whisker_exchange_assoc, h.d₂, first, first, Category.assoc i c,
      underObjects.homotopy_comp i, Category.assoc]
  d₀ := by
    rw [whisker_exchange_assoc, h.d₀, second, second, Category.assoc i c,
      sectionArrows.arrow_comp i, BraidedCategory.braiding_naturality_left_assoc]
  comp := by
    rw [Category.assoc, h.comp, ← whisker_exchange_assoc, Category.assoc i c,
      underObjects.homotopy_comp i, Category.assoc]

/-- The arrows of a family are taken at its points. -/
@[reassoc]
theorem fst_proj (c : T ⟶ arrowsUnder p s v B y) :
    c ≫ pullback.fst _ _ ≫ sectionArrows.proj p B (v ≫ s) =
      c ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y := by
  rw [pullback.condition]

/-- The end of the arrows from `y` is the point. -/
theorem ι₁_homotopy_snd (c : T ⟶ arrowsUnder p s v B y) :
    ι₁ ≫ underObjects.homotopy (c ≫ pullback.snd _ _) =
      c ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y := by
  rw [(underObjects.homotopy_ends _).2, Category.comp_id, Category.assoc]

/-- Composites exist; they run from `B y` to the value of `s` at the scalars of the point. -/
theorem exists_isComposite [InnerFibration p] (hB : B ≫ p = v)
    (c : T ⟶ arrowsUnder p s v B y) :
    ∃ π, IsComposite c π ∧
      ι₀ ≫ T ◁ stdSimplex.δ (1 : Fin 3) ≫ π = SSet.const (B.app _ y) ∧
      ι₁ ≫ T ◁ stdSimplex.δ (1 : Fin 3) ≫ π =
        ((c ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y) ≫ v) ≫ s := by
  have e₀ : ι₀ ≫ (β_ T Δ[1]).hom = endIncl 0 T := rfl
  have e₁ : ι₁ ≫ (β_ T Δ[1]).hom = endIncl 1 T := rfl
  obtain ⟨π, h₂, h₀, hπ⟩ := exists_prism_over (q := p) (first c) (second c)
    (by
      rw [first, second, reassoc_of% ι₁_homotopy_snd c, reassoc_of% e₀,
        sectionArrows.endIncl_zero_arrow, Category.assoc, fst_proj_assoc])
    (T ◁ stdSimplex.σ 1 ≫ underObjects.homotopy (c ≫ pullback.snd _ _) ≫ v)
    (by rw [reassoc_of% δ_two_σ_one T, first, Category.assoc, hB])
    (by
      rw [reassoc_of% δ_zero_σ_one T, reassoc_of% ι₁_homotopy_snd c, second, Category.assoc,
        sectionArrows.arrow_comp_proj, CartesianMonoidalCategory.braiding_hom_snd_assoc,
        Category.assoc, fst_proj_assoc, hB])
  refine ⟨π, ⟨h₂, h₀, hπ⟩, ?_, ?_⟩
  · rw [reassoc_of% ι₀_δ_one T, h₂, first, reassoc_of% (underObjects.homotopy_ends _).1,
      const_comp]
  · rw [reassoc_of% ι₁_δ_one T, h₀, second, reassoc_of% e₁, sectionArrows.endIncl_one_arrow,
      Category.assoc, fst_proj_assoc]
    simp only [Category.assoc]

/-- A composite read as a square: its side over the arrows from `y`, the constant side, and the
composite side. -/
theorem IsComposite.endIncl_toTriangle {c : T ⟶ arrowsUnder p s v B y} {π : T ⊗ Δ[2] ⟶ E}
    (h : IsComposite c π) :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 T ≫ toTriangle T ≫ π = (β_ _ _).hom ≫ first c ∧
      (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ toTriangle T ≫ π =
        snd _ _ ≫ (c ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y) ≫ v ≫ s ∧
      endIncl 1 (Δ[1] ⊗ T) ≫ toTriangle T ≫ π =
        sectionArrows.arrow (c ≫ pullback.fst _ _) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reassoc_of% whiskerLeft_endIncl_zero_toTriangle T, h.d₂]
  · have e₁ : ι₁ ≫ (β_ T Δ[1]).hom = endIncl 1 T := rfl
    rw [reassoc_of% whiskerLeft_endIncl_one_toTriangle T, h.d₀, second, reassoc_of% e₁,
      sectionArrows.endIncl_one_arrow, Category.assoc, fst_proj_assoc]
    simp only [Category.assoc]
  · rw [reassoc_of% endIncl_one_toTriangle T, h.d₀, second, SymmetricCategory.symmetry_assoc]

/-- The ends of the interval, swapped. -/
theorem endIncl_braiding (X : SSet.{u}) :
    endIncl 0 X ≫ (β_ Δ[1] X).hom = ι₀ ∧ endIncl 1 X ≫ (β_ Δ[1] X).hom = ι₁ :=
  ⟨rfl, rfl⟩

/-- The two orders of taking ends of a square. -/
theorem endIncl_endIncl (X : SSet.{u}) (ε : Fin 2) :
    endIncl ε X ≫ endIncl 1 (Δ[1] ⊗ X) = endIncl 1 X ≫ (Δ[1] : SSet.{u}) ◁ endIncl ε X := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp [endIncl]
  · simp [endIncl]

/-- The scalars of the square on a family of arrows from `y`, at its sides. -/
theorem squareBase_sides {L : SSet.{u}} (g : L ⊗ Δ[1] ⟶ D)
    (x : L ⟶ D) (hx : ι₁ ≫ g = x) :
    (Δ[1] : SSet.{u}) ◁ endIncl 0 L ≫ toTriangle L ≫ L ◁ stdSimplex.σ 1 ≫ g =
        (β_ _ _).hom ≫ g ∧
      (Δ[1] : SSet.{u}) ◁ endIncl 1 L ≫ toTriangle L ≫ L ◁ stdSimplex.σ 1 ≫ g = snd _ _ ≫ x ∧
      endIncl 0 (Δ[1] ⊗ L) ≫ toTriangle L ≫ L ◁ stdSimplex.σ 1 ≫ g = (β_ _ _).hom ≫ g ∧
      endIncl 1 (Δ[1] ⊗ L) ≫ toTriangle L ≫ L ◁ stdSimplex.σ 1 ≫ g = snd _ _ ≫ x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reassoc_of% whiskerLeft_endIncl_zero_toTriangle L, reassoc_of% δ_two_σ_one L]
  · rw [reassoc_of% whiskerLeft_endIncl_one_toTriangle L, reassoc_of% δ_zero_σ_one L,
      ι₁_fst_assoc, hx]
  · rw [reassoc_of% endIncl_zero_toTriangle L, reassoc_of% δ_one_σ_one L]
  · rw [reassoc_of% endIncl_one_toTriangle L, reassoc_of% δ_zero_σ_one L,
      CartesianMonoidalCategory.braiding_hom_fst_assoc, hx]

/-- **Factorisation through `B`.**  A composite given on a part extends, as soon as the arrows
from `y` and the composite side do, since the values of `B` at arrows are coCartesian. -/
theorem exists_factor [InnerFibration p] (hs : s ≫ p = 𝟙 D) (hB : B ≫ p = v)
    (hBc : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (B.app _ e)) {L : SSet.{u}} (A : L.Subcomplex)
    (c : (A : SSet.{u}) ⟶ arrowsUnder p s v B y) {π : (A : SSet.{u}) ⊗ Δ[2] ⟶ E}
    (hπ : IsComposite c π) (b : L ⟶ underObjects (𝟙 K) y)
    (hb : A.ι ≫ b = c ≫ pullback.snd _ _) (H : L ⊗ Δ[1] ⟶ E)
    (hH : A.ι ▷ Δ[1] ≫ H = (A : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π)
    (hH₀ : ι₀ ≫ H = SSet.const (B.app _ y))
    (hH₁ : ι₁ ≫ H = ((b ≫ underObjects.base (𝟙 K) y) ≫ v) ≫ s)
    (hHp : H ≫ p = underObjects.homotopy b ≫ v) :
    ∃ c' : L ⟶ arrowsUnder p s v B y, A.ι ≫ c' = c := by
  obtain ⟨hb₀, hb₁⟩ := underObjects.homotopy_ends b
  rw [Category.comp_id] at hb₁
  let x : L ⟶ K := b ≫ underObjects.base (𝟙 K) y
  have hx : A.ι ≫ x = c ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y := by
    rw [← Category.assoc, hb, Category.assoc]
  let u : Fin 2 → (Δ[1] ⊗ L ⟶ E) :=
    ![(β_ _ _).hom ≫ underObjects.homotopy b ≫ B, snd _ _ ≫ x ≫ v ≫ s]
  let w : Δ[1] ⊗ (Δ[1] ⊗ L) ⟶ D :=
    toTriangle L ≫ L ◁ stdSimplex.σ 1 ≫ underObjects.homotopy b ≫ v
  obtain ⟨hc₀, hc₁, hc₂⟩ := hπ.endIncl_toTriangle
  have hw := squareBase_sides (underObjects.homotopy b ≫ v) (x ≫ v)
    (by rw [reassoc_of% hb₁]; simp only [x, Category.assoc])
  obtain ⟨S, hSp, hSu, hSc, -⟩ := exists_lift_square_zero_of_source (q := p) A u
    (toTriangle _ ≫ π) ((β_ _ _).hom ≫ H) w
    (fun ε => by
      match ε with
      | 0 =>
        refine hc₀.trans ?_
        change _ = _ ≫ (β_ _ _).hom ≫ _
        rw [BraidedCategory.braiding_naturality_right_assoc, first, ← hb,
          underObjects.homotopy_comp, Category.assoc]
      | 1 =>
        refine hc₁.trans ?_
        change _ = _ ≫ snd _ _ ≫ _
        rw [whiskerLeft_snd_assoc, reassoc_of% hx]
        simp only [Category.assoc])
    (fun ε => by
      match ε with
      | 0 =>
        simp only [u, Matrix.cons_val_zero]
        rw [reassoc_of% (endIncl_braiding L).1, reassoc_of% hb₀, const_comp,
          reassoc_of% (endIncl_braiding L).1, hH₀]
      | 1 =>
        simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [reassoc_of% (endIncl_braiding L).2, lift_snd_assoc, Category.id_comp, hH₁]
        simp only [x, Category.assoc])
    (by
      rw [reassoc_of% endIncl_zero_toTriangle, ← hH,
        BraidedCategory.braiding_naturality_right_assoc])
    (fun ε => by
      match ε with
      | 0 =>
        change ((β_ _ _).hom ≫ underObjects.homotopy b ≫ B) ≫ p = _
        simp only [Category.assoc, hB]
        exact (hw.1).symm
      | 1 =>
        change (snd _ _ ≫ x ≫ v ≫ s) ≫ p = _
        simp only [Category.assoc, hs, Category.comp_id]
        exact (hw.2.1).symm)
    (by
      simp only [w, Category.assoc, hπ.comp]
      rw [reassoc_of% whiskerLeft_toTriangle A.ι, ← whisker_exchange_assoc, ← hb,
        underObjects.homotopy_comp, Category.assoc])
    (by
      rw [Category.assoc, hHp]
      exact (hw.2.2.1).symm)
    (fun k => by
      change IsCoCartesianEdge p (cylinderEdge ((β_ _ _).hom ≫ underObjects.homotopy b ≫ B) k)
      rw [← Category.assoc, cylinderEdge_comp]
      exact hBc _)
  obtain ⟨m, hm, hmA⟩ := sectionArrows.exists_lift (q := p) (a := B) (b := v ≫ s) x
    (endIncl 1 _ ≫ S)
    (by
      rw [reassoc_of% endIncl_endIncl L 0, hSu 0]
      simp only [u, Matrix.cons_val_zero]
      rw [reassoc_of% (endIncl_braiding L).2, reassoc_of% hb₁]
      simp only [x, Category.assoc])
    (by
      rw [reassoc_of% endIncl_endIncl L 1, hSu 1]
      simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [lift_snd_assoc, Category.id_comp])
    (by
      rw [Category.assoc, hSp, hB]
      exact hw.2.2.2)
  refine ⟨pullback.lift m b hm, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, pullback.lift_fst]
    refine sectionArrows.hom_ext ?_ ?_
    · rw [Category.assoc, hm, hx, Category.assoc, fst_proj]
    · rw [sectionArrows.arrow_comp, hmA, endIncl_naturality_assoc, hSc, hc₂]
  · rw [Category.assoc, pullback.lift_snd, hb]

/-- **A point with initial composites is an initial point of the arrows under `y`.** -/
theorem isStronglyInitial [InnerFibration p] [Quasicategory D] (hs : s ≫ p = 𝟙 D)
    (hB : B ≫ p = v) (hv : SSet.leftFibrations v)
    (hBc : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (B.app _ e)) (a : (arrowsUnder p s v B y) _⦋0⦌)
    (ha : HasInitialComposites (SSet.yonedaEquiv.symm a)) : IsStronglyInitial a := by
  intro n σ hσ
  obtain ⟨π, hπ, hπ₀, hπ₁⟩ := exists_isComposite hB σ
  let μ : (∂Δ[n + 1] : SSet.{u}) ⟶ underObjects s (B.app _ y) :=
    underObjects.mk ((σ ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y) ≫ v) _ hπ₀ hπ₁
  let i : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
    SSet.yonedaEquiv.symm (boundaryVertex n 0)
  have hi : i ≫ σ = SSet.yonedaEquiv.symm a := by rw [SSet.yonedaEquiv_symm_comp, hσ]
  have hinit : IsStronglyInitial (μ.app _ (boundaryVertex n 0)) := by
    have h := ha (i ▷ _ ≫ π) (hi ▸ hπ.restrict i)
      (i ≫ (σ ≫ pullback.snd _ _ ≫ underObjects.base (𝟙 K) y) ≫ v)
      (by rw [whisker_exchange_assoc, ι₀_comp_assoc, hπ₀, comp_const])
      (by rw [whisker_exchange_assoc, ι₁_comp_assoc, hπ₁]; simp only [Category.assoc])
    rw [show μ.app _ (boundaryVertex n 0) = SSet.yonedaEquiv (i ≫ μ) by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]]
    convert h using 2
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, underObjects.mk_base, underObjects.mk_base]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, underObjects.homotopy_mk,
        whisker_exchange_assoc]
  obtain ⟨τ, hτ⟩ := hinit n μ rfl
  obtain ⟨hτ₀, hτ₁⟩ := underObjects.homotopy_ends τ
  let τD : Δ[n + 1] ⟶ D := τ ≫ underObjects.base _ _
  have hvy : p.app _ (B.app _ y) = v.app _ y := by rw [← NatTrans.comp_app_apply, hB]
  let bD : Δ[n + 1] ⟶ underObjects (𝟙 D) (v.app _ y) :=
    underObjects.mk τD (underObjects.homotopy τ ≫ p) (by rw [reassoc_of% hτ₀, const_comp, hvy])
      (by rw [reassoc_of% hτ₁, hs]; simp only [τD, Category.comp_id])
  have hjH : ∂Δ[n + 1].ι ▷ Δ[1] ≫ underObjects.homotopy τ =
      (∂Δ[n + 1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π := by
    rw [← underObjects.homotopy_comp, hτ, underObjects.homotopy_mk]
  have hpost : ∀ {Z : SSet.{u}} (g : Z ⟶ underObjects (𝟙 K) y),
      underObjects.homotopy (g ≫ underObjects.postcomp v y) = underObjects.homotopy g ≫ v ∧
        (g ≫ underObjects.postcomp v y) ≫ underObjects.base _ _ =
          (g ≫ underObjects.base _ _) ≫ v := fun g => by
    refine ⟨?_, ?_⟩
    · simp only [underObjects.postcomp, underObjects.homotopy_comp, underObjects.homotopy_mk]
      rw [← Category.assoc, ← underObjects.homotopy_comp, Category.comp_id]
    · simp only [underObjects.postcomp, Category.assoc, underObjects.mk_base]
  have sq : CommSq (σ ≫ pullback.snd _ _) ∂Δ[n + 1].ι (underObjects.postcomp v y) bD := ⟨by
    refine underObjects.hom_ext ?_ ?_
    · rw [(hpost _).2, Category.assoc ∂Δ[n + 1].ι, underObjects.mk_base,
        ← Category.assoc ∂Δ[n + 1].ι, hτ, underObjects.mk_base]
      simp only [Category.assoc]
    · rw [(hpost _).1, underObjects.homotopy_comp ∂Δ[n + 1].ι, underObjects.homotopy_mk,
        reassoc_of% hjH, hπ.comp, reassoc_of% δ_one_σ_one]⟩
  have := underObjects.trivialFibrations_postcomp hv y ∂Δ[n + 1].ι
    (MorphismProperty.monomorphisms.infer_property _)
  have hbH : underObjects.homotopy sq.lift ≫ v = underObjects.homotopy τ ≫ p := by
    rw [← (hpost _).1, sq.fac_right, underObjects.homotopy_mk]
  have hbτ : (sq.lift ≫ underObjects.base _ _) ≫ v = τD := by
    rw [← (hpost _).2, sq.fac_right, underObjects.mk_base]
  obtain ⟨c', hc'⟩ := exists_factor hs hB hBc ∂Δ[n + 1] σ hπ sq.lift sq.fac_left
    (underObjects.homotopy τ) hjH hτ₀ (by rw [hτ₁, hbτ]) hbH.symm
  exact ⟨c', hc'⟩

/-- Composites that are universal arrows to `s` are initial. -/
theorem hasInitialComposites_of_isUniversalArrow [Quasicategory E] [Quasicategory D]
    {c : (Δ[0] : SSet.{u}) ⟶ arrowsUnder p s v B y}
    (h : ∀ π : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ E, IsComposite c π →
      ∀ (d : D _⦋0⦌) (e : Edge (B.app _ y) (s.app _ d)),
        snd _ _ ≫ SSet.yonedaEquiv.symm e.edge = (Δ[0] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 3) ≫ π →
          IsUniversalArrow s e) : HasInitialComposites c := by
  intro π hπ g h₀ h₁
  obtain ⟨d, rfl⟩ : ∃ d, g = SSet.const d := ⟨SSet.yonedaEquiv g, by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]⟩
  obtain ⟨e, he⟩ := exists_edge_of_homotopy _ h₀ (h₁.trans (const_comp _ _))
  convert underObjects.isStronglyInitial_of_isUniversalArrow (h π hπ d e he) using 1
  refine congrArg SSet.yonedaEquiv (underObjects.hom_ext ?_ ?_)
  · rw [underObjects.mk_base, underObjects.mk_base]
  · rw [underObjects.homotopy_mk, underObjects.homotopy_mk, he]

/-- **A structure map with initial composites is an equivalence on spaces of maps over the
base**: a map over `K` to `P` is the same as a family of arrows `B k ⟶ s (v k)`. -/
theorem isWeakEquivalence_postcomp [InnerFibration p] [Quasicategory D] (hs : s ≫ p = 𝟙 D)
    (hB : B ≫ p = v) (hv : SSet.leftFibrations v)
    (hBc : ∀ e : K _⦋1⦌, IsCoCartesianEdge p (B.app _ e)) {P : SSet.{u}} {z : P ⟶ K}
    (hz : SSet.leftFibrations z) (m : P ⟶ sectionArrows p B (v ≫ s))
    (hm : m ≫ sectionArrows.proj p B (v ≫ s) = z) (j : T ⟶ K)
    (h : ∀ t : T _⦋0⦌, ∃ c : (pullback z (underObjects.base (𝟙 K) (j.app _ t))) _⦋0⦌,
      IsStronglyInitial c ∧ HasInitialComposites (SSet.yonedaEquiv.symm c ≫
        pullback.map z (underObjects.base (𝟙 K) (j.app _ t)) (sectionArrows.proj p B (v ≫ s))
          (underObjects.base (𝟙 K) (j.app _ t)) m (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans hm.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))) :
    HigherCat.IsWeakEquivalence (mapOver.postcomp j m hm) := by
  have hA : SSet.leftFibrations (sectionArrows.proj p B (v ≫ s)) :=
    sectionArrows.leftFibrations_proj_of_source (by rw [hB, Category.assoc, hs, Category.comp_id])
      hBc
  refine mapOver.isWeakEquivalence_postcomp_of_fibrewise j hz hA m hm fun t => ?_
  obtain ⟨c, hc, hcomp⟩ := h t
  rw [SSet.yonedaEquiv_symm_comp] at hcomp
  let b : (Δ[0] : SSet.{u}) ⟶ underObjects (𝟙 K) (j.app _ t) :=
    underObjects.mk (SSet.const (j.app _ t)) (SSet.const (j.app _ t)) (comp_const _ _)
      ((comp_const _ _).trans (Category.comp_id _).symm)
  have h' := SSet.leftFibrations.isWeakEquivalence_fibre_of_isStronglyInitial hz hA m hm
    (underObjects.base (𝟙 K) (j.app _ t)) hc (isStronglyInitial hs hB hv hBc _ hcomp) b
  have hb : b ≫ underObjects.base (𝟙 K) (j.app _ t) = SSet.const (j.app _ t) :=
    underObjects.mk_base _ _ _ _
  have key : ∀ g : (Δ[0] : SSet.{u}) ⟶ K, g = SSet.const (j.app _ t) →
      HigherCat.IsWeakEquivalence (pullback.map z g (sectionArrows.proj p B (v ≫ s)) g m (𝟙 _)
        (𝟙 _) ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) →
      HigherCat.IsWeakEquivalence (pullback.map z (SSet.const (X := Δ[0]) (j.app _ t))
        (sectionArrows.proj p B (v ≫ s)) (SSet.const (j.app _ t)) m (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans hm.symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
    rintro _ rfl h''
    exact h''
  exact key _ hb h'

end LanglandsSpectral.StructureArrows

end
