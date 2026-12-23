import Canon.Lemmas.DerivedGeometry.Laft.FormsCorners
import Canon.Lemmas.DerivedGeometry.Laft.StageForms
import Canon.Lemmas.DerivedGeometry.Postnikov.LevelHomology
import Canon.Lemmas.DerivedGeometry.Postnikov.LocalPathFibreProduct
import Canon.Lemmas.InfinityCat.LocalAlongHomotopy
import Canon.Lemmas.LanglandsSpectral.LS.Laft.StrictDiagramClasses

/-!
# Postnikov local prestacks are convergent

A Postnikov tower of animated algebras over a field of characteristic zero comes from a diagram
`R` of semifree algebras.  The truncations of the `R a` form a diagram in two variables; its
diagonal is equivalent to `R`, as the `n`-th algebra is `n`-truncated, and to the strict tower of
the apex, as the maps from the apex are bijective up to degree `n`.  So a prestack local along
the strict towers is convergent.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 1.4.

## Main results

* `LanglandsSpectral.isConvergent_of_isPostnikovLocal`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SimplicialCategory SSet InfinityCat DerivedGeometry DerivedGeometry.animatedAlgebras
open CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

section Square

variable {D : Type (u + 1)} [Category.{u} D] {X Y : SSet.{u + 1}}

/-- In a map from a product to the nerve of a category, three invertible sides of the square of
two edges make the fourth invertible. -/
theorem isIso_square_edge (φ : X ⊗ Y ⟶ nerve D) (x : X _⦋1⦌) (y : Y _⦋1⦌)
    (ha : IsIso ((φ.app _ (X.σ 0 (X.δ 1 x), y) : ComposableArrows D 1).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))))
    (hb : IsIso ((φ.app _ (X.σ 0 (X.δ 0 x), y) : ComposableArrows D 1).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))))
    (hc : IsIso ((φ.app _ (x, Y.σ 0 (Y.δ 1 y)) : ComposableArrows D 1).map
      (homOfLE (Fin.zero_le (1 : Fin 2))))) :
    IsIso ((φ.app _ (x, Y.σ 0 (Y.δ 0 y)) : ComposableArrows D 1).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  let Q (c : (nerve D) _⦋1⦌) : Prop :=
    IsIso ((c : ComposableArrows D 1).map (homOfLE (Fin.zero_le (1 : Fin 2))))
  let P (e : (X ⊗ Y : SSet.{u + 1}) _⦋1⦌) : Prop := Q (φ.app _ e)
  have key : ∀ z : (X ⊗ Y : SSet.{u + 1}) _⦋2⦌, P ((X ⊗ Y).δ 2 z) →
      (P ((X ⊗ Y).δ 1 z) ↔ P ((X ⊗ Y).δ 0 z)) := fun z h2 => by
    have hδ : ∀ i, P ((X ⊗ Y).δ i z) ↔ Q ((nerve D).δ i (φ.app _ z)) := fun i =>
      iff_of_eq (congrArg Q (SSet.δ_naturality_apply φ i z))
    rw [hδ] at h2 ⊢
    rw [hδ]
    let c : ComposableArrows D 2 := φ.app _ z
    have h2' : IsIso (c.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) := h2
    show IsIso (c.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide))) ↔
      IsIso (c.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
    have e : c.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) =
        c.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) ≫
          c.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) := c.map_comp _ _
    rw [e]
    exact ⟨fun h => IsIso.of_isIso_comp_left (c.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide))) _,
      fun h => IsIso.comp_isIso' h2' h⟩
  have eA₂ : (X ⊗ Y).δ 2 (X.σ 1 x, Y.σ 0 y) = (x, Y.σ 0 (Y.δ 1 y)) :=
    Prod.ext (SSet.δ_comp_σ_succ_apply (1 : Fin 2) x)
      (SSet.δ_comp_σ_of_gt_apply (show (0 : Fin 1).castSucc < (1 : Fin 2) by decide) y)
  have eA₁ : (X ⊗ Y).δ 1 (X.σ 1 x, Y.σ 0 y) = (x, y) :=
    Prod.ext (SSet.δ_comp_σ_self_apply (1 : Fin 2) x)
      (SSet.δ_comp_σ_succ_apply (0 : Fin 2) y)
  have eA₀ : (X ⊗ Y).δ 0 (X.σ 1 x, Y.σ 0 y) = (X.σ 0 (X.δ 0 x), y) :=
    Prod.ext (SSet.δ_comp_σ_of_le_apply (show (0 : Fin 2) ≤ (0 : Fin 1).castSucc by decide) x)
      (SSet.δ_comp_σ_self_apply (0 : Fin 2) y)
  have eB₂ : (X ⊗ Y).δ 2 (X.σ 0 x, Y.σ 1 y) = (X.σ 0 (X.δ 1 x), y) :=
    Prod.ext (SSet.δ_comp_σ_of_gt_apply (show (0 : Fin 1).castSucc < (1 : Fin 2) by decide) x)
      (SSet.δ_comp_σ_succ_apply (1 : Fin 2) y)
  have eB₁ : (X ⊗ Y).δ 1 (X.σ 0 x, Y.σ 1 y) = (x, y) :=
    Prod.ext (SSet.δ_comp_σ_succ_apply (0 : Fin 2) x)
      (SSet.δ_comp_σ_self_apply (1 : Fin 2) y)
  have eB₀ : (X ⊗ Y).δ 0 (X.σ 0 x, Y.σ 1 y) = (x, Y.σ 0 (Y.δ 0 y)) :=
    Prod.ext (SSet.δ_comp_σ_self_apply (0 : Fin 2) x)
      (SSet.δ_comp_σ_of_le_apply (show (0 : Fin 2) ≤ (0 : Fin 1).castSucc by decide) y)
  have hA := key (X.σ 1 x, Y.σ 0 y)
  have hB := key (X.σ 0 x, Y.σ 1 y)
  rw [eA₂, eA₁, eA₀] at hA
  rw [eB₂, eB₁, eB₀] at hB
  exact (hB ha).1 ((hA hc).2 hb)

/-- In a map from a product to animated algebras, three sides of the square of two edges with
isomorphic classes make the fourth one have isomorphic classes. -/
theorem classesIso_square_edge {k : Type u} [CommRing k] (i : ℕ)
    (φ : X ⊗ Y ⟶ animatedAlgebras k) (x : X _⦋1⦌) (y : Y _⦋1⦌) {x₀ x₁ : X _⦋0⦌} {y₀ y₁ : Y _⦋0⦌}
    (hx₀ : X.δ 1 x = x₀) (hx₁ : X.δ 0 x = x₁) (hy₀ : Y.δ 1 y = y₀) (hy₁ : Y.δ 0 y = y₁)
    (ha : ClassesIso i (φ.app _ (X.σ 0 x₀, y))) (hb : ClassesIso i (φ.app _ (X.σ 0 x₁, y)))
    (hc : ClassesIso i (φ.app _ (x, Y.σ 0 y₀))) : ClassesIso i (φ.app _ (x, Y.σ 0 y₁)) := by
  subst hx₀ hx₁ hy₀ hy₁
  exact isIso_square_edge (φ ≫ classesNerve i) x y ha hb hc

/-- A map from a product to animated algebras takes a degenerate edge to one with isomorphic
classes. -/
theorem classesIso_degenerate {k : Type u} [CommRing k] (i : ℕ)
    (φ : X ⊗ Y ⟶ animatedAlgebras k) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    ClassesIso i (φ.app (op ⦋1⦌) (X.σ 0 x, Y.σ 0 y)) := by
  have := animatedAlgebras.quasicategory k
  let w : (X ⊗ Y : SSet.{u + 1}) _⦋0⦌ := (x, y)
  show ClassesIso i (φ.app (op ⦋1⦌) ((X ⊗ Y : SSet.{u + 1}).σ 0 w))
  rw [SSet.σ_naturality_apply]
  exact classesIso_of_isInvertibleEdge i (SSet.Edge.id _) (InfinityCat.isInvertibleEdge_id _)

end Square

/-- A constant map takes every edge to the degenerate one. -/
theorem const_app_edge {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋1⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋1⦌) x = Y.σ 0 y :=
  congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => Y.map θ.op y) (Subsingleton.elim _ _)

variable {k : Type u} [Field k]

/-- At the apex of the family of towers a simplex of maps is sent to itself. -/
theorem simplex_star_postnikovTowerForms {R S : (semifreeAlgebras k).Obj} {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms R.1 S.1 : SSet.{u}).obj d)
    (f : (WithInitial.star : WithInitial ℕᵒᵖ) ⟶ WithInitial.star) :
    (postnikovTowerForms k).simplex φ f = φ := by
  apply (mapsUnderFormsEquiv _ _ d).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  rw [WithInitial.starInitial.hom_ext f (𝟙 _)]
  show mapsUnderFormsEquiv _ _ d φ ≫
    (tensorFormsHom ((towerCones.obj (toStrictSemifree S)).map (𝟙 WithInitial.star))).app d = _
  rw [CategoryTheory.Functor.map_id, tensorFormsHom_id]
  exact Category.comp_id _

/-- The corner at the apex of the family of towers is the algebra itself. -/
theorem corner_star_postnikovTowerForms :
    (postnikovTowerForms k).corner WithInitial.star = toAnimated k := by
  rw [← FormsFamily.cornerMap_formsToAnimated, ← semifreeToFormsNerve_formsToAnimated]
  congr 1
  ext d S
  refine EnrichedFunctor.ext _ (fun i => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext l σ
  exact simplex_star_postnikovTowerForms _ _

variable [CharZero k]

/-- A semifree algebra whose animated algebra has no homotopy in a degree has no homology
there. -/
theorem subsingleton_homologyModule_of_homotopyGroup (R : (semifreeAlgebras k).Obj) (i : ℕ)
    (h : Subsingleton (homotopyGroup i ((toAnimated k).app _ (algebraVertex R)) (0 : Fin 1))) :
    Subsingleton (R.1.homologyModule (i : ℤ)) :=
  (homotopyGroupEquiv (algebraVertex R : (DGAlgebra k).obj (op ⦋0⦌)) (0 : Fin 1) i).toEquiv
    |>.subsingleton_congr.2 h

omit [CharZero k] in
/-- The strict towers are connective. -/
theorem towerCones_connective (R : (semifreeAlgebras k).Obj) :
    ∀ x, ∀ i < 0, ((towerCones.obj (toStrictSemifree R)).obj x).obj.deg i = ⊥ := fun x =>
  match x with
  | WithInitial.star => (toStrictSemifree R).deg_eq_bot
  | WithInitial.of j => postnikov_connective (toStrictSemifree R).deg_eq_bot j.unop

/-- The stage `n` of a strict tower has no homotopy above `n`. -/
theorem subsingleton_homotopyGroup_stage (R : (semifreeAlgebras k).Obj) {n i : ℕ} (h : n < i) :
    Subsingleton (homotopyGroup i ((strictDiagram (towerCones.obj (toStrictSemifree R))).app
      (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj (WithInitial.of (op n))))) (0 : Fin 1)) :=
  subsingleton_homotopyGroup_strictDiagram _ (towerCones_connective R) _ i
    (subsingleton_homologyModule fun _ ha =>
      eq_zero_of_lt_deg (toStrictSemifree R).deg_eq_bot (by exact_mod_cast h) ha)

/-- The map from the apex to the stage `n` is bijective on classes up to `n`, and above if the
apex has no homotopy there. -/
theorem classesIso_towerCones (R : (semifreeAlgebras k).Obj) (n i : ℕ)
    (h : n < i →
      Subsingleton (homotopyGroup i ((toAnimated k).app _ (algebraVertex R)) (0 : Fin 1))) :
    ClassesIso i ((strictDiagram (towerCones.obj (toStrictSemifree R))).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (WithInitial.homTo (op n))))) := by
  refine classesIso_strictDiagram _ (towerCones_connective R) _ i
    (bijective_homologyModuleMap_postnikovMap _ (by simp)) ?_
  rcases le_or_gt i n with hi | hi
  · exact bijective_homologyModuleMap_postnikovMap _ (by exact_mod_cast hi)
  · have := subsingleton_homologyModule_of_homotopyGroup R i (h hi)
    have : Subsingleton ((postnikov (toStrictSemifree R).deg_eq_bot n).homologyModule (i : ℤ)) :=
      subsingleton_homologyModule fun _ ha =>
        eq_zero_of_lt_deg _ (by exact_mod_cast hi) ha
    exact ⟨fun a b _ => Subsingleton.elim (α := R.1.homologyModule (i : ℤ)) a b,
      fun b => ⟨(0 : R.1.homologyModule (i : ℤ)), Subsingleton.elim
        (α := (postnikov (toStrictSemifree R).deg_eq_bot n).homologyModule (i : ℤ)) _ b⟩⟩

/-- The apex of the shape of a tower. -/
def apexVertex : (towerShape.{u}) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj WithInitial.star)

/-- The stage `n` of the shape of a tower. -/
def stageVertex (n : ℕ) : (towerShape.{u}) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (WithInitial.of (op n)))

omit [CharZero k] in
/-- The source of the `n`-th edge of a tower. -/
theorem δ_one_towerEdge (n : ℕ) : (towerShape.{u}).δ 1 (towerEdge n) = apexVertex :=
  ComposableArrows.ext₀ rfl

omit [CharZero k] in
/-- The target of the `n`-th edge of a tower. -/
theorem δ_zero_towerEdge (n : ℕ) : (towerShape.{u}).δ 0 (towerEdge n) = stageVertex n :=
  ComposableArrows.ext₀ rfl

/-- The arrows from the apex of a tower, naturally. -/
def fromApex : (Functor.const (AsSmall.{u + 1} (WithInitial ℕᵒᵖ))).obj
    (AsSmall.up.obj WithInitial.star) ⟶ 𝟭 _ where
  app a := AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj a))
  naturality _ _ _ := ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

/-- The homotopy from the apex to the identity of the shape of a tower. -/
def apexHomotopy : towerShape.{u} ⊗ Δ[1] ⟶ towerShape.{u} :=
  nerveHomotopy fromApex

omit [CharZero k] in
/-- The homotopy starts at the apex. -/
theorem ι₀_apexHomotopy : ι₀ ≫ apexHomotopy.{u} = SSet.const apexVertex := by
  rw [apexHomotopy, InfinityCat.ι₀_nerveHomotopy]
  ext d a
  rfl

omit [CharZero k] in
/-- The homotopy ends at the identity. -/
theorem ι₁_apexHomotopy : ι₁ ≫ apexHomotopy.{u} = 𝟙 _ :=
  InfinityCat.ι₁_nerveHomotopy fromApex

omit [CharZero k] in
/-- The components of the homotopy: degenerate at the apex, the edges of the tower at the
stages. -/
theorem component_apexHomotopy (a : (towerShape.{u}) _⦋0⦌) :
    (a = apexVertex ∧
      yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ apexHomotopy) = (towerShape.{u}).σ 0 a) ∨
    ∃ n, a = stageVertex n ∧
      yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ apexHomotopy) = towerEdge n := by
  obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective a
  rw [apexHomotopy, component_nerveHomotopy]
  obtain ⟨x, rfl⟩ : ∃ x : WithInitial ℕᵒᵖ, j = (AsSmall.up.{0, 0, u + 1}).obj x :=
    ⟨AsSmall.down.obj j, rfl⟩
  match x with
  | WithInitial.star =>
    refine Or.inl ⟨rfl, ?_⟩
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)
  | WithInitial.of (Opposite.op n) =>
    refine Or.inr ⟨n, rfl, ?_⟩
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _)

variable (T' : towerShape.{u} ⟶ DGAlgebra k)

/-- The truncations of the algebras of a diagram, in two variables. -/
def truncationPlane : towerShape.{u} ⊗ towerShape.{u} ⟶ animatedAlgebras k :=
  T' ▷ towerShape.{u} ≫ (postnikovTowerForms k).animatedDiagram

omit [CharZero k] in
/-- The rows are strict towers. -/
theorem row_truncationPlane {a : (towerShape.{u}) _⦋0⦌} {R : (semifreeAlgebras k).Obj}
    (hR : algebraVertex R = T'.app _ a) :
    lift (SSet.const a : towerShape.{u} ⟶ towerShape.{u}) (𝟙 _) ≫ truncationPlane T' =
      strictDiagram (towerCones.obj (toStrictSemifree R)) := by
  refine Eq.trans ?_ (FormsFamily.animatedDiagram_vertex (postnikovTowerForms k) R)
  rw [truncationPlane, lift_whiskerRight_assoc, SSet.const_comp, hR]

omit [CharZero k] in
/-- An edge of a row. -/
theorem row_truncationPlane_edge {a : (towerShape.{u}) _⦋0⦌} {R : (semifreeAlgebras k).Obj}
    (hR : algebraVertex R = T'.app _ a) (y : (towerShape.{u}) _⦋1⦌) :
    (truncationPlane T').app (op ⦋1⦌) ((towerShape.{u}).σ 0 a, y) =
      (strictDiagram (towerCones.obj (toStrictSemifree R))).app _ y := by
  rw [← row_truncationPlane T' hR, ← const_app_edge a y]
  rfl

omit [CharZero k] in
/-- A vertex of a row. -/
theorem row_truncationPlane_vertex {a : (towerShape.{u}) _⦋0⦌} {R : (semifreeAlgebras k).Obj}
    (hR : algebraVertex R = T'.app _ a) (b : (towerShape.{u}) _⦋0⦌) :
    (truncationPlane T').app (op ⦋0⦌) (a, b) =
      (strictDiagram (towerCones.obj (toStrictSemifree R))).app _ b := by
  rw [← row_truncationPlane T' hR]
  conv_lhs => rw [← InfinityCat.const_app_vertex (K := towerShape.{u}) (X := towerShape.{u}) a b]
  rfl

omit [CharZero k] in
/-- The column at the apex is the diagram. -/
theorem col_truncationPlane :
    lift (𝟙 _) (SSet.const apexVertex : towerShape.{u} ⟶ towerShape.{u}) ≫ truncationPlane T' =
      T' ≫ toAnimated k := by
  rw [← corner_star_postnikovTowerForms, FormsFamily.corner, truncationPlane, ← Category.assoc,
    ← Category.assoc]
  congr 1

omit [CharZero k] in
/-- An edge of the column at the apex. -/
theorem col_truncationPlane_edge (x : (towerShape.{u}) _⦋1⦌) :
    (truncationPlane T').app (op ⦋1⦌) (x, (towerShape.{u}).σ 0 apexVertex) =
      (T' ≫ toAnimated k).app _ x := by
  rw [← col_truncationPlane T', ← const_app_edge apexVertex x]
  rfl

omit [CharZero k] in
/-- At the apex the components of both homotopies to the diagonal are invertible. -/
theorem classesIso_truncationPlane_apex (i : ℕ) :
    ClassesIso i ((truncationPlane T').app (op ⦋1⦌)
      ((towerShape.{u}).σ 0 apexVertex, (towerShape.{u}).σ 0 apexVertex)) := by
  exact classesIso_degenerate i _ _ _

/-- At the stage `n`, if the value of the diagram is `n`-truncated, the map to its truncation is
invertible. -/
theorem classesIso_truncationPlane_row {n : ℕ} (i : ℕ)
    (htop : ∀ i, n < i → Subsingleton
      (homotopyGroup i ((T' ≫ toAnimated k).app _ (stageVertex n)) (0 : Fin 1))) :
    ClassesIso i ((truncationPlane T').app (op ⦋1⦌)
      ((towerShape.{u}).σ 0 (stageVertex n), towerEdge n)) := by
  obtain ⟨R, hR⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = T'.app _ (stageVertex n) :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  rw [row_truncationPlane_edge T' hR]
  refine classesIso_towerCones R n i fun hi => ?_
  have h := htop i hi
  rwa [NatTrans.comp_app_apply T' (toAnimated k), ← hR] at h

/-- At the stage `n`, if the diagram is bijective up to `n` from the apex, so is the map of
truncations, which are `n`-truncated. -/
theorem classesIso_truncationPlane_col {n : ℕ} (i : ℕ)
    (htop : ∀ i, n < i → Subsingleton
      (homotopyGroup i ((T' ≫ toAnimated k).app _ (stageVertex n)) (0 : Fin 1)))
    (hup : ∀ i ≤ n, ClassesIso i ((T' ≫ toAnimated k).app _ (towerEdge n))) :
    ClassesIso i ((truncationPlane T').app (op ⦋1⦌)
      (towerEdge n, (towerShape.{u}).σ 0 (stageVertex n))) := by
  obtain ⟨R, hR⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = T'.app _ apexVertex :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  obtain ⟨S, hS⟩ : ∃ S : (semifreeAlgebras k).Obj, algebraVertex S = T'.app _ (stageVertex n) :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  have hlow : ∀ i ≤ n, ClassesIso i ((truncationPlane T').app (op ⦋1⦌)
      (towerEdge n, (towerShape.{u}).σ 0 (stageVertex n))) := by
    intro i hi
    have ha : ClassesIso i ((truncationPlane T').app (op ⦋1⦌)
        ((towerShape.{u}).σ 0 apexVertex, towerEdge n)) := by
      rw [row_truncationPlane_edge T' hR]
      exact classesIso_towerCones R n i fun hni => absurd hni (by omega)
    have hc : ClassesIso i ((truncationPlane T').app (op ⦋1⦌)
        (towerEdge n, (towerShape.{u}).σ 0 apexVertex)) := by
      rw [col_truncationPlane_edge]
      exact hup i hi
    exact classesIso_square_edge i (truncationPlane T') (towerEdge n) (towerEdge n)
      (δ_one_towerEdge n) (δ_zero_towerEdge n) (δ_one_towerEdge n) (δ_zero_towerEdge n)
      ha (classesIso_truncationPlane_row T' i htop) hc
  rcases le_or_gt i n with hi | hi
  · exact hlow i hi
  · let w : (towerShape.{u} ⊗ towerShape.{u}) _⦋1⦌ :=
      (towerEdge n, (towerShape.{u}).σ 0 (stageVertex n))
    let ε : SSet.Edge ((truncationPlane T').app (op ⦋0⦌) (apexVertex, stageVertex n))
        ((truncationPlane T').app (op ⦋0⦌) (stageVertex n, stageVertex n)) :=
      SSet.Edge.mk ((truncationPlane T').app (op ⦋1⦌) w)
        ((SSet.δ_naturality_apply _ 1 w).symm.trans (congrArg ((truncationPlane T').app (op ⦋0⦌))
          (Prod.ext (δ_one_towerEdge n) (SSet.δ_comp_σ_succ_apply (S := towerShape.{u}) (0 : Fin 1)
              (stageVertex n)))))
        ((SSet.δ_naturality_apply _ 0 w).symm.trans (congrArg ((truncationPlane T').app (op ⦋0⦌))
          (Prod.ext (δ_zero_towerEdge n) (SSet.δ_comp_σ_self_apply (S := towerShape.{u}) (0 : Fin 1)
              (stageVertex n)))))
    refine classesIso_of_subsingleton i ε (hlow 0 (Nat.zero_le n)) ?_ ?_
    · rw [row_truncationPlane_vertex T' hR]
      exact subsingleton_homotopyGroup_stage _ hi
    · rw [row_truncationPlane_vertex T' hS]
      exact subsingleton_homotopyGroup_stage _ hi

/-- **Every Postnikov tower is a strict one up to natural equivalence.** -/
theorem exists_areNaturallyEquivalent_towerCones (hE : InfinityCat.IsEquivalence (toAnimated k))
    {T : towerShape.{u} ⟶ animatedAlgebras k} (hT : IsPostnikovTower T) :
    ∃ R : (semifreeAlgebras k).Obj,
      AreNaturallyEquivalent (strictDiagram (towerCones.obj (toStrictSemifree R))) T := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, -, G, -, h₂⟩ := id hE
  let T' : towerShape.{u} ⟶ DGAlgebra k := T ≫ G
  have hlift : AreNaturallyEquivalent (T' ≫ toAnimated k) T := by
    simpa only [T', Category.assoc, Category.comp_id] using h₂.comp_left T
  have hup : ∀ n i, i ≤ n → ClassesIso i ((T' ≫ toAnimated k).app _ (towerEdge n)) :=
    fun n i hi => by
      refine (classesIso_app_iff_of_areNaturallyEquivalent i hlift _).2 ?_
      exact (classesIso_iff_bijective i _
        (bijective_piZeroChain_map _ _ ((hT n).2 0 (Nat.zero_le n)))).2 ((hT n).2 i hi)
  have htop : ∀ n i, n < i → Subsingleton
      (homotopyGroup i ((T' ≫ toAnimated k).app _ (stageVertex n)) (0 : Fin 1)) := fun n i hi => by
    rw [subsingleton_homotopyGroup_iff_of_areNaturallyEquivalent i hlift, ← δ_zero_towerEdge,
      SSet.δ_naturality_apply]
    exact (hT n).1 i hi
  obtain ⟨R, hR⟩ : ∃ R : (semifreeAlgebras k).Obj, algebraVertex R = T'.app _ apexVertex :=
    ⟨_, (CoherentNerve.eq_ofNerve_zero _).symm⟩
  have comp : ∀ a : (towerShape.{u}) _⦋0⦌,
      yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ fst towerShape.{u} Δ[1]) =
        (towerShape.{u}).σ 0 a := fun a => by
    rw [lift_fst]
    exact const_app_edge (X := Δ[1]) a (stdSimplex.objEquiv.symm (𝟙 _))
  have h₀ : AreNaturallyEquivalent (T' ≫ toAnimated k) (lift (𝟙 _) (𝟙 _) ≫ truncationPlane T') := by
    refine ⟨lift (fst _ _) apexHomotopy ≫ truncationPlane T', ?_, ?_, fun a => ?_⟩
    · rw [comp_lift_assoc, ι₀_fst, ι₀_apexHomotopy, col_truncationPlane]
    · rw [comp_lift_assoc, ι₁_fst, ι₁_apexHomotopy]
    · refine isInvertibleEdge_of_classesIso hE _ fun i => ?_
      rw [comp_lift_assoc]
      show ClassesIso i ((truncationPlane T').app _
        (yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ fst _ _),
          yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ apexHomotopy)))
      rw [comp]
      rcases component_apexHomotopy a with ⟨rfl, e⟩ | ⟨n, rfl, e⟩ <;> rw [e]
      · exact classesIso_truncationPlane_apex T' i
      · exact classesIso_truncationPlane_row T' i (htop n)
  have h₁ : AreNaturallyEquivalent (strictDiagram (towerCones.obj (toStrictSemifree R)))
      (lift (𝟙 _) (𝟙 _) ≫ truncationPlane T') := by
    refine ⟨lift apexHomotopy (fst _ _) ≫ truncationPlane T', ?_, ?_, fun a => ?_⟩
    · rw [comp_lift_assoc, ι₀_fst, ι₀_apexHomotopy, row_truncationPlane T' hR]
    · rw [comp_lift_assoc, ι₁_fst, ι₁_apexHomotopy]
    · refine isInvertibleEdge_of_classesIso hE _ fun i => ?_
      rw [comp_lift_assoc]
      show ClassesIso i ((truncationPlane T').app _
        (yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ apexHomotopy),
          yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ fst _ _)))
      rw [comp]
      rcases component_apexHomotopy a with ⟨rfl, e⟩ | ⟨n, rfl, e⟩ <;> rw [e]
      · exact classesIso_truncationPlane_apex T' i
      · exact classesIso_truncationPlane_col T' i (htop n) (hup n)
  exact ⟨R, (h₁.trans h₀.symm).trans hlift⟩

/-- **Postnikov local prestacks are convergent.** -/
theorem isConvergent_of_isPostnikovLocal (hE : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} (hY : IsPostnikovLocal Y.obj) : Prestack.IsConvergent Y := by
  intro T hT
  have := animatedAlgebras.quasicategory k
  obtain ⟨R, hR⟩ := exists_areNaturallyEquivalent_towerCones hE hT
  exact (hY.tower R.1 (toStrictSemifree R).deg_eq_bot R.2).1.of_areNaturallyEquivalent
    towerInclusion Y.property ((areNaturallyEquivalent_resolvedDiagram _
      (towerCones_connective R)).trans hR)

end LanglandsSpectral

end
