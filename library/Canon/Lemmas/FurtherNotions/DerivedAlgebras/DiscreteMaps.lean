/-
Maps between discrete animated algebras.
-/
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.InfinityCat.HomotopicEdges
import Canon.Lemmas.InfinityCat.NerveDiscreteCofan
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Maps between discrete animated algebras

A map of algebras gives an edge between the discrete animated algebras, and every edge is homotopic
to that of exactly one map `g` of algebras, namely the one by which it acts: at a polynomial algebra
`R` it takes `φ : R → A` to `g ∘ φ`.

## Main definitions and results

* `DerivedGeometry.animatedAlgebras.valueMap R e`: the vertices of the map of spaces at `R`.
* `DerivedGeometry.animatedAlgebras.existsUnique_ofAlgebraEdge`: every edge is one of a map of
  algebras, up to homotopy.
* `DerivedGeometry.animatedAlgebras.existsUnique_valueMap`: every edge acts by exactly one map of
  algebras.
-/

universe u v w

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- Where a map out of a nerve is full and faithful into the homotopy category, every edge between
two of its values is homotopic to the image of exactly one morphism. -/
theorem existsUnique_edge_of_nerveClasses {J : Type v} [Category.{w} J] {X : SSet.{max v w}}
    [Quasicategory X] {F : nerve J ⟶ X} (hf : (nerveClasses F).Full)
    (hi : (nerveClasses F).Faithful) {a b : J} {x y : X _⦋0⦌}
    (hx : F.app (op ⦋0⦌) (ComposableArrows.mk₀ a) = x)
    (hy : F.app (op ⦋0⦌) (ComposableArrows.mk₀ b) = y) (e : Edge x y) :
    ∃! f : a ⟶ b,
      Nonempty (Edge.CompStruct (((nerve.edgeMk f).map F).ofEq hx hy) (Edge.id y) e) := by
  subst hx hy
  have key : ∀ f : a ⟶ b, Nonempty (Edge.CompStruct ((nerve.edgeMk f).map F) (Edge.id _) e) ↔
      (nerveClasses F).map f = Truncated.HomotopyCategory.homMk e.toTruncated :=
    fun f => nonempty_compStruct_id_iff _ _
  obtain ⟨f, hf⟩ := hf.map_surjective (Truncated.HomotopyCategory.homMk e.toTruncated)
  exact ⟨f, (key f).2 hf, fun g hg => hi.map_injective (((key g).1 hg).trans hf.symm)⟩

variable {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {σ τ : Edge x y}

/-- Homotopic maps of spaces agree on components. -/
theorem heq_mapπ₀_edgeMap (h : Nonempty (Edge.CompStruct σ (Edge.id y) τ)) :
    π₀Functor.map (SSet.infinityCategoryOfSpaces.edgeMap σ.edge) ≍
      π₀Functor.map (SSet.infinityCategoryOfSpaces.edgeMap τ.edge) := by
  have key : ∀ ρ : Edge x y, nerve.homEquiv (ρ.map componentsMap) ≍
      π₀Functor.map (SSet.infinityCategoryOfSpaces.edgeMap ρ.edge) := fun ρ =>
    (congr_arg_heq (fun z : ComposableArrows (Type u) 1 => z.map' 0 1)
      (FunctorNerve.edge_eq_mk₁ (ρ.map componentsMap)).symm).trans (heq_of_eq
        (congrArg π₀Functor.map (DerivedGeometry.animatedAlgebras.edgeMap_eq ρ.edge).symm))
  obtain ⟨s⟩ := h
  have h := nerve.homEquiv_comp (s.map componentsMap)
  rw [Edge.map_id] at h
  exact (key σ).symm.trans ((heq_of_eq (((congrArg (_ ≫ ·) (nerve.homEquiv_id _)).trans
    (Category.comp_id _)).symm.trans h)).trans (key τ))

/-- Homotopic maps to a discrete space have the same vertices. -/
theorem heq_app_edgeMap (h : Nonempty (Edge.CompStruct σ (Edge.id y) τ))
    (hy : Function.Injective (π₀.mk : (simplexSpace σ.edge 1) _⦋0⦌ → π₀ _)) :
    (SSet.infinityCategoryOfSpaces.edgeMap σ.edge).app (op ⦋0⦌) ≍
      (SSet.infinityCategoryOfSpaces.edgeMap τ.edge).app (op ⦋0⦌) := by
  have key : ∀ {X X' Y Y' : SSet.{u}} (f : X ⟶ Y) (g : X' ⟶ Y'), X = X' → Y = Y' →
      Function.Injective (π₀.mk : Y _⦋0⦌ → π₀ Y) → π₀Functor.map f ≍ π₀Functor.map g →
        f.app (op ⦋0⦌) ≍ g.app (op ⦋0⦌) := by
    rintro X _ Y _ f g rfl rfl hY h
    exact heq_of_eq (ConcreteCategory.hom_ext _ _ fun a =>
      hY (ConcreteCategory.congr_hom (eq_of_heq h) (π₀.mk a)))
  let space (z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) : SSet.{u} := simplexSpace z 0
  exact key _ _ (congrArg space (σ.src_eq.trans τ.src_eq.symm))
    (congrArg space (σ.tgt_eq.trans τ.tgt_eq.symm)) hy (heq_mapπ₀_edgeMap h)

end InfinityCat

namespace DerivedGeometry.animatedAlgebras

open DiscreteValues

variable {k : Type u} [CommRing k] {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C]

/-- Composites of maps of algebras are composites of maps of animated algebras. -/
theorem nonempty_compStruct_ofAlgebraEdge (f : A →ₐ[k] B) (g : B →ₐ[k] C) :
    Nonempty (Edge.CompStruct (ofAlgebraEdge f) (ofAlgebraEdge g) (ofAlgebraEdge (g.comp f))) := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff (CommAlgCat.ofHom f) (CommAlgCat.ofHom g)
    (CommAlgCat.ofHom (g.comp f))).2 rfl
  exact ⟨(s.map (ofAlgebraFunctor k)).ofEq rfl rfl rfl⟩

/-- **Maps of discrete animated algebras are maps of algebras**: every map of animated algebras from
`A` to `B` is homotopic to that of exactly one map of algebras. -/
theorem existsUnique_ofAlgebraEdge (e : Edge (ofAlgebra (k := k) A) (ofAlgebra B)) :
    ∃! g : A →ₐ[k] B, Nonempty (Edge.CompStruct (ofAlgebraEdge g) (Edge.id _) e) := by
  have := quasicategory k
  have hE := isEquivalence_ofAlgebraToDiscrete k
  obtain ⟨f, hf, hu⟩ := existsUnique_edge_of_nerveClasses (full_nerveClasses hE)
    (faithful_nerveClasses hE) (discreteSimplex_mk₀ A) (discreteSimplex_mk₀ B) e
  exact ⟨f.hom, hf, fun g hg => congrArg CommAlgCat.Hom.hom (hu (CommAlgCat.ofHom g) hg)⟩

/-- The map between the vertices of the values at a polynomial algebra `R` that an edge of animated
algebras gives. -/
abbrev valueMap (R : PolynomialAlgebraCat k) (e : (animatedAlgebras k) _⦋1⦌) :=
  (SSet.infinityCategoryOfSpaces.edgeMap
    ((SSet.evalAt SSet.infinityCategoryOfSpaces (opVertex R)).app (op ⦋1⦌)
      ((animatedAlgebras.ι k).app (op ⦋1⦌) e))).app (op ⦋0⦌)

/-- The value of the edge of a map of algebras at a polynomial algebra. -/
theorem evalAt_ofAlgebraEdge (g : A →ₐ[k] B) (R : PolynomialAlgebraCat k) :
    (SSet.evalAt SSet.infinityCategoryOfSpaces (opVertex R)).app (op ⦋1⦌)
        ((animatedAlgebras.ι k).app (op ⦋1⦌) (ofAlgebraEdge g).edge) =
      (algebraPointsMap k).app (op ⦋1⦌)
        ((opEdge (𝟙 R), ComposableArrows.mk₁ (CommAlgCat.ofHom g)) :
          (opIndex (PolynomialAlgebraCat k) ⊗
            (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) _⦋1⦌) := by
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (SSet.curry_comp_evalAt (algebraPointsMap k) (opVertex R)) (op ⦋1⦌)) _) ?_
  refine congrArg (fun x => (algebraPointsMap k).app (op ⦋1⦌)
    ((x, ComposableArrows.mk₁ (CommAlgCat.ofHom g)) : (opIndex (PolynomialAlgebraCat k) ⊗
      (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) _⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl (by simp [opEdge]; rfl)

/-- At every polynomial algebra the edge of a map of algebras composes with that map. -/
theorem valueMap_ofAlgebraEdge (g : A →ₐ[k] B) (R : PolynomialAlgebraCat k) :
    valueMap R (ofAlgebraEdge g).edge ≍ ↾fun φ : R.Ring →ₐ[k] A => g.comp φ := by
  let x : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ) 1 := opEdge (𝟙 R)
  let y : ComposableArrows (CommAlgCat.{u} k) 1 := ComposableArrows.mk₁ (CommAlgCat.ofHom g)
  have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down.{u} 1 ⋙ Functor.prod' x y ⋙ algebraPoints k)
    (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (show (0 : Fin 2) ≤ 1 from Fin.zero_le _)
  rw [valueMap, evalAt_ofAlgebraEdge, edgeMap_eq]
  exact heq_of_eq (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) (op ⦋0⦌))

/-- A map of discrete animated algebras is homotopic to that of `g` exactly when it composes with
`g` at every polynomial algebra. -/
theorem nonempty_compStruct_ofAlgebraEdge_iff (g : A →ₐ[k] B)
    (e : Edge (ofAlgebra (k := k) A) (ofAlgebra B)) :
    Nonempty (Edge.CompStruct (ofAlgebraEdge g) (Edge.id _) e) ↔
      ∀ R, valueMap R e.edge ≍ ↾fun φ : R.Ring →ₐ[k] A => g.comp φ := by
  have key : ∀ g : A →ₐ[k] B, Nonempty (Edge.CompStruct (ofAlgebraEdge g) (Edge.id _) e) →
      ∀ R, valueMap R e.edge ≍ ↾fun φ : R.Ring →ₐ[k] A => g.comp φ := fun g ⟨s⟩ R => by
    let F : animatedAlgebras k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
      animatedAlgebras.ι k ≫ SSet.evalAt SSet.infinityCategoryOfSpaces (opVertex R)
    have s' := s.map F
    have h : ((ofAlgebraEdge g).map F).edge = _ := evalAt_ofAlgebraEdge g R
    rw [Edge.map_id] at s'
    refine (heq_app_edgeMap ⟨s'⟩ ?_).symm.trans (valueMap_ofAlgebraEdge g R)
    rw [h]
    exact fun a b h => congrArg (componentsConstantIso.hom.app (R.Ring →ₐ[k] B)) h
  refine ⟨key g, fun h => ?_⟩
  obtain ⟨g', hg', -⟩ := existsUnique_ofAlgebraEdge e
  convert! hg'
  refine AlgHom.ext fun a => ?_
  have h := ConcreteCategory.congr_hom (eq_of_heq ((h ⟨1⟩).symm.trans (key g' hg' ⟨1⟩)))
    (MvPolynomial.aeval fun _ => a)
  simpa using AlgHom.congr_fun h (MvPolynomial.X 0)

/-- For every map of discrete animated algebras from `A` to `B` there is exactly one map `g` of
algebras such that at every polynomial algebra `R` it takes `φ : R → A` to `g ∘ φ`. -/
theorem existsUnique_valueMap (e : Edge (ofAlgebra (k := k) A) (ofAlgebra B)) :
    ∃! g : A →ₐ[k] B, ∀ R, valueMap R e.edge ≍ ↾fun φ : R.Ring →ₐ[k] A => g.comp φ := by
  simpa only [nonempty_compStruct_ofAlgebraEdge_iff] using existsUnique_ofAlgebraEdge e

/-- Two maps of discrete animated algebras are homotopic exactly when their maps of vertices agree
at every polynomial algebra. -/
theorem nonempty_compStruct_iff_valueMap (e e' : Edge (ofAlgebra (k := k) A) (ofAlgebra B)) :
    Nonempty (Edge.CompStruct e (Edge.id _) e') ↔
      ∀ R : PolynomialAlgebraCat k, valueMap R e.edge ≍ valueMap R e'.edge := by
  have := quasicategory k
  obtain ⟨g, hg, -⟩ := existsUnique_ofAlgebraEdge e
  have h := (nonempty_compStruct_ofAlgebraEdge_iff g e).1 hg
  rw [nonempty_compStruct_id_iff, ← (nonempty_compStruct_id_iff _ _).1 hg,
    ← nonempty_compStruct_id_iff, nonempty_compStruct_ofAlgebraEdge_iff]
  exact forall_congr' fun R => ⟨fun h' => (h R).trans h'.symm, fun h' => h'.symm.trans (h R)⟩

end DerivedGeometry.animatedAlgebras

end
