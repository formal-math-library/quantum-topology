/-
Graph functors whose closed cobordisms without ribbon graph have the number one.
-/
import Canon.Lemmas.FurtherTheory.GraphTheory.CircleProduct
import Canon.Lemmas.FurtherTheory.GraphTheory.Coherence
import Canon.Lemmas.FurtherTheory.GraphTheory.FunctorTrace
import Canon.Lemmas.FurtherTheory.GraphTheory.Restriction
import Canon.Lemmas.FurtherTheory.SurfaceBounds

/-!
# Trivialisations of graph functors

If the closed cobordisms without ribbon graph have the number one in a symmetric monoidal functor
on decorated cobordisms, then the space of every surface without marked points is a line with a
distinguished vector, the one of all its fillings without ribbon graph, and the cobordisms without
ribbon graph carry these vectors to one another.

## Main results

* `FurtherTheory.UnitColours.exists_trivialisation`
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DecoratedCobordism
open SkeinStructure.GraphBasis FurtherTheory.GraphTheory

noncomputable section

universe w v u

namespace FurtherTheory.UnitColours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T U S' T' : GraphCob C}

/-- Cobordisms without ribbon graph of one weight are diffeomorphic when their bordisms are
equivalent. -/
theorem isDiffeomorphic_of_equiv {S T : DecoratedSurface C} {X Y : DecoratedCobordism S T}
    (hX : X.graph.figure = (∅, ∅)) (hY : Y.graph.figure = (∅, ∅))
    (h : X.toBordismB.Equiv Y.toBordismB) (hn : X.weight = Y.weight) : X.IsDiffeomorphic Y := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ, hψ, (map_empty_figure ψ hX).trans hY.symm, hn⟩

/-- The morphism is the class of a cobordism without ribbon graph between surfaces without marked
points. -/
def IsPlain (f : S ⟶ T) : Prop :=
  ∃ (hS : S.surface.marks = ∅) (hT : T.surface.marks = ∅)
    (W : BordismB S.surface.surface T.surface.surface) (n : ℤ),
    GraphCob.homMk (plain hS hT W n) = f

/-- Composites of cobordisms without ribbon graph have none. -/
theorem IsPlain.comp {f : S ⟶ T} {g : T ⟶ U} (hf : IsPlain f) (hg : IsPlain g) :
    IsPlain (f ≫ g) := by
  obtain ⟨hS, hT, W, n, rfl⟩ := hf
  obtain ⟨_, hU, W', n', rfl⟩ := hg
  obtain ⟨X, j₁, j₂, hj⟩ := BordismB.exists_isGluing W W'
  obtain ⟨β, hβ, -⟩ := T.surface.isLagrangian
  exact ⟨hS, hU, X, _, (GraphCob.homMk_comp (isGluing_plain hS hT hU (W₁ := ⟨W, n⟩)
    (W₂ := ⟨W', n'⟩) (X := ⟨X, _⟩) ⟨hj, β, hβ, rfl⟩)).symm⟩

/-- Disjoint unions of cobordisms without ribbon graph have none. -/
theorem IsPlain.tensor {f : S ⟶ T} {g : S' ⟶ T'} (hf : IsPlain f) (hg : IsPlain g) :
    IsPlain (f ⊗ₘ g) := by
  obtain ⟨hS, hT, W, n, rfl⟩ := hf
  obtain ⟨hS', hT', W', n', rfl⟩ := hg
  exact ⟨marks_sum hS hS', marks_sum hT hT', _, _,
    (GraphCob.homMk_tensor (isDisjointUnion_plain hS hT hS' hT' ⟨W, n⟩ ⟨W', n'⟩)).symm⟩

/-- The mapping cylinders of surfaces without marked points have no ribbon graph. -/
theorem isPlain_ofIso (hS : S.surface.marks = ∅) (hT : T.surface.marks = ∅)
    (g : SurfaceIso S.surface T.surface) : IsPlain (GraphCob.ofIso g) :=
  ⟨hS, hT, _, _, (GraphCob.ofIso_eq_homMk g
    (isMappingCylinder_plainRelabel hS hT g.toDiffeomorph g.preserves)).symm⟩

/-- A surface without marked points has a filling and a cofilling without ribbon graph. -/
theorem exists_isPlain (hS : S.surface.marks = ∅) :
    ∃ (f : 𝟙_ (GraphCob C) ⟶ S) (g : S ⟶ 𝟙_ (GraphCob C)), IsPlain f ∧ IsPlain g := by
  obtain ⟨W⟩ := SurfaceBounds.nonempty_bordism S.surface.surface
  exact ⟨_, _, ⟨rfl, hS, W, 0, rfl⟩, hS, rfl, W.reverse, 0, rfl⟩

variable {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

section

variable (h : IsGraphFunctor obj map μ u)
  (h1 : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.graph.figure = (∅, ∅) → map X = 𝟙 _)

include h1 in
/-- Closed cobordisms without ribbon graph act as identities. -/
theorem map_eq_id_of_isPlain {f : 𝟙_ (GraphCob C) ⟶ 𝟙_ (GraphCob C)} (hf : IsPlain f) :
    (graphFunctor h).map f = 𝟙 _ := by
  obtain ⟨_, _, W, n, rfl⟩ := hf
  exact h1 _ (CobordismGraph.figure_withoutRibbons rfl rfl W)

include h h1 in
/-- The space of a surface without marked points is a line. -/
theorem finrank_eq_one [CharZero k] {S : DecoratedSurface C} (hS : S.marks = ∅) :
    Module.finrank k (obj S) = 1 := by
  obtain ⟨n, ⟨D⟩⟩ := exists_markTubes S
  obtain ⟨X, hX, -, Φ, hΦ⟩ := exists_prod_circle (S := ⟨S⟩) D 0 0
  have hs : X.graph.support = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    simpa [hS] using (hΦ x).1 hx
  have hf : X.graph.figure = (∅, ∅) := by
    have he := X.graph.iUnion_chart_image_support_eq
    rw [Set.eq_empty_of_subset_empty ((Set.subset_union_left.trans Set.subset_union_left).trans
      hs.subset), eq_comm, Set.union_empty_iff, Set.image_eq_empty] at he
    exact Prod.ext he.1 (Set.eq_empty_of_forall_notMem fun w hw => he.2.subset
      (Set.mem_iUnion₂.2 ⟨w, hw, Set.mem_range_self ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩⟩))
  have e := number_eq_finrank h (S := ⟨S⟩) D (add_zero 0) hX
  rw [h1 X hf, Category.id_comp, Iso.hom_inv_id] at e
  have e' := congrArg (fun f : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k) => f.hom (1 : k)) e
  exact_mod_cast (by simpa using e'.symm : (Module.finrank k (obj S) : k) = 1)

end

/-- **Trivialisations.** In a graph functor in which the closed cobordisms without ribbon graph act
as identities there is, for every surface without marked points, an isomorphism of the line with its
space which all fillings without ribbon graph give, and these isomorphisms are multiplicative. -/
theorem exists_trivialisation [CharZero k] (h : IsGraphFunctor obj map μ u)
    (h1 : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.graph.figure = (∅, ∅) → map X = 𝟙 _) :
    ∃ e : ∀ S : DecoratedSurface C, S.marks = ∅ → (𝟙_ (ModuleCat.{w} k) ≅ obj S),
      (∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅)
        (M : DecoratedCobordism S T), M.graph.figure = (∅, ∅) →
          (e S hS).hom ≫ map M = (e T hT).hom) ∧
      (∀ {S T : DecoratedSurface C} (hS : S.marks = ∅) (hT : T.marks = ∅),
        ((e S hS).hom ⊗ₘ (e T hT).hom) ≫ (μ S T).hom =
          (λ_ (𝟙_ (ModuleCat.{w} k))).hom ≫ (e (S.sum T) (marks_sum hS hT)).hom) ∧
      e DecoratedSurface.empty rfl = u := by
  let F := graphFunctor h
  let ε : 𝟙_ (ModuleCat.{w} k) ≅ F.obj (𝟙_ (GraphCob C)) := u
  have key : ∀ (S : GraphCob C) (hS : S.surface.marks = ∅),
      ∃ e : 𝟙_ (ModuleCat.{w} k) ≅ F.obj S, ∀ f : 𝟙_ (GraphCob C) ⟶ S, IsPlain f →
        point F ε f = e.hom := fun S hS => by
    obtain ⟨f₀, g, hf₀, hg⟩ := exists_isPlain hS
    let r : F.obj S ⟶ 𝟙_ (ModuleCat.{w} k) := F.map g ≫ ε.inv
    have hr : ∀ f : 𝟙_ (GraphCob C) ⟶ S, IsPlain f → point F ε f ≫ r = 𝟙 _ := fun f hf => by
      have e : F.map f ≫ F.map g = 𝟙 _ :=
        (F.map_comp f g).symm.trans (map_eq_id_of_isPlain h h1 (hf.comp hg))
      rw [point, Category.assoc, reassoc_of% e, Iso.hom_inv_id]
    have hd : Module.finrank k (F.obj S) = 1 := finrank_eq_one h h1 hS
    have hb : Function.Bijective r.hom := by
      have hsurj : Function.Surjective r.hom := fun x =>
        ⟨(point F ε f₀).hom x, congrArg (fun φ : 𝟙_ (ModuleCat.{w} k) ⟶ 𝟙_ (ModuleCat.{w} k) =>
          φ.hom x) (hr f₀ hf₀)⟩
      have : FiniteDimensional k (F.obj S) := .of_finrank_pos (by rw [hd]; exact one_pos)
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hd.trans (Module.finrank_self k).symm)).2 hsurj, hsurj⟩
    let e := (LinearEquiv.ofBijective r.hom hb).toModuleIso
    exact ⟨e.symm, fun f hf => (Iso.eq_comp_inv e).2 (hr f hf)⟩
  choose e he using key
  refine ⟨fun S hS => e ⟨S⟩ hS, fun {S T} hS hT M hM => ?_, fun {S T} hS hT => ?_, ?_⟩
  · obtain ⟨f, -, hf, -⟩ := exists_isPlain (S := (⟨S⟩ : GraphCob C)) hS
    have hM' : IsPlain (GraphCob.homMk (S := ⟨S⟩) (T := ⟨T⟩) M) :=
      ⟨hS, hT, _, _, GraphCob.homMk_congr (isDiffeomorphic_of_equiv
        (CobordismGraph.figure_withoutRibbons hS hT _) hM (.refl _) rfl)⟩
    rw [← he ⟨S⟩ hS f hf, ← he ⟨T⟩ hT _ (hf.comp hM')]
    exact point_comp F ε f (GraphCob.homMk M)
  · obtain ⟨f, -, hf, -⟩ := exists_isPlain (S := (⟨S⟩ : GraphCob C)) hS
    obtain ⟨g, -, hg, -⟩ := exists_isPlain (S := (⟨T⟩ : GraphCob C)) hT
    have hl : IsPlain (λ_ (𝟙_ (GraphCob C))).inv := isPlain_ofIso rfl (marks_sum rfl rfl) _
    rw [← he ⟨S⟩ hS f hf, ← he ⟨T⟩ hT g hg,
      ← he ⟨S.sum T⟩ (marks_sum hS hT) _ (hl.comp (hf.tensor hg))]
    exact point_tensor (F := F) (ε := ε) (μ := (graphFunctorMonoidal h).μIso)
      (graphFunctor_map_tensor h) (graphFunctorMonoidal h).left_unitality f g
  · refine Iso.ext ((he (𝟙_ (GraphCob C)) rfl (𝟙 _) ?_).symm.trans ?_)
    · rw [← GraphCob.ofIso_refl]
      exact isPlain_ofIso rfl rfl _
    · rw [point, F.map_id]
      exact Category.comp_id _

end FurtherTheory.UnitColours
