import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.DiscretisationCoproducts
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.LeftAdjoint
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPushouts
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.TwoSpheres
import Canon.Lemmas.FoundationalLemmas.StableSpectra.Stable
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Limits.LimitTransformation
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Stable.DegenerateSquare

/-!
# Preserving coproducts does not make a functor a suspension spectrum functor

Follow a left adjoint of `Ω^∞` on the discrete space of components.  The result preserves small
coproducts and has a sphere spectrum at the point.  It does not preserve pushouts: two arcs glued
at their ends are a connected space, so in spectra, where pushout squares are pullback squares,
the image of the two ends would be isomorphic to the image of one arc, hence of the point.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_pushoutSquare_two_arcs`.
* `FoundationalLemmas.SigmaInfinity.exists_preservesCoproducts_not_preservesSmallColimits`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat Limits CoherentNerve DerivedGeometry

open InfinityFoundations (spectra omegaInfinity)
open InfinityCat.SpacesProduct (homotopyHom_edgeOfHom_comp homotopyHom_eq_id_of_edgeOfHom pointKan
  exists_edgeOfHom_eq)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

/-- The edge of an isomorphism of Kan complexes is invertible. -/
theorem isInvertibleEdge_edgeOfHom_of_iso {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y) [IsIso f] :
    InfinityCat.IsInvertibleEdge (SpacesProduct.edgeOfHom f) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  rw [CoreKan.isInvertibleEdge_iff_isIso]
  refine ⟨homotopyHom (SpacesProduct.edgeOfHom (inv f)), ?_, ?_⟩
  · refine (homotopyHom_edgeOfHom_comp f (inv f)).trans ?_
    rw [IsIso.hom_inv_id]
    exact homotopyHom_eq_id_of_edgeOfHom _ rfl
  · refine (homotopyHom_edgeOfHom_comp (inv f) f).trans ?_
    rw [IsIso.inv_hom_id]
    exact homotopyHom_eq_id_of_edgeOfHom _ rfl

/-- A map of Kan complexes with one simplex in each dimension is an isomorphism. -/
theorem isIso_of_unique {X Y : InfinityCat.Kan.{u}} (f : X ⟶ Y)
    (hX : ∀ d, Nonempty (Unique (X.obj.obj d))) (hY : ∀ d, Nonempty (Unique (Y.obj.obj d))) :
    IsIso f := by
  have : IsIso f.hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    obtain ⟨x⟩ := hX d
    obtain ⟨y⟩ := hY d
    exact ⟨fun a b _ => (x.uniq a).trans (x.uniq b).symm,
      fun b => ⟨x.default, (y.uniq _).trans (y.uniq b).symm⟩⟩
  exact (ObjectProperty.isIso_hom_iff f).1 this

/-- Isomorphic Kan complexes are isomorphic spaces. -/
theorem vertexIso_vertexOf_of_iso {X Y : InfinityCat.Kan.{u}} (e : X ≅ Y) :
    VertexIso infinityCategoryOfSpaces.{u} (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf Y) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := (CoreKan.isInvertibleEdge_iff_isIso (X := infinityCategoryOfSpaces.{u}) _).1
    (isInvertibleEdge_edgeOfHom_of_iso e.hom)
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- The functor to discrete spaces of components, on vertices. -/
theorem mapOfEnriched_discreteComponents_vertexOf (X : InfinityCat.Kan.{u}) :
    (mapOfEnriched discreteComponents).app _ (CoherentNerve.vertexOf X) =
      CoherentNerve.vertexOf (discreteKanComplex.obj (componentsFunctor.obj X)) :=
  SpacesPoint.vertex_ext _ _ rfl

/-- **In a stable category the edge opposite an invertible edge of a pullback square is
invertible.** -/
theorem isInvertibleEdge_left_of_isPullbackSquare {X : SSet.{u}} [Quasicategory X]
    (hX : IsStableCategory X) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h : InfinityCat.IsInvertibleEdge ((unitSquareEdge 1 0 1 1).map z)) :
    InfinityCat.IsInvertibleEdge ((unitSquareEdge 0 0 0 1).map z) := by
  let μ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ squareMax)
  let H := μ ≫ z
  have h₀ : ι₀ ≫ μ = 𝟙 _ := by
    ext d ⟨a, b⟩
    · rfl
    · exact SSet.stdSimplex.ext _ _ fun l => max_eq_left (Fin.zero_le _)
  have hcomp : ∀ a b : Fin 2, SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex a b))
      (𝟙 Δ[1]) ≫ H) = z.app _ (unitSquareEdge a b a 1 le_rfl (Fin.le_last _)).edge := by
    intro a b
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_)
    · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
    · refine SSet.stdSimplex.ext _ _ fun l => ?_
      fin_cases l
      · exact max_eq_left (Fin.zero_le _)
      · exact max_eq_right (Fin.le_last _)
  let row : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ z
  have h₁ : ι₁ ≫ H = fst _ _ ≫ row := by
    simp only [H, row, ← Category.assoc]
    refine congrArg (· ≫ z) ?_
    ext d ⟨a, b⟩
    · rfl
    · exact SSet.stdSimplex.ext _ _ fun l => max_eq_right (Fin.le_last _)
  have hdeg : IsPullbackSquare ((unitSquareTriangle 0 1).map (ι₁ ≫ H))
      ((unitSquareTriangle 1 0).map (ι₁ ≫ H)) := by
    rw [h₁, isPullbackSquare_iff_isPushoutSquare_of_stable hX]
    exact (isPushoutSquareMap_iff _).1 (isPushoutSquareMap_fst row)
  have hzz : ι₀ ≫ H = z := by rw [← Category.assoc, h₀, Category.id_comp]
  have key := IsFinalCone.isInvertibleEdge_component H (h := cospanCollapse)
    (x := unitSquareVertex 0 0) ?_ ?_ ?_ fun k => ?_
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (hcomp 0 0) key
  · exact (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans
      (ι₀_cospanCollapse_comp (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1]))))
  · rw [hzz]
    exact (isPullbackSquare_iff_isFinalCone (z := z)).1 hz
  · exact (isPullbackSquare_iff_isFinalCone (z := ι₁ ≫ H)).1 hdeg
  · obtain ⟨a, b, hab, hk⟩ := cospanCollapse_vertex_ne k
    rw [hk]
    refine isInvertibleEdge_of_edge_eq (f := (unitSquareEdge a b a 1 le_rfl (Fin.le_last _)).map z)
      (hcomp a b).symm ?_
    fin_cases b
    · obtain rfl : a = 1 := by fin_cases a <;> simp_all
      exact h
    · refine isInvertibleEdge_of_edge_eq (f := Edge.id (z.app _ (unitSquareVertex a 1)))
        (Eq.symm ?_) (isInvertibleEdge_id _)
      refine Eq.trans ?_ (σ_naturality_apply z 0 (unitSquareVertex a 1))
      exact congrArg (z.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))

/-- The Kan complex of an arc with two ends. -/
abbrev arcKan : InfinityCat.Kan.{u} :=
  ⟨nerve (Codiscrete (ULift.{u} (Fin 2))), HigherCat.kanComplex_nerve_codiscrete _⟩

/-- The two ends of the arc. -/
def arcEnds : (twoKan.{u}).obj ⟶ (arcKan.{u}).obj :=
  SSet.KanHomotopy.vertexMap (T := ULift.{u} (Fin 2)) _ fun t => nerveEquiv.symm (Codiscrete.mk t)

/-- The two ends of the arc are different. -/
theorem mono_arcEnds : Mono arcEnds.{u} := by
  have : ∀ n, Mono (arcEnds.{u}.app n) := fun n => by
    rw [mono_iff_injective]
    intro t t' htt
    have h := congrArg ((arcKan.{u}).obj.map (SimplexCategory.const ⦋0⦌ n.unop 0).op) htt
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, arcEnds] at h
    exact congrArg Codiscrete.as (nerveEquiv.symm.injective
      ((SSet.KanHomotopy.vertexMap_app_zero _ _ t).symm.trans
        (h.trans (SSet.KanHomotopy.vertexMap_app_zero _ _ t'))))
  exact NatTrans.mono_of_mono_app _

/-- The arc has one component. -/
theorem nonempty_unique_componentsArc :
    Nonempty (Unique (componentsFunctor.obj arcKan.{u})) :=
  ⟨{ default := π₀.mk (nerveEquiv.symm (Codiscrete.mk ⟨0⟩))
     uniq := fun c => by
       induction c using π₀.rec with
       | mk a => exact HigherCat.π₀_mk_eq_nerve_codiscrete _ _ _ }⟩

/-- Maps of the corners that commute with the four sides commute with all maps of two squares. -/
theorem naturality_of_sides {C : Type*} [Category C] {F G : Fin 2 × Fin 2 ⥤ C}
    (α : ∀ c, F.obj c ⟶ G.obj c)
    (h₁ : cornerMap F (0, 0) (0, 1) ≫ α (0, 1) = α (0, 0) ≫ cornerMap G (0, 0) (0, 1))
    (h₂ : cornerMap F (0, 0) (1, 0) ≫ α (1, 0) = α (0, 0) ≫ cornerMap G (0, 0) (1, 0))
    (h₃ : cornerMap F (0, 1) (1, 1) ≫ α (1, 1) = α (0, 1) ≫ cornerMap G (0, 1) (1, 1))
    (h₄ : cornerMap F (1, 0) (1, 1) ≫ α (1, 1) = α (1, 0) ≫ cornerMap G (1, 0) (1, 1))
    {c c' : Fin 2 × Fin 2} (h : c ⟶ c') : F.map h ≫ α c' = α c ≫ G.map h := by
  have hid : ∀ {c : Fin 2 × Fin 2} (e : c ⟶ c), F.map e ≫ α c = α c ≫ G.map e := fun e =>
    ((congrArg (· ≫ α _) ((congrArg F.map (Subsingleton.elim _ _)).trans (F.map_id _))).trans
      (Category.id_comp _)).trans ((Category.comp_id _).symm.trans (congrArg (α _ ≫ ·)
        ((congrArg G.map (Subsingleton.elim _ _)).trans (G.map_id _)).symm))
  have hdiag : ∀ (H : Fin 2 × Fin 2 ⥤ C) (e : ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 1)),
      H.map e = cornerMap H (0, 0) (0, 1) ≫ cornerMap H (0, 1) (1, 1) := fun H e =>
    (congrArg H.map (Subsingleton.elim _ _)).trans (H.map_comp _ _)
  obtain ⟨a₁, a₂⟩ := c
  obtain ⟨b₁, b₂⟩ := c'
  obtain ⟨k₁, k₂⟩ := leOfHom h
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> first
    | exact absurd k₁ (by decide)
    | exact absurd k₂ (by decide)
    | exact hid h
    | exact h₁
    | exact h₂
    | exact h₃
    | exact h₄
    | (refine (congrArg (· ≫ α (1, 1)) (hdiag F h)).trans (Eq.trans ?_
         (congrArg (α (0, 0) ≫ ·) (hdiag G h)).symm)
       exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))))

/-- **Two arcs glued at their ends** give a pushout square of spaces whose last corner has one
component. -/
theorem exists_pushoutSquare_two_arcs :
    ∃ (s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{u}) (Y : InfinityCat.Kan.{u}),
      IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareVertex 0 0) = CoherentNerve.vertexOf twoKan ∧
        s.app _ (unitSquareVertex 0 1) = CoherentNerve.vertexOf arcKan ∧
        s.app _ (unitSquareVertex 1 0) = CoherentNerve.vertexOf arcKan ∧
        s.app _ (unitSquareVertex 1 1) = CoherentNerve.vertexOf Y ∧
        Nonempty (Unique (componentsFunctor.obj Y)) := by
  let f := arcEnds.{u}
  have := mono_arcEnds.{u}
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  have hpo := IsPushout.of_hasPushout f f
  let D := pushout f f
  let i : (arcKan.{u}).obj ⟶ D := pushout.inl f f
  let j : (arcKan.{u}).obj ⟶ D := pushout.inr f f
  let a : D ⟶ R.obj D := η.app D
  let Y : InfinityCat.Kan.{u} := ⟨R.obj D, hR D⟩
  let T : Fin 2 × Fin 2 ⥤ InfinityCat.Kan.{u} :=
    squareOfMaps (A := twoKan) (B := arcKan) (A' := arcKan) (B' := Y) (ObjectProperty.homMk f)
      (ObjectProperty.homMk f) (ObjectProperty.homMk (j ≫ a)) (ObjectProperty.homMk (i ≫ a))
      (ObjectProperty.hom_ext _ (by simp [i, j, pushout.condition_assoc]))
  let T₀ : Fin 2 × Fin 2 ⥤ SSet.{u} := squareOfMaps f f j i pushout.condition
  let α : ∀ c, T₀.obj c ⟶ (underlyingSquare T).obj c := fun c => match c with
    | (0, 0) => 𝟙 _
    | (0, 1) => 𝟙 _
    | (1, 0) => 𝟙 _
    | (1, 1) => a
  let τ : T₀ ⟶ underlyingSquare T :=
    { app := α
      naturality := fun _ _ h => by
        refine naturality_of_sides (F := T₀) (G := underlyingSquare T) α ?_ ?_ ?_ ?_ h
        · have e : (cornerMap T (0, 0) (0, 1)).hom = f :=
            congrArg (fun k : T.obj (0, 0) ⟶ T.obj (0, 1) => k.hom) (squareOfMaps_left ..)
          exact ((Category.comp_id _).trans (squareOfMaps_left ..)).trans (e.symm.trans (Category.id_comp _).symm)
        · have e : (cornerMap T (0, 0) (1, 0)).hom = f :=
            congrArg (fun k : T.obj (0, 0) ⟶ T.obj (1, 0) => k.hom) (squareOfMaps_top ..)
          exact ((Category.comp_id _).trans (squareOfMaps_top ..)).trans (e.symm.trans (Category.id_comp _).symm)
        · have e : (cornerMap T (0, 1) (1, 1)).hom = i ≫ a :=
            congrArg (fun k : T.obj (0, 1) ⟶ T.obj (1, 1) => k.hom) (squareOfMaps_bottom ..)
          exact (congrArg (· ≫ a) (squareOfMaps_bottom ..)).trans (e.symm.trans (Category.id_comp _).symm)
        · have e : (cornerMap T (1, 0) (1, 1)).hom = j ≫ a :=
            congrArg (fun k : T.obj (1, 0) ⟶ T.obj (1, 1) => k.hom) (squareOfMaps_right ..)
          exact (congrArg (· ≫ a) (squareOfMaps_right ..)).trans (e.symm.trans (Category.id_comp _).symm) }
  have hτ : ∀ c, anodyneExtensions (τ.app c) := by
    rintro ⟨c₁, c₂⟩
    fin_cases c₁ <;> fin_cases c₂
    exacts [MorphismProperty.of_isIso _ (𝟙 _), MorphismProperty.of_isIso _ (𝟙 _),
      MorphismProperty.of_isIso _ (𝟙 _), hη D]
  have e₀₁ : cornerMap T₀ (0, 0) (0, 1) = f := squareOfMaps_left ..
  have e₁₀ : cornerMap T₀ (0, 0) (1, 0) = f := squareOfMaps_top ..
  have : Mono (cornerMap T₀ (0, 0) (0, 1)) := e₀₁ ▸ mono_arcEnds
  have : Mono (cornerMap T₀ (0, 0) (1, 0)) := e₁₀ ▸ mono_arcEnds
  have hT₀ : IsPushout (cornerMap T₀ (0, 0) (0, 1)) (cornerMap T₀ (0, 0) (1, 0))
      (cornerMap T₀ (0, 1) (1, 1)) (cornerMap T₀ (1, 0) (1, 1)) := by
    rw [e₀₁, e₁₀, show cornerMap T₀ (0, 1) (1, 1) = i from squareOfMaps_bottom ..,
      show cornerMap T₀ (1, 0) (1, 1) = j from squareOfMaps_right ..]
    exact hpo
  obtain ⟨s, hs, hv⟩ := exists_isPushoutSquare_spaces T hT₀ τ hτ
  refine ⟨s, Y, hs, hv 0 0, hv 0 1, hv 1 0, hv 1 1, ?_⟩
  obtain ⟨u⟩ := nonempty_unique_componentsArc.{u}
  have hD : ∀ c : π₀ D, c = mapπ₀ i u.default := fun c => by
    induction c using π₀.rec with
    | mk x =>
      rcases Types.eq_or_eq_of_isPushout (hpo.map ((evaluation _ (Type u)).obj (op ⦋0⦌))) x with
        ⟨y, hy⟩ | ⟨y, hy⟩
      · exact (congrArg π₀.mk hy.symm).trans (congrArg (mapπ₀ i) (u.uniq (π₀.mk y)))
      · refine (congrArg π₀.mk hy.symm).trans ((congrArg (mapπ₀ j) ((u.uniq (π₀.mk y)).trans
          (u.uniq (π₀.mk (f.app _ ⟨0⟩))).symm)).trans ?_)
        refine Eq.trans ?_ (congrArg (mapπ₀ i) (u.uniq (π₀.mk (f.app _ ⟨0⟩))))
        exact (congrArg π₀.mk (ConcreteCategory.congr_hom
          (NatTrans.congr_app (pushout.condition (f := f) (g := f)) (op ⦋0⦌)) ⟨0⟩)).symm
  refine ⟨{ default := mapπ₀ a (mapπ₀ i u.default), uniq := fun c => ?_ }⟩
  obtain ⟨c', rfl⟩ := (HigherCat.IsWeakEquivalence.bijective_mapπ₀
    (HigherCat.IsWeakEquivalence.of_anodyneExtensions (hη D))).2 c
  exact congrArg (mapπ₀ a) (hD c')

/-- **Preserving coproducts and having a sphere spectrum at the point do not make a functor
preserve small colimits.** -/
theorem exists_preservesCoproducts_not_preservesSmallColimits
    {L : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}} (hL : IsLeftAdjoint L omegaInfinity.{u}) :
    ∃ F : infinityCategoryOfSpaces.{u} ⟶ spectra.{u},
      VertexIso spectra.{u} (F.app _ kanComplexNerve.point.{u})
          (L.app _ kanComplexNerve.point.{u}) ∧
        (∀ (S : Type (u + 1)), Small.{u} S →
          PreservesColimitsOfShape (DiscreteDiagram.sset S) F) ∧
        ¬ PreservesSmallColimits.{u} F := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := InfinityFoundations.quasicategory_spectra.{u}
  let E := mapOfEnriched discreteComponents.{u}
  let P := componentsFunctor.obj pointKan.{u}
  obtain ⟨u⟩ : Nonempty (Unique P) :=
    ⟨{ default := π₀.mk (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
       uniq := fun c => by
         induction c using π₀.rec with
         | mk x => exact congrArg π₀.mk (stdSimplex.objEquiv.injective
             (SimplexCategory.isTerminalZero.hom_ext _ _)) }⟩
  have hPt : ∀ d, Nonempty (Unique ((pointKan.{u}).obj.obj d)) := fun d =>
    ⟨{ default := (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0)
       uniq := fun x => stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _) }⟩
  have hdisc : ∀ {Q : Type u}, Nonempty (Unique Q) → ∀ d,
      Nonempty (Unique ((discreteKanComplex.obj Q).obj.obj d)) := fun h _ => h
  have hpt : kanComplexNerve.point.{u} = CoherentNerve.vertexOf pointKan :=
    SpacesPoint.vertex_ext _ _ rfl
  have hto : ∀ {Q : Type u}, Nonempty (Unique Q) → Nonempty (discreteKanComplex.obj Q ≅ pointKan) := by
    intro Q h
    let f : discreteKanComplex.obj Q ⟶ pointKan.{u} :=
      ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from _)
    have := isIso_of_unique f (hdisc h) hPt
    exact ⟨asIso f⟩
  refine ⟨E ≫ L, ?_, fun S hS => ?_, fun hF => ?_⟩
  · obtain ⟨e⟩ := hto (Q := P) ⟨u⟩
    have hv := vertexIso_vertexOf_of_iso e
    rw [← mapOfEnriched_discreteComponents_vertexOf, ← hpt] at hv
    obtain ⟨k⟩ := hv
    exact ⟨(hoFunctor.map L).toFunctor.mapIso k⟩
  · intro h x hh
    rw [← Category.assoc]
    exact (preservesSmallColimits_iff L).1 (preservesSmallColimits_of_isLeftAdjoint hL) _
      (fun _ => hS) _ _ (preservesColimitsOfShape_sset_discreteComponents S h x hh)
  obtain ⟨s, Y, hs, h₀₀, h₀₁, h₁₀, h₁₁, hY⟩ := exists_pushoutSquare_two_arcs.{u}
  have hhorn : ∀ d, Small.{u} ((Λ[2, 0] : SSet.{u + 1}).obj d) := fun _ => inferInstance
  have hz := isPushoutSquare_comp_of_preserves
    ((preservesSmallColimits_iff (E ≫ L)).1 hF _ hhorn) hs
  rw [← isPullbackSquare_iff_isPushoutSquare_of_stable
    FoundationalLemmas.StableSpectra.isStableCategory] at hz
  have hinv : ∀ {v w : infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge v w) {V W : InfinityCat.Kan.{u}},
      v = CoherentNerve.vertexOf V → w = CoherentNerve.vertexOf W →
      (∀ d, Nonempty (Unique (V.obj.obj d))) → (∀ d, Nonempty (Unique (W.obj.obj d))) →
      InfinityCat.IsInvertibleEdge (e.map L) := by
    rintro v w e V W rfl rfl hV hW
    obtain ⟨φ, rfl⟩ := exists_edgeOfHom_eq e
    have := isIso_of_unique φ hV hW
    exact (isInvertibleEdge_edgeOfHom_of_iso φ).map L
  have hright : InfinityCat.IsInvertibleEdge ((unitSquareEdge 1 0 1 1).map (s ≫ E ≫ L)) := by
    have h' := hinv (((unitSquareEdge 1 0 1 1).map s).map E)
      ((congrArg (E.app _) h₁₀).trans (mapOfEnriched_discreteComponents_vertexOf _))
      ((congrArg (E.app _) h₁₁).trans (mapOfEnriched_discreteComponents_vertexOf _))
      (hdisc nonempty_unique_componentsArc) (hdisc hY)
    exact h'
  have hleft := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (isInvertibleEdge_left_of_isPullbackSquare FoundationalLemmas.StableSpectra.isStableCategory hz
      hright)
  obtain ⟨a⟩ := hto (Q := componentsFunctor.obj arcKan.{u}) nonempty_unique_componentsArc
  have hA := vertexIso_vertexOf_of_iso a
  rw [← mapOfEnriched_discreteComponents_vertexOf, ← h₀₁, ← hpt] at hA
  have hB := vertexIso_vertexOf_of_iso (discreteKanComplex.mapIso
    (componentsConstantIso.app (ULift.{u} (Fin 2))))
  rw [show discreteKanComplex.obj ((discreteKanComplex ⋙ componentsFunctor).obj
      (ULift.{u} (Fin 2))) = discreteKanComplex.obj (componentsFunctor.obj twoKan) from rfl,
    ← mapOfEnriched_discreteComponents_vertexOf, ← h₀₀] at hB
  obtain ⟨a'⟩ := hA
  obtain ⟨b'⟩ := hB
  refine not_vertexIso_app_twoPoints hL ⟨?_⟩
  rw [show SpacesPoint.twoPoints.{u} = CoherentNerve.vertexOf twoKan from
    SpacesPoint.vertex_ext _ _ rfl]
  exact ((hoFunctor.map L).toFunctor.mapIso b').symm ≪≫ (@asIso _ _ _ _ _ hleft) ≪≫
    (hoFunctor.map L).toFunctor.mapIso a'

end FoundationalLemmas.SigmaInfinity

end
