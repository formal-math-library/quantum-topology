import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.PresentableTensor.InvertedColimit
import Canon.Lemmas.InfinityCat.PresentableTensor.Presented
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Colimit preserving maps out of a presented quasicategory as a preimage

Let `i : J ⟶ C` be presented by `y : J ⟶ P` and a small class `S` of edges.  For a cocomplete
`D`, extension along `y` followed by evaluation at the edges in `S` is a colimit preserving map
from `Fun(J, D)` to `Fun(K, D)` for a small quasicategory `K`, and the maps that extend to colimit
preserving maps out of `C` are those whose image inverts given edges of `K`.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.8.

## Main results

* `InfinityCat.exists_preimage_eq_extendableMaps`: the map and the equality of the two classes.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open LocalizationExistence (InvertsEdges)
open CobordismGeneral.Localisation

variable {C D J P : SSet.{u}}

/-- A small family of edges is the image of a map `ε` from a small quasicategory `K` with a
transformation from the identity of `K` to an endomorphism all of whose values at edges are
invertible; each component is sent into the family by `ε` or is invertible. -/
theorem exists_small_edgeFamily (S : P _⦋1⦌ → Prop) [Small.{w} {e // S e}] :
    ∃ (K : SSet.{u}) (_ : Quasicategory K) (_ : ∀ n, Small.{w} (K.obj n)) (ε : K ⟶ P)
      (h : K ⊗ Δ[1] ⟶ K), ι₀ ≫ h = 𝟙 K ∧
        (∀ k : K _⦋1⦌, K.IsInvertibleEdge ((ι₁ ≫ h).app _ k)) ∧
        (∀ v : K _⦋0⦌, let k := SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)
          S (ε.app (op ⦋1⦌) k) ∨ K.IsInvertibleEdge k) ∧
        ∀ e, S e → ∃ k, ε.app (op ⦋1⦌) k = e := by
  let I : Type u := Discrete {e // S e} × Fin 2
  have key : ∀ {n : ℕ} (z : (nerve I) _⦋n⦌) (i j : Fin (n + 1)),
      (z.obj i).1 = (z.obj j).1 := fun z i j => by
    rcases le_total i j with h | h
    · exact Discrete.ext (Discrete.eq_of_hom (z.map (homOfLE h)).1)
    · exact (Discrete.ext (Discrete.eq_of_hom (z.map (homOfLE h)).1)).symm
  let π : ∀ {n : ℕ}, (nerve I) _⦋n⦌ → (Δ[1] : SSet.{u}) _⦋n⦌ := fun z =>
    stdSimplex.objMk ⟨fun i => (z.obj i).2, fun i j h => leOfHom (z.map (homOfLE h)).2⟩
  let ε : nerve I ⟶ P :=
    { app := fun n => ↾fun z => (SSet.yonedaEquiv.symm (z.obj 0).1.as.1).app n
        (π (n := n.unop.len) z)
      naturality := fun n m φ => by
        ext z
        have h0 : (((nerve I).map φ z).obj 0).1 = (z.obj 0).1 := key z _ 0
        change (SSet.yonedaEquiv.symm (((nerve I).map φ z).obj 0).1.as.1).app m
          (π (n := m.unop.len) ((nerve I).map φ z)) = _
        rw [h0]
        exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm (z.obj 0).1.as.1) φ
          (π (n := n.unop.len) z) }
  have hε : ∀ (x : Discrete {e // S e}) (f : ((x, 0) : I) ⟶ (x, 1)),
      ε.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = x.as.1 := fun x f => by
    change (SSet.yonedaEquiv.symm x.as.1).app (op ⦋1⦌) _ = _
    refine Eq.trans (congrArg ((SSet.yonedaEquiv.symm x.as.1).app (op ⦋1⦌))
      (SSet.stdSimplex.ext _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) fun i => ?_)) ?_
    · fin_cases i <;> rfl
    · exact SSet.yonedaEquiv.apply_symm_apply x.as.1
  let F : I ⥤ I := (CategoryTheory.Prod.fst _ _).prod' ((Functor.const I).obj (1 : Fin 2))
  let α : 𝟭 I ⟶ F :=
    { app := fun x => (𝟙 x.1, homOfLE (Fin.le_last x.2))
      naturality := fun x y f => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
  refine ⟨nerve I, inferInstance, fun n => ?_, ε, nerveHomotopy α,
    ι₀_nerveHomotopy α, fun k => ?_, fun v => ?_, fun e he => ?_⟩
  · obtain ⟨⟨n⟩⟩ := n
    have : Small.{w} (Discrete {e // S e}) := small_map discreteEquiv
    have : Small.{w} I := small_prod
    refine small_of_injective (β := Fin (n + 1) → I) (f := fun z i => z.obj i) fun z z' h => ?_
    refine CategoryTheory.Functor.ext (congrFun h) fun i j f => ?_
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton ((_ ⟶ _) × (_ ⟶ _)))) _ _
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective k
    have : IsIso (F.map f) := (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso f.1),
      inferInstanceAs (IsIso (𝟙 _))⟩
    rw [ι₁_nerveHomotopy]
    exact (show (nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        ComposableArrows.mk₁ (F.map f) from ComposableArrows.ext₁ rfl rfl
          (Subsingleton.elim (α := (_ ⟶ _) × (_ ⟶ _)) _ _)) ▸
      isInvertibleEdge_nerve_mk₁ (F.map f)
  · obtain ⟨⟨x, i⟩, rfl⟩ := nerveEquiv.symm.surjective v
    rw [component_nerveHomotopy]
    fin_cases i
    · exact Or.inl ((hε x _).symm ▸ x.as.2)
    · have : IsIso (α.app (x, 1)) := (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 x)),
        ⟨homOfLE le_rfl, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      exact Or.inr (isInvertibleEdge_nerve_mk₁ (α.app (x, 1)))
  · exact ⟨ComposableArrows.mk₁ ((𝟙 _, homOfLE (Fin.zero_le _)) :
      ((⟨⟨e, he⟩⟩, 0) : I) ⟶ (⟨⟨e, he⟩⟩, 1)), hε _ _⟩

/-- A full embedding all of whose target is in its image is an equivalence. -/
theorem IsFullEmbedding.isEquivalence_of_imageClosure_eq_univ [Quasicategory D] {f : J ⟶ D}
    (hf : IsFullEmbedding f) (h : imageClosure f = Set.univ) : IsEquivalence f := by
  let U := (fullSubcomplex D (imageClosure f)).ι
  let V : D ⟶ (fullSubcomplex D (imageClosure f) : SSet.{u}) := Subcomplex.lift (𝟙 D)
    (range_le_fullSubcomplex _ fun v => h ▸ Set.mem_univ v)
  have hV : V ≫ U = 𝟙 D := Subcomplex.lift_ι _ _
  have : IsIso U := ⟨V, by rw [← cancel_mono U, Category.assoc, hV, Category.comp_id,
    Category.id_comp], hV⟩
  rw [← toImageClosure_ι f]
  exact IsEquivalence.comp hf (isEquivalence_of_isIso U)

/-- An equivalence of quasicategories preserves small colimits. -/
theorem IsEquivalence.preservesSmallColimits [Quasicategory C] [Quasicategory D] {F : C ⟶ D}
    (hF : IsEquivalence F) : PreservesSmallColimits.{w} F := by
  let F' : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩ := ObjectProperty.homMk F
  obtain ⟨G, ⟨a⟩, -, -⟩ := exists_adjoints_of_isEquivalence (Φ := F') hF
  obtain ⟨adj⟩ := (Adjunction.nonempty_iff_bicategory F' G).2 ⟨a⟩
  exact (preservesSmallColimits_iff F).2 fun K _ h x hh => adj.isColimitCocone_comp hh

/-- **Colimit preserving maps out of a presented quasicategory, as a preimage.**  There is a
colimit preserving map from `Fun(J, D)` to functors on a small quasicategory under which the maps
extendable along `i` are exactly the preimage of those inverting given edges. -/
theorem exists_preimage_eq_extendableMaps [Quasicategory C] [Quasicategory P] [Quasicategory D]
    (hD : SSet.IsCocomplete.{w} D) {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop}
    [Small.{w} {e // S e}] (h : IsPresentedBy.{w} i y S) :
    ∃ (K : SSet.{u}) (_ : Quasicategory K) (_ : ∀ n, Small.{w} (K.obj n))
      (T : K _⦋1⦌ → Prop) (Φ : (ihom J).obj D ⟶ (ihom K).obj D) (τ : K ⊗ Δ[1] ⟶ K),
      PreservesSmallColimits.{w} Φ ∧ extendableMaps i (cocontinuousMaps.{w} C D) =
        Φ.app (op ⦋0⦌) ⁻¹' {v | InvertsEdges T (homOfVertex v)} ∧ ι₀ ≫ τ = 𝟙 K ∧
        (∀ k : K _⦋1⦌, K.IsInvertibleEdge ((ι₁ ≫ τ).app _ k)) ∧
        ∀ v : K _⦋0⦌, let k := SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ τ)
          T k ∨ K.IsInvertibleEdge k := by
  obtain ⟨K, hK, hKs, ε, τ, hτ₀, hτ₁, hτ, hε⟩ := exists_small_edgeFamily S
  have hD' : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)), HasColimitsOfShape L D :=
    fun L hL => hasColimitsOfShape_of_isCocomplete hD hL
  let Y : SSet.{u} := (fullSubcomplex _ (cocontinuousMaps.{w} P D) : SSet.{u})
  let ιY : Y ⟶ (ihom P).obj D := (fullSubcomplex _ (cocontinuousMaps.{w} P D)).ι
  let res : Y ⟶ (ihom J).obj D := restrictionOn y (cocontinuousMaps.{w} P D)
  have hres : IsEquivalence res := by
    refine (h.free D hD').isEquivalence_of_imageClosure_eq_univ
      (Set.eq_univ_of_forall fun v => ?_)
    obtain ⟨F, hF, hFv⟩ := h.extends_ D hD' (homOfVertex v)
    refine mem_extendableMaps_iff.2 ⟨diagramVertex F, ?_, ?_⟩
    · simpa only [cocontinuousMaps, Set.mem_ofPred_eq, homOfVertex_diagramVertex_eq] using hF
    · rwa [homOfVertex_diagramVertex_eq]
  obtain ⟨_, _, G, h₁, h₂⟩ := hres
  have hG : PreservesSmallColimits.{w} G :=
    IsEquivalence.preservesSmallColimits ⟨inferInstance, inferInstance, res, h₂.symm, h₁.symm⟩
  have hfun : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)),
      HasColimitsOfShape L ((ihom P).obj D) := fun L hL => hasColimitsOfShape_functors (hD' L hL)
  have hι : PreservesSmallColimits.{w} (G ≫ ιY) :=
    (preservesSmallColimits_fullSubcomplex_lift_iff hfun _ (cocontinuousMaps_closed hD') G).1 hG
  have hpre : PreservesSmallColimits.{w} ((G ≫ ιY) ≫ (pre ε).app D) := by
    refine (preservesSmallColimits_into_functors_iff hD' _).2 fun k => ?_
    rw [Category.assoc, SSet.pre_app_comp_evalAt]
    exact (preservesSmallColimits_into_functors_iff hD' _).1 hι _
  refine ⟨K, hK, hKs, fun k => S (ε.app _ k), (G ≫ ιY) ≫ (pre ε).app D, τ, hpre, ?_, hτ₀, hτ₁, hτ⟩
  ext v
  obtain ⟨f, rfl⟩ : ∃ f, diagramVertex f = v :=
    ⟨homOfVertex v, diagramVertex_homOfVertex_eq v⟩
  let F₀ : P ⟶ D := homOfVertex ((G ≫ ιY).app _ (diagramVertex f))
  have hF₀ : PreservesSmallColimits.{w} F₀ :=
    (vertex_mem_fullSubcomplex_iff _).1 (G.app _ (diagramVertex f)).2
  have hF₀f : NatEquiv (y ≫ F₀) f := by
    have e : ((ihom J).obj D).VertexIso ((G ≫ res).app _ (diagramVertex f)) (diagramVertex f) :=
      vertexIso_app_of_areNaturallyEquivalent h₂ (diagramVertex f)
    rw [natEquiv_iff_vertexIso, ← pre_app_diagramVertex, diagramVertex_homOfVertex_eq]
    exact e
  rw [h.mem_iff D hD']
  change _ ↔ InvertsEdges _ (homOfVertex (((G ≫ ιY) ≫ (pre ε).app D).app _ (diagramVertex f)))
  rw [NatTrans.comp_app_apply, homOfVertex_pre_app_vertex]
  constructor
  · exact fun hS k hk => hS F₀ hF₀ hF₀f _ hk
  · intro hT F hF hFf
    refine invertsEdges_of_natEquiv (F := F₀) (h.free.natEquiv_of_comp hD' hF₀ hF
      (natEquiv_trans hF₀f (natEquiv_symm hFf))) fun e he => ?_
    obtain ⟨k, rfl⟩ := hε e he
    exact hT k he

end InfinityCat
