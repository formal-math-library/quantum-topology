import Canon.Lemmas.Checks.FunctorSpace.AllDirections
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.Lemmas.HigherCat.TriangleWitness
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.CoreEdges
import Canon.Lemmas.InfinityCat.KanEdges
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityTwo.CategoricalEquivalence
import Canon.Lemmas.InfinityTwo.StrictModel

/-!
# Completeness of an (∞,2)-category and its cores

The cores of the levels of an (∞,2)-category form a simplicial space. The completeness condition of
the (∞,2)-category is completeness of this Segal space.

## Main results

* `AdditionalLemmas.InfinityTwo.isInvertible_coreObject_iff`: the two notions of an invertible arrow.
* `AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_coreObject_iff`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet HigherFusion FoundationalLemmas.Joyal
open HigherCat
open InfinityCat (core coreMap)

namespace AdditionalLemmas.InfinityTwo

/-- Two vertices of a quasicategory are isomorphic exactly when a path in the core joins them. -/
theorem vertexIso_iff {X : SSet.{u}} [Quasicategory X] (a b : (core X : SSet.{u}) _⦋0⦌) :
    X.VertexIso a.1 b.1 ↔ SSet.π₀.mk a = SSet.π₀.mk b := by
  refine ⟨fun ⟨m⟩ => ?_, fun h => ?_⟩
  · obtain ⟨ε, hε⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := X) (x := a.1) (y := b.1) m.hom
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk ε (by rw [hε]; exact m.isIso_hom)
    have he := InfinityCat.mem_core_of_isInvertibleEdge ε
      (InfinityCat.isInvertibleEdge_of_invStruct I)
    exact SSet.π₀.sound (SSet.Edge.mk (X := (core X : SSet.{u})) ⟨ε.edge, he⟩
      (Subtype.ext ε.src_eq) (Subtype.ext ε.tgt_eq))
  · rw [SSet.π₀.mk_eq_mk_iff] at h
    induction h with
    | rel a b h =>
      obtain ⟨e⟩ := h
      let e' : SSet.Edge a.1 b.1 := e.map (core X).ι
      have := (SSet.isInvertibleEdge_iff_isIso_homMk e').1
        (InfinityCat.isInvertibleEdge_app_core (𝟙 X) e.edge)
      exact ⟨@asIso _ _ _ _ _ this⟩
    | refl a => exact ⟨Iso.refl _⟩
    | symm _ _ _ h => exact ⟨h.some.symm⟩
    | trans _ _ _ _ _ h h' => exact ⟨h.some ≪≫ h'.some⟩

/-- The class of the identity arrow of a point. -/
theorem mapπ₀_fst_idPoint {Y : SimplicialObject SSet.{u}} (x : (Y _⦋0⦌) _⦋0⦌) :
    SSet.mapπ₀ (hoPullback.fst _ _) (SSet.π₀.mk (mapSpace.idPoint Y x)) =
      SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) x) :=
  congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _)))

/-- The two notions of an invertible arrow agree: an arrow of `H` is invertible exactly when it is
so in the simplicial space of the cores. -/
theorem isInvertible_coreObject_iff {H : SimplicialObject SSet.{u}}
    (hH : ∀ a, Quasicategory (H.obj a)) (hS : IsSegalSpace (coreObject H))
    (α : ((coreObject H) _⦋1⦌) _⦋0⦌) : IsInvertible (coreObject H) α ↔ H.IsInvertiblePoint α.1 := by
  let Y := coreObject H
  constructor
  · rintro h
    obtain ⟨g, hg, hg'⟩ := (SegalPoint.isInvertible_iff_isIso hS α).1 h
    obtain ⟨s, hs₂, hs₀, hs₁⟩ :=
      IsComposite.exists_triangle ((SegalPoint.comp_eq_iff _ _ _).1 hg)
    obtain ⟨t, ht₂, ht₀, ht₁⟩ :=
      IsComposite.exists_triangle ((SegalPoint.comp_eq_iff _ _ _).1 hg')
    have he := mapSpace.mapπ₀_fst_point α rfl rfl
    refine ⟨((Y.δ 0).app _ s).1, s.1, t.1, (edgeSource Y α).1, (edgeTarget Y α).1, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · exact (vertexIso_iff ((Y.δ 2).app _ s) α).2 (hs₂.trans he)
    · exact ⟨Iso.refl _⟩
    · exact (vertexIso_iff ((Y.δ 1).app _ s) ((Y.σ 0).app _ (edgeSource Y α))).2
        (hs₁.trans (mapπ₀_fst_idPoint _))
    · exact (vertexIso_iff ((Y.δ 2).app _ t) ((Y.δ 0).app _ s)).2 (ht₂.trans hs₀.symm)
    · exact (vertexIso_iff ((Y.δ 0).app _ t) α).2 (ht₀.trans he)
    · exact (vertexIso_iff ((Y.δ 1).app _ t) ((Y.σ 0).app _ (edgeTarget Y α))).2
        (ht₁.trans (mapπ₀_fst_idPoint _))
  · rintro ⟨β, σ, τ, x, y, h₁, -, h₂, -, h₃, h₄⟩
    let σ' : (Y _⦋2⦌) _⦋0⦌ := ⟨σ, vertex_mem_core _ _⟩
    let τ' : (Y _⦋2⦌) _⦋0⦌ := ⟨τ, vertex_mem_core _ _⟩
    let x' : (Y _⦋0⦌) _⦋0⦌ := ⟨x, vertex_mem_core _ _⟩
    let y' : (Y _⦋0⦌) _⦋0⦌ := ⟨y, vertex_mem_core _ _⟩
    have h₁' := (vertexIso_iff ((Y.δ 2).app _ σ') α).1 h₁
    have h₂' := (vertexIso_iff ((Y.δ 1).app _ σ') ((Y.σ 0).app _ x')).1 h₂
    have h₃' := (vertexIso_iff ((Y.δ 0).app _ τ') α).1 h₃
    have h₄' := (vertexIso_iff ((Y.δ 1).app _ τ') ((Y.σ 0).app _ y')).1 h₄
    exact (isInvertible_congr_of_π₀_mk_eq hS.1 h₁').1 (isInvertible_of_triangles hS σ' τ'
      ((isInvertible_congr_of_π₀_mk_eq hS.1 h₂').2 (isInvertible_degenerate _ x'))
      ((isInvertible_congr_of_π₀_mk_eq hS.1 h₄').2 (isInvertible_degenerate _ y'))
      (h₁'.trans h₃'.symm))

/-- The space of invertible arrows of `H` consists of the invertible arrows in the simplicial space
of the cores. -/
theorem mem_invertibleOneMorphisms_iff {H : SimplicialObject SSet.{u}}
    (hH : ∀ a, Quasicategory (H.obj a)) (hS : IsSegalSpace (coreObject H)) {n : SimplexCategoryᵒᵖ}
    (s : (H _⦋1⦌).obj n) : s ∈ H.invertibleOneMorphisms.obj n ↔
      ∃ h : s ∈ (core (H _⦋1⦌)).obj n, (⟨s, h⟩ : ((coreObject H) _⦋1⦌).obj n) ∈
        (invSpace (coreObject H)).obj n := by
  constructor
  · intro hs
    have h : s ∈ (core (H _⦋1⦌)).obj n := fun e =>
      (InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).2 (hs e).2
    refine ⟨h, fun i => (isInvertible_coreObject_iff hH hS _).2 ?_⟩
    have := (hs (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ n.unop i)).1
    rwa [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp, ← Category.assoc,
      Subsingleton.elim (SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ 0) (𝟙 _),
      Category.id_comp] at this
  · rintro ⟨h, hs⟩ f
    refine ⟨?_, (InfinityCat.isInvertibleEdge_iff_edge (Edge.mk' _)).1 (h f)⟩
    have := (isInvertible_coreObject_iff hH hS _).1 (hs ((SimplexCategory.δ 1 ≫ f).toOrderHom 0))
    rw [← SimplexCategory.eq_const_of_zero (SimplexCategory.δ 1 ≫ f)] at this
    rwa [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]

/-- The spaces of invertible arrows of `H` and of the simplicial space of the cores. -/
noncomputable def invSpaceIso {H : SimplicialObject SSet.{u}} (hH : ∀ a, Quasicategory (H.obj a))
    (hS : IsSegalSpace (coreObject H)) :
    (invSpace (coreObject H) : SSet.{u}) ≅ (H.invertibleOneMorphisms : SSet.{u}) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun s => ⟨s.1.1, (mem_invertibleOneMorphisms_iff hH hS _).2 ⟨s.1.2, s.2⟩⟩
      invFun := fun s => ⟨⟨s.1, ((mem_invertibleOneMorphisms_iff hH hS _).1 s.2).fst⟩,
        ((mem_invertibleOneMorphisms_iff hH hS _).1 s.2).snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) fun _ => rfl

/-- A space is its own core. -/
def coreSelfIso (X : SSet.{u}) [X.KanComplex] : X ≅ (core X : SSet.{u}) where
  hom := Subcomplex.lift (𝟙 _) (InfinityCat.range_le_core_of_kanComplex (𝟙 _))
  inv := (core X).ι

/-- **Completeness of an (∞,2)-category** is completeness of the simplicial space of the cores. -/
theorem isCompleteSegalSpace_coreObject_iff {H : SimplicialObject SSet.{u}}
    (hH : ∀ a, Quasicategory (H.obj a)) (h₀ : (H _⦋0⦌).KanComplex)
    (hS : IsSegalSpace (coreObject H)) : IsCompleteSegalSpace (coreObject H) ↔
      ∃ g : H _⦋0⦌ ⟶ H.invertibleOneMorphisms.toSSet,
        g ≫ H.invertibleOneMorphisms.ι = H.σ 0 ∧ SSet.IsCategoricalEquivalence g := by
  let e := coreSelfIso (H _⦋0⦌)
  let k := invSpaceIso hH hS
  have hY := hS.1 0
  have := kanComplex_invSpace hS.1
  have h : InfinityCat.IsEquivalence (e.hom ≫ toInvSpace (coreObject H) ≫ k.hom) ↔
      HigherCat.IsWeakEquivalence (toInvSpace (coreObject H)) := by
    rw [← SSet.isEquivalence_iff_isWeakEquivalence]
    exact ⟨fun h => h.iso_comp_iso e.symm k.symm, fun h => h.iso_comp_iso e k⟩
  refine (and_iff_right hS).trans (h.symm.trans ⟨fun h => ⟨_, rfl,
    isCategoricalEquivalence_of_isEquivalence h⟩, fun ⟨g, hg, hg'⟩ => ?_⟩)
  obtain rfl : g = e.hom ≫ toInvSpace (coreObject H) ≫ k.hom :=
    (cancel_mono H.invertibleOneMorphisms.ι).1 hg
  have := InfinityCat.quasicategory_of_iso k
  exact isEquivalence_of_isCategoricalEquivalence hg'

end AdditionalLemmas.InfinityTwo
