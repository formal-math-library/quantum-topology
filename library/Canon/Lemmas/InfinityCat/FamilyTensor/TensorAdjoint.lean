import Canon.Lemmas.InfinityCat.FamilyTensor.Evaluation
import Canon.Lemmas.InfinityCat.FamilyTensor.Tensoring
import Canon.Lemmas.InfinityCat.HoTransposition
import Canon.Lemmas.InfinityCat.Operators.TensorHomotopiesAdjoint
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunction

/-!
# The right adjoint of tensoring with a section that is dualisable at every parameter

Let `x` be a coCartesian section of a family of symmetric monoidal infinity-categories over
parameters `P` with a dual at every vertex of `P`.  Tensoring with `x` has a right adjoint over
`P`, and the counit gives universal pairings on the coCartesian sections over every map to `P`
along which the right adjoint acts.

## Main definitions and results

* `InfinityCat.familyOver.exists_adjunction`: the right adjoint over the parameters.
* `InfinityCat.familyOver.exists_counit`: its action on sections, with bijective transpositions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

open SymmetricMonoidalInfinityCategory Operators

variable {X S P K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} [Quasicategory S] [Quasicategory P]

/-- The objects over a vertex of a coCartesian family, as a quasicategory. -/
abbrev familyQCat (hq : IsCoCartesianFibration q) (f : P ⟶ S) (v : NFin.{u} _⦋0⦌) :
    SSet.QCat.{u} :=
  ⟨familyOver q f v,
    have := (isCoCartesianFibration_proj (v := v) (f := f) hq).1
    quasicategory_of_innerFibration (proj q f v)⟩

variable (hq : IsCoCartesianFamily q) {f : P ⟶ S}

/-- The section `x` has a dual at every vertex of the parameters. -/
def HasPointwiseDuals (x : P ⟶ familyOver q f (NFin.pt 1)) : Prop :=
  ∀ (p : P _⦋0⦌) (b : (underlying
      (sectionsCategory hq f (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P)).proj : SSet.{u}) _⦋0⦌),
    sectionMap q f (NFin.pt 1) (SSet.const p) b = SSet.const p ≫ x →
    ∃ d, Nonempty (ExactPairing
      (colourAt (sectionsCategory hq f (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P)) b) d)

variable {hq} {x : P ⟶ familyOver q f (NFin.pt 1)} (τ : Tensoring q f x)

/-- **Tensoring with a section with duals at every vertex has a right adjoint over the
parameters.** -/
theorem exists_adjunction (hx : x ≫ proj q f (NFin.pt 1) = 𝟙 P)
    (hxc : ∀ e, IsCoCartesianEdge (proj q f (NFin.pt 1)) (x.app _ e))
    (hd : HasPointwiseDuals hq x) :
    ∃ (G : familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1))
      (adj : InfinityCat.Adjunction (ObjectProperty.homMk τ.map :
        familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1)) G),
      G.hom ≫ proj q f (NFin.pt 1) = proj q f (NFin.pt 1) ∧
      adj.unit ≫ proj q f (NFin.pt 1) = fst _ _ ≫ proj q f (NFin.pt 1) ∧
      adj.counit ≫ proj q f (NFin.pt 1) = fst _ _ ≫ proj q f (NFin.pt 1) := by
  have hp := isCoCartesianFibration_proj (f := f) (v := NFin.pt 1) hq.1
  have hfib : ∀ p : P _⦋0⦌,
      ∃ (_ : Quasicategory (fibre (proj q f (NFin.pt 1)) p : SSet.{u}))
        (_ : Quasicategory (fibre (proj q f (NFin.pt 1)) p : SSet.{u}))
        (G : (⟨(fibre (proj q f (NFin.pt 1)) p : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
          ⟨(fibre (proj q f (NFin.pt 1)) p : SSet.{u}), inferInstance⟩),
        Nonempty (Adjunction (ObjectProperty.homMk (fibreMap
          (p := proj q f (NFin.pt 1)) τ.map τ.map_proj p)) G) := fun p => by
    let h : (Δ[0] : SSet.{u}) ⟶ P := SSet.const p
    obtain ⟨φ, hφ⟩ := exists_map_point hq.1 τ.map τ.map_proj h
    obtain ⟨b, hb⟩ := exists_vertex hq.1 h (h ≫ x) (by rw [Category.assoc, hx, Category.comp_id])
      fun e => by rw [NatTrans.comp_app_apply]; exact hxc _
    obtain ⟨th, -⟩ := τ.exists_tensorHomotopies hq h hφ hb
    obtain ⟨T, hT⟩ := exists_tensorProduct (sectionsCategory hq f h)
    obtain ⟨G', ⟨adj⟩⟩ := th.exists_rightAdjoint hT (hd p b hb)
    have := hp.1
    have hQ : Quasicategory (fibre (proj q f (NFin.pt 1)) p : SSet.{u}) := quasicategory_fibre _ p
    have hiso := exists_isIso_toFibre (f := f) (v := NFin.pt 1) hq.1 p
    let t : (sectionsCategory hq f h).underlyingQCat ⟶
        (⟨(fibre (proj q f (NFin.pt 1)) p : SSet.{u}), hQ⟩ : SSet.QCat.{u}) :=
      ObjectProperty.homMk (toFibre q f (NFin.pt 1) p)
    let t' : (⟨(fibre (proj q f (NFin.pt 1)) p : SSet.{u}), hQ⟩ : SSet.QCat.{u}) ⟶
        (sectionsCategory hq f h).underlyingQCat :=
      ObjectProperty.homMk (inv (toFibre q f (NFin.pt 1) p))
    have ht' : IsEquivalence t'.hom := isEquivalence_of_isIso (inv (toFibre q f (NFin.pt 1) p))
    refine ⟨hQ, hQ, exists_rightAdjoint_of_equivalence _ adj (ΦC := t') (ΦD := t') ht' ht' ?_⟩
    have e : fibreMap τ.map τ.map_proj p ≫ inv (toFibre q f (NFin.pt 1) p) =
        inv (toFibre q f (NFin.pt 1) p) ≫ φ := by
      rw [IsIso.comp_inv_eq, Category.assoc,
        toFibre_comp_fibreMap τ.map τ.map_proj p hφ, IsIso.inv_hom_id_assoc]
    exact e ▸ areNaturallyEquivalent_refl _
  obtain ⟨G, hG, adj, hu, hc, -⟩ := exists_adjunction_of_fibres
    (ObjectProperty.homMk τ.map : familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1))
    τ.map_proj hp hp τ.isCoCartesianEdge_map hfib
  exact ⟨G, adj, hG, hu, hc⟩

variable (G : familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1))
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk τ.map :
    familyQCat hq.1 f (NFin.pt 1) ⟶ familyQCat hq.1 f (NFin.pt 1)) G)

omit [Quasicategory S] [Quasicategory P] in
/-- Composable edges with the simplices of invertible composites have invertible composites. -/
theorem isIso_comp_of_edge_eq {Z : SSet.{u}} {a b c a' b' c' : Z _⦋0⦌} (d : Edge a b)
    (e : Edge b c) (d' : Edge a' b') (e' : Edge b' c') (hd : d.edge = d'.edge)
    (he : e.edge = e'.edge)
    (h : IsIso (Truncated.HomotopyCategory.homMk d'.toTruncated ≫
      Truncated.HomotopyCategory.homMk e'.toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk d.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain rfl : a = a' := d.src_eq.symm.trans ((congrArg _ hd).trans d'.src_eq)
  obtain rfl : b = b' := d.tgt_eq.symm.trans ((congrArg _ hd).trans d'.tgt_eq)
  obtain rfl : c = c' := e.tgt_eq.symm.trans ((congrArg _ he).trans e'.tgt_eq)
  rwa [Edge.ext hd, Edge.ext he]

variable (hq) in
include hq in
/-- A composite of morphisms of sections is invertible if its values are composites with the
simplices of invertible ones. -/
theorem isIso_comp_of_forall_evalSection (h : K ⟶ P)
    {a b c : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌}
    (d : Edge a b) (e : Edge b c)
    (hev : ∀ k, ∃ (a' b' c' : (familyOver q f (NFin.pt 1)) _⦋0⦌) (d' : Edge a' b')
      (e' : Edge b' c'),
      (evalSection q f (NFin.pt 1) h k).app _ d.edge = d'.edge ∧
      (evalSection q f (NFin.pt 1) h k).app _ e.edge = e'.edge ∧
      IsIso (Truncated.HomotopyCategory.homMk d'.toTruncated ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated)) :
    IsIso (Truncated.HomotopyCategory.homMk d.toTruncated ≫
      Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have : Quasicategory (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) :=
    quasicategory_fibre_proj (sectionsCategory hq f h) _
  refine isIso_of_forall_evalSection hq.1 h _ fun k => ?_
  obtain ⟨a', b', c', d', e', hd, he, hi⟩ := hev k
  rw [Functor.map_comp]
  exact isIso_comp_of_edge_eq (d.map (evalSection q f (NFin.pt 1) h k))
    (e.map (evalSection q f (NFin.pt 1) h k)) d' e' hd he hi

variable {h : K ⟶ P}
  {φ g : (sectionsCategory hq f h).underlyingQCat ⟶ (sectionsCategory hq f h).underlyingQCat}
  (hφ : K ◁ φ.hom ≫ sectionFamily q f (NFin.pt 1) h = sectionFamily q f (NFin.pt 1) h ≫ τ.map)
  (hg : K ◁ g.hom ≫ sectionFamily q f (NFin.pt 1) h = sectionFamily q f (NFin.pt 1) h ≫ G.hom)
  {η ε : (underlying (sectionsCategory hq f h).proj : SSet.{u}) ⊗ Δ[1] ⟶
    (underlying (sectionsCategory hq f h).proj : SSet.{u})}
  (hη : K ◁ η ≫ sectionFamily q f (NFin.pt 1) h =
    (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ adj.unit)
  (hε : K ◁ ε ≫ sectionFamily q f (NFin.pt 1) h =
    (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ adj.counit)

omit [Quasicategory S] [Quasicategory P] in
/-- The value of a component of a transformation of sections. -/
theorem evalSection_component {Ξ : familyOver q f (NFin.pt 1) ⊗ Δ[1] ⟶ familyOver q f (NFin.pt 1)}
    {H : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) ⊗ Δ[1] ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u})}
    (hH : K ◁ H ≫ sectionFamily q f (NFin.pt 1) h =
      (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ Ξ) (k : K _⦋0⦌)
    (z : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌) :
    (evalSection q f (NFin.pt 1) h k).app _
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ H)) =
        SSet.yonedaEquiv (CartesianMonoidalCategory.lift
          (SSet.const ((evalSection q f (NFin.pt 1) h k).app _ z)) (𝟙 Δ[1]) ≫ Ξ) := by
  rw [← HoCat.component_comp_map, transformation_comp_evalSection hH k,
    HoCat.component_whiskerRight]

include hφ hη hε in
/-- The composite at the left adjoint is invertible. -/
theorem isIso_leftComposite (η₀ : ι₀ ≫ η = (𝟙 (sectionsCategory hq f h).underlyingQCat :
      (sectionsCategory hq f h).underlyingQCat ⟶ _).hom)
    (η₁ : ι₁ ≫ η = (φ ≫ g).hom) (ε₀ : ι₀ ≫ ε = (g ≫ φ).hom)
    (ε₁ : ι₁ ≫ ε = (𝟙 (sectionsCategory hq f h).underlyingQCat :
      (sectionsCategory hq f h).underlyingQCat ⟶ _).hom)
    (z : (sectionsCategory hq f h).underlyingQCat.obj _⦋0⦌) :
    IsIso (Truncated.HomotopyCategory.homMk ((TwoCells.componentEdge
        (f := 𝟙 (sectionsCategory hq f h).underlyingQCat) (g := φ ≫ g)
          η η₀ η₁ z).map φ.hom).toTruncated ≫
      Truncated.HomotopyCategory.homMk (TwoCells.componentEdge (f := g ≫ φ)
        (g := 𝟙 (sectionsCategory hq f h).underlyingQCat) ε ε₀ ε₁
          (φ.hom.app _ z)).toTruncated) := by
  refine isIso_comp_of_forall_evalSection hq h _ _ fun k => ?_
  let z' := (evalSection q f (NFin.pt 1) h k).app _ z
  refine ⟨_, _, _, (TwoCells.componentEdge (f := 𝟙 (familyQCat hq.1 f (NFin.pt 1))) (g := _)
    adj.unit adj.ι₀_unit adj.ι₁_unit z').map τ.map,
    TwoCells.componentEdge (f := _) (g := 𝟙 (familyQCat hq.1 f (NFin.pt 1))) adj.counit
      adj.ι₀_counit adj.ι₁_counit (τ.map.app _ z'), ?_, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalSection hφ k) (op ⦋1⦌)) _).trans
      (congrArg (τ.map.app _) (evalSection_component hη k z))
  · refine (evalSection_component hε k (φ.hom.app _ z)).trans ?_
    exact congrArg (fun y => SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const y) (𝟙 Δ[1]) ≫ adj.counit))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalSection hφ k) (op ⦋0⦌)) z)
  · exact (congrArg IsIso (adj.homotopyCategoryAdjunction.left_triangle_components
      (Truncated.HomotopyCategory.mk z'))).mpr inferInstance

include hg hη hε in
/-- The composite at the right adjoint is invertible. -/
theorem isIso_rightComposite (η₀ : ι₀ ≫ η = (𝟙 (sectionsCategory hq f h).underlyingQCat :
      (sectionsCategory hq f h).underlyingQCat ⟶ _).hom)
    (η₁ : ι₁ ≫ η = (φ ≫ g).hom) (ε₀ : ι₀ ≫ ε = (g ≫ φ).hom)
    (ε₁ : ι₁ ≫ ε = (𝟙 (sectionsCategory hq f h).underlyingQCat :
      (sectionsCategory hq f h).underlyingQCat ⟶ _).hom)
    (z : (sectionsCategory hq f h).underlyingQCat.obj _⦋0⦌) :
    IsIso (Truncated.HomotopyCategory.homMk (TwoCells.componentEdge
        (f := 𝟙 (sectionsCategory hq f h).underlyingQCat) (g := φ ≫ g)
          η η₀ η₁ (g.hom.app _ z)).toTruncated ≫
      Truncated.HomotopyCategory.homMk ((TwoCells.componentEdge (f := g ≫ φ)
        (g := 𝟙 (sectionsCategory hq f h).underlyingQCat) ε ε₀ ε₁
          z).map g.hom).toTruncated) := by
  refine isIso_comp_of_forall_evalSection hq h _ _ fun k => ?_
  let z' := (evalSection q f (NFin.pt 1) h k).app _ z
  refine ⟨_, _, _, TwoCells.componentEdge (f := 𝟙 (familyQCat hq.1 f (NFin.pt 1))) (g := _)
    adj.unit adj.ι₀_unit adj.ι₁_unit (G.hom.app _ z'),
    (TwoCells.componentEdge (f := _) (g := 𝟙 (familyQCat hq.1 f (NFin.pt 1))) adj.counit
      adj.ι₀_counit adj.ι₁_counit z').map G.hom, ?_, ?_, ?_⟩
  · refine (evalSection_component hη k (g.hom.app _ z)).trans ?_
    exact congrArg (fun y => SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const y) (𝟙 Δ[1]) ≫ adj.unit))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalSection hg k) (op ⦋0⦌)) z)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalSection hg k) (op ⦋1⦌)) _).trans
      (congrArg (G.hom.app _) (evalSection_component hε k z))
  · exact (congrArg IsIso (adj.homotopyCategoryAdjunction.right_triangle_components
      (Truncated.HomotopyCategory.mk z'))).mpr inferInstance

include hφ hg in
/-- **The unit and the counit act on the sections along which the right adjoint acts, with
bijective transpositions.** -/
theorem exists_counit (hu : adj.unit ≫ proj q f (NFin.pt 1) = fst _ _ ≫ proj q f (NFin.pt 1))
    (hc : adj.counit ≫ proj q f (NFin.pt 1) = fst _ _ ≫ proj q f (NFin.pt 1)) :
    ∃ η ε : (underlying (sectionsCategory hq f h).proj : SSet.{u}) ⊗ Δ[1] ⟶
        (underlying (sectionsCategory hq f h).proj : SSet.{u}),
      K ◁ η ≫ sectionFamily q f (NFin.pt 1) h =
        (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ adj.unit ∧
      K ◁ ε ≫ sectionFamily q f (NFin.pt 1) h =
        (α_ K _ Δ[1]).inv ≫ sectionFamily q f (NFin.pt 1) h ▷ Δ[1] ≫ adj.counit ∧
      HoCat.IsTransposing φ g η ε := by
  let A := (underlying (sectionsCategory hq f h).proj : SSet.{u})
  have h1 : K ◁ (𝟙 A) ≫ sectionFamily q f (NFin.pt 1) h =
      sectionFamily q f (NFin.pt 1) h ≫ 𝟙 _ := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  have h2 : K ◁ (φ.hom ≫ g.hom) ≫ sectionFamily q f (NFin.pt 1) h =
      sectionFamily q f (NFin.pt 1) h ≫ τ.map ≫ G.hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, reassoc_of% hφ]
  have h3 : K ◁ (g.hom ≫ φ.hom) ≫ sectionFamily q f (NFin.pt 1) h =
      sectionFamily q f (NFin.pt 1) h ≫ G.hom ≫ τ.map := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, reassoc_of% hg]
  obtain ⟨η, η₀, η₁, hη⟩ := exists_transformation hq.1 adj.unit adj.ι₀_unit adj.ι₁_unit hu h h1 h2
  obtain ⟨ε, ε₀, ε₁, hε⟩ :=
    exists_transformation hq.1 adj.counit adj.ι₀_counit adj.ι₁_counit hc h h3 h1
  exact ⟨η, ε, hη, hε, HoCat.isTransposing (A := (sectionsCategory hq f h).underlyingQCat)
    (F := φ) (G := g) η ε η₀ η₁ ε₀ ε₁
    (isIso_leftComposite τ G adj hφ hη hε η₀ η₁ ε₀ ε₁)
    (isIso_rightComposite τ G adj hg hη hε η₀ η₁ ε₀ ε₁)⟩

end InfinityCat.familyOver
