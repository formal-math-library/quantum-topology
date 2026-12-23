import Canon.Lemmas.InfinityCat.PresentableTensor.FullParts
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Stable.FullInclusion

/-!
# Equivalences onto full subcategories

A map of quasicategories is an equivalence onto a full subcategory closed under isomorphisms
exactly when its corestriction to its essential image is an equivalence.  These maps are closed
under composition and natural equivalence and contain the equivalences and the full inclusions
with image closed under isomorphisms; postcomposition with one is one.

See more: Lurie, *Higher topos theory*, Definition 1.2.10.1 and Section 1.2.11.

## Main definitions

* `InfinityCat.imageClosure f`: the objects isomorphic to values of `f`.
* `InfinityCat.IsFullEmbedding f`: `f` is an equivalence onto its essential image.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {A K X Y : SSet.{u}}

/-- The objects isomorphic, in the homotopy category, to a value of `f`. -/
def imageClosure (f : A ⟶ X) : Set (X _⦋0⦌) :=
  {y | ∃ a, X.VertexIso (f.app _ a) y}

/-- The values of `f` lie in its essential image. -/
theorem app_mem_imageClosure (f : A ⟶ X) (a : A _⦋0⦌) : f.app _ a ∈ imageClosure f :=
  ⟨a, ⟨Iso.refl _⟩⟩

/-- The essential image is closed under isomorphisms. -/
theorem mem_imageClosure_of_vertexIso {f : A ⟶ X} {y z : X _⦋0⦌} (h : X.VertexIso y z)
    (hy : y ∈ imageClosure f) : z ∈ imageClosure f :=
  let ⟨a, ⟨m⟩⟩ := hy
  ⟨a, ⟨m ≪≫ h.some⟩⟩

/-- A map, as a map to the full subcategory on its essential image. -/
def toImageClosure (f : A ⟶ X) :
    A ⟶ (fullSubcomplex X (imageClosure f) : SSet.{u}) :=
  Subcomplex.lift f (range_le_fullSubcomplex _ (app_mem_imageClosure f))

/-- The map to the essential image followed by the inclusion. -/
theorem toImageClosure_ι (f : A ⟶ X) :
    toImageClosure f ≫ (fullSubcomplex X (imageClosure f)).ι = f :=
  Subcomplex.lift_ι _ _

/-- A map of quasicategories is a full embedding when it is an equivalence onto the full
subcategory on its essential image. -/
def IsFullEmbedding (f : A ⟶ X) : Prop :=
  IsEquivalence (toImageClosure f)

/-- An equivalence onto a full subcategory closed under isomorphisms is a full embedding, and
that subcategory is its essential image. -/
theorem isFullEmbedding_of_lift {f : A ⟶ X} {Q : Set (X _⦋0⦌)}
    (hQ : ∀ a b, X.VertexIso a b → a ∈ Q → b ∈ Q)
    {r : A ⟶ (fullSubcomplex X Q : SSet.{u})} (hr : r ≫ (fullSubcomplex X Q).ι = f)
    (h : IsEquivalence r) : IsFullEmbedding f ∧ imageClosure f = Q := by
  obtain ⟨_, _, G, h₁, h₂⟩ := id h
  have himage : imageClosure f = Q := by
    ext v
    refine ⟨fun ⟨a, ha⟩ => hQ _ _ ha ?_, fun hv => ?_⟩
    · rw [← hr]
      exact (vertex_mem_fullSubcomplex_iff _).1 (r.app _ a).2
    · let v' : (fullSubcomplex X Q : SSet.{u}) _⦋0⦌ :=
        ⟨v, (vertex_mem_fullSubcomplex_iff _).2 hv⟩
      have hv' := nonempty_hoIso_map (fullSubcomplex X Q).ι
        (vertexIso_app_of_areNaturallyEquivalent h₂ v')
      refine ⟨G.app _ v', ?_⟩
      rw [← hr]
      exact hv'
  subst himage
  have e : toImageClosure f = r := by
    rw [← cancel_mono (fullSubcomplex X (imageClosure f)).ι, hr, toImageClosure_ι]
  exact ⟨by rwa [IsFullEmbedding, e], rfl⟩

/-- A full inclusion of quasicategories with image closed under isomorphisms is a full
embedding. -/
theorem isFullEmbedding_of_isFullInclusion [Quasicategory X] {i : A ⟶ X}
    (hi : SSet.IsFullInclusion i) (hc : ∀ a b, X.VertexIso (i.app _ a) b → ∃ a', i.app _ a' = b) :
    IsFullEmbedding i ∧ imageClosure i = Set.range (i.app (op ⦋0⦌)) := by
  let Q : Set (X _⦋0⦌) := Set.range (i.app (op ⦋0⦌))
  let r : A ⟶ (fullSubcomplex X Q : SSet.{u}) :=
    Subcomplex.lift i (range_le_fullSubcomplex _ fun a => ⟨a, rfl⟩)
  have hr : r ≫ (fullSubcomplex X Q).ι = i := Subcomplex.lift_ι _ _
  obtain ⟨g, hg⟩ := hi.exists_lift (fullSubcomplex X Q).ι fun t =>
    (vertex_mem_fullSubcomplex_iff _).1 t.2
  have := hi.mono
  have h₁ : r ≫ g = 𝟙 A := by
    rw [← cancel_mono i, Category.assoc, hg, hr, Category.id_comp]
  have h₂ : g ≫ r = 𝟙 _ := by
    rw [← cancel_mono (fullSubcomplex X Q).ι, Category.assoc, hr, hg, Category.id_comp]
  have : IsIso r := ⟨g, h₁, h₂⟩
  have : Quasicategory A := quasicategory_of_iso (asIso r).symm
  refine isFullEmbedding_of_lift (Q := Q) ?_ hr (isEquivalence_of_isIso r)
  rintro a b hab ⟨a₀, rfl⟩
  exact hc a₀ b hab

/-- An equivalence is a full embedding with every object in its essential image. -/
theorem IsEquivalence.isFullEmbedding {f : A ⟶ X} (h : IsEquivalence f) :
    IsFullEmbedding f ∧ imageClosure f = Set.univ := by
  have : Quasicategory X := h.2.1
  have : Quasicategory A := h.1
  let e : X ⟶ (fullSubcomplex X Set.univ : SSet.{u}) :=
    Subcomplex.lift (𝟙 X) (fun _ _ _ _ => trivial)
  have he : e ≫ (fullSubcomplex X Set.univ).ι = 𝟙 X := Subcomplex.lift_ι _ _
  have : IsIso e := ⟨(fullSubcomplex X Set.univ).ι, he, by
    rw [← cancel_mono (fullSubcomplex X Set.univ).ι, Category.assoc, he, Category.comp_id,
      Category.id_comp]⟩
  exact isFullEmbedding_of_lift (fun _ _ _ _ => Set.mem_univ _)
    (r := f ≫ e) (by rw [Category.assoc, he, Category.comp_id])
    (h.comp (isEquivalence_of_isIso e))

/-- Full embeddings compose; the essential image of the composite consists of the images of the
essential image of the first map. -/
theorem IsFullEmbedding.comp [Quasicategory Y] {f : A ⟶ X} {g : X ⟶ Y} (hf : IsFullEmbedding f)
    (hg : IsFullEmbedding g) : IsFullEmbedding (f ≫ g) := by
  have hX : Quasicategory X := hg.1
  obtain ⟨_, _, G, h₁, -⟩ := id hg
  let Y' : SSet.{u} := (fullSubcomplex Y (imageClosure g) : SSet.{u})
  -- the part of the essential image of `g` that comes from that of `f`
  let R : Set (Y' _⦋0⦌) := {y | y.1 ∈ imageClosure (f ≫ g)}
  have hR : ∀ a b, Y'.VertexIso a b → a ∈ R → b ∈ R := fun a b hab ha =>
    mem_imageClosure_of_vertexIso (nonempty_hoIso_map (fullSubcomplex Y _).ι hab) ha
  have hP : ∀ x, x ∈ imageClosure f ↔ (toImageClosure g).app _ x ∈ R := fun x => by
    refine ⟨fun ⟨a, ha⟩ => ⟨a, nonempty_hoIso_map g ha⟩, fun ⟨a, ha⟩ => ⟨a, ?_⟩⟩
    have e : Y'.VertexIso ((toImageClosure g).app _ (f.app _ a))
        ((toImageClosure g).app _ x) := vertexIso_fullSubcomplex ha
    exact ⟨(vertexIso_app_of_areNaturallyEquivalent h₁ (f.app _ a)).some ≪≫
      (nonempty_hoIso_map G e).some ≪≫
        (vertexIso_app_of_areNaturallyEquivalent h₁ x).some.symm⟩
  obtain ⟨g', hg', hg'e⟩ := exists_isEquivalence_restrict_of_iff hg hP hR
  -- the iterated full subcategory is the full subcategory on the composite image
  let Z : SSet.{u} := (fullSubcomplex Y' R : SSet.{u})
  let Z' : SSet.{u} := (fullSubcomplex Y (imageClosure (f ≫ g)) : SSet.{u})
  let j : Z ⟶ Z' := Subcomplex.lift ((fullSubcomplex Y' R).ι ≫ (fullSubcomplex Y _).ι)
    (range_le_fullSubcomplex _ fun z => (vertex_mem_fullSubcomplex_iff (X := Y') _).1 z.2)
  have hj : j ≫ (fullSubcomplex Y (imageClosure (f ≫ g))).ι =
      (fullSubcomplex Y' R).ι ≫ (fullSubcomplex Y (imageClosure g)).ι :=
    Subcomplex.lift_ι _ _
  have hsub : ∀ y, y ∈ imageClosure (f ≫ g) → y ∈ imageClosure g :=
    fun y ⟨a, ha⟩ => ⟨f.app _ a, ha⟩
  let k₀ : Z' ⟶ Y' := Subcomplex.lift (fullSubcomplex Y (imageClosure (f ≫ g))).ι
    (range_le_fullSubcomplex _ fun z => hsub _ ((vertex_mem_fullSubcomplex_iff _).1 z.2))
  let k : Z' ⟶ Z := Subcomplex.lift k₀
    (range_le_fullSubcomplex _ fun z => (vertex_mem_fullSubcomplex_iff _).1 z.2)
  have hk : k ≫ (fullSubcomplex Y' R).ι ≫ (fullSubcomplex Y (imageClosure g)).ι =
      (fullSubcomplex Y (imageClosure (f ≫ g))).ι := by
    rw [← Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι]
  have : IsIso j := ⟨k, by
    rw [← cancel_mono (fullSubcomplex Y' R).ι, ← cancel_mono (fullSubcomplex Y (imageClosure g)).ι,
      Category.assoc, Category.assoc, hk, hj, Category.id_comp], by
    rw [← cancel_mono (fullSubcomplex Y (imageClosure (f ≫ g))).ι, Category.assoc, hj, hk,
      Category.id_comp]⟩
  refine (isFullEmbedding_of_lift (fun _ _ => mem_imageClosure_of_vertexIso)
    (r := toImageClosure f ≫ g' ≫ j) ?_
    (IsEquivalence.comp hf (hg'e.comp (isEquivalence_of_isIso j)))).1
  rw [Category.assoc, Category.assoc, hj, reassoc_of% hg', toImageClosure_ι,
    reassoc_of% (toImageClosure_ι f)]

/-- Naturally equivalent maps have the same essential image. -/
theorem imageClosure_congr {f g : A ⟶ X} (h : NatEquiv f g) :
    imageClosure f = imageClosure g := by
  ext y
  have e := fun a => nonempty_hoIso_app_of_diagramVertex h a
  exact ⟨fun ⟨a, ⟨m⟩⟩ => ⟨a, ⟨(e a).some.symm ≪≫ m⟩⟩,
    fun ⟨a, ⟨m⟩⟩ => ⟨a, ⟨(e a).some ≪≫ m⟩⟩⟩

/-- A map naturally equivalent to a full embedding is one. -/
theorem IsFullEmbedding.of_natEquiv [Quasicategory X] {f g : A ⟶ X} (hf : IsFullEmbedding f)
    (h : NatEquiv f g) : IsFullEmbedding g := by
  have : Quasicategory A := hf.1
  let r : A ⟶ (fullSubcomplex X (imageClosure f) : SSet.{u}) :=
    Subcomplex.lift g (range_le_fullSubcomplex _ fun a =>
      imageClosure_congr h ▸ app_mem_imageClosure g a)
  have hr : r ≫ (fullSubcomplex X (imageClosure f)).ι = g := Subcomplex.lift_ι _ _
  refine (isFullEmbedding_of_lift (fun _ _ => mem_imageClosure_of_vertexIso) hr
    (hf.of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_))).1
  rw [toImageClosure_ι, hr]
  exact areNaturallyEquivalent_of_natEquiv h

/-- Postcomposition with a full embedding is a full embedding. -/
theorem IsFullEmbedding.ihom_map [Quasicategory X] (K : SSet.{u}) {f : A ⟶ X}
    (hf : IsFullEmbedding f) : IsFullEmbedding ((ihom K).map f) := by
  rw [← toImageClosure_ι f, Functor.map_comp]
  refine (IsEquivalence.ihom_map hf K).isFullEmbedding.1.comp
    (isFullEmbedding_of_isFullInclusion
      ((SSet.isFullInclusion_infinityCat_fullSubcomplex _).ihom K) ?_).1
  intro v w hvw
  obtain ⟨g, hg⟩ := (SSet.isFullInclusion_infinityCat_fullSubcomplex (imageClosure f)).exists_lift
    (homOfVertex w) fun k => by
      refine ⟨⟨(homOfVertex w).app _ k, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, rfl⟩
      refine mem_imageClosure_of_vertexIso
        (nonempty_hoIso_app_of_diagramVertex (F := homOfVertex v ≫ (fullSubcomplex X _).ι)
          (F' := homOfVertex w) ?_ k)
        ((vertex_mem_fullSubcomplex_iff _).1 ((homOfVertex v).app _ k).2)
      rw [diagramVertex_homOfVertex_eq]
      have e : diagramVertex (homOfVertex v ≫ (fullSubcomplex X (imageClosure f)).ι) =
          ((ihom K).map (fullSubcomplex X (imageClosure f)).ι).app _ v := by
        rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq]
      rw [← e] at hvw
      exact hvw
  exact ⟨diagramVertex g, by rw [ihom_map_app_diagramVertex, hg, diagramVertex_homOfVertex_eq]⟩

/-- A map between the sources of two full embeddings over which it commutes up to natural
equivalence is an equivalence, provided that the image of the second is inside that of the
first. -/
theorem IsFullEmbedding.isEquivalence_of_le [Quasicategory X] {B : SSet.{u}} {a : A ⟶ X}
    {b : B ⟶ X} {t : A ⟶ B} (ha : IsFullEmbedding a) (hb : IsFullEmbedding b)
    (h : NatEquiv a (t ≫ b)) (hle : imageClosure b ⊆ imageClosure a) : IsEquivalence t := by
  have : Quasicategory A := ha.1
  let r : B ⟶ (fullSubcomplex X (imageClosure a) : SSet.{u}) :=
    Subcomplex.lift b (range_le_fullSubcomplex _ fun y => hle (app_mem_imageClosure b y))
  have hr : r ≫ (fullSubcomplex X (imageClosure a)).ι = b := Subcomplex.lift_ι _ _
  have heq : imageClosure a = imageClosure b := by
    refine Set.Subset.antisymm (fun v ⟨x, hv⟩ => ⟨t.app _ x, ?_⟩) hle
    exact ⟨(nonempty_hoIso_app_of_diagramVertex h x).some.symm ≪≫ hv.some⟩
  have key : ∀ {Q : Set (X _⦋0⦌)} (q : B ⟶ (fullSubcomplex X Q : SSet.{u})),
      Q = imageClosure b → q ≫ (fullSubcomplex X Q).ι = b → IsEquivalence q := by
    rintro Q q rfl hq
    have e : q = toImageClosure b := by
      rw [← cancel_mono (fullSubcomplex X (imageClosure b)).ι, hq, toImageClosure_ι]
    exact e ▸ hb
  refine isEquivalence_of_comparison ha (key r heq hr) (areNaturallyEquivalent_of_natEquiv ?_)
  rwa [toImageClosure_ι, hr]

/-- A map with all its values in the essential image of a full embedding lifts along it, up to
natural equivalence. -/
theorem IsFullEmbedding.exists_lift [Quasicategory X] {B : SSet.{u}} {f : A ⟶ X}
    (hf : IsFullEmbedding f) {g : B ⟶ X} (hg : ∀ b, g.app _ b ∈ imageClosure f) :
    ∃ g' : B ⟶ A, NatEquiv (g' ≫ f) g := by
  have : Quasicategory A := hf.1
  obtain ⟨_, _, G, -, h₂⟩ := id hf
  let ĝ : B ⟶ (fullSubcomplex X (imageClosure f) : SSet.{u}) :=
    Subcomplex.lift g (range_le_fullSubcomplex _ hg)
  refine ⟨ĝ ≫ G, ?_⟩
  have h := natEquiv_comp_left ĝ
    (natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent h₂) (fullSubcomplex X _).ι)
  rw [Category.assoc, toImageClosure_ι, Category.id_comp, Subcomplex.lift_ι] at h
  rwa [Category.assoc]

/-- A full embedding reflects isomorphism of objects. -/
theorem IsFullEmbedding.vertexIso_of_app [Quasicategory X] {f : A ⟶ X} (hf : IsFullEmbedding f)
    {a b : A _⦋0⦌} (h : X.VertexIso (f.app _ a) (f.app _ b)) : A.VertexIso a b := by
  have : Quasicategory A := hf.1
  obtain ⟨_, _, G, h₁, -⟩ := id hf
  have e : (fullSubcomplex X (imageClosure f) : SSet.{u}).VertexIso
      ((toImageClosure f).app _ a) ((toImageClosure f).app _ b) := vertexIso_fullSubcomplex h
  exact ⟨(vertexIso_app_of_areNaturallyEquivalent h₁ a).some ≪≫ (nonempty_hoIso_map G e).some ≪≫
    (vertexIso_app_of_areNaturallyEquivalent h₁ b).some.symm⟩

end InfinityCat
