import Canon.Lemmas.HigherCat.BoundaryLifting
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.InfinityCat.ObjectSubcomplex

/-!
# Restriction between the parts of a family of diagrams

For a family of diagrams of a thin shape and a left fibration over the base, a set of objects of
the shape gives the maps into the fibration from that part of the family, and larger parts
restrict to smaller ones.  Restriction is a trivial fibration when one object starts both parts;
lifting properties of restriction pass to unions.

## Main definitions and results

* `InfinityCat.diagramPart`, `InfinityCat.partInclusion`: the parts and their inclusions.
* `InfinityCat.restr_partInclusion_comp`: restriction is functorial.
* `InfinityCat.rlp_restr_partInclusion`: trivial fibrations.
* `InfinityCat.hasLiftingProperty_restr_union`: lifting and unions.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat.LeftLocalization HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

/-- The product of a left anodyne map with a simplicial set is left anodyne. -/
theorem SSet.leftAnodyne_whiskerRight {X Y : SSet.{w}} {i : X ⟶ Y} (hi : leftAnodyne i)
    (N : SSet.{w}) : leftAnodyne (i ▷ N) := by
  intro E S p hp
  refine ⟨fun {u v} sq => ?_⟩
  let e : ∀ (Z T : SSet.{w}), (Z ⊗ ((⊥ : N.Subcomplex) : SSet.{w}) ⟶ T) := fun Z T =>
    { app := fun _ => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => by ext z; exact z.2.2.elim }
  have he : ∀ {Z T : SSet.{w}} (a b : Z ⊗ ((⊥ : N.Subcomplex) : SSet.{w}) ⟶ T), a = b :=
    fun a b => by
      ext n z
      exact z.2.2.elim
  obtain ⟨L, hL, hLu, -⟩ := hp.exists_lift_pushoutProduct i (⊥ : N.Subcomplex).ι
    (leftAnodyne_pushoutObjObjι' _ hi) v u (e Y E) sq.w (he _ _) (he _ _)
  exact ⟨⟨⟨L, hLu, hL⟩⟩⟩

namespace InfinityCat

variable {I : Type} [SmallCategory I] {N B : SSet.{w}} (G : nerve (AsSmall.{w} I) ⊗ N ⟶ B)
  {Z : Over B} {P Q R : Set I}

/-- The simplices of a family whose objects lie in a set. -/
abbrev familyPart (P : Set I) (N : SSet.{w}) : (nerve (AsSmall.{w} I) ⊗ N).Subcomplex :=
  (objectSubcomplex P).prod ⊤

/-- The part of a family of diagrams at a set of objects. -/
abbrev diagramPart (P : Set I) : Over B :=
  Over.mk ((familyPart P N).ι ≫ G)

/-- Larger sets give larger parts. -/
theorem familyPart_mono (h : P ⊆ Q) : familyPart.{w} P N ≤ familyPart Q N :=
  fun _ _ hx => ⟨fun v => h (hx.1 v), hx.2⟩

/-- The inclusion of parts. -/
def partInclusion (h : P ⊆ Q) : diagramPart G P ⟶ diagramPart G Q :=
  Over.homMk (SSet.Subcomplex.homOfLE (familyPart_mono h))

instance mono_partInclusion (h : P ⊆ Q) : Mono (partInclusion G h).left :=
  (inferInstance : Mono (SSet.Subcomplex.homOfLE (familyPart_mono h)))

/-- Restriction to parts is functorial. -/
theorem restr_partInclusion_comp (h : P ⊆ Q) (h' : Q ⊆ R) :
    restr (partInclusion G h') Z ≫ restr (partInclusion G h) Z =
      restr (partInclusion G (h.trans h')) Z := by
  apply mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, mapOver.whiskerLeft_precomp_ev,
    ← comp_whiskerRight_assoc]
  rfl

/-- Lifting against restriction composes. -/
theorem hasLiftingProperty_restr_trans {A L : SSet.{w}} {i : A ⟶ L} (h : P ⊆ Q) (h' : Q ⊆ R)
    [HasLiftingProperty i (restr (partInclusion G h) Z)]
    [HasLiftingProperty i (restr (partInclusion G h') Z)] :
    HasLiftingProperty i (restr (partInclusion G (h.trans h')) Z) := by
  rw [← restr_partInclusion_comp G h h']
  infer_instance

/-- Lifting against restriction passes from a composite to its second factor when the first is a
trivial fibration. -/
theorem hasLiftingProperty_restr_of_trans {A L : SSet.{w}} {i : A ⟶ L} (h : P ⊆ Q) (h' : Q ⊆ R)
    (hw : (MorphismProperty.monomorphisms SSet.{w}).rlp (restr (partInclusion G h') Z))
    [HasLiftingProperty i (restr (partInclusion G (h.trans h')) Z)] :
    HasLiftingProperty i (restr (partInclusion G h) Z) := by
  have : HasLiftingProperty i (restr (partInclusion G h') Z ≫ restr (partInclusion G h) Z) := by
    rw [restr_partInclusion_comp]
    infer_instance
  exact HigherCat.hasLiftingProperty_of_comp_rlp hw

variable [Quiver.IsThin I]

/-- The vertex of an object times the parameters is left anodyne in the parts it starts. -/
theorem leftAnodyne_vertex_familyPart {z : I} (hz : z ∈ P) (h : ∀ p ∈ P, Nonempty (z ⟶ p))
    (hzP : ({z} : Set I) ⊆ P) :
    leftAnodyne (partInclusion G hzP).left := by
  have hsub : ∀ p ∈ ({z} : Set I), Nonempty (z ⟶ p) := by
    rintro p rfl
    exact ⟨𝟙 _⟩
  let v : (Δ[0] : SSet.{w}) ⟶ (objectSubcomplex ({z} : Set I) : SSet.{w}) :=
    SSet.yonedaEquiv.symm (objectVertex (Set.mem_singleton z))
  have : IsIso v := by
    suffices ∀ n, Function.Bijective (v.app n) from
      have : ∀ n, IsIso (v.app n) := fun n => (isIso_iff_bijective _).2 (this n)
      NatIso.isIso_of_isIso_app _
    intro n
    refine ⟨fun a b _ => ?_, fun x => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
      Subtype.ext ?_⟩⟩
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    · have hx := (mem_objectSubcomplex_iff x.1).1 x.2
      have : Quiver.IsThin (AsSmall.{w} I) := fun _ _ =>
        ⟨fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩
      refine nerve.ext_of_isThin (funext fun i => ?_)
      exact congrArg AsSmall.up.obj (Set.mem_singleton_iff.1 (hx i)).symm
  let j : (objectSubcomplex ({z} : Set I) : SSet.{w}) ⟶ (objectSubcomplex P : SSet.{w}) :=
    SSet.Subcomplex.homOfLE fun _ _ hx v => hzP (hx v)
  have hj : leftAnodyne j := by
    have e : j = inv v ≫ SSet.yonedaEquiv.symm (objectVertex hz) := by
      rw [IsIso.eq_inv_comp]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [e]
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.llp_of_isIso _ _)
      (leftAnodyne_objectSubcomplex hz h)
  have e : (partInclusion G hzP).left =
      ((SSet.Subcomplex.prodIso _ _).hom ≫ j ▷ _) ≫ (SSet.Subcomplex.prodIso _ _).inv := by
    ext n x
    rfl
  rw [e]
  exact MorphismProperty.comp_mem _ _ _
    (MorphismProperty.comp_mem _ _ _ (MorphismProperty.llp_of_isIso _ _)
      (SSet.leftAnodyne_whiskerRight hj _)) (MorphismProperty.llp_of_isIso _ _)

/-- **Restriction between parts which start at one object is a trivial fibration.** -/
theorem rlp_restr_partInclusion (hZ : leftFibrations Z.hom) {z : I} (hz : z ∈ P) (hPQ : P ⊆ Q)
    (h : ∀ q ∈ Q, Nonempty (z ⟶ q)) :
    (MorphismProperty.monomorphisms SSet.{w}).rlp (restr (partInclusion G hPQ) Z) := by
  intro A L i (_ : Mono i)
  have hzP : ({z} : Set I) ⊆ P := Set.singleton_subset_iff.2 hz
  have hg := restricts_of_leftAnodyne (partInclusion G hzP)
    (leftAnodyne_vertex_familyPart G hz (fun p hp => h p (hPQ hp)) hzP) hZ
  have hfg := restricts_of_leftAnodyne (partInclusion G (hzP.trans hPQ))
    (leftAnodyne_vertex_familyPart G (hPQ hz) h (hzP.trans hPQ)) hZ
  have : Fibration (restr (partInclusion G hPQ) Z) := hZ.fibration_precomp _ _
  have : HasLiftingProperty i (restr (partInclusion G hPQ) Z ≫ restr (partInclusion G hzP) Z) := by
    rw [restr_partInclusion_comp]
    exact hfg i (MorphismProperty.monomorphisms.infer_property i)
  exact HigherCat.hasLiftingProperty_of_comp_of_rlp hg

omit [Quiver.IsThin I] in
/-- The maps out of the union of two parts are the fibre product of those out of each. -/
theorem isPullback_restr_union (hR : ∀ d (x : (nerve (AsSmall.{w} I)).obj d),
      x ∈ (objectSubcomplex R).obj d → x ∈ (objectSubcomplex P).obj d ∨
        x ∈ (objectSubcomplex Q).obj d)
    (hP : P ⊆ R) (hQ : Q ⊆ R) :
    IsPullback (restr (partInclusion G hP) Z) (restr (partInclusion G hQ) Z)
      (restr (partInclusion G (Set.inter_subset_left : P ∩ Q ⊆ P)) Z)
      (restr (partInclusion G (Set.inter_subset_right : P ∩ Q ⊆ Q)) Z) := by
  let L : SSet.{w} := (familyPart R N : SSet.{w})
  let A : L.Subcomplex := (familyPart P N).preimage (familyPart R N).ι
  let A' : L.Subcomplex := (familyPart Q N).preimage (familyPart R N).ι
  have hAB : A ⊔ A' = ⊤ := top_unique fun d x _ => (hR d x.1.1 x.2.1).imp
    (fun h => ⟨h, x.2.2⟩) fun h => ⟨h, x.2.2⟩
  let e : ∀ {S : Set I}, S ⊆ R → ((familyPart S N : SSet.{w}) ≅
      (((familyPart S N).preimage (familyPart R N).ι : L.Subcomplex) : SSet.{w})) := fun hS =>
    { hom := { app := fun _ => ↾fun x => ⟨⟨x.1, familyPart_mono hS _ x.2⟩, x.2⟩
               naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => ↾fun x => ⟨x.1.1, x.2⟩
               naturality := fun _ _ _ => rfl } }
  let eI : (familyPart (P ∩ Q) N : SSet.{w}) ≅ ((A ⊓ A' : L.Subcomplex) : SSet.{w}) :=
    { hom := { app := fun _ => ↾fun x => ⟨⟨x.1, familyPart_mono (fun _ h => hP h.1) _ x.2⟩,
                 familyPart_mono Set.inter_subset_left _ x.2,
                 familyPart_mono Set.inter_subset_right _ x.2⟩
               naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => ↾fun x => ⟨x.1.1, fun v => ⟨x.2.1.1 v, x.2.2.1 v⟩, x.2.1.2⟩
               naturality := fun _ _ _ => rfl } }
  have sq := mapOver.isPullback_precomp_union Z.hom ((familyPart R N).ι ≫ G) hAB rfl rfl
  let u : ∀ {S T : SSet.{w}} (t : S ≅ T) {p : S ⟶ B} {q : T ⟶ B} (_ : t.hom ≫ q = p),
      mapOver q Z.hom ≅ mapOver p Z.hom := fun t p q hpq =>
    { hom := mapOver.precomp t.hom hpq Z.hom
      inv := mapOver.precomp t.inv (by rw [← hpq, t.inv_hom_id_assoc]) Z.hom
      hom_inv_id := mapOver.hom_ext _ _ (by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
          whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc,
          t.inv_hom_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
          Category.id_comp])
      inv_hom_id := mapOver.hom_ext _ _ (by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_precomp_ev,
          whisker_exchange_assoc, mapOver.whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc,
          t.hom_inv_id, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
          Category.id_comp]) }
  refine sq.of_iso (Iso.refl _) (u (e hP) rfl) (u (e hQ) rfl) (u eI rfl) ?_ ?_ ?_ ?_ <;>
    refine mapOver.hom_ext _ _ ?_ <;>
    simp only [MonoidalCategory.whiskerLeft_comp_assoc, Iso.refl_hom, Category.id_comp, u,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc] <;>
    rfl

omit [Quiver.IsThin I] in
/-- Lifting against restriction to a part passes to the union with another. -/
theorem hasLiftingProperty_restr_union (hR : ∀ d (x : (nerve (AsSmall.{w} I)).obj d),
      x ∈ (objectSubcomplex R).obj d → x ∈ (objectSubcomplex P).obj d ∨
        x ∈ (objectSubcomplex Q).obj d)
    (hP : P ⊆ R) (hQ : Q ⊆ R) {A L : SSet.{w}} (i : A ⟶ L)
    [HasLiftingProperty i (restr (partInclusion G (Set.inter_subset_left : P ∩ Q ⊆ P)) Z)] :
    HasLiftingProperty i (restr (partInclusion G hQ) Z) :=
  (isPullback_restr_union G hR hP hQ).hasLiftingProperty i

end InfinityCat

end
