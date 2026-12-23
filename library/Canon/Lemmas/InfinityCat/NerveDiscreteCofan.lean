import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.FunctorChainClasses
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.StrictArrows

/-!
# Coproducts in a category equivalent to a full subcategory of a quasicategory

Let a category be equivalent, by a map `m` from its nerve, to the full subcategory of a
quasicategory on a set `P` of objects.  Then it is a full subcategory of the homotopy category.
So a coproduct in it goes to a colimit cocone, as soon as the discrete diagram of its summands
has a colimit cocone with vertex in `P`.

## Main results

* `InfinityCat.full_nerveClasses`, `InfinityCat.faithful_nerveClasses`.
* `InfinityCat.isColimitCocone_transformationHomotopy_of_discrete`.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

section Reflect

variable {A : Type u} [Category.{v} A] {H : Type*} [Category H] (G : A ⥤ H) [G.Full] [G.Faithful]

/-- A fully faithful functor carries a coproduct to one, when the images of the summands have
a coproduct isomorphic to an image. -/
theorem nonempty_isColimit_cofan_of_fullyFaithful {S : Type w} {X : S → A} {Y : A}
    {i : ∀ s, X s ⟶ Y} (hY : IsColimit (Cofan.mk Y i)) {Z : S → H} (a : ∀ s, G.obj (X s) ≅ Z s)
    {T : H} {l : ∀ s, Z s ⟶ T} (hT : IsColimit (Cofan.mk T l)) {Q : A} (e : T ≅ G.obj Q) :
    Nonempty (IsColimit (Cofan.mk (G.obj Y) fun s => (a s).inv ≫ G.map (i s))) := by
  let v : Y ⟶ Q := Cofan.IsColimit.desc hY fun s => G.preimage ((a s).hom ≫ l s ≫ e.hom)
  let r : T ⟶ G.obj Y := Cofan.IsColimit.desc hT fun s => (a s).inv ≫ G.map (i s)
  have hv : ∀ s, i s ≫ v = G.preimage ((a s).hom ≫ l s ≫ e.hom) := fun s =>
    Cofan.IsColimit.fac hY _ s
  have hr : ∀ s, l s ≫ r = (a s).inv ≫ G.map (i s) := fun s => Cofan.IsColimit.fac hT _ s
  have hv' : ∀ s, G.map (i s) ≫ G.map v = (a s).hom ≫ l s ≫ e.hom := fun s => by
    rw [← G.map_comp, hv, G.map_preimage]
  have h₁ : r ≫ G.map v ≫ e.inv = 𝟙 T := Cofan.IsColimit.hom_ext hT _ _ fun s => by
    change l s ≫ _ = l s ≫ _
    rw [← Category.assoc, hr, Category.assoc, ← Category.assoc (G.map _), hv']
    simp
  have h₂ : v ≫ G.preimage (e.inv ≫ r) = 𝟙 Y := Cofan.IsColimit.hom_ext hY _ _ fun s => by
    change i s ≫ _ = i s ≫ _
    refine G.map_injective ?_
    rw [G.map_comp, G.map_comp, G.map_preimage, ← Category.assoc, hv', Category.comp_id]
    simp [hr]
  refine ⟨hT.ofIsoColimit (Cocone.ext ⟨r, G.map v ≫ e.inv, h₁, ?_⟩ fun s => hr s.as)⟩
  have h := congrArg G.map h₂
  rw [G.map_comp, G.map_preimage, G.map_id] at h
  rwa [Category.assoc]

end Reflect

section Nerve

variable {A : Type u} [Category.{v} A] {C : SSet.{max u v}}

variable [Quasicategory C] {P : Set (C _⦋0⦌)}
  {m : (nerve A : SSet.{max u v}) ⟶ (fullSubcomplex C P : SSet.{max u v})} (hm : IsEquivalence m)

include hm

/-- An equivalence onto a full subcategory is full into the homotopy category. -/
theorem full_nerveClasses : (nerveClasses (m ≫ (fullSubcomplex C P).ι)).Full where
  map_surjective {a b} g := by
    have : (Truncated.mapHomotopyCategory ((truncation 2).map m)).IsEquivalence :=
      isEquivalence_hoFunctor_map hm
    have := full_mapHomotopyCategory_ι P
    have : Quasicategory (nerve A : SSet.{max u v}) := hm.1
    obtain ⟨g', hg'⟩ := (Truncated.mapHomotopyCategory
      ((truncation 2).map (fullSubcomplex C P).ι)).map_surjective
        (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (fullSubcomplex C P : SSet))
          (m.app (op ⦋0⦌) (nerveEquiv.symm a)))
        (Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (fullSubcomplex C P : SSet))
          (m.app (op ⦋0⦌) (nerveEquiv.symm b))) g
    obtain ⟨g'', hg''⟩ := (Truncated.mapHomotopyCategory ((truncation 2).map m)).map_surjective
      (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (nerve A)) (nerveEquiv.symm a))
      (Y := Truncated.HomotopyCategory.mk (nerveEquiv.symm b)) g'
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq g''
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective d
    refine ⟨f, ?_⟩
    rw [← hg', ← hg'']
    rfl

/-- An equivalence onto a full subcategory is faithful into the homotopy category. -/
theorem faithful_nerveClasses : (nerveClasses (m ≫ (fullSubcomplex C P).ι)).Faithful where
  map_injective {a b f g} h := by
    have : (Truncated.mapHomotopyCategory ((truncation 2).map m)).IsEquivalence :=
      isEquivalence_hoFunctor_map hm
    have : Quasicategory (nerve A : SSet.{max u v}) := hm.1
    have h' : Truncated.HomotopyCategory.homMk (V := (truncation 2).obj (nerve A))
        (nerve.edgeMk f).toTruncated =
          Truncated.HomotopyCategory.homMk (nerve.edgeMk g).toTruncated :=
      (Truncated.mapHomotopyCategory ((truncation 2).map m)).map_injective
        (homMk_eq_of_map_ι_eq (e := (nerve.edgeMk f).map m) (e' := (nerve.edgeMk g).map m) h)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (nerve.edgeMk f) (nerve.edgeMk (𝟙 b))
      (nerve.edgeMk g)).2 (by
        rw [h', nerve.edgeMk_id]
        exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
          (V := (truncation 2).obj (nerve A)) _)).trans (Category.comp_id _))
    simpa using (nerve.nonempty_compStruct_iff _ _ _).1 ⟨s⟩

omit [Quasicategory C] in
/-- An equivalence onto a full subcategory reaches all its objects up to isomorphism. -/
theorem exists_iso_nerveClasses {x : C _⦋0⦌} (hx : x ∈ P) :
    ∃ a : A, Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x ≅
      (nerveClasses (m ≫ (fullSubcomplex C P).ι)).obj a) := by
  have : (Truncated.mapHomotopyCategory ((truncation 2).map m)).IsEquivalence :=
    isEquivalence_hoFunctor_map hm
  let L := Truncated.mapHomotopyCategory ((truncation 2).map m)
  let x' := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (fullSubcomplex C P : SSet))
    (⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩ : (fullSubcomplex C P : SSet.{max u v}) _⦋0⦌)
  obtain ⟨a, ha⟩ := Truncated.HomotopyCategory.mk_surjective (L.objPreimage x')
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  let i := (L.objObjPreimageIso x').symm.trans (eqToIso (congrArg L.obj ha.symm))
  exact ⟨a, ⟨((Truncated.mapHomotopyCategory ((truncation 2).map
    (fullSubcomplex C P).ι)).mapIso i :)⟩⟩

end Nerve

section Discrete

variable {L : Type (u + 1)} [Category.{0} L]

/-- The nerve of a category with identities alone is the discrete simplicial set on its
objects. -/
theorem exists_iso_sset_nerve (hL : ∀ {a b : L} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h) :
    ∃ e : DiscreteDiagram.sset L ≅ (nerve L : SSet.{u + 1}),
      ∀ l : L, e.hom.app (op ⦋0⦌) l = nerveEquiv.symm l := by
  let f : DiscreteDiagram.sset L ⟶ (nerve L : SSet.{u + 1}) :=
    DiscreteDiagram.hom fun l : L => nerveEquiv.symm l
  have : ∀ d, IsIso (f.app d) := fun d => by
    obtain ⟨⟨n⟩⟩ := d
    refine (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun x => ?_⟩
    · exact congrArg (fun y : ComposableArrows L n => y.obj 0) h
    · refine ⟨(x : ComposableArrows L n).obj 0, CategoryTheory.Functor.ext
        (fun i => (hL ((x : ComposableArrows L n).map (homOfLE (Fin.zero_le i)))).1)
        fun i j φ => ?_⟩
      obtain ⟨h, e⟩ := hL ((x : ComposableArrows L n).map φ)
      change 𝟙 _ = _
      rw [e]
      exact ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans h _)).trans
        ((eqToHom_trans _ _).trans (eqToHom_refl (C := L) _ rfl))).symm
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact ⟨asIso f, DiscreteDiagram.hom_app_zero _⟩

/-- Classes of edges with the same simplex differ by the identifications of their ends. -/
theorem homMk_eq_eqToHom_comp {C : SSet.{u}} {a a' b : C _⦋0⦌} (ha : a = a') (e : Edge a b)
    (e' : Edge a' b) (h : e.edge = e'.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg Truncated.HomotopyCategory.mk ha) ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated := by
  subst ha
  obtain rfl := SSet.Edge.ext h
  exact (Category.id_comp _).symm

/-- The edge at an object of the homotopy of a transformation is that of its component. -/
theorem lift_const_transformationHomotopy {A : Type (u + 1)} [Category.{u} A] {C : SSet.{u + 1}}
    (Φ : (nerve A : SSet.{u + 1}) ⟶ C) {F G : L ⥤ A} (α : F ⟶ G) (l : L) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm l)) (𝟙 Δ[1]) ≫
      transformationHomotopy Φ α) = ((nerve.edgeMk (α.app l)).map Φ).edge := by
  refine congrArg (Φ.app _) (ComposableArrows.ext₁ rfl rfl ?_)
  change α.app l ≫ G.map (𝟙 l) = 𝟙 _ ≫ α.app l ≫ 𝟙 _
  simp

variable {A : Type (u + 1)} [Category.{u} A] {C : SSet.{u + 1}} [Quasicategory C]
  {P : Set (C _⦋0⦌)}
  {m : (nerve A : SSet.{u + 1}) ⟶ (fullSubcomplex C P : SSet.{u + 1})}

/-- **Coproducts go to colimit cocones**, along an equivalence onto a full subcategory, when the
discrete diagram of the summands has a colimit cocone with vertex in it. -/
theorem isColimitCocone_transformationHomotopy_of_discrete
    (hL : ∀ {a b : L} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h) (hm : IsEquivalence m)
    {Φ : (nerve A : SSet.{u + 1}) ⟶ C} (hΦ : m ≫ (fullSubcomplex C P).ι = Φ)
    {F : L ⥤ A} {Y : A} (c : F ⟶ (Functor.const L).obj Y) (hc : IsColimit (Cocone.mk Y c))
    (hcol : ∀ p : DiscreteDiagram.sset L ⟶ C, (∀ l, p.app (op ⦋0⦌) l ∈ P) →
      ∃ h x, ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ P) :
    IsColimitCocone (transformationHomotopy Φ c) (Φ.app (op ⦋0⦌) (nerveEquiv.symm Y)) := by
  subst hΦ
  let Φ := m ≫ (fullSubcomplex C P).ι
  obtain ⟨e, he⟩ := exists_iso_sset_nerve hL
  have hF : ∀ l : L, (e.hom ≫ diagramChains F ≫ Φ).app (op ⦋0⦌) l =
      Φ.app (op ⦋0⦌) (nerveEquiv.symm (F.obj l)) := fun l => by
    change Φ.app _ ((diagramChains F).app _ (e.hom.app _ l)) = _
    rw [he]
    exact congrArg (Φ.app _) (ComposableArrows.ext₀ rfl)
  obtain ⟨h, x, h₀, hh, hx⟩ := hcol (e.hom ≫ diagramChains F ≫ Φ) fun l => by
    rw [hF]
    exact (vertex_mem_fullSubcomplex_iff _).1 (m.app (op ⦋0⦌) (nerveEquiv.symm (F.obj l))).2
  let c' := (e.hom ▷ Δ[1]) ≫ transformationHomotopy Φ c
  have c₀ : ι₀ ≫ c' = ι₀ ≫ h := by
    rw [h₀, ι₀_comp_assoc, ι₀_transformationHomotopy]
  have c₁ : ι₁ ≫ c' = SSet.const (Φ.app (op ⦋0⦌) (nerveEquiv.symm Y)) := by
    refine (ι₁_comp_assoc _ _).trans ((congrArg (e.hom ≫ ·)
      ((ι₁_transformationHomotopy Φ c).trans ((congrArg (· ≫ Φ) (diagramChains_const Y)).trans
        (const_comp _ _)))).trans (comp_const _ _))
  suffices IsColimitCocone c' (Φ.app (op ⦋0⦌) (nerveEquiv.symm Y)) by
    have h' := this.iso_comp e.symm
    rwa [Iso.symm_hom, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp] at h'
  refine DiscreteDiagram.isColimitCocone_of_isColimit_cofan hh c₀ c₁ (Nonempty.some ?_)
  have := full_nerveClasses hm
  have := faithful_nerveClasses hm
  obtain ⟨Q, ⟨i⟩⟩ := exists_iso_nerveClasses hm hx
  obtain ⟨hT⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  have hY : IsColimit (Cofan.mk Y c.app) :=
    Cofan.IsColimit.mk _
      (fun t => hc.desc (Cocone.mk t.pt
        { app := t.inj
          naturality := fun a b f => by
            obtain ⟨rfl, rfl⟩ := hL f
            simp }))
      (fun t l => hc.fac _ l)
      fun t g hg => hc.uniq (Cocone.mk t.pt _) g hg
  have ha : ∀ l : L, Φ.app (op ⦋0⦌) (nerveEquiv.symm (F.obj l)) = (ι₀ ≫ h).app (op ⦋0⦌) l :=
      fun l =>
    (hF l).symm.trans (by rw [h₀])
  obtain ⟨hG⟩ := nonempty_isColimit_cofan_of_fullyFaithful
    (nerveClasses (m ≫ (fullSubcomplex C P).ι)) hY
    (fun l => eqToIso (congrArg Truncated.HomotopyCategory.mk (ha l))) hT i
  refine ⟨hG.ofIsoColimit (Cocone.ext (Iso.refl _) fun ⟨l⟩ => ?_)⟩
  refine (Category.comp_id _).trans ?_
  symm
  refine homMk_eq_eqToHom_comp (ha l).symm _ ((nerve.edgeMk (c.app l)).map Φ) ?_
  refine Eq.trans ?_ (lift_const_transformationHomotopy Φ c l)
  refine congrArg SSet.yonedaEquiv ?_
  rw [lift_whiskerRight_assoc, const_comp, he]

end Discrete

end InfinityCat

end
