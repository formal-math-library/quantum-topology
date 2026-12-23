import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.SpacesNerve.TwoPoints

/-!
# Preserving initial objects does not make a functor a suspension spectrum functor

The functor out of spaces with the zero spectrum at the empty space and a sphere spectrum at every
other space preserves initial objects and has the right value at the point.  It does not preserve
the coproduct of two points: a colimit cocone of two identities would make any two maps out of
the sphere spectrum homotopic.  The infinite loop space of a sphere spectrum has two different
classes of points.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_preservesInitial_not_preservesSmallColimits`.
* `FoundationalLemmas.SigmaInfinity.exists_two_classes_of_isUniversalArrow`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

open InfinityFoundations (spectra omegaInfinity)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- Whether a set has an element, as one of two ordered values. -/
def inhabitation : Type u ⥤ ULift.{u + 1} (Fin 2) where
  obj T := open Classical in ⟨if Nonempty T then 1 else 0⟩
  map {T T'} f := homOfLE <| by
    change (_ : Fin 2) ≤ _
    by_cases h : Nonempty T
    · rw [if_pos h, if_pos (h.map f)]
    · rw [if_neg h]
      exact Fin.zero_le _

/-- The two values of whether a space has a point. -/
def inhabitationMap : infinityCategoryOfSpaces.{u} ⟶ nerve (ULift.{u + 1} (Fin 2)) :=
  componentsMap ≫
    { app := fun _ => ↾fun x => x ⋙ inhabitation
      naturality := fun _ _ _ => rfl }

/-- One of the two values, as a vertex. -/
def valueVertex (i : Fin 2) : (nerve (ULift.{u + 1} (Fin 2))) _⦋0⦌ :=
  nerveEquiv.symm (ULift.up i)

/-- The set of components of a vertex of spaces. -/
abbrev componentsAt (x : infinityCategoryOfSpaces.{u} _⦋0⦌) : Type u :=
  nerveEquiv (componentsMap.app _ x)

/-- An edge of spaces carries components to components. -/
theorem nonempty_componentsAt {x y : infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y)
    (hx : Nonempty (componentsAt x)) : Nonempty (componentsAt y) :=
  hx.map (nerve.homEquiv (e.map componentsMap.{u}))

/-- The point has a component. -/
theorem nonempty_componentsAt_point : Nonempty (componentsAt kanComplexNerve.point.{u}) :=
  ⟨π₀.mk (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)⟩

/-- An initial space has no component. -/
theorem isEmpty_componentsAt_of_isHomInitial {x : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (hx : IsHomInitial infinityCategoryOfSpaces.{u} x) : IsEmpty (componentsAt x) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨e⟩ := (isStronglyInitial_of_isHomInitial hx).nonempty_edge
    (discreteMap.app _ (nerveEquiv.symm (PEmpty.{u + 1} : Type u)))
  refine ⟨fun t => ?_⟩
  obtain ⟨t'⟩ := nonempty_componentsAt e ⟨t⟩
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (PEmpty.{u + 1} : Type u)))
    discreteMap_comp_componentsMap.{u}
  exact (componentsConstantIso.hom.app (PEmpty.{u + 1} : Type u)
    (cast (congrArg nerveEquiv h) t')).elim

/-- A space with a component has the upper value. -/
theorem inhabitationMap_app_of_nonempty {x : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (h : Nonempty (componentsAt x)) :
    inhabitationMap.app _ x = valueVertex 1 := by
  refine nerveEquiv.injective ((congrArg ULift.up ?_).trans (Equiv.apply_symm_apply _ _).symm)
  exact if_pos h

/-- A space without components has the lower value. -/
theorem inhabitationMap_app_of_isEmpty {x : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (h : IsEmpty (componentsAt x)) :
    inhabitationMap.app _ x = valueVertex 0 := by
  refine nerveEquiv.injective ((congrArg ULift.up ?_).trans (Equiv.apply_symm_apply _ _).symm)
  exact if_neg (not_nonempty_iff.2 h)

/-- In the nerve of a partial order an edge between equal vertices is degenerate. -/
theorem nerve_edge_eq_σ {P : Type v} [PartialOrder P] {a : (nerve P) _⦋0⦌} (e : Edge a a) :
    e.edge = (nerve P).σ 0 a := by
  refine (congrArg Edge.edge (nerve.homEquiv.injective (Subsingleton.elim (nerve.homEquiv e)
    (nerve.homEquiv (Edge.id a))))).trans rfl

/-- If the legs of a colimit cocone on two vertices are identities, any two maps out of its apex
have one class. -/
theorem homMk_eq_of_isColimitCocone_degenerate {S : Type v} {C : SSet.{v}} [Quasicategory C]
    {h : DiscreteDiagram.sset S ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x)
    (hdeg : ∀ s, yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ h) = C.σ 0 x)
    {s₀ s₁ : (DiscreteDiagram.sset S) _⦋0⦌} (hs : s₀ ≠ s₁) {z : C _⦋0⦌}
    (v v' : Edge x z) :
    Truncated.HomotopyCategory.homMk v.toTruncated =
      Truncated.HomotopyCategory.homMk v'.toTruncated := by
  have hx : ∀ s, (ι₀ ≫ h).app _ s = x := fun s =>
    (δ_one_component h s).symm.trans
      ((congrArg (C.δ 1) (hdeg s)).trans (Edge.id x).src_eq)
  have key : ∀ {a : C _⦋0⦌} (ha : a = x) (l : Edge a x), l.edge = C.σ 0 x →
      ∀ w : Edge x z,
      Truncated.HomotopyCategory.homMk l.toTruncated ≫
          Truncated.HomotopyCategory.homMk w.toTruncated =
        Truncated.HomotopyCategory.homMk (w.ofEq ha.symm rfl).toTruncated := by
    intro a ha l hl w
    subst ha
    rw [SSet.Edge.ext (e := l) (e' := Edge.id a) hl]
    exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  classical
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hh
  let t : Limits.Cofan fun s : (DiscreteDiagram.sset S) _⦋0⦌ =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) ((ι₀ ≫ h).app _ s) :=
    Limits.Cofan.mk (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) z) fun s =>
      Truncated.HomotopyCategory.homMk
        ((if s = s₀ then v else v').ofEq (hx s).symm rfl).toTruncated
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (L.desc t)
  have fac : ∀ s, Truncated.HomotopyCategory.homMk (w.ofEq (hx s).symm rfl).toTruncated =
      Truncated.HomotopyCategory.homMk
        ((if s = s₀ then v else v').ofEq (hx s).symm rfl).toTruncated := fun s =>
    ((key (hx s) (DiscreteDiagram.leg hh s) (hdeg s) w).symm.trans
      (congrArg (_ ≫ ·) hw)).trans (L.fac t ⟨s⟩)
  have back : ∀ {a : C _⦋0⦌} (ha : a = x) {p q : Edge x z},
      Truncated.HomotopyCategory.homMk (p.ofEq ha.symm rfl).toTruncated =
        Truncated.HomotopyCategory.homMk (q.ofEq ha.symm rfl).toTruncated →
      Truncated.HomotopyCategory.homMk p.toTruncated =
        Truncated.HomotopyCategory.homMk q.toTruncated := by
    intro a ha p q
    subst ha
    exact id
  have h₀ := back (hx s₀) (fac s₀)
  have h₁ := back (hx s₁) (fac s₁)
  rw [if_pos rfl] at h₀
  rw [if_neg hs.symm] at h₁
  exact h₀.symm.trans h₁

/-- Preserving initial objects and having a sphere spectrum at the point do not make a functor
preserve small colimits. -/
theorem exists_preservesInitial_not_preservesSmallColimits {S : spectra.{u} _⦋0⦌}
    {e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S)}
    (he : IsUniversalArrow omegaInfinity.{u} e) :
    ∃ F : infinityCategoryOfSpaces.{u} ⟶ spectra.{u},
      (∀ x, IsHomInitial infinityCategoryOfSpaces.{u} x →
        IsHomInitial spectra.{u} (F.app _ x)) ∧
        F.app _ kanComplexNerve.point.{u} = S ∧ ¬ PreservesSmallColimits.{u} F := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have : Quasicategory kanComplexNerve.{u} := SSet.quasicategory_infinityCategoryOfSpaces
  obtain ⟨Z, hZ, -⟩ := InfinityFoundations.exists_isZeroVertex_spectra.{u}
  obtain ⟨g⟩ := (isStronglyInitial_of_isHomInitial hZ.1).nonempty_edge S
  let φ : nerve (ULift.{u + 1} (Fin 2)) ⟶ spectra.{u} :=
    (stdSimplex.isoNerve.{u + 1} 1).inv ≫ yonedaEquiv.symm g.edge
  have hφ : ∀ i, φ.app _ (valueVertex i) =
      (yonedaEquiv.symm g.edge).app _ (stdSimplex.obj₀Equiv.symm i) := fun i => by
    have hi : (stdSimplex.isoNerve.{u + 1} 1).inv.app _ (valueVertex i) =
        stdSimplex.obj₀Equiv.symm i := by
      refine stdSimplex.obj₀Equiv.injective ?_
      rw [Equiv.apply_symm_apply]
      exact stdSimplex.isoNerve_inv_app_apply.{u + 1} (valueVertex.{u} i) 0
    exact congrArg ((yonedaEquiv.symm g.edge).app _) hi
  have h0 : φ.app _ (valueVertex 0) = Z :=
    (hφ 0).trans ((yonedaEquiv_symm_app_vertex_zero _).trans g.src_eq)
  have h1 : φ.app _ (valueVertex 1) = S :=
    (hφ 1).trans ((yonedaEquiv_symm_app_vertex_one _).trans g.tgt_eq)
  let F := inhabitationMap.{u} ≫ φ
  have hS : ∀ {x}, Nonempty (componentsAt x) → F.app _ x = S := fun h =>
    (congrArg (φ.app _) (inhabitationMap_app_of_nonempty h)).trans h1
  refine ⟨F, fun x hx => ?_, hS nonempty_componentsAt_point, fun hF => ?_⟩
  · rw [show F.app _ x = Z from (congrArg (φ.app _) (inhabitationMap_app_of_isEmpty
      (isEmpty_componentsAt_of_isHomInitial hx))).trans h0]
    exact hZ.1
  obtain ⟨c, -, hc⟩ := SpacesTwoPoints.exists_isColimitCocone_twoPoints.{u}
  let i := SpacesNerve.iso.{u}
  have : Quasicategory (SpacesNerve.KanPart.{u} : SSet.{u + 1}) := quasicategory_of_iso i
  have hi : MapsToColimit i.inv c :=
    (InfinityCat.Adjunction.ofIso (C := ⟨_, this⟩) (D := ⟨kanComplexNerve.{u}, ‹_›⟩)
      (ObjectProperty.homMk i.inv) (ObjectProperty.homMk i.hom)
      i.inv_hom_id i.hom_inv_id).mapsToColimit hc
  let c₂ := (coconeSpaceMap i.inv SpacesTwoPoints.pairDiagram.{u}).app _ c
  have hc₂ : SSet.IsColimitCocone c₂ := (mapsToColimit_iff _ _).1 hi
  have hc₃ := isColimitCocone_of_sset ((mapsToColimit_iff _ _).1
    (hF _ (fun _ => inferInstanceAs (Small.{u} (ULift.{u + 1} (Fin 2)))) _ c₂ hc₂))
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at hc₃
  have hpt : ∀ s, (ι₀ ≫ coconeCylinder c₂).app (op ⦋0⦌) s =
      kanComplexNerve.point.{u} := fun s => by
    rw [ι₀_coconeCylinder, comp_app, ConcreteCategory.comp_apply, SSet.const_app_vertex]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) _
  have htgt : ∀ s, Nonempty (componentsAt ((ι₁ ≫ coconeCylinder c₂).app (op ⦋0⦌) s)) :=
    fun s =>
    nonempty_componentsAt (MapEdge.component (coconeCylinder c₂) rfl rfl s)
      ((hpt s).symm ▸ nonempty_componentsAt_point)
  have hapex : ∀ s, Nonempty (componentsAt (coconeApex c₂)) := fun s => by
    have h := htgt s
    rwa [(isColimitCocone_of_sset hc₂).1, SSet.const_app_vertex] at h
  have s : ULift.{u + 1} (Fin 2) := ULift.up 0
  rw [hS (hapex s)] at hc₃
  obtain ⟨E, a, b, hab⟩ := exists_spectrum_two_classes.{u}
  obtain ⟨v, hv⟩ := he.exists_compStruct a
  obtain ⟨v', hv'⟩ := he.exists_compStruct b
  have hvv := homMk_eq_of_isColimitCocone_degenerate hc₃ (fun t => ?_)
    (s₀ := (ULift.up 0 : ULift.{u + 1} (Fin 2))) (s₁ := (ULift.up 1 : ULift.{u + 1} (Fin 2)))
    (fun h => Fin.zero_ne_one (congrArg ULift.down h)) v v'
  · refine hab (((TwoCells.nonempty_compStruct_iff _ _ _).1 hv).symm.trans
      (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 hv')))
    exact congrArg (_ ≫ ·) (congrArg ((hoFunctor.map omegaInfinity.{u}).toFunctor.map) hvv)
  · let d := (MapEdge.component (coconeCylinder c₂) rfl rfl t).map inhabitationMap.{u}
    have hd : d.edge = (nerve (ULift.{u + 1} (Fin 2))).σ 0 (valueVertex 1) :=
      nerve_edge_eq_σ (d.ofEq (inhabitationMap_app_of_nonempty
        ((hpt t).symm ▸ nonempty_componentsAt_point)) (inhabitationMap_app_of_nonempty (htgt t)))
    rw [← Category.assoc, SSet.yonedaEquiv_comp, comp_app, ConcreteCategory.comp_apply]
    have he' : inhabitationMap.{u}.app (op ⦋1⦌)
        (yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ coconeCylinder c₂)) =
          (nerve (ULift.{u + 1} (Fin 2))).σ 0 (valueVertex 1) :=
      (Edge.map_edge _ _).symm.trans hd
    rw [he']
    rw [σ_naturality_apply, h1]

/-- The infinite loop space of a spectrum with a universal arrow from the point has two different
classes of points, so it is not connected. -/
theorem exists_two_classes_of_isUniversalArrow {S : spectra.{u} _⦋0⦌}
    {e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S)}
    (he : IsUniversalArrow omegaInfinity.{u} e) :
    ∃ a b : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S),
      Truncated.HomotopyCategory.homMk a.toTruncated ≠
        Truncated.HomotopyCategory.homMk b.toTruncated := by
  have := InfinityFoundations.quasicategory_spectra.{u}
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨Z, hZ, -⟩ := InfinityFoundations.exists_isZeroVertex_spectra.{u}
  by_contra hone
  push Not at hone
  obtain ⟨g₂⟩ := (isStronglyInitial_of_isHomInitial hZ.1).nonempty_edge S
  obtain ⟨g₁⟩ := (nonempty_hom_of_trivialFibrations_toUnit (hZ.2 S)).elim
    fun v => nonempty_edge_of_homSpace _ _ _ v
  let G₁ := Truncated.HomotopyCategory.homMk g₁.toTruncated
  let G₂ := Truncated.HomotopyCategory.homMk g₂.toTruncated
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (E := spectra.{u}) (G₁ ≫ G₂)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (E := infinityCategoryOfSpaces.{u})
    (Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk (k.map omegaInfinity.{u}).toTruncated)
  have hid : Truncated.HomotopyCategory.homMk k.toTruncated =
      Truncated.HomotopyCategory.homMk (Edge.id S).toTruncated := by
    refine he.homotopic ((TwoCells.nonempty_compStruct_iff _ _ _).2 hf.symm)
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_)
    refine Eq.trans ?_ (hone e f)
    rw [Edge.map_id]
    exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  obtain ⟨E, a, b, hab⟩ := exists_spectrum_two_classes.{u}
  obtain ⟨g, hg⟩ := he.exists_compStruct a
  obtain ⟨g', hg'⟩ := he.exists_compStruct b
  obtain ⟨hu⟩ := nonempty_unique_hom_of_isStronglyInitial (y := E)
    (isStronglyInitial_of_isHomInitial hZ.1)
  have factor : ∀ w : Edge S E, Truncated.HomotopyCategory.homMk w.toTruncated =
      G₁ ≫ hu.default := fun w =>
    ((congrArg (· ≫ _) (hid.trans (Truncated.HomotopyCategory.homMk_id _))).trans
        (Category.id_comp _)).symm.trans
      ((congrArg (· ≫ Truncated.HomotopyCategory.homMk w.toTruncated) hk).trans
        ((Category.assoc _ _ _).trans
          (congrArg (G₁ ≫ ·)
            (hu.uniq (G₂ ≫ Truncated.HomotopyCategory.homMk w.toTruncated)))))
  refine hab (((TwoCells.nonempty_compStruct_iff _ _ _).1 hg).symm.trans
    (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 hg')))
  exact congrArg (_ ≫ ·) (congrArg ((hoFunctor.map omegaInfinity.{u}).toFunctor.map)
    ((factor g).trans (factor g').symm))

end FoundationalLemmas.SigmaInfinity
