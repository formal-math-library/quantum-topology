import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The unit of an adjunction is a unit transformation

If the unit and counit of functors of quasicategories satisfy the triangle equalities, transposing
the tautological families of arrows on `Map(F x, y)` and on `Map(x, G y)` gives maps in both
directions, and the round trips of transposition give the homotopies: every component of the unit
is a universal arrow.

See more: Lurie, *Higher topos theory*, Proposition 5.2.2.12.

## Main results

* `InfinityCat.exists_mapSpace_lift`: maps to a mapping space from families of arrows.
* `InfinityCat.exists_mapSpace_homotopy`: families of the same class give homotopic maps.
* `InfinityCat.Adjunction.isUnitTransformation_unit`: the bridge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C T T' : SSet.{u}} {a b : C _⦋0⦌}

/-- Evaluating a map to a mapping space gives its cylinder with the factors exchanged. -/
theorem whiskerRight_comp_mapSpaceEval (φ : T ⟶ SSet.mapSpace C a b) :
    (φ ▷ Δ[1]) ≫ mapSpaceEval C a b =
      lift (snd T Δ[1]) (fst T Δ[1]) ≫ SSet.homSpaceCylinder φ := by
  ext n ⟨t, s⟩
  rfl

/-- The tautological family of arrows starts at the source. -/
theorem ι₀_mapSpaceEval (a b : C _⦋0⦌) : ι₀ ≫ mapSpaceEval C a b = SSet.const a := by
  refine Eq.trans ?_ (lift_const_zero_homSpaceCylinder (𝟙 (SSet.mapSpace C a b)))
  ext n x
  rfl

/-- The tautological family of arrows ends at the target. -/
theorem ι₁_mapSpaceEval (a b : C _⦋0⦌) : ι₁ ≫ mapSpaceEval C a b = SSet.const b := by
  refine Eq.trans ?_ (lift_const_one_homSpaceCylinder (𝟙 (SSet.mapSpace C a b)))
  ext n x
  rfl

/-- A family of arrows from `a` to `b` gives a map to the mapping space. -/
theorem exists_mapSpace_lift (h : T ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = SSet.const a)
    (h₁ : ι₁ ≫ h = SSet.const b) :
    ∃ φ : T ⟶ SSet.mapSpace C a b, (φ ▷ Δ[1]) ≫ mapSpaceEval C a b = h := by
  have e : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T) ≫
      lift (snd Δ[1] T) (fst Δ[1] T) =
        lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := fun i => by
    ext n x <;> rfl
  obtain ⟨φ, hφ⟩ := exists_homSpaceCylinder_eq (x := a) (y := b)
    (lift (snd Δ[1] T) (fst Δ[1] T) ≫ h)
    (by rw [← Category.assoc, e 0]; exact h₀) (by rw [← Category.assoc, e 1]; exact h₁)
  refine ⟨φ, (whiskerRight_comp_mapSpaceEval φ).trans ?_⟩
  exact (congrArg (lift (snd T Δ[1]) (fst T Δ[1]) ≫ ·) hφ).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (lift_snd_fst_comp_lift_snd_fst_eq_id _ _)).trans (Category.id_comp h)))

/-- A map to a mapping space is determined by its family of arrows. -/
theorem mapSpace_hom_ext {φ φ' : T ⟶ SSet.mapSpace C a b}
    (h : (φ ▷ Δ[1]) ≫ mapSpaceEval C a b = (φ' ▷ Δ[1]) ≫ mapSpaceEval C a b) : φ = φ' :=
  homSpaceCylinder_injective (eq_of_lift_snd_fst_comp_eq
    ((whiskerRight_comp_mapSpaceEval φ).symm.trans (h.trans (whiskerRight_comp_mapSpaceEval φ'))))

open MapEdge in
/-- Maps to a mapping space with families of the same class are homotopic. -/
theorem exists_mapSpace_homotopy [SSet.Quasicategory C] (φ φ' : T ⟶ SSet.mapSpace C a b)
    {h₀ : ι₀ ≫ (φ ▷ Δ[1]) ≫ mapSpaceEval C a b = SSet.const a}
    {h₁ : ι₁ ≫ (φ ▷ Δ[1]) ≫ mapSpaceEval C a b = SSet.const b}
    {h₀' : ι₀ ≫ (φ' ▷ Δ[1]) ≫ mapSpaceEval C a b = SSet.const a}
    {h₁' : ι₁ ≫ (φ' ▷ Δ[1]) ≫ mapSpaceEval C a b = SSet.const b}
    (hcls : cls _ h₀ h₁ = cls _ h₀' h₁') : Nonempty (SSet.Homotopy φ φ') := by
  obtain ⟨G, hG₀, hG₁, hG₂, hG₃⟩ := exists_square_of_cls_eq hcls
  obtain ⟨H, hH⟩ := exists_mapSpace_lift G (by rw [hG₀, comp_const]) (by rw [hG₁, comp_const])
  exact ⟨homotopyOfCylinder H (mapSpace_hom_ext (by rw [comp_whiskerRight, Category.assoc, hH, hG₂]))
    (mapSpace_hom_ext (by rw [comp_whiskerRight, Category.assoc, hH, hG₃]))⟩

namespace Adjunction

open MapEdge

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- The component of a transformation, as a family of arrows on any simplicial set. -/
theorem whiskerRight_const_comp {K X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (x : X _⦋0⦌) :
    ((SSet.const x : K ⟶ X) ▷ Δ[1]) ≫ h =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h)) := by
  have e : (SSet.const x : K ⟶ X) ▷ Δ[1] = snd K Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) := by
    ext : 1 <;> simp
  rw [Equiv.symm_apply_apply, e, Category.assoc]

/-- The unit of an adjunction is a unit transformation: the triangle equalities make every
component a universal arrow. -/
theorem isUnitTransformation_unit (adj : InfinityCat.Adjunction F G) :
    IsUnitTransformation F.hom G.hom adj.unit := by
  refine ⟨adj.ι₀_unit, adj.ι₁_unit, fun x => ⟨TwoCells.componentEdge (f := 𝟙 C) (g := F ≫ G)
    adj.unit adj.ι₀_unit adj.ι₁_unit x, rfl, fun y => ?_⟩⟩
  let A := SSet.mapSpace D.obj (F.hom.app _ x) y
  let M := SSet.mapSpace C.obj x (G.hom.app _ y)
  have eA₀ : ι₀ ≫ mapSpaceEval D.obj (F.hom.app _ x) y = (SSet.const x : A ⟶ C.obj) ≫ F.hom := by
    rw [const_comp]; exact ι₀_mapSpaceEval _ _
  have eM₁ : ι₁ ≫ mapSpaceEval C.obj x (G.hom.app _ y) = (SSet.const y : M ⟶ D.obj) ≫ G.hom := by
    rw [const_comp]; exact ι₁_mapSpaceEval _ _
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cls_eq
    (cls (((SSet.const x : A ⟶ C.obj) ▷ Δ[1]) ≫ adj.unit) (adj.ι₀_whisker_unit _)
        (adj.ι₁_whisker_unit _) ≫
      cls (mapSpaceEval D.obj (F.hom.app _ x) y ≫ G.hom) (by rw [← Category.assoc, eA₀])
        (by rw [← Category.assoc, ι₁_mapSpaceEval] :
          _ = (SSet.const y : A ⟶ D.obj) ≫ G.hom))
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cls_eq
    (cls (mapSpaceEval C.obj x (G.hom.app _ y) ≫ F.hom)
      (by rw [← Category.assoc, ι₀_mapSpaceEval] :
        _ = (SSet.const x : M ⟶ C.obj) ≫ F.hom)
      (by rw [← Category.assoc, eM₁] :
        _ = ((SSet.const y : M ⟶ D.obj) ≫ G.hom) ≫ F.hom) ≫
      cls (((SSet.const y : M ⟶ D.obj) ▷ Δ[1]) ≫ adj.counit) (adj.ι₀_whisker_counit _)
        (adj.ι₁_whisker_counit _))
  obtain ⟨φ, hφ⟩ := exists_mapSpace_lift (a := x) (b := G.hom.app _ y) h h₀
    (by rw [h₁, const_comp])
  obtain ⟨ψ, hψ⟩ := exists_mapSpace_lift (a := F.hom.app _ x) (b := y) k
    (by rw [k₀, const_comp]) k₁
  obtain ⟨σ, s₂, s₀, s₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hh.symm
  refine ⟨φ, ⟨σ, s₂.trans (whiskerRight_const_comp _ _), s₀, s₁.trans hφ.symm⟩, ψ, ?_, ?_⟩
  · have e₁ := cls_comp_precomp φ hk.symm
    obtain ⟨τ, t₂, t₀, t₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e₁
    have ec : ((φ ≫ ψ) ▷ Δ[1]) ≫ mapSpaceEval D.obj (F.hom.app _ x) y = (φ ▷ Δ[1]) ≫ k := by
      rw [comp_whiskerRight, Category.assoc, hψ]
    refine exists_mapSpace_homotopy (φ ≫ ψ) (𝟙 A)
      (h₀ := by rw [ec, ι₀_comp_assoc, k₀, ← Category.assoc, comp_const, const_comp])
      (h₁ := by rw [ec, ι₁_comp_assoc, k₁, comp_const])
      (h₀' := by rw [id_whiskerRight, Category.id_comp, ι₀_mapSpaceEval])
      (h₁' := by rw [id_whiskerRight, Category.id_comp, ι₁_mapSpaceEval]) ?_
    have key : cls (f := (SSet.const x : A ⟶ C.obj) ≫ F.hom) (g := SSet.const y)
          ((φ ▷ Δ[1]) ≫ k) (by rw [ι₀_comp_assoc, k₀, ← Category.assoc, comp_const])
          (by rw [ι₁_comp_assoc, k₁, comp_const]) =
        cls (mapSpaceEval D.obj (F.hom.app _ x) y) eA₀ (ι₁_mapSpaceEval _ _) := by
      refine Eq.trans ?_ (adj.cls_transpose_symm eA₀ (ι₁_mapSpaceEval _ _) h₀ h₁ hh.symm)
      exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨τ, t₂.trans (by rw [← Category.assoc, hφ]),
        t₀.trans (by rw [← comp_whiskerRight_assoc, comp_const]), t₁⟩).symm
    have idEval : ((𝟙 A : A ⟶ A) ▷ Δ[1]) ≫ mapSpaceEval D.obj (F.hom.app _ x) y =
        mapSpaceEval D.obj (F.hom.app _ x) y := by rw [id_whiskerRight, Category.id_comp]
    exact MapEdge.cls_eq_cls_of_eq (const_comp x F.hom) rfl
      (r₀ := by rw [ec, ι₀_comp_assoc, k₀, ← Category.assoc, comp_const])
      (r₁ := by rw [ec, ι₁_comp_assoc, k₁, comp_const]) (r₀' := by rw [idEval, eA₀])
      (r₁' := by rw [idEval, ι₁_mapSpaceEval])
      ((cls_congr ec).trans (key.trans (cls_congr idEval.symm)))
  · have e₁ := cls_comp_precomp ψ hh.symm
    obtain ⟨τ, t₂, t₀, t₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e₁
    have ec : ((ψ ≫ φ) ▷ Δ[1]) ≫ mapSpaceEval C.obj x (G.hom.app _ y) = (ψ ▷ Δ[1]) ≫ h := by
      rw [comp_whiskerRight, Category.assoc, hφ]
    refine exists_mapSpace_homotopy (ψ ≫ φ) (𝟙 M)
      (h₀ := by rw [ec, ι₀_comp_assoc, h₀, comp_const])
      (h₁ := by rw [ec, ι₁_comp_assoc, h₁, ← Category.assoc, comp_const, const_comp])
      (h₀' := by rw [id_whiskerRight, Category.id_comp, ι₀_mapSpaceEval])
      (h₁' := by rw [id_whiskerRight, Category.id_comp, ι₁_mapSpaceEval]) ?_
    have key : cls (f := SSet.const x) (g := (SSet.const y : M ⟶ D.obj) ≫ G.hom)
          ((ψ ▷ Δ[1]) ≫ h) (by rw [ι₀_comp_assoc, h₀, comp_const])
          (by rw [ι₁_comp_assoc, h₁, ← Category.assoc, comp_const]) =
        cls (mapSpaceEval C.obj x (G.hom.app _ y)) (ι₀_mapSpaceEval _ _) eM₁ := by
      refine Eq.trans ?_ (adj.cls_transpose k₀ k₁ (ι₀_mapSpaceEval _ _) eM₁ hk.symm)
      exact ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨τ,
        t₂.trans (by rw [← comp_whiskerRight_assoc, comp_const]),
        t₀.trans (by rw [← Category.assoc, hψ]), t₁⟩).symm
    have idEval : ((𝟙 M : M ⟶ M) ▷ Δ[1]) ≫ mapSpaceEval C.obj x (G.hom.app _ y) =
        mapSpaceEval C.obj x (G.hom.app _ y) := by rw [id_whiskerRight, Category.id_comp]
    exact MapEdge.cls_eq_cls_of_eq rfl (const_comp y G.hom)
      (r₀ := by rw [ec, ι₀_comp_assoc, h₀, comp_const])
      (r₁ := by rw [ec, ι₁_comp_assoc, h₁, ← Category.assoc, comp_const])
      (r₀' := by rw [idEval, ι₀_mapSpaceEval]) (r₁' := by rw [idEval, eM₁])
      ((cls_congr ec).trans (key.trans (cls_congr idEval.symm)))

end Adjunction

end InfinityCat
