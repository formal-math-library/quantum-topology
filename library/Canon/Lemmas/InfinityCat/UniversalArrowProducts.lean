import Canon.Lemmas.InfinityCat.AdjunctionTranspose
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.ComparisonMap
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# A functor with a universal arrow preserves products

Let `η : c ⟶ F b` be a universal arrow for `F : B ⟶ S`, and let every object of `S` be a colimit
of a constant diagram at `c`.  Families of arrows out of `c` into the `F y` are those out of `b`
into the `y`, naturally in `y`.  So if edges `a ⟶ x i` of `B` exhibit `a` as a product for all
families of arrows, then their images are a product in the homotopy category of `S`.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.2.

## Main results

* `InfinityCat.IsUniversalArrow.nonempty_isLimit_fan_map`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits

namespace InfinityCat

open MapSpace

variable {B S : SSet.{u}} [Quasicategory B] [Quasicategory S] {F : B ⟶ S} {c : S _⦋0⦌}
  {b : B _⦋0⦌} {η : SSet.Edge c (F.app _ b)} {M : SSet.{u}}

/-- Composition with an edge is carried to composition with its image. -/
theorem imageCls_comp_constCls (F : B ⟶ S) {d y z : B _⦋0⦌} (e : SSet.Edge y z)
    {ψ : M ⟶ SSet.mapSpace B d y} {χ : M ⟶ SSet.mapSpace B d z}
    (h : MapSpace.cls ψ ≫ constCls M e = MapSpace.cls χ) :
    imageCls F ψ ≫ constCls M (e.map F) = imageCls F χ := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ ≫ F, ?_, ?_, ?_⟩
  · rw [reassoc_of% h₂]
  · rw [reassoc_of% h₀, constEdge, constEdge, Category.assoc, SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [reassoc_of% h₁]

/-- The transport of families of arrows along a universal arrow: a bijection on classes. -/
theorem IsUniversalArrow.exists_transport (hη : IsUniversalArrow F η) (M : SSet.{u})
    (y : B _⦋0⦌) :
    (∀ ψ χ : M ⟶ SSet.mapSpace B b y,
      edgeCls η M ≫ imageCls F ψ = edgeCls η M ≫ imageCls F χ ↔
        MapSpace.cls ψ = MapSpace.cls χ) ∧
      ∀ w, ∃ ψ : M ⟶ SSet.mapSpace B b y, edgeCls η M ≫ imageCls F ψ = w := by
  obtain ⟨φ, hφ, hφe⟩ := hη y
  obtain ⟨g, hg, hg'⟩ := (isHomotopyEquivalence_iff φ).1 hφe
  have hcomp : ∀ ψ : M ⟶ SSet.mapSpace B b y,
      edgeCls η M ≫ imageCls F ψ = MapSpace.cls (ψ ≫ φ) := fun ψ => by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hφ
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(ψ ▷ _) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, h₀]
      simp only [family, Category.assoc]
    · rw [whisker_exchange_assoc, h₁]
      simp only [family, comp_whiskerRight, Category.assoc]
  refine ⟨fun ψ χ => ?_, fun w => ?_⟩
  · rw [hcomp, hcomp]
    refine ⟨fun h => ?_, fun h => cls_comp_eq h φ⟩
    simpa only [Category.assoc, Category.comp_id] using
      ((comp_cls_eq hg ψ).symm.trans (by simpa only [Category.assoc] using cls_comp_eq h g)).trans
        (comp_cls_eq hg χ)
  · obtain ⟨h, h₀, h₁, rfl⟩ := MapEdge.exists_cls_eq w
    obtain ⟨θ, rfl⟩ := exists_family_eq h h₀ h₁
    refine ⟨θ ≫ g, (hcomp _).trans ?_⟩
    have := comp_cls_eq hg' θ
    rw [Category.comp_id] at this
    rw [Category.assoc]
    exact this

/-- A functor with a universal arrow out of an object that generates `S` by colimits of constant
diagrams preserves products: edges that exhibit a product for all families of arrows out of `b`
go to a product in the homotopy category. -/
theorem IsUniversalArrow.nonempty_isLimit_fan_map (hη : IsUniversalArrow F η)
    (hgen : ∀ z : S _⦋0⦌, ∃ (M : SSet.{u}) (h : M ⊗ Δ[1] ⟶ S),
      ι₀ ≫ h = SSet.const c ∧ IsColimitCocone h z)
    {I : Type v} {a : B _⦋0⦌} {x : I → B _⦋0⦌} (e : ∀ i, SSet.Edge a (x i))
    (he : ∀ (M : SSet.{u}) (v : ∀ i, M ⟶ SSet.mapSpace B b (x i)),
      ∃ v₀ : M ⟶ SSet.mapSpace B b a,
        (∀ i, MapSpace.cls v₀ ≫ constCls M (e i) = MapSpace.cls (v i)) ∧
        ∀ w : M ⟶ SSet.mapSpace B b a,
          (∀ i, MapSpace.cls w ≫ constCls M (e i) = MapSpace.cls (v i)) →
            MapSpace.cls w = MapSpace.cls v₀) :
    Nonempty (IsLimit (Fan.mk (Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj S) (F.app _ a))
      fun i => Truncated.HomotopyCategory.homMk ((e i).map F).toTruncated)) := by
  have key : ∀ t : Fan fun i => Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj S) (F.app _ (x i)),
      ∃! m, ∀ i, m ≫ Truncated.HomotopyCategory.homMk ((e i).map F).toTruncated = t.proj i := by
    rintro ⟨pt, g⟩
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective pt
    choose d hd using fun i => TwoCells.exists_homMk_eq (g.app ⟨i⟩)
    obtain ⟨M, h, h₀, hh⟩ := hgen z
    have h₁ := hh.1
    let τ := MapEdge.cls h h₀ h₁
    choose v hv using fun i => (hη.exists_transport M (x i)).2 (τ ≫ constCls M (d i))
    obtain ⟨v₀, hv₀, hu⟩ := he M v
    obtain ⟨u, hu₀⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁
      (edgeCls η M ≫ imageCls F v₀)
    -- composites with the image of an edge
    have post : ∀ (i : I) (u' : SSet.Edge z (F.app _ a)),
        ∃ r : SSet.Edge z (F.app _ (x i)),
          Truncated.HomotopyCategory.homMk u'.toTruncated ≫
            Truncated.HomotopyCategory.homMk ((e i).map F).toTruncated =
              Truncated.HomotopyCategory.homMk r.toTruncated ∧
          τ ≫ constCls M r = (τ ≫ constCls M u') ≫ constCls M ((e i).map F) := fun i u' => by
      obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq
        (Truncated.HomotopyCategory.homMk u'.toTruncated ≫
          Truncated.HomotopyCategory.homMk ((e i).map F).toTruncated)
      obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff u' ((e i).map F) r).2 hr.symm
      exact ⟨r, hr.symm, by rw [← constCls_comp s, Category.assoc]⟩
    refine ⟨Truncated.HomotopyCategory.homMk u.toTruncated, fun i => ?_, fun m hm => ?_⟩
    · obtain ⟨r, hr, hτ⟩ := post i u
      refine hr.trans (Eq.trans ?_ (hd i))
      refine hh.homMk_eq_of_cls_comp_eq h₀ h₁ r (d i) (hτ.trans ?_)
      rw [hu₀, Category.assoc, imageCls_comp_constCls F (e i) (hv₀ i), hv i]
    · obtain ⟨u', rfl⟩ := TwoCells.exists_homMk_eq m
      obtain ⟨v', hv'⟩ := (hη.exists_transport M a).2 (τ ≫ constCls M u')
      have hv'' : MapSpace.cls v' = MapSpace.cls v₀ := hu v' fun i => by
        obtain ⟨r, hr, hτ⟩ := post i u'
        have hrd : constCls M r = constCls M (d i) :=
          constCls_eq_of_homMk_eq M (hr.symm.trans ((hm i).trans (hd i).symm))
        obtain ⟨h', h₀', h₁', hh'⟩ := MapEdge.exists_cls_eq (MapSpace.cls v' ≫ constCls M (e i))
        obtain ⟨χ, rfl⟩ := exists_family_eq h' h₀' h₁'
        refine hh'.symm.trans (((hη.exists_transport M (x i)).1 χ (v i)).1 ?_)
        rw [← imageCls_comp_constCls F (e i) hh'.symm, ← Category.assoc, hv', ← hτ, hrd, hv i]
      refine hh.homMk_eq_of_cls_comp_eq h₀ h₁ u' u ?_
      rw [hu₀, ← hv']
      exact ((hη.exists_transport M a).1 v' v₀).2 hv''
  exact ⟨Fan.IsLimit.mk _ (fun t => (key t).choose)
    (fun t i => (key t).choose_spec.1 i) (fun t m hm => (key t).choose_spec.2 m hm)⟩

end InfinityCat
