import Canon.Lemmas.InfinityCat.AtomicObject
import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Arrows from atomic objects to values of cocontinuous functors

Let a functor keep small colimits.  Every arrow from an atomic object to one of its values factors
through its value at a generator.

## Main results

* `InfinityCat.IsAtomic.exists_generator`
* `InfinityCat.IsAtomic.exists_generator_op`: the same in the opposite infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : D ⟶ C}

/-- Composites of functors that keep small colimits keep them. -/
theorem preservesSmallColimits_comp {E : SSet.{u}} [Quasicategory E] {G : C ⟶ E}
    (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G) :
    PreservesSmallColimits.{w} (F ≫ G) :=
  (preservesSmallColimits_iff _).2 fun K hK _ _ hh =>
    (preservesSmallColimits_iff G).1 hG K hK _ _ ((preservesSmallColimits_iff F).1 hF K hK _ _ hh)

/-- **Arrows from an atomic object factor through generators.** -/
theorem IsAtomic.exists_generator {x : C _⦋0⦌} (hx : IsAtomic.{w} x)
    (hF : PreservesSmallColimits.{w} F) {G : Set (D _⦋0⦌)} {y : D _⦋0⦌}
    (hy : y ∈ Generation.smallColimitClosure.{w} D G) (f : hoObj x ⟶ hoObj (F.app _ y)) :
    ∃ g ∈ G, ∃ (f' : hoObj x ⟶ hoObj (F.app _ g)) (p : hoObj g ⟶ hoObj y),
      f' ≫ (mapHomotopyCategory ((truncation 2).map F)).map p = f := by
  let H := mapHomotopyCategory ((truncation 2).map F)
  let P : Set (D _⦋0⦌) := {y | ∀ f : hoObj x ⟶ hoObj (F.app _ y), ∃ g ∈ G,
    ∃ (f' : hoObj x ⟶ hoObj (F.app _ g)) (p : hoObj g ⟶ hoObj y), f' ≫ H.map p = f}
  -- factorisations may be continued
  have step {y z : D _⦋0⦌} (hy : y ∈ P) (q : hoObj y ⟶ hoObj z) (f : hoObj x ⟶ hoObj (F.app _ y)) :
      ∃ g ∈ G, ∃ (f' : hoObj x ⟶ hoObj (F.app _ g)) (p : hoObj g ⟶ hoObj z),
        f' ≫ H.map p = f ≫ H.map q := by
    obtain ⟨g, hg, f', p, rfl⟩ := hy f
    exact ⟨g, hg, f', p ≫ q, (congrArg (f' ≫ ·) (H.map_comp p q)).trans
      (Category.assoc _ _ _).symm⟩
  refine hy P (fun g hg f => ⟨g, hg, f, 𝟙 _, (congrArg (f ≫ ·) (H.map_id _)).trans
    (Category.comp_id _)⟩) (fun {a b} e he ha f => ?_) (fun K hK p c hp hc f => ?_) f
  · obtain ⟨-, l, -, ⟨s⟩⟩ := he
    have hs : HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
        𝟙 (hoObj b) :=
      (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _)
    obtain ⟨g, hg, f', p, h⟩ := step ha (HomotopyCategory.homMk e.toTruncated)
      (f ≫ H.map (HomotopyCategory.homMk l.toTruncated))
    refine ⟨g, hg, f', p, h.trans ((Category.assoc _ _ _).trans ?_)⟩
    exact (congrArg (f ≫ ·) ((H.map_comp _ _).symm.trans ((congrArg H.map hs).trans
      (H.map_id _)))).trans (Category.comp_id _)
  · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨c', hc'⟩ : ∃ c', c' = coconeCylinder c := ⟨_, rfl⟩
    have hh : IsColimitCocone c' (coconeApex c) := hc' ▸ isColimitCocone_of_sset hc
    have hp' (k : K _⦋0⦌) : (ι₀ ≫ c').app _ k ∈ P := by
      rw [hc', ι₀_coconeCylinder]
      exact hp k
    obtain ⟨k, g, ℓ, hℓ, ⟨s⟩⟩ := hx K hK _ _ ((preservesSmallColimits_iff F).1 hF K hK _ _ hh) f
    let ℓ' : Edge ((ι₀ ≫ c').app _ k) (coconeApex c) := (MapEdge.component c' rfl hh.1 k).ofEq rfl
      (SSet.const_app_vertex _ _)
    have h : H.map (HomotopyCategory.homMk ℓ'.toTruncated) =
        HomotopyCategory.homMk ℓ.toTruncated := by
      refine (Truncated.mapHomotopyCategory_homMk _ _).trans ?_
      refine congrArg (fun e : Edge ((ι₀ ≫ c' ≫ F).app _ k) (F.app _ (coconeApex c)) =>
        HomotopyCategory.homMk e.toTruncated) (Edge.ext ?_ : ℓ'.map F = ℓ)
      exact (SSet.yonedaEquiv_comp _ _).symm.trans hℓ.symm
    obtain ⟨g', hg', f', p', h'⟩ := step (hp' k) (HomotopyCategory.homMk ℓ'.toTruncated)
      (HomotopyCategory.homMk g.toTruncated)
    exact ⟨g', hg', f', p', h'.trans ((congrArg (_ ≫ ·) h).trans
      (HomotopyCategory.homMk_comp_homMk s.toTruncated))⟩

/-- Composites in the opposite infinity-category. -/
theorem homMk_comp_of_op {X : SSet.{u}} [Quasicategory X] {a b c : X _⦋0⦌} {f : Edge a b}
    {g : Edge b c} {k : Edge a c}
    (h : HomotopyCategory.homMk (opEdge g).toTruncated ≫
      HomotopyCategory.homMk (opEdge f).toTruncated =
        HomotopyCategory.homMk (opEdge k).toTruncated) :
    HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk k.toTruncated := by
  have := JoyalHorn.quasicategory_op (S := X)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 h
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.mk (opObjEquiv s.simplex)
    ((δ_opObjEquiv X 2 s.simplex).trans (congrArg opObjEquiv s.d₀))
    ((δ_opObjEquiv X 0 s.simplex).trans (congrArg opObjEquiv s.d₂))
    ((δ_opObjEquiv X 1 s.simplex).trans (congrArg opObjEquiv s.d₁))⟩

/-- **Arrows to an atomic object of the opposite** infinity-category factor through generators. -/
theorem IsAtomic.exists_generator_op {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : Y ⟶ X} {x : X _⦋0⦌} (hx : IsAtomic.{w} (C := opFunctor.obj X) (opObjEquiv.symm x))
    (hF : PreservesSmallColimits.{w} (opFunctor.map F)) {G : Set ((opFunctor.obj Y) _⦋0⦌)}
    {y : Y _⦋0⦌} (hy : opObjEquiv.symm y ∈ Generation.smallColimitClosure.{w} (opFunctor.obj Y) G)
    (v : Edge (F.app _ y) x) : ∃ z : Y _⦋0⦌, opObjEquiv.symm z ∈ G ∧
      ∃ (p : Edge y z) (v' : Edge (F.app _ z) x),
        HomotopyCategory.homMk (p.map F).toTruncated ≫ HomotopyCategory.homMk v'.toTruncated =
          HomotopyCategory.homMk v.toTruncated := by
  have : Quasicategory (opFunctor.obj X) := JoyalHorn.quasicategory_op
  have : Quasicategory (opFunctor.obj Y) := JoyalHorn.quasicategory_op
  obtain ⟨g, hg, f', p, h⟩ := hx.exists_generator hF hy
    (HomotopyCategory.homMk (opEdge v).toTruncated)
  obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq f'
  obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨f', rfl⟩ := exists_opEdge_eq f'
  obtain ⟨p, rfl⟩ := exists_opEdge_eq p
  exact ⟨opObjEquiv g, hg, p, f', homMk_comp_of_op h⟩

end InfinityCat
