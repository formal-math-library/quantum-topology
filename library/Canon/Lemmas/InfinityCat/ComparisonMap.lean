import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.MapEdges

/-!
# Maps into mapping spaces and comparison maps

A map `φ : M ⟶ Map(a, b)` into a mapping space of a quasicategory is a transformation between
the constant maps at `a` and `b`, so it has a class in the homotopy category of maps `M ⟶ C`.
Two maps are homotopic exactly when their classes agree.  A comparison map of an edge is a map
whose class is the composite of the edge with the image of the tautological class; it exists, is
unique up to homotopy, and is a homotopy equivalence as soon as one of them is.

## Main results

* `InfinityCat.MapSpace.nonempty_homotopy_iff`: homotopy of maps into a mapping space is
  equality of classes.
* `InfinityCat.exists_isComparisonMap`, `InfinityCat.IsComparisonMap.nonempty_homotopy`:
  comparison maps exist and are unique up to homotopy.
* `InfinityCat.IsUniversalArrow.isHomotopyEquivalence`: every comparison map of a universal
  arrow is a homotopy equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MapSpace

variable {C : SSet.{u}} {a b : C _⦋0⦌} {M M' : SSet.{u}}

/-- The tautological family starts at the source. -/
@[reassoc (attr := simp)]
theorem ι₀_eval : ι₀ ≫ mapSpaceEval C a b = SSet.const a := by
  have h := congrArg (· ≫ fst C C) (Limits.pullback.condition (f := (lift
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C) :
      (ihom Δ[1]).obj C ⟶ C ⊗ C)) (g := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ C ⊗ C)))
  simp only [Category.assoc, lift_fst, comp_const] at h
  ext m x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

/-- The tautological family ends at the target. -/
@[reassoc (attr := simp)]
theorem ι₁_eval : ι₁ ≫ mapSpaceEval C a b = SSet.const b := by
  have h := congrArg (· ≫ snd C C) (Limits.pullback.condition (f := (lift
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C)
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C) :
      (ihom Δ[1]).obj C ⟶ C ⊗ C)) (g := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ C ⊗ C)))
  simp only [Category.assoc, lift_snd, comp_const] at h
  ext m x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) x

/-- The transformation of constant maps that a map into a mapping space is. -/
noncomputable def family (φ : M ⟶ SSet.mapSpace C a b) : M ⊗ Δ[1] ⟶ C :=
  (φ ▷ Δ[1]) ≫ mapSpaceEval C a b

@[reassoc (attr := simp)]
theorem ι₀_family (φ : M ⟶ SSet.mapSpace C a b) : ι₀ ≫ family φ = SSet.const a := by
  rw [family, ι₀_comp_assoc, ι₀_eval, comp_const]

@[reassoc (attr := simp)]
theorem ι₁_family (φ : M ⟶ SSet.mapSpace C a b) : ι₁ ≫ family φ = SSet.const b := by
  rw [family, ι₁_comp_assoc, ι₁_eval, comp_const]

theorem family_comp (χ : M' ⟶ M) (φ : M ⟶ SSet.mapSpace C a b) :
    family (χ ≫ φ) = (χ ▷ Δ[1]) ≫ family φ := by
  rw [family, family, comp_whiskerRight, Category.assoc]

theorem family_id : family (𝟙 (SSet.mapSpace C a b)) = mapSpaceEval C a b := by
  rw [family, id_whiskerRight, Category.id_comp]

/-- The inclusion of a mapping space in the arrows. -/
noncomputable def toArrows : SSet.mapSpace C a b ⟶ (ihom Δ[1]).obj C :=
  Limits.pullback.fst _ _

/-- The family of a map, through its map to the arrows. -/
theorem family_eq (φ : M ⟶ SSet.mapSpace C a b) : family φ =
    ((φ ≫ toArrows) ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) ≫ (ihom.ev Δ[1]).app C := by
  rw [comp_whiskerRight, Category.assoc]
  rfl

/-- A transformation of constant maps is a map into the mapping space. -/
theorem exists_family_eq (h : M ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = SSet.const a)
    (h₁ : ι₁ ≫ h = SSet.const b) : ∃ φ : M ⟶ SSet.mapSpace C a b, family φ = h := by
  suffices ∃ φ : M ⟶ SSet.mapSpace C a b,
      φ ≫ toArrows = MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h) by
    obtain ⟨φ, hφ⟩ := this
    refine ⟨φ, ?_⟩
    rw [family_eq, hφ, ← Category.assoc,
      show (MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h) ▷ Δ[1]) ≫
        lift (snd ((ihom Δ[1]).obj C) Δ[1]) (fst ((ihom Δ[1]).obj C) Δ[1]) =
        lift (snd M Δ[1]) (fst M Δ[1]) ≫
          (Δ[1] ◁ MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h)) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, comp_lift_assoc, lift_fst,
      lift_snd, lift_fst_snd, Category.id_comp]
  refine ⟨Limits.pullback.lift (MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h))
    (stdSimplex.isTerminalObj₀.from M) ?_, Limits.pullback.lift_fst _ _ _⟩
  · have key : ∀ i : Fin 2, MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app C =
        lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h := fun i => by
      rw [comp_lift_assoc, comp_const, Category.comp_id]
      rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
          (MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h)) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 M) ≫
          (Δ[1] ◁ MonoidalClosed.curry (lift (snd Δ[1] M) (fst Δ[1] M) ≫ h)) from by
        rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← MonoidalClosed.uncurry_eq,
        MonoidalClosed.uncurry_curry, comp_lift_assoc, lift_fst, lift_snd]
    rw [comp_lift, comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    all_goals simp only [lift_fst, lift_snd, comp_const]
    · exact (key 0).trans h₀
    · exact (key 1).trans h₁

/-- The class of a map into a mapping space, in the homotopy category of maps. -/
noncomputable def cls [C.Quasicategory] (φ : M ⟶ SSet.mapSpace C a b) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom M C))
        (MapEdge.mapVertex (SSet.const a)) ⟶
      Truncated.HomotopyCategory.mk (MapEdge.mapVertex (SSet.const b)) :=
  MapEdge.cls (family φ) (ι₀_family φ) (ι₁_family φ)

/-- The map of the square onto the triangle that collapses the side at the time `0`. -/
def collapse : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app m := ↾fun z => stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun := fun i => if (stdSimplex.objEquiv z.2).toOrderHom i = 0 then 0
        else ((stdSimplex.objEquiv z.1).toOrderHom i).succ
      monotone' := fun i j hij => by
        have ht := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        have hs := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hj ▸ ht) (Fin.zero_le _)) hi
        · exact Fin.succ_le_succ_iff.2 hs })
  naturality _ _ _ := rfl

/-- Maps into a mapping space are homotopic exactly when their classes are equal. -/
theorem nonempty_homotopy_iff [C.Quasicategory] (φ ψ : M ⟶ SSet.mapSpace C a b) :
    Nonempty (SSet.Homotopy φ ψ) ↔ cls φ = cls ψ := by
  constructor
  · rintro ⟨H⟩
    have h := MapEdge.cls_square (family H.h) (f := SSet.const a) (g := SSet.const a)
      (g' := SSet.const b) (k := SSet.const b) (fst M Δ[1] ≫ SSet.const a) (family ψ) (family φ)
      (fst M Δ[1] ≫ SSet.const b) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (ι₀_family ψ) (ι₁_family ψ) (ι₀_family φ) (ι₁_family φ) (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (by rw [ι₀_family, comp_const])
      (by rw [← family_comp, H.h₁]) (by rw [← family_comp, H.h₀])
      (by rw [ι₁_family, comp_const])
    rw [MapEdge.cls_fst, MapEdge.cls_fst, Category.id_comp, Category.comp_id] at h
    exact h.symm
  · intro h
    obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff (family φ) (fst M Δ[1] ≫ SSet.const b)
      (family ψ) (ι₀_family φ) (ι₁_family φ) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
      (ι₀_family ψ) (ι₁_family ψ)).1 (by rw [MapEdge.cls_fst, Category.comp_id]; exact h)
    let q : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ M ⊗ Δ[2] :=
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ collapse)
    have q₀ : ι₀ ≫ q ≫ σ = SSet.const a := by
      rw [show SSet.const a = fst M Δ[1] ≫ ι₀ ≫ (M ◁ stdSimplex.δ 2) ≫ σ by
        rw [h₂, ι₀_family, comp_const]]
      ext m p
      refine congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
      rfl
    have q₁ : ι₁ ≫ q ≫ σ = SSet.const b := by
      rw [show SSet.const b = (M ◁ stdSimplex.δ 0) ≫ σ by rw [h₀, comp_const]]
      ext m p
      refine congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
      rfl
    obtain ⟨H, hH⟩ := exists_family_eq (q ≫ σ) q₀ q₁
    have ends : ∀ {χ χ' : M ⟶ SSet.mapSpace C a b}, family χ = family χ' → χ = χ' := by
      intro χ χ' hh
      refine Limits.pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      refine MonoidalClosed.uncurry_injective ?_
      ext m p
      exact congrArg (fun f => f.app m (p.2, p.1)) hh
    have hh₀ : ι₀ ≫ H = φ := ends (by
      rw [family_comp, hH, ← h₂]
      ext m p
      refine congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
      change (if stdSimplex.asOrderHom p.2 l = 0 then (0 : Fin 3) else (0 : Fin 2).succ) =
        (2 : Fin 3).succAbove (stdSimplex.asOrderHom p.2 l)
      generalize stdSimplex.asOrderHom p.2 l = i
      fin_cases i <;> rfl)
    have hh₁ : ι₁ ≫ H = ψ := ends (by
      rw [family_comp, hH, ← h₁]
      ext m p
      refine congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l => ?_))
      change (if stdSimplex.asOrderHom p.2 l = 0 then (0 : Fin 3) else (1 : Fin 2).succ) =
        (1 : Fin 3).succAbove (stdSimplex.asOrderHom p.2 l)
      generalize stdSimplex.asOrderHom p.2 l = i
      fin_cases i <;> rfl)
    exact ⟨{ h := H, h₀ := hh₀, h₁ := hh₁, rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩

/-- Homotopic maps stay homotopic after composition with a map out of the mapping space. -/
theorem cls_comp_eq {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {c d : D _⦋0⦌}
    {φ ψ : M ⟶ SSet.mapSpace C a b} (h : cls φ = cls ψ)
    (g : SSet.mapSpace C a b ⟶ SSet.mapSpace D c d) : cls (φ ≫ g) = cls (ψ ≫ g) := by
  obtain ⟨H⟩ := (nonempty_homotopy_iff φ ψ).2 h
  exact (nonempty_homotopy_iff _ _).1 ⟨{
    h := H.h ≫ g, h₀ := by rw [SSet.Homotopy.h₀_assoc]; rfl
    h₁ := by rw [SSet.Homotopy.h₁_assoc]; rfl
    rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩

/-- Homotopic maps stay homotopic after precomposition. -/
theorem comp_cls_eq [C.Quasicategory] {φ ψ : M ⟶ SSet.mapSpace C a b} (h : cls φ = cls ψ)
    (χ : M' ⟶ M) : cls (χ ≫ φ) = cls (χ ≫ ψ) := by
  obtain ⟨H⟩ := (nonempty_homotopy_iff φ ψ).2 h
  exact (nonempty_homotopy_iff _ _).1 ⟨{
    h := χ ▷ _ ≫ H.h, h₀ := by rw [ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
    h₁ := by rw [ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
    rel := by ext _ ⟨⟨_, h⟩, _⟩; simp at h }⟩

/-- A homotopy inverse in terms of classes. -/
theorem isHomotopyEquivalence_iff {D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {c d : D _⦋0⦌} (f : SSet.mapSpace C a b ⟶ SSet.mapSpace D c d) :
    InfinityFoundations.IsHomotopyEquivalence f ↔
      ∃ g, cls (f ≫ g) = cls (𝟙 _) ∧ cls (g ≫ f) = cls (𝟙 _) := by
  simp only [InfinityFoundations.IsHomotopyEquivalence, nonempty_homotopy_iff]

end MapSpace

open MapSpace

variable {C D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}
  {e : Edge c (G.app _ d)} {y : D _⦋0⦌}

/-- An edge gives a transformation of constant maps starting at its source. -/
theorem ι₀_snd_edge {a b : C _⦋0⦌} (f : Edge a b) (M : SSet.{u}) :
    ι₀ ≫ snd M Δ[1] ≫ SSet.yonedaEquiv.symm f.edge = SSet.const a := by
  rw [ι₀_snd_assoc, const_comp]
  refine congrArg SSet.const (Eq.trans ?_ f.src_eq)
  exact congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => C.map t.op f.edge) (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun (l : Fin 1) => by fin_cases l; rfl)))

/-- An edge gives a transformation of constant maps ending at its target. -/
theorem ι₁_snd_edge {a b : C _⦋0⦌} (f : Edge a b) (M : SSet.{u}) :
    ι₁ ≫ snd M Δ[1] ≫ SSet.yonedaEquiv.symm f.edge = SSet.const b := by
  rw [ι₁_snd_assoc, const_comp]
  refine congrArg SSet.const (Eq.trans ?_ f.tgt_eq)
  exact congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => C.map t.op f.edge) (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun (l : Fin 1) => by fin_cases l; rfl)))

/-- The class of the constant transformation at an edge. -/
noncomputable def edgeCls {a b : C _⦋0⦌} [C.Quasicategory] (f : Edge a b) (M : SSet.{u}) :=
  MapEdge.cls (snd M Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) (ι₀_snd_edge f M) (ι₁_snd_edge f M)

/-- The class of the image of the tautological family. -/
noncomputable def imageCls [C.Quasicategory] (G : D ⟶ C) {d y : D _⦋0⦌} {M : SSet.{u}}
    (φ : M ⟶ SSet.mapSpace D d y) :=
  MapEdge.cls (f := SSet.const (G.app _ d)) (g := SSet.const (G.app _ y)) (family φ ≫ G)
    (by rw [← Category.assoc, ι₀_family, const_comp])
    (by rw [← Category.assoc, ι₁_family, const_comp])

/-- A comparison map is one whose class is the composite. -/
theorem isComparisonMap_iff [C.Quasicategory]
    (φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)) :
    IsComparisonMap G e y φ ↔ edgeCls e _ ≫ imageCls G (𝟙 _) = MapSpace.cls φ := by
  refine Iff.trans ?_ (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).symm
  simp only [family_id]
  rfl

/-- A comparison map exists. -/
theorem exists_isComparisonMap [C.Quasicategory] (e : Edge c (G.app _ d)) (y : D _⦋0⦌) :
    ∃ φ, IsComparisonMap G e y φ := by
  obtain ⟨h, h₀, h₁, hh⟩ := MapEdge.exists_cls_eq
    (edgeCls e (SSet.mapSpace D d y) ≫ imageCls G (𝟙 _))
  obtain ⟨φ, rfl⟩ := exists_family_eq h h₀ h₁
  exact ⟨φ, (isComparisonMap_iff φ).2 hh.symm⟩

/-- Two comparison maps of one edge are homotopic. -/
theorem IsComparisonMap.nonempty_homotopy [C.Quasicategory]
    {φ φ' : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)}
    (h : IsComparisonMap G e y φ) (h' : IsComparisonMap G e y φ') :
    Nonempty (SSet.Homotopy φ φ') :=
  (nonempty_homotopy_iff _ _).2
    (((isComparisonMap_iff φ).1 h).symm.trans ((isComparisonMap_iff φ').1 h'))

/-- Every comparison map of a universal arrow is a homotopy equivalence. -/
theorem IsUniversalArrow.isHomotopyEquivalence [C.Quasicategory] [D.Quasicategory]
    (he : IsUniversalArrow G e) {φ : SSet.mapSpace D d y ⟶ SSet.mapSpace C c (G.app _ y)}
    (h : IsComparisonMap G e y φ) : InfinityFoundations.IsHomotopyEquivalence φ := by
  obtain ⟨ψ, hψ, hψ'⟩ := he y
  have k : MapSpace.cls φ = MapSpace.cls ψ :=
    ((isComparisonMap_iff φ).1 h).symm.trans ((isComparisonMap_iff ψ).1 hψ)
  obtain ⟨g, hg, hg'⟩ := (isHomotopyEquivalence_iff ψ).1 hψ'
  exact (isHomotopyEquivalence_iff φ).2
    ⟨g, (cls_comp_eq k g).trans hg, (comp_cls_eq k g).trans hg'⟩

end InfinityCat
