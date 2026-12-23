import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.ModuleUnit.Action

/-!
# The unit in the first variable

For an object of a module, the family of its objects of the algebra with a unit added at the
marked point goes by a coCartesian edge back to the family, and so is an object of `q` over
itself: coherently, the module maps to the domain of bilinear functors with the unit in the first
variable.

## Main definitions and results

* `InfinityCat.IsUnitSquare`: the transport that adds the unit and forgets it.
* `InfinityCat.IsUnitSection`: the maps to the domain so obtained.
* `InfinityCat.IsUnitSection.exists_unitSection`: there is one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The squares whose first side adds a point and whose end forgets it again. -/
noncomputable def forgetAddedSquare :
    (NMarked.{u} Unit ⊗ Δ[1]) ⊗ Δ[1] ⟶ NMarked.{u} Unit :=
  nerveSquare (𝟙 (𝟭 (MarkedFin.{u} Unit))) MarkedFin.forgetAdded MarkedFin.inclPoint
    (𝟙 (𝟭 (MarkedFin.{u} Unit)))
    ((Category.id_comp _).trans MarkedFin.inclPoint_forgetAdded.symm)

/-- The start of the square keeps the sets. -/
@[reassoc]
theorem ι₀_forgetAddedSquare : ι₀ ≫ forgetAddedSquare.{u} = fst _ _ :=
  (ι₀_nerveSquare _ _ _ _ _).trans ((nerveHomotopy_id _).trans (Category.comp_id _))

/-- The second side of the square keeps the sets. -/
@[reassoc]
theorem one_forgetAddedSquare :
    lift (𝟙 (NMarked.{u} Unit)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫
      forgetAddedSquare = fst _ _ :=
  (one_nerveSquare _ _ _ _ _).trans ((nerveHomotopy_id _).trans (Category.comp_id _))

/-- The end of the square forgets the added point. -/
@[reassoc]
theorem ι₁_forgetAddedSquare :
    ι₁ ≫ forgetAddedSquare.{u} = nerveHomotopy MarkedFin.forgetAdded :=
  ι₁_nerveSquare _ _ _ _ _

/-- A square in the algebra over the family of a module's objects: adding the unit along the
inclusion of a point, the family being kept on the other side. -/
def IsUnitSquare (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
    (l : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ V) : Prop :=
  l ≫ q = s ▷ Δ[1] ▷ Δ[1] ≫ forgetAddedSquare ≫ NMarked.collapse ∧
    ι₀ ≫ l = fst M Δ[1] ≫ r ∧
    lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫ l = fst M Δ[1] ≫ r ∧
    ∀ k : (M ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ l))

/-- A map to the domain of bilinear functors is a unit section if it is the identity in the
second variable, over the sets with one point as second marked one, and in the first variable
the end of a unit square. -/
def IsUnitSection (i : M ⟶ selfDomain q s r) : Prop :=
  i ≫ selfDomain.toBase q s r = s ≫ NMarked.relabel MarkedFin.asSecondIndex ∧
    i ≫ selfDomain.sndVar q s r = 𝟙 M ∧
    ∃ l, IsUnitSquare q s r l ∧
      (i ≫ selfDomain.fstVar q s r) ▷ Δ[1] ≫ selfModule.homotopy q = ι₁ ≫ l

namespace IsUnitSquare

variable {l : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ V}

variable (h : IsCommutativeModule q s r)
include h

/-- There is a unit square. -/
theorem exists_unitSquare : ∃ l, IsUnitSquare q s r l := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  let i : M ⟶ M ⊗ Δ[1] := lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  have : Mono i := mono_of_mono_fac (lift_fst _ _)
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hq.exists_coCartesian_homotopy_of_mono i (fst M Δ[1] ≫ r)
    (s ▷ Δ[1] ▷ Δ[1] ≫ forgetAddedSquare ≫ NMarked.collapse) (fst M Δ[1] ≫ r)
    (by
      refine (ι₀_comp_assoc _ _).trans ?_
      rw [ι₀_forgetAddedSquare_assoc, whiskerRight_fst_assoc, Category.assoc, h.comp_eq])
    (by
      rw [← comp_whiskerRight_assoc]
      refine Eq.trans ?_ (congrArg (fun φ => φ ▷ Δ[1] ≫ _)
        (show s ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = i ≫ s ▷ Δ[1] from
          CartesianMonoidalCategory.hom_ext _ _ (by simp [i]) (by simp [i])))
      rw [comp_whiskerRight_assoc, one_forgetAddedSquare_assoc, whiskerRight_fst_assoc,
        Category.assoc, h.comp_eq])
    (by simp [i])
    (fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      refine h.isCoCartesianEdge_map _ ?_
      rw [lift_fst]
      have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
      exact (component_fst_comp (𝟙 M) k) ▸ isCoCartesianEdge_σ h.isCoCartesianFibration.1 _)
  exact ⟨l, hl₁, hl₃, hl₂, hl₄⟩

variable (hl : IsUnitSquare q s r l)
include hl

omit h in
/-- The end of a unit square lies over forgetting the added point. -/
theorem end_comp :
    (ι₁ ≫ l) ≫ q = s ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetAdded ≫ NMarked.collapse := by
  rw [Category.assoc, hl.1, ι₁_comp_assoc, ι₁_forgetAddedSquare_assoc]
  rfl

omit h in
/-- The end of a unit square ends at the family. -/
theorem ι₁_end : ι₁ ≫ ι₁ ≫ l = r := by
  obtain ⟨-, -, h₁, -⟩ := hl
  have := congrArg (ι₁ ≫ ·) h₁
  rw [ι₁_fst_assoc] at this
  exact (ι₁_comp_assoc _ _).symm.trans this

/-- The end of a unit square is a coCartesian homotopy. -/
theorem isCoCartesianEdge_end (k : M _⦋0⦌) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₁ ≫ l)) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  rw [SSet.yonedaEquiv_comp]
  refine isCoCartesianEdge_app_end hq.1 l _ ?_ hl.2.2.2
  rw [hl.2.1, ← SSet.yonedaEquiv_comp, component_fst_comp]
  exact isCoCartesianEdge_σ hq.1 _

/-- The start of the end of a unit square, the family with the unit, preserves coCartesian
edges. -/
theorem isCoCartesianEdge_start (e : M _⦋1⦌) (he : IsCoCartesianEdge s e) :
    IsCoCartesianEdge q ((ι₀ ≫ ι₁ ≫ l).app _ e) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  rw [← ι₁_comp_assoc]
  refine isCoCartesianEdge_app_end hq.1 _ e ?_ fun k => ?_
  · rw [ι₀_comp_assoc, hl.2.1, ι₀_fst_assoc]
    exact h.isCoCartesianEdge_map e he
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hl.2.2.2 _

end IsUnitSquare

namespace IsUnitSection

variable (h : IsCommutativeModule q s r)

include h in
/-- There is a unit section. -/
theorem exists_unitSection : ∃ i : M ⟶ selfDomain q s r, IsUnitSection i := by
  obtain ⟨l, hl⟩ := IsUnitSquare.exists_unitSquare h
  have hu : (ι₁ ≫ l) ≫ q = (s ≫ NMarked.relabel MarkedFin.keepNone) ▷ Δ[1] ≫
      nerveHomotopy MarkedFin.forgetMarked := by
    refine hl.end_comp.trans ?_
    exact ((congrArg (s ▷ Δ[1] ≫ ·) NMarked.forgetAdded_collapse).trans
      (comp_whiskerRight_assoc _ _ _ _).symm)
  let u : M ⟶ selfModule q :=
    TransformationArrows.mk (ι₁ ≫ l) (s ≫ NMarked.relabel MarkedFin.keepNone) hu
      (hl.isCoCartesianEdge_end h)
  have hu₁ : u ▷ Δ[1] ≫ selfModule.homotopy q = ι₁ ≫ l := TransformationArrows.mk_homotopy _ _ _ _
  have hu₂ : u ≫ selfModule.toBase q = s ≫ NMarked.relabel MarkedFin.keepNone :=
    TransformationArrows.mk_toBase _ _ _ _
  have hu₃ : u ≫ selfModule.toAlgebra q = r := by
    rw [← selfModule.ι₁_homotopy, ← ι₁_comp_assoc, hu₁, hl.ι₁_end]
  let b : M ⟶ pullback (selfModule.toBase q) (NMarked.relabel NMarked.keepFst) :=
    pullback.lift u (s ≫ NMarked.relabel MarkedFin.asSecondIndex) (by
      rw [hu₂, Category.assoc]
      refine congrArg (s ≫ ·) ?_
      exact (congrArg nerveMap (MarkedFin.relabel_comp MarkedFin.asSecondIndex NMarked.keepFst
        MarkedFin.keepNone fun _ => by
          simp [MarkedFin.asSecondIndex, NMarked.keepFst, MarkedFin.keepNone]).symm :))
  have hw : 𝟙 M ≫ h.toAlgebraOver = b ≫ selfDomain.algebraOfFirst q := by
    apply pullback.hom_ext
    · simp only [selfDomain.algebraOfFirst, b, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.id_comp, hu₃]
    · simp only [selfDomain.algebraOfFirst, b, Category.assoc, pullback.lift_snd,
        pullback.lift_snd_assoc, Category.id_comp]
      refine (Category.comp_id s).symm.trans (congrArg (s ≫ ·) ?_)
      exact (congrArg nerveMap ((MarkedFin.relabel_comp MarkedFin.asSecondIndex NMarked.keepSnd
        some fun _ => by simp [MarkedFin.asSecondIndex, NMarked.keepSnd]).trans
          (MarkedFin.relabel_some some fun _ => rfl))).symm
  let i := (selfDomain.isPullback h).lift (𝟙 M) b hw
  have hib : i ≫ selfDomain.fstOver q s r = b := (selfDomain.isPullback h).lift_snd _ _ hw
  refine ⟨i, ?_, (selfDomain.isPullback h).lift_fst _ _ hw, l, hl, ?_⟩
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.snd _ _) hib)).trans
      (pullback.lift_snd _ _ _)
  · have : i ≫ selfDomain.fstVar q s r = u :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hib)).trans
        (pullback.lift_fst _ _ _)
    rw [this, hu₁]

variable {i : M ⟶ selfDomain q s r} (hi : IsUnitSection i)
include hi h

/-- A unit section preserves coCartesian edges. -/
theorem isCoCartesianEdge_map (e : M _⦋1⦌) (he : IsCoCartesianEdge s e) :
    IsCoCartesianEdge (selfDomain.toBase q s r) (i.app _ e) := by
  obtain ⟨-, hi₂, l, hl, hi₁⟩ := hi
  refine selfDomain.isCoCartesianEdge h ?_ ?_
  · rw [selfModule.isCoCartesianEdge_toBase_iff h.isSymmetricMonoidal.isCoCartesianFibration]
    have e₁ : i ≫ selfDomain.fstVar q s r ≫ selfModule.arrow q ≫ arrowEnd V 0 =
        ι₀ ≫ ι₁ ≫ l := by
      rw [← hi₁, ι₀_comp_assoc, Category.assoc]
      exact congrArg (fun z => i ≫ selfDomain.fstVar q s r ≫ z)
        (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked).symm
    exact (congrArg (fun φ : M ⟶ V => IsCoCartesianEdge q (φ.app _ e)) e₁).mpr
      (hl.isCoCartesianEdge_start h e he)
  · exact (congrArg (fun φ : M ⟶ M => IsCoCartesianEdge s (φ.app _ e)) hi₂).mpr he

end IsUnitSection

end InfinityCat
