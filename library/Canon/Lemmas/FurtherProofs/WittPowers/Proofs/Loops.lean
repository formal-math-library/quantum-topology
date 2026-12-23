/-
The loops of the space of objects of a complete fold Segal space, and the boundaries they fill.
-/
import Canon.FusionFieldTheory.Proofs.Core.PathArrow
import Canon.FusionFieldTheory.Proofs.Core.Truncation
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.FurtherProofs.WittPowers.Basic

/-!
# Loops of objects

In a complete fold Segal space the loops of the space of objects at an object are its invertible
endomorphisms, a union of path components of the space of endomorphisms. So they fill the
boundaries that the endomorphisms fill, and they are the path component of the identity when all
invertible endomorphisms are joined to it. A path component of a Kan complex fills the boundary of
a simplex as soon as its loops fill the boundary one dimension below.

## Main results

* `FurtherProofs.WittPowers.exists_isWeakEquivalence_loops`
* `FurtherProofs.WittPowers.fills_loops_core`
* `FurtherProofs.WittPowers.fills_component_succ_of_loops`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen NUpleSimplicialSpace FusionFieldTheory

noncomputable section

namespace FurtherProofs.WittPowers

/-- The boundary of a point is empty, so it is filled. -/
theorem fills_component_zero (K : SSet.{0}) (x : K _⦋0⦌) : Fills (component K x) 0 := fun f =>
  ⟨SSet.const ⟨x, mem_componentsSubcomplex_zero.2 rfl⟩, by ext⟩

/-- A path component of a Kan complex fills the boundary of a simplex as soon as its loops fill
the boundary one dimension below. -/
theorem fills_component_succ_of_loops {K : SSet.{0}} [SSet.KanComplex K] (x : K _⦋0⦌) {m : ℕ}
    (h : Fills (loops K x) m) : Fills (component K x) (m + 1) := fun f => by
  let i := (componentsSubcomplex K {SSet.π₀.mk x}).ι
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (hoPullback (SSet.const x : Δ[0] ⟶ K) (𝟙 K)) :=
    kanComplex_hoPullback _ _
  have : Fibration (hoPullback.snd (SSet.const x : Δ[0] ⟶ K) (𝟙 K)) :=
    fibration_hoPullback_snd _ _
  have hw := isWeakEquivalence_hoPullback_lift_id (SSet.const x : Δ[0] ⟶ K)
  obtain ⟨g, hg⟩ := Core.exists_extension_of_fibration
    (p := hoPullback.snd (SSet.const x : Δ[0] ⟶ K) (𝟙 K)) (f ≫ i)
    ((hw.exists_comp_eq_iff _).1 fun a => ⟨SSet.stdSimplex.isTerminalObj₀.from _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
    (fun v => (mem_componentsSubcomplex_zero.1 (f.app (op ⦋0⦌) v).2).symm)
    (SSet.yonedaEquiv (hoPullback.lift (a := 𝟙 Δ[0]) (b := SSet.const x)
      (f := (SSet.const x : Δ[0] ⟶ K)) (g := 𝟙 K) (by simp)))
    (by rw [← SSet.yonedaEquiv_comp, hoPullback.lift_snd, SSet.yonedaEquiv_const])
    fun a' ha' => by
      have sq := isPullback_hoPullback_map_snd_of_eq (SSet.const x : Δ[0] ⟶ K)
        (SSet.const x : Δ[0] ⟶ K) (𝟙 K) (g' := (SSet.const x : Δ[0] ⟶ K)) (by simp)
      obtain ⟨l, hl⟩ := h (sq.lift a' (SSet.stdSimplex.isTerminalObj₀.from _)
        (by rw [ha', SSet.comp_const]))
      refine ⟨l ≫ hoPullback.map (f := (SSet.const x : Δ[0] ⟶ K)) (g := SSet.const x)
        (f' := SSet.const x) (g' := 𝟙 K) (𝟙 _) (SSet.const x) (𝟙 K) (by simp) (by simp), ?_, ?_⟩
      · rw [reassoc_of% hl, sq.lift_fst]
      · rw [Category.assoc, hoPullback.map_snd, ← Category.assoc, SSet.comp_const]
  obtain ⟨k, hk⟩ := (isComponentwiseMono_componentsSubcomplex {SSet.π₀.mk x}).exists_lift g
    fun t => by
      have ht : t ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
        simp [SSet.boundary_obj_eq_univ 0 (m + 1)]
      exact ⟨f.app _ ⟨t, ht⟩, (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨t, ht⟩) hg).symm⟩
  exact ⟨k, by rw [← cancel_mono i, Category.assoc, hk, hg]⟩

/-- A map to the space of arrows from `x` to `y` whose vertices are invertible lifts to the space
of invertible arrows. -/
theorem exists_lift_invMapInclusion (Z : SimplicialObject SSet.{0}) (x y : (Z _⦋0⦌) _⦋0⦌)
    {T : SSet.{0}} (g : T ⟶ mapSpace Z x y)
    (hg : ∀ t : T _⦋0⦌, IsInvertible Z
      ((hoPullback.fst _ _ : mapSpace Z x y ⟶ Z _⦋1⦌).app (op ⦋0⦌) (g.app (op ⦋0⦌) t))) :
    ∃ l : T ⟶ Core.invMapSpace Z x y, l ≫ Core.invMapInclusion Z x y = g := by
  have hr : SSet.Subcomplex.range (g ≫ (hoPullback.fst _ _ : mapSpace Z x y ⟶ Z _⦋1⦌)) ≤
      invSpace Z := range_le_invSpace _ hg
  exact ⟨(Core.isPullback_invMapInclusion Z x y).lift g (SSet.Subcomplex.lift _ hr)
    (SSet.Subcomplex.lift_ι _ _).symm, (Core.isPullback_invMapInclusion Z x y).lift_fst _ _ _⟩

/-- The inclusion of the invertible arrows from `x` to `y` into all arrows is a monomorphism. -/
theorem mono_invMapInclusion (Z : SimplicialObject SSet.{0}) (x y : (Z _⦋0⦌) _⦋0⦌) :
    Mono (Core.invMapInclusion Z x y) :=
  MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _)
    (Core.isPullback_invMapInclusion _ _ _).flip
    (MorphismProperty.monomorphisms.infer_property (invSpace Z).ι)

/-- The invertible arrows from `x` to itself are the path component of the identity when they are
all joined to it. -/
theorem exists_isIso_invMapSpace {Z : SimplicialObject SSet.{0}}
    (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (x : (Z _⦋0⦌) _⦋0⦌)
    (h : ∀ u : (mapSpace Z x x) _⦋0⦌,
      IsInvertible Z ((hoPullback.fst _ _ : mapSpace Z x x ⟶ Z _⦋1⦌).app (op ⦋0⦌) u) →
        (SSet.π₀.mk u : SSet.π₀ (mapSpace Z x x)) = SSet.π₀.mk (mapSpace.idPoint Z x)) :
    ∃ a : Core.invMapSpace Z x x ⟶ component (mapSpace Z x x) (mapSpace.idPoint Z x), IsIso a := by
  let i := Core.invMapInclusion Z x x
  let j := (componentsSubcomplex (mapSpace Z x x) {SSet.π₀.mk (mapSpace.idPoint Z x)}).ι
  have : Mono i := mono_invMapInclusion Z x x
  obtain ⟨a, ha⟩ := (isComponentwiseMono_componentsSubcomplex
    {SSet.π₀.mk (mapSpace.idPoint Z x)}).exists_lift i fun u =>
      ⟨⟨i.app _ u, mem_componentsSubcomplex_zero.2
        (h _ ((Core.exists_invMapInclusion_eq_iff _ _ _ _).1 ⟨u, rfl⟩))⟩, rfl⟩
  obtain ⟨b, hb⟩ := exists_lift_invMapInclusion Z x x j fun t => by
    have e : (hoPullback.fst _ _ : mapSpace Z x x ⟶ Z _⦋1⦌).app (op ⦋0⦌) (mapSpace.idPoint Z x) =
        (Z.σ 0).app (op ⦋0⦌) x :=
      (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg _ (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
    exact (isInvertible_congr_of_π₀_mk_eq hZ (congrArg (SSet.mapπ₀ (hoPullback.fst _ _ :
      mapSpace Z x x ⟶ Z _⦋1⦌)) (mem_componentsSubcomplex_zero.1 t.2).symm)).1
        (e ▸ isInvertible_σ_zero Z x)
  exact ⟨a, b, by rw [← cancel_mono i, Category.assoc, hb, ha, Category.id_comp],
    by rw [← cancel_mono j, Category.assoc, ha, hb, Category.id_comp]⟩

section Objects

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} (hX : IsCompleteNFoldSegal X) (x : X.Obj)

include hX

omit hX in
/-- The space of objects is the lowest level of the arrows. -/
theorem isIso_map_toZero (X : NUpleSimplicialSpace.{0} (n + 1)) :
    IsIso (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) := by
  have : IsIso (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))) :=
    ⟨fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i, by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _,
      hom_zeroIndex_ext _ _⟩
  infer_instance

/-- In a complete fold Segal space the loops of objects map to the invertible endomorphisms by a
weak equivalence. -/
theorem exists_loops_invMapSpace :
    ∃ φ : loops X.core x ⟶ Core.invMapSpace X.zeroSlice (X.objZero x) (X.objZero x),
      IsWeakEquivalence φ := by
  let t : X.core ⟶ X.zeroSlice _⦋0⦌ := X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  have : IsIso t := isIso_map_toZero X
  have hZ := isCompleteSegalSpace_zeroSlice hX
  have : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hZ.1.1 0
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  exact ⟨_, (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso t)
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)
    ((SSet.const_comp _ _).trans (Category.id_comp _).symm)).comp
      (Core.isWeakEquivalence_pathToInvArrow _ _ _ hZ)⟩

/-- An endomorphism whose arrow is invertible has an invertible class. -/
theorem isIso_homMk_of_isInvertible (u : (X.homSpace x x).Obj)
    (hu : IsInvertible X.zeroSlice
      ((hoPullback.fst _ _ : mapSpace X.zeroSlice (X.objZero x) (X.objZero x) ⟶ _).app (op ⦋0⦌)
        u)) : IsIso (hoCat.homMk u) := by
  let u' : (mapSpace X.zeroSlice (X.objZero x) (X.objZero x)) _⦋0⦌ := u
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, e⟩ :=
    mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm u')
  have he : u' = SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁) :=
    (Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv e)
  have ha : (hoPullback.fst _ _ : mapSpace X.zeroSlice (X.objZero x) (X.objZero x) ⟶ _).app
      (op ⦋0⦌) u' = a := by
    rw [he]
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg _ (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨hr, hl⟩ := (isInvertible_iff_pathPoint X.zeroSlice (isCompleteSegalSpace_zeroSlice hX).1.1
    a p q hp₀ hp₁ hq₀ hq₁).1 (ha ▸ hu)
  rw [← he] at hr hl
  obtain ⟨g, hg⟩ := hoCat.exists_homMk_comp_eq_id X u hr
  obtain ⟨g', hg'⟩ := hoCat.exists_comp_homMk_eq_id X u hl
  exact ⟨g, hg, by rwa [← show g' = g by
    rw [← Category.comp_id g', ← hg, ← Category.assoc, hg', Category.id_comp]]⟩

/-- **The loops of objects at `x` are the path component of the identity** in the space of
endomorphisms, when every invertible endomorphism of `x` is joined to the identity. -/
theorem exists_isWeakEquivalence_loops (h : HasTrivialAutomorphisms X x) :
    ∃ φ : loops X.core x ⟶ component (X.homSpace x x).core (X.idHom x), IsWeakEquivalence φ := by
  obtain ⟨φ, hφ⟩ := exists_loops_invMapSpace hX x
  obtain ⟨a, ha⟩ := exists_isIso_invMapSpace (isCompleteSegalSpace_zeroSlice hX).1.1 (X.objZero x)
    fun u hu => (h u (isIso_homMk_of_isInvertible hX x u hu)).trans
      (congrArg SSet.π₀.mk (X.idHom_eq_idPoint x))
  rw [idHom_eq_idPoint]
  exact ⟨φ ≫ a, hφ.comp (isWeakEquivalence_of_isIso a)⟩

/-- **The loops of objects at `x` fill the boundaries that the endomorphisms of `x` fill.** -/
theorem fills_loops_core {m : ℕ} (h : Fills (X.homSpace x x).core m) :
    Fills (loops X.core x) m := by
  obtain _ | m := m
  · exact fun f => ⟨hoPullback.lift (a := 𝟙 _) (b := 𝟙 _) rfl, by ext⟩
  have hZ := (isCompleteSegalSpace_zeroSlice hX).1.1
  have := hZ 0
  have := hZ 1
  have : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌)
  have := kanComplex_invSpace hZ
  have : SSet.KanComplex (loops X.core x) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (Core.invMapSpace X.zeroSlice (X.objZero x) (X.objZero x)) :=
    kanComplex_hoPullback _ _
  obtain ⟨φ, hφ⟩ := exists_loops_invMapSpace hX x
  refine (hφ.exists_comp_eq_iff _).2 fun a => ?_
  obtain ⟨g, hg⟩ := h (a ≫ Core.invMapInclusion _ _ _)
  obtain ⟨l, hl⟩ := exists_lift_invMapInclusion _ (X.objZero x) (X.objZero x) g fun t => by
    have ht : t ∈ (∂Δ[m + 1] : (Δ[m + 1] : SSet.{0}).Subcomplex).obj (op ⦋0⦌) := by
      simp [SSet.boundary_obj_eq_univ 0 (m + 1)]
    exact (Core.exists_invMapInclusion_eq_iff _ _ _ _).1
      ⟨a.app _ ⟨t, ht⟩, (congrArg (fun φ => φ.app (op ⦋0⦌) ⟨t, ht⟩) hg).symm⟩
  refine ⟨l, ?_⟩
  have : Mono (Core.invMapInclusion X.zeroSlice (X.objZero x) (X.objZero x)) :=
    mono_invMapInclusion _ _ _
  rw [← cancel_mono (Core.invMapInclusion X.zeroSlice (X.objZero x) (X.objZero x)),
    Category.assoc, hl]
  exact hg

end Objects

end FurtherProofs.WittPowers

end
