/-
Disjoint unions of coloured surfaces.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Tiles
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.SumMaps

/-!
# Disjoint unions of coloured surfaces

Any two coloured surfaces have a disjoint union.

## Main definitions

* `FurtherTheorems.GraphHQFT.LabelledSurface.sum`: the disjoint union.

## Main results

* `FurtherTheorems.GraphHQFT.TiledSurface.degree_eq_of_carries`: degrees in a part of a surface.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

namespace TiledSurface

theorem centre_mem : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile :=
  ⟨by norm_num, by norm_num⟩

/-- Different marked points are different points. -/
theorem injective_mark (M : TiledSurface X x) : Function.Injective fun a => M.tile a (1 / 2, 0) :=
  fun a b h => by
    by_contra hab
    exact (M.tile_disjoint a b hab).ne_of_mem ⟨_, centre_mem, rfl⟩ ⟨_, centre_mem, rfl⟩ h

/-- A track has the same degree in a part of a surface and in the surface. -/
theorem degree_eq_of_carries (φ : FundamentalGroup.Concat X x ≃* G) {M L : TiledSurface X x}
    {i : M.M → L.M} (hi : ∀ (m : M.Off) h, L.charMap.1 ⟨i m.1, h⟩ = M.charMap.1 m) {a : Fin M.marks}
    {b : Fin L.marks} (ht : EqOn (L.tile b) (i ∘ M.tile a) unitTile) {p : M.Point} {q : L.Point}
    {γ : M.Track p a} {γ' : L.Track q b} (h : Carries i γ γ') : degree φ γ' = degree φ γ := by
  obtain ⟨δ, δ', rfl, rfl, H⟩ := h
  have key : ∀ (w : L.Off) (m : M.Off), (w : L.M) = i m → L.charMap.1 w = M.charMap.1 m := by
    rintro ⟨_, hw⟩ m rfl
    exact hi m hw
  refine congrArg (fun p => φ (.op (FundamentalGroup.fromPath p)))
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_)))
  have hl : ∀ s, (L.loop b s : L.M) = i (M.loop a s) := fun s =>
    ht ⟨(FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s).1,
      (FurtherTheory.GraphHQFT.RibbonGraph.meridian_mem_box s).2.2⟩
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
  refine key _ _ ?_
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  exacts [H _, hl _, H _]

section Sum

variable (M N : TiledSurface X x)

/-- The tiles in the disjoint union. -/
def sumTile : Fin M.marks ⊕ Fin N.marks → ℝ × ℝ → M.M ⊕ N.M
  | .inl a, q => .inl (M.tile a q)
  | .inr a, q => .inr (N.tile a q)

/-- The disjoint union without the marked points. -/
abbrev SumOff : Type :=
  ↥{m : M.M ⊕ N.M | ∀ a, sumTile M N a (1 / 2, 0) ≠ m}

/-- The map of the disjoint union. -/
def sumMap : C(SumOff M N, X) where
  toFun
    | ⟨.inl m, h⟩ => M.charMap.1 ⟨m, fun a e => h (.inl a) (congrArg _ e)⟩
    | ⟨.inr m, h⟩ => N.charMap.1 ⟨m, fun a e => h (.inr a) (congrArg _ e)⟩
  continuous_toFun := by
    let B : Set (M.M ⊕ N.M) := {m | ∀ a, sumTile M N a (1 / 2, 0) ≠ m}
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨m | m, h⟩
    · exact ((IsOpenEmbedding.inl.restrictPreimage B).continuousAt_iff (x := ⟨m, h⟩)).1
        (M.charMap.1.continuous.comp (continuous_subtype_val.subtype_mk
          fun (m : ↥(Sum.inl ⁻¹' B)) a e => m.2 (.inl a) (congrArg _ e))).continuousAt
    · exact ((IsOpenEmbedding.inr.restrictPreimage B).continuousAt_iff (x := ⟨m, h⟩)).1
        (N.charMap.1.continuous.comp (continuous_subtype_val.subtype_mk
          fun (m : ↥(Sum.inr ⁻¹' B)) a e => m.2 (.inr a) (congrArg _ e))).continuousAt

theorem sumTile_disjoint : ∀ a b, a ≠ b →
    Disjoint (sumTile M N a '' unitTile) (sumTile M N b '' unitTile) := by
  rintro (a | a) (b | b) h <;> refine disjoint_left.2 ?_ <;>
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h'⟩
  · exact (M.tile_disjoint a b fun e => h (congrArg _ e)).ne_of_mem ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
      (Sum.inl_injective h').symm
  · cases h'
  · cases h'
  · exact (N.tile_disjoint a b fun e => h (congrArg _ e)).ne_of_mem ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
      (Sum.inr_injective h').symm

/-- The disjoint union of two marked surfaces. -/
def sum : TiledSurface X x where
  toPointedClosedManifold :=
    FieldTheoryResults.HQFTUnique.sumPointed M.toPointedClosedManifold N.toPointedClosedManifold
  marks := M.marks + N.marks
  sign a := Sum.elim M.sign N.sign (finSumFinEquiv.symm a)
  tile a := sumTile M N (finSumFinEquiv.symm a)
  isTile a := by
    cases finSumFinEquiv.symm a with
    | inl a =>
      exact (M.isTile a).comp isLocalDiffeomorph_inl.contMDiff Sum.inl_injective
        (M.orientation.isPreserving_inl _)
    | inr a =>
      exact (N.isTile a).comp isLocalDiffeomorph_inr.contMDiff Sum.inr_injective
        (ManifoldOrientation.isPreserving_inr _ N.orientation)
  tile_disjoint a b h := sumTile_disjoint M N _ _ (finSumFinEquiv.symm.injective.ne h)
  mark_notMem a := by
    cases finSumFinEquiv.symm a with
    | inl a =>
      rintro (⟨m, hm, h⟩ | ⟨m, -, h⟩)
      · exact M.mark_notMem a (Sum.inl_injective h ▸ hm)
      · cases h
    | inr a =>
      rintro (⟨m, -, h⟩ | ⟨m, hm, h⟩)
      · cases h
      · exact N.mark_notMem a (Sum.inr_injective h ▸ hm)
  charMap := ⟨(sumMap M N).comp ⟨fun m => ⟨m.1, fun a e => m.2 (finSumFinEquiv a) (by
    simpa using e)⟩, by fun_prop⟩, by
      rintro ⟨_, h⟩ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      exacts [M.charMap.2 _ hm, N.charMap.2 _ hm]⟩

/-- The inclusion of `M` in the disjoint union, off the marked points. -/
def sumInl : C(M.Off, (M.sum N).Off) where
  toFun m := ⟨.inl m.1, fun a => by
    change sumTile M N (finSumFinEquiv.symm a) (1 / 2, 0) ≠ .inl m.1
    cases finSumFinEquiv.symm a with
    | inl a => exact fun h => m.2 a (Sum.inl_injective h)
    | inr a => exact fun h => by cases h⟩
  continuous_toFun := (continuous_inl.comp continuous_subtype_val).subtype_mk _

/-- The inclusion of `N` in the disjoint union, off the marked points. -/
def sumInr : C(N.Off, (M.sum N).Off) where
  toFun m := ⟨.inr m.1, fun a => by
    change sumTile M N (finSumFinEquiv.symm a) (1 / 2, 0) ≠ .inr m.1
    cases finSumFinEquiv.symm a with
    | inl a => exact fun h => by cases h
    | inr a => exact fun h => m.2 a (Sum.inr_injective h)⟩
  continuous_toFun := (continuous_inr.comp continuous_subtype_val).subtype_mk _

/-- The pushed marked points of the disjoint union. -/
def sumPushed (a : Fin M.marks ⊕ Fin N.marks) : (M.sum N).Off :=
  ⟨sumTile M N a (1 / 2, 1), fun b => by
    have h := (M.sum N).tile_ne (finSumFinEquiv a) (q := (1 / 2, 1)) ⟨by norm_num, by norm_num⟩
      (by simp) b
    change _ ≠ sumTile M N (finSumFinEquiv.symm (finSumFinEquiv a)) _ at h
    rwa [Equiv.symm_apply_apply] at h⟩

end Sum

end TiledSurface

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace LabelledSurface

open TiledSurface

variable (M N : LabelledSurface S φ)

/-- The tracks in the disjoint union. -/
def sumTrack : ∀ a : Fin M.marks ⊕ Fin N.marks,
    (p : (M.toTiledSurface.sum N.toTiledSurface).Point) × Path.Homotopic.Quotient p.1
      (sumPushed M.toTiledSurface N.toTiledSurface a)
  | .inl a => ⟨⟨sumInl M.toTiledSurface N.toTiledSurface (M.track a).1.1,
      .inl ⟨_, (M.track a).1.2, rfl⟩⟩, (M.track a).2.map (sumInl _ _)⟩
  | .inr a => ⟨⟨sumInr M.toTiledSurface N.toTiledSurface (N.track a).1.1,
      .inr ⟨_, (N.track a).1.2, rfl⟩⟩, (N.track a).2.map (sumInr _ _)⟩

variable {M N} in
theorem carries_inl {a : Fin M.marks} : ∀ {b}, b = .inl a →
    Carries Sum.inl (M.track a).2 (sumTrack M N b).2 := by
  rintro _ rfl
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (M.track a).2
  exact ⟨δ, δ.map (sumInl _ _).continuous, hδ,
    congrArg (fun γ : Path.Homotopic.Quotient _ _ => γ.map (sumInl _ _)) hδ, fun _ => rfl⟩

variable {M N} in
theorem carries_inr {a : Fin N.marks} : ∀ {b}, b = .inr a →
    Carries Sum.inr (N.track a).2 (sumTrack M N b).2 := by
  rintro _ rfl
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (N.track a).2
  exact ⟨δ, δ.map (sumInr _ _).continuous, hδ,
    congrArg (fun γ : Path.Homotopic.Quotient _ _ => γ.map (sumInr _ _)) hδ, fun _ => rfl⟩

/-- **The disjoint union** of two coloured surfaces. -/
def sum : LabelledSurface S φ where
  toTiledSurface := M.toTiledSurface.sum N.toTiledSurface
  track a := sumTrack M N (finSumFinEquiv.symm a)
  colour a := Sum.elim M.colour N.colour (finSumFinEquiv.symm a)
  colour_mem a := by
    obtain ⟨b, h⟩ : ∃ b, finSumFinEquiv.symm a = b := ⟨_, rfl⟩
    have ht : (M.toTiledSurface.sum N.toTiledSurface).tile a =
        sumTile M.toTiledSurface N.toTiledSurface b := congrArg (sumTile _ _) h
    have hc : Sum.elim M.colour N.colour (finSumFinEquiv.symm a) = Sum.elim M.colour N.colour b :=
      congrArg _ h
    cases b with
    | inl b =>
      exact (congrArg₂ (fun g V => S.grading.component g V) (degree_eq_of_carries φ
        (L := M.toTiledSurface.sum N.toTiledSurface) (b := a) (i := Sum.inl) (fun _ _ => rfl)
        (fun q _ => congrFun ht q) (carries_inl h)) hc).mpr (M.colour_mem b)
    | inr b =>
      exact (congrArg₂ (fun g V => S.grading.component g V) (degree_eq_of_carries φ
        (L := M.toTiledSurface.sum N.toTiledSurface) (b := a) (i := Sum.inr) (fun _ _ => rfl)
        (fun q _ => congrFun ht q) (carries_inr h)) hc).mpr (N.colour_mem b)

theorem isPart_inl : M.IsPart (M.sum N) Sum.inl := by
  refine ⟨fun _ _ => rfl, ?_, fun a => ⟨finSumFinEquiv (.inl a), ?_⟩⟩
  · rintro b ⟨m, hm⟩
    obtain ⟨c, h⟩ : ∃ c, finSumFinEquiv.symm b = c := ⟨_, rfl⟩
    have ht : (M.sum N).tile b = sumTile M.toTiledSurface N.toTiledSurface c :=
      congrArg (sumTile _ _) h
    rw [ht] at hm ⊢
    cases c with
    | inl c => exact ⟨c, rfl⟩
    | inr c => cases hm
  · have h := finSumFinEquiv.symm_apply_apply (.inl a : Fin M.marks ⊕ Fin N.marks)
    exact ⟨fun q _ => congrFun (congrArg (sumTile M.toTiledSurface N.toTiledSurface) h) q,
      carries_inl h, congrArg (Sum.elim M.colour N.colour) h⟩

theorem isPart_inr : N.IsPart (M.sum N) Sum.inr := by
  refine ⟨fun _ _ => rfl, ?_, fun a => ⟨finSumFinEquiv (.inr a), ?_⟩⟩
  · rintro b ⟨m, hm⟩
    obtain ⟨c, h⟩ : ∃ c, finSumFinEquiv.symm b = c := ⟨_, rfl⟩
    have ht : (M.sum N).tile b = sumTile M.toTiledSurface N.toTiledSurface c :=
      congrArg (sumTile _ _) h
    rw [ht] at hm ⊢
    cases c with
    | inl c => cases hm
    | inr c => exact ⟨c, rfl⟩
  · have h := finSumFinEquiv.symm_apply_apply (.inr a : Fin M.marks ⊕ Fin N.marks)
    exact ⟨fun q _ => congrFun (congrArg (sumTile M.toTiledSurface N.toTiledSurface) h) q,
      carries_inr h, congrArg (Sum.elim M.colour N.colour) h⟩

/-- **Any two coloured surfaces have a disjoint union.** -/
def sumUnion : M.DisjointUnion N (M.sum N) where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := M.orientation.isPreserving_inl _
  isPreserving_j := ManifoldOrientation.isPreserving_inr _ N.orientation
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := rfl
  charMap_i _ := rfl
  charMap_j _ := rfl
  isPart_i := isPart_inl M N
  isPart_j := isPart_inr M N

end LabelledSurface

end FurtherTheorems.GraphHQFT

end
