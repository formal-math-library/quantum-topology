/-
The cyclic cover of a belt.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Bordism.Transfer
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.Belt
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.RootCover

/-!
# The cyclic cover of a belt

The roots of the map to the circle of a belt contain the plane times the circle, by
`(w, z) ↦ ((w, z ^ p), z)`; the part over the exterior is connected when the exterior is.

## Main definitions and results

* `Knot.CassonGordon.Belt.lift`, `Knot.CassonGordon.Belt.isOpenEmbedding_lift`.
* `Knot.CassonGordon.Belt.preconnectedSpace_coverExterior`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.Belt

open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] (p : ℕ) [NeZero p] (β : Belt N)

/-- The plane times the circle in the cover. -/
def lift (x : ℂ × Circle) : RootSpace p β.angle :=
  RootSpace.mk (β.map (x.1, x.2 ^ p)) x.2 (β.angle_map (x.1, x.2 ^ p)).symm

omit [IsManifold (𝓡 3) ∞ N] [NeZero p] in
/-- The projection of a lifted point. -/
@[simp]
theorem proj_lift (x : ℂ × Circle) : (β.lift p x).proj = β.map (x.1, x.2 ^ p) := rfl

omit [IsManifold (𝓡 3) ∞ N] [NeZero p] in
/-- The root of a lifted point. -/
@[simp]
theorem root_lift (x : ℂ × Circle) : (β.lift p x).root = x.2 := rfl

omit [IsManifold (𝓡 3) ∞ N] [NeZero p] in
/-- The lift is injective. -/
theorem lift_injective : Injective (β.lift p) := fun x y h =>
  Prod.ext (show (x.1, x.2 ^ p).1 = (y.1, y.2 ^ p).1 from congrArg Prod.fst
    (β.isOpenEmbedding.injective (a₁ := (x.1, x.2 ^ p)) (a₂ := (y.1, y.2 ^ p))
    (congrArg RootSpace.proj h)))
    (congrArg RootSpace.root h)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The action on lifted points. -/
theorem smul_lift (g : Multiplicative (ZMod p)) (x : ℂ × Circle) :
    g • β.lift p x = β.lift p (x.1, ZMod.toCircle g.toAdd * x.2) := by
  refine RootSpace.ext ?_ rfl
  rw [RootSpace.proj_smul, proj_lift, proj_lift, mul_pow, RootSpace.toCircle_pow, one_mul]

/-- The lift is a local diffeomorphism. -/
theorem isLocalDiffeomorph_lift :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ (β.lift p) := by
  refine RootSpace.isLocalDiffeomorph_of_proj_comp ?_ fun x => ?_
  · exact RootSpace.continuous_mk (β.isOpenEmbedding.continuous.comp
      (g := β.map) (f := fun x : ℂ × Circle => (x.1, x.2 ^ p)) (by fun_prop)) continuous_snd
      fun x => (β.angle_map (x.1, x.2 ^ p)).symm
  · exact IsLocalDiffeomorphAt.comp (𝓡 3) N (g := β.map)
      (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph x.1).prodMap
        (isLocalDiffeomorphAt_pow (NeZero.pos p) x.2)) (β.isLocalDiffeomorph _)

/-- The lift is an open embedding. -/
theorem isOpenEmbedding_lift : IsOpenEmbedding (β.lift p) :=
  (β.isLocalDiffeomorph_lift p).isLocalHomeomorph.isOpenEmbedding_of_injective (β.lift_injective p)

omit [IsManifold (𝓡 3) ∞ N] [NeZero p] in
/-- A point over the belt is a lifted point. -/
theorem exists_lift_eq {y : RootSpace p β.angle} (hy : y.proj ∈ range β.map) :
    ∃ w, β.lift p (w, y.root) = y := by
  obtain ⟨⟨w, u⟩, h⟩ := hy
  have hu : u = y.root ^ p := by rw [RootSpace.root_pow, ← h, β.angle_map]
  exact ⟨w, RootSpace.ext (by rw [proj_lift, ← hu, h]) rfl⟩

variable [T2Space N]

/-- The part of the cover over the exterior. -/
def coverExterior : TopologicalSpace.Opens (RootSpace p β.angle) :=
  ⟨RootSpace.proj ⁻¹' β.exterior, β.exterior.isOpen.preimage RootSpace.continuous_proj⟩

omit [IsManifold (𝓡 3) ∞ N] [NeZero p] in
/-- The lifted points over the exterior. -/
theorem lift_mem_coverExterior_iff (x : ℂ × Circle) :
    β.lift p x ∈ β.coverExterior p ↔ 1 < ‖x.1‖ :=
  β.map_mem_exterior_iff _

/-- **The part over a connected exterior is connected**: the map to the circle has degree one on
the circles of the belt. -/
theorem preconnectedSpace_coverExterior [PreconnectedSpace ↥β.exterior] :
    PreconnectedSpace ↥(β.coverExterior p) := by
  let π : ↥(β.coverExterior p) → ↥β.exterior := fun y => ⟨RootSpace.proj y.1, y.2⟩
  have hπc : Continuous π :=
    (RootSpace.continuous_proj.comp continuous_subtype_val).subtype_mk _
  have hopen : IsOpenMap π := by
    intro U hU
    have h1 : IsOpen (RootSpace.proj '' (Subtype.val '' U)) :=
      (RootSpace.isLocalDiffeomorph_proj (p := p) (d := 3)
        (f := β.angle)).isLocalHomeomorph.isOpenMap
        _
        ((β.coverExterior p).isOpen.isOpenMap_subtype_val U hU)
    convert h1.preimage continuous_subtype_val
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.1, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
      exact ⟨z, hz, Subtype.ext h⟩
  let ι : ↥(β.coverExterior p) → ↥β.exterior × Circle := fun y => (π y, RootSpace.root y.1)
  have hι : IsClosedEmbedding ι := by
    refine IsClosedEmbedding.mk ⟨?_, fun a b h => ?_⟩ ?_
    · refine IsInducing.of_comp (hπc.prodMk (RootSpace.continuous_root.comp continuous_subtype_val))
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    · have h1 : RootSpace.proj a.1 = RootSpace.proj b.1 :=
        congrArg (fun q : ↥β.exterior × Circle => (q.1 : N)) h
      have h2 : RootSpace.root a.1 = RootSpace.root b.1 :=
        congrArg (fun q : ↥β.exterior × Circle => q.2) h
      exact Subtype.ext (RootSpace.ext h1 h2)
    · convert isClosed_eq (continuous_snd.pow p)
        (β.angle.continuous.comp (continuous_subtype_val.comp continuous_fst)) using 1
      ext q
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.1.root_pow, fun h => ⟨⟨RootSpace.mk q.1 q.2 h, q.1.2⟩, rfl⟩⟩
  have hclosed : IsClosedMap π := isClosedMap_fst_of_compactSpace.comp hι.isClosedMap
  refine preconnectedSpace_iff_clopen.2 fun S hS => ?_
  by_contra hcon
  rw [not_or] at hcon
  have key : ∀ S : Set ↥(β.coverExterior p), IsClopen S → S.Nonempty → ∀ z : Circle,
      (⟨β.lift p (2, z), (β.lift_mem_coverExterior_iff p _).2 (by norm_num)⟩ :
        ↥(β.coverExterior p)) ∈ S := by
    intro S hS hne
    have hall : π '' S = univ := IsClopen.eq_univ ⟨hclosed S hS.1, hopen S hS.2⟩ (hne.image π)
    obtain ⟨y, hy, hy2⟩ := hall.ge (mem_univ
      ⟨β.map (2, 1), (β.map_mem_exterior_iff _).2 (by norm_num)⟩)
    have hp : RootSpace.proj y.1 = β.map (2, 1) := congrArg Subtype.val hy2
    obtain ⟨w, hw⟩ := β.exists_lift_eq p (y := y.1) ⟨_, hp.symm⟩
    have hw2 : w = 2 := by
      rw [← hw, proj_lift] at hp
      exact congrArg Prod.fst (β.isOpenEmbedding.injective hp)
    subst hw2
    let c : Circle → ↥(β.coverExterior p) := fun z =>
      ⟨β.lift p (2, z), (β.lift_mem_coverExterior_iff p _).2 (by norm_num)⟩
    have hc : Continuous c :=
      ((β.isOpenEmbedding_lift p).continuous.comp (Continuous.prodMk_right 2)).subtype_mk _
    have hsub : range c ⊆ S :=
      (isPreconnected_range hc).subset_isClopen hS ⟨y, ⟨y.1.root, Subtype.ext hw⟩, hy⟩
    exact fun z => hsub ⟨z, rfl⟩
  exact key Sᶜ hS.compl (nonempty_compl.2 hcon.2) 1 (key S hS (nonempty_iff_ne_empty.2 hcon.1) 1)

end FurtherProofs.RationalSurgery.Knot.CassonGordon.Belt
