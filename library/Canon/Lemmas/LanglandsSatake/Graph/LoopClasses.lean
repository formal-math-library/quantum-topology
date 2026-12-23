import Canon.Lemmas.LanglandsSatake.Graph.GroupGraph
import Canon.Lemmas.LanglandsSatake.Graph.RelationAlgebra

/-!
# Windows and classes of loops over a field

Over any field of values, two bounded loops have the same windows exactly when they agree modulo
arcs on the right, and translates of bounded loops by bounded loops are bounded. So the pairs of
windows of `g` and of `g h` determine the loops `g` and `h` modulo `(g, h) ↦ (g η, η⁻¹ h)`.

## Main results

* `LanglandsSatake.mem_range_toLoopGroup_iff`: the arcs among the loops.
* `LanglandsSatake.map_window_down`: the window is that of the translated trivial lattice.
* `LanglandsSatake.window_eq_iff`: windows are classes.
* `LanglandsSatake.isBounded_mul`: levels add.
* `LanglandsSatake.window_pair_eq_iff`: the fibres of the twisted product.
-/

noncomputable section

open Matrix LaurentSeries
open AlgebraicGeometry (LoopGroup ArcGroup)
open LanglandsStatement

universe u

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {K : Type u} [Field K] [Algebra k K]

/-- A loop is an arc exactly when its matrices and those of its inverse have no polar part. -/
theorem mem_range_toLoopGroup_iff {g : LoopGroup k H K} :
    g ∈ (ArcGroup.toLoopGroup k H K).range ↔
      ∀ j a b, ρ.matrix g j a b ∈ degreeGE 0 ∧ ρ.matrix g⁻¹ j a b ∈ degreeGE 0 := by
  let ψ : PowerSeries K →ₐ[k] LaurentSeries K := LaurentSeries.ofPowerSeriesAlgHom k K
  have hrange : ∀ r, r ∈ degreeGE (0 : ℤ) ↔ r ∈ ψ.range := fun r =>
    LaurentSeries.mem_degreeGE_zero_iff
  constructor
  · rintro ⟨h, rfl⟩ j a b
    refine ⟨(hrange _).2 ⟨_, rfl⟩, ?_⟩
    rw [← map_inv]
    exact (hrange _).2 ⟨_, rfl⟩
  · intro h
    have hle : Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
        ({ρ.coeff j a b, HopfAlgebra.antipode k (ρ.coeff j a b)} : Set H)) ≤
          ψ.range.comap g.val.ofConv := by
      refine Algebra.adjoin_le fun x hx => ?_
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain ⟨j, a, b, rfl | rfl⟩ := hx
      · exact (hrange _).1 (h j a b).1
      · exact (hrange _).1 (matrix_inv_apply ρ g j a b ▸ (h j a b).2)
    rw [ρ.generates] at hle
    have hinj : Function.Injective ψ := HahnSeries.ofPowerSeries_injective
    let φ : H →ₐ[k] PowerSeries K := (AlgEquiv.ofInjective ψ hinj).symm.toAlgHom.comp
      (g.val.ofConv.codRestrict ψ.range fun x => hle (Algebra.mem_top (x := x)))
    refine ⟨HopfAlgebra.Points.ofAlgHom k H φ, Units.ext (WithConv.ofConv_injective
      (AlgHom.ext fun x => ?_))⟩
    exact congrArg Subtype.val ((AlgEquiv.ofInjective ψ hinj).apply_symm_apply
      ⟨g.val.ofConv x, hle (Algebra.mem_top (x := x))⟩)

/-- Levels add under multiplication. -/
theorem isBounded_mul {M N : ℕ} {g h : LoopGroup k H K} (hg : ρ.IsBounded M g)
    (hh : ρ.IsBounded N h) : ρ.IsBounded (M + N) (g * h) := by
  rw [ρ.isBounded_iff]
  refine fun j => ⟨fun a b => ?_, fun a b => ?_⟩ <;>
    refine degreeGE_anti (show -((M + N : ℕ) : ℤ) ≤ -(M : ℤ) + -(N : ℤ) by omega) ?_
  · rw [ρ.matrix_mul, Matrix.mul_apply]
    exact sum_mem fun c _ =>
      mul_mem_degreeGE ((matrix_mem_degreeGE ρ hg j).1 a c) ((matrix_mem_degreeGE ρ hh j).1 c b)
  · rw [_root_.mul_inv_rev, ρ.matrix_mul, Matrix.mul_apply]
    exact sum_mem fun c _ => add_comm (-(N : ℤ)) (-(M : ℤ)) ▸
      mul_mem_degreeGE ((matrix_mem_degreeGE ρ hh j).2 a c) ((matrix_mem_degreeGE ρ hg j).2 c b)

/-- The window of a loop is that of the translate of the trivial lattice. -/
theorem map_window_down {N : ℕ} {g : LoopGroup k H K} (hg : ρ.IsBounded N g) (j : Fin ρ.count) :
    (ρ.window N g j).map (LinearMap.funLeft K K ULift.up) =
      bandWindow N ((bound 0).map (mulVecLinear (ρ.matrix g j))) := by
  rw [bandWindow_map_bound_zero (matrix_mul_inv ρ g j).1 (matrix_mul_inv ρ g j).2
    ((matrix_mem_degreeGE ρ hg j).1) ((matrix_mem_degreeGE ρ hg j).2),
    MatrixRealisation.window, Submodule.map_span, ← Set.range_comp]
  rfl

/-- An arc on the right does not move the translate of the trivial lattice, and conversely. -/
theorem forall_map_bound_zero_eq_iff {g g' : LoopGroup k H K} :
    (∀ j, (bound 0).map (mulVecLinear (ρ.matrix g j)) =
        (bound 0).map (mulVecLinear (ρ.matrix g' j))) ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H K).range := by
  classical
  rw [mem_range_toLoopGroup_iff ρ]
  have key : ∀ (g g' : LoopGroup k H K) j, (bound 0).map (mulVecLinear (ρ.matrix g' j)) ≤
      (bound 0).map (mulVecLinear (ρ.matrix g j)) ↔
        ∀ a b, ρ.matrix (g⁻¹ * g') j a b ∈ degreeGE 0 := by
    intro g g' j
    constructor
    · intro h a b
      have hb : (Pi.single b 1 : Fin (ρ.size j) → LaurentSeries K) ∈ bound 0 := fun l => by
        rcases eq_or_ne l b with rfl | hl
        · simpa using algebraMap_mem_degreeGE (1 : K)
        · simp [hl, zero_mem]
      have h2 := (mem_map_mulVecLinear_iff (matrix_mul_inv ρ g j).1
        (matrix_mul_inv ρ g j).2).1 (h (Submodule.mem_map_of_mem hb)) a
      rwa [mulVecLinear_apply, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← ρ.matrix_mul]
        at h2
    · rintro h _ ⟨v, hv, rfl⟩
      refine (mem_map_mulVecLinear_iff (matrix_mul_inv ρ g j).1
        (matrix_mul_inv ρ g j).2).2 ?_
      rw [mulVecLinear_apply, Matrix.mulVec_mulVec, ← ρ.matrix_mul]
      exact mulVec_mem_bound h (by omega) hv
  constructor
  · refine fun h j a b => ⟨(key g g' j).1 (h j).ge a b, ?_⟩
    rw [_root_.mul_inv_rev, inv_inv]
    exact (key g' g j).1 (h j).le a b
  · refine fun h j => le_antisymm ((key g' g j).2 fun a b => ?_)
      ((key g g' j).2 fun a b => (h j a b).1)
    have := (h j a b).2
    rwa [_root_.mul_inv_rev, inv_inv] at this

/-- **Windows are classes**: bounded loops have the same windows exactly when they agree modulo
arcs. -/
theorem window_eq_iff {N : ℕ} {g g' : LoopGroup k H K} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') :
    (∀ j, ρ.window N g j = ρ.window N g' j) ↔
      g⁻¹ * g' ∈ (ArcGroup.toLoopGroup k H K).range := by
  rw [← forall_map_bound_zero_eq_iff ρ]
  refine forall_congr' fun j => ⟨fun h => ?_, fun h => ?_⟩
  · have hband : InBand 0 (bound 0 : Submodule K (Fin (ρ.size j) → LaurentSeries K)) :=
      ⟨le_refl _, le_refl _⟩
    refine window_injective (N := N)
      (inBand_map (by omega) (matrix_mul_inv ρ g j).1
        ((matrix_mem_degreeGE ρ hg j).1)
        ((matrix_mem_degreeGE ρ hg j).2) hband)
      (inBand_map (by omega) (matrix_mul_inv ρ g' j).1
        (matrix_mem_degreeGE ρ hg' j).1
        (matrix_mem_degreeGE ρ hg' j).2 hband) ?_
    rw [← map_window_down ρ hg, ← map_window_down ρ hg', h]
  · refine Submodule.map_injective_of_injective (LinearMap.funLeft_injective_of_surjective K K
      (ULift.up : Fin (ρ.size j) × Fin (2 * N) → ρ.Slots j N) fun p => ⟨p.down, rfl⟩) ?_
    rw [map_window_down ρ hg, map_window_down ρ hg', h]

/-- **The fibres of the twisted product**: the windows of `g` and of `g h` determine the pair
modulo arcs acting by `(g, h) ↦ (g η, η⁻¹ h)`. -/
theorem window_pair_eq_iff {a N : ℕ} {g g' h h' : LoopGroup k H K} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') (hh : ρ.IsBounded a h) (hh' : ρ.IsBounded a h') :
    (∀ j, ρ.window N g j = ρ.window N g' j ∧
        ρ.window (N + a) (g * h) j = ρ.window (N + a) (g' * h') j) ↔
      ∃ η : ArcGroup k H K, g' = g * ArcGroup.toLoopGroup k H K η ∧
        ∀ j, ρ.window a h' j = ρ.window a (ArcGroup.toLoopGroup k H K η⁻¹ * h) j := by
  have hb : ∀ η : ArcGroup k H K, ρ.IsBounded a (ArcGroup.toLoopGroup k H K η⁻¹ * h) := fun η => by
    simpa using hh.arc_mul_mul_arc η⁻¹ 1
  rw [forall_and, window_eq_iff ρ hg hg',
    window_eq_iff ρ (isBounded_mul ρ hg hh) (isBounded_mul ρ hg' hh')]
  constructor
  · rintro ⟨⟨η, hη⟩, h2⟩
    have hg'' : g' = g * ArcGroup.toLoopGroup k H K η := by rw [hη, mul_inv_cancel_left]
    refine ⟨η, hg'', (window_eq_iff ρ hh' (hb η)).2 ?_⟩
    rw [← inv_mem_iff]
    convert h2 using 1
    rw [hg'', map_inv]
    group
  · rintro ⟨η, rfl, h2⟩
    refine ⟨⟨η, by rw [inv_mul_cancel_left]⟩, ?_⟩
    rw [window_eq_iff ρ hh' (hb η), ← inv_mem_iff] at h2
    convert h2 using 1
    rw [map_inv]
    group

end LanglandsSatake

end
