/-
Sobolev classes of sections over orbifolds on compact sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJet

/-!
# Sobolev classes of sections

A section over an orbifold is of class `L²_m` on compact sets if it is so on the manifold.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.MemLoc F m f`: the section `f` is of class `L²_m` on
  compact sets.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_of_forall_memLoc`: a section of every
  class is almost everywhere equal to a smooth one.
* `FurtherProofs.Orbifold.IsParallelPairing.memLoc`: products in dimension four.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}
  {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f g : X → V}
  {m : ℕ}

namespace MetricBundle

/-- The section `f` is of Sobolev class `L²_m` on compact sets. -/
def MemLoc (F : MetricBundle T V) (m : ℕ) (f : X → V) : Prop := F.cover.MemLoc m (f ∘ proj)

namespace MemLoc

/-- The classes decrease with the order. -/
theorem of_le {l : ℕ} (h : F.MemLoc m f) (hlm : l ≤ m) : F.MemLoc l f :=
  InstantonKnot.MetricBundle.MemLoc.of_le h hlm

/-- Sums. -/
theorem add (h : F.MemLoc m f) (h' : F.MemLoc m g) : F.MemLoc m fun x => f x + g x :=
  InstantonKnot.MetricBundle.MemLoc.add h h'

/-- Multiples. -/
theorem const_smul (h : F.MemLoc m f) (c : ℝ) : F.MemLoc m fun x => c • f x :=
  InstantonKnot.MetricBundle.MemLoc.const_smul h c

/-- Differences. -/
theorem sub (h : F.MemLoc m f) (h' : F.MemLoc m g) : F.MemLoc m fun x => f x - g x :=
  InstantonKnot.MetricBundle.MemLoc.sub h h'

/-- The classes only depend on the section up to equality almost everywhere. -/
theorem congr_ae [MeasurableSpace X] [BorelSpace X] (h : F.MemLoc m f) (hfg : f =ᵐ[T.volume] g) :
    F.MemLoc m g :=
  InstantonKnot.MetricBundle.MemLoc.congr_ae h (T.ae_volume_iff.1 hfg)

end MemLoc

/-- Smooth sections are of every class. -/
theorem IsSmooth.memLoc (hf : F.IsSmooth f) (m : ℕ) : F.MemLoc m f :=
  InstantonKnot.MetricBundle.IsSmooth.memLoc hf m

/-- Sections which are smooth on an open set and equal almost everywhere agree there. -/
theorem eqOn_of_ae_eq [MeasurableSpace X] [BorelSpace X] {O : Set X} (hO : IsOpen O)
    (hf : ∀ x ∈ O, F.IsSmoothAt f x) (hg : ∀ x ∈ O, F.IsSmoothAt g x)
    (h : ∀ᵐ x ∂T.volume, x ∈ O → f x = g x) : EqOn f g O := fun x hx => by
  have h1 := InstantonKnot.MetricBundle.eqOn_of_ae_eq (hO.preimage (continuous_proj (I := I)))
    (fun y hy => isSmoothAt_proj.1 (hf (proj y) hy))
    (fun y hy => isSmoothAt_proj.1 (hg (proj y) hy)) (T.ae_volume_iff.1 h)
    (show lift x ∈ proj ⁻¹' O by rwa [mem_preimage, proj_lift])
  rwa [Function.comp_apply, Function.comp_apply, proj_lift] at h1

omit [FiniteDimensional ℝ V] in
/-- A smooth section on the manifold which is almost everywhere a function on the orbifold is one
everywhere. -/
theorem eq_lift_of_ae_eq {w : Cover I X → V} (hw : F.cover.IsSmooth w)
    (h : f ∘ proj =ᵐ[T.cover.volume] w) (y : Cover I X) : w y = w (lift (proj y)) := by
  set m := base y
  set k := T.cover.index (lift (proj y))
  have hm : IsMatched m (lift (proj y)) := isMatched_base y
  have hk : lift (proj y) ∈ T.cover.source k := T.cover.mem_source_index _
  have hU := (move m).open_source.inter (T.cover.isOpen_source k)
  have h1 := Measure.eqOn_open_of_ae_eq (μ := T.cover.volume)
    (f := F.cover.read (T.carry m k) w ∘ move m) (g := F.cover.read k w) ?_ hU
    ((hw (T.carry m k)).continuousOn.comp ((move m).continuousOn.mono inter_subset_left)
      fun z hz => T.mem_source_carry hz.1 hz.2) ((hw k).continuousOn.mono inter_subset_right)
      ⟨hm.1, hk⟩
  · have h2 : F.cover.turn k (lift (proj y)) (w (move m (lift (proj y)))) =
        F.cover.turn k (lift (proj y)) (w (lift (proj y))) := by
      rw [← F.turn_carry hm hk]
      exact h1.trans (congrArg (fun A : V ≃ₗᵢ[ℝ] V => A _) (F.turn_carry hm hk).symm)
    rwa [(F.cover.turn k _).injective.eq_iff, move_base] at h2
  · refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [h, (T.isIdentification_move m).ae_comp h,
      measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular] with z h1 h2 h3 hz
    have hr : z ∈ regular := not_not.1 h3
    have h4 := read_carry (F := F) ⟨hz.1, .inl hr⟩ hz.2 f
    simp only [InstantonKnot.MetricBundle.read, Function.comp_apply] at h4 h1 h2 ⊢
    rw [← h1, ← h4]
    exact congrArg _ (h2 ⟨hz.1, hr⟩).symm

/-- **Smoothness.**  A section of every class is almost everywhere equal to a smooth one. -/
theorem exists_isSmooth_of_forall_memLoc [MeasurableSpace X] [BorelSpace X]
    (h : ∀ m, F.MemLoc m f) : ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w := by
  obtain ⟨w, hw, hfw⟩ := InstantonKnot.MetricBundle.exists_isSmooth_of_forall_memLoc h
  have h1 : (w ∘ lift) ∘ proj = w := funext fun y => (eq_lift_of_ae_eq hw hfw y).symm
  refine ⟨w ∘ lift, (congrArg F.cover.IsSmooth h1).mpr hw, T.ae_volume_iff.2 ?_⟩
  exact hfw.mono fun y hy => hy.trans (congrFun h1 y).symm

/-- Sections of local class `L²_1`. -/
theorem IsLocalJet.memLoc [MeasurableSpace X] [BorelSpace X] {a : X → PiLp 2 fun _ : Fin n => V}
    (h : F.IsLocalJet f a) : F.MemLoc 1 f :=
  InstantonKnot.MetricBundle.IsLocalJet.memLoc h.comp_proj

end MetricBundle

/-- Images under parallel linear maps. -/
theorem IsParallel.memLoc {L : V →ₗ[ℝ] V'} (hL : IsParallel F F' L) (h : F.MemLoc m f) :
    F'.MemLoc m fun x => L (f x) :=
  InstantonKnot.IsParallel.memLoc hL h

/-- **Products in dimension four.** -/
theorem IsParallelPairing.memLoc {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (hE : finrank ℝ E = 4) {f' : X → V'} (h : F.MemLoc (m + 1) f) (h' : F'.MemLoc (m + 1) f') :
    F''.MemLoc m fun x => B (f x) (f' x) :=
  InstantonKnot.IsParallelPairing.memLoc hB hE h h'

/-- Products with smooth sections. -/
theorem IsParallelPairing.memLoc_of_isSmooth {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : IsParallelPairing F F' F'' B) {f' : X → V'} (hf : F.IsSmooth f) (h' : F'.MemLoc m f') :
    F''.MemLoc m fun x => B (f x) (f' x) :=
  InstantonKnot.IsParallelPairing.memLoc_of_isSmooth hB hf h'

end FurtherProofs.Orbifold
