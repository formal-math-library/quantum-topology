/-
Limits of paths of monopole fields with all derivatives.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupLimits

/-!
# Limits of paths of fields

Paths of fields which converge over an interval converge uniformly with all derivatives inside, and
the limit is unique.

## Main results

* `FurtherProofs.MonopoleKnot.tendsToPath_iff`: the time component is left out.
* `FurtherProofs.MonopoleKnot.TendsToPath.isSupClose`: uniform convergence inside.
* `FurtherProofs.MonopoleKnot.tendsToPath_of_isSupClose`: uniform convergence suffices.
* `FurtherProofs.MonopoleKnot.TendsToPath.eq`: limits are unique.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The one-form without time component and the spinor as a point of the space of pairs. -/
def fieldToPair : (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] PairSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons 0 q.1), q.2)
      map_add' := fun _ _ ↦ congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2)
        (funext fun i ↦ by refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp)) rfl)
      map_smul' := fun _ _ ↦ congrArg (WithLp.toLp 2) (Prod.ext (congrArg (WithLp.toLp 2)
        (funext fun i ↦ by refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp)) rfl) }

/-- A pair without the time component of the one-form. -/
def pairToField : PairSpace →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ (fun i ↦ q.fst i.succ, q.snd)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- The time component of the one-form of a pair. -/
def pairToTime : PairSpace →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ q.fst 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {w w' : ℝ → MonopoleFloer.Field Y} {J : Set ℝ}
include he

section Slices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The norms over a slice. -/
theorem supSize_slice_le {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) (t : ℝ)
    (k : ℕ) : supSize e univ k (fun y ↦ f (t, y)) ≤
      supSize (cylinderFrame e) ({t} ×ˢ univ) k f := by
  induction k generalizing f with
  | zero => exact iSup₂_le fun y _ ↦ le_biSup (fun p ↦ ‖f p‖ₑ) (mk_mem_prod rfl (mem_univ y))
  | succ k ih =>
    rw [supSize_succ, supSize_succ, Fin.sum_univ_succ (n := 3)]
    refine add_le_add (ih hf) (le_trans (Finset.sum_le_sum fun i _ ↦ ?_) le_add_self)
    refine le_trans (le_of_eq (congrArg _ (funext fun y ↦ ?_))) (ih (contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) i.succ) hf))
    exact (PropertyP.frameDeriv_cylinderFrame_succ (f := e) (p := (t, y))
      (hf.mdifferentiableAt (by simp)) i).symm

/-- Functions which approach each other do so on the slices. -/
theorem IsSupClose.slice {α : Type*} {l : Filter α} {f f' : α → ℝ × Y → V}
    (hf : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (f a))
    (hf' : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (f' a)) {t : ℝ} {k : ℕ}
    (h : IsSupClose (cylinderFrame e) ({t} ×ˢ univ) k l f f') :
    IsSupClose e univ k l (fun a y ↦ f a (t, y)) fun a y ↦ f' a (t, y) :=
  tendsto_zero_of_le_mul ENNReal.one_ne_top h <| Eventually.of_forall fun a ↦ by
    rw [one_mul]
    exact supSize_slice_le he ((hf a).sub (hf' a)) t k

/-- The norms of a function that does not depend on the time. -/
theorem supSize_comp_snd_le {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (K : Set (ℝ × Y))
    (k : ℕ) : supSize (cylinderFrame e) K k (fun p ↦ f p.2) ≤ supSize e univ k f := by
  induction k generalizing f with
  | zero => exact iSup₂_le fun p _ ↦ le_biSup (fun y ↦ ‖f y‖ₑ) (mem_univ p.2)
  | succ k ih =>
    rw [supSize_succ, supSize_succ, Fin.sum_univ_succ (n := 3)]
    simp only [PropertyP.frameDeriv_cylinderFrame_comp_snd hf, Fin.cases_zero, Fin.cases_succ]
    rw [supSize_zero, zero_add]
    exact add_le_add (ih hf) (Finset.sum_le_sum fun i _ ↦ ih
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf))

end Slices

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit he [T2Space Y] [CompactSpace Y] in
/-- Paths which converge do so over smaller sets of times. -/
theorem TendsToPath.mono (h : TendsToPath e J z w) {I : Set ℝ} (hI : I ⊆ J) :
    TendsToPath e I z w := fun a ha b hb ↦ h a (hI ha) b (hI hb)

omit he [T2Space Y] [CompactSpace Y] in
/-- Subsequences have the same limit. -/
theorem TendsToPath.comp (h : TendsToPath e J z w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendsToPath e J (fun n ↦ z (φ n)) w := fun a ha b hb k ↦ (h a ha b hb k).comp hφ

/-- The convergence of paths by functions on the cylinder without time component. -/
theorem tendsToPath_iff (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) :
    TendsToPath e J z w ↔ ∀ a ∈ J, ∀ b ∈ J, ∀ k, Tendsto (fun n ↦
      sobolevSize (cylinderFrame e) (Icc a b ×ˢ univ) k
        (cylinderField (z n) - cylinderField w)) atTop (𝓝 0) := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hK (a b : ℝ) : IsCompact (Icc a b ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ forall_congr' fun k ↦
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le hc (hK a b) (contMDiff_const (c := pairToField)) k
    have hs {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :=
      contMDiff_slabField (c := 0) contMDiff_const hw
    exact tendsto_zero_of_le_mul ENNReal.coe_ne_top h <| Eventually.of_forall fun n ↦
      hC _ ((hs (hz n)).sub (hs hw))
  · obtain ⟨C, hC⟩ := exists_sobolevSize_apply_le hc (hK a b) (contMDiff_const (c := fieldToPair)) k
    refine tendsto_zero_of_le_mul ENNReal.coe_ne_top h <| Eventually.of_forall fun n ↦
      le_trans (le_of_eq ?_)
        (hC _ ((contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw)))
    exact congrArg _ (funext fun p ↦
      (map_sub fieldToPair (cylinderField (z n) p) (cylinderField w p)).symm)

/-- Paths that converge do so uniformly with all derivatives inside. -/
theorem TendsToPath.isSupClose (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) {K : Set (ℝ × Y)} (hK : IsCompact K)
    (hKab : K ⊆ Ioo a b ×ˢ univ) (k : ℕ) : IsSupClose (cylinderFrame e) K k atTop
      (fun n ↦ cylinderField (z n)) fun _ ↦ cylinderField w := by
  have hKi : K ⊆ interior (Icc a b ×ˢ univ) := by
    rwa [interior_prod_eq, interior_Icc, interior_univ]
  obtain ⟨C, hC⟩ := exists_supSize_le (isLocalFrameOn_cylinderFrame he) hK hKi k
    ((Fin 3 → ℝ) × ℍ[ℝ])
  exact tendsto_zero_of_le_mul ENNReal.coe_ne_top ((tendsToPath_iff he hz hw).1 h a ha b hb _)
    (Eventually.of_forall fun n ↦
      hC _ ((contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw)))

/-- Paths that converge uniformly with all derivatives converge. -/
theorem tendsToPath_of_isSupClose (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w)
    (h : ∀ a ∈ J, ∀ b ∈ J, ∀ k, IsSupClose (cylinderFrame e) (Icc a b ×ˢ univ) k atTop
      (fun n ↦ cylinderField (z n)) fun _ ↦ cylinderField w) : TendsToPath e J z w := by
  refine (tendsToPath_iff he hz hw).2 fun a ha b hb k ↦ ?_
  obtain ⟨C, hC⟩ := exists_sobolevSize_le (isLocalFrameOn_cylinderFrame he)
    (isCompact_Icc.prod (isCompact_univ (X := Y)) : IsCompact (Icc a b ×ˢ univ)) k
    ((Fin 3 → ℝ) × ℍ[ℝ])
  exact tendsto_zero_of_le_mul ENNReal.coe_ne_top (h a ha b hb k) <| Eventually.of_forall fun n ↦
    hC _ ((contMDiff_cylinderField (hz n)).sub (contMDiff_cylinderField hw))

omit he [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Smooth paths which agree inside an interval agree at the ends. -/
theorem eqOn_Icc_of_eqOn_Ioo (hw : IsSmoothFamily w) (hw' : IsSmoothFamily w') {a b : ℝ}
    (hab : a < b) (h : EqOn w w' (Ioo a b)) : EqOn w w' (Icc a b) := fun t ht ↦ by
  have hc {x : ℝ → MonopoleFloer.Field Y} (hx : IsSmoothFamily x) (y : Y) :
      Continuous fun s ↦ cylinderField x (s, y) :=
    (contMDiff_cylinderField hx).continuous.comp (Continuous.prodMk_left y)
  have h1 (y : Y) : cylinderField w (t, y) = cylinderField w' (t, y) := by
    have h2 : EqOn (fun s ↦ cylinderField w (s, y)) (fun s ↦ cylinderField w' (s, y)) (Ioo a b) :=
      fun s hs ↦ congrArg (fun x ↦ (x.1 y, x.2 y)) (h hs)
    have h3 := h2.closure (hc hw y) (hc hw' y)
    rw [closure_Ioo hab.ne] at h3
    exact h3 ht
  exact Prod.ext (funext fun y ↦ congrArg Prod.fst (h1 y)) (funext fun y ↦ congrArg Prod.snd (h1 y))

/-- **Limits are unique.** -/
theorem TendsToPath.eq (h : TendsToPath e J z w) (h' : TendsToPath e J z w')
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) (hw' : IsSmoothFamily w') {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) : w t = w' t := by
  refine eqOn_Icc_of_eqOn_Ioo hw hw' hab (fun s hs ↦ ?_) ht
  suffices h1 : ∀ y, cylinderField w (s, y) = cylinderField w' (s, y) from
    Prod.ext (funext fun y ↦ congrArg Prod.fst (h1 y)) (funext fun y ↦ congrArg Prod.snd (h1 y))
  intro y
  have hK : IsCompact ({(s, y)} : Set (ℝ × Y)) := isCompact_singleton
  have hKab : ({(s, y)} : Set (ℝ × Y)) ⊆ Ioo a b ×ˢ univ :=
    singleton_subset_iff.2 ⟨hs, mem_univ y⟩
  exact tendsto_nhds_unique
    ((h.isSupClose he hz hw ha hb hK hKab 0).tendsto_apply (mem_singleton _))
    ((h'.isSupClose he hz hw' ha hb hK hKab 0).tendsto_apply (mem_singleton _))

end FurtherProofs.MonopoleKnot
