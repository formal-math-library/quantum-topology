/-
Paths which converge in gauges that depend on the time, with their limits.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Temporal
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Moving

/-!
# Limits in gauges which depend on the time

Let paths of fields, moved by gauge transformations `exp (i θ / 2)` which depend on the time,
converge with all derivatives, together with the time components of their connections.  Then the
paths converge after gauge transformations of the slice, to the limit moved in the same way.

## Main result

* `FurtherProofs.MonopoleKnot.tendsToPath_of_turnPath`: the limit of the paths.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include he hu hu0

/-- **Limits in gauges which depend on the time** are limits after gauge transformations of the
slice. -/
theorem tendsToPath_of_turnPath {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {z' : ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) (hz' : IsSmoothFamily z')
    {θ : ℕ → ℝ → Y → ℝ} {θ' : ℝ → Y → ℝ}
    (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
    (hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ' p.1 p.2)
    (h : ∀ k, ∀ K : Set (ℝ × Y), IsCompact K → Tendsto (fun n => sobolevSize (cylinderFrame e) K k
      (slabField (phaseTime (θ n)) (turnPath he u (θ n) 1 (z n)) -
        slabField (phaseTime θ') (turnPath he u θ' 1 z'))) atTop (𝓝 0)) {a b : ℝ} (hab : a < b) :
    TendsToPath e (Ioo a b) (fun n t => gaugeField he u (phaseTurn (θ n) 1 a) (z n t))
      fun t => gaugeField he u (phaseTurn θ' 1 a) (z' t) := by
  have hc := isLocalFrameOn_cylinderFrame he
  have h1 : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  -- the sequence and its limit in turns
  let p (n : ℕ) : (ℝ → MonopoleFloer.Field Y) × (ℝ → Y → ℝ) :=
    if Even n then (z (n / 2), θ (n / 2)) else (z', θ')
  have hp (n : ℕ) : IsSmoothFamily (p n).1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun x : ℝ × Y => (p n).2 x.1 x.2 := by
    unfold p
    split_ifs
    exacts [⟨hz _, hθ _⟩, ⟨hz', hθ'⟩]
  let F (x : (ℝ → MonopoleFloer.Field Y) × (ℝ → Y → ℝ)) : ℝ × Y → PairSpace :=
    slabField (phaseTime x.2) (turnPath he u x.2 1 x.1)
  have hF {x : (ℝ → MonopoleFloer.Field Y) × (ℝ → Y → ℝ)} (hx : IsSmoothFamily x.1)
      (hx' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun y : ℝ × Y => x.2 y.1 y.2) :=
    contMDiff_slabField (contMDiff_phaseTime he hx') (isSmoothFamily_turnPath he hu hu0 hx' h1 hx)
  have h2 (k : ℕ) (K : Set (ℝ × Y)) (hK : IsCompact K) : Tendsto (fun n => sobolevSize
      (cylinderFrame e) K k (F (p n) - F (z', θ'))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((h k K hK).comp
      (Nat.tendsto_div_const_atTop two_ne_zero)) (fun _ => zero_le) fun n => ?_
    unfold p
    split_ifs
    · exact le_rfl
    · rw [sub_self]
      exact (sobolevSize_fun_zero (e := cylinderFrame e)).trans_le zero_le
  obtain ⟨w, hw, hlim⟩ := exists_tendsToPath he hu hu0 (a := a - 1) (b := b + 1)
    (fun n => (hp n).1) (fun _ => h1) (fun n => (hp n).2) (fun k K _ hK => by
      have h3 := (h2 k K hK).comp tendsto_fst |>.add ((h2 k K hK).comp tendsto_snd)
      rw [add_zero, prod_atTop_atTop_eq] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
        fun m => ?_
      have h4 (n : ℕ) := (hF (hp n).1 (hp n).2).sub (hF (x := (z', θ')) hz' hθ')
      refine (congrArg _ ?_).trans_le (sobolevSize_sub_le hc (h4 m.1) (h4 m.2))
      funext x
      simp [F]) (sub_one_lt a) hab.le (lt_add_one b)
  have hg {x : ℝ → Y → ℝ} (hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun y : ℝ × Y => x y.1 y.2) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
      IsSmoothFamily fun t => gaugeField he u (phaseTurn x 1 a) (z t) :=
    isSmoothFamily_gaugeField he hu hu0 hz (G := fun _ => phaseTurn x 1 a)
      ((phaseTurn_mem_gaugeGroup hx h1 a).1.comp contMDiff_snd)
        fun _ => (phaseTurn_mem_gaugeGroup hx h1 a).2
  have h3 : EqOn w (fun t => gaugeField he u (phaseTurn θ' 1 a) (z' t)) (Icc a b) := fun t ht => by
    refine TendsToPath.eq he (hlim.comp (φ := fun n => 2 * n + 1)
      (tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id)) (fun c _ d _ k => ?_)
      (fun n => hg (hp _).2 (hp _).1) hw (hg hθ' hz') (left_mem_Icc.2 hab.le)
      (right_mem_Icc.2 hab.le) hab ht
    refine tendsto_const_nhds.congr fun n => ?_
    have h4 : p (2 * n + 1) = (z', θ') := if_neg (by simp)
    simp only [h4, sub_self]
    exact (sobolevSize_fun_zero (e := cylinderFrame e)).symm
  intro c hc d hd k
  refine ((hlim c (Ioo_subset_Icc_self hc) d (Ioo_subset_Icc_self hd) k).comp
    (tendsto_atTop_mono (fun n => by dsimp only [id]; omega) tendsto_id : Tendsto (fun n : ℕ =>
      2 * n) atTop atTop)).congr fun n => ?_
  have h4 : p (2 * n) = (z n, θ n) := (if_pos (by simp)).trans (by simp)
  simp only [Function.comp_apply, h4]
  refine sobolevSize_congr_of_subset (measurableSet_Icc.prod MeasurableSet.univ)
    (isOpen_Ioo.prod isOpen_univ) (prod_mono (Icc_subset_Ioo hc.1 hd.2) (subset_refl univ))
    (fun x hx => ?_) k
  have h5 := h3 (Ioo_subset_Icc_self hx.1)
  simp only [Pi.sub_apply, slabField, h5]

end FurtherProofs.MonopoleKnot
