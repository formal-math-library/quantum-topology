/-
There are finitely many gauge classes of zeros of the gradient.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Near
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallEnergy

/-!
# Gauge classes of zeros of the gradient

All zeros of the gradient near one where the functional is Morse are gauge equivalent to it.  As
sequences of zeros converge in suitable gauges, the gradient of a Morse functional has only finitely
many gauge classes of zeros.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorse.exists_isStationarySystem`: a finite set with one zero of
  the gradient of each gauge class.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **There are finitely many gauge classes of zeros of the gradient.** -/
theorem IsMorse.exists_isStationarySystem [PreconnectedSpace Y] {Ω : Set (MonopoleFloer.Field Y)}
    (hM : IsMorse he u q Ω) : ∃ S, IsStationarySystem he u q Ω S := by
  have hn := contMDiff_direction he u hu hu0
  have h1 : (fun _ => 1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  have htrans {x y w : MonopoleFloer.Field Y} : (∃ g ∈ gaugeGroup Y, gaugeField he u g x = y) →
      (∃ g ∈ gaugeGroup Y, gaugeField he u g y = w) →
        ∃ g ∈ gaugeGroup Y, gaugeField he u g x = w := by
    rintro ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨_, mul_mem_gaugeGroup hg hh, (gaugeField_gaugeField hu0 hh hg x).symm⟩
  have hsymm {x y : MonopoleFloer.Field Y} : (∃ g ∈ gaugeGroup Y, gaugeField he u g x = y) →
      ∃ g ∈ gaugeGroup Y, gaugeField he u g y = x := by
    rintro ⟨g, hg, rfl⟩
    refine ⟨_, inv_mem_gaugeGroup hg,
      (gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hg) hg x).trans ?_⟩
    have h (y : Y) : g y * (g y)⁻¹ = 1 := mul_inv_cancel₀ fun h => by simpa [h] using hg.2 y
    simp only [h, gaugeField_one]
  let r : Setoid {x // x ∈ Ω ∧ IsStationary he u q x} :=
    ⟨fun x y => ∃ g ∈ gaugeGroup Y, gaugeField he u g x.1 = y.1,
      fun x => ⟨_, h1, gaugeField_one x.1⟩, hsymm, htrans⟩
  have : Finite (Quotient r) := by
    by_contra h
    rw [not_finite_iff_infinite] at h
    let f := Infinite.natEmbedding (Quotient r)
    let x (n : ℕ) : {x // x ∈ Ω ∧ IsStationary he u q x} := (f n).out
    have hx0 (n : ℕ) : timeDeriv 1 (fun _ : ℝ => (x n).1) = 0 := funext fun t =>
      Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
    obtain ⟨φ, hφ, g, hg, w, hw, hw0, hc, hlim⟩ := exists_subseq_tendsto_zero hu hu0 hq
      (z := fun n _ => (x n).1) (a := 0) (b := 1) (by norm_num)
      (fun n => ⟨isSmoothFamily_const (x n).2.2.smooth, fun t _ => by
        rw [hx0, (x n).2.2.gradient_eq_zero]; simp⟩) (by simp [hx0, fieldNorm, derivNormSq])
    have hs (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hg n) (x (φ n)).2.2.smooth
    have hw' : w 0 ∈ Ω ∧ IsStationary he u q (w 0) :=
      ⟨hM.mem_of_tendsToPath hlim (fun n => isSmoothFamily_const (hs n)) hw (a := 0) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (.of_forall fun n => hM.gaugeField_mem _ (hg n) _ (x (φ n)).2.1),
        isSmoothField_slice hw 0, hw0⟩
    obtain ⟨ε, hε, C, hC⟩ :=
      (hM.isMorseAt _ hw'.1 hw'.2).exists_gaugeField_sub_le hu hu0 hq le_rfl
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_fieldNorm_le he
      (fun n => isSmoothFamily_const (hs n)) hw (a := 0) (b := 1) (by norm_num) (by norm_num)
        (by norm_num) 2 hε)
    have h2 (n : ℕ) (hn' : N ≤ n) : f (φ n) = ⟦⟨w 0, hw'⟩⟧ := by
      obtain ⟨g', hg', h⟩ := hC _ (hs n) (hN n hn' 0 (by norm_num))
      refine (f (φ n)).out_eq.symm.trans (Quotient.sound (s := r) ?_)
      refine ⟨_, mul_mem_gaugeGroup (hg n) hg',
        (gaugeField_gaugeField hu0 hg' (hg n) _).symm.trans ?_⟩
      refine eq_of_fieldNorm_sub_le_zero he (isSmoothField_gaugeField hn hg' (hs n))
        hw'.2.smooth (h.trans_eq ?_)
      have hq' {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
          (hx : IsSmoothField x) := gradient_gaugeField_of_equivariant hu0 hn hg hx
        (apply_gaugeField_of_isTame hq hu0 hn hg hx)
      rw [hq' hg' (hs n), hq' (hg n) (x (φ n)).2.2.smooth, (x (φ n)).2.2.gradient_eq_zero]
      have h3 : turnField he u g' (turnField he u (g n) 0) = (0 : ℝ) • w 0 :=
        Prod.ext (by simp [turnField]) (funext fun y => by simp [turnField, spinorSMul])
      rw [h3, fieldNorm_smul he _ hw'.2.smooth, abs_zero, zero_mul, mul_zero]
    exact (hφ (Nat.lt_succ_self N)).ne (f.injective ((h2 N le_rfl).trans (h2 _ N.le_succ).symm))
  refine ⟨range fun c : Quotient r => c.out.1, finite_range _, ?_, ?_, fun x hxΩ hx => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact c.out.2.1
  · rintro _ ⟨c, rfl⟩
    exact c.out.2.2
  · refine ⟨(⟦⟨x, hxΩ, hx⟩⟧ : Quotient r).out.1,
      ⟨⟨_, rfl⟩, hsymm (Quotient.mk_out (s := r) ⟨x, hxΩ, hx⟩)⟩, ?_⟩
    rintro _ ⟨⟨c, rfl⟩, hc⟩
    have h2 : (⟦⟨x, hxΩ, hx⟩⟧ : Quotient r) = c := (Quotient.sound (s := r) hc).trans c.out_eq
    rw [h2]

end FurtherProofs.MonopoleKnot
