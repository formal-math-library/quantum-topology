/-
Frames of a bundle of quaternion algebras with changes in the unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap

/-!
# Unit frames

Let the frames of a bundle of quaternion algebras on some open sets differ by conjugations with unit
quaternions which form a cocycle.  A frame of the bundle along a closed curve then has a monodromy
in the unit quaternions, if the frame is given by continuous unit quaternions.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames`: the frames.
* `FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames.IsMonodromy`: the monodromies.
* `FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames.comap`: the frames under a map of
  bundles.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {κ : Type*}

/-- Frames of a bundle of quaternion algebras on open sets, with a cocycle of unit quaternions over
their changes. -/
structure UnitFrames (F : QuaternionBundle T) (κ : Type*) where
  /-- The open sets. -/
  dom : κ → Set M
  isOpen_dom (k : κ) : IsOpen (dom k)
  /-- The frames. -/
  turn : κ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  turn_mul (k : κ) (x : M) (u v : ℍ[ℝ]) : turn k x (u * v) = turn k x u * turn k x v
  isSmoothAt_turn_symm {k : κ} {x : M} (u : ℍ[ℝ]) : x ∈ dom k →
    F.IsSmoothAt (fun y => (turn k y).symm u) x
  /-- The cocycle. -/
  lift : κ → κ → M → ℍ[ℝ]
  continuousOn_lift (i j : κ) : ContinuousOn (lift i j) (dom i ∩ dom j)
  norm_lift {i j : κ} {x : M} : x ∈ dom i → x ∈ dom j → ‖lift i j x‖ = 1
  lift_mul_lift {i j k : κ} {x : M} : x ∈ dom i → x ∈ dom j → x ∈ dom k →
    lift j k x * lift i j x = lift i k x
  turn_eq {i j : κ} {x : M} (u : ℍ[ℝ]) : x ∈ dom i → x ∈ dom j →
    turn j x u = lift i j x * turn i x u * star (lift i j x)

namespace UnitFrames

/-- The quaternions `v` lie over the frame `V` along the curve `c`. -/
structure IsOver (G : UnitFrames F κ) (c : ℝ → M) (V : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : κ → ℝ → ℍ[ℝ]) :
    Prop where
  continuousOn (k : κ) : ContinuousOn (v k) (Icc 0 (2 * Real.pi) ∩ c ⁻¹' G.dom k)
  norm_eq_one {k : κ} {t : ℝ} : t ∈ Icc 0 (2 * Real.pi) → c t ∈ G.dom k → ‖v k t‖ = 1
  lift_mul {j k : κ} {t : ℝ} : t ∈ Icc 0 (2 * Real.pi) → c t ∈ G.dom j → c t ∈ G.dom k →
    G.lift j k (c t) * v j t = v k t
  turn_apply {k : κ} {t : ℝ} (u : ℍ[ℝ]) : t ∈ Icc 0 (2 * Real.pi) → c t ∈ G.dom k →
    G.turn k (c t) (V t u) = v k t * u * star (v k t)

/-- The quaternion `m` is the monodromy of the frame `V` along the curve `c`. -/
def IsMonodromy (G : UnitFrames F κ) (c : ℝ → M) (V : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m : ℍ[ℝ]) : Prop :=
  ∃ v, G.IsOver c V v ∧ ∀ k, c 0 ∈ G.dom k → v k (2 * Real.pi) = v k 0 * m

section Comap

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **The frames under a map of bundles.** -/
def comap (G : UnitFrames F κ) (h : F'.IsBundleMap F j U B b) (hj : j.source = univ) :
    UnitFrames F' κ where
  dom k := j ⁻¹' G.dom k
  isOpen_dom k := (G.isOpen_dom k).preimage (continuousOn_univ.1 (hj ▸ j.continuousOn))
  turn k y := (U y).trans (G.turn k (j y))
  turn_mul k y u v := (congrArg _ (h.map_mul y u v)).trans (G.turn_mul k (j y) _ _)
  isSmoothAt_turn_symm u hy := h.isSmoothAt_comp (hj ▸ mem_univ _) (G.isSmoothAt_turn_symm u hy)
  lift i k y := G.lift i k (j y)
  continuousOn_lift i k := (G.continuousOn_lift i k).comp
    (continuousOn_univ.1 (hj ▸ j.continuousOn)).continuousOn fun _ hy => hy
  norm_lift := G.norm_lift
  lift_mul_lift := G.lift_mul_lift
  turn_eq u := G.turn_eq (U _ u)

/-- Monodromies under a map of bundles. -/
theorem isMonodromy_comap {G : UnitFrames F κ} {h : F'.IsBundleMap F j U B b} {hj : j.source = univ}
    {c : ℝ → N} {V : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m : ℍ[ℝ]}
    (hm : G.IsMonodromy (j ∘ c) (fun t => (V t).trans (U (c t))) m) :
    (G.comap h hj).IsMonodromy c V m := by
  obtain ⟨v, hv, h1⟩ := hm
  exact ⟨v, ⟨hv.1, hv.2, hv.3, hv.4⟩, h1⟩

end Comap

/-- Monodromies of other frames which differ by a constant. -/
theorem IsMonodromy.conj {G : UnitFrames F κ} {c : ℝ → M} {V V' : ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m q : ℍ[ℝ]} (h : G.IsMonodromy c V m) (hq : ‖q‖ = 1)
    (hV : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ u, V' t u = V t (q * u * star q)) :
    G.IsMonodromy c V' (star q * m * q) := by
  obtain ⟨v, hv, h1⟩ := h
  refine ⟨fun k t => v k t * q, ⟨fun k => (hv.continuousOn k).mul continuousOn_const,
    fun ht hk => by rw [norm_mul, hv.norm_eq_one ht hk, hq, one_mul], fun ht hj hk => ?_,
    fun u ht hk => ?_⟩, fun k hk => ?_⟩
  · rw [← mul_assoc, hv.lift_mul ht hj hk]
  · rw [hV _ ht, hv.turn_apply _ ht hk, star_mul]
    simp only [mul_assoc]
  · have h2 : q * star q = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, mul_one]
      rfl
    simp only [h1 k hk, mul_assoc]
    rw [← mul_assoc q, h2, one_mul]

end UnitFrames

end FurtherProofs.InstantonKnot.QuaternionBundle
