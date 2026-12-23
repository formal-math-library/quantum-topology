import Canon.Lemmas.Links2.ManifoldSpace.Family
import Canon.Published2.ManifoldSpace.Planes
import Canon.Topology.Grassmannian

/-!
# Continuous families of affine planes

Affine planes with constant structure that depend continuously on a parameter form a continuous
family, and a plane that moves off to infinity vanishes.

## Main results

* `Published2.ManifoldSpace.isStructuredFamily_affinePlane`: the planes through `v p` parallel to
  `g (y p)`, for `p` in an open set, and the empty manifold for the other parameters.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V Y : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace Y] {d : ℕ}

/-- A vector lies in a plane if the projection to the complement of the plane kills it. -/
theorem mem_toSubmodule_iff (R : RealGrassmannian d V) {x : V} :
    x ∈ R.toSubmodule ↔ (1 - R.1) x = 0 := by
  have h : (1 - R.1) x = x - R.1 x := rfl
  rw [h, sub_eq_zero]
  refine ⟨?_, fun h => ⟨x, h.symm⟩⟩
  rintro ⟨w, rfl⟩
  exact congr($(R.2.1.isIdempotentElem) w).symm

/-- A plane is the kernel of a surjective linear map to a euclidean space. -/
theorem exists_ker_eq (R : RealGrassmannian d V) : ∃ (c : ℕ) (A : V →L[ℝ] Fin c → ℝ),
    c + d = Module.finrank ℝ V ∧ Function.Surjective A ∧ ∀ x, A x = 0 ↔ x ∈ R.toSubmodule := by
  have hc := R.toSubmodule.finrank_quotient_add_finrank
  have hd : Module.finrank ℝ R.toSubmodule = d := R.2.2
  rw [hd] at hc
  let e : (V ⧸ R.toSubmodule) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (V ⧸ R.toSubmodule)) → ℝ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  exact ⟨_, (e.toLinearMap ∘ₗ R.toSubmodule.mkQ).toContinuousLinearMap, hc,
    e.surjective.comp R.toSubmodule.mkQ_surjective, fun x => by simp⟩

/-- A vector of a plane that is orthogonal to a nearby plane vanishes. -/
theorem eq_zero_of_mem_of_apply_eq_zero {Q R : RealGrassmannian d V} (h : ‖Q.1 - R.1‖ < 1) {w : V}
    (hR : w ∈ R.toSubmodule) (hQ : Q.1 w = 0) : w = 0 := by
  by_contra hw
  have h1 := (Q.1 - R.1).le_opNorm w
  have h2 : (Q.1 - R.1) w = -w := by
    have h3 : (1 - R.1) w = w - R.1 w := rfl
    have h4 : (Q.1 - R.1) w = Q.1 w - R.1 w := rfl
    rw [h4, hQ, zero_sub, ← sub_eq_zero.1 (h3.symm.trans ((mem_toSubmodule_iff R).1 hR))]
  rw [h2, norm_neg] at h1
  nlinarith [norm_pos_iff.2 hw]

variable {g : Y → RealGrassmannian d V} {O : Set P} {y : P → Y} {v : P → V}

theorem fderiv_planeEquation (R : RealGrassmannian d V) {c : ℕ} (A : V →L[ℝ] Fin c → ℝ) (v x : V) :
    fderiv ℝ (fun x => A ((1 - R.1) (x - v))) x = A.comp (1 - R.1) :=
  ((A.comp (1 - R.1)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)).fderiv

/-- Affine planes that depend continuously on a parameter have equations that do so. -/
theorem isFamilyEquation_affinePlane (hg : Continuous g) (hO : IsOpen O) (hy : ContinuousOn y O)
    (hv : ContinuousOn v O) (n : ℕ∞) {p : P} (hp : p ∈ O) {c : ℕ} {A : V →L[ℝ] Fin c → ℝ}
    (hA : Function.Surjective A) (hker : ∀ x, A x = 0 ↔ x ∈ (g (y p)).toSubmodule) (x : V) :
    IsFamilyEquation n (fun q => {x | q ∈ O ∧ x - v q ∈ (g (y q)).toSubmodule}) p x
      fun q x => A ((1 - (g (y q)).1) (x - v q)) where
  contDiff q := by fun_prop
  surjective := by
    rw [fderiv_planeEquation]
    intro b
    obtain ⟨u, rfl⟩ := hA b
    refine ⟨u, ?_⟩
    have h : (1 - (g (y p)).1) u = u - (g (y p)).1 u := rfl
    have h0 : A ((g (y p)).1 u) = 0 := (hker _).2 ⟨u, rfl⟩
    rw [ContinuousLinearMap.comp_apply, h, map_sub, h0, sub_zero]
  exists_nhds := by
    have hG : ContinuousOn (fun q => (g (y q)).1) O :=
      continuous_subtype_val.comp_continuousOn (hg.comp_continuousOn hy)
    have hN : {q | q ∈ O ∧ ‖(g (y q)).1 - (g (y p)).1‖ < 1} ∈ 𝓝 p := by
      have h := ((hG.continuousAt (hO.mem_nhds hp)).sub continuousAt_const).norm.eventually
        (gt_mem_nhds (show ‖(g (y p)).1 - (g (y p)).1‖ < 1 by simp))
      filter_upwards [hO.mem_nhds hp, h] with q hq hq' using ⟨hq, hq'⟩
    refine ⟨_, prod_mem_nhds hN univ_mem, fun z hz => ?_, fun k _ => ?_⟩
    · rw [hker]
      refine ⟨fun h => ?_, fun h => ⟨hz.1.1, (mem_toSubmodule_iff _).2
        (eq_zero_of_mem_of_apply_eq_zero hz.1.2 h congr($((g (y z.1)).2.1.mul_one_sub_self) _))⟩⟩
      rw [(mem_toSubmodule_iff _).1 h.2]
      exact zero_mem _
    · have hF : ContDiff ℝ ∞ fun z : ((V →L[ℝ] V) × V) × V => A ((1 - z.1.1) (z.2 - z.1.2)) := by
        fun_prop
      refine (continuous_iteratedFDeriv_slice hF k).comp_continuousOn
        (f := fun z : P × V => (((g (y z.1)).1, v z.1), z.2)) ?_
      have h1 : MapsTo Prod.fst
          ({q | q ∈ O ∧ ‖(g (y q)).1 - (g (y p)).1‖ < 1} ×ˢ (univ : Set V)) O := fun z hz => hz.1.1
      exact ((hG.comp continuousOn_fst h1).prodMk (hv.comp continuousOn_fst h1)).prodMk
        continuousOn_snd

/-- **Families of affine planes** with constant structure. The plane for the parameter `p` in the
open set `O` passes through `v p` and is parallel to `g (y p)`, where `v` and `y` are continuous on
`O` and `g` is a continuous map to the Grassmannian. At the boundary of `O` the planes move off to
infinity, and outside of `O` the members are empty. -/
theorem isStructuredFamily_affinePlane (hg : Continuous g) (hO : IsOpen O) (hy : ContinuousOn y O)
    (hv : ContinuousOn v O)
    (hinf : ∀ p ∉ O, Tendsto (fun q => ‖(1 - (g (y q)).1) (v q)‖) (𝓝[O] p) atTop) (n : ℕ∞) :
    IsStructuredFamily n d univ (fun y => (g y).toSubmodule) fun p =>
      {z | p ∈ O ∧ z ∈ affinePlane (fun y => (g y).toSubmodule) (y p) (v p)} := by
  have hM (p : P) : Prod.fst '' {z : V × Y |
      p ∈ O ∧ z ∈ affinePlane (fun y => (g y).toSubmodule) (y p) (v p)} =
        {x | p ∈ O ∧ x - v p ∈ (g (y p)).toSubmodule} := by
    ext x
    constructor
    · rintro ⟨z, ⟨hp, hz, -⟩, rfl⟩
      exact ⟨hp, hz⟩
    · rintro ⟨hp, hx⟩
      exact ⟨(x, y p), ⟨hp, hx, rfl⟩, rfl⟩
  have heq (p : P) (hp : p ∈ O) (x : V) : ∃ (c : ℕ) (A : V →L[ℝ] Fin c → ℝ),
      c + d = Module.finrank ℝ V ∧ (∀ x, A x = 0 ↔ x ∈ (g (y p)).toSubmodule) ∧
        IsFamilyEquation n (fun q => {x | q ∈ O ∧ x - v q ∈ (g (y q)).toSubmodule}) p x
          fun q x => A ((1 - (g (y q)).1) (x - v q)) := by
    obtain ⟨c, A, hc, hA, hker⟩ := exists_ker_eq (g (y p))
    exact ⟨c, A, hc, hker, isFamilyEquation_affinePlane hg hO hy hv n hp hA hker x⟩
  refine ⟨fun h h' => h.2.2.trans h'.2.2.symm, ⟨fun _ => subset_univ _, ?_, ?_⟩, ?_, ?_⟩
  · simp only [hM]
    intro z hz _
    rw [mem_closure_iff_frequently] at hz
    by_cases hp : z.1 ∈ O
    · refine ⟨hp, (mem_toSubmodule_iff _).2 ?_⟩
      by_contra h0
      have h1 : ContinuousAt (fun z : P × V => (1 - (g (y z.1)).1) (z.2 - v z.1)) z := by
        have h2 : ContinuousAt (fun q => (g (y q)).1) z.1 :=
          (continuous_subtype_val.comp_continuousOn (hg.comp_continuousOn hy)).continuousAt
            (hO.mem_nhds hp)
        exact (continuousAt_const.sub (h2.comp (f := Prod.fst) continuousAt_fst)).clm_apply
          (continuousAt_snd.sub ((hv.continuousAt (hO.mem_nhds hp)).comp (f := Prod.fst)
            continuousAt_fst))
      exact hz ((h1.eventually_ne h0).mono fun w hw hwT => hw ((mem_toSubmodule_iff _).1 hwT.2))
    · have h1 := ((eventually_nhdsWithin_iff.1 ((hinf z.1 hp).eventually_gt_atTop
        (‖z.2‖ + 1))).prod_inl_nhds z.2).and
          ((continuousAt_snd (p := z)).norm.eventually_lt_const (lt_add_one ‖z.2‖))
      refine absurd (h1.mono fun w hw hwT => ?_) hz
      have h2 : (1 - (g (y w.1)).1) (v w.1) = (1 - (g (y w.1)).1) w.2 := by
        have h3 := (mem_toSubmodule_iff _).1 hwT.2
        rw [map_sub, sub_eq_zero] at h3
        exact h3.symm
      have h4 := (1 - (g (y w.1)).1).le_of_opNorm_le (g (y w.1)).2.1.one_sub.norm_le w.2
      have h5 := hw.1 hwT.1
      rw [h2] at h5
      linarith [hw.2]
  · simp only [hM]
    rintro p x ⟨hp, -⟩
    obtain ⟨c, A, hc, -, h⟩ := heq p hp x
    exact ⟨c, _, hc, h.contDiff, h.surjective, h.exists_nhds⟩
  · rintro p x y' ⟨hp, -, rfl⟩ N hN
    have h := ((hy.continuousAt (hO.mem_nhds hp)).comp (x := (p, x)) (f := Prod.fst)
      continuousAt_fst).preimage_mem_nhds hN
    filter_upwards [h] with z hz y' hy'
    obtain ⟨-, -, rfl⟩ := hy'
    exact hz
  · rintro p x y' ⟨hp, hx, rfl⟩
    simp only [hM]
    obtain ⟨c, A, hc, hker, h⟩ := heq p hp x
    rw [tangentSpace_eq_ker h.isLocalEquation ⟨hp, hx⟩, fderiv_planeEquation]
    ext u
    exact (hker _).trans ((mem_toSubmodule_iff _).trans ((Iff.of_eq (congrArg (· = 0)
      congr($((g (y p)).2.1.one_sub.isIdempotentElem) u))).trans (mem_toSubmodule_iff _).symm))

end Published2.ManifoldSpace
