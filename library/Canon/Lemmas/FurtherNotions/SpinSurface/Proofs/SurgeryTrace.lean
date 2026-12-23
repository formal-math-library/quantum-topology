/-
The 2-handlebody of a surgery map, with the identification of its boundary.
-/
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTorus
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.BoundaryExterior
import Canon.Manifold3.SurgeryMap

/-!
# The 2-handlebody of a surgery map

Surgery on a framed link in the 3-sphere fills the exterior of the link with solid tori.  The
4-ball with 2-handles attached along the link has the same boundary: the solid tori are the sides
of the handles.  With the corners rounded this identification is smooth, so the result of surgery
is the oriented boundary of an explicit 4-manifold, without any theorem on the smoothing of
homeomorphisms.

## Main definitions

* `FurtherNotions.SpinSurface.sidePoint`: the side of a handle as a solid torus.

## Main results

* `FurtherNotions.SpinSurface.exists_equiv_surgeredSphere`: the exterior with the solid tori glued in
  is the boundary of the trace of the tube.
* `FurtherNotions.SpinSurface.exists_twoHandlebodyData_torus`: a smooth trace with smooth solid tori in
  its boundary.
* `FurtherNotions.SpinSurface.exists_twoHandlebodyData_of_isSurgeryMap`: the 2-handlebody of a surgery
  map and the identification of its boundary.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Kirby

noncomputable section

namespace FurtherNotions.SpinSurface

variable {m : ℕ}

/-- The point of the side of a handle with the given radius and angles. -/
def sidePoint (s : ℤ) (z : {z : ℝ × ℂ // ‖z.2‖ ≤ 1}) :
    closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
  (⟨(torusAngles s z).1, mem_closedBall_zero_iff.2 ((norm_torusAngles_fst s z).trans_le z.2)⟩,
    ⟨(torusAngles s z).2, mem_closedBall_zero_iff.2 (norm_torusAngles_snd s z).le⟩)

/-- Two points of the solid torus have the same radius and angles when they have the same disc
coordinate and their core coordinates differ by a multiple of `2π`. -/
theorem sidePoint_eq_iff (s : ℤ) {z z' : {z : ℝ × ℂ // ‖z.2‖ ≤ 1}} :
    sidePoint s z = sidePoint s z' ↔
      z.1.2 = z'.1.2 ∧ ∃ k : ℤ, z.1.1 - z'.1.1 = k * (2 * Real.pi) := by
  have hexp : ∀ {k : ℤ}, z.1.1 - z'.1.1 = k * (2 * Real.pi) → ∀ c : ℤ,
      Complex.exp ((c * z.1.1 : ℝ) * Complex.I) = Complex.exp ((c * z'.1.1 : ℝ) * Complex.I) := by
    intro k hk c
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨c * k, ?_⟩
    rw [show z.1.1 = z'.1.1 + k * (2 * Real.pi) by linarith]
    push_cast
    ring
  simp only [sidePoint, Prod.mk.injEq, Subtype.mk.injEq, torusAngles]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have hk' : z.1.1 - z'.1.1 = (-k : ℤ) * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp at this
      push_cast
      linarith
    rw [hexp hk' s] at h1
    exact ⟨mul_left_cancel₀ (Complex.exp_ne_zero _) h1, _, hk'⟩
  · rintro ⟨h1, k, hk⟩
    have := hexp hk (-1)
    exact ⟨by rw [h1, hexp hk s], by simpa using this⟩

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}

/-- A point of the sphere is glued to a point of the side of a handle when the latter lies on the
corner and both have the same angles. -/
theorem ball_eq_handle_sidePoint_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin m)
    (s : ℤ) (z : {z : ℝ × ℂ // ‖z.2‖ ≤ 1}) :
    Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩ =
        Trace.handle (attachingMap T) i (sidePoint s z) ↔
      ‖z.1.2‖ = 1 ∧
        x = T i (Complex.arg z.1.2 + s * z.1.1, Complex.exp ((-z.1.1 : ℝ) * Complex.I)) := by
  rw [Trace.ball_eq_handle_iff_exists]
  have hn : ‖((sidePoint s z).1 : ℂ)‖ = ‖z.1.2‖ := norm_torusAngles_fst s z
  have hT : ∀ h1 : ‖z.1.2‖ = 1,
      attachingMap T i (⟨(sidePoint s z).1, mem_sphere_zero_iff_norm.2 (hn.trans h1)⟩,
        (sidePoint s z).2) =
      T i (Complex.arg z.1.2 + s * z.1.1, Complex.exp ((-z.1.1 : ℝ) * Complex.I)) := fun h1 => by
    rw [← T.apply_arg_exp i (Complex.arg z.1.2 + s * z.1.1)]
    refine congrArg (fun a : ℂ => T i (Complex.arg a, Complex.exp ((-z.1.1 : ℝ) * Complex.I))) ?_
    have h2 := Complex.norm_mul_exp_arg_mul_I z.1.2
    rw [h1, Complex.ofReal_one, one_mul] at h2
    show Complex.exp ((s * z.1.1 : ℝ) * Complex.I) * z.1.2 = _
    rw [Circle.coe_exp, ← h2, ← Complex.exp_add]
    congr 1
    rw [h2]
    push_cast
    ring
  constructor
  · rintro ⟨h, hx⟩
    have h1 := hn.symm.trans h
    exact ⟨h1, (Subtype.ext hx).trans (hT h1)⟩
  · rintro ⟨h1, hx⟩
    exact ⟨hn.trans h1, congrArg Subtype.val (hx.trans (hT h1).symm)⟩

/-- **The result of surgery is the boundary of the trace.**  A set `M` that is the exterior of a
link with solid tori glued in by the rule of the surgery with coefficients `0 / 1` is identified
with the boundary of the trace: the exterior goes to the sphere and the solid tori to the sides of
the handles. -/
theorem exists_equiv_surgeredSphere {M : Type*} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {h : Fin m → ℝ × ℂ → M} {s : Fin m → ℤ} (hg : InjOn g L.complement)
    (hcov : ∀ y, (∃ x ∉ T.openTube, g x = y) ∨ ∃ i, ∃ z : ℝ × ℂ, ‖z.2‖ ≤ 1 ∧ h i z = y)
    (hh : ∀ i j (z z' : ℝ × ℂ), h i z = h j z' ↔
      i = j ∧ z.2 = z'.2 ∧ ∃ k : ℤ, z.1 - z'.1 = k * (2 * Real.pi))
    (hglue : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → h i z =
      g (T i (Complex.arg z.2 + s i * z.1, ‖z.2‖ * Complex.exp ((-z.1 : ℝ) * Complex.I))))
    (hcore : ∀ i t, ∀ x ∈ L.complement, g x ≠ h i (t, 0)) :
    ∃ E : M ≃ Trace.surgeredSphere (attachingMap T),
      (∀ x ∉ T.openTube, (E (g x) : Trace (attachingMap T)) =
        Trace.ball (attachingMap T) ⟨x, sphere_subset_closedBall x.2⟩) ∧
      ∀ i (z : {z : ℝ × ℂ // ‖z.2‖ ≤ 1}), (E (h i z) : Trace (attachingMap T)) =
        Trace.handle (attachingMap T) i (sidePoint (s i) z) := by
  have hgh : ∀ x ∉ T.openTube, ∀ i (z : {z : ℝ × ℂ // ‖z.2‖ ≤ 1}), g x = h i z ↔ ‖z.1.2‖ = 1 ∧
      x = T i (Complex.arg z.1.2 + s i * z.1.1, Complex.exp ((-z.1.1 : ℝ) * Complex.I)) := by
    intro x hx i z
    have hxc : x ∈ L.complement := Manifold3.SurgeryData.exterior_subset_complement T hx
    constructor
    · intro e
      have hz : z.1.2 ≠ 0 := fun h0 => hcore i z.1.1 x hxc (by rw [e, ← h0])
      have hne : (‖z.1.2‖ : ℂ) * Complex.exp ((-z.1.1 : ℝ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by simpa using hz) (Complex.exp_ne_zero _)
      have h1 := hg hxc (T.mem_complement i _ hne) (e.trans (hglue i z hz))
      have h2 : ‖z.1.2‖ = 1 := by
        refine le_antisymm z.2 (not_lt.1 fun hlt => hx ?_)
        rw [h1, T.apply_mem_openTube_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, norm_norm]
        exact hlt
      refine ⟨h2, h1.trans ?_⟩
      rw [h2, Complex.ofReal_one, one_mul]
    · rintro ⟨h1, h2⟩
      rw [hglue i z (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)), h1, Complex.ofReal_one,
        one_mul, ← h2]
  let P := {x // x ∉ T.openTube} ⊕ Fin m × {z : ℝ × ℂ // ‖z.2‖ ≤ 1}
  let G : P → M := Sum.elim (fun x => g x) fun q => h q.1 q.2
  let Q : P → Trace (attachingMap T) := Sum.elim
    (fun x => Trace.ball (attachingMap T) ⟨x.1, sphere_subset_closedBall x.1.2⟩)
    fun q => Trace.handle (attachingMap T) q.1 (sidePoint (s q.1) q.2)
  have key : ∀ p q, G p = G q ↔ Q p = Q q := by
    rintro (x | ⟨i, z⟩) (y | ⟨j, w⟩)
    · exact ⟨fun e => congrArg Q (congrArg Sum.inl (Subtype.ext (hg
        (Manifold3.SurgeryData.exterior_subset_complement T x.2)
        (Manifold3.SurgeryData.exterior_subset_complement T y.2) e))), fun e => congrArg g
          (Subtype.ext (Subtype.mk.inj (Trace.ball_injective (attachingMap T) e)))⟩
    · exact (hgh x x.2 j w).trans (ball_eq_handle_sidePoint_iff x.1 j (s j) w).symm
    · exact eq_comm.trans ((hgh y y.2 i z).trans
        ((ball_eq_handle_sidePoint_iff y.1 i (s i) z).symm.trans eq_comm))
    · refine (hh i j z w).trans ⟨?_, fun e => ?_⟩
      · rintro ⟨rfl, h1⟩
        exact congrArg (Trace.handle (attachingMap T) i) ((sidePoint_eq_iff (s i)).2 h1)
      · obtain ⟨rfl, h1⟩ := Trace.handle_injective (attachingMap T) (attachingMap_injective T) e
        exact ⟨rfl, (sidePoint_eq_iff (s i)).1 h1⟩
  have hG : Surjective G := fun y => by
    obtain ⟨x, hx, rfl⟩ | ⟨i, z, hz, rfl⟩ := hcov y
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨Sum.inr (i, ⟨z, hz⟩), rfl⟩
  have hQ : range Q = Trace.surgeredSphere (attachingMap T) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x | ⟨i, z⟩, rfl⟩
      · exact Or.inl ⟨x, (exterior_attachingMap T).superset x.2, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨i, _, norm_torusAngles_snd (s i) z, rfl⟩)
    · rintro _ (⟨x, hx, rfl⟩ | hq)
      · exact ⟨Sum.inl ⟨x, (exterior_attachingMap T).subset hx⟩, rfl⟩
      · obtain ⟨i, ⟨a, b⟩, hb, rfl⟩ := mem_iUnion.1 hq
        have hb' := Complex.norm_mul_exp_arg_mul_I (b : ℂ)
        rw [show ‖(b : ℂ)‖ = 1 from hb, Complex.ofReal_one, one_mul] at hb'
        let z : ℝ × ℂ := (-Complex.arg b, Complex.exp ((s i * Complex.arg b : ℝ) * Complex.I) * a)
        have hz : ‖z.2‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact mem_closedBall_zero_iff.1 a.2
        refine ⟨Sum.inr (i, ⟨z, hz⟩), congrArg (Trace.handle (attachingMap T) i)
          (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
        · show Complex.exp ((s i * -Complex.arg b : ℝ) * Complex.I) * z.2 = a
          rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, mul_neg,
            neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
        · show Complex.exp ((- -Complex.arg b : ℝ) * Complex.I) = b
          rw [neg_neg, hb']
  have hE : ∀ p, Q (surjInv hG (G p)) = Q p := fun p => (key _ _).1 (surjInv_eq hG (G p))
  let E : M ≃ Trace.surgeredSphere (attachingMap T) := Equiv.ofBijective
    (fun y => ⟨Q (surjInv hG y), hQ.subset (mem_range_self _)⟩)
    ⟨fun y y' e => by
      rw [← surjInv_eq hG y, ← surjInv_eq hG y']
      exact (key _ _).2 (congrArg Subtype.val e), fun q => by
      obtain ⟨p, hp⟩ := hQ.superset q.2
      exact ⟨G p, Subtype.ext ((hE p).trans hp)⟩⟩
  exact ⟨E, fun x hx => hE (Sum.inl ⟨x, hx⟩), fun i z => hE (Sum.inr (i, z))⟩

/-- **The trace of a tube** is a smooth manifold with maps of solid tori to its boundary which are
smooth with injective differentials: the `i`-th of them is the side of the `i`-th handle, continued
into the sphere. -/
theorem exists_twoHandlebodyData_torus (T : Knot.Tube L) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (φ : Trace (attachingMap T) ≃ₜ W)
      (b : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W), IsTwoHandlebodyData oW T φ b η ∧
        ∀ i (s : ℤ), ∃ τ : ℝ × ℂ → W, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) ∞ τ ∧
          (∀ z, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 4) τ z)) ∧
          (∀ z, ‖z.2‖ ≤ 1 → τ z = η i (torusAngles s z)) ∧
          ∀ z, 1 ≤ ‖z.2‖ → τ z = b (T i (Complex.arg z.2 + s * z.1,
            ‖z.2‖ * Complex.exp ((-z.1 : ℝ) * Complex.I))) := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨W, _, _, _, _, _, oW, b, η, φ, hW⟩ := exists_compact_twoHandlebodyData_of_tube T
    exact ⟨W, _, inferInstance, inferInstance, _, inferInstance, oW, φ, b, η, hW, fun i => i.elim0⟩
  have : NeZero m := ⟨hm⟩
  obtain ⟨oW, ho⟩ := exists_orientation_roundedBall T
  have := t2Space_roundedGluing T
  have : CompactSpace (roundedGluing T).Space := (roundedTraceHomeomorph T).compactSpace
  refine ⟨(roundedGluing T).Space, inferInstance, inferInstance, inferInstance, inferInstance,
    isManifold_roundedGluing T, oW, roundedTraceHomeomorph T, roundedBall T, roundedHandle T,
    ⟨fun p => rfl, fun i q => rfl, fun p hp => isLocalDiffeomorphWithinAt_roundedBall T hp.1 hp.2,
      fun i q hq => isLocalDiffeomorphWithinAt_roundedHandle T i hq.1 fun h => hq.2
        ⟨mem_sphere_zero_iff_norm.2 h.1, mem_sphere_zero_iff_norm.2 h.2⟩, ho⟩,
    fun i s => ⟨roundedTorus T i s, contMDiff_roundedTorus T i s,
      injective_mfderiv_roundedTorus T i s, fun z hz => roundedTorus_eq_handle T i s hz,
      fun z hz => (roundedTorus_eq_ball T i s hz).trans (congrArg (roundedBall T) ?_)⟩⟩
  have h0 : ‖z.2‖ ≠ 0 := (one_pos.trans_le hz).ne'
  have h1 : ‖z.2‖⁻¹ • (torusAngles s z).1 = Circle.exp (Complex.arg z.2 + s * z.1) := by
    have h2 : ‖z.2‖⁻¹ • z.2 = Complex.exp (Complex.arg z.2 * Complex.I) := by
      rw [inv_smul_eq_iff₀ h0, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
    rw [Circle.coe_exp, torusAngles, ← mul_smul_comm, h2, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [collarMap, h1, Circle.norm_coe, show (2 : ℝ) - 1 = 1 by norm_num, one_smul, T.apply_arg_exp,
    Complex.real_smul]
  rfl

/-- **The 2-handlebody of a surgery.**  The result `M` of surgery on a framed link, given by a
surgery map, is the oriented boundary of a compact smooth 4-manifold, the ball with a 2-handle
attached along each component, by a smooth map which is on the exterior of the link the inclusion
of the sphere. -/
theorem exists_twoHandlebodyData_of_isSurgeryMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (φ : Trace (attachingMap T) ≃ₜ W)
      (b : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W) (j : M → W),
      IsTwoHandlebodyData oW T φ b η ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ o.IsBoundary j oW ∧
        ∀ x ∉ T.openTube, j (g x) = b x := by
  obtain ⟨hM, -, h, r, s, he, hgs, ⟨oU, hoU, hgo⟩, hhs, hho, hcov, hdet, hglue, -, hcore⟩ := hg
  obtain ⟨W, _, _, _, _, _, oW, φ, b, η, hW, hτ⟩ := exists_twoHandlebodyData_torus T
  have hr : ∀ i, r i = -1 := fun i => by have := hdet i; simp at this; omega
  have hbh : ∀ i x, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have hglue' : ∀ i (z : ℝ × ℂ), z.2 ≠ 0 → h i z =
      g (T i (Complex.arg z.2 + s i * z.1, ‖z.2‖ * Complex.exp ((-z.1 : ℝ) * Complex.I))) := by
    intro i z hz
    have hne : (‖z.2‖ : ℂ) * Complex.exp ((-z.1 : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by simpa using hz) (Complex.exp_ne_zero _)
    have hlog : Complex.exp ((Real.log ‖z.2‖ : ℝ) + (Complex.arg z.2 : ℝ) * Complex.I) = z.2 :=
      Complex.exp_log hz
    have e := hglue i ⟨_, T.mem_complement i (Complex.arg z.2 + s i * z.1) hne⟩ z.1
      (Real.log ‖z.2‖) (Complex.arg z.2) (congrArg (T i) (Prod.ext (by simp) ?_))
    · rw [hlog] at e
      exact e.symm
    · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz), hr]
      simp
  have hcov' : ∀ y, (∃ x ∉ T.openTube, g x = y) ∨ ∃ i, ∃ z : ℝ × ℂ, ‖z.2‖ ≤ 1 ∧ h i z = y := by
    intro y
    rcases hcov.superset (mem_univ y) with ⟨x, rfl⟩ | hy
    · by_cases hx : (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.openTube
      · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hxw⟩ := mem_iUnion.1 hx
        obtain ⟨z, hz, hzw⟩ := Manifold3.SurgeryData.exists_apply_eq hdet hglue i x hxw.symm
        exact Or.inr ⟨i, z, hzw.trans_le (mem_ball_zero_iff.1 hw).le, hz.symm⟩
      · exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hy
      rcases le_or_gt ‖z.2‖ 1 with hz | hz
      · exact Or.inr ⟨i, z, hz, rfl⟩
      · refine Or.inl ⟨_, fun hx => ?_, (hglue' i z (norm_pos_iff.1 (one_pos.trans hz))).symm⟩
        rw [T.apply_mem_openTube_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, norm_norm] at hx
        exact lt_asymm hz hx
  obtain ⟨K, T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  obtain ⟨E, hEg, hEh⟩ := exists_equiv_surgeredSphere (T := T) (g := g) (h := h) (s := s)
    (fun x hx y hy e => congrArg Subtype.val (he.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e))
    hcov' (fun i j z z' => by rw [← hT', ← hT']; exact T'.apply_eq_iff) hglue'
    (fun i t x hx e => hcore i t ⟨⟨x, hx⟩, e⟩)
  -- the boundary of the trace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 4 W
  have : IsManifold (𝓡 3) ∞ ((𝓡∂ 4).boundary W) :=
    Manifold.BoundaryChart.isManifold_boundary 4 W
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 4 W
  obtain ⟨oN, γ, hoN, hγ, -, -, hγs, hγo⟩ := exists_isBoundary_isSurgeryExterior
    (L := ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩) (T := T) (fun _ => rfl) hW
  have hbd : φ '' Trace.surgeredSphere (attachingMap T) = (𝓡∂ 4).boundary W := by
    rw [← Checks.SurgeryBoundary.boundary_trace T, TopManifold.image_boundary,
      TopManifold.boundary_eq_modelBoundary]
  let J : M → (𝓡∂ 4).boundary W := fun y => ⟨φ (E y), hbd.subset ⟨_, (E y).2, rfl⟩⟩
  have hJi : Injective J := fun y y' e =>
    E.injective (Subtype.ext (φ.injective (congrArg Subtype.val e)))
  have hJs : Surjective J := fun w => by
    obtain ⟨q, hq, hqw⟩ := hbd.superset w.2
    exact ⟨E.symm ⟨q, hq⟩, Subtype.ext (by simpa [J] using hqw)⟩
  have hJg : ∀ x ∉ T.openTube, (J (g x) : W) = b x := fun x hx =>
    (congrArg φ (hEg x hx)).trans (hW.1 ⟨x, sphere_subset_closedBall x.2⟩).symm
  -- on the solid tori
  choose τ hτs hτi hτη hτb using hτ
  have hJh : ∀ i z, (J (h i z) : W) = τ i (s i) z := fun i z => by
    rcases le_total ‖z.2‖ 1 with hz | hz
    · rw [hτη i (s i) z hz]
      exact (congrArg φ (hEh i ⟨z, hz⟩)).trans (hW.2.1 i (sidePoint (s i) ⟨z, hz⟩)).symm
    · rw [hτb i (s i) z hz, hglue' i z (norm_pos_iff.1 (one_pos.trans_le hz))]
      refine hJg _ fun hx => ?_
      rw [T.apply_mem_openTube_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, norm_norm] at hx
      exact absurd hx (not_lt.2 hz)
  have hJhs : ∀ i z, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun z => J (h i z)) z := fun i z =>
    ((Manifold.contMDiffWithinAt_boundary_iff (m := 3) hcs).2 (((hτs i (s i) z).contMDiffWithinAt
      (s := univ)).congr (fun y _ => hJh i y) (hJh i z))).contMDiffAt Filter.univ_mem
  have hJh1 : ∀ i z, ContMDiffAt (𝓡 3) (𝓡 3) ∞ J (h i z) := fun i z =>
    Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hhs i z) (hbh i z) (hJhs i z)
      (Filter.Eventually.of_forall fun _ => rfl)
  have hJh2 : ∀ i z, Injective (mfderiv (𝓡 3) (𝓡 3) J (h i z)) := fun i z v w e => by
    obtain ⟨v, rfl⟩ := (hbh i z).2 v
    obtain ⟨w, rfl⟩ := (hbh i z).2 w
    have h1 := mfderiv_comp z ((hJh1 i z).mdifferentiableAt (by simp))
      ((hhs i z).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp z ((hoN.1 (J (h i z))).mdifferentiableAt one_ne_zero)
      ((hJhs i z).mdifferentiableAt (by simp))
    have h3 : τ i (s i) = Subtype.val ∘ fun z => J (h i z) := funext fun z => (hJh i z).symm
    have h4 := hτi i (s i) z
    rw [h3, h2] at h4
    refine congrArg _ (h4 (congrArg (mfderiv (𝓡 3) (𝓡∂ 4) Subtype.val (J (h i z))) ?_))
    rw [show (fun z => J (h i z)) = J ∘ h i from rfl, h1]
    exact e
  -- on the exterior
  have hcompl : ∀ x, x ∉ T.closedTube → x ∈ L.complement := fun x hx =>
    Manifold3.SurgeryData.exterior_subset_complement T fun h' =>
      hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h')
  have hsub : ∀ x, x ∉ T.closedTube → x ∉ T.openTube := fun x hx h' =>
    hx (by rw [Knot.Tube.closedTube_eq]; exact Or.inl h')
  have hgx : ∀ x, x ∉ T.closedTube → ContMDiffAt (𝓡 3) (𝓡 3) ∞ g x ∧
      (Manifold.sphereOrientation 3).PreservesAt o g x := fun x hx =>
    ⟨Manifold.contMDiffAt_of_eq_on_opens hgs (fun _ => rfl) ⟨x, hcompl x hx⟩,
      Manifold.Orientation.preservesAt_of_eq_on_opens hoU hgo (hgs.of_le (by simp))
        (fun _ => rfl) ⟨x, hcompl x hx⟩⟩
  have hJx : ∀ x, x ∉ T.closedTube → ContMDiffAt (𝓡 3) (𝓡 3) ∞ J (g x) ∧
      o.PreservesAt oN J (g x) := fun x hx => by
    have hnhds := T.isClosed_closedTube.isOpen_compl.mem_nhds hx
    have hev : ∀ᶠ y in 𝓝 x, J (g y) = γ y := Filter.eventually_of_mem hnhds fun y hy =>
      Subtype.ext ((hJg y (hsub y hy)).trans (hγ y (hsub y hy)).symm)
    obtain ⟨hgx, hgo⟩ := hgx x hx
    have h1 := Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hgx
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt hgo) (hγs.contMDiffAt hnhds) hev
    exact ⟨h1, hgo.of_comp_right ((hγo x hx).congr_of_eventuallyEq (hev.mono fun y hy => hy.symm))
      (h1.mdifferentiableAt (by simp)) (hgx.mdifferentiableAt (by simp))⟩
  have hJ : ∀ y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ J y ∧ Bijective (mfderiv (𝓡 3) (𝓡 3) J y) := by
    have htorus : ∀ i z, ContMDiffAt (𝓡 3) (𝓡 3) ∞ J (h i z) ∧
        Bijective (mfderiv (𝓡 3) (𝓡 3) J (h i z)) := fun i z => by
      let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) J (h i z)
      exact ⟨hJh1 i z, hJh2 i z,
        (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 (hJh2 i z)⟩
    intro y
    rcases hcov' y with ⟨x, hx, rfl⟩ | ⟨i, z, -, rfl⟩
    · by_cases hx' : x ∈ T.closedTube
      · obtain ⟨i, ⟨t, w⟩, -, hxw⟩ := mem_iUnion.1 hx'
        obtain ⟨z, hz, -⟩ := Manifold3.SurgeryData.exists_apply_eq hdet hglue i
          ⟨x, Manifold3.SurgeryData.exterior_subset_complement T hx⟩ hxw.symm
        rw [show g x = h i z from hz]
        exact htorus i z
      · exact ⟨(hJx x hx').1,
          Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hJx x hx').2⟩
    · exact htorus i z
  have hJc : ContMDiff (𝓡 3) (𝓡 3) ∞ J := fun y => (hJ y).1
  obtain ⟨x₀, hx₀⟩ := exists_notMem_closedTube T
  refine ⟨W, _, inferInstance, inferInstance, _, inferInstance, oW, φ, b, η, fun y => J y, hW,
    fun y => ((Manifold.contMDiffWithinAt_boundary_iff (m := 3) hcs).1
      (hJc y).contMDiffWithinAt).contMDiffAt Filter.univ_mem, ?_, hJg⟩
  exact hoN.comp_of_preserves (hJc.of_le (by simp))
    (hJc.continuous.isClosedEmbedding hJi).isEmbedding hJs fun y =>
      (hJx x₀ hx₀).2.of_isPreconnected isPreconnected_univ (fun z _ => (hJ z).1.of_le (by simp))
        (fun z _ => (hJ z).2) (mem_univ _) (mem_univ y)

end FurtherNotions.SpinSurface

end
