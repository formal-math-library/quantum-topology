/-
The perturbed Hessian of singular connections over the three-sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Perturbed
import Canon.Lemmas.FurtherProofs.SingularForms.SphereSections

/-!
# The perturbed Hessian over the three-sphere

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The extended
Hessian of the perturbed Chern-Simons function of the singular connections on the complement of the
link is that of a slice term over the orbifold.

## Main results

* `FurtherProofs.Orbifold.IsSphere.readPair_perturbedHessian`,
  `FurtherProofs.Orbifold.IsSphere.coe_hessian`: the Hessian of the section of a pair.
* `FurtherProofs.Orbifold.IsSphere.line`: the lines of the configuration space.
* `FurtherProofs.Orbifold.IsSphere.hasInjectiveHessian_iff`: non-degenerate connections.
-/

open scoped Quaternion Topology Matrix
open SingularInstanton Filter
open FurtherProofs.InstantonKnot (readPair readForm hessianMap hessianBracket hessianBracket_snd)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ B : Form} {R : Gram} {r : X → ℍ[ℝ]} {u : Pair} {x : X}

omit [TopologicalSpace X] in
/-- The reading of a sum. -/
theorem readPair_add (u v : Pair) (x : X) :
    readPair R r (u + v) x = readPair R r u x + readPair R r v x :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => by
    simp [readPair, readForm, smul_add, Finset.sum_add_distrib]))

variable [MeasurableSpace E] [BorelSpace E]

/-- Pairs with the same reading at a point. -/
theorem readPair_inj (h : IsSphere V G A₀ R F r) {v : Pair} (hx : r x ∈ V) :
    readPair R r u x = readPair R r v x ↔
      u.1 (r x) = v.1 (r x) ∧ ∀ a, u.2 a (r x) = v.2 a (r x) := by
  refine ⟨fun h0 => ⟨congrArg WithLp.fst h0, fun a => ?_⟩, fun h0 => by
    simp only [readPair, readForm, h0]⟩
  have h1 (w : Pair) : ∑ j, (R (r x))⁻¹ a j • (readPair R r w x).snd j = w.2 a (r x) :=
    sum_smul_sum_smul (Matrix.nonsing_inv_mul _ (h.isReading.det_pos hx).ne'.isUnit)
      (fun a => w.2 a (r x)) a
  rw [← h1 u, ← h1 v, h0]

/-- A pair vanishes where its reading does. -/
theorem readPair_eq_zero_iff (h : IsSphere V G A₀ R F r) (hx : r x ∈ V) :
    readPair R r u x = 0 ↔ u.1 (r x) = 0 ∧ ∀ a, u.2 a (r x) = 0 := by
  have h0 : readPair R r (0 : Pair) x = 0 :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => by simp [readPair, readForm]))
  rw [← h0]
  exact h.readPair_inj hx

variable [I.Boundaryless]

/-- The extended Hessian of a connection over the orbifold. -/
private theorem readPair_extendedHessian (h : IsSphere V G A₀ R F r)
    (hu : IsOrbifoldSmooth V G A₀ u) (hx : r x ∈ V) : readPair R r (extendedHessian G B u) x =
      ∑ i, hessianMap i ((F.prod F.forms).deriv i (toSection V R r F u) x) +
        hessianBracket (toForm V R r F (B - A₀) x) (toSection V R r F u x) := by
  let y : Cover I X := lift x
  have hxy : proj y = x := proj_lift x
  have hy : r (proj y) ∈ V := hxy ▸ hx
  obtain ⟨k, hk, hT⟩ := h.isReading.exists_gauge hy
  have h1 : toSection V R r F u ∘ proj =ᶠ[𝓝 y] readPair R (r ∘ proj) u := by
    filter_upwards [(T.cover.isOpen_source k).mem_nhds hk] with z hz using
      toSection_apply u (hT z hz).1
  have h2 := h.isReading.symbolOperator_readPair hu.1 hu.2.1 hy
  have h3 := h.isReading.hessianBracket_readPair (B - A₀) u hy
  rw [add_sub_cancel] at h3
  have h4 (i : Fin 3) := InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq
    (F := F.onCover.prod F.onCover.forms) h1 i
  rw [InstantonKnot.MetricBundle.symbolOperator_apply] at h2
  simp only [← h4] at h2
  have h5 (w : Pair) : readPair R (r ∘ proj) w y = readPair R r w x := congrArg (readPair R r w) hxy
  have h6 (w : Form) : readForm R (r ∘ proj) w y = readForm R r w x := congrArg (readForm R r w) hxy
  rw [h5] at h2 h3
  rw [h5, h6] at h3
  rw [toForm_apply _ hx, toSection_apply _ hx, h3]
  refine Eq.trans ?_ (congrArg (· + _) h2.symm)
  rw [← readPair_add, add_sub_cancel]

variable [CompactSpace (Cover I X)]

/-- The lines of the configuration space. -/
theorem line (h : IsSphere V G A₀ R F r) (hB : B ∈ configurationSpace V G A₀)
    (hu : IsOrbifoldSmooth V G A₀ u) (s : ℝ) : B + s • u.2 ∈ configurationSpace V G A₀ ∧
      toForm V R r F (B + s • u.2 - A₀) =
        toForm V R r F (B - A₀) + s • fun x => (toSection V R r F u x).snd := by
  have hs := (MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hu)).2
  have hf : (F.prod F.forms).IsSmooth fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]),
      toForm V R r F (B - A₀) x + s • (toSection V R r F u x).snd) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero,
      (h.isConnection_toForm hB).1.add (hs.const_smul s)⟩
  have e0 : B + s • u.2 - A₀ = (B - A₀) + s • u.2 := add_sub_right_comm _ _ _
  have e (x : X) (hx : r x ∈ V) : WithLp.toLp 2 ((0 : ℍ[ℝ]),
      toForm V R r F (B - A₀) x + s • (toSection V R r F u x).snd) =
        readPair R r (0, B + s • u.2 - A₀) x := by
    rw [toForm_apply _ hx, toSection_apply _ hx, e0]
    refine WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))
    simp [readPair, readForm, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm s]
  have h1 : B + s • u.2 ∈ configurationSpace V G A₀ :=
    h.isOrbifoldSmooth_of_isSmooth hf hB.1
      (fun a => e0 ▸ (hB.2.1 a).add ((hu.2.1 a).const_smul s)) (fun q hq => ⟨rfl, fun a => by
        rw [e0]
        exact (congrArg₂ (· + s * ·) ((hB.2.2.1 q hq).2 a) ((hu.2.2.1 q hq).2 a)).trans
          (by simp)⟩) e
  exact ⟨h1, funext fun x => congrArg WithLp.snd (congrFun (h.toSection_eq hf e) x)⟩

variable [MeasurableSpace X] [BorelSpace X] {φ : Form → ℝ} {S : SliceTerm F}

/-- The derivative of the gradient of a perturbation. -/
private theorem readForm_deriv (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ φ S)
    (hB : B ∈ configurationSpace V G A₀) (hu : IsOrbifoldSmooth V G A₀ u) (hx : r x ∈ V) :
    readForm R r (starTwo G fun a q => deriv (fun s : ℝ => variation V φ (B + s • u.2) a q) 0) x =
      S.deriv (toForm V R r F (B - A₀)) (fun y => (toSection V R r F u y).snd) x := by
  set A := toForm V R r F (B - A₀)
  set c := fun y => (toSection V R r F u y).snd
  have hA : F.IsConnection A := h.isConnection_toForm hB
  have hc : F.IsConnection c :=
    ⟨(MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hu)).2, fun x => (h.re_toSection hu x).2⟩
  have h1 := S.hasDerivAt 0 x (hA.line hc)
  have h2 : (fun y => deriv (fun s : ℝ => (A + s • c) y) 0) = c := funext fun y =>
    (((hasDerivAt_id (0 : ℝ)).smul_const (c y)).const_add (A y)).deriv.trans (one_smul ℝ (c y))
  rw [h2, zero_smul, add_zero] at h1
  have h3 (s : ℝ) : S.toFun (A + s • c) x =
      readForm R r (starTwo G (variation V φ (B + s • u.2))) x := by
    obtain ⟨h4, h5⟩ := h.line hB hu s
    rw [← hS _ h4 x hx, h5]
  simp only [h3] at h1
  set M := (R (r x)).det • (R (r x) * G (r x)) with hM
  set N := (R (r x)).det⁻¹ • (R (r x))ᵀ with hN
  have hMN : M * N = 1 := by
    rw [hM, hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (h.isReading.det_pos hx).ne', one_smul, h.isReading.mul_mul_transpose hx]
  have h4 (β : Form) (i : Fin 3) : readForm R r (starTwo G β) x i = ∑ d, M i d • β d (r x) := by
    simp only [readForm, starTwo, h.isReading.sqrt_det hx, inv_inv, hM, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]
  have h5 (d : Fin 3) : HasDerivAt (fun s : ℝ => variation V φ (B + s • u.2) d (r x))
      (∑ i, N d i • S.deriv A c x i) 0 := by
    have h6 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ((PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin 3 => ℍ[ℝ]) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).const_smul (N d i)
    refine h6.congr_of_eventuallyEq (.of_forall fun s => ?_)
    refine (sum_smul_sum_smul (mul_eq_one_comm.1 hMN) _ d).symm.trans
      (Finset.sum_congr rfl fun i _ => congrArg (N d i • ·) (h4 _ i).symm)
  refine PiLp.ext fun i => ?_
  simp only [h4, (h5 _).deriv]
  exact sum_smul_sum_smul hMN _ i

/-- **The perturbed Hessian over the orbifold.** -/
theorem readPair_perturbedHessian (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ φ S)
    (hB : B ∈ configurationSpace V G A₀) (hu : IsOrbifoldSmooth V G A₀ u) (hx : r x ∈ V) :
    readPair R r (perturbedHessian V G φ B u) x =
      WithLp.toLp 2 (F.divergence (fun y => (toSection V R r F u y).snd) x +
          ∑ i, ⁅toForm V R r F (B - A₀) x i, (toSection V R r F u x).snd i⁆,
        WithLp.toLp 2 fun i => F.covExtDeriv (toForm V R r F (B - A₀))
            (fun y => (toSection V R r F u y).snd) (i + 1) (i + 2) x -
          F.covForm (toForm V R r F (B - A₀)) (fun y => (toSection V R r F u y).fst) x i +
          S.deriv (toForm V R r F (B - A₀)) (fun y => (toSection V R r F u y).snd) x i) := by
  have hs := (h.isSmooth_toSection hu).isDiffAt x
  rw [perturbedHessian, readPair_add, h.readPair_extendedHessian hu hx]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_))
  · refine (congrArg₂ (· + ·) (congrArg (· + _) (sum_hessianMap_fst hs)) ?_).trans (add_zero _)
    rfl
  · refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_hessianMap_snd hs i)
      (hessianBracket_snd _ _ i)) (congrArg (· i) (h.readForm_deriv hS hB hu hx))).trans ?_
    show _ = F.covExtDeriv _ _ (i + 1) (i + 2) x - F.covForm _ _ x i + _
    rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covForm_apply]
    abel

/-- The perturbed Hessian of the section of a pair. -/
theorem coe_hessian [CompactSpace X] (h : IsSphere V G A₀ R F r)
    (hS : IsTermOf V R r G A₀ φ S) (hB : B ∈ configurationSpace V G A₀)
    (hc : F.IsConnection (toForm V R r F (B - A₀))) (hu : IsOrbifoldSmooth V G A₀ u)
    {s : SmoothSection F.imaginaryPairs} (hs : (fun y => (s y).1) = toSection V R r F u)
    (hx : r x ∈ V) :
    (S.hessian hc s x).1 = readPair R r (perturbedHessian V G φ B u) x := by
  rw [perturbedHessian, readPair_add, h.readPair_extendedHessian hu hx, ← hs]
  refine congrArg₂ (· + ·) (QuaternionBundle.coe_hessian _ s x)
    (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))
  have h1 := h.readForm_deriv hS hB hu hx
  rw [← hs] at h1
  exact h1.symm

/-- **The Hessian is injective** if the one over the orbifold is. -/
theorem hasInjectiveHessian_iff [CompactSpace X] (h : IsSphere V G A₀ R F r)
    (hS : IsTermOf V R r G A₀ φ S) (hB : B ∈ configurationSpace V G A₀)
    (hc : F.IsConnection (toForm V R r F (B - A₀))) :
    HasInjectiveHessian V G A₀ φ B ↔ ∀ u, S.hessian hc u = 0 → u = 0 := by
  refine ⟨fun h1 s hs => ?_, fun h1 u hu h2 q hq => ?_⟩
  · have hf : (F.prod F.forms).IsSmooth fun x => (s x).1 :=
      (MetricBundle.isSmooth_restrict _).1 s.isSmooth
    have h0 := h.isOrbifoldSmooth_ofSection hf fun x => ⟨(s x).2.1, (s x).2.2⟩
    have h3 := h1 _ h0 fun q hq => ?_
    · refine DFunLike.ext _ _ fun x => Subtype.ext (congrFun (h.eq_of_eqOn hf
        MetricBundle.isSmooth_zero fun x hx => ?_) x)
      rw [← h.readPair_ofSection (fun x => (s x).1) hx]
      exact (h.readPair_eq_zero_iff hx).2 (h3 _ hx)
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      refine (h.readPair_eq_zero_iff hq).1 ?_
      rw [← h.coe_hessian hS hB hc h0 (h.toSection_ofSection hf).symm hq, hs]
      rfl
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    let s : SmoothSection F.imaginaryPairs := .mk F.imaginaryPairs
      (fun x => ⟨toSection V R r F u x, (h.re_toSection hu x).1, (h.re_toSection hu x).2⟩)
      ((MetricBundle.isSmooth_restrict _).2 (h.isSmooth_toSection hu))
    have h3 : S.hessian hc s = 0 := DFunLike.ext _ _ fun x => Subtype.ext (congrFun
      (h.eq_of_eqOn ((MetricBundle.isSmooth_restrict _).1 (SmoothSection.isSmooth _))
        MetricBundle.isSmooth_zero fun x hx => (h.coe_hessian hS hB hc hu (s := s) rfl hx).trans
          ((h.readPair_eq_zero_iff hx).2 (h2 _ hx))) x)
    refine (h.readPair_eq_zero_iff hq).1 ?_
    rw [← toSection_apply (F := F) u hq]
    exact congrArg Subtype.val (DFunLike.congr_fun (h1 s h3) x)

end FurtherProofs.Orbifold.IsSphere
