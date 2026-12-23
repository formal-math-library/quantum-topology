/-
The gradient of a function of holonomies along the loops, as a function of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.HolonomyWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopForm

/-!
# Fields along loops

Let `f` be a smooth function of the holonomies of a connection around the loops of a system.  Its
gradient along the loop `k` at the time `t` is the weight of `f` in the `k`-th holonomy, carried
along the loop up to `t`.  It is a function of the paths of the connection along the loops, and all
derivatives of this function are bounded.

## Main definitions

* `FurtherProofs.InstantonKnot.LoopSystem.paths`: the paths of a form along the loops.
* `FurtherProofs.InstantonKnot.LoopSystem.field`: the gradient along a loop.
* `FurtherProofs.InstantonKnot.LoopSystem.fieldDeriv`: its derivative.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.hasBoundedDerivs_fieldMap`: the derivatives are bounded.
* `FurtherProofs.InstantonKnot.LoopSystem.field_eq`: the gradient in terms of transports.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The parameter of the loops, a path along one of them, and paths along all of them. -/
abbrev LoopPaths (ι : Type) : Type := Plane × PathSpace × (ι → PathSpace)

namespace PathSpace

/-- The transport along the whole path. -/
def turn (β : PathSpace) : ℍ[ℝ] := transport β 1

theorem norm_turn (β : PathSpace) : ‖β.turn‖ = 1 := norm_transport_apply β 1

theorem hasBoundedDerivs_turn (n : ℕ) : HasBoundedDerivs n turn :=
  (hasBoundedDerivs_transport n).clm (ContinuousMap.evalCLM ℝ 1)

end PathSpace

namespace LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) {a b A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The holonomies as functions of the paths. -/
def holonomyMap (z : LoopPaths ι) (j : ι) : ℍ[ℝ] :=
  S.monodromy j z.1 * (z.2.2 j).turn

/-- The paths of a form along the loops: up to a time and once around. -/
def paths (k : ι) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : LoopPaths ι :=
  (0, S.path k a p, fun j => S.path j a (2 * Real.pi, p.2))

variable [Fintype ι]

theorem hasBoundedDerivs_holonomyMap (m : ℕ) : HasBoundedDerivs m S.holonomyMap := by
  refine .pi fun j => ?_
  have h1 : HasBoundedDerivs m fun z : LoopPaths ι => S.monodromy j z.1 :=
    (HasBoundedDerivs.of_hasCompactSupport (S.contDiff_monodromy j)
      (S.hasCompactSupport_monodromy j)).comp_clm (.fst ℝ Plane (PathSpace × (ι → PathSpace)))
  have h2 : HasBoundedDerivs m fun z : LoopPaths ι => (z.2.2 j).turn :=
    (PathSpace.hasBoundedDerivs_turn m).comp_clm ((ContinuousLinearMap.proj j :
      (ι → PathSpace) →L[ℝ] PathSpace) ∘L .snd ℝ PathSpace (ι → PathSpace) ∘L
        .snd ℝ Plane (PathSpace × (ι → PathSpace)))
  exact h1.bilinear (.mul ℝ ℍ[ℝ]) h2

variable [DecidableEq ι] (f : (ι → ℍ[ℝ]) → ℝ) (k : ι)

/-- The gradient of `f` along the loop `k` as a function of the paths. -/
def fieldMap (z : LoopPaths ι) : ℍ[ℝ] :=
  z.2.1.turn * holonomyWeight f k (S.holonomyMap z) * star z.2.1.turn

/-- **The derivatives of the gradient are bounded** functions of the paths. -/
theorem hasBoundedDerivs_fieldMap {f : (ι → ℍ[ℝ]) → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    HasBoundedDerivs m (S.fieldMap f k) := by
  have h1 : HasBoundedDerivs m fun z : LoopPaths ι => z.2.1.turn :=
    (PathSpace.hasBoundedDerivs_turn m).comp_clm
      (.fst ℝ PathSpace (ι → PathSpace) ∘L .snd ℝ Plane _)
  exact (h1.bilinear (.mul ℝ ℍ[ℝ]) (.comp_contDiff (contDiff_holonomyWeight f hf k)
    (S.hasBoundedDerivs_holonomyMap m))).bilinear (.mul ℝ ℍ[ℝ]) (h1.clm PropertyP.conjugation)

omit [Fintype ι] in
theorem re_fieldMap (z : LoopPaths ι) : (S.fieldMap f k z).re = 0 := by
  have h (u v : ℍ[ℝ]) (hv : v.re = 0) : (u * v * star u).re = 0 := by
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, hv]
    ring
  refine h _ _ ?_
  have h' := h (star (S.holonomyMap z k)) _ (re_startWeight f k (S.holonomyMap z))
  rwa [star_star] at h'

/-- The gradient of `f` along the loop `k` at a connection. -/
def field (A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : ℍ[ℝ] :=
  S.fieldMap f k ((p.2, 0) + S.paths k A p)

/-- The derivative of the gradient. -/
def fieldDeriv (A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) : ℍ[ℝ] :=
  fderiv ℝ (S.fieldMap f k) ((p.2, 0) + S.paths k A p) (S.paths k a p)

omit [Fintype ι] in
theorem re_field (A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) :
    (S.field f k A p).re = 0 := S.re_fieldMap f k _

section Bounds

variable {f}

theorem re_fieldDeriv (hf : ContDiff ℝ ∞ f) (A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (p : ℝ × Plane) : (S.fieldDeriv f k A a p).re = 0 := by
  have h1 := ((S.hasBoundedDerivs_fieldMap k hf 1).contDiff.differentiable (by simp)
    ((p.2, 0) + S.paths k A p)).hasFDerivAt
  have h2 : HasFDerivAt (fun z => (S.fieldMap f k z).re) _ ((p.2, 0) + S.paths k A p) :=
    (PropertyP.realPart.hasFDerivAt.comp _ h1).congr_of_eventuallyEq
      (.of_forall fun z => (PropertyP.realPart_apply _).symm)
  simp only [re_fieldMap] at h2
  exact congrArg (· (S.paths k a p)) (h2.unique (hasFDerivAt_const 0 _))

/-- The derivative is bounded by the paths. -/
theorem enorm_fieldDeriv_le {C : ℝ≥0} (hC : IsDerivBound 1 (S.fieldMap f k) C)
    (A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : ℝ × Plane) :
    ‖S.fieldDeriv f k A a p‖ₑ ≤ C * ‖S.paths k a p‖ₑ :=
  ContinuousLinearMap.le_of_opENorm_le _ (enorm_le_coe.2 (hC.fderiv.nnnorm_apply_le _)) _

end Bounds

section Paths

variable [FiniteDimensional ℝ E] [CompleteSpace E] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

omit [Fintype ι] [DecidableEq ι] in
theorem paths_add (ha : F.forms.IsSmooth a) (hb : F.forms.IsSmooth b) (p : ℝ × Plane) :
    S.paths k (a + b) p = S.paths k a p + S.paths k b p := by
  refine Prod.ext (add_zero 0).symm (Prod.ext (S.path_add k ha hb p) ?_)
  exact funext fun j => S.path_add j ha hb _

omit [Fintype ι] [DecidableEq ι] in
theorem paths_smul (c : ℝ) (ha : F.forms.IsSmooth a) (p : ℝ × Plane) :
    S.paths k (c • a) p = c • S.paths k a p := by
  refine Prod.ext (smul_zero c).symm (Prod.ext (S.path_smul k c ha p) ?_)
  exact funext fun j => S.path_smul j c ha _

omit [DecidableEq ι] in
/-- The paths of a smooth family of forms are smooth. -/
theorem contDiff_paths {a : Z → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily univ a) :
    ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => S.paths k (a z.1) z.2 := by
  refine contDiff_const.prodMk ((S.contDiff_path k ha).prodMk (contDiff_pi.2 fun j => ?_))
  exact (S.contDiff_path j ha).comp (contDiff_fst.prodMk (contDiff_const.prodMk
    (contDiff_snd.comp contDiff_snd)))

omit [DecidableEq ι] in
/-- The derivative of a family of paths. -/
theorem hasDerivAt_paths {a : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : F.forms.IsSmoothFamily univ a) (p : ℝ × Plane) (r : ℝ) :
    HasDerivAt (fun r => S.paths k (a r) p)
      (S.paths k (fun x => deriv (fun r => a r x) r) p) r :=
  (hasDerivAt_const r _).prodMk ((S.hasDerivAt_path k ha p r).prodMk
    (hasDerivAt_pi.2 fun j => S.hasDerivAt_path j ha _ r))

omit [DecidableEq ι] in
/-- The paths are bounded by the integrals of the form over the loops. -/
theorem enorm_paths_le (ha : F.forms.IsSmooth a) {C : ℝ≥0}
    (hC : ∀ j p, ‖S.form j a p‖ₑ ≤ C * ‖a (S.loop j p)‖ₑ) {c : ℝ} (hc : 2 * Real.pi ≤ c)
    {p : ℝ × Plane} (hp : p.1 ∈ Icc 0 c) :
    ‖S.paths k a p‖ₑ ≤ C * ∑ j, ∫⁻ s in Icc 0 c, ‖a (S.loop j (s, p.2))‖ₑ := by
  have h (j : ι) {t : ℝ} (ht : t ∈ Icc 0 c) : ‖S.path j a (t, p.2)‖ₑ ≤
      C * ∑ j, ∫⁻ s in Icc 0 c, ‖a (S.loop j (s, p.2))‖ₑ :=
    (S.enorm_path_le j ha (hC j) ht.1).trans (mul_le_mul_right ((lintegral_mono_set
      (Icc_subset_Icc_right ht.2)).trans (Finset.single_le_sum
        (f := fun j => ∫⁻ s in Icc 0 c, ‖a (S.loop j (s, p.2))‖ₑ) (fun _ _ => zero_le)
          (Finset.mem_univ j))) _)
  have h1 := h k hp
  have h2 (j : ι) := h j (t := 2 * Real.pi) ⟨by positivity, hc⟩
  generalize C * ∑ j, ∫⁻ s in Icc 0 c, ‖a (S.loop j (s, p.2))‖ₑ = R at h1 h2 ⊢
  induction R with
  | top => exact le_top
  | coe R =>
    rw [enorm_le_coe] at h1 ⊢
    simp only [enorm_le_coe] at h2
    simp only [paths, Prod.nnnorm_def, nnnorm_zero, max_le_iff]
    exact ⟨zero_le, h1, pi_nnnorm_le_iff.2 h2⟩

variable {f}

/-- **The gradient along a smooth family of forms** is smooth. -/
theorem contDiff_field (hf : ContDiff ℝ ∞ f) {A : Z → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.forms.IsSmoothFamily univ A) :
    ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => S.field f k (A z.1) z.2 :=
  (contDiff_infty.2 fun m => (S.hasBoundedDerivs_fieldMap k hf m).contDiff).comp
    (((contDiff_snd.comp contDiff_snd).prodMk contDiff_const).add (S.contDiff_paths k hA))

theorem contDiff_fieldDeriv (hf : ContDiff ℝ ∞ f) {A a : Z → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.forms.IsSmoothFamily univ A) (ha : F.forms.IsSmoothFamily univ a) :
    ContDiff ℝ ∞ fun z : Z × (ℝ × Plane) => S.fieldDeriv f k (A z.1) (a z.1) z.2 :=
  ((contDiff_infty.2 fun m => (S.hasBoundedDerivs_fieldMap k hf (m + 1)).fderiv.contDiff).comp
    (((contDiff_snd.comp contDiff_snd).prodMk contDiff_const).add
      (S.contDiff_paths k hA))).clm_apply (S.contDiff_paths k ha)

/-- **The derivative of the gradient along a family.** -/
theorem hasDerivAt_field (hf : ContDiff ℝ ∞ f) {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.forms.IsSmoothFamily univ A) (p : ℝ × Plane) (r : ℝ) :
    HasDerivAt (fun r => S.field f k (A r) p)
      (S.fieldDeriv f k (A r) (fun x => deriv (fun r => A r x) r) p) r :=
  ((S.hasBoundedDerivs_fieldMap k hf 1).contDiff.differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt r ((S.hasDerivAt_paths k hA p r).const_add _)

omit [Fintype ι] in
theorem fieldDeriv_add (ha : F.forms.IsSmooth a) (hb : F.forms.IsSmooth b) (p : ℝ × Plane) :
    S.fieldDeriv f k A (a + b) p = S.fieldDeriv f k A a p + S.fieldDeriv f k A b p := by
  rw [fieldDeriv, S.paths_add k ha hb, map_add]
  rfl

omit [Fintype ι] in
theorem fieldDeriv_smul (c : ℝ) (ha : F.forms.IsSmooth a) (p : ℝ × Plane) :
    S.fieldDeriv f k A (c • a) p = c • S.fieldDeriv f k A a p := by
  rw [fieldDeriv, S.paths_smul k c ha, map_smul]
  rfl

/-- Differences of the derivative. -/
theorem enorm_fieldDeriv_sub_le {C : ℝ≥0} (hC : IsDerivBound 2 (S.fieldMap f k) C)
    (hA : F.forms.IsSmooth A) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hb : F.forms.IsSmooth b)
    (p : ℝ × Plane) : ‖S.fieldDeriv f k (A + b) a p - S.fieldDeriv f k A a p‖ₑ ≤
      C * ‖S.paths k b p‖ₑ * ‖S.paths k a p‖ₑ := by
  rw [fieldDeriv, S.paths_add k hA hb, ← add_assoc]
  exact ContinuousLinearMap.le_of_opENorm_le (_ - _) (hC.fderiv.enorm_sub_le _ _) _

/-- Second differences of the derivative. -/
theorem enorm_secondDifference_le {C : ℝ≥0} (hC : IsDerivBound 3 (S.fieldMap f k) C)
    (hA : F.forms.IsSmooth A) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hb : F.forms.IsSmooth b)
    {c : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hc : F.forms.IsSmooth c) (p : ℝ × Plane) :
    ‖S.fieldDeriv f k (A + b + c) a p - S.fieldDeriv f k (A + b) a p -
      S.fieldDeriv f k (A + c) a p + S.fieldDeriv f k A a p‖ₑ ≤
        C * ‖S.paths k b p‖ₑ * ‖S.paths k c p‖ₑ * ‖S.paths k a p‖ₑ := by
  simp only [fieldDeriv]
  rw [S.paths_add k (a := A + b) (hA.add hb) hc, S.paths_add k hA hb, S.paths_add k hA hc,
    ← add_assoc, ← add_assoc, ← add_assoc]
  exact ContinuousLinearMap.le_of_opENorm_le (_ - _ - _ + _)
    (hC.fderiv.enorm_secondDifference_le _ _ _) _

omit [Fintype ι] in
/-- **The gradient in terms of transports.** -/
theorem field_eq (hA : F.IsConnection A) (t : ℝ) (y : Plane) : S.field f k A (t, y) =
    PropertyP.transport (fun s => S.form k A (s, y)) t * holonomyWeight f k (S.holonomy A y) *
      star (PropertyP.transport (fun s => S.form k A (s, y)) t) := by
  have h1 : ((y, 0) + S.paths k A (t, y)).2.1.turn =
      PropertyP.transport (fun s => S.form k A (s, y)) t := by
    rw [← S.transport_path k hA (t, y)]
    exact congrArg PathSpace.turn (zero_add _)
  have h2 : S.holonomyMap ((y, 0) + S.paths k A (t, y)) = S.holonomy A y := funext fun j => by
    rw [holonomy, ← S.transport_path j hA (2 * Real.pi, y)]
    exact congrArg₂ (fun y β => S.monodromy j y * PathSpace.turn β) (add_zero y) (zero_add _)
  rw [field, fieldMap, h1, h2]

end Paths

end LoopSystem

end FurtherProofs.InstantonKnot
