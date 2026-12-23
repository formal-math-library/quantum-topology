/-
Paths between planes of `ℝ^∞` with a linear isomorphism.
-/
import Canon.Lemmas.FurtherTheorems.TangentialFibration.PlaneFamilies

/-!
# Paths between isomorphic planes of `ℝ^∞`

Let `L` be a linear isomorphism of the planes `W` and `V` of `ℝ^∞`.  The vectors
`(1 - t) w + t L w + s (o w + e (L w))`, where `o` and `e` move the coordinates to the odd and to
the even places, form a plane when `s` is positive.  So there is a path from `W` to `V`, continuous
in `W`, `V` and `L`.

## Main results

* `FurtherTheorems.TangentialFibration.eq_zero_of_blend_eq_zero`: these vectors form a plane.
* `FurtherTheorems.TangentialFibration.exists_blend`: the planes of a continuous family.
-/

open Set Filter Topology TopCat CobordismProgram.Theta

noncomputable section

namespace FurtherTheorems.TangentialFibration

/-- The finite sequences with the coordinates moved to the even places. -/
def toEven : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℝ :=
  Finsupp.lmapDomain ℝ ℝ (2 * ·)

/-- The finite sequences with the coordinates moved to the odd places. -/
def toOdd : (ℕ →₀ ℝ) →ₗ[ℝ] ℕ →₀ ℝ :=
  Finsupp.lmapDomain ℝ ℝ (2 * · + 1)

/-- The combination of two vectors whose planes join. -/
def blend (t s : ℝ) (w v : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  (1 - t) • w + t • v + s • (toOdd w + toEven v)

/-- The combinations of two vectors that are not zero are not zero. -/
theorem eq_zero_of_blend_eq_zero {t s : ℝ} (hs : s ≠ 0) {w v : ℕ →₀ ℝ} (hwv : w = 0 ↔ v = 0)
    (h : blend t s w v = 0) : w = 0 := by
  by_contra hw
  have hv : v ≠ 0 := fun hv ↦ hw (hwv.2 hv)
  have hmax : ∀ x : ℕ →₀ ℝ, x ≠ 0 → ∃ n, x n ≠ 0 ∧ ∀ m > n, x m = 0 := fun x hx ↦ by
    refine ⟨x.support.max' (Finsupp.support_nonempty_iff.2 hx),
      Finsupp.mem_support_iff.1 (Finset.max'_mem _ _), fun m hm ↦ by_contra fun h ↦ ?_⟩
    exact (Finset.le_max' _ m (Finsupp.mem_support_iff.2 h)).not_gt hm
  obtain ⟨n, hn, hn'⟩ := hmax w hw
  obtain ⟨m, hm, hm'⟩ := hmax v hv
  rcases le_or_gt m n with hmn | hmn
  · have h₁ : toOdd w (2 * n + 1) = w n :=
      Finsupp.mapDomain_apply (f := (2 * · + 1)) (fun a b h ↦ by simpa using h) w n
    have h₂ : toEven v (2 * n + 1) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, (hk : 2 * k = 2 * n + 1)⟩ ↦ by omega
    have h₃ := DFunLike.congr_fun h (2 * n + 1)
    simp only [blend, Finsupp.add_apply, Finsupp.smul_apply, h₁, h₂, hn' (2 * n + 1) (by omega),
      hm' (2 * n + 1) (by omega)] at h₃
    simp [hs, hn] at h₃
  · have h₁ : toEven v (2 * m) = v m :=
      Finsupp.mapDomain_apply (f := (2 * ·)) (fun a b h ↦ by simpa using h) v m
    have h₂ : toOdd w (2 * m) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, (hk : 2 * k + 1 = 2 * m)⟩ ↦ by omega
    have h₃ := DFunLike.congr_fun h (2 * m)
    simp only [blend, Finsupp.add_apply, Finsupp.smul_apply, h₁, h₂, hn' (2 * m) (by omega),
      hm' (2 * m) (by omega)] at h₃
    simp [hs, hm] at h₃

attribute [local instance] finiteSequenceTopology

variable {d : ℕ} {Y : Type*} [TopologicalSpace Y]

/-- **Planes between isomorphic planes.**  The combinations of the vectors of a continuous family
of planes with their images under isomorphisms form a continuous family of planes. -/
theorem exists_blend {W V : Y → infiniteGrassmannian d} (hW : Continuous W) (hV : Continuous V)
    (L : ∀ y, (W y).1 ≃ₗ[ℝ] (V y).1) (hL : ∀ m n, Continuous
      fun y ↦ (L y ⟨projColumn (W y) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) n)
    {t s : Y → ℝ} (ht : Continuous t) (hs : Continuous s)
    (h : ∀ y, s y ≠ 0 ∨ s y = 0 ∧ (t y = 0 ∨ t y = 1 ∨ ∀ w, (L y w : ℕ →₀ ℝ) = w)) :
    ∃ (P : C(Y, infiniteGrassmannian d)) (l : ∀ y, (W y).1 ≃ₗ[ℝ] (P y).1),
      (∀ y w, (l y w : ℕ →₀ ℝ) = blend (t y) (s y) w (L y w)) ∧
      ∀ m n, Continuous fun y ↦ (L y ((l y).symm ⟨projColumn (P y) m,
        (projColumn_spec _ m).1⟩) : ℕ →₀ ℝ) n := by
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  let f (y : Y) : (W y).1 →ₗ[ℝ] ℕ →₀ ℝ := (1 - t y) • (W y).1.subtype +
    t y • ((V y).1.subtype ∘ₗ (L y).toLinearMap) + s y • (toOdd ∘ₗ (W y).1.subtype +
      toEven ∘ₗ (V y).1.subtype ∘ₗ (L y).toLinearMap)
  have hf : ∀ y w, f y w = blend (t y) (s y) w (L y w) := fun _ _ ↦ rfl
  have hinj : ∀ y, Function.Injective (f y) := fun y ↦ by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext ?_
    rw [hf] at hw
    rcases h y with h | ⟨h, h' | h' | h'⟩
    · exact eq_zero_of_blend_eq_zero h (by simp) hw
    · simpa [blend, h, h'] using hw
    · simpa [blend, h, h'] using hw
    · simpa [blend, h, h', ← add_smul] using hw
  let l (y : Y) := LinearEquiv.ofInjective (f y) (hinj y)
  let P (y : Y) : infiniteGrassmannian d := ⟨LinearMap.range (f y), by
    rw [← (l y).rank_eq]
    exact (W y).2⟩
  let u (m : ℕ) (y : Y) : ℕ →₀ ℝ := f y ⟨projColumn (W y) m, (projColumn_spec _ m).1⟩
  have hu : ∀ m, Continuous (u m) := fun m ↦ by
    have hw := (continuous_projColumn_finsupp (d := d) m).comp hW
    have hv : Continuous
        fun y ↦ (L y ⟨projColumn (W y) m, (projColumn_spec _ m).1⟩ : ℕ →₀ ℝ) :=
      continuous_of_mem hV (hL m) fun y ↦ Subtype.prop _
    exact (((continuous_const.sub ht).smul hw).add (ht.smul hv)).add (hs.smul
      (((IsModuleTopology.continuous_of_linearMap toOdd).comp hw).add
        ((IsModuleTopology.continuous_of_linearMap toEven).comp hv)))
  have hspan : ∀ y, Submodule.span ℝ (range fun m ↦ u m y) = (P y).1 := fun y ↦ by
    change Submodule.span ℝ (range (f y ∘ fun m ↦ ⟨projColumn (W y) m, _⟩)) = _
    rw [range_comp, ← Submodule.map_span, span_projColumn_eq_top, Submodule.map_top]
  have hP : Continuous P := continuous_of_span hu hspan
  refine ⟨⟨P, hP⟩, l, hf, fun m n ↦ ?_⟩
  have hn := fun n ↦
    IsModuleTopology.continuous_of_linearMap (Finsupp.lapply n : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
  refine continuous_map_of_span (F := P) (fun m n ↦ (hn n).comp (hu m)) hspan
    (fun m y ↦ LinearMap.mem_range_self _ _)
    (fun y ↦ Finsupp.lapply n ∘ₗ (V y).1.subtype ∘ₗ (L y).toLinearMap ∘ₗ (l y).symm.toLinearMap)
    (fun i ↦ ?_) (fun n ↦ (continuous_projColumn m n).comp hP) fun y ↦ (projColumn_spec _ m).1
  exact (hL i n).congr fun y ↦ congrArg (fun w ↦ (L y w : ℕ →₀ ℝ) n)
    ((l y).symm_apply_apply ⟨projColumn (W y) i, (projColumn_spec _ i).1⟩).symm

end FurtherTheorems.TangentialFibration
