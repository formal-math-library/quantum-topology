/-
Functions on nodal curves with given polar parts at the marked points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FrameForms
import Canon.Lemmas.GromovWitten.Functions.Existence
import Canon.Lemmas.GromovWitten.LocalDegree.PoleExpansion
import Canon.Lemmas.GromovWitten.LocalDegree.PrincipalParts

/-!
# Functions with given polar parts on nodal curves

Let `C` be a nodal curve with coordinates `z k` at its marked points `x k`.  There is a function on
`C` that has poles at these points only, with given coefficients of the powers of `1 / z k`, if and
only if the polar parts with these coefficients are orthogonal to the regular differentials: for
each of these the residues of the products add up to zero.

## Main definitions

* `GromovWitten.principalForm`: the sums of the residues, as a linear map from the coefficients to
  the dual of `H⁰(C, ω)`.

## Main results

* `GromovWitten.principalForm_eq_zero_iff`: functions with given polar parts.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

/-! ### Powers of the inverse of a coordinate -/

section Powers

variable {m : ℕ} {c : ℂ} {b : Fin m → ℂ} {F G H T : ℂ → ℂ}

/-- A function with a simple zero is a coordinate. -/
private theorem exists_coordinate (hT : meromorphicOrderAt T c = 1) : ∃ S : ℂ → ℂ,
    AnalyticAt ℂ S c ∧ S c ≠ 0 ∧ deriv (fun w => (w - c) * S w) c ≠ 0 ∧
      T =ᶠ[𝓝[≠] c] fun w => (w - c) * S w := by
  obtain ⟨S, hS, hS0, h⟩ := (meromorphicOrderAt_eq_int_iff (n := 1)
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (hT.trans_ne one_ne_zero))).1 hT
  have h1 := ((hasDerivAt_id c).sub_const c).mul hS.differentiableAt.hasDerivAt
  simp only [id, sub_self, zero_mul, add_zero, one_mul] at h1
  exact ⟨S, hS, hS0, h1.deriv.trans_ne hS0, h.mono fun w hw => by simpa using hw⟩

/-- A pole is a sum of powers of the inverse of a coordinate and a holomorphic function. -/
theorem exists_eq_sum_inv_pow_add (hT : meromorphicOrderAt T c = 1) (hG : AnalyticAt ℂ G c)
    (hF : ∀ᶠ w in 𝓝[≠] c, F w = G w / (w - c) ^ m) : ∃ (b : Fin m → ℂ) (H : ℂ → ℂ),
      AnalyticAt ℂ H c ∧ ∀ᶠ w in 𝓝[≠] c, F w = ∑ j, b j * (T w ^ (j.1 + 1))⁻¹ + H w := by
  obtain ⟨S, hS, -, h1, hTS⟩ := exists_coordinate hT
  obtain ⟨p, H, hH, h⟩ := exists_eq_sum_inv_pow (by fun_prop) (by simp) h1 m hG hF
  refine ⟨fun j => p j, H, hH, ?_⟩
  filter_upwards [h, hTS] with w h2 h3
  rw [h2, Finset.sum_range, h3]

/-- The coefficients of the powers are residues. -/
theorem residue_mul_pow_mul_deriv_eq (hT : meromorphicOrderAt T c = 1) (hH : AnalyticAt ℂ H c)
    (hF : ∀ᶠ w in 𝓝[≠] c, F w = ∑ j, b j * (T w ^ (j.1 + 1))⁻¹ + H w) (j : Fin m) :
    residue (fun w => F w * T w ^ j.1 * deriv T w) c = b j := by
  obtain ⟨S, hS, -, h1, hTS⟩ := exists_coordinate hT
  refine (residue_congr ?_).trans ((residue_mul_pow_mul_deriv (m := m) (φ := F)
    (p := fun k => if h : k < m then b ⟨k, h⟩ else 0) (by fun_prop) (by simp) h1 hH ?_ j.2).trans
      (dif_pos j.2))
  · filter_upwards [hTS, eventually_eventually_nhdsWithin.2 hTS, self_mem_nhdsWithin]
      with w h2 h3 hwc
    rw [(isOpen_compl_singleton (x := c)).nhdsWithin_eq hwc] at h3
    rw [h2, EventuallyEq.deriv_eq h3]
  · filter_upwards [hF, hTS] with w h2 h3
    rw [h2, Finset.sum_range]
    exact congrArg (· + H w) (Finset.sum_congr rfl fun k _ => by rw [dif_pos k.2, h3])

/-- A sum of powers of the inverse of a coordinate is a quotient. -/
theorem exists_sum_inv_pow_eq_div (hT : meromorphicOrderAt T c = 1) (b : Fin m → ℂ) :
    ∃ p : ℂ → ℂ, AnalyticAt ℂ p c ∧
      ∀ᶠ w in 𝓝[≠] c, ∑ j, b j * (T w ^ (j.1 + 1))⁻¹ = p w / (w - c) ^ m := by
  obtain ⟨S, hS, hS0, -, hTS⟩ := exists_coordinate hT
  refine ⟨fun w => ∑ j, b j * (S w ^ (j.1 + 1))⁻¹ * (w - c) ^ (m - (j.1 + 1)),
    Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_const.mul ((hS.pow _).inv
      (pow_ne_zero _ hS0))).mul (by fun_prop), ?_⟩
  filter_upwards [hTS, self_mem_nhdsWithin] with w hw hwc
  have h0 : w - c ≠ 0 := sub_ne_zero.2 hwc
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hw, mul_pow, mul_inv_rev, mul_div_assoc, pow_sub₀ _ h0 j.2, mul_div_right_comm,
    div_self (pow_ne_zero _ h0), one_mul, mul_assoc]

end Powers

/-- A function `h` that differs from a meromorphic function `R` by one with a limit differs from it
by a holomorphic function. -/
theorem exists_eq_add_of_tendsto {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {h R : X → ℂ} {x : X} {l : ℂ}
    (hd : ∀ᶠ y in 𝓝[≠] x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y) (hR : RiemannSurface.MeromorphicAt R x)
    (hl : Tendsto (fun y => h y - R y) (𝓝[≠] x) (𝓝 l)) : ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G (chartAt ℂ x x) ∧ ∀ᶠ w in 𝓝[≠] chartAt ℂ x x,
        h ((chartAt ℂ x).symm w) = R ((chartAt ℂ x).symm w) + G w := by
  obtain ⟨G, hG, hGh⟩ := exists_analyticAt_of_tendsto_mul (c := chartAt ℂ x x)
    (f := fun w => h ((chartAt ℂ x).symm w) - R ((chartAt ℂ x).symm w)) (by
      filter_upwards [(tendsto_chartAt_symm_punctured x).eventually hd, hR.eventually_analyticAt,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
        with w h1 h2 h3
      have h4 := differentiableAt_comp_symm h1 (chartMem x) ((chartAt ℂ x).map_target h3)
      rw [(chartMem x).1.right_inv h3] at h4
      exact h4.sub h2.differentiableAt) (by
      have h1 := (((continuous_sub_right (chartAt ℂ x x)).tendsto' _ 0 (sub_self _)).mono_left
        (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))).mul
          (hl.comp (tendsto_chartAt_symm_punctured x))
      rwa [zero_mul] at h1)
  exact ⟨G, hG, hGh.mono fun w hw => by rw [← hw]; ring⟩

section Constant

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {l : ℤ}

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] in
private theorem preimage_framePole_true :
    (fun _ : Y => (∞ : OnePoint ℂ)) ⁻¹' {framePole true} = ∅ := by
  ext
  simp [framePole]

/-- A differential with values in the pull back of a line bundle by a constant map is a regular
differential. -/
private theorem mem_regularOneForms_of_mem_lineForms {θ : Bool → atlas ℂ Y → ℂ → ℂ}
    (hθ : θ ∈ lineForms node (fun _ => ∞) l) : θ true ∈ regularOneForms node := by
  refine ⟨fun e e' => ?_, fun k => hθ.2.2 true k (by simp [framePole])⟩
  have h := hθ.1 true e e'
  rwa [preimage_framePole_true, union_empty] at h

private theorem mem_lineForms_of_mem_regularOneForms {ω : atlas ℂ Y → ℂ → ℂ}
    (hω : ω ∈ regularOneForms node) :
    (fun b => if b then ω else 0 : Bool → atlas ℂ Y → ℂ → ℂ) ∈ lineForms node (fun _ => ∞) l := by
  refine ⟨fun b e e' => ?_, fun e z _ c _ h => absurd h.symm (OnePoint.coe_ne_infty c),
    fun b k hb => ?_⟩
  · cases b
    · exact ⟨differentiableOn_const 0, fun _ _ => rfl, fun z _ => (zero_mul _).symm⟩
    · have h := hω.1 e e'
      rwa [preimage_framePole_true, union_empty]
  · cases b
    · exact absurd rfl hb
    · exact hω.2 k

end Constant

section Curve

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve n} {z : Fin n → C.carrier → ℂ}

/-- The marked points are not over the nodes. -/
theorem mark_notMem_branches (k : Fin n) : C.mark k ∉ branches C.node := by
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  exacts [C.mark_ne_branch k (j, false) hj.symm, C.mark_ne_branch k (j, true) hj.symm]

/-- A regular differential is holomorphic at the marked points. -/
theorem analyticAt_chartMem_mark {ω : atlas ℂ C.carrier → ℂ → ℂ}
    (hω : ω ∈ regularOneForms C.node) (k : Fin n) :
    AnalyticAt ℂ (ω (chartMem (C.mark k))) (chartAt ℂ (C.mark k) (C.mark k)) :=
  (hω.1 _ (chartMem (C.mark k))).1.analyticAt (((chartMem (C.mark k)).1.isOpen_inter_preimage_symm
    ((finite_range _).union (finite_range _)).isClosed.isOpen_compl).mem_nhds
      ⟨mem_chart_target ℂ _, by
        rw [mem_preimage, (chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
        exact mark_notMem_branches k⟩)

theorem meromorphicAt_principalParts_mark (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1)
    (a : ∀ k, Fin (μ k) → ℂ) (k : Fin n) :
    RiemannSurface.MeromorphicAt (principalParts a z k) (C.mark k) := by
  rw [principalParts_eq_polarPart]
  exact meromorphicAt_polarPart _ _
    (meromorphicAt_of_meromorphicOrderAt_ne_zero ((hz k).trans_ne one_ne_zero))

private theorem meromorphicAt_mul (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1)
    (a : ∀ k, Fin (μ k) → ℂ) (ω : regularOneForms C.node) (k : Fin n) : _root_.MeromorphicAt
      (fun w => principalParts a z k ((chartAt ℂ (C.mark k)).symm w) * ω.1 (chartMem (C.mark k)) w)
        (chartAt ℂ (C.mark k) (C.mark k)) :=
  (meromorphicAt_principalParts_mark hz a k).mul (analyticAt_chartMem_mark ω.2 k).meromorphicAt

/-- The **residues** of the polar parts with the coefficients `a`, in coordinates `z` at the marked
points of a nodal curve `C`, as a linear form on `H⁰(C, ω)`: the sum of the residues of the products
with a regular differential. -/
def principalForm (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1) :
    (∀ k, Fin (μ k) → ℂ) →ₗ[ℂ] Dual ℂ (regularOneForms C.node) :=
  LinearMap.mk₂ ℂ
    (fun a ω => ∑ k, residueAt (fun e w => principalParts a z k (e.1.symm w) * ω.1 e w) (C.mark k))
    (fun a b ω => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Eq.trans (congrArg (residue · _) (funext fun w => ?_))
        (residue_add (meromorphicAt_mul hz a ω k) (meromorphicAt_mul hz b ω k))
      simp only [principalParts, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c a ω => by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Eq.trans (congrArg (residue · _) (funext fun w => ?_))
        (residue_const_mul (meromorphicAt_mul hz a ω k) c)
      simp only [principalParts, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
        Finset.sum_mul])
    (fun a ω η => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Eq.trans (congrArg (residue · _)
        (funext fun w => mul_add _ _ _))
          (residue_add (meromorphicAt_mul hz a ω k) (meromorphicAt_mul hz a η k)))
    (fun c a ω => by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => Eq.trans (congrArg (residue · _)
        (funext fun w => mul_left_comm _ _ _)) (residue_const_mul (meromorphicAt_mul hz a ω k) c))

variable {hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1} {a : ∀ k, Fin (μ k) → ℂ}

theorem principalForm_apply (ω : regularOneForms C.node) : principalForm hz a ω =
    ∑ k, residueAt (fun e w => principalParts a z k (e.1.symm w) * ω.1 e w) (C.mark k) :=
  rfl

/-- The product of a function with a regular differential has the residue of that of the polar
part. -/
private theorem residueAt_eq {h : C.carrier → ℂ} {k : Fin n} {G : ℂ → ℂ}
    (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1)
    (hG : AnalyticAt ℂ G (chartAt ℂ (C.mark k) (C.mark k)))
    (hh : ∀ᶠ w in 𝓝[≠] chartAt ℂ (C.mark k) (C.mark k), h ((chartAt ℂ (C.mark k)).symm w) =
      principalParts a z k ((chartAt ℂ (C.mark k)).symm w) + G w) (ω : regularOneForms C.node) :
    residueAt (fun e w => h (e.1.symm w) * ω.1 e w) (C.mark k) =
      residueAt (fun e w => principalParts a z k (e.1.symm w) * ω.1 e w) (C.mark k) := by
  have h1 := hG.mul (analyticAt_chartMem_mark ω.2 k)
  refine Eq.trans (residue_congr ?_) ((residue_add (meromorphicAt_mul hz a ω k)
    h1.meromorphicAt).trans ?_)
  · exact hh.mono fun w hw => (congrArg (· * _) hw).trans (add_mul _ _ _)
  · rw [residue_eq_zero_of_analyticAt h1, add_zero]
    rfl

/-- **Functions with given polar parts**: numbers at the marked points are the coefficients of the
polar parts of a function on the nodal curve if and only if these are orthogonal to the regular
differentials. -/
theorem principalForm_eq_zero_iff : principalForm hz a = 0 ↔ ∃ h : C.carrier → ℂ,
    (∀ y ∉ range C.mark, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h y) ∧
      (∀ k, h (C.node k).1 = h (C.node k).2) ∧
        ∀ k, ∃ l, Tendsto (fun y => h y - principalParts a z k y) (𝓝[≠] C.mark k) (𝓝 l) := by
  classical
  -- functions are the sections of the pull back of `O(0)` by a constant map
  set φ : C.carrier → OnePoint ℂ := fun _ => ∞
  have hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ := mdifferentiable_const
  have hn : ∀ k, φ (C.node k).1 = φ (C.node k).2 := fun _ => rfl
  have hb : ∀ y, φ y ≠ framePole true := fun y => by simp [φ, framePole]
  have hf : ∀ y, frameAt φ y = true := fun y => by simp [frameAt, φ]
  set D : Finset C.carrier := Finset.univ.image C.mark
  have hD : ∀ y, y ∈ D ↔ y ∈ range C.mark := fun y => by simp [D]
  constructor
  · intro ha
    have hfin : (branches C.node).Finite := (finite_range _).union (finite_range _)
    have hs : IsLineFrame φ 0 (fun _ _ => 1) ∅ := ⟨fun b y _ _ => ⟨mdifferentiableAt_const,
      one_ne_zero⟩, fun _ _ _ _ => by simp, fun y hy => absurd hy (Finset.notMem_empty y)⟩
    set A : Finset C.carrier := hfin.toFinset ∪ D
    have hA : branches C.node ∪ (∅ : Finset C.carrier) ⊆ A := by
      rw [Finset.coe_empty, union_empty, Finset.coe_union, hfin.coe_toFinset]
      exact subset_union_left
    have hDA : D ⊆ A := Finset.subset_union_right
    have hQ : Disjoint ((∅ : Finset C.carrier) : Set C.carrier) (branches C.node) := by simp
    set g : C.carrier → ℂ → ℂ := fun x w =>
      ∑ k, if C.mark k = x then principalParts a z k ((chartAt ℂ x).symm w) else 0
    have hgk : ∀ k, g (C.mark k) = principalParts a z k ∘ (chartAt ℂ (C.mark k)).symm := fun k =>
      funext fun w => (Finset.sum_eq_single k (fun j _ hj => if_neg fun h =>
        hj (C.injective_mark h)) fun h => absurd (Finset.mem_univ k) h).trans (if_pos rfl)
    have hg0 : ∀ x ∉ D, g x = 0 := fun x hx => funext fun w => Finset.sum_eq_zero fun k _ =>
      if_neg fun h => hx ((hD x).2 ⟨k, h⟩)
    have hg : g ∈ meromorphicGerms A := fun x _ => by
      by_cases hx : x ∈ D
      · obtain ⟨k, rfl⟩ := (hD x).1 hx
        rw [hgk]
        exact meromorphicAt_principalParts_mark hz a k
      · rw [hg0 x hx]
        exact MeromorphicAt.const 0 _
    obtain ⟨v, hv, hvg⟩ := hs.exists_polarSection hφ hn hQ hA C.injective_branch hDA (g := ⟨_, hg⟩)
      hg0 fun θ => by
        have hω := mem_regularOneForms_of_mem_lineForms θ.2
        rw [germPairing_apply, ← Finset.sum_subset hDA fun x _ hx => ?_,
          Finset.sum_image fun _ _ _ _ h => C.injective_mark h]
        · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (LinearMap.congr_fun ha ⟨_, hω⟩)
          refine residue_congr ?_
          filter_upwards [eventually_chartAt_symm_notMem A.finite_toSet (C.mark k)] with w hw
          rw [hs.toForms_apply hφ hn hQ hA θ hw, hgk, lineProduct, hf, one_mul]
          rfl
        · refine (residue_congr (g := fun _ => 0) (.of_forall fun w => ?_)).trans
            (residue_eq_zero_of_analyticAt analyticAt_const)
          exact mul_eq_zero_of_left (congrFun (hg0 x hx) w) _
    refine ⟨v true, fun y hy => ((hv.1 true y).1 (hb y)).2 fun h => hy ((hD y).1 h), hv.2.2 true,
      fun k => ?_⟩
    obtain ⟨l, hl⟩ := hvg _ ((hD _).2 ⟨k, rfl⟩)
    refine ⟨l, (hl.comp (tendsto_chartAt_punctured (C.mark k))).congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ (C.mark k)).open_source.mem_nhds
      (mem_chart_source ℂ _))] with y hy
    have h1 : g (C.mark k) (chartAt ℂ (C.mark k) y) = principalParts a z k y := by
      rw [hgk, Function.comp_apply, (chartAt ℂ (C.mark k)).left_inv hy]
    rw [Function.comp_apply, hf, mul_one, (chartAt ℂ (C.mark k)).left_inv hy, ← h1]
  · rintro ⟨h, hd, hnh, ht⟩
    have hG : ∀ k, ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ (C.mark k) (C.mark k)) ∧
        ∀ᶠ w in 𝓝[≠] chartAt ℂ (C.mark k) (C.mark k), h ((chartAt ℂ (C.mark k)).symm w) =
          principalParts a z k ((chartAt ℂ (C.mark k)).symm w) + G w := fun k => by
      obtain ⟨l, hl⟩ := ht k
      refine exists_eq_add_of_tendsto ?_ (meromorphicAt_principalParts_mark hz a k) hl
      exact mem_of_superset (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range C.mark))
        fun y hy => hd y hy.2
    have hv : (fun b => if b then h else 0) ∈ polarSections C.node φ 0 D := by
      refine ⟨fun b y => ?_, fun y z _ hy => absurd hy.symm (OnePoint.coe_ne_infty z),
        fun b k => ?_⟩
      · cases b
        · exact ⟨fun h => absurd rfl h, fun _ => rfl⟩
        · refine ⟨fun _ => ⟨?_, fun hy => hd y fun h => hy ((hD y).2 h)⟩, fun h => absurd h (hb y)⟩
          by_cases hy : y ∈ range C.mark
          · obtain ⟨k, rfl⟩ := hy
            obtain ⟨G, hG, hGh⟩ := hG k
            exact ((meromorphicAt_principalParts_mark hz a k).add hG.meromorphicAt).congr
              (hGh.mono fun w hw => hw.symm)
          · refine meromorphicAt_of_eventually ?_
            filter_upwards [(finite_range C.mark).isClosed.isOpen_compl.mem_nhds hy] with x hx
            exact hd x hx
      · cases b
        exacts [rfl, hnh k]
    refine LinearMap.ext fun ω => ?_
    have h1 := sum_residueAt_lineProduct hφ.continuous hn C.injective_branch
      (disjoint_right.2 fun y hy => by
        obtain ⟨k, rfl⟩ := (hD y).1 hy
        exact mark_notMem_branches k) hv (mem_lineForms_of_mem_regularOneForms ω.2)
    rw [Finset.sum_image fun _ _ _ _ h => C.injective_mark h] at h1
    rw [principalForm_apply, LinearMap.zero_apply, ← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨G, hG, hGh⟩ := hG k
    rw [← residueAt_eq hz hG hGh]
    refine residue_congr (.of_forall fun w => ?_)
    simp only [lineProduct, hf, if_true]

end Curve

end GromovWitten
