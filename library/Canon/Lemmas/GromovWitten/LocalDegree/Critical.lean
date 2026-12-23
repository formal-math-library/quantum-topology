/-
Critical points in linear families of functions on a Riemann surface.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.GromovWitten.LocalDegree.SimpleCover
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Critical points in linear families

Let `F e` be functions on a compact connected Riemann surface that depend linearly on `e` and have
poles of bounded orders at given marks.  Near a simple cover all `F e` are simple covers, their
critical points depend continuously on `e`, and the critical value at a critical point `c` has the
derivative `q ↦ F q c`.

## Main definitions

* `GromovWitten.HasPolesLE`: functions with poles of bounded orders at marks.
* `GromovWitten.evalAt`: the value at a point as a functional on a linear family.

## Main results

* `GromovWitten.exists_critical_point`: critical points in the plane.
* `GromovWitten.IsSimpleCover.card_eq`, `GromovWitten.isSimpleCover_of_card`: the number of critical
  points.
* `GromovWitten.IsSimpleCover.exists_crit`: the family.
-/

open Set Metric Filter Topology Function
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section Plane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {G : E →ₗ[ℂ] ℂ → ℂ}

/-- A linear family of analytic functions is analytic in all variables. -/
theorem analyticAt_uncurry_linear {z : ℂ} (hG : ∀ e, AnalyticAt ℂ (G e) z) (e : E) :
    AnalyticAt ℂ (fun p : E × ℂ => G p.1 p.2) (e, z) := by
  set b := Module.finBasis ℂ E
  have h : (fun p : E × ℂ => G p.1 p.2) = fun p => ∑ i, b.coord i p.1 * G (b i) p.2 := by
    funext p
    conv_lhs => rw [← b.sum_repr p.1, map_sum, Finset.sum_apply]
    simp
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h1 : AnalyticAt ℂ (fun p : E × ℂ => b.coord i p.1) (e, z) :=
    (((LinearMap.toContinuousLinearMap (b.coord i)).comp
      (ContinuousLinearMap.fst ℂ E ℂ)).analyticAt _)
  exact h1.mul ((hG (b i)).comp analyticAt_snd)

/-- The value at one point, as a functional on a linear family of functions. -/
def evalAt {X : Type*} (F : E →ₗ[ℂ] X → ℂ) (x : X) : E →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj x ∘ₗ F)

/-- **Simple critical points move holomorphically** in a linear family, and the critical value
has at `e` the derivative `q ↦ G q (ψ e)`. -/
theorem exists_critical_point {z₀ : ℂ} (hG : ∀ e, AnalyticAt ℂ (G e) z₀) {e₀ : E}
    (h1 : deriv (G e₀) z₀ = 0) (h2 : deriv (deriv (G e₀)) z₀ ≠ 0) :
    ∃ ψ : E → ℂ, ψ e₀ = z₀ ∧ ContinuousAt ψ e₀ ∧ ∀ᶠ e in 𝓝 e₀,
      deriv (G e) (ψ e) = 0 ∧ deriv (deriv (G e)) (ψ e) ≠ 0 ∧
        HasFDerivAt (fun e => G e (ψ e)) (evalAt G (ψ e)) e := by
  set H : E × ℂ → ℂ := fun p => G p.1 p.2
  set D : E × ℂ → ℂ := fun p => fderiv ℂ H p (0, 1)
  set D' : E × ℂ → ℂ := fun p => fderiv ℂ D p (0, 1)
  have hH : AnalyticAt ℂ H (e₀, z₀) := analyticAt_uncurry_linear hG e₀
  have hfix : ∀ p : E × ℂ,
      HasFDerivAt (fun z : ℂ => (p.1, z)) (ContinuousLinearMap.inr ℂ E ℂ) p.2 :=
    fun p => hasFDerivAt_prodMk_right _ _
  have hD : ∀ p, AnalyticAt ℂ H p → deriv (G p.1) p.2 = D p := fun p hp => by
    have := (hp.differentiableAt.hasFDerivAt.comp p.2 (hfix p)).hasDerivAt
    exact this.deriv
  have hder : ∀ {K : E × ℂ → ℂ} {p : E × ℂ}, AnalyticAt ℂ K p →
      AnalyticAt ℂ (fun p => fderiv ℂ K p (0, 1)) p := fun hp =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _).comp hp.fderiv
  have hD' : ∀ p, AnalyticAt ℂ H p → deriv (deriv (G p.1)) p.2 = D' p := fun p hp => by
    have h3 : deriv (G p.1) =ᶠ[𝓝 p.2] fun z => D (p.1, z) :=
      ((continuous_const.prodMk continuous_id).tendsto' p.2 p rfl).eventually
        hp.eventually_analyticAt |>.mono fun z hz => hD _ hz
    have hDp : AnalyticAt ℂ D p := hder hp
    rw [h3.deriv_eq]
    exact (hDp.differentiableAt.hasFDerivAt.comp p.2 (hfix p)).hasDerivAt.deriv
  have hDa : AnalyticAt ℂ D (e₀, z₀) := hder hH
  have hD'a : AnalyticAt ℂ D' (e₀, z₀) := hder hDa
  have := FiniteDimensional.complete ℂ E
  have hc : ContDiffAt ℂ 1 D (e₀, z₀) := hDa.contDiffAt
  have hne : D' (e₀, z₀) ≠ 0 := hD' _ hH ▸ h2
  have hinv : (fderiv ℂ D (e₀, z₀) ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hne),
      ContinuousLinearMap.ext_ring (by simp [D'])⟩
  set ψ := hc.implicitFunction one_ne_zero hinv
  have hψ0 : ψ e₀ = z₀ := hc.implicitFunction_apply_self one_ne_zero hinv
  have hψ : ContDiffAt ℂ 1 ψ e₀ := hc.contDiffAt_implicitFunction one_ne_zero hinv
  have ht : Tendsto (fun e => (e, ψ e)) (𝓝 e₀) (𝓝 (e₀, z₀)) := by
    have := continuousAt_id.prodMk hψ.continuousAt
    rwa [ContinuousAt, hψ0] at this
  refine ⟨ψ, hψ0, hψ.continuousAt, ?_⟩
  filter_upwards [ht.eventually hH.eventually_analyticAt,
    ht.eventually (hD'a.continuousAt.eventually_ne hne), hψ.eventually (by simp),
    hc.eventually_apply_implicitFunction one_ne_zero hinv] with e he he' hψe hroot
  have h0 : D (e, ψ e) = 0 := hroot.trans ((hD _ hH).symm.trans h1)
  refine ⟨(hD _ he).trans h0, by rwa [hD' _ he], ?_⟩
  have hd := he.differentiableAt.hasFDerivAt.comp e
    ((hasFDerivAt_id e).prodMk (hψe.differentiableAt one_ne_zero).hasFDerivAt)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  have h3 : fderiv ℂ H (e, ψ e) (q, 0) = evalAt G (ψ e) q := by
    have h4 : HasFDerivAt (fun e' => H (e', ψ e)) (evalAt G (ψ e)) e :=
      (evalAt G (ψ e)).hasFDerivAt
    have h5 := he.differentiableAt.hasFDerivAt.comp e (hasFDerivAt_prodMk_left (𝕜 := ℂ) e (ψ e))
    simpa using congrArg (fun L : E →L[ℂ] ℂ => L q) (h5.unique h4)
  have h6 : fderiv ℂ H (e, ψ e) (0, fderiv ℂ ψ e q) = 0 := by
    have h7 : ((0 : E), fderiv ℂ ψ e q) = fderiv ℂ ψ e q • ((0 : E), (1 : ℂ)) := by simp
    rw [h7, map_smul, show fderiv ℂ H (e, ψ e) (0, 1) = 0 from h0, smul_zero]
  have h8 : (q, fderiv ℂ ψ e q) = (q, 0) + ((0 : E), fderiv ℂ ψ e q) := by simp
  change fderiv ℂ H (e, ψ e) (q, fderiv ℂ ψ e q) = _
  rw [h8, map_add, h3, h6, add_zero]

end Plane

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n k : ℕ}
  {m : Fin n → X} {μ : Fin n → ℕ} {f : X → ℂ} {c : Fin k → X}

/-- A critical point is simple where the second derivative in a chart is not zero. -/
theorem order_sub_eq_two_iff {x y : X} (hy : y ∈ (chartAt ℂ x).source)
    (hf : AnalyticAt ℂ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)) :
    RiemannSurface.order (fun z => f z - f y) y = ((2 : ℤ) : WithTop ℤ) ↔
      deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x y) = 0 ∧
        deriv (deriv (f ∘ (chartAt ℂ x).symm)) (chartAt ℂ x y) ≠ 0 := by
  set h := f ∘ (chartAt ℂ x).symm
  set a := chartAt ℂ x y
  have h1 := hf.analyticOrderAt_deriv_add_one
  have h2 := hf.deriv.analyticOrderAt_deriv_add_one
  have h3 : RiemannSurface.order (fun z => f z - f y) y = ((2 : ℤ) : WithTop ℤ) ↔
      analyticOrderAt (deriv h) a = 1 := by
    rw [order_sub_eq_analyticOrderAt hy hf, ← h1]
    cases analyticOrderAt (deriv h) a with
    | top => simp
    | coe j =>
      rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, ENat.map_natCast, Nat.cast_inj,
        WithTop.coe_inj]
      omega
  rw [h3]
  constructor
  · intro h4
    have h5 : deriv h a = 0 := by
      by_contra h6
      rw [hf.deriv.analyticOrderAt_eq_zero.2 h6] at h4
      exact zero_ne_one h4
    refine ⟨h5, fun h6 => ?_⟩
    simp only [h5, sub_zero] at h2
    rw [h4] at h2
    have h7 := hf.deriv.deriv.analyticOrderAt_ne_zero.2 h6
    revert h2 h7
    cases analyticOrderAt (deriv (deriv h)) a with
    | top => simp
    | coe j =>
      intro h2 h7
      norm_cast at h2 h7
      omega
  · rintro ⟨h5, h6⟩
    simp only [h5, sub_zero] at h2
    rw [← h2, hf.deriv.deriv.analyticOrderAt_eq_zero.2 h6, zero_add]

/-- **The number of critical points** of a function on a connected surface with poles of given
orders. -/
theorem finsum_ramification_eq [CompactSpace X] [ConnectedSpace X] (hm : Injective m)
    (hμ : ∀ i, 0 < μ i) (hhol : ∀ x, (∀ i, m i ≠ x) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hord : ∀ i, RiemannSurface.order f (m i) = ((-(μ i : ℤ) : ℤ) : WithTop ℤ)) {x₀ : X}
    (hne : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) :
    ∑ᶠ x, (ramification f x : ℤ) = 2 * (Surface.genus X : ℤ) - 2 + ∑ i, (1 + (μ i : ℤ)) := by
  classical
  have h := finsum_ramification (f := f) (P := Finset.univ.image m) (x₀ := x₀)
    (fun x hx => hhol x fun i hi => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩))
    (fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      rw [hord i]
      have := hμ i
      exact_mod_cast (by omega : -(μ i : ℤ) < 0)) hne
  have hu : connectedComponent x₀ = univ := PreconnectedSpace.connectedComponent_eq_univ x₀
  rw [genus_eq_of_homeomorph ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ X)), hu,
    finsum_mem_univ] at h
  rw [h]
  congr 1
  simp only [mem_univ, Finset.filter_true]
  rw [Finset.sum_image fun i _ j _ h => hm h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hord i, WithTop.untop₀_coe, sub_neg_eq_add]

/-- A simple cover is nowhere locally constant. -/
theorem IsSimpleCover.order_ne_top (h : IsSimpleCover m μ f c) (x : X) :
    RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := by
  by_cases hx : ∃ i, m i = x
  · obtain ⟨i, rfl⟩ := hx
    have := h.pos i
    rw [order_sub_apply_of_neg, h.order_mark i]
    · exact WithTop.coe_ne_top
    · rw [h.order_mark i]
      exact_mod_cast (by omega : -(μ i : ℤ) < 0)
  · by_cases hx' : ∃ j, c j = x
    · obtain ⟨j, rfl⟩ := hx'
      rw [h.order_crit j]
      exact WithTop.coe_ne_top
    · rw [h.order_eq_one x (fun i hi => hx ⟨i, hi⟩) fun j hj => hx' ⟨j, hj⟩]
      exact WithTop.coe_ne_top

open scoped Classical in
/-- The ramified points of a simple cover are its critical points. -/
theorem IsSimpleCover.ramification_eq (h : IsSimpleCover m μ f c) (x : X) :
    ramification f x = if x ∈ range c then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨j, rfl⟩ := hx
    simp [ramification, h.order_crit j]
  · by_cases hx' : ∃ i, m i = x
    · obtain ⟨i, rfl⟩ := hx'
      refine ramification_eq_zero ?_
      have := h.pos i
      rw [h.order_mark i]
      exact_mod_cast (by omega : -(μ i : ℤ) < 0)
    · simp [ramification, h.order_eq_one x (fun i hi => hx' ⟨i, hi⟩) fun j hj => hx ⟨j, hj⟩]

variable (m μ) in
/-- The function `u` is holomorphic off the marks and has at the mark `m i` at most a pole of order
`μ i`. -/
structure HasPolesLE (u : X → ℂ) : Prop where
  mdifferentiableAt : ∀ x, (∀ i, m i ≠ x) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x
  meromorphicAt : ∀ i, RiemannSurface.MeromorphicAt u (m i)
  le_order : ∀ i, ((-(μ i : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order u (m i)

/-- In a linear family of functions with poles of bounded orders the functions with smaller poles at
a mark form a closed set. -/
theorem isClosed_setOf_lt_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E →ₗ[ℂ] X → ℂ} (hF : ∀ e, HasPolesLE m μ (F e)) (i : Fin n) :
    IsClosed {e | ((1 - (μ i : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (F e) (m i)} := by
  let S : Submodule ℂ E :=
    { carrier := {e | ((1 - (μ i : ℤ) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order (F e) (m i)}
      zero_mem' := by
        have h : RiemannSurface.order (F 0) (m i) = ⊤ := by
          rw [map_zero]
          exact meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => rfl)
        rw [mem_ofPred_eq, h]
        exact le_top
      add_mem' := fun {a b} ha hb => by
        have h := meromorphicOrderAt_add ((hF a).meromorphicAt i) ((hF b).meromorphicAt i)
        rw [mem_ofPred_eq, map_add]
        exact (le_min ha hb).trans h
      smul_mem' := fun a b hb => by
        rw [mem_ofPred_eq, map_smul]
        by_cases ha : a = 0
        · have h : RiemannSurface.order (a • F b) (m i) = ⊤ :=
            meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun _ => by simp [ha])
          exact h ▸ le_top
        · refine hb.trans (le_of_eq ?_)
          exact (meromorphicOrderAt_mul_of_ne_zero (f := F b ∘ (chartAt ℂ (m i)).symm)
            (g := fun _ => a) analyticAt_const ha).symm }
  exact S.closed_of_finiteDimensional

variable [CompactSpace X] [ConnectedSpace X]

/-- A function without poles is locally constant. -/
theorem pos_card_of_order_ne_top (hhol : ∀ x, (∀ i, m i ≠ x) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    {x₀ : X} (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤) : 0 < n := by
  by_contra hn
  obtain rfl : n = 0 := by omega
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x => hhol x fun i => i.elim0
  obtain ⟨v, rfl⟩ := hd.exists_eq_const_of_compactSpace
  refine h (meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun w => ?_))
  simp

/-- **The number of critical points of a simple cover.** -/
theorem IsSimpleCover.card_eq (h : IsSimpleCover m μ f c) (hm : Injective m) :
    (k : ℤ) = 2 * (Surface.genus X : ℤ) - 2 + ∑ i, (1 + (μ i : ℤ)) := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  rw [← finsum_ramification_eq hm h.pos h.mdifferentiableAt h.order_mark (h.order_ne_top x₀),
    finsum_eq_sum_of_support_subset (s := Finset.univ.image c) _ fun x hx => ?_,
    Finset.sum_image fun i _ j _ hij => h.injective hij]
  · simp [h.ramification_eq]
  · by_contra hc
    have hx' : x ∉ range c := fun ⟨j, hj⟩ => hc (by simp [← hj])
    exact hx (by simp [h.ramification_eq, hx'])

/-- **A function with as many simple critical points as it can have** is a simple cover. -/
theorem isSimpleCover_of_card (hm : Injective m) (hμ : ∀ i, 0 < μ i) (hc : Injective c)
    (hhol : ∀ x, (∀ i, m i ≠ x) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hord : ∀ i, RiemannSurface.order f (m i) = ((-(μ i : ℤ) : ℤ) : WithTop ℤ))
    (hcrit : ∀ j, RiemannSurface.order (fun y => f y - f (c j)) (c j) = ((2 : ℤ) : WithTop ℤ))
    (hk : 2 * (Surface.genus X : ℤ) - 2 + ∑ i, (1 + (μ i : ℤ)) ≤ k) (hn : 0 < n) :
    IsSimpleCover m μ f c := by
  classical
  set P : Finset X := Finset.univ.image m
  have hhol' : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x := fun x hx =>
    hhol x fun i hi => hx (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)
  have hneg : ∀ p ∈ P, RiemannSurface.order f p < 0 := fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    rw [hord i]
    have := hμ i
    exact_mod_cast (by omega : -(μ i : ℤ) < 0)
  set x₀ := m ⟨0, hn⟩
  have hx₀ : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤ := by
    have h0 : RiemannSurface.order f x₀ < 0 :=
      hneg _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩)
    rw [order_sub_apply_of_neg h0]
    exact h0.ne_top
  have hu : connectedComponent x₀ = univ := PreconnectedSpace.connectedComponent_eq_univ x₀
  have hne : ∀ x, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun x =>
    order_sub_ne_top_of_mem hhol' hneg hx₀ (hu ▸ mem_univ x)
  have hfin : {x | ramification f x ≠ 0}.Finite := by
    simpa [hu] using finite_ramification hhol' hneg hx₀
  have hsum := finsum_ramification_eq hm hμ hhol hord hx₀
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun x hx => by simpa using hx] at hsum
  have hrc : ∀ j, ramification f (c j) = 1 := fun j => by simp [ramification, hcrit j]
  have hrest : ∀ x, (∀ j, c j ≠ x) → ramification f x = 0 := fun x hx => by
    by_contra h0
    have hsub : insert x (Finset.univ.image c) ⊆ hfin.toFinset := by
      intro y hy
      rw [Set.Finite.mem_toFinset]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h0
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
        simp [hrc]
    have hle := Finset.sum_le_sum_of_subset (f := fun x => ramification f x) hsub
    rw [Finset.sum_insert fun hx' => by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hx'
        exact hx j hj, Finset.sum_image fun i _ j _ hij => hc hij] at hle
    simp only [hrc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hle
    have hle' : ((ramification f x + k : ℕ) : ℤ) ≤ ∑ x ∈ hfin.toFinset, (ramification f x : ℤ) := by
      exact_mod_cast hle
    push_cast at hle'
    omega
  refine ⟨hμ, hc, hhol, hord, hcrit, fun x hx hx' => ?_⟩
  have h1 := order_sub_untop₀_sub_one hhol' (x := x)
    (fun hxP => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hxP
      exact hx i hi) (hne x)
  rw [hrest x hx', Nat.cast_zero, sub_eq_zero] at h1
  rw [← WithTop.coe_untop₀_of_ne_top (hne x), h1]

/-- **Critical points in a linear family**: near a simple cover all functions of a linear family
are simple covers, and their critical values have the derivative which is the value of the
variation at the critical point. -/
theorem IsSimpleCover.exists_crit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E →ₗ[ℂ] X → ℂ} (hF : ∀ e, HasPolesLE m μ (F e))
    (hm : Injective m) {e₀ : E} (h : IsSimpleCover m μ (F e₀) c) :
    ∃ c' : E → Fin k → X, c' e₀ = c ∧ (∀ j, ContinuousAt (fun e => c' e j) e₀) ∧
      ∀ᶠ e in 𝓝 e₀, IsSimpleCover m μ (F e) (c' e) ∧
        ∀ j, HasFDerivAt (fun e => F e (c' e j)) (evalAt F (c' e j)) e := by
  have hopen : IsOpen (range m)ᶜ := (finite_range m).isClosed.isOpen_compl
  have hhol : ∀ e, ∀ x ∈ (range m)ᶜ, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F e) y :=
    fun e x hx => eventually_of_mem (hopen.mem_nhds hx) fun y hy =>
      (hF e).mdifferentiableAt y fun i hi => hy ⟨i, hi⟩
  have hcm : ∀ j, c j ∈ (range m)ᶜ := fun j ⟨i, hi⟩ => h.mark_ne i j hi
  set φ : Fin k → OpenPartialHomeomorph X ℂ := fun j => chartAt ℂ (c j)
  have hsrc : ∀ j, c j ∈ (φ j).source := fun j => mem_chart_source ℂ (c j)
  have hana : ∀ e j, ∀ y ∈ (φ j).source, y ∈ (range m)ᶜ →
      AnalyticAt ℂ (F e ∘ (φ j).symm) (φ j y) := fun e j y hy hym =>
    analyticAt_chart hy (hhol e y hym)
  let G : Fin k → E →ₗ[ℂ] ℂ → ℂ := fun j => LinearMap.funLeft ℂ ℂ (φ j).symm ∘ₗ F
  have hcrit := fun j => (order_sub_eq_two_iff (hsrc j) (hana e₀ j _ (hsrc j) (hcm j))).1
    (h.order_crit j)
  choose ψ hψ0 hψc hψ using fun j => exists_critical_point (G := G j) (z₀ := φ j (c j))
    (fun e => hana e j _ (hsrc j) (hcm j)) (e₀ := e₀) (hcrit j).1 (hcrit j).2
  set c' : E → Fin k → X := fun e j => (φ j).symm (ψ j e)
  have hc0 : c' e₀ = c := funext fun j => by
    change (φ j).symm (ψ j e₀) = c j
    rw [hψ0, (φ j).left_inv (hsrc j)]
  have hcc : ∀ j, ContinuousAt (fun e => c' e j) e₀ := fun j => by
    refine ContinuousAt.comp (g := (φ j).symm) ?_ (hψc j)
    rw [hψ0]
    exact (φ j).continuousAt_symm ((φ j).map_source (hsrc j))
  have hct : ∀ j, Tendsto (fun e => c' e j) (𝓝 e₀) (𝓝 (c j)) := fun j => by
    have := hcc j
    rwa [ContinuousAt, hc0] at this
  refine ⟨c', hc0, hcc, ?_⟩
  have hinj : ∀ᶠ e in 𝓝 e₀, Injective (c' e) := by
    have : ∀ᶠ e in 𝓝 e₀, ∀ i j, i ≠ j → c' e i ≠ c' e j := eventually_all.2 fun i =>
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij =>
        ((hct i).prodMk_nhds (hct j)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds
          fun he => hij (h.injective he))
    exact this.mono fun e he i j hij => by_contra fun hne => he i j hne hij
  have hord : ∀ᶠ e in 𝓝 e₀, ∀ i,
      RiemannSurface.order (F e) (m i) = ((-(μ i : ℤ) : ℤ) : WithTop ℤ) := by
    refine eventually_all.2 fun i => ?_
    filter_upwards [(isClosed_setOf_lt_order hF i).isOpen_compl.mem_nhds (x := e₀) (by
      rw [mem_compl_iff, mem_ofPred_eq, h.order_mark i, WithTop.coe_le_coe]
      omega)] with e he
    have h1 := (hF e).le_order i
    rw [mem_compl_iff, mem_ofPred_eq] at he
    generalize RiemannSurface.order (F e) (m i) = o at h1 he ⊢
    cases o with
    | top => simp at he
    | coe a =>
      rw [WithTop.coe_le_coe] at h1 he
      rw [WithTop.coe_inj]
      omega
  filter_upwards [hinj, hord, eventually_all.2 hψ, eventually_all.2 fun j =>
    (hct j).eventually (hopen.mem_nhds (hcm j)), eventually_all.2 fun j =>
    (hct j).eventually ((φ j).open_source.mem_nhds (hsrc j)), eventually_all.2 fun j =>
    (hψc j).eventually ((φ j).open_target.mem_nhds (by
      rw [hψ0]
      exact (φ j).map_source (hsrc j)))] with e he1 he2 he3 he4 he5 he6
  have hφc : ∀ j, φ j (c' e j) = ψ j e := fun j => (φ j).right_inv (he6 j)
  refine ⟨isSimpleCover_of_card hm h.pos he1 (hF e).mdifferentiableAt he2 (fun j => ?_)
    (h.card_eq hm).ge (pos_card_of_order_ne_top h.mdifferentiableAt
      (h.order_ne_top (Classical.arbitrary X))), fun j => ?_⟩
  · refine (order_sub_eq_two_iff (he5 j) (hana e j _ (he5 j) (he4 j))).2 ?_
    rw [show chartAt ℂ (c j) (c' e j) = ψ j e from hφc j]
    exact ⟨(he3 j).1, (he3 j).2.1⟩
  · exact (he3 j).2.2

end Surface

end GromovWitten
