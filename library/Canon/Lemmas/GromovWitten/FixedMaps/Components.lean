/-
The components of the stable maps that the circle fixes.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.GromovWitten.FixedMaps.Coordinate
import Canon.Lemmas.RiemannSurface.FibreCount
import Canon.Lemmas.RiemannSurface.InjectiveMaps
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Boundary.SphereFamily
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count

/-!
# The components of a fixed stable map

The circle fixes a stable map to the sphere if every rotation of the sphere turns the map into
itself, up to an automorphism of the domain.  Then the map contracts a component to `0` or `∞`, or
it is `z ↦ z ^ k` there: it is unramified off `0` and `∞`, as the other branch points would come in
infinite families, so by the formula of Riemann and Hurwitz it has one zero and one pole on the
component, which is a sphere.  The nodes and the marked points lie over `0` and `∞` too.

## Main results

* `GromovWitten.FixedMaps.exists_biholomorph_pow`: maps of a connected surface.
* `GromovWitten.FixedMaps.exists_biholomorph_component`: the components of another surface.
* `GromovWitten.FixedMaps.StableMap.toFun_eq_of_mem_specialSet`: the special points.
* `GromovWitten.FixedMaps.StableMap.toFun_eq_of_contracted`: the contracted components.
* `GromovWitten.FixedMaps.StableMap.exists_cover`: the other components.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {f : Y → OnePoint ℂ}

/-- A point of the sphere that all rotations carry into a finite set is `0` or `∞`. -/
theorem eq_zero_or_eq_infty_of_finite {B : Set (OnePoint ℂ)} (hB : B.Finite) {q : OnePoint ℂ}
    (h : ∀ c : Circle, turn c q ∈ B) : q = (0 : ℂ) ∨ q = ∞ := by
  induction q using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z =>
    have : Nontrivial Circle := ⟨_, _, Circle.exp_pi_ne_one⟩
    have : Infinite Circle := PreconnectedSpace.infinite
    refine Or.inl (by_contra fun hz => infinite_univ (α := Circle) (Finite.of_finite_image
      (hB.subset ?_) (f := fun c => turn c z) fun a _ b _ hab => ?_))
    · rintro _ ⟨c, -, rfl⟩
      exact h c
    · simp only [turn_coe, OnePoint.coe_eq_coe] at hab
      exact Circle.ext (mul_right_cancel₀ (fun h => hz (congrArg _ h)) hab)

/-- A holomorphic map to the sphere that all rotations turn into itself, up to automorphisms, is
injective near the points that do not lie over `0` and `∞`. -/
theorem exists_injOn_of_turn [CompactSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (h : ∀ c : Circle, ∃ e : RiemannSurface.Biholomorph Y Y, ∀ y, f (e.toEquiv y) = turn c (f y))
    {x : Y} (hx : coordinate (f x) ≠ 0) : ∃ U ∈ 𝓝 x, InjOn f U := by
  by_contra! hU
  have key := eq_zero_or_eq_infty_of_finite (RiemannSurfaceFibre.finite_not_simple_value hf)
    (q := f x) fun c => by
      obtain ⟨e, he⟩ := h c
      refine ⟨e.toEquiv x, he x, fun U hU' hi => hU _
        ((e.mdifferentiable_toFun x).continuousAt hU') fun a ha b hb hab => ?_⟩
      exact e.toEquiv.injective (hi ha hb ((he a).trans ((congrArg _ hab).trans (he b).symm)))
  rcases key with h | h <;> simp [h] at hx

/-- A holomorphic map from a compact connected surface to the sphere which is not constant, and not
ramified off `0` and `∞`, has one zero and one pole and lives on a sphere. -/
theorem exists_zero_pole [CompactSpace Y] [ConnectedSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hne : ∃ x y, f x ≠ f y) (hu : ∀ x, coordinate (f x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U) :
    Module.finrank ℂ (RiemannSurface.holomorphicOneForms Y) = 0 ∧
      ∃ (a b : Y) (d : ℕ), a ≠ b ∧ 0 < d ∧ f a = (0 : ℂ) ∧ f b = ∞ ∧
        (∀ x, x ≠ a → x ≠ b → coordinate (f x) ≠ 0) ∧
        RiemannSurface.order (fun x => coordinate (f x)) a = ((d : ℤ) : WithTop ℤ) ∧
        RiemannSurface.order (fun x => coordinate (f x)) b = ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
  classical
  have hmer : RiemannSurface.MeromorphicOn (fun x => coordinate (f x)) univ :=
    fun x _ => (order_coordinate hf x).1
  have htop := order_coordinate_ne_top hf hne
  set E := (finite_setOf_order_ne_zero hmer htop).toFinset with hE
  have hmem : ∀ x, x ∈ E ↔ coordinate (f x) = 0 := fun x => by
    rw [hE, Finite.mem_toFinset, mem_ofPred_eq]
    exact order_coordinate_ne_zero_iff hf (htop x)
  have hinf : ∀ x, f x = ∞ → x ∈ E.filter (f · = ∞) := fun x hx =>
    Finset.mem_filter.2 ⟨(hmem x).2 (by rw [hx, coordinate_infty]), hx⟩
  have hhol : ∀ x ∉ E.filter (f · = ∞),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => coordinate (f x)) x := fun x hx =>
    mdifferentiableAt_coordinate (hf x) fun h => hx (hinf x h)
  have hneg : ∀ p ∈ E.filter (f · = ∞), RiemannSurface.order (fun x => coordinate (f x)) p < 0 :=
    fun p hp => (order_coordinate hf p).2 (Finset.mem_filter.1 hp).2 (htop p)
  have hinc : ∀ x, RiemannSurface.order
      (fun y => coordinate (f y) - coordinate (f x)) x ≠ ⊤ := fun x h => by
    have h1 := fun y => apply_eq_of_order_eq_top hhol hneg h (y := y)
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    have h2 : ∀ y, f y = (coordinate (f x) : OnePoint ℂ) := fun y => by
      rw [← (h1 y).2.1, coe_coordinate fun h => (h1 y).1 (hinf y h)]
    obtain ⟨a, b, hab⟩ := hne
    exact hab ((h2 a).trans (h2 b).symm)
  have hone : ∀ x, coordinate (f x) ≠ 0 → RiemannSurface.order
      (fun y => coordinate (f y) - coordinate (f x)) x = 1 := fun x hx => by
    obtain ⟨U, hU, hi⟩ := hu x hx
    have hV : IsOpen (interior U ∩ f ⁻¹' {∞}ᶜ) :=
      isOpen_interior.inter (isOpen_compl_singleton.preimage hf.continuous)
    refine order_sub_eq_one_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_injOn hV
      (fun y hy => (mdifferentiableAt_coordinate (hf y) hy.2).mdifferentiableWithinAt)
      (fun a ha b hb hab => hi (interior_subset ha.1) (interior_subset hb.1) ?_)
      ⟨mem_interior_iff_mem_nhds.2 hU, fun h => hx (by rw [h, coordinate_infty])⟩)
    rw [← coe_coordinate ha.2, ← coe_coordinate hb.2]
    exact congrArg _ hab
  -- the orders add up to zero
  have hsum : ∑ x ∈ E, (RiemannSurface.order (fun x => coordinate (f x)) x).untop₀ = 0 := by
    rw [← finsum_order_eq_zero hmer htop, finsum_eq_sum_of_support_subset]
    intro x hx
    rw [hE, Finite.coe_toFinset, mem_ofPred_eq]
    exact fun h => hx (by simp [h])
  -- the formula of Riemann and Hurwitz
  have hrh : (E.card : ℤ) =
      2 - 2 * (Module.finrank ℂ (RiemannSurface.holomorphicOneForms Y) : ℤ) := by
    have h1 := finsum_formOrder_eq_finrank (isMeromorphicFamily_deriv hmer) fun x =>
      formOrder_deriv_ne_top hhol hneg (hinc x)
    have h2 := formOrder_deriv_add_one hhol hneg
    rw [finsum_eq_sum_of_support_subset _ (s := E) fun x hx => ?_,
      Finset.sum_congr rfl (g := fun x =>
        (RiemannSurface.order (fun x => coordinate (f x)) x).untop₀ - 1) fun x hx => ?_,
      Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    · linarith
    · have h3 := h2 x
      rw [(hmem x).1 hx] at h3
      simp only [sub_zero] at h3
      rw [← h3]
      generalize hk : formOrder _ x = k
      cases k with
      | top => exact absurd hk (formOrder_deriv_ne_top hhol hneg (hinc x))
      | coe k => simp [← WithTop.coe_one, ← WithTop.coe_add]
    · refine (hmem x).2 (by_contra fun h0 => hx ?_)
      have h3 := h2 x
      rw [hone x h0] at h3
      generalize hk : formOrder _ x = k at h3
      cases k with
      | top => simp at h3
      | coe k =>
        have h4 : k + 1 = 1 := by exact_mod_cast h3
        obtain rfl : k = 0 := by omega
        simp [hk]
  have hEne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ∀ x, coordinate (f x) ≠ 0 := fun x hx => by
      have := (hmem x).2 hx
      simp [h] at this
    have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => coordinate (f x) := fun x =>
      mdifferentiableAt_coordinate (hf x) fun h => h0 x (by rw [h, coordinate_infty])
    obtain ⟨v, hv⟩ := hd.exists_eq_const_of_compactSpace
    obtain ⟨x, y, hxy⟩ := hne
    refine hxy ?_
    rw [← coe_coordinate (q := f x) fun h => h0 x (by rw [h, coordinate_infty]),
      ← coe_coordinate (q := f y) fun h => h0 y (by rw [h, coordinate_infty])]
    exact congrArg _ ((congrFun hv x).trans (congrFun hv y).symm)
  -- so there are two points in all
  have hneE : ∀ x ∈ E, (RiemannSurface.order (fun x => coordinate (f x)) x).untop₀ ≠ 0 :=
    fun x hx h => by
      have h1 : RiemannSurface.order (fun x => coordinate (f x)) x ≠ 0 := by
        simpa [hE] using hx
      rw [← WithTop.coe_untop₀_of_ne_top (htop x), h] at h1
      exact h1 rfl
  have hcard : E.card ≠ 1 := fun h => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    rw [ha, Finset.sum_singleton] at hsum
    exact hneE a (by simp [ha]) hsum
  have hpos := hEne.card_pos
  have h2 : E.card = 2 := by omega
  refine ⟨by omega, ?_⟩
  have hval : ∀ x ∈ E, (0 < (RiemannSurface.order (fun x => coordinate (f x)) x).untop₀ →
      f x = (0 : ℂ)) ∧ ((RiemannSurface.order (fun x => coordinate (f x)) x).untop₀ < 0 →
        f x = ∞) := fun x hx => by
    by_cases h : f x = ∞
    · refine ⟨fun h1 => ?_, fun _ => h⟩
      have := (order_coordinate hf x).2 h (htop x)
      rw [← WithTop.coe_untop₀_of_ne_top (htop x), ← WithTop.coe_zero, WithTop.coe_lt_coe] at this
      omega
    · refine ⟨fun _ => by rw [← coe_coordinate h, (hmem x).1 hx], fun h1 => ?_⟩
      have h3 : 0 ≤ RiemannSurface.order (fun x => coordinate (f x)) x :=
        (analyticAt_chart (mem_chart_source ℂ x) <| eventually_of_mem
          ((hf x).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds h)) fun z hz =>
            mdifferentiableAt_coordinate (hf z) hz).meromorphicOrderAt_nonneg
      rw [← WithTop.coe_untop₀_of_ne_top (htop x), ← WithTop.coe_zero, WithTop.coe_le_coe] at h3
      omega
  obtain ⟨a, b, hab, hEab⟩ := Finset.card_eq_two.1 h2
  have hsum' := hsum
  rw [hEab, Finset.sum_pair hab] at hsum'
  have key : ∀ a b : Y, a ≠ b → E = {a, b} →
      0 < (RiemannSurface.order (fun x => coordinate (f x)) a).untop₀ →
      (RiemannSurface.order (fun x => coordinate (f x)) a).untop₀ +
        (RiemannSurface.order (fun x => coordinate (f x)) b).untop₀ = 0 →
      ∃ (a b : Y) (d : ℕ), a ≠ b ∧ 0 < d ∧ f a = (0 : ℂ) ∧ f b = ∞ ∧
        (∀ x, x ≠ a → x ≠ b → coordinate (f x) ≠ 0) ∧
        RiemannSurface.order (fun x => coordinate (f x)) a = ((d : ℤ) : WithTop ℤ) ∧
        RiemannSurface.order (fun x => coordinate (f x)) b = ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
    intro a b hab hEab ha hs
    have ha' : a ∈ E := by simp [hEab]
    have hb' : b ∈ E := by simp [hEab]
    refine ⟨a, b, (RiemannSurface.order (fun x => coordinate (f x)) a).untop₀.toNat, hab, by omega,
      (hval a ha').1 ha, (hval b hb').2 (by omega), fun x hxa hxb hx => ?_, ?_, ?_⟩
    · have := (hmem x).2 hx
      simp [hEab, hxa, hxb] at this
    · rw [Int.toNat_of_nonneg ha.le, WithTop.coe_untop₀_of_ne_top (htop a)]
    · rw [Int.toNat_of_nonneg ha.le, ← eq_neg_of_add_eq_zero_right hs,
        WithTop.coe_untop₀_of_ne_top (htop b)]
  rcases lt_or_gt_of_ne (hneE a (by simp [hEab])) with h | h
  · exact key b a hab.symm (by rw [hEab, Finset.pair_comm]) (by omega) (by omega)
  · exact key a b hab hEab h hsum'

/-- **A holomorphic map from a compact connected surface to the sphere** which is not constant, and
not ramified off `0` and `∞`, is `z ↦ z ^ d`. -/
theorem exists_biholomorph_pow [CompactSpace Y] [ConnectedSpace Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hne : ∃ x y, f x ≠ f y)
    (hu : ∀ x, coordinate (f x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ d : ℕ, 0 < d ∧ ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) Y,
      ∀ q, f (e.toEquiv q) = q.map (· ^ d) := by
  classical
  obtain ⟨h0, a, b, d, hab, hd, hfa, hfb, hfx, ha, hb⟩ := exists_zero_pole hf hne hu
  have hmer : RiemannSurface.MeromorphicOn (fun x => coordinate (f x)) univ :=
    fun x _ => (order_coordinate hf x).1
  have hvan : ∀ θ ∈ RiemannSurface.holomorphicOneForms Y,
      θ ⟨chartAt ℂ b, chart_mem_atlas ℂ b⟩ (chartAt ℂ b b) = 0 := fun θ hθ => by
    have := Module.finrank_zero_iff.1 h0
    have h : θ = 0 := congrArg Subtype.val
      (Subsingleton.elim (⟨θ, hθ⟩ : RiemannSurface.holomorphicOneForms Y) 0)
    simp [h]
  -- a function with one simple pole, at the pole of `f`, and a zero at the zero of `f`
  obtain ⟨u₀, hu₀, hu₀d, hu₀b⟩ := exists_order_eq_neg_one hvan
  obtain ⟨hu, hub⟩ := order_affine hu₀ hu₀b one_ne_zero (-u₀ a)
  set u : Y → ℂ := fun x => 1 * (u₀ x + -u₀ a) with hudef
  have hud : ∀ x ≠ b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u x := fun x hx =>
    mdifferentiableAt_const.mul ((hu₀d x hx).add mdifferentiableAt_const)
  have hua : u a = 0 := by simp [hudef]
  have huniq := existsUnique_eq_of_order_eq_neg_one hu hud hub
  have hune : ∀ x, RiemannSurface.order u x ≠ ⊤ := fun x hx => by
    have := (isClopen_setOf_order_eq_top hu).eq_univ ⟨x, hx⟩
    exact absurd (hub.symm.trans (this.ge (mem_univ b))) WithTop.coe_ne_top
  have huan : ∀ x ≠ b, AnalyticAt ℂ (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x hx =>
    analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem (isOpen_ne.mem_nhds hx) hud)
  have hfan : ∀ x ≠ b, AnalyticAt ℂ ((fun x => coordinate (f x)) ∘ (chartAt ℂ x).symm)
      (chartAt ℂ x x) := fun x hx =>
    analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy =>
      mdifferentiableAt_coordinate (hf y) fun h => by
        by_cases hya : y = a
        · rw [hya, hfa] at h
          exact OnePoint.coe_ne_infty _ h
        · exact hfx y hya hy (by rw [h, coordinate_infty]))
  have hu1 : RiemannSurface.order u a = ((1 : ℤ) : WithTop ℤ) := by
    have hsum := finsum_order_eq_zero hu hune
    rw [finsum_eq_sum_of_support_subset _ (s := {a, b}) fun x hx => ?_, Finset.sum_pair hab, hub,
      WithTop.untop₀_coe] at hsum
    · rw [← WithTop.coe_untop₀_of_ne_top (hune a), show
        (RiemannSurface.order u a).untop₀ = 1 by linarith]
    · by_contra hx'
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        not_or] at hx'
      refine hx ?_
      have h1 : (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun h => by
        simp only [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h
        exact hx'.1 ((huniq 0).unique ⟨hx'.2, h⟩ ⟨hab, hua⟩)
      have h2 : RiemannSurface.order u x = 0 := by
        rw [RiemannSurface.order, (huan x hx'.2).meromorphicOrderAt_eq,
          (huan x hx'.2).analyticOrderAt_eq_zero.2 h1]
        rfl
      simp [h2]
  -- the coordinate of `f` is a multiple of a power of the function
  obtain ⟨x₁, ⟨hx₁b, hx₁⟩, -⟩ := huniq 1
  have hx₁a : x₁ ≠ a := fun h => by rw [h, hua] at hx₁; exact zero_ne_one hx₁
  set v := coordinate (f x₁)
  have hv : v ≠ 0 := hfx x₁ hx₁a hx₁b
  set g : Y → ℂ := fun x => coordinate (f x) + -v * u x ^ d with hg
  have hgm : RiemannSurface.MeromorphicOn g univ := fun x hx =>
    (hmer x hx).add ((MeromorphicAt.const (-v) _).mul ((hu x hx).pow d))
  have hpow : ∀ x (k : ℤ), RiemannSurface.order u x = (k : WithTop ℤ) →
      meromorphicOrderAt ((fun _ => -v) * (u ∘ (chartAt ℂ x).symm) ^ d) (chartAt ℂ x x) =
        ((d * k : ℤ) : WithTop ℤ) := fun x k hk => by
    rw [meromorphicOrderAt_mul (MeromorphicAt.const _ _) ((hu x trivial).pow d),
      meromorphicOrderAt_const, if_neg (neg_ne_zero.2 hv), zero_add,
      meromorphicOrderAt_pow (hu x trivial)]
    show (d : WithTop ℤ) * RiemannSurface.order u x = _
    rw [hk]
    push_cast
    rfl
  have hgo : ∀ x (k m : ℤ), (m : WithTop ℤ) ≤ RiemannSurface.order (fun x => coordinate (f x)) x →
      RiemannSurface.order u x = (k : WithTop ℤ) → m ≤ d * k →
        (m : WithTop ℤ) ≤ RiemannSurface.order g x := fun x k m h1 h2 h3 => by
    refine le_trans (le_min h1 ?_) (meromorphicOrderAt_add (hmer x trivial)
      ((MeromorphicAt.const (-v) _).mul ((hu x trivial).pow d)))
    exact (WithTop.coe_le_coe.2 h3).trans (hpow x k h2).ge
  have hgan : ∀ x ≠ b, AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x hx =>
    (hfan x hx).add (analyticAt_const.mul ((huan x hx).pow d))
  have hgx₁ : g x₁ = 0 := by simp [hg, hx₁, v]
  have htop : ∀ x, RiemannSurface.order g x = ⊤ := by
    refine order_eq_top_of_sum_pos hgm (s := {a, b, x₁})
      (m := fun x => if x = a then d else if x = b then -d else 1) (fun x hx => ?_)
      (fun x hx => (hgan x fun h => hx (by simp [h])).meromorphicOrderAt_nonneg) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [if_pos rfl]
        exact hgo x 1 d ha.ge hu1 (by simp)
      · rw [if_neg hab.symm, if_pos rfl]
        exact hgo x (-1) (-d) hb.ge hub (by simp)
      · rw [if_neg hx₁a, if_neg hx₁b]
        have h1 : analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 :=
          analyticOrderAt_ne_zero.2 ⟨hgan x hx₁b, by
            simp only [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), hgx₁]⟩
        rw [RiemannSurface.order, (hgan x hx₁b).meromorphicOrderAt_eq]
        generalize analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = k at h1 ⊢
        cases k with
        | top => simp
        | coe k =>
          have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => h1 (by simp [h])
          simp only [ENat.map_natCast]
          exact_mod_cast hk
    · rw [Finset.sum_insert (by simp [hab, hx₁a.symm]), Finset.sum_pair hx₁b.symm, if_pos rfl,
        if_neg hab.symm, if_pos rfl, if_neg hx₁a, if_neg hx₁b]
      omega
  have hgz : ∀ x ≠ b, coordinate (f x) = v * u x ^ d := fun x hx => by
    have h1 := (hgan x hx).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ))
    have h2 := tendsto_nhds_unique (h1.congr' (meromorphicOrderAt_eq_top_iff.1 (htop x)))
      tendsto_const_nhds
    simp only [comp_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x), hg] at h2
    linear_combination h2
  -- a root of the factor
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq v hd
  have hr0 : r ≠ 0 := fun h => hv (by rw [← hr, h, zero_pow hd.ne'])
  obtain ⟨hw, hwb⟩ := order_affine hu hub hr0 0
  obtain ⟨e, heb, hex⟩ := exists_biholomorph_sphere hw
    (fun x hx => mdifferentiableAt_const.mul ((hud x hx).add mdifferentiableAt_const)) hwb
  have hfe : ∀ x, f x = (e.toEquiv x).map (· ^ d) := fun x => by
    by_cases hx : x = b
    · rw [hx, heb, hfb, OnePoint.map_infty]
    · rw [hex x hx, OnePoint.map_some, add_zero, mul_pow, hr, ← hgz x hx, coe_coordinate]
      intro h
      by_cases hxa : x = a
      · rw [hxa, hfa] at h
        exact OnePoint.coe_ne_infty _ h
      · exact hfx x hxa hx (by rw [h, coordinate_infty])
  refine ⟨d, hd, biholSymm e, fun q => ?_⟩
  rw [hfe]
  exact congrArg _ (e.toEquiv.apply_symm_apply q)

/-- **A holomorphic map from a compact surface to the sphere** that is not ramified off `0` and `∞`
is constant or `z ↦ z ^ d` on every component. -/
theorem exists_biholomorph_component [CompactSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hu : ∀ x, coordinate (f x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U) {x : Y}
    (hx : ∃ y ∈ connectedComponent x, f y ≠ f x) :
    ∃ d : ℕ, 0 < d ∧ ∃ U : TopologicalSpace.Opens Y, (U : Set Y) = connectedComponent x ∧
      ∃ e : RiemannSurface.Biholomorph (OnePoint ℂ) U, ∀ q, f (e.toEquiv q) = q.map (· ^ d) := by
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  let U : TopologicalSpace.Opens Y := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hUc : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have hUk : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨y, hy, hyx⟩ := hx
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) :=
    (contMDiff_subtype_val (n := (1 : WithTop ℕ∞))).mdifferentiable (by simp)
  obtain ⟨k, hk, j, hj⟩ := exists_biholomorph_pow (f := f ∘ (Subtype.val : U → _)) (hf.comp hd)
    ⟨⟨y, hy⟩, ⟨x, mem_connectedComponent⟩, hyx⟩ fun z hz => by
      obtain ⟨V, hV, hi⟩ := hu z hz
      exact ⟨_, continuous_subtype_val.continuousAt hV, fun a ha b hb hab =>
        Subtype.ext (hi ha hb hab)⟩
  exact ⟨k, hk, U, rfl, j, hj⟩

/-- Such a component is a cover `z ↦ z ^ k` of the sphere. -/
theorem exists_cover [CompactSpace Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hu : ∀ x, coordinate (f x) ≠ 0 → ∃ U ∈ 𝓝 x, InjOn f U) {x : Y}
    (hx : ∃ y ∈ connectedComponent x, f y ≠ f x) :
    ∃ k : ℕ, 0 < k ∧ ∃ j : OnePoint ℂ → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j ∧ IsOpenEmbedding j ∧
      range j = connectedComponent x ∧ ∀ q, f (j q) = q.map (· ^ k) := by
  obtain ⟨k, hk, U, hU, j, hj⟩ := exists_biholomorph_component hf hu hx
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → Y) :=
    (contMDiff_subtype_val (n := (1 : WithTop ℕ∞))).mdifferentiable (by simp)
  refine ⟨k, hk, fun q => (j.toEquiv q).1, hd.comp j.mdifferentiable_toFun,
    U.isOpenEmbedding'.comp (biholHomeomorph j).isOpenEmbedding, ?_, hj⟩
  show range (Subtype.val ∘ j.toEquiv) = _
  rw [range_comp, j.toEquiv.range_eq_univ, image_univ, Subtype.range_val, hU]

namespace StableMap

variable {g n d : ℕ} {f : StableMap g n d}

/-- The automorphisms of a nodal curve move branches to branches. -/
theorem apply_mem_branchSet {C : NodalCurve n} {e : C.carrier → C.carrier}
    (he : Sym2.map e '' C.nodePairs = C.nodePairs) {x : C.carrier} (hx : x ∈ C.branchSet) :
    e x ∈ C.branchSet := by
  have h : ∀ y, y ∈ C.branchSet ↔ ∃ z ∈ C.nodePairs, y ∈ z := fun y => by
    constructor
    · rintro ⟨⟨k, b⟩, rfl⟩
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      cases b
      exacts [Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _]
    · rintro ⟨_, ⟨k, rfl⟩, hy⟩
      rcases Sym2.mem_iff.1 hy with rfl | rfl
      exacts [⟨(k, false), rfl⟩, ⟨(k, true), rfl⟩]
  obtain ⟨z, hz, hxz⟩ := (h x).1 hx
  exact (h _).2 ⟨_, he.le ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hxz, rfl⟩⟩

/-- **The special points of a fixed stable map lie over `0` and `∞`.** -/
theorem toFun_eq_of_mem_specialSet (hf : f.toModuli ∈ fixedLocus g n d) {x : f.curve.carrier}
    (hx : x ∈ f.curve.specialSet) : f.toFun x = (0 : ℂ) ∨ f.toFun x = ∞ := by
  refine eq_zero_or_eq_infty_of_finite (f.curve.finite_specialSet.image f.toFun) fun c => ?_
  obtain ⟨e, he, hm, hc⟩ := toModuli_mem_fixedLocus.1 hf c
  refine ⟨e.toEquiv x, ?_, hc x⟩
  rcases hx with hx | ⟨i, rfl⟩
  · exact Or.inl (apply_mem_branchSet he hx)
  · exact Or.inr ⟨i, (hm i).symm⟩

/-- **The curves that a fixed stable map contracts lie over `0` and `∞`.** -/
theorem toFun_eq_of_contracted (hf : f.toModuli ∈ fixedLocus g n d) {x : f.curve.carrier}
    (hx : ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x) :
    f.toFun x = (0 : ℂ) ∨ f.toFun x = ∞ := by
  have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
  have hfin : Finite (ConnectedComponents f.curve.carrier) := finite_of_compact_of_discrete
  refine eq_zero_or_eq_infty_of_finite
    (B := f.toFun '' {x | ∀ y ∈ connectedComponent x, f.toFun y = f.toFun x}) ?_ fun c => ?_
  · refine (finite_range fun K : ConnectedComponents f.curve.carrier =>
      f.toFun (surjInv ConnectedComponents.surjective_coe K)).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨ConnectedComponents.mk y, hy _ (ConnectedComponents.coe_eq_coe'.1
      (surjInv_eq ConnectedComponents.surjective_coe _))⟩
  · obtain ⟨e, -, -, hc⟩ := toModuli_mem_fixedLocus.1 hf c
    refine ⟨e.toEquiv x, fun y hy => ?_, hc x⟩
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective y
    rw [hc, hc, hx z]
    have h := (biholHomeomorph e).image_connectedComponentIn (mem_univ x)
    rw [connectedComponentIn_univ, image_univ, (biholHomeomorph e).range_coe,
      connectedComponentIn_univ] at h
    obtain ⟨w, hw, hwz⟩ := h.ge hy
    exact (biholHomeomorph e).injective hwz ▸ hw

/-- **The components that a fixed stable map does not contract are covers `z ↦ z ^ k` of the
sphere.** -/
theorem exists_cover (hf : f.toModuli ∈ fixedLocus g n d) {x : f.curve.carrier}
    (hx : ∃ y ∈ connectedComponent x, f.toFun y ≠ f.toFun x) :
    ∃ k : ℕ, 0 < k ∧ ∃ j : OnePoint ℂ → f.curve.carrier, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j ∧
      IsOpenEmbedding j ∧ range j = connectedComponent x ∧
        ∀ q, f.toFun (j q) = q.map (· ^ k) :=
  FixedMaps.exists_cover f.mdifferentiable
    (fun _ => exists_injOn_of_turn f.mdifferentiable fun c => by
      obtain ⟨e, -, -, he⟩ := toModuli_mem_fixedLocus.1 hf c
      exact ⟨e, he⟩) hx

end StableMap

end GromovWitten.FixedMaps
