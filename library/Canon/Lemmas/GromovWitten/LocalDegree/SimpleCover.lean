/-
Functions with simple critical points on marked surfaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation
import Canon.Lemmas.StableMappingClass.Moduli.Family.MatchedCharts

/-!
# Simple covers

A simple cover is a function on a marked surface with poles of given orders at the marks whose
critical points are simple.  On a smooth curve there are disjoint discs at the critical points and
marks with coordinates in which the function is a square at the critical points.

## Main definitions

* `GromovWitten.IsSimpleCover`.

## Main results

* `GromovWitten.IsSimpleCover.of_comp`: simple covers are carried along biholomorphisms.
* `GromovWitten.IsSimpleCover.exists_discs`: the discs.
-/

open Set Metric Filter Topology Function
open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n k : ℕ}

/-- The function `f` has poles of order `μ i` at the marks `m i`, is holomorphic elsewhere and has
the simple critical points `c j` and no others. -/
structure IsSimpleCover (m : Fin n → X) (μ : Fin n → ℕ) (f : X → ℂ) (c : Fin k → X) : Prop where
  pos : ∀ i, 0 < μ i
  injective : Injective c
  mdifferentiableAt : ∀ x, (∀ i, m i ≠ x) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  order_mark : ∀ i, RiemannSurface.order f (m i) = ((-(μ i : ℤ) : ℤ) : WithTop ℤ)
  order_crit : ∀ j, RiemannSurface.order (fun y => f y - f (c j)) (c j) = ((2 : ℤ) : WithTop ℤ)
  order_eq_one : ∀ x, (∀ i, m i ≠ x) → (∀ j, c j ≠ x) →
    RiemannSurface.order (fun y => f y - f x) x = ((1 : ℤ) : WithTop ℤ)

variable {m : Fin n → X} {μ : Fin n → ℕ} {f : X → ℂ} {c : Fin k → X}

/-- A mark is no critical point. -/
theorem IsSimpleCover.mark_ne (h : IsSimpleCover m μ f c) (i : Fin n) (j : Fin k) : m i ≠ c j := by
  intro he
  have h1 := h.order_mark i
  have hneg : RiemannSurface.order f (m i) < 0 := by
    rw [h1]
    have := h.pos i
    exact_mod_cast (by omega : -(μ i : ℤ) < 0)
  have h2 := order_sub_apply_of_neg hneg
  have h3 := h.order_crit j
  rw [← he, h2, h1] at h3
  have := WithTop.coe_inj.1 h3
  omega

/-- Simple covers are carried along biholomorphisms. -/
theorem IsSimpleCover.of_comp {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (e : RiemannSurface.Biholomorph X Y) {m : Fin n → X} {m' : Fin n → Y} {f : Y → ℂ}
    {c : Fin k → X} (h : IsSimpleCover m μ (fun x => f (e.toEquiv x)) c)
    (hm : ∀ i, m' i = e.toEquiv (m i)) : IsSimpleCover m' μ f fun j => e.toEquiv (c j) := by
  have hx : ∀ y, ∃ x, e.toEquiv x = y := e.toEquiv.surjective
  refine ⟨h.pos, e.toEquiv.injective.comp h.injective, fun y hy => ?_, fun i => ?_, fun j => ?_,
    fun y hy hy' => ?_⟩
  · obtain ⟨x, rfl⟩ := hx y
    have h1 := (h.mdifferentiableAt x fun i hi => hy i (by rw [hm, hi]))
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((fun x => f (e.toEquiv x)) ∘ e.toEquiv.symm)
        (e.toEquiv x) := MDifferentiableAt.comp (e.toEquiv x)
          (by rwa [Equiv.symm_apply_apply]) (e.mdifferentiable_invFun _)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp)
  · rw [hm, ← order_comp_biholomorph e f]
    exact h.order_mark i
  · rw [← order_comp_biholomorph e fun y => f y - f (e.toEquiv (c j))]
    exact h.order_crit j
  · obtain ⟨x, rfl⟩ := hx y
    rw [← order_comp_biholomorph e fun y => f y - f (e.toEquiv x)]
    exact h.order_eq_one x (fun i hi => hy i (by rw [hm, hi])) fun j hj => hy' j (by rw [hj])

end Surface

variable {g n k : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ} {f : C.carrier → ℂ}
  {c : Fin k → C.carrier}

/-- **Square coordinates at the critical points** of a function on a smooth curve. -/
theorem IsSimpleCover.exists_discs (h : IsSimpleCover C.mark μ f c) (hC : C.nodes = 0)
    (hk : 0 < k) :
    ∃ (F : CoverDiscs C) (hF : F.crit = k) (r : ℂ), r ≠ 0 ∧
      (∀ j, F.center (.inl (.inl j)) = c (Fin.cast hF j)) ∧
      ∀ j (z : ℂ), ‖z‖ ≤ 2 → f ((F.coord (.inl (.inl j))).symm z) =
        f (F.center (.inl (.inl j))) + r ^ 2 * z ^ 2 := by
  classical
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  set pt : Cut k C.nodes ⊕ Fin n → C.carrier := Sum.elim (Sum.elim c isEmptyElim) C.mark
  have hinj : Injective pt := by
    rintro ((j | p) | i) ((j' | p') | i') he
    · exact congrArg (fun j => Sum.inl (Sum.inl j)) (h.injective he)
    · exact isEmptyElim p'
    · exact absurd he.symm (h.mark_ne _ _)
    · exact isEmptyElim p
    · exact isEmptyElim p
    · exact isEmptyElim p
    · exact absurd he (h.mark_ne _ _)
    · exact isEmptyElim p'
    · exact congrArg Sum.inr (C.injective_mark he)
  obtain ⟨U, hU, hUd⟩ := (finite_range pt).t2_separation
  have hcoord : ∀ s, ∃ e : OpenPartialHomeomorph C.carrier ℂ,
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier ∧ pt s ∈ e.source ∧
      e.source ⊆ U (pt s) ∧ e (pt s) = 0 ∧
      ∀ j, s = .inl (.inl j) → ∀ y ∈ e.source, f y = f (pt s) + e y ^ 2 := by
    rintro ((j | p) | i)
    · obtain ⟨e, he, h1, h2, h3, h4⟩ := exists_coordinate_pow (f := f) (x := c j) (k := 2)
        ((hU (c j)).2.inter (finite_range C.mark).isClosed.isOpen_compl)
        ⟨(hU _).1, fun ⟨i, hi⟩ => h.mark_ne i j hi⟩
        (fun y hy => h.mdifferentiableAt y fun i hi => hy.2 ⟨i, hi⟩) two_ne_zero (h.order_crit j)
      exact ⟨e, he, h1, h2.trans inter_subset_left, h3, fun _ _ => h4⟩
    · exact isEmptyElim p
    · set φ := chartAt ℂ (C.mark i)
      obtain ⟨e, he, h1, -, h3⟩ := Necks.exists_chart_of_injOn (S := φ.source ∩ U (C.mark i))
        (u := fun y => φ y - φ (C.mark i)) (φ.open_source.inter (hU _).2)
        (fun y hy => ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hy.1).sub
          mdifferentiableAt_const).mdifferentiableWithinAt)
        (fun y hy y' hy' he => φ.injOn hy.1 hy'.1 (sub_left_injective he))
        ⟨_, mem_chart_source ℂ _, (hU _).1⟩
      exact ⟨e, he, h1 ▸ ⟨mem_chart_source ℂ _, (hU _).1⟩, h1.le.trans inter_subset_right,
        (h3 _).trans (sub_self _), fun j hj => absurd hj (by simp)⟩
  choose e he hsrc hsub he0 hef using hcoord
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ s, z ∈ (e s).target := eventually_all.2 fun s =>
    (e s).open_target.mem_nhds (he0 s ▸ (e s).map_source (hsrc s))
  obtain ⟨R, hR, hball⟩ := eventually_nhds_iff_ball.1 hev
  set r : ℂ := ((R / 3 : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hscale : ∀ z : ℂ, ‖z‖ ≤ 2 → r * z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  set coord : Cut k C.nodes ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ := fun s =>
    (e s).transHomeomorph (affineHomeomorph 0 (inv_ne_zero hr))
  have haff : ∀ z, (affineHomeomorph 0 (inv_ne_zero hr)).symm z = r * z := fun z => by
    rw [Homeomorph.symm_apply_eq]
    change z = 0 + r⁻¹ * (r * z)
    rw [zero_add, inv_mul_cancel_left₀ hr]
  have hsymm : ∀ s z, (coord s).symm z = (e s).symm (r * z) := fun s z => by
    simp [coord, haff]
  have hz0 : ∀ s, (coord s).symm 0 = pt s := fun s => by
    rw [hsymm, mul_zero, ← he0 s, (e s).left_inv (hsrc s)]
  have hdisc : ∀ s z, ‖z‖ ≤ 2 → (coord s).symm z ∈ U (pt s) := fun s z hz =>
    hsymm s z ▸ hsub s ((e s).map_target (hball _ (hscale z hz) s))
  refine ⟨
    { crit := k
      crit_pos := hk
      coord := coord
      coord_mem := fun s => transHomeomorph_affine_mem_maximalAtlas (he s) 0 (inv_ne_zero hr)
      closedBall_subset := fun s z hz => by
        change z ∈ ((e s).transHomeomorph _).target
        simpa [haff] using hball _ (hscale z (mem_closedBall_zero_iff.1 hz)) s
      coord_branch := isEmptyElim
      coord_mark := fun i => hz0 (.inr i)
      pairwise_disjoint := fun s s' hs => disjoint_left.2 fun x ⟨z, hz, hx⟩ ⟨z', hz', hx'⟩ =>
        disjoint_left.1 (hUd (mem_range_self s) (mem_range_self s') fun h => hs (hinj h))
          (hx ▸ hdisc s z (mem_closedBall_zero_iff.1 hz))
          (hx' ▸ hdisc s' z' (mem_closedBall_zero_iff.1 hz')) }, rfl, r, hr,
    fun j => hz0 (.inl (.inl j)), fun j z hz => ?_⟩
  have ht := hball _ (hscale z hz) (.inl (.inl j))
  change f ((coord _).symm z) = f ((coord _).symm 0) + _
  rw [hz0, hsymm, hef _ j rfl _ ((e _).map_target ht), (e _).right_inv ht, mul_pow]

end GromovWitten
