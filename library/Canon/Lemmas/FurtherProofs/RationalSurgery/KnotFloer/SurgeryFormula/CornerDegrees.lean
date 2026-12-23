/-
Degrees at the third corners of a triple with a meridian.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.QuadrupleDegrees

/-!
# Degrees at the third corners

In a triple with a meridian index the classes of triangles into a third corner with a given length
of the third arc at this index come from one class of generators of the first pair, and the grading
there less their degree is one number: the degree of the corner at that length.  It changes as the
grading of the third pair along classes of discs, and across a product of the two corners of a
quadruple by the degree of the class from one third corner to the other, so these numbers grade
the copies in the cone of a twisted surgery triangle and keep the grading of the first pair.

## Main definitions

* `KnotFloer.SurgeryFormula.MeridianTriple`: periodic classes, gradings and the map to the circle.
* `KnotFloer.SurgeryFormula.CornerDegree`: the degree of a third corner at a length.

## Main results

* `KnotFloer.SurgeryFormula.CornerDegree.unique`: it is one number.
* `KnotFloer.SurgeryFormula.CornerDegree.exists_of_disc`: it follows classes of discs.
* `KnotFloer.SurgeryFormula.CornerDegree.exists_of_product`, `exists_of_corner`: it passes a
  product of corners both ways.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- *A triple with a meridian* `k₀`: at the corner `θ` the second pair has periodic classes of
degree zero with any turns elsewhere, the first and third pairs have gradings `M` and `M'` and a
map to the circle has degree zero on the first family and off `k₀` on the others, not at `k₀` on
the second. -/
structure MeridianTriple (a b c : Fin d → Circle → S) (p : S) (k₀ : Fin d)
    (θ : SymmetricProductSpace S d) (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
    (M' : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ) : Prop where
  closed : ∃ g, Surface.IsOfType S g 0 0 ∧ (2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
  family₁ : IsCurveFamily a
  family₂ : IsCurveFamily b
  family₃ : IsCurveFamily c
  crosses₁₂ : Crosses a b
  crosses₂₃ : Crosses b c
  crosses₁₃ : Crosses a c
  notMem₁ : p ∉ circleSet a
  notMem₂ : p ∉ circleSet b
  notMem₃ : p ∉ circleSet c
  periodic : ∀ N : Fin d → ℤ, N k₀ = 0 →
    HasDiscArcs b c p θ θ (turnLengths N) (turnLengths (-N)) 0
  grading : ∀ x x' (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 x'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ a) (range ∘ b) φ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n → M x - M x' = μ - 2 * n
  grading₃ : ∀ v v' (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v.1 v'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ c) p φ n → M' v - M' v' = μ - 2 * n
  map : ∃ (u : C(S, Circle)) (Ha Hb Hc : Fin d → ℝ → ℝ) (Db Dc : Fin d → ℤ),
    (∀ k, IsCircleLift u (a k) (Ha k)) ∧ (∀ k, IsCircleLift u (b k) (Hb k)) ∧
    (∀ k, IsCircleLift u (c k) (Hc k)) ∧ (∀ k s, Ha k (s + 2 * π) = Ha k s) ∧
    (∀ k s, Hb k (s + 2 * π) = Hb k s + Db k * (2 * π)) ∧
    (∀ k s, Hc k (s + 2 * π) = Hc k s + Dc k * (2 * π)) ∧
    (∀ k ≠ k₀, Db k = 0) ∧ Db k₀ ≠ 0 ∧ ∀ k ≠ k₀, Dc k = 0

/-- *The degree of the third corner* `v` at the length `L` of its arc at `k₀`: the grading of the
source less the degree of a class of triangles into it. -/
def CornerDegree (a b c : Fin d → Circle → S) (p : S) (k₀ : Fin d)
    (θ : SymmetricProductSpace S d) (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ)
    (v : SymmetricProductSpace S d) (L : ℝ) (g : ℤ) : Prop :=
  ∃ (x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))) (Δa Δb Δc : Fin d → ℝ) (m : ℤ),
    HasArcs a b c p x.1 θ v Δa Δb Δc m ∧ Δc k₀ = L ∧ g = M x - m

variable {a b c e : Fin d → Circle → S} {p : S} {k₀ : Fin d}
  {x x' v v' y θ θ' θ'' : SymmetricProductSpace S d}
  {Δa Δb Δc A C Δa' Δb' Δc' : Fin d → ℝ} {m m' : ℤ}

/-- A corner of a class with arcs lies on the tori. -/
theorem HasArcs.third_mem (h : HasArcs a b c p x θ v Δa Δb Δc m) :
    v ∈ torus (range ∘ a) ∩ torus (range ∘ c) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, A₁, -, C₁, -⟩ := h
  exact ⟨⟨_, fun k => mem_range_self _, A₁.finish⟩, ⟨_, fun k => mem_range_self _, C₁.start⟩⟩

/-- **Every class of discs has arcs.** -/
theorem exists_hasDiscArcs (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') :
    ∃ μ n A B, IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧
      IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n ∧
      HasDiscArcs a b p x x' A B (μ - 2 * n) := by
  obtain ⟨f, sa, ea, sb, eb, -, hmult, hA, hB, hsum⟩ := exists_disc_edges ha hb φ
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  exact ⟨μ, f p, _, _, hμ, (hmult p hpa hpb _).2 rfl, φ, μ, f, sa, ea, sb, eb, hμ,
    fun w h₁ h₂ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂)
      _).2 rfl, hA, hB, hsum, rfl, rfl, rfl⟩

variable {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
  {M' : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ}

/-- The pair at the third corner has no periodic degree. -/
theorem MeridianTriple.loop (h : MeridianTriple a b c p k₀ θ M M')
    (hv : v ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (μ n : ℤ)
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) χ μ)
    (hn : IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n) : μ = 2 * n := by
  have := h.grading₃ ⟨v, hv⟩ ⟨v, hv⟩ χ μ n hμ hn
  linarith

/-- **Two sources of one third corner and length are joined by a class of discs.** -/
theorem MeridianTriple.exists_disc (h : MeridianTriple a b c p k₀ θ M M')
    (hx : x' ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (h₁ : HasArcs a b c p x θ v Δa Δb Δc m) (h₂ : HasArcs a b c p x' θ v Δa' Δb' Δc' m')
    (hk : Δc k₀ = Δc' k₀) :
    Nonempty (WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') := by
  obtain ⟨g, hS, hd⟩ := h.closed
  obtain ⟨_, _, _, _, _, _, _, sc₁, ec₁, -, -, -, -, -, C₁, -, -, -, rfl, -⟩ := id h₁
  obtain ⟨_, _, _, _, _, _, _, sc₂, ec₂, -, -, -, -, -, C₂, -, -, -, rfl, -⟩ := id h₂
  choose N hN using fun k => show ∃ N : ℤ,
      (ec₂ k - sc₂ k) - (ec₁ k - sc₁ k) = N * (2 * π) from by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq h.family₃ C₂.finish C₁.finish k)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq h.family₃ C₂.start C₁.start k)
    exact ⟨i - j, by rw [hi, hj]; push_cast; ring⟩
  have hN0 : N k₀ = 0 := by
    have h' := hN k₀
    simp only [Pi.sub_apply] at hk
    rw [hk, sub_self] at h'
    have := h'.symm
    simp only [mul_eq_zero, Int.cast_eq_zero] at this
    exact this.resolve_right (by simp [Real.pi_ne_zero])
  have h₂' := h₂.exists_spliced hS hd h.family₁ h.family₂ h.family₃ h.crosses₁₂ h.crosses₂₃
    h.crosses₁₃ h.notMem₁ h.notMem₂ h.notMem₃ (h.loop h₁.third_mem)
    (exists_hasDiscArcs_zero h.family₁ h.family₂ h.crosses₁₂ h.notMem₁ h.notMem₂ hx.1 hx.2)
    (h.periodic N hN0)
  have hC : ec₂ - sc₂ + turnLengths (-N) = ec₁ - sc₁ := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, turnLengths, Pi.neg_apply, Int.cast_neg]
    linarith [hN k]
  rw [hC] at h₂'
  obtain ⟨_, _, _, sa, ea, sb, eb, _, _, -, -, -, A₁, B₁, -, -, eA, eB, -, -⟩ := id h₁
  obtain ⟨_, _, _, sa', ea', sb', eb', _, _, -, -, -, A₂, B₂, -, -, eA', eB', -, -⟩ := id h₂'
  set t : Fin d → ℝ := sa + ((ea - sa) - (ea' - sa'))
  set t' : Fin d → ℝ := eb' + ((eb - sb) - (eb' - sb'))
  have ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = x' := by
    refine (congrArg _ (funext fun k => congrArg (a k) ?_)).trans A₂.start
    simp only [t, Pi.add_apply, Pi.sub_apply]
    rw [show sa k + (ea k - sa k - (ea' k - sa' k)) = ea k - (ea' k - sa' k) by ring,
      Circle.exp_sub, Circle.exp_sub, exp_eq_of_mk_eq h.family₁ A₁.finish A₂.finish k,
      div_div_cancel]
  have ht' : SymmetricProductSpace.mk (fun k => b k (Circle.exp (t' k))) = x := by
    refine (congrArg _ (funext fun k => congrArg (b k) ?_)).trans B₁.finish
    simp only [t', Pi.add_apply, Pi.sub_apply]
    rw [show eb' k + (eb k - sb k - (eb' k - sb' k)) = sb' k + (eb k - sb k) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq h.family₂ B₂.start B₁.start k,
      mul_div_cancel]
  refine exists_whitneyClass_of_angles hS hd h.family₁ h.family₂ A₁.start ht
    B₂.finish ht' fun u => ?_
  choose Ha hA using fun k => exists_isCircleLift u (c := a k) (h.family₁.continuous k)
  choose Hb hB using fun k => exists_isCircleLift u (c := b k) (h.family₂.continuous k)
  choose Hc hC' using fun k => exists_isCircleLift u (c := c k) (h.family₃.continuous k)
  have t₁ := h₁.sum_eq_zero h.family₁ h.family₂ h.family₃ A₁.start B₂.start C₁.start u hA hB hC'
  have t₂ := h₂'.sum_eq_zero h.family₁ h.family₂ h.family₃ ht B₂.start C₁.start u hA hB hC'
  rw [eA, eB] at t₁
  rw [eA', eB'] at t₂
  simp only [displacement_curvePath (h.family₁.continuous _) (hA _),
    displacement_curvePath (h.family₂.continuous _) (hB _), ← Finset.sum_div, ← add_div,
    div_eq_zero_iff]
  left
  have k₁ : ∀ k, t k + (ea' k - sa' k) = sa k + (ea k - sa k) := fun k => by
    simp only [t, Pi.add_apply, Pi.sub_apply]; ring
  have k₂ : ∀ k, sb' k + (eb' k - sb' k) = eb' k ∧ t' k = sb' k + (eb k - sb k) := fun k => by
    simp only [t', Pi.add_apply, Pi.sub_apply]; constructor <;> ring
  simp only [Pi.sub_apply, k₁, k₂, Finset.sum_sub_distrib] at t₁ t₂ ⊢
  linarith

/-- **One number.** -/
theorem CornerDegree.unique (h : MeridianTriple a b c p k₀ θ M M') {L : ℝ} {g g' : ℤ}
    (h₁ : CornerDegree a b c p k₀ θ M v L g) (h₂ : CornerDegree a b c p k₀ θ M v L g') :
    g = g' := by
  obtain ⟨x, Δa, Δb, Δc, m, k₁, rfl, rfl⟩ := h₁
  obtain ⟨x', Δa', Δb', Δc', m', k₂, e₂, rfl⟩ := h₂
  obtain ⟨φ⟩ := h.exists_disc x'.2 k₁ k₂ e₂.symm
  obtain ⟨μ, n, A, B, hμ, hn, hφ⟩ :=
    exists_hasDiscArcs h.family₁ h.family₂ h.crosses₁₂ h.notMem₁ h.notMem₂ φ
  obtain ⟨g₀, hS, hd⟩ := h.closed
  have hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, B₁, C₁, -⟩ := id k₁
    exact ⟨⟨_, fun k => mem_range_self _, B₁.start⟩, ⟨_, fun k => mem_range_self _, C₁.finish⟩⟩
  have hπ := h.periodic 0 rfl
  rw [neg_zero, turnLengths_zero] at hπ
  have k₂' := k₂.exists_spliced hS hd h.family₁ h.family₂ h.family₃ h.crosses₁₂ h.crosses₂₃
    h.crosses₁₃ h.notMem₁ h.notMem₂ h.notMem₃ (h.loop k₁.third_mem) hφ hπ
  simp only [zero_add, add_zero] at k₂'
  obtain ⟨u, Ha, Hb, Hc, Db, Dc, hHa, hHb, hHc, ha0, hb0, hc0, hb1, hb2, hc1⟩ := h.map
  have hb := k₁.meridian_eq h.family₁ h.family₂ h.family₃ hHa hHb hHc ha0 hb0 hc0 hb1 hb2 hc1 k₂'
    e₂.symm
  have := k₁.degree_eq_of_meridian h.family₁ h.family₂ h.family₃ h.crosses₁₂ h.crosses₂₃
    h.crosses₁₃ h.notMem₁ h.notMem₂ h.notMem₃ (h.loop k₁.third_mem) x.2.1 x.2.2
    (fun N hN => ⟨_, h.periodic N hN⟩) k₂' hb
  have := h.grading x x' φ μ n hμ hn
  linarith

/-- A class gives the degree of its third corner. -/
theorem CornerDegree.of_hasArcs {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (h : HasArcs a b c p x.1 θ v Δa Δb Δc m) :
    CornerDegree a b c p k₀ θ M v (Δc k₀) (M x - m) :=
  ⟨x, Δa, Δb, Δc, m, h, rfl, rfl⟩

/-- **Along a class of discs** the degree changes as the grading and the length by that of the
arc. -/
theorem CornerDegree.exists_of_disc (h : MeridianTriple a b c p k₀ θ M M') {L : ℝ} {g : ℤ}
    {v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (h₁ : CornerDegree a b c p k₀ θ M v.1 L g) (hφ : HasDiscArcs a c p v.1 v'.1 A C m) :
    CornerDegree a b c p k₀ θ M v'.1 (C k₀ + L) (g - (M' v - M' v')) := by
  obtain ⟨g₀, hS, hd⟩ := h.closed
  obtain ⟨x, Δa, Δb, Δc, m₁, k, rfl, rfl⟩ := h₁
  obtain ⟨φ, μ, f, sa, ea, sc, ec, -, -, A₁, C₁, hsum, rfl, rfl, -⟩ := id hφ
  obtain ⟨_, _, _, sa₁, ea₁, sb₁, eb₁, sc₁, ec₁, -, -, -, A₂, B₂, C₂, -, rfl, rfl, rfl, -⟩ := id k
  have hea : SymmetricProductSpace.mk
      (fun i => a i (Circle.exp ((sa₁ + ((ea₁ - sa₁) + (ea - sa))) i))) = v'.1 := by
    refine (congrArg _ (funext fun i => congrArg (a i) ?_)).trans A₁.finish
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show sa₁ i + (ea₁ i - sa₁ i + (ea i - sa i)) = ea₁ i + (ea i - sa i) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq h.family₁ A₂.finish A₁.start i,
      mul_div_cancel]
  have hec : SymmetricProductSpace.mk
      (fun i => c i (Circle.exp ((sc + ((ec - sc) + (ec₁ - sc₁))) i))) = θ := by
    refine (congrArg _ (funext fun i => congrArg (c i) ?_)).trans C₂.finish
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show sc i + (ec i - sc i + (ec₁ i - sc₁ i)) = ec i + (ec₁ i - sc₁ i) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq h.family₃ C₁.finish C₂.start i,
      mul_div_cancel]
  obtain ⟨m', hm'⟩ := exists_hasArcs (p := p) h.family₁ h.family₂ h.family₃ h.crosses₁₂
    h.crosses₂₃ h.crosses₁₃ hS hd A₂.start hea B₂.start B₂.finish C₁.start hec
    fun G Ha Hb Hc hA hB hC => by
      have t₁ := k.sum_eq_zero h.family₁ h.family₂ h.family₃ A₂.start B₂.start C₂.start G hA hB hC
      have t₂ := hsum G Ha Hc hA hC
      have hshift : ∀ {q : Circle → S} {H : ℝ → ℝ}, IsCircleLift G q H →
          ∀ {e₁ s₂ e₂ : ℝ}, Circle.exp e₁ = Circle.exp s₂ →
          H (e₁ + (e₂ - s₂)) = H e₁ + (H e₂ - H s₂) := by
        intro q H hH e₁ s₂ e₂ he
        obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 he
        obtain ⟨D, hD⟩ := hH.exists_degree
        rw [show e₁ + (e₂ - s₂) = e₂ + (l : ℝ) * (2 * π) by linarith, hl,
          IsCircleLift.add_int_mul hD, IsCircleLift.add_int_mul hD]
        ring
      have k₁ : ∀ i, Ha i (sa₁ i + (ea₁ i - sa₁ i + (ea i - sa i))) =
          Ha i (ea₁ i) + (Ha i (ea i) - Ha i (sa i)) := fun i => by
        rw [show sa₁ i + (ea₁ i - sa₁ i + (ea i - sa i)) = ea₁ i + (ea i - sa i) by ring,
          hshift (hA i) (exp_eq_of_mk_eq h.family₁ A₂.finish A₁.start i)]
      have k₂ : ∀ i, Hc i (sc i + (ec i - sc i + (ec₁ i - sc₁ i))) =
          Hc i (ec i) + (Hc i (ec₁ i) - Hc i (sc₁ i)) := fun i => by
        rw [show sc i + (ec i - sc i + (ec₁ i - sc₁ i)) = ec i + (ec₁ i - sc₁ i) by ring,
          hshift (hC i) (exp_eq_of_mk_eq h.family₃ C₁.finish C₂.start i)]
      simp only [Pi.add_apply, Pi.sub_apply, k₁, k₂, add_sub_cancel, Finset.sum_sub_distrib,
        Finset.sum_add_distrib] at t₁ t₂ ⊢
      linarith
  simp only [add_sub_cancel_left] at hm'
  have hπ := h.periodic 0 rfl
  rw [neg_zero, turnLengths_zero] at hπ
  have := k.spliced h.family₁ h.family₂ h.family₃ h.crosses₁₂ h.crosses₂₃ h.crosses₁₃ h.notMem₁
    h.notMem₂ h.notMem₃ (g := M' v) (g' := M' v') (h.grading₃ v v') hm'
    (exists_hasDiscArcs_zero h.family₁ h.family₂ h.crosses₁₂ h.notMem₁ h.notMem₂ x.2.1 x.2.2)
    hπ fun i => by simp
  exact ⟨x, _, _, _, m', hm', rfl, by linarith⟩

/-- **Across a product of corners**: the degree at the last corner, a class from `y` and the
product give that of `y`. -/
theorem CornerDegree.exists_of_product {Me : ↥(torus (range ∘ a) ∩ torus (range ∘ e)) → ℤ}
    (h : MeridianTriple a b c p k₀ θ M M') (he : MeridianTriple a b e p k₀ θ'' M Me)
    (hce : Crosses c e) {L : ℝ} {g m₂ m₃ : ℤ} {Δa₂ Δb₂ Δc₂ Δa₃ Δb₃ Δc₃ : Fin d → ℝ}
    (h₄ : CornerDegree a b e p k₀ θ'' M v L g)
    (h₂ : HasArcs a c e p y θ' v Δa₂ Δb₂ Δc₂ m₂) (h₃ : HasArcs b c e p θ θ' θ'' Δa₃ Δb₃ Δc₃ m₃)
    (hk : L = Δc₂ k₀ - Δc₃ k₀) :
    CornerDegree a b c p k₀ θ M y (Δb₃ k₀ - Δb₂ k₀) (g + m₂ - m₃) := by
  obtain ⟨g₀, hS, hd⟩ := h.closed
  obtain ⟨x, Δa₄, Δb₄, Δc₄, m₄, k, rfl, rfl⟩ := h₄
  obtain ⟨Δa₁, Δb₁, m₁, k₁, hm⟩ := HasArcs.exists_subtract hS hd h.family₁ h.family₂
    h.family₃ h.crosses₁₂ h.crosses₂₃ h.crosses₁₃ h.notMem₁ h.notMem₂ h.notMem₃ he.family₃
    he.crosses₂₃ hce he.crosses₁₃ he.notMem₃ (he.loop k.third_mem) x.2.1 x.2.2 he.periodic h₂ h₃ k
    hk
  exact ⟨x, _, _, _, m₁, k₁, rfl, by linarith⟩

/-- **Into a product of corners**: the degree at `y`, a class from `y` and the product give that
of the last corner. -/
theorem CornerDegree.exists_of_corner {Me : ↥(torus (range ∘ a) ∩ torus (range ∘ e)) → ℤ}
    (h : MeridianTriple a b c p k₀ θ M M') (he : MeridianTriple a b e p k₀ θ'' M Me)
    (hce : Crosses c e) {L : ℝ} {g m₂ m₃ : ℤ} {Δa₂ Δb₂ Δc₂ Δa₃ Δb₃ Δc₃ : Fin d → ℝ}
    (h₁ : CornerDegree a b c p k₀ θ M y L g)
    (h₂ : HasArcs a c e p y θ' v Δa₂ Δb₂ Δc₂ m₂) (h₃ : HasArcs b c e p θ θ' θ'' Δa₃ Δb₃ Δc₃ m₃)
    (hk : L = Δb₃ k₀ - Δb₂ k₀) :
    CornerDegree a b e p k₀ θ'' M v (Δc₂ k₀ - Δc₃ k₀) (g - m₂ + m₃) := by
  obtain ⟨g₀, hS, hd⟩ := h.closed
  obtain ⟨x, Δa₁, Δb₁, Δc₁, m₁, k, rfl, rfl⟩ := h₁
  obtain ⟨Δa₄, Δb₄, m₄, k₄, hm⟩ := HasArcs.exists_add hS hd h.family₁ h.family₂
    h.family₃ h.crosses₁₂ h.crosses₂₃ h.crosses₁₃ h.notMem₁ h.notMem₂ h.notMem₃ he.family₃
    he.crosses₂₃ hce he.crosses₁₃ he.notMem₃ (h.loop k.third_mem) (he.loop h₂.third_mem) x.2.1
    x.2.2 h.periodic k h₂ h₃ hk
  exact ⟨x, _, _, _, m₄, k₄, rfl, by linarith⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
