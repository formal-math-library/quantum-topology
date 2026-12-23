/-
Periodic domains of a triple of circles of which two families are parallel except for one pair.
-/
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Degrees.Proofs.IntegralSpan
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.ParallelSystems

/-!
# Periodic domains of a handle triple

Let the families `a` and `c` of a pointed triple be independent, let the circle `b i₀` be homologous
to a combination of them, and let the other circles of `b` be homologous, up to sign, to circles of
`c`.  If the pair `(a, b)` has a periodic domain that is not zero, then all its periodic domains are
multiples of one of them, by their jump across `b i₀`; and the part in `c` of the boundary of a
triply periodic domain is undone by the circles of `b` other than `b i₀`.  So it is for a two-handle
along a null-homologous knot of a rational homology sphere.

## Main results

* `FurtherProofs.OpenBook.HasLoopIndex`: the index of the loops at a generator.
* `FurtherProofs.OpenBook.IsHandleTriple`: the condition on the triple.
* `FurtherProofs.OpenBook.IsHandleTriple.exists_generator`: the generating periodic domain.
* `FurtherProofs.OpenBook.IsHandleTriple.exists_isNullCombination`: the part in the last family.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerTheory.AbsoluteGrading FloerTheory.TorsionNonvanishing

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {i₀ : Fin d}

/-- The functionals of the circles of a family on the classes of maps of the surface to the
circle. -/
def windings (g : Fin d → Circle → S) (hg : ∀ k, Continuous (g k)) (k : Fin d) : H1 S →ₗ[ℤ] ℤ :=
  degree ⟨g k, hg k⟩

omit [RiemannSurface S] in
/-- A thin graph in a band is homotopic to the core. -/
theorem degree_graphCircle {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {h : ℝ → ℝ} (hh : Continuous h)
    (hper : Periodic h (2 * π)) {γ γ' : C(Circle, S)} (h0 : ⇑γ = Surgery.graphCircle G 0)
    (h1 : ⇑γ' = Surgery.graphCircle G h) : degree γ = degree γ' := by
  have hc := FloerTheory.TorsionNonvanishing.WindFrame.continuous_graphCircle_mul hG hh hper
  refine LinearMap.ext fun a => ?_
  obtain ⟨u, rfl⟩ := cls_surjective a
  rw [degree_cls, degree_cls]
  exact Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p => u (Surgery.graphCircle G (fun s => p.1 * h s) p.2)
    continuous_toFun := u.continuous.comp
      (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun v => by simp [h0, Surgery.graphCircle]
    map_one_left := fun v => by simp [h1, Surgery.graphCircle] }⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A null combination is a relation of the functionals. -/
theorem isNullCombination_iff (ha : ∀ k, Continuous (a k)) (hb : ∀ k, Continuous (b k))
    (x y : Fin d → ℤ) : IsNullCombination ha hb x y ↔
      ∑ k, x k • windings a ha k + ∑ k, y k • windings b hb k = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun u => ?_
    obtain ⟨u, rfl⟩ := cls_surjective u
    have := h u
    rwa [← circleSum_cls, ← circleSum_cls] at this
  · intro h u
    rw [← circleSum_cls, ← circleSum_cls]
    exact LinearMap.congr_fun h (cls u)

/-- The classes of discs of the families `a` and `b` from `x` to itself have index `2 n + w j`, for
their multiplicity `n` at `z` and their jump `j` across the circle `b i₀`. -/
def HasLoopIndex [Nonempty S] (a b : Fin d → Circle → S) (z : S) (i₀ : Fin d) (w : ℤ)
    (x : SymmetricProductSpace S d) : Prop :=
  ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ : ℤ) (f : S → ℤ)
    (θ : ℝ) (j : ℤ), IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      IsDomain (range ∘ a) (range ∘ b) γ f → b i₀ (Circle.exp θ) ∉ circleSet a →
        HasJump f (b i₀) θ j → μ = 2 * f z + w * j

/-- In the pointed triple `(a, b, c, z)` the circles of `a` and `c` are independent, the circle
`b i₀` is homologous to a combination of them, and the other circles of `b` are homologous, up to
sign, to different circles of `c`. -/
structure IsHandleTriple (a b c : Fin d → Circle → S) (z : S) (i₀ : Fin d) : Prop where
  /-- The triple is pointed. -/
  isPointed : IsPointedTriple a b c z
  /-- The first and the last family present a rational homology sphere. -/
  det_ne_zero : (Matrix.of fun i j => algebraicIntersection (a i) (c j)).det ≠ 0
  /-- The exceptional circle is a combination of the first and the last family. -/
  exists_sum : ∃ u w : Fin d → ℤ, ∑ k, u k • windings a isPointed.2.1.isCurveFamily.continuous k +
    ∑ k, w k • windings c isPointed.2.2.2.1.isCurveFamily.continuous k =
      windings b isPointed.2.2.1.isCurveFamily.continuous i₀
  /-- The last two families are parallel but for one pair. -/
  areParallelExcept : AreParallelExcept (windings b isPointed.2.2.1.isCurveFamily.continuous)
    (windings c isPointed.2.2.2.1.isCurveFamily.continuous) i₀

/-- **Homology spheres.**  The exceptional circle is a combination of the other two families, if
these have a unimodular intersection matrix. -/
theorem isHandleTriple_of_isUnit_det (h : IsPointedTriple a b c z)
    (hdet : IsUnit (Matrix.of fun i j => algebraicIntersection (a i) (c j)).det)
    (hbc : AreParallelExcept (windings b h.2.2.1.isCurveFamily.continuous)
      (windings c h.2.2.2.1.isCurveFamily.continuous) i₀) : IsHandleTriple a b c z i₀ := by
  have := h.1.compactSpace
  exact ⟨h, hdet.ne_zero, FloerTheory.InvolutiveCobordism.exists_circleSum_add_eq h.1 h.2.1 h.2.2.2.1
    h.2.2.2.2.2.1 hdet _, hbc⟩

namespace IsHandleTriple

variable (h : IsHandleTriple a b c z i₀)
include h

/-- The circles of the first and the last family are independent. -/
theorem eq_zero_of_sum {p q : Fin d → ℤ}
    (hpq : ∑ k, p k • windings a h.isPointed.2.1.isCurveFamily.continuous k +
      ∑ k, q k • windings c h.isPointed.2.2.2.1.isCurveFamily.continuous k = 0) :
    p = 0 ∧ q = 0 := by
  have := h.isPointed.1.compactSpace
  have hsum : ∑ x, (Sum.elim (fun i => (p i : ℚ)) fun i => (q i : ℚ)) x •
      Sum.elim (fun i => circleClass ℚ (circleMap (h.isPointed.2.1.1 i)))
        (fun i => circleClass ℚ (circleMap (h.isPointed.2.2.2.1.1 i))) x = 0 := by
    refine LinearMap.ext fun u => ?_
    have h := LinearMap.congr_fun hpq u
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
      sum_smul_circleClass_apply, LinearMap.zero_apply]
    exact_mod_cast h
  have h0 := Fintype.linearIndependent_iff.1
    (FloerTheory.NegativeDefinite.linearIndependent_circleClass_sum h.isPointed.2.1
      h.isPointed.2.2.2.1 h.isPointed.2.2.2.2.2.1 h.det_ne_zero) _ hsum
  exact ⟨funext fun i => Int.cast_eq_zero.1 (h0 (Sum.inl i)),
    funext fun i => Int.cast_eq_zero.1 (h0 (Sum.inr i))⟩

/-- The outer pair of a handle triple has no periodic domains. -/
theorem eq_zero_of_isPeriodicDomain {P : S → ℤ}
    (hP : IsPeriodicDomain univ (circleSet a) (circleSet c) {z} P) {p : S}
    (hp : p ∉ circleSet a ∪ circleSet c) : P p = 0 := by
  obtain ⟨hS, ha, -, hc, -, hac, -⟩ := id h.isPointed
  have := hS.compactSpace
  obtain ⟨x, y, hxy, -, -, h0⟩ := exists_null_jumps hS ha hc hac hP
  obtain ⟨hx, hy⟩ := h.eq_zero_of_sum ((isNullCombination_iff _ _ x y).1 hxy)
  exact h0 (congrFun hx) (congrFun hy) p hp

/-- **The circles of the second family** are combinations of the other two. -/
theorem exists_sum_eq (N : Fin d → ℤ) : ∃ u w : Fin d → ℤ,
    ∑ k, u k • windings a h.isPointed.2.1.isCurveFamily.continuous k +
      ∑ k, w k • windings c h.isPointed.2.2.2.1.isCurveFamily.continuous k =
        ∑ k, N k • windings b h.isPointed.2.2.1.isCurveFamily.continuous k := by
  classical
  obtain ⟨σ, ε, -, hB⟩ := h.areParallelExcept.exists_sign
  obtain ⟨u, w, huw⟩ := h.exists_sum
  have h1 := hB (N - Pi.single i₀ (N i₀)) (by simp)
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  refine ⟨N i₀ • u, N i₀ • w + fun j => (N (σ.symm j) -
    if σ.symm j = i₀ then N i₀ else 0) * ε (σ.symm j), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum] at h1 ⊢
  rw [sub_eq_iff_eq_add.1 h1, ← huw, smul_add]
  abel

variable {P : S → ℤ}
  (hP : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} P)
  (hne : ∃ p ∉ circleSet a ∪ circleSet b, P p ≠ 0)
include hP hne

/-- A relation between the first two families with coefficient one at the exceptional circle. -/
theorem exists_relation : ∃ p q : Fin d → ℤ,
    ∑ k, p k • windings a h.isPointed.2.1.isCurveFamily.continuous k +
      ∑ k, q k • windings b h.isPointed.2.2.1.isCurveFamily.continuous k = 0 ∧ q i₀ = 1 := by
  obtain ⟨hS, ha, hb, hc, hab, hac, -⟩ := id h.isPointed
  have := hS.compactSpace
  obtain ⟨x, y, hxy, -, -, h0⟩ := exists_null_jumps hS ha hb hab hP
  refine h.areParallelExcept.exists_relation (fun p q => h.eq_zero_of_sum) h.exists_sum
    ((isNullCombination_iff _ _ x y).1 hxy) fun hxy0 => ?_
  obtain ⟨p, hp, hp0⟩ := hne
  exact hp0 (h0 (congrFun hxy0.1) (congrFun hxy0.2) p hp)

/-- **The generating periodic domain of the first two families**: every periodic domain is the
multiple of it by the jump across the exceptional circle. -/
theorem exists_generator : ∃ E : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} E ∧
    ∀ R, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} R → ∀ (θ : ℝ) (j : ℤ),
      b i₀ (Circle.exp θ) ∉ circleSet a → HasJump R (b i₀) θ j →
        ∀ p ∉ circleSet a ∪ circleSet b, R p = j * E p := by
  obtain ⟨hS, ha, hb, hc, hab, hac, -⟩ := id h.isPointed
  have := hS.compactSpace
  obtain ⟨p₁, q₁, h₁, h₁'⟩ := h.exists_relation hP hne
  obtain ⟨E, hE, -, hEb⟩ := exists_periodic_of_null hS ha hb ((isNullCombination_iff _ _ _ _).2 h₁)
  refine ⟨E, hE, fun R hR θ j hθ hj p hp => ?_⟩
  have hD : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} fun y => R y - j * E y :=
    ⟨fun x hx y hy => by simp only [hR.1 x hx y hy, hE.1 x hx y hy],
      fun y hy => by simp only [hR.2.1 y hy, hE.2.1 y hy, mul_zero, sub_zero],
      fun p hp c hc q hq => by
        have h1 := hR.2.2 p hp c hc q hq
        have h2 := hE.2.2 p hp c hc q hq
        simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ j, ← Finset.mul_sum, h1, h2,
          mul_zero, sub_zero]⟩
  obtain ⟨x, y, hxy, -, hy, h0⟩ := exists_null_jumps hS ha hb hab hD
  have hy0 : y i₀ = 0 := by
    refine (hy i₀ θ hθ).unique ?_
    have h1 := hEb i₀ θ hθ
    rw [h₁'] at h1
    filter_upwards [hj, h1] with ε h2 h3
    linear_combination h2 - j * h3
  obtain ⟨hx', hy'⟩ := h.areParallelExcept.eq_zero_of_relation (fun p q => h.eq_zero_of_sum)
    ((isNullCombination_iff _ _ x y).1 hxy) hy0
  exact sub_eq_zero.1 (h0 (congrFun hx') (congrFun hy') p hp)

/-- **The part in the last family of the boundary of a triply periodic domain** is undone by the
circles of the second family other than the exceptional one. -/
theorem exists_isNullCombination {R : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hR : HasPeriodicBoundary a b c z R ja jb jc) : ∃ n : Fin d → ℤ, n i₀ = 0 ∧
      IsNullCombination h.isPointed.2.2.1.isCurveFamily.continuous
        h.isPointed.2.2.2.1.isCurveFamily.continuous n jc := by
  obtain ⟨p₁, q₁, h₁, h₁'⟩ := h.exists_relation hP hne
  obtain ⟨n, hn, hn'⟩ := h.areParallelExcept.exists_combination (fun p q => h.eq_zero_of_sum) h₁ h₁'
    (sum_smul_degree_eq_zero h.isPointed hR)
  exact ⟨n, hn, (isNullCombination_iff _ _ _ _).2 hn'⟩

end IsHandleTriple

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
