/-
The triangle of a dual pair of systems of circles.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.DualArcs
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle.Basic
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.FreeSides
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex
import Canon.HeegaardFloer.AbsoluteGrading

/-!
# The triangle of a dual pair of systems

Let `b` and `c` be dual systems of `d` circles and let `a` meet both with non-singular matrices
of intersection numbers.  The triple is subordinate to a link of `d` components, the dual systems
meet in one point `θ`, any points of `T_a ∩ T_b` and `T_a ∩ T_c` are joined to `θ` by a class of
triangles, and the class has a shift: the periodic domains are one for each circle of `a`, with
non-singular matrix of intersection numbers.

## Main results

* `FloerTheory.GradingAgreement.IsDualPair.exists_periodic_matrix`: the domains of the circles of
  `a` and their matrix.
* `FloerTheory.GradingAgreement.IsDualPair.exists_periodic`: the case of non-singular matrices.
* `FloerTheory.GradingAgreement.exists_chernSquare_of_mulVec`: the square from a solution.
* `FloerTheory.GradingAgreement.exists_chernSquare_of_det_ne_zero`: the square of a class.
* `FloerTheory.GradingAgreement.exists_dual_triangle`: the triangle and its shift.
-/

noncomputable section

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.CurveBalance Manifold3
open scoped Manifold ContDiff Topology Matrix Real

namespace FloerTheory.GradingAgreement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b c : Fin d → Circle → S}
  {z : S}

/-- **Intersection numbers of dual systems** are units on the diagonal and zero off it. -/
theorem IsDualPair.exists_signs [RiemannSurface S] (h : IsDualPair b c) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) : ∃ ε : Fin d → ℤ, (∀ i, ε i * ε i = 1) ∧
      ∀ i j, algebraicIntersection (b i) (c j) = if i = j then ε i else 0 := by
  refine ⟨fun i => algebraicIntersection (b i) (c i), fun i => ?_, fun i j => ?_⟩
  · obtain ⟨p, hp⟩ := h.meet_once i
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ : p ∈ range (b i) ∩ range (c i) := hp ▸ rfl
    have hset : {q : Circle × Circle | b i q.1 = c i q.2} = {(s, t)} :=
      eq_singleton_iff_unique_mem.2 ⟨hs.trans ht.symm, fun q hq => by
        have hm : b i q.1 ∈ ({p} : Set S) := hp ▸ ⟨mem_range_self _, ⟨q.2, (Eq.symm hq)⟩⟩
        exact Prod.ext (hb.injective i (Eq.trans hm hs.symm))
          (hc.injective i (Eq.trans (Eq.trans (Eq.symm hq) hm) ht.symm))⟩
    have hx := h.transverse i i s t (hs.trans ht.symm)
    simp only [algebraicIntersection, hset, finsum_mem_singleton]
    simp only [crossingSign] at hx ⊢
    generalize SignType.sign ((starRingEnd ℂ) (velocity (b i) s) * velocity (c i) t).im = σ at hx ⊢
    cases σ <;> simp at hx ⊢
  · split_ifs with hij
    · rw [hij]
    · rw [algebraicIntersection, show {q : Circle × Circle | b i q.1 = c j q.2} = ∅ from
        eq_empty_of_forall_notMem fun q hq => disjoint_left.1 (h.disjoint i j hij)
          (mem_range_self q.1) ⟨q.2, Eq.symm hq⟩, finsum_mem_empty]

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- **The dual systems meet in one point of their tori.** -/
theorem IsDualPair.exists_point (h : IsDualPair b c) :
    ∃ θ, θ ∈ torus (range ∘ b) ∩ torus (range ∘ c) ∧
      ∀ θ' ∈ torus (range ∘ b) ∩ torus (range ∘ c), θ' = θ := by
  choose p hp using h.meet_once
  have hmem : ∀ i, p i ∈ range (b i) ∩ range (c i) := fun i => (hp i).symm ▸ rfl
  refine ⟨SymmetricProductSpace.mk p,
    ⟨⟨p, fun i => (hmem i).1, rfl⟩, ⟨p, fun i => (hmem i).2, rfl⟩⟩, ?_⟩
  rintro θ' ⟨⟨q, hq, rfl⟩, ⟨q', hq', he⟩⟩
  obtain ⟨e, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he.symm
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  have hk : e k = k := by_contra fun hne =>
    disjoint_left.1 (h.disjoint _ _ hne) (hq (e k)) (hq' k)
  have : q k ∈ range (b k) ∩ range (c k) := ⟨hq k, by simpa [hk] using hq' k⟩
  rwa [hp k] at this

variable [Nonempty S] {x θ y : SymmetricProductSpace S d}

/-- **Periodic domains from relations.**  A combination of the circles along which no map to the
circle turns bounds a triply periodic domain, when the three corners are given. -/
theorem exists_hasPeriodicBoundary_of_relation (hd : 2 ≤ d) (hT : IsPointedTriple a b c z)
    (h : IsDualPair b c) (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c)) {ja jb jc : Fin d → ℤ}
    (h0 : ∀ u : C(S, Circle),
      ∑ k, ja k * Circle.degree (u.comp ⟨a k, hT.2.1.isCurveFamily.continuous k⟩) +
        ∑ k, jb k * Circle.degree (u.comp ⟨b k, hT.2.2.1.isCurveFamily.continuous k⟩) +
          ∑ k, jc k * Circle.degree (u.comp ⟨c k, hT.2.2.2.1.isCurveFamily.continuous k⟩) = 0) :
    ∃ P, HasPeriodicBoundary a b c z P ja jb jc := by
  have := hT.1.compactSpace
  have := hT.1.pathConnectedSpace
  obtain ⟨hS, ha, hb, hc, -, -, -, -⟩ := id hT
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  have fc := hc.isCurveFamily
  obtain ⟨sa, ea, sb, eb, sc, ec, e₁, e₂, e₃, e₄, e₅, e₆, hsum⟩ := exists_angles_triple
    fa.continuous fb.continuous fc.continuous (h.exists_degree_eq_sum hS hb hc) hx hθ hy
  obtain ⟨ψ, f, hf, -, hfa, hfc, hfb⟩ := exists_triangleClass_of_arcs hS (Or.inl hd) fa fb fc
    e₁ e₂ e₃ e₄ e₅ e₆ hsum
  have hshift : ∀ {e : Fin d → Circle → S} {ϑ : Fin d → ℝ} (K : Fin d → ℤ),
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k + K k * (2 * π)))) =
        SymmetricProductSpace.mk (fun k => e k (Circle.exp (ϑ k))) := fun K =>
    congrArg _ (funext fun k => congrArg _ (Circle.exp_eq_exp.2 ⟨K k, rfl⟩))
  obtain ⟨ψ', f', hf', -, hfa', hfc', hfb'⟩ := exists_triangleClass_of_arcs hS (Or.inl hd) fa fb fc
    (ea := fun k => ea k + ja k * (2 * π)) (eb := fun k => eb k + jb k * (2 * π))
    (ec := fun k => ec k + jc k * (2 * π))
    e₁ ((hshift ja).trans e₂) e₃ ((hshift jc).trans e₄) e₅ ((hshift jb).trans e₆)
    fun u Ha Hb Hc la lb lc => by
      rw [sum_lift_add_turns fa.continuous la, sum_lift_add_turns fb.continuous lb,
        sum_lift_add_turns fc.continuous lc]
      have h1 := hsum u Ha Hb Hc la lb lc
      have h2 := congrArg (fun m : ℤ => (m : ℝ) * (2 * π)) (h0 u)
      push_cast at h2 ⊢
      linear_combination h1 + h2
  refine ⟨fun p => f' p - f p - (f' z - f z), fun p hp q hq => ?_, sub_self _, ?_⟩
  · show f' q - f q - _ = f' p - f p - _
    rw [hf p hp q hq, hf' p hp q hq]
  have key : ∀ {g : Fin d → Circle → S} {C : Set S} {p q p' q' : SymmetricProductSpace S d}
      {s t : Fin d → ℝ} {j : Fin d → ℤ}, Pairwise (Function.onFun Disjoint (range ∘ g)) →
      HasEdgeEnds f g C p q s t → HasEdgeEnds f' g C p' q' s (fun k => t k + j k * (2 * π)) →
      ∀ i, HasCircleJump (fun w => f' w - f w - (f' z - f z)) (otherCircles g C i) (g i) (j i) := by
    intro g C p q p' q' s t j hg he he' i u hu
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
    have hC := (notMem_otherCircles_iff hg).1 hu
    have h1 := ((he'.jump i φ hC).sub (he.jump i φ hC)).sub
      (hasJump_const (c := g i) (θ := φ) (f' z - f z))
    rw [← crossCount_add φ (s i) (t i), DomainDetermines.crossCount_add_int_mul,
      add_sub_cancel_left, sub_zero] at h1
    filter_upwards [h1] with r hr
    simpa [sidePoint, sub_eq_add_neg] using hr
  exact ⟨key ha.2.1 hfa hfa', key hb.2.1 hfb hfb', key hc.2.1 hfc hfc'⟩

omit [Nonempty S] in
/-- **The domains of the circles of the first family and their matrix.**  When each circle of `a`
is the `a`-part of the boundary of a periodic domain, these domains span all, their intersection
numbers form minus the product of the matrices of `a` against `c` and against `b` with the signs of
the pairs between, and a combination annihilated by the matrix of `a` against `b` has no boundary
on `c`. -/
theorem IsDualPair.exists_periodic_matrix (h : IsDualPair b c) (hT : IsPointedTriple a b c z)
    (hex : ∀ k, ∃ P jb jc, HasPeriodicBoundary a b c z P (Pi.single k 1) jb jc) :
    ∃ (ε : Fin d → ℤ) (P : Fin d → S → ℤ) (M : Matrix (Fin d) (Fin d) ℤ),
      (∀ i, ε i * ε i = 1) ∧ (∀ k, IsTriplyPeriodicDomain a b c z (P k)) ∧
      (∀ R, IsTriplyPeriodicDomain a b c z R →
        ∃ r : Fin d → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ k, r k * P k p) ∧
      (∀ k l, HasIntersectionPairing a b c z (P k) (P l) (M k l)) ∧
      M = -(intersectionMatrix a c * Matrix.diagonal ε * (intersectionMatrix a b)ᵀ) ∧
      ∀ r : Fin d → ℤ, (intersectionMatrix a b)ᵀ *ᵥ r = 0 →
        ∃ jb, HasPeriodicBoundary a b c z (fun p => ∑ k, r k * P k p) r jb 0 := by
  classical
  have := hT.1.compactSpace
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, htri⟩ := id hT
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  have fc := hc.isCurveFamily
  obtain ⟨ε, hε, hI⟩ := h.exists_signs fb fc
  -- the boundary against the circles of `b` and of `c`
  have hx' : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g' g :=
    fun h i j s t e h0 => h j i t s e.symm (by
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap]
      simp [crossingSign, h0])
  have hbal : ∀ {P : S → ℤ} {ja jb jc : Fin d → ℤ}, HasPeriodicBoundary a b c z P ja jb jc →
      ∀ i, jb i = -ε i * ∑ k, ja k * algebraicIntersection (a k) (c i) ∧
        jc i = ε i * ∑ k, ja k * algebraicIntersection (a k) (b i) := by
    intro P ja jb jc hP i
    obtain ⟨hcon, -, hA, hB, hC⟩ := hP
    have e₁ : offTriple b a c = offTriple a b c := by
      simp only [offTriple, union_comm (circleSet b) (circleSet a)]
    have e₂ : offTriple c a b = offTriple a b c := by
      simp only [offTriple, union_comm (circleSet c), union_assoc]
    have r₁ := boundary_balance fb fa fc (hx' hab) hbc.crosses
      (by rw [inter_comm (circleSet b)]; exact htri) (e₁ ▸ hcon) hA
      (fun j => by rw [union_comm (circleSet b)]; exact hC j) i
    have r₂ := boundary_balance fc fa fb (hx' hac) (hx' hbc)
      (by rw [inter_assoc, inter_comm]; exact htri) (e₂ ▸ hcon)
      (fun j => by rw [union_comm (circleSet c)]; exact hA j)
      (fun j => by rw [union_comm (circleSet c)]; exact hB j) i
    simp only [algebraicIntersection_swap (a _) (b _), algebraicIntersection_swap (a _) (c _),
      algebraicIntersection_swap (b _) (c _), hI, mul_neg, mul_ite, mul_zero,
      Finset.sum_neg_distrib, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at r₁ r₂
    exact ⟨by linear_combination (-ε i) * r₂ - jb i * hε i,
      by linear_combination ε i * r₁ - jc i * hε i⟩
  choose P jb jc hP using hex
  refine ⟨ε, P, Matrix.of fun k l => ∑ i, ∑ j, jb k i * jc l j * algebraicIntersection (b i) (c j),
    hε, fun k => ⟨_, _, _, hP k⟩, fun R ⟨ka, kb, kc, hR⟩ => ⟨ka, fun p hp => ?_⟩,
    fun k l => ⟨_, _, _, _, _, _, hP k, hP l, rfl⟩, ?_, fun r hr => ?_⟩
  · have hd := hR.combination 1 (-1) (HasPeriodicBoundary.sum ka hP)
    have e₀ : ((1 : ℤ) • ka + (-1 : ℤ) • fun j => ∑ i, ka i * (Pi.single i 1 : Fin d → ℤ) j) = 0 :=
      funext fun j => by simp [Pi.single_apply]
    rw [e₀] at hd
    have hb' : ((1 : ℤ) • kb + (-1 : ℤ) • fun j => ∑ i, ka i * jb i j) = 0 :=
      funext fun i => by simpa using (hbal hd i).1
    have hc' : ((1 : ℤ) • kc + (-1 : ℤ) • fun j => ∑ i, ka i * jc i j) = 0 :=
      funext fun i => by simpa using (hbal hd i).2
    rw [hb', hc'] at hd
    have := hT.eq_zero_of_boundary_zero hd p hp
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul] at this
    linarith
  · ext k l
    rw [Matrix.neg_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hI, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      (hbal (hP k) i).1, (hbal (hP l) i).2, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq']
    linear_combination (-(algebraicIntersection (a k) (c i)) * algebraicIntersection (a l) (b i) *
      ε i) * hε i
  · have hsum := HasPeriodicBoundary.sum r hP
    rw [show (fun j => ∑ i, r i * (Pi.single i 1 : Fin d → ℤ) j) = r from
      funext fun j => by simp [Pi.single_apply]] at hsum
    have hc' : (fun j => ∑ i, r i * jc i j) = 0 := funext fun i => by
      rw [(hbal hsum i).2, show ∑ k, r k * algebraicIntersection (a k) (b i) =
        ((intersectionMatrix a b)ᵀ *ᵥ r) i by
          simp [Matrix.mulVec, dotProduct, intersectionMatrix, mul_comm], hr]
      simp
    exact ⟨_, hc' ▸ hsum⟩

/-- **The domains of the circles of the first family.**  Each circle of `a` is the `a`-part of the
boundary of a periodic domain, these domains span all, and their intersection numbers form a
non-singular matrix when the matrices of `a` against `b` and against `c` are non-singular. -/
theorem IsDualPair.exists_periodic (hd : 2 ≤ d) (h : IsDualPair b c) (hT : IsPointedTriple a b c z)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (hab₀ : (intersectionMatrix a b).det ≠ 0) (hac₀ : (intersectionMatrix a c).det ≠ 0) :
    ∃ (P : Fin d → S → ℤ) (M : Matrix (Fin d) (Fin d) ℤ),
      (∀ k, IsTriplyPeriodicDomain a b c z (P k)) ∧
      (∀ R, IsTriplyPeriodicDomain a b c z R →
        ∃ r : Fin d → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ k, r k * P k p) ∧
      (∀ k l, HasIntersectionPairing a b c z (P k) (P l) (M k l)) ∧ M.det ≠ 0 := by
  classical
  have := hT.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -, -, -, -⟩ := id hT
  obtain ⟨ε, P, M, hε, hP, hspan, hM, rfl, -⟩ := h.exists_periodic_matrix hT fun k => by
    obtain ⟨n, m, hnm⟩ := h.exists_degree_eq_sum hS hb hc ⟨a k, ha.isCurveFamily.continuous k⟩
    obtain ⟨P, hP⟩ := exists_hasPeriodicBoundary_of_relation hd hT h hx hθ hy
      (ja := Pi.single k 1) (jb := -n) (jc := -m) fun u => by
        simp [Pi.single_apply, ite_mul, Finset.sum_neg_distrib, hnm u]
    exact ⟨P, _, _, hP⟩
  refine ⟨P, _, hP, hspan, hM, ?_⟩
  rw [Matrix.det_neg, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (mul_ne_zero hac₀ ?_) hab₀)
  exact Finset.prod_ne_zero_iff.2 fun i _ => left_ne_zero_of_mul_eq_one (hε i)

/-- **The value of a combination.**  The Chern pairing of a combination of periodic domains is
that combination of their values. -/
theorem hasTriangleChernPairing_sum (hQ : HasQuadraticIndex a b c z x θ y) {n : ℕ}
    {P : Fin n → S → ℤ} (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
    {l : Fin n → ℤ} (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) (r : Fin n → ℤ) :
    HasTriangleChernPairing z ψ (fun p => ∑ i, r i * P i p) (r ⬝ᵥ l) := by
  classical
  obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing ψ
  have hR := IsTriplyPeriodicDomain.sum r hP
  let V : AddSubgroup (S → ℤ) :=
    { carrier := {T | IsTriplyPeriodicDomain a b c z T}
      add_mem' := fun h h' => h.add h'
      zero_mem' := by simpa using hR.combination 0 0 hR
      neg_mem' := fun h => h.neg }
  let Lh : V →+ ℤ := AddMonoidHom.mk' (fun T => L T) fun T T' => hadd _ _ T.2 T'.2
  set R' : V := ∑ i, r i • (⟨P i, hP i⟩ : V)
  refine (hL _ hR _).2 ?_
  rw [hcongr _ _ hR R'.2 fun p _ => by simp [R', Finset.sum_apply], show L R' = Lh R' from rfl]
  simp only [R', map_sum, map_zsmul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [(hL _ (hP i) _).1 (hl i)]; rfl

/-- **The square of a class exists** when a combination of spanning domains pairs with each by a
positive multiple of its Chern value. -/
theorem exists_chernSquare_of_mulVec (hQ : HasQuadraticIndex a b c z x θ y)
    (hS : HasFreeSides a b c) {n : ℕ} {P : Fin n → S → ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ r : Fin n → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j))
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
    {l w : Fin n → ℤ} (hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i)) {m : ℤ} (hm : 0 < m)
    (hw : Mᵀ *ᵥ w = m • l) : ∃ q, HasTriangleChernSquare z ψ q := by
  classical
  obtain ⟨L, -, hcongr, hL⟩ := hQ.exists_pairing ψ
  have hR := IsTriplyPeriodicDomain.sum w hP
  obtain ⟨Q, hQ'⟩ := hR.exists_intersectionPairing hR
  refine ⟨_, _, m, Q, hm, hQ', fun R hRp => ⟨L R, (hL R hRp _).2 rfl, ?_⟩, rfl⟩
  obtain ⟨q, hq⟩ := hR.exists_intersectionPairing hRp
  obtain ⟨r, hr⟩ := hspan R hRp
  have hLR : L R = r ⬝ᵥ l := (hcongr _ _ hRp (IsTriplyPeriodicDomain.sum r hP) hr).trans
    ((hL _ (IsTriplyPeriodicDomain.sum r hP) _).1 (hasTriangleChernPairing_sum hQ hP hl r)).symm
  have e := hq.eq_linearCombination hS hP hM (m := 1) (m' := 1) w r (fun p _ => by simp)
    fun p hp => by rw [one_mul, hr p hp]
  rw [one_mul, one_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw, smul_dotProduct,
    smul_eq_mul, dotProduct_comm, ← hLR] at e
  exact e ▸ hq

/-- **The square of a class exists** when spanning domains have a non-singular matrix. -/
theorem exists_chernSquare_of_det_ne_zero (hQ : HasQuadraticIndex a b c z x θ y)
    (hS : HasFreeSides a b c) {n : ℕ} {P : Fin n → S → ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hspan : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ r : Fin n → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ i, r i * P i p)
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) (hdet : M.det ≠ 0)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) :
    ∃ q, HasTriangleChernSquare z ψ q := by
  classical
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  set l : Fin n → ℤ := fun i => L (P i)
  refine exists_chernSquare_of_mulVec hQ hS hP hspan hM (l := l)
    (w := M.det • (Mᵀ.adjugate *ᵥ l)) (fun i => (hL _ (hP i) _).2 rfl) (mul_self_pos.2 hdet) ?_
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]

/-- **The triangle of a dual pair.**  The triple is subordinate to a link of `d` components, and
points of the two tori are corners of a class of triangles with the top point of the dual pair
whose index and shift exist. -/
theorem exists_dual_triangle (hd : 2 ≤ d) (hT : IsPointedTriple a b c z) (h : IsDualPair b c)
    (hab₀ : (intersectionMatrix a b).det ≠ 0) (hac₀ : (intersectionMatrix a c).det ≠ 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    IsTwoHandleTriple a b c z d ∧ ∃ θ, IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ ∧
      ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
        (F : ℤ) (r : ℚ), HasShiftedIndex z ψ F ∧ HasTriangleShift z d ψ r := by
  have := hT.1.compactSpace
  have := hT.1.pathConnectedSpace
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  have fc := hc.isCurveFamily
  have h2 : IsTwoHandleTriple a b c z d :=
    ⟨hT, Equiv.refl _, Finset.univ, by simp, fun i j hne => h.disjoint i j (Ne.symm hne),
      fun i _ => by
        obtain ⟨p, hp⟩ := h.meet_once i
        rw [Equiv.refl_apply, hp, ncard_singleton],
      fun i hi => absurd (Finset.mem_univ i) hi⟩
  obtain ⟨θ, hθ, huniq⟩ := h.exists_point
  obtain ⟨sa, ea, sb, eb, sc, ec, e₁, e₂, e₃, e₄, e₅, e₆, hsum⟩ := exists_angles_triple
    fa.continuous fb.continuous fc.continuous (h.exists_degree_eq_sum hS hb hc) hx hθ hy
  obtain ⟨ψ, -, -⟩ := exists_triangleClass_of_arcs hS (Or.inl hd) fa fb fc e₁ e₂ e₃ e₄ e₅ e₆ hsum
  have hQ : HasQuadraticIndex a b c z x θ y := hT.hasQuadraticIndex hd
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  have hfree : HasFreeSides a b c := by
    refine hasFreeSides_of_exists_point fa.continuous fb.continuous fc.continuous fb.injective
      fc.injective (fun i => ?_) fun i => ?_
    · obtain ⟨s, hs⟩ := exists_not_mem_union fb fa fc (MOV.crosses_symm hab.crosses) hbc.crosses i
      exact ⟨s, (notMem_otherCircles_iff hb.2.1).2 hs, fb.velocity_ne_zero i s⟩
    · obtain ⟨s, hs⟩ := exists_not_mem_union fc fa fb (MOV.crosses_symm hac.crosses)
        (MOV.crosses_symm hbc.crosses) i
      exact ⟨s, (notMem_otherCircles_iff hc.2.1).2 hs, fc.velocity_ne_zero i s⟩
  obtain ⟨P, M, hP, hspan, hM, hdet⟩ := h.exists_periodic hd hT hx hθ hy hab₀ hac₀
  obtain ⟨q, hq⟩ := exists_chernSquare_of_det_ne_zero hQ hfree hP hspan hM hdet ψ
  have hσ : IsTripleSignature a b c z (M.map (Int.cast : ℤ → ℝ)).signature := by
    refine ⟨d, P, M, hP, fun R hR => ?_, hM, rfl⟩
    obtain ⟨r, hr⟩ := hspan R hR
    exact ⟨1, r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩
  refine ⟨h2, θ, ⟨hθ, fun θ' hθ' => ?_⟩, ψ, F, _, hF, h2, q, _, hq, hσ, rfl⟩
  obtain rfl := huniq θ' hθ'
  exact ⟨_, 0, 0, MaslovSplice.maslovIndex_refl fb fc hbc.crosses hθ,
    hasClassMultiplicity_refl (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p'))
      (fun k hk => hb.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) hθ (Equiv.apply_symm_apply _ _),
    by simp [degreeDrop]⟩

end FloerTheory.GradingAgreement

end
