/-
The Chern pairing of a class of triangles as a sum of local values.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.PathPairing
import Canon.Lemmas.FloerAnalysis.CLS.GeneratorsJoined
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex

/-!
# A closed formula for the Chern pairing

Let the arcs of a triangle on the third family run from `v` to `y`, and let an angle divide each
of them into a part off the second family and a part off the first.  Four times the Chern pairing
of the class with a triply periodic domain is then an Euler term, which depends on the domain
alone, plus four times the values of the domain at the pushes to both sides of the points of `v`
and of `y` less those at the pushes of the dividing points (compare Ozsváth and Szabó,
Section 6.1 of *Holomorphic triangles and invariants for smooth four-manifolds*).

## Main definitions

* `FloerTheory.NegativeDefinite.eulerValue`: the Euler term of a domain.
* `FloerTheory.NegativeDefinite.pushedValue`: the values at the two pushes of a point.

## Main results

* `FloerTheory.NegativeDefinite.exists_chern_value`: the formula.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

section Defs

variable {S : Type*} {d : ℕ}

/-- The increments of the ratio of the fourth power of `V` to `σ` round the circles of `e`,
weighted by `j`. -/
def turnSum (V σ : S → ℂ) (e : Fin d → Circle → S) (j : Fin d → ℤ) : ℂ :=
  ∑ k, (j k : ℂ) *
    increment (fun t => V (e k (Circle.exp t)) ^ 4 / σ (e k (Circle.exp t))) 0 (2 * π)

/-- Four times the Euler term of the domain `P` with boundary `ja`, `jb`, `jc`: its values at the
zeros of the quartic section with signs and the turns of the ratio of the field to the section
round the boundary. -/
def eulerValue (a b c : Fin d → Circle → S) (V σ : S → ℂ) (Z : Finset S) (sgn P : S → ℤ)
    (ja jb jc : Fin d → ℤ) : ℂ :=
  ((∑ q ∈ Z, sgn q * P q : ℤ) : ℂ) * (2 * π * Complex.I) +
    (turnSum V σ a ja + turnSum V σ b jb + turnSum V σ c jc)

/-- The sum of the values of `P` at the pushes of a point by `s` and by `-s`. -/
def pushedValue (Φ : ℝ → S → S) (s : ℝ) (P : S → ℤ) (p : S) : ℤ := P (Φ s p) + P (Φ (-s) p)

/-- Minus the weights give minus the increments. -/
theorem turnSum_neg (V σ : S → ℂ) (e : Fin d → Circle → S) (j : Fin d → ℤ) :
    turnSum V σ e (-j) = -turnSum V σ e j := by
  simp [turnSum, Finset.sum_neg_distrib]

end Defs

/-- The increment over one turn of a periodic function does not depend on its start. -/
theorem increment_turn {h : ℝ → ℂ} (hc : Continuous h) (h0 : ∀ t, h t ≠ 0)
    (hper : ∀ t, h (t + 2 * π) = h t) (p : ℝ) :
    increment h p (p + 2 * π) = increment h 0 (2 * π) := by
  have hadd : ∀ u v w : ℝ, increment h u v + increment h v w = increment h u w := fun u v w =>
    increment_add hc.continuousOn (fun x _ => h0 x) (p := -(|u| + |v| + |w|))
      (q := |u| + |v| + |w|)
      (abs_le.1 (by linarith [abs_nonneg v, abs_nonneg w]))
      (abs_le.1 (by linarith [abs_nonneg u, abs_nonneg w]))
      (abs_le.1 (by linarith [abs_nonneg u, abs_nonneg v]))
  have h₁ := increment_add_turns hc h0 hper 0 p 1
  simp only [Int.cast_one, one_mul, zero_add] at h₁
  linear_combination (hadd 0 p (p + 2 * π)) + h₁

section Boxes

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {Φ : ℝ → S → S} {V : S → ℂ} {W : Set S} {s : ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- Minus the weights give minus the full turns. -/
theorem turnBox_neg {m m' : ℕ} (f : S → S) (e : Fin m → Circle → S) (e' : Fin m' → Circle → S)
    (j : Fin m → ℤ) (x₀ : Fin m → ℝ) (y₀ y₁ : Fin m' → ℝ) :
    turnBox f e e' (-j) x₀ y₀ y₁ = -turnBox f e e' j x₀ y₀ y₁ := by
  simp [turnBox, Finset.sum_neg_distrib]

/-- The full turns against arcs add when the arcs are divided. -/
theorem turnBox_split (hΦ : IsPush Φ V) (hs : IsSmallTime Φ a b c W s) {m m' : ℕ}
    {e : Fin m → Circle → S} {e' : Fin m' → Circle → S} (he : ∀ k, Continuous (e k))
    (he' : ∀ l, Continuous (e' l))
    (heU : ∀ k, range (e k) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (he'U : ∀ l, range (e' l) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {x₀ : Fin m → ℝ} {y₀ w y₁ : Fin m' → ℝ} (hx : ∀ k, e k (Circle.exp (x₀ k)) ∈ W)
    (hy : ∀ l, e' l (Circle.exp (y₀ l)) ∈ W ∧ e' l (Circle.exp (w l)) ∈ W ∧
      e' l (Circle.exp (y₁ l)) ∈ W) (j : Fin m → ℤ) :
    turnBox (Φ s) e e' j x₀ y₀ y₁ =
      turnBox (Φ s) e e' j x₀ y₀ w + turnBox (Φ s) e e' j x₀ w y₁ := by
  have hΦs : Continuous (Φ s) := hΦ.continuous.comp (Continuous.prodMk_right s)
  simp only [turnBox, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  refine (pairIncrement_split_snd ((he k).comp Circle.exp.continuous)
    ((hΦs.comp (he' l)).comp Circle.exp.continuous) (fun t => ⟨?_, ?_⟩) fun t ht r => ?_).symm
  · exact avoidsAt_push hΦ.apply_zero hs (hx k) (he'U l) _
  · refine avoidsAt_push hΦ.apply_zero hs ?_ (he'U l) _
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hx k
  · refine (push_avoidsAt hΦ.apply_zero hs ?_ (heU k) _).symm
    rcases ht with rfl | rfl | rfl
    exacts [(hy l).1, (hy l).2.1, (hy l).2.2]

/-- **Two boxes with opposite turns at the ends** differ by twice the full turns against pushed
arcs: the products of two turns cancel. -/
theorem pushBox_turns_sub (hΦ : IsPush Φ V) (hs : IsSmallTime Φ a b c W s) {m m' : ℕ}
    {e : Fin m → Circle → S} {e' : Fin m' → Circle → S} (he : ∀ k, Continuous (e k))
    (he' : ∀ l, Continuous (e' l))
    (heU : ∀ k, range (e k) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (he'U : ∀ l, range (e' l) ⊆ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    {x₀ x₁ : Fin m → ℝ} {y₀ y₁ : Fin m' → ℝ}
    (hx : ∀ k, e k (Circle.exp (x₀ k)) ∈ W ∧ e k (Circle.exp (x₁ k)) ∈ W)
    (hy : ∀ l, e' l (Circle.exp (y₀ l)) ∈ W ∧ e' l (Circle.exp (y₁ l)) ∈ W)
    (μ : Fin m → ℤ) (ν : Fin m' → ℤ) :
    pushBox (Φ s) e e' x₀ (fun k => x₁ k + μ k * (2 * π)) y₀ (fun l => y₁ l + ν l * (2 * π)) -
      pushBox (Φ s) e e' x₀ (fun k => x₁ k + ((-μ) k : ℤ) * (2 * π)) y₀
        (fun l => y₁ l + ((-ν) l : ℤ) * (2 * π)) =
      2 * (turnBox (Φ s) e e' μ x₀ y₀ y₁ - turnBox (Φ (-s)) e' e ν y₀ x₀ x₁) := by
  have hΦs : Continuous (Φ s) := hΦ.continuous.comp (Continuous.prodMk_right s)
  rw [sub_eq_add_neg (turnBox (Φ s) e e' μ x₀ y₀ y₁),
    ← sum_mul_pairIncrement_eq_neg_turnBox hΦ hs he he' heU he'U hx (fun l => (hy l).1)]
  have hone : ∀ (μ : Fin m → ℤ) (ν : Fin m' → ℤ) k l, pairIncrement (e k ∘ Circle.exp)
      ((Φ s ∘ e' l) ∘ Circle.exp) (x₀ k) (x₁ k + μ k * (2 * π)) (y₀ l) (y₁ l + ν l * (2 * π)) = _ :=
    fun μ ν k l => pairIncrement_add_turns (he k) (hΦs.comp (he' l))
      (avoidsAt_push hΦ.apply_zero hs (hx k).1 (he'U l))
      (avoidsAt_push hΦ.apply_zero hs (hx k).2 (he'U l))
      (push_avoidsAt hΦ.apply_zero hs (hy l).1 (heU k))
      (push_avoidsAt hΦ.apply_zero hs (hy l).2 (heU k)) (μ k) (ν l)
  simp only [pushBox, hone μ ν, hone (-μ) (-ν)]
  simp only [turnBox, Finset.sum_add_distrib, Finset.mul_sum, Pi.neg_apply, Int.cast_neg, neg_mul,
    mul_neg, neg_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun l k => (ν l : ℂ) * pairIncrement (e k ∘ Circle.exp)
    ((Φ s ∘ e' l) ∘ Circle.exp) (x₀ k) (x₁ k) (y₀ l) (y₀ l + 2 * π))]
  ring

end Boxes

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}

/-- **The closed formula for the Chern pairing.** -/
theorem exists_chern_value (h : IsPointedTriple a b c z) {V σ : S → ℂ} (hV : IsContinuousField V)
    {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V) (hPb : PointsTo b sb V) (hPc : PointsTo c sc V)
    {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {vc : Fin d → ℝ → ℝ} (hvc : IsBoundaryLift c u (π / 2) π vc) {w : Fin d → ℝ}
    (hwb : ∀ l, ∀ t ∈ uIcc (vc l (π / 2)) (w l), c l (Circle.exp t) ∉ Manifold3.circleSet b)
    (hwa : ∀ l, ∀ t ∈ uIcc (w l) (vc l π), c l (Circle.exp t) ∉ Manifold3.circleSet a) :
    ∃ ε > 0, ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc → ∀ l : ℤ,
      HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l →
      ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((4 * ∑ k, (pushedValue Φ s P (c k (Circle.exp (vc k (π / 2)))) +
          pushedValue Φ s P (c k (Circle.exp (vc k π))) -
          pushedValue Φ s P (c k (Circle.exp (w k)))) : ℤ) : ℂ) * (2 * π * Complex.I) +
        eulerValue a b c V σ Z sgn P ja jb jc := by
  classical
  have hcompact : CompactSpace S := h.1.compactSpace
  have hconn : ConnectedSpace S := h.1.connectedSpace
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hcross : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun h' i j s t e h0 => h' i j s t e (by simp [crossingSign, h0])
  have hab := hcross h.2.2.2.2.1
  have hac := hcross h.2.2.2.2.2.1
  have hbc := hcross h.2.2.2.2.2.2.1
  have hz : z ∈ offTriple a b c := by
    rintro ((hz | hz) | hz)
    exacts [h.2.1.2.2.2 hz, h.2.2.1.2.2.2 hz, h.2.2.2.1.2.2.2 hz]
  have him : ∀ {e : Fin d → Circle → S} {se : Fin d → ℝ}, PointsTo e se V →
      ∀ k t, (conj (velocity (e k) t) * V (e k t)).im ≠ 0 :=
    fun hP k t => right_ne_zero_of_mul (hP k t).ne'
  have hsum : ∑ q ∈ Z, sgn q = 4 * (2 - 2 * (d : ℤ)) := by
    rw [sum_sgn_eq_four_mul_eulerCharacteristic hσ hzero hsgn,
      h.1.eulerCharacteristic_eq_of_punctured]
    simp
  set U : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) with hU
  have hUa : ∀ k, range (a k) ⊆ U := fun k _ hp => Or.inl (mem_iUnion.2 ⟨k, hp⟩)
  have hUb : ∀ k, range (b k) ⊆ U := fun k _ hp => Or.inr (Or.inl (mem_iUnion.2 ⟨k, hp⟩))
  have hUc : ∀ k, range (c k) ⊆ U := fun k _ hp => Or.inr (Or.inr (mem_iUnion.2 ⟨k, hp⟩))
  have hUoff : ∀ p, p ∉ U → p ∈ offTriple a b c := fun p hp hp' =>
    hp (hp'.elim (fun h' => h'.elim Or.inl fun h'' => Or.inr (Or.inl h''))
      fun h' => Or.inr (Or.inr h'))
  have hCZ : ∀ q ∈ Z, q ∉ U := fun q hq hqU => hZoff q hq
    (hqU.elim (fun h' => Or.inl (Or.inl h')) fun h' =>
      h'.elim (fun h'' => Or.inl (Or.inr h'')) Or.inr)
  have hoff' : ∀ p ∈ offTriple a b c, (∀ k t, a k t ≠ p) ∧ (∀ k t, b k t ≠ p) ∧
      ∀ k t, c k t ≠ p := fun p hp => by
    simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    exact ⟨fun k t e => hp.1.1 k ⟨t, e⟩, fun k t e => hp.1.2 k ⟨t, e⟩, fun k t e => hp.2 k ⟨t, e⟩⟩
  -- the vertices and the angles of the edges
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb (hedge 2 (by omega))
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hx₀ : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, hfx]
  have hv₁ : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v := by
    rw [ModelDisk.exp_pi_div_two_mul_I', hfv]
  have hy₂ : diskExtension u (Complex.exp ((π : ℝ) * Complex.I)) = y := by
    rw [Complex.exp_pi_mul_I, hfy]
  have hx₃ : diskExtension u (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_three_pi_div_two_mul_I, hfx]
  set px : Fin d → S := fun k => a k (Circle.exp (va k (-(π / 2)))) with hpx_def
  set py : Fin d → S := fun k => c k (Circle.exp (vc k π)) with hpy_def
  set pv : Fin d → S := fun k => c k (Circle.exp (vc k (π / 2))) with hpv_def
  have hpx : mk px = x := (hva.2 _ (left_mem_Icc.2 h01)).trans hx₀
  have hpy : mk py = y := (hvc.2 _ (right_mem_Icc.2 h12)).trans hy₂
  have hpv : mk pv = v := (hvc.2 _ (left_mem_Icc.2 h12)).trans hv₁
  have hpv' : mk (fun k => a k (Circle.exp (va k (π / 2)))) = v :=
    (hva.2 _ (right_mem_Icc.2 h01)).trans hv₁
  have hpy' : mk (fun k => b k (Circle.exp (vb k π))) = y :=
    (hvb.2 _ (left_mem_Icc.2 h23)).trans hy₂
  have hpx' : mk (fun k => b k (Circle.exp (vb k (3 * π / 2)))) = x :=
    (hvb.2 _ (right_mem_Icc.2 h23)).trans hx₃
  set W : Set S := range px ∪ range py ∪ range pv ∪ range fun l => c l (Circle.exp (w l)) with hW
  have hWf : W.Finite :=
    (((finite_range px).union (finite_range py)).union (finite_range pv)).union (finite_range _)
  have hxW : ∀ p ∈ points x, p ∈ W := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpx ▸ hp)
    exact Or.inl (Or.inl (Or.inl (mem_range_self k)))
  have hyW : ∀ p ∈ points y, p ∈ W := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpy ▸ hp)
    exact Or.inl (Or.inl (Or.inr (mem_range_self k)))
  have hvW : ∀ p ∈ points v, p ∈ W := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hpv ▸ hp)
    exact Or.inl (Or.inr (mem_range_self k))
  have hwW : ∀ l, c l (Circle.exp (w l)) ∈ W := fun l => Or.inr ⟨l, rfl⟩
  have ea := ends_mem_of_isBoundaryLift h01 hva hx₀ hv₁ hxW hvW
  have ec := ends_mem_of_isBoundaryLift h12 hvc hv₁ hy₂ hvW hyW
  have eb := ends_mem_of_isBoundaryLift h23 hvb hy₂ hx₃ hyW hxW
  -- the small times
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_isSmallTime hΦ ha hb hc hPa hPb hPc hWf
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ k l,
      (∀ θ ∈ uIcc (vc l (π / 2)) (w l), ∀ r, b k r ≠ Φ t (c l (Circle.exp θ))) ∧
      ∀ θ ∈ uIcc (w l) (vc l π), ∀ r, a k r ≠ Φ t (c l (Circle.exp θ)) := by
    have one : ∀ {e : Circle → S}, Continuous e → ∀ (l : Fin d) {p q : ℝ},
        (∀ θ ∈ uIcc p q, c l (Circle.exp θ) ∉ range e) →
        ∀ᶠ t : ℝ in 𝓝 0, ∀ θ ∈ uIcc p q, ∀ r, e r ≠ Φ t (c l (Circle.exp θ)) := by
      intro e he l p q hoff
      have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ zz ∈ uIcc p q ×ˢ (univ : Set Circle),
          e zz.2 ≠ Φ t (c l (Circle.exp zz.1)) := by
        refine (isCompact_uIcc.prod isCompact_univ).eventually_forall_of_forall_eventually
          fun zz hzz => ?_
        have h₁ : Continuous fun o : ℝ × ℝ × Circle => e o.2.2 :=
          he.comp (continuous_snd.comp continuous_snd)
        have h₂ : Continuous fun o : ℝ × ℝ × Circle => Φ o.1 (c l (Circle.exp o.2.1)) :=
          hΦ.continuous.comp (f := fun o : ℝ × ℝ × Circle => (o.1, c l (Circle.exp o.2.1)))
            (continuous_fst.prodMk (((hc.continuous l).comp Circle.exp.continuous).comp
              (continuous_fst.comp continuous_snd)))
        refine (isOpen_ne_fun h₁ h₂).mem_nhds (x := (0, zz)) ?_
        show e zz.2 ≠ Φ 0 (c l (Circle.exp zz.1))
        rw [hΦ.apply_zero]
        exact fun e' => hoff _ hzz.1 ⟨_, e'⟩
      filter_upwards [hev] with t ht θ hθ r using ht (θ, r) ⟨hθ, trivial⟩
    refine eventually_all.2 fun k => eventually_all.2 fun l => ?_
    exact (one (hb.continuous k) l fun θ hθ h' => hwb l θ hθ (mem_iUnion.2 ⟨k, h'⟩)).and
      (one (ha.continuous k) l fun θ hθ h' => hwa l θ hθ (mem_iUnion.2 ⟨k, h'⟩))
  obtain ⟨ε₁, hε₁, hapart⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun s hs0 hslt P ja jb jc hP l hl => ?_⟩
  rw [lt_min_iff] at hslt
  have hs := hsmall s hs0 hslt.1
  have hs' := isSmallTime_neg hs
  have hΦs : ∀ t, Continuous (Φ t) := fun t => hΦ.continuous.comp (Continuous.prodMk_right t)
  -- the three triangles
  obtain ⟨ψ₁, ψ₂, F₁, F₂, ht₁, ht₂, hF₁, hF₂, hl⟩ := hl
  obtain ⟨⟨u₁, hu₁⟩, rfl⟩ := Quot.exists_rep ψ₁
  obtain ⟨⟨u₂, hu₂⟩, rfl⟩ := Quot.exists_rep ψ₂
  obtain ⟨n, μ, -, -, -, -, -, hn, hnm, -, -, -, -, -, -, -, -⟩ :=
    exists_triangle_data ha hb hc hab hbc hac hV (him hPa) (him hPb) (him hPc) hu hpx hpy hpv
  obtain ⟨n₁, μ₁, FR₁, FH₁, sH₁, nR₁, nH₁, hn₁, hnm₁, hμ₁, hFR₁, hnR₁, hH₁, hHg₁, hFH₁, hnH₁,
    eμ₁⟩ := exists_triangle_data ha hb hc hab hbc hac hV (him hPa) (him hPb) (him hPc) hu₁
      hpx hpy hpv
  obtain ⟨n₂, μ₂, FR₂, FH₂, sH₂, nR₂, nH₂, hn₂, hnm₂, hμ₂, hFR₂, hnR₂, hH₂, hHg₂, hFH₂, hnH₂,
    eμ₂⟩ := exists_triangle_data ha hb hc hab hbc hac hV (him hPa) (him hPb) (him hPc) hu₂
      hpx hpy hpv
  obtain ⟨k₁, hk₁⟩ := ht₁
  obtain ⟨k₂, hk₂⟩ := ht₂
  have hff₁ : ∀ p ∈ offTriple a b c, n₁ p = n p + P p + k₁ := fun p hp => by
    obtain ⟨m, hm, hm'⟩ := hk₁ p hp
    rw [← hnm p hp m hm]
    exact (hnm₁ p hp _ hm').symm
  have hff₂ : ∀ p ∈ offTriple a b c, n₂ p = n p + (-P) p + k₂ := fun p hp => by
    obtain ⟨m, hm, hm'⟩ := hk₂ p hp
    rw [← hnm p hp m hm]
    exact (hnm₂ p hp _ hm').symm
  have hPn : HasPeriodicBoundary a b c z (-P) (-ja) (-jb) (-jc) := by
    simpa using hP.combination (-1) 0 hP
  obtain ⟨va₁, vc₁, vb₁, ma, mb, mc, H₁⟩ := exists_hasTurnedLifts ha hb hc hu hu₁ hva hvc hvb
  obtain ⟨rfl, rfl, rfl⟩ := H₁.eq_jumps ha hb hc hab hbc hac hn hn₁ hP hff₁
  obtain ⟨va₂, vc₂, vb₂, ma', mb', mc', H₂⟩ := exists_hasTurnedLifts ha hb hc hu hu₂ hva hvc hvb
  obtain ⟨rfl, rfl, rfl⟩ := H₂.eq_jumps ha hb hc hab hbc hac hn hn₂ hPn hff₂
  -- the self-incidence
  have eR₁ := selfIncidence_winding_eq hΦ ha hb hc hPa.ne_zero hPb.ne_zero hPc.ne_zero hu₁ hs hxW
    hyW hvW hpx H₁.first' H₁.third' H₁.second' hn₁ hFR₁ hnR₁
  have eR₂ := selfIncidence_winding_eq hΦ ha hb hc hPa.ne_zero hPb.ne_zero hPc.ne_zero hu₂ hs hxW
    hyW hvW hpx H₂.first' H₂.third' H₂.second' hn₂ hFR₂ hnR₂
  simp only [H₁.first_start, H₁.third_start, H₁.second_start, H₁.first_end, H₁.third_end,
    H₁.second_end] at eR₁
  simp only [H₂.first_start, H₂.third_start, H₂.second_start, H₂.first_end, H₂.third_end,
    H₂.second_end] at eR₂
  have bca := pushBox_turns_sub hΦ hs hc.continuous ha.continuous hUc hUa ec ea mc ma
  have bba := pushBox_turns_sub hΦ hs hb.continuous ha.continuous hUb hUa eb ea mb ma
  have bbc := pushBox_turns_sub hΦ hs hb.continuous hc.continuous hUb hUc eb ec mb mc
  -- the full turns against pushed arcs
  have hD : ∀ (t : ℝ), IsSmallTime Φ a b c W t → ∀ (e : Fin d → Circle → S),
      (∀ k, Continuous (e k)) → (∀ k, range (e k) ⊆ U) → ∀ y₀ y₁ : Fin d → ℝ,
      (∀ k, e k (Circle.exp (y₀ k)) ∈ W ∧ e k (Circle.exp (y₁ k)) ∈ W) →
      turnBox (Φ t) a e ma (fun k => va k (-(π / 2))) y₀ y₁ +
        turnBox (Φ t) c e mc (fun k => vc k (π / 2)) y₀ y₁ +
        turnBox (Φ t) b e mb (fun k => vb k π) y₀ y₁ =
      ((∑ k, (P (Φ t (e k (Circle.exp (y₀ k)))) - P (Φ t (e k (Circle.exp (y₁ k))))) : ℤ) : ℂ) *
        (2 * π * Complex.I) := fun t ht e he heU y₀ y₁ hy =>
    turnBox_edges_eq hΦ ha hb hc hu hu₁ ht hxW hyW hvW H₁ hn hn₁ hff₁ he heU hy
  have hself : ∀ (t : ℝ), IsSmallTime Φ a b c W t → ∀ (j : Fin d → ℤ) (x₀ y₀ y₁ : Fin d → ℝ),
      turnBox (Φ t) a a j x₀ y₀ y₁ = 0 ∧ turnBox (Φ t) b b j x₀ y₀ y₁ = 0 ∧
        turnBox (Φ t) c c j x₀ y₀ y₁ = 0 := fun t ht j x₀ y₀ y₁ => by
    refine ⟨turnBox_eq_zero (hΦs t) ha.continuous ha.continuous ?_ j x₀,
      turnBox_eq_zero (hΦs t) hb.continuous hb.continuous ?_ j x₀,
      turnBox_eq_zero (hΦs t) hc.continuous hc.continuous ?_ j x₀⟩ <;> intro k i r θ _
    exacts [ht.first.ne hΦ.apply_zero ht.ne_zero le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩)
        (mem_iUnion.2 ⟨i, mem_range_self _⟩),
      ht.second.ne hΦ.apply_zero ht.ne_zero le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩)
        (mem_iUnion.2 ⟨i, mem_range_self _⟩),
      ht.third.ne hΦ.apply_zero ht.ne_zero le_rfl (mem_iUnion.2 ⟨k, mem_range_self _⟩)
        (mem_iUnion.2 ⟨i, mem_range_self _⟩)]
  -- the arcs of the third family: only the parts past the dividing angles meet the second
  have hC : ∀ (t : ℝ), IsSmallTime Φ a b c W t → |t| < ε₁ →
      turnBox (Φ t) b c mb (fun k => vb k π) (fun k => vc k (π / 2)) (fun k => vc k π) =
        ((∑ k, (P (Φ t (c k (Circle.exp (w k)))) - P (Φ t (py k))) : ℤ) : ℂ) *
          (2 * π * Complex.I) := by
    intro t ht htε
    have hap := hapart (y := t) (by rwa [Real.dist_eq, sub_zero])
    have z₁ : turnBox (Φ t) b c mb (fun k => vb k π) (fun k => vc k (π / 2)) w = 0 :=
      turnBox_eq_zero (hΦs t) hb.continuous hc.continuous (fun k i r θ hθ => (hap k i).1 θ hθ r) _ _
    have z₂ : turnBox (Φ t) a c ma (fun k => va k (-(π / 2))) w (fun k => vc k π) = 0 :=
      turnBox_eq_zero (hΦs t) ha.continuous hc.continuous (fun k i r θ hθ => (hap k i).2 θ hθ r) _ _
    rw [turnBox_split hΦ ht hb.continuous hc.continuous hUb hUc (fun k => (eb k).1)
      (w := w) fun k => ⟨(ec k).1, hwW k, (ec k).2⟩, z₁, zero_add]
    have e := hD t ht c hc.continuous hUc w (fun k => vc k π) fun k => ⟨hwW k, (ec k).2⟩
    rw [z₂, (hself t ht mc _ w _).2.2, zero_add, zero_add] at e
    exact e
  have hCp := hC s hs hslt.2
  have hCm := hC (-s) hs' (by rw [abs_neg]; exact hslt.2)
  have dC := hD (-s) hs' c hc.continuous hUc (fun k => vc k (π / 2)) (fun k => vc k π) ec
  rw [(hself (-s) hs' mc _ _ _).2.2, add_zero] at dC
  have dB := hD (-s) hs' b hb.continuous hUb (fun k => vb k π) (fun k => vb k (3 * π / 2)) eb
  rw [(hself (-s) hs' mb _ _ _).2.1, add_zero] at dB
  have dA := hD s hs a ha.continuous hUa (fun k => va k (-(π / 2))) (fun k => va k (π / 2)) ea
  rw [(hself s hs ma _ _ _).1, zero_add] at dA
  simp only [Finset.sum_sub_distrib] at dA dB dC hCp hCm
  rw [Joined.sum_eq_of_mk_eq (fun p => P (Φ (-s) p)) (hpy'.trans hpy.symm),
    Joined.sum_eq_of_mk_eq (fun p => P (Φ (-s) p)) (hpx'.trans hpx.symm)] at dB
  rw [Joined.sum_eq_of_mk_eq (fun p => P (Φ s p)) (hpv'.trans hpv.symm)] at dA
  -- the field
  have hwind : ∀ {U' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : S → ℤ},
      (∀ p, (∀ k t, a k t ≠ p) → (∀ k t, b k t ≠ p) → (∀ k t, c k t ≠ p) →
        HasWindingAt p U' (m p)) → ∀ q ∈ Z, HasWindingAt q U' (m q) := fun hm q hq => by
    obtain ⟨g₁, g₂, g₃⟩ := hoff' q (hZoff q hq)
    exact hm q g₁ g₂ g₃
  have eH₁ := four_mul_winding_field_triangle ha hb hc hV hPa.ne_zero hPb.ne_zero hPc.ne_zero hσ
    hzero hsgn hCZ hu₁ H₁.first' H₁.third' H₁.second' (hwind hn₁) hH₁ hHg₁ hFH₁ hnH₁
  have eH₂ := four_mul_winding_field_triangle ha hb hc hV hPa.ne_zero hPb.ne_zero hPc.ne_zero hσ
    hzero hsgn hCZ hu₂ H₂.first' H₂.third' H₂.second' (hwind hn₂) hH₂ hHg₂ hFH₂ hnH₂
  simp only [H₁.first_start, H₁.third_start, H₁.second_start, H₁.first_end, H₁.third_end,
    H₁.second_end] at eH₁
  simp only [H₂.first_start, H₂.third_start, H₂.second_start, H₂.first_end, H₂.third_end,
    H₂.second_end] at eH₂
  have hturn : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → (∀ k t, V (e k t) ≠ 0) →
      (∀ k, range (e k) ⊆ U) → ∀ (x₀ x₁ : Fin d → ℝ) (j : Fin d → ℤ),
      ∑ k, increment (fun t => V (e k (Circle.exp t)) ^ 4 / σ (e k (Circle.exp t)))
          (x₀ k) (x₁ k + j k * (2 * π)) =
        ∑ k, increment (fun t => V (e k (Circle.exp t)) ^ 4 / σ (e k (Circle.exp t)))
          (x₀ k) (x₁ k) + turnSum V σ e j := by
    intro e he hVe heU x₀ x₁ j
    rw [turnSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hσe : ∀ t, σ (e k t) ≠ 0 := fun t h' =>
      hCZ _ ((hzero _).1 h') (heU k (mem_range_self t))
    have hg : Continuous fun t : ℝ => V (e k (Circle.exp t)) ^ 4 / σ (e k (Circle.exp t)) :=
      (continuousOn_fieldRatio hV hσ (C := {p | σ p ≠ 0}) fun p hp => hp).comp_continuous
        ((he.continuous k).comp Circle.exp.continuous) fun t => hσe _
    have hg0 : ∀ t : ℝ, V (e k (Circle.exp t)) ^ 4 / σ (e k (Circle.exp t)) ≠ 0 := fun t =>
      div_ne_zero (pow_ne_zero 4 (hVe k _)) (hσe _)
    have hper : ∀ t : ℝ, V (e k (Circle.exp (t + 2 * π))) ^ 4 / σ (e k (Circle.exp (t + 2 * π))) =
        V (e k (Circle.exp t)) ^ 4 / σ (e k (Circle.exp t)) := fun t => by
      simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [increment_add_turns hg hg0 hper, increment_turn hg hg0 hper]
  rw [hturn ha hPa.ne_zero hUa, hturn hb hPb.ne_zero hUb, hturn hc hPc.ne_zero hUc] at eH₁ eH₂
  rw [turnSum_neg, turnSum_neg, turnSum_neg] at eH₂
  -- the values of the domains
  have s₃ : ∑ q ∈ Z, sgn q * n₁ q - ∑ q ∈ Z, sgn q * n₂ q =
      2 * ∑ q ∈ Z, sgn q * P q + 4 * (2 - 2 * (d : ℤ)) * (k₁ - k₂) := by
    rw [← hsum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q hq => by
      rw [hff₁ q (hZoff q hq), hff₂ q (hZoff q hq), Pi.neg_apply]; ring
  have hpush : ∀ t, IsSmallTime Φ a b c W t → ∀ k, Φ t (px k) ∈ offTriple a b c :=
    fun t ht k => hUoff _ fun hC' => ht.points.symm.ne hΦ.apply_zero ht.ne_zero le_rfl hC'
      (hxW _ (hpx ▸ mem_points_mk.2 ⟨k, rfl⟩)) rfl
  have s₁ : ∀ t, IsSmallTime Φ a b c W t →
      ∑ k, n₁ (Φ t (px k)) - ∑ k, n₂ (Φ t (px k)) = 2 * ∑ k, P (Φ t (px k)) + d * (k₁ - k₂) := by
    intro t ht
    rw [show (d : ℤ) * (k₁ - k₂) = ∑ _k : Fin d, (k₁ - k₂) by simp [mul_sub], Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hff₁ _ (hpush t ht k), hff₂ _ (hpush t ht k), Pi.neg_apply]; ring
  have e₁ := s₁ s hs
  have e₂ := s₁ (-s) hs'
  have hF : 4 * (2 * l) = 4 * (nR₁ - nR₂) + (4 * nH₁ - 4 * nH₂) - 8 * (k₁ - k₂) := by
    obtain ⟨m₁, o₁, g₁, g₁', rfl⟩ := hF₁
    obtain ⟨m₂, o₂, g₂, g₂', rfl⟩ := hF₂
    rw [hl, hμ₁ m₁ g₁, hμ₂ m₂ g₂, hnm₁ z hz o₁ g₁', hnm₂ z hz o₂ g₂', eμ₁, eμ₂, hff₁ z hz,
      hff₂ z hz, Pi.neg_apply, hP.2.1]
    ring
  have hF' := congrArg (Int.cast : ℤ → ℂ) hF
  have s₃' := congrArg (Int.cast : ℤ → ℂ) s₃
  have e₁' := congrArg (Int.cast : ℤ → ℂ) e₁
  have e₂' := congrArg (Int.cast : ℤ → ℂ) e₂
  simp only [eulerValue, pushedValue, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hpx_def, hpy_def, hpv_def, Pi.neg_apply] at *
  push_cast at *
  linear_combination (π * Complex.I) * hF' + 2 * eR₁ - 2 * eR₂ + (1 / 2 : ℂ) * eH₁ -
    (1 / 2 : ℂ) * eH₂ + 4 * (π * Complex.I) * e₁' + 4 * (π * Complex.I) * e₂' +
    (π * Complex.I) * s₃' - 2 * bca - 2 * bba - 2 * bbc + 4 * dC + 4 * dB - 4 * dA -
    4 * hCp - 4 * hCm

end FloerTheory.NegativeDefinite

end
