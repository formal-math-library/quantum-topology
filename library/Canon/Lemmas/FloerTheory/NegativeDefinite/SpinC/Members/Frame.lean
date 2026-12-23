/-
Members in consecutive turns at a pushed frame.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Annulus
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Data
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Triangle
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Tunnel
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTops
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# The members at a pushed frame

From each generator of the pushed lower circles and the meridian system arcs lead, in each tunnel,
to the nearby middle graph and, in the annulus, to the translates of the middle curve by
`1, …, a` turns.  With arcs of the two upper families back to the first top they bound triangles
in convex patches, whose middle edges differ by turns round the meridian, and beside their corners
the parameters are as the Chern pairing reads them (Ozsváth and Szabó, Section 9).

## Main result

* `FloerTheory.NegativeDefinite.eventually_exists_members`: the members.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}

omit [RiemannSurface S] in
/-- The core of a tunnel at an angle. -/
theorem meridianSystem_castSucc_exp (F : TriangleFrame S t) (i : Fin t) (s : ℝ) :
    F.meridianSystem i.castSucc (Circle.exp s) = F.band i (s, 0) := by
  simp only [meridianSystem, Fin.snoc_castSucc]
  exact Manifold.circleDescent_exp ((F.isBand i).periodic_graph (h := 0) fun _ => rfl) s

omit [RiemannSurface S] in
/-- The meridian at an angle. -/
theorem meridianSystem_last_exp (F : TriangleFrame S t) (s : ℝ) :
    F.meridianSystem (Fin.last t) (Circle.exp s) = F.torus (0, s / (2 * π)) := by
  simp only [meridianSystem, Fin.snoc_last]
  exact Manifold.circleDescent_exp F.periodic_meridianChart s

omit [RiemannSurface S] in
/-- A middle graph in a tunnel at an angle. -/
theorem middleSystem_castSucc_exp (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (i : Fin t) (s : ℝ) :
    F.middleSystem hε hε' i.castSucc (Circle.exp s) = F.band i (s, ε * Real.sin s) := by
  simp only [middleSystem, Fin.snoc_castSucc]
  exact Manifold.circleDescent_exp ((F.isBand i).periodic_graph fun s => by simp) s

omit [RiemannSurface S] in
/-- The middle curve at an angle. -/
theorem middleSystem_last_exp (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (s : ℝ) :
    F.middleSystem hε hε' (Fin.last t) (Circle.exp s) = F.torus (s / (2 * π),
      diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) (s / (2 * π))) := by
  simp only [middleSystem, Fin.snoc_last]
  exact graphCircle_exp (fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩) s

/-- At a core and the middle graph the sign is that of the negative of the angle. -/
theorem sign_tunnel_iff {s₀ s₁ ε J J' D δ : ℝ} (hε : 0 < ε) (hJ : 0 < J) (hJ' : 0 < J')
    (hs : 0 < s₀ * s₁) (hδ : 0 < s₀ * D * δ) :
    0 < (s₁ - 0) * ((1 * 0 - ε * 1) * J) ↔ 0 < δ * ((0 - D * 1) * J') := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hD : 0 < D * δ := by rw [mul_assoc] at hδ; exact (mul_pos_iff_of_pos_left h0).1 hδ
    refine iff_of_false ?_ ?_ <;> nlinarith [mul_pos (mul_pos h1 hε) hJ, mul_pos hD hJ']
  · have hD : D * δ < 0 := by
      rw [mul_assoc] at hδ
      exact neg_of_mul_pos_right hδ h0.le
    refine iff_of_true ?_ ?_ <;>
      nlinarith [mul_pos (mul_pos (neg_pos.2 h1) hε) hJ, mul_pos (neg_pos.2 hD) hJ']

variable [Nonempty S] {F : TriangleFrame S t} {a : ℕ} {w : ℝ}

/-- **The members at a pushed frame.**  For small `ε`, at every generator of the pushed lower
circles and the meridian system, the first top and the numbers `1, …, a` of turns there are
third corners with three arcs of additive turns, the middle ones as many turns round the meridian
apart, each with a triangle, the parameters of its second and third edges, those of the second as
many turns apart, and those beside its corners; the lower arcs are shorter than a turn and lie in
the strips of the tunnels and of the meridian, off the meridian system past their first ends. -/
theorem eventually_exists_members (h : IsPush F a w) (ha : 0 < a) {m : ℕ} (hm : m ≤ a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) (hε' : ε ≤ 1),
      IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10)) →
      ∀ z, IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
        ((h.frame ha hm).middleSystem hε hε') z →
      ∀ p ∈ HeegaardFloer.torus (range ∘ (h.frame ha hm).lower) ∩
          HeegaardFloer.torus (range ∘ (h.frame ha hm).meridianSystem),
      ∃ (v : Fin a → SymmetricProductSpace S (t + 1)) (φ φ₀ : Fin (t + 1) → ℝ)
        (pb₀ : Path p ((h.frame ha hm).topFirst ε)) (la : ∀ j, Path p (v j))
        (lb : Fin a → Path p ((h.frame ha hm).topFirst ε))
        (lc : ∀ j, Path ((h.frame ha hm).topFirst ε) (v j)),
        (∀ r, pb₀ r ∈ HeegaardFloer.torus (range ∘ (h.frame ha hm).meridianSystem)) ∧
        (∀ j r, la j r ∈ HeegaardFloer.torus (range ∘ (h.frame ha hm).lower)) ∧
        (∀ j r, lc j r ∈ HeegaardFloer.torus (range ∘ (h.frame ha hm).middleSystem hε hε')) ∧
        (∀ j (f : C(S, Circle)), Circle.displacement (ClassExistence.productMap f) (la j) =
          Circle.displacement (ClassExistence.productMap f) (lb j) +
            Circle.displacement (ClassExistence.productMap f) (lc j)) ∧
        (∀ (j : Fin a) (f : C(S, Circle)),
          Circle.displacement (ClassExistence.productMap f) (lb j) =
            Circle.displacement (ClassExistence.productMap f) pb₀ + ((j : ℕ) + 1 : ℤ) *
              Circle.degree (f.comp ⟨(h.frame ha hm).meridianSystem (Fin.last t),
                ((h.frame ha hm).isSmoothEmbedding_meridianSystem
                  (Fin.last t)).isEmbedding.continuous⟩)) ∧
        ∀ j, ∃ (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1)))
          (vb vc : Fin (t + 1) → ℝ → ℝ) (i : Equiv.Perm (Fin (t + 1)))
          (α β φ' u₀ u₁ w₀ w₁ wc : Fin (t + 1) → ℝ),
          IsWhitneyTriangle (HeegaardFloer.torus (range ∘ (h.frame ha hm).lower))
            (HeegaardFloer.torus (range ∘ (h.frame ha hm).meridianSystem))
            (HeegaardFloer.torus (range ∘ (h.frame ha hm).middleSystem hε hε'))
            p ((h.frame ha hm).topFirst ε) (v j) u ∧
          IsBoundaryLift ((h.frame ha hm).middleSystem hε hε') u (π / 2) π vc ∧
          IsBoundaryLift (h.frame ha hm).meridianSystem u π (3 * π / 2) vb ∧
          (∀ k, |β k - α k| < 2 * π) ∧
          (∀ (l : Fin t), ∀ r ∈ uIcc (α l.castSucc) (β l.castSucc),
            (h.frame ha hm).lower (i l.castSucc) (Circle.exp r) ∈ F.band l '' {q | |q.2| < 1}) ∧
          (∀ r ∈ uIcc (α (Fin.last t)) (β (Fin.last t)),
            (h.frame ha hm).lower (i (Fin.last t)) (Circle.exp r) ∈
              F.torus '' {q | q.1 ∈ Icc 0 (2 * w)}) ∧
          (∀ k, ∀ r ∈ uIcc (α k) (β k), r ≠ α k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
            circleSet (h.frame ha hm).meridianSystem) ∧
          (∀ k, vb k π = φ' k ∧ vb k (3 * π / 2) = φ k ∧ φ' k = φ₀ k +
            (Fin.snoc (α := fun _ => ℤ) (fun _ => 0) ((j : ℕ) + 1 : ℤ) k : ℤ) * (2 * π)) ∧
          ∀ k,
            (∀ r ∈ uIcc (vc k (π / 2)) (wc k), (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
              ∉ circleSet (h.frame ha hm).meridianSystem) ∧
            (∀ r ∈ uIcc (wc k) (vc k π), (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
              ∉ circleSet (h.frame ha hm).lower) ∧
            (∀ r ∈ uIcc (wc k) (vc k π), r ≠ vc k π →
              (h.frame ha hm).middleSystem hε hε' k (Circle.exp r)
                ∉ circleSet (h.frame ha hm).meridianSystem) ∧
            (h.frame ha hm).lower (i k) (Circle.exp (α k)) =
              (h.frame ha hm).meridianSystem k (Circle.exp (φ k)) ∧
            (h.frame ha hm).lower (i k) (Circle.exp (β k)) =
              (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k (π / 2))) ∧
            (h.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k π)) =
              (h.frame ha hm).meridianSystem k (Circle.exp (φ' k)) ∧
            (u₀ k - α k) * (u₁ k - α k) < 0 ∧ (w₀ k - β k) * (w₁ k - β k) < 0 ∧
            (∀ r ∈ uIcc (u₀ k) (u₁ k), r ≠ α k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
              circleSet (h.frame ha hm).meridianSystem ∪
                circleSet ((h.frame ha hm).middleSystem hε hε')) ∧
            (∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k → (h.frame ha hm).lower (i k) (Circle.exp r) ∉
              circleSet (h.frame ha hm).meridianSystem ∪
                circleSet ((h.frame ha hm).middleSystem hε hε')) ∧
            (0 < (wc k - vc k π) *
                (conj (velocity ((h.frame ha hm).middleSystem hε hε' k) (Circle.exp (vc k π))) *
                  velocity ((h.frame ha hm).meridianSystem k) (Circle.exp (φ' k))).im ↔
              0 < (u₁ k - α k) *
                (conj (velocity ((h.frame ha hm).lower (i k)) (Circle.exp (α k))) *
                  velocity ((h.frame ha hm).meridianSystem k) (Circle.exp (φ k))).im) ∧
            0 < (u₁ k - α k) * (β k - α k) ∧ 0 < (w₁ k - β k) * (β k - α k) := by
  set G := h.frame ha hm
  have hw := h.pos
  have hle := h.le_radius
  have hR := F.radius_pos
  have hR2 := F.radius_lt
  filter_upwards [eventually_tunnel_arcs G, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)]
    with ε htun (hε1 : ε < 1) hε hε' hg z hT p hp
  set g := diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) with hgdef
  have hg0 : g 0 = 3 / 10 * ε := middleHeight_zero hε hε'
  have hla := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hlb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hlc := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hcr : ∀ x : ℝ × ℝ, |x.1| < F.radius → x ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inl ⟨0, by simpa using hx⟩)
  -- the generator
  obtain ⟨σ, hσ⟩ := Orientation.exists_param_of_mem_torus hp.1
  obtain ⟨τ, hτ⟩ := Orientation.exists_param_of_mem_torus hp.2
  obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hσ.trans hτ.symm)
  have hmeet : ∀ k, G.meridianSystem k (τ k) ∈ range (G.lower (π' k)) := fun k =>
    ⟨σ (π' k), (congrFun hπ' k).symm⟩
  -- the tunnels
  set s : Fin t → ℝ := fun i => Complex.arg (τ i.castSucc : ℂ) with hs
  have hscore : ∀ i, G.meridianSystem i.castSucc (τ i.castSucc) = F.band i (s i, 0) := fun i => by
    rw [← Circle.exp_arg (τ i.castSucc)]
    exact meridianSystem_castSucc_exp G i (s i)
  choose αT βT qT vT hqTlen hqTc hqT0 hqTmem hqTβ hqTI hqTs hqTv hqTe hqTsgn using fun i =>
    htun (π' i.castSucc) i (s i) ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
      (hscore i ▸ hmeet i.castSucc)
  -- the annulus
  set v₀ : ℝ := Int.fract (Complex.arg (τ (Fin.last t) : ℂ) / (2 * π)) with hv₀
  have hτlast : Circle.exp (2 * π * v₀) = τ (Fin.last t) := by
    rw [← Circle.exp_arg (τ (Fin.last t))]
    refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg (τ (Fin.last t) : ℂ) / (2 * π)⌋, ?_⟩
    rw [hv₀, Int.fract]
    push_cast
    field_simp
    ring
  have hlast : G.meridianSystem (Fin.last t) (τ (Fin.last t)) = F.torus (0, v₀) := by
    rw [← hτlast, meridianSystem_last_exp, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    rfl
  obtain ⟨u', hu'⟩ := hlast ▸ hmeet (Fin.last t)
  obtain ⟨αL, rfl⟩ := Circle.exp_surjective u'
  obtain ⟨Q, vQ, hQ, hvQ, hQe, hann⟩ := exists_annulus_arcs h hg (by rw [hg0]; positivity)
    (π' (Fin.last t)) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hu'
  choose βA qA hqAlen hqAc hqA0 hqAmem hqAβ hqApos hqAsgn using fun j : Fin a =>
    hann ((j : ℕ) + 1) (Nat.le_add_left 1 _) j.2
  -- the data of all coordinates
  set α : Fin (t + 1) → ℝ := Fin.snoc αT αL
  set φ : Fin (t + 1) → ℝ := Fin.snoc s (2 * π * v₀)
  set φ₀ : Fin (t + 1) → ℝ := Fin.snoc (fun _ => 0) (2 * π * g 0)
  set N : Fin a → Fin (t + 1) → ℤ := fun j => Fin.snoc (fun _ => 0) ((j : ℕ) + 1)
  set β : Fin a → Fin (t + 1) → ℝ := fun j => Fin.snoc βT (βA j)
  set γ : Fin a → Fin (t + 1) → ℝ := fun j =>
    Fin.snoc (fun i => (qT i (βT i)).1) (2 * π * (qA j (βA j)).1)
  set D : Fin (t + 1) → Set (ℝ × ℝ) := Fin.snoc (α := fun _ => Set (ℝ × ℝ))
    (fun _ => univ ×ˢ Ioo (-1) 1) (Ioo (-F.radius) F.radius ×ˢ univ)
  set Gk : Fin (t + 1) → ℝ × ℝ → S := Fin.snoc (α := fun _ => ℝ × ℝ → S) F.band F.torus
  set qa : Fin a → Fin (t + 1) → ℝ → ℝ × ℝ := fun j =>
    Fin.snoc (α := fun _ => ℝ → ℝ × ℝ) qT (qA j)
  set qb : Fin (t + 1) → ℝ → ℝ × ℝ := Fin.snoc (α := fun _ => ℝ → ℝ × ℝ)
    (fun _ r => (r, 0)) (fun r => (0, r / (2 * π)))
  set qc : Fin a → Fin (t + 1) → ℝ → ℝ × ℝ := fun j => Fin.snoc (α := fun _ => ℝ → ℝ × ℝ)
    (fun _ r => (r, ε * Real.sin r)) (fun r => (r / (2 * π), g (r / (2 * π)) + ((j : ℕ) + 1 : ℕ)))
  have hxe : SymmetricProductSpace.mk (fun k => G.meridianSystem k (Circle.exp (φ k))) = p := by
    refine Eq.trans (congrArg _ (funext fun k => ?_)) hτ
    refine congrArg _ ?_
    induction k using Fin.lastCases with
    | last => simpa only [φ, Fin.snoc_last] using hτlast
    | cast i => simpa only [φ, Fin.snoc_castSucc] using Circle.exp_arg (τ i.castSucc)
  have htop : ∀ M : Fin (t + 1) → ℤ, SymmetricProductSpace.mk
      (fun k => G.meridianSystem k (Circle.exp (φ₀ k + M k * (2 * π)))) = G.topFirst ε :=
    fun M => congrArg _ (funext fun k => by
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      induction k using Fin.lastCases with
      | last =>
        simp only [φ₀, Fin.snoc_last, meridianSystem_last_exp, hg0]
        rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      | cast i =>
        simp only [φ₀, Fin.snoc_castSucc, meridianSystem_castSucc_exp])
  have hmA : ∀ j k, ∀ r ∈ uIcc (α k) (β j k),
      qa j k r ∈ D k ∧ Gk k (qa j k r) = G.lower (π' k) (Circle.exp r) := fun j k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [α, β, qa, D, Gk, Fin.snoc_last]
      intro r hr
      obtain ⟨⟨h0, h1⟩, e, -⟩ := hqAmem j r hr
      exact ⟨⟨⟨by linarith, by linarith⟩, mem_univ _⟩, e.symm⟩
    | cast i =>
      simp only [α, β, qa, D, Gk, Fin.snoc_castSucc]
      intro r hr
      exact ⟨⟨mem_univ _, abs_lt.1 (hqTmem i r hr).1⟩, (hqTmem i r hr).2.1⟩
  have hmB : ∀ k r, qb k r ∈ D k ∧ Gk k (qb k r) = G.meridianSystem k (Circle.exp r) :=
    fun k r => by
    induction k using Fin.lastCases with
    | last =>
      simp only [qb, D, Gk, Fin.snoc_last]
      exact ⟨⟨⟨by linarith, hR⟩, mem_univ _⟩, (meridianSystem_last_exp G r).symm⟩
    | cast i =>
      simp only [qb, D, Gk, Fin.snoc_castSucc]
      exact ⟨⟨mem_univ _, by norm_num⟩, (meridianSystem_castSucc_exp G i r).symm⟩
  have hgamma : ∀ i, ∀ r ∈ uIcc (qT i (βT i)).1 0, |ε * Real.sin r| < 1 ∧
      (r ≠ 0 → Real.sin r ≠ 0) := fun i r hr => by
    have hI := (ordConnected_Ioo.uIcc_subset (hqTI i)
      ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩) hr
    refine ⟨?_, fun h0 e => h0 ((Real.sin_eq_zero_iff_of_lt_of_lt hI.1 hI.2).1 e)⟩
    rw [abs_mul, abs_of_pos hε]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one r)) hε1
  have hlevel : ∀ j : Fin a, ∀ r ∈ uIcc (2 * π * (qA j (βA j)).1) 0,
      r / (2 * π) ∈ Icc (0 : ℝ) (2 * w) := fun j r hr => by
    rw [uIcc_of_ge (by have := hqApos j; positivity)] at hr
    have h2 := (hqAmem j _ right_mem_uIcc).1.2
    refine ⟨div_nonneg hr.1 Real.two_pi_pos.le, ?_⟩
    rw [div_le_iff₀ Real.two_pi_pos]
    nlinarith [hr.2, Real.pi_pos]
  have hmC : ∀ j k, ∀ r ∈ uIcc (γ j k) 0,
      qc j k r ∈ D k ∧ Gk k (qc j k r) = G.middleSystem hε hε' k (Circle.exp r) := fun j k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [γ, qc, D, Gk, Fin.snoc_last]
      intro r hr
      obtain ⟨h0, h1⟩ := hlevel j r hr
      refine ⟨⟨⟨by linarith, by linarith⟩, mem_univ _⟩, ?_⟩
      rw [middleSystem_last_exp]
      exact F.torus_eq_of_sub ⟨0, by simp⟩ ⟨((j : ℕ) + 1 : ℕ), by
        simp only [hgdef]; push_cast; ring⟩
    | cast i =>
      simp only [γ, qc, D, Gk, Fin.snoc_castSucc]
      intro r hr
      exact ⟨⟨mem_univ _, abs_lt.1 (hgamma i r hr).1⟩,
        (middleSystem_castSucc_exp G hε hε' i r).symm⟩
  set φ' : Fin a → Fin (t + 1) → ℝ := fun j k => φ₀ k + N j k * (2 * π)
  have hax : ∀ j k, qa j k (α k) = qb k (φ k) := fun j k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [α, φ, qa, qb, Fin.snoc_last, hqA0,
        mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      rfl
    | cast i => simp only [α, φ, qa, qb, Fin.snoc_castSucc, hqT0]
  have hav : ∀ j k, qa j k (β j k) = qc j k (γ j k) := fun j k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [β, γ, qa, qc, Fin.snoc_last, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      exact Prod.ext rfl (hqAβ j)
    | cast i =>
      simp only [β, γ, qa, qc, Fin.snoc_castSucc]
      exact Prod.ext rfl (hqTβ i)
  have hbc : ∀ j k, qb k (φ' j k) = qc j k 0 := fun j k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [φ', φ₀, N, qb, qc, Fin.snoc_last, zero_div]
      refine Prod.ext rfl ?_
      push_cast
      field_simp
    | cast i => simp [φ', φ₀, N, qb, qc]
  have hDc : ∀ k, Convex ℝ (D k) ∧ ContinuousOn (Gk k) (D k) := fun k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [D, Gk, Fin.snoc_last]
      exact ⟨(convex_Ioo _ _).prod convex_univ, fun x hx => (F.torus_isLocalDiffeomorphAt x
        (hcr x (abs_lt.2 hx.1))).contMDiffAt.continuousAt.continuousWithinAt⟩
    | cast i =>
      simp only [D, Gk, Fin.snoc_castSucc]
      exact ⟨convex_univ.prod (convex_Ioo _ _), (F.isBand i).contMDiff.continuous.continuousOn⟩
  have hqbc : ∀ k, Continuous (qb k) := fun k => by
    induction k using Fin.lastCases <;> simp only [qb, Fin.snoc_last, Fin.snoc_castSucc] <;>
      fun_prop
  have hqcc : ∀ j k, Continuous (qc j k) := fun j k => by
    have := hg.contDiff.continuous
    induction k using Fin.lastCases <;> simp only [qc, Fin.snoc_last, Fin.snoc_castSucc] <;>
      fun_prop
  have hqac : ∀ j k, ContinuousOn (qa j k) (uIcc (α k) (β j k)) := fun j k => by
    induction k using Fin.lastCases with
    | last => simpa only [α, β, qa, Fin.snoc_last] using hqAc j
    | cast i => simpa only [α, β, qa, Fin.snoc_castSucc] using hqTc i
  have hd : 2 ≤ t + 1 ∨ (t + 1 = 1 ∧ t + 1 ≤ 1) := by omega
  -- the triangles
  choose u vb vc la lb lc hu hvc hvce hvb' hvbe hla' hlb' hlc' hsum using fun j =>
    exists_triangle_of_patches hT.1 hd (a := G.lower) (b := G.meridianSystem)
      (c := G.middleSystem hε hε') π' (fun k => (hDc k).1) (fun k => (hDc k).2) (hqac j)
      (fun k => (hqbc k).continuousOn) (fun k => (hqcc j k).continuousOn) (hmA j)
      (fun k r _ => hmB k r) (hmC j) (hax j) (hav j) (hbc j) hxe rfl (htop (N j))
  let pb₀ : Path p (G.topFirst ε) :=
    { toFun := fun r => SymmetricProductSpace.mk fun k =>
        G.meridianSystem k (Circle.exp ((1 - (r : ℝ)) * φ k + r * φ₀ k))
      continuous_toFun := SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
        (hlb.continuous k).comp (Circle.exp.continuous.comp (by fun_prop)))
      source' := by simpa using hxe
      target' := by simpa using htop 0 }
  have hopen : ∀ j k, ∀ r ∈ uIcc (α k) (β j k), r ≠ α k →
      G.lower (π' k) (Circle.exp r) ∉ circleSet G.meridianSystem := fun j k => by
    rw [show circleSet G.meridianSystem = circleSet F.meridianSystem from rfl,
      F.circleSet_meridianSystem]
    induction k using Fin.lastCases with
    | last =>
      simp only [α, β, Fin.snoc_last]
      intro r hr hne
      obtain ⟨⟨h0, h1⟩, e, hpos⟩ := hqAmem j r hr
      have hx : |(qA j r).1| < F.radius := by rw [abs_of_nonneg h0]; linarith
      show h.map (F.lower (π' (Fin.last t)) (Circle.exp r)) ∉ _
      rw [e]
      rintro (hm | ⟨v', hv'⟩)
      · obtain ⟨i, s', hs'⟩ := mem_iUnion.1 hm
        exact F.band_ne_torus i (s', 0) (by simp) _ (hcr _ hx) hs'
      · obtain ⟨⟨n, hn⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v') _ (hcr _ hx) hv'
        dsimp only at hn
        have h3 : |(n : ℝ)| < 1 := by rw [← hn, zero_sub, abs_neg]; linarith
        rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |n| < 1), Int.cast_zero, zero_sub,
          neg_eq_zero] at hn
        exact (hpos hne).ne' hn
    | cast i =>
      simp only [α, β, Fin.snoc_castSucc]
      intro r hr hne
      obtain ⟨h1, e, hpos⟩ := hqTmem i r hr
      rw [← e]
      rintro (hm | ⟨v', hv'⟩)
      · obtain ⟨i', s', hs'⟩ := mem_iUnion.1 hm
        obtain rfl := F.band_disjoint i' i _ _ (by simp) h1 hs'
        exact hpos hne ((F.isBand _).injective (s', 0) _ (by simp) h1 hs').1.symm
      · exact F.band_ne_torus i _ h1 _ (F.meridian_mem_cross v') hv'.symm
  refine ⟨_, φ, φ₀, pb₀, la, lb, lc, fun r => ⟨_, fun k => ⟨_, rfl⟩, rfl⟩, hla', hlc', hsum,
    fun j f => ?_, fun j => ?_⟩
  · have e := displacement_sub_displacement_of_turns hlb.continuous pb₀ (lb j) (N j)
      (φ := φ) (φ' := φ₀) (fun r => rfl) (hlb' j) f
    rw [Fin.sum_univ_castSucc] at e
    simp only [N, Fin.snoc_castSucc, Fin.snoc_last, zero_mul,
      Finset.sum_const_zero, zero_add] at e
    push_cast at e ⊢
    linarith
  -- the parameters beside the corners
  have hxb : ∀ k, G.lower (π' k) (Circle.exp (α k)) = G.meridianSystem k (Circle.exp (φ k)) :=
    fun k => by rw [← (hmA j k _ left_mem_uIcc).2, hax, (hmB k _).2]
  have hvb : ∀ k, G.lower (π' k) (Circle.exp (β j k)) =
      G.middleSystem hε hε' k (Circle.exp (γ j k)) :=
    fun k => by rw [← (hmA j k _ right_mem_uIcc).2, hav, (hmC j k _ left_mem_uIcc).2]
  have hyb : ∀ k, G.middleSystem hε hε' k (Circle.exp 0) =
      G.meridianSystem k (Circle.exp (φ' j k)) :=
    fun k => by rw [← (hmC j k _ right_mem_uIcc).2, ← hbc, (hmB k _).2]
  have hcb : ∀ k, ∀ r ∈ uIcc (γ j k) 0, r ≠ 0 →
      G.middleSystem hε hε' k (Circle.exp r) ∉ circleSet G.meridianSystem := fun k r hr hr0 => by
    rw [← (hmC j k r hr).2, show circleSet G.meridianSystem = circleSet F.meridianSystem from rfl,
      F.circleSet_meridianSystem]
    induction k using Fin.lastCases with
    | last =>
      simp only [γ, qc, Gk, Fin.snoc_last] at hr ⊢
      obtain ⟨h0, h1⟩ := hlevel j r hr
      have hx : |r / (2 * π)| < F.radius := by rw [abs_of_nonneg h0]; linarith
      rintro (hm | ⟨v', hv'⟩)
      · obtain ⟨i, s', hs'⟩ := mem_iUnion.1 hm
        exact F.band_ne_torus i (s', 0) (by simp) _ (hcr _ hx) hs'
      · obtain ⟨⟨n, hn⟩, -⟩ := F.torus_injective _ (F.meridian_mem_cross v') _ (hcr _ hx) hv'
        dsimp only at hn
        have h3 : |(n : ℝ)| < 1 := by rw [← hn, zero_sub, abs_neg]; linarith
        rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |n| < 1), Int.cast_zero, zero_sub,
          neg_eq_zero, div_eq_zero_iff] at hn
        exact hn.elim hr0 Real.two_pi_pos.ne'
    | cast i =>
      simp only [γ, qc, Gk, Fin.snoc_castSucc] at hr ⊢
      obtain ⟨h1, h2⟩ := hgamma i r hr
      rintro (hm | ⟨v', hv'⟩)
      · obtain ⟨i', s', hs'⟩ := mem_iUnion.1 hm
        obtain rfl := F.band_disjoint i' i _ _ (by simp) h1 hs'
        obtain ⟨h3, -⟩ := (F.isBand _).injective (s', 0) _ (by simp) h1 hs'
        exact h2 hr0 ((mul_eq_zero.1 h3.symm).resolve_left hε.ne')
      · exact F.band_ne_torus i _ h1 _ (F.meridian_mem_cross v') hv'.symm
  have hsign : ∀ k, 0 < (γ j k - 0) * (conj (velocity (G.middleSystem hε hε' k) (Circle.exp 0)) *
        velocity (G.meridianSystem k) (Circle.exp (φ' j k))).im ↔
      0 < (β j k - α k) * (conj (velocity (G.lower (π' k)) (Circle.exp (α k))) *
        velocity (G.meridianSystem k) (Circle.exp (φ k))).im := fun k => by
    induction k using Fin.lastCases with
    | last =>
      simp only [γ, β, α, φ, φ', φ₀, N, Fin.snoc_last]
      have hb : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ((0 : ℝ), r / (2 * π))) (0, 1 / (2 * π)) r :=
        fun r => (hasDerivAt_const r (0 : ℝ)).prodMk ((hasDerivAt_id r).div_const _)
      have hbe : ∀ r : ℝ, (fun θ => G.meridianSystem (Fin.last t) (Circle.exp θ)) =ᶠ[𝓝 r]
          F.torus ∘ fun r => ((0 : ℝ), r / (2 * π)) := fun r =>
        Eventually.of_forall fun θ => meridianSystem_last_exp G θ
      have hc' : HasDerivAt
          (fun r : ℝ => (r / (2 * π), g (r / (2 * π)) + (((j : ℕ) + 1 : ℕ) : ℝ)))
          (1 / (2 * π), deriv g ((0 : ℝ) / (2 * π)) * (1 / (2 * π))) 0 :=
        ((hasDerivAt_id (0 : ℝ)).div_const _).prodMk
          (((hg.contDiff.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
            ((hasDerivAt_id (0 : ℝ)).div_const (2 * π))).add_const _)
      have hce : (fun θ => G.middleSystem hε hε' (Fin.last t) (Circle.exp θ)) =ᶠ[𝓝 (0 : ℝ)]
          F.torus ∘ fun r => (r / (2 * π), g (r / (2 * π)) + (((j : ℕ) + 1 : ℕ) : ℝ)) :=
        Eventually.of_forall fun θ => (middleSystem_last_exp G hε hε' θ).trans
          (F.torus_eq_of_sub ⟨0, by simp⟩ ⟨-((j : ℕ) + 1 : ℕ), by
            simp only [hgdef]; push_cast; ring⟩)
      have hmd : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (0, y) := fun y =>
        (F.torus_isLocalDiffeomorphAt _ (F.meridian_mem_cross y)).mdifferentiableAt (by simp)
      obtain ⟨J, hJ, e₁⟩ := exists_im_velocity_mul_eq
        (hmd (g 0 + (((j : ℕ) + 1 : ℕ) : ℝ))) (F.torus_pos _ (F.meridian_mem_cross _))
        (hlc.contMDiff (Fin.last t)) (hlb.contMDiff (Fin.last t)) hc'
        (hb (2 * π * g 0 + (((j : ℕ) + 1 : ℤ) : ℝ) * (2 * π))) (by simp)
        (by ext <;> simp; field_simp) hce (hbe _)
      obtain ⟨J', hJ', e₂⟩ := exists_im_velocity_mul_eq (hmd v₀)
        (F.torus_pos _ (F.meridian_mem_cross _)) (hla.contMDiff (π' (Fin.last t)))
        (hlb.contMDiff (Fin.last t)) hvQ (hb (2 * π * v₀)) hQ (by ext <;> simp)
        hQe (hbe _)
      rw [e₁, e₂]
      refine iff_of_true ?_ ?_
      · have := hqApos j
        simp only [mul_zero, sub_zero]
        positivity
      · simp only [mul_zero, sub_zero]
        rw [show (βA j - αL) * (vQ.1 * (1 / (2 * π)) * J') =
          vQ.1 * (βA j - αL) * (1 / (2 * π)) * J' by ring]
        exact mul_pos (mul_pos (hqAsgn j) (by positivity)) hJ'
    | cast i =>
      simp only [γ, β, α, φ, φ', φ₀, N, Fin.snoc_castSucc, Int.cast_zero, zero_mul, add_zero]
      have hb : ∀ r : ℝ, HasDerivAt (fun r : ℝ => (r, (0 : ℝ))) (1, 0) r :=
        fun r => (hasDerivAt_id r).prodMk (hasDerivAt_const r (0 : ℝ))
      have hbe : ∀ r : ℝ, (fun θ => G.meridianSystem i.castSucc (Circle.exp θ)) =ᶠ[𝓝 r]
          F.band i ∘ fun r => (r, (0 : ℝ)) := fun r =>
        Eventually.of_forall fun θ => meridianSystem_castSucc_exp G i θ
      have hc' : HasDerivAt (fun r : ℝ => (r, ε * Real.sin r)) (1, ε * 1) 0 :=
        (hasDerivAt_id (0 : ℝ)).prodMk (by simpa using (Real.hasDerivAt_sin 0).const_mul ε)
      obtain ⟨J, hJ, e₁⟩ := exists_im_velocity_mul_eq
        (((F.isBand i).contMDiff (0, 0)).mdifferentiableAt (by simp))
        (F.band_pos i _ (by simp)) (hlc.contMDiff i.castSucc) (hlb.contMDiff i.castSucc) hc'
        (hb 0) (by simp) rfl (Eventually.of_forall fun θ => middleSystem_castSucc_exp G hε hε' i θ)
        (hbe _)
      obtain ⟨J', hJ', e₂⟩ := exists_im_velocity_mul_eq
        (((F.isBand i).contMDiff (s i, 0)).mdifferentiableAt (by simp))
        (F.band_pos i _ (by simp)) (hla.contMDiff (π' i.castSucc)) (hlb.contMDiff i.castSucc)
        (hqTv i) (hb (s i)) (hqT0 i) rfl (hqTe i) (hbe _)
      rw [e₁, e₂]
      simpa using sign_tunnel_iff (D := (vT i).2) hε hJ hJ' (hqTs i) (hqTsgn i)
  obtain ⟨δ, hδ, hdata⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0).and
    (exists_straddles hT π' hxb hvb hyb hcb hsign)).exists
  refine ⟨u j, vb j, vc j, π', α, β j, φ' j, fun k => α k - δ * (β j k - α k),
    fun k => α k + δ * (β j k - α k), fun k => β j k - δ * (β j k - α k),
    fun k => β j k + δ * (β j k - α k), fun k => 0 + δ * (γ j k - 0), hu j, hvc j, hvb' j,
    fun k => ?_, fun l r hr => ?_, fun r hr => ?_, hopen j,
    fun k => ⟨(hvbe j k).1, (hvbe j k).2, rfl⟩, fun k => ?_⟩
  · induction k using Fin.lastCases with
    | last => simpa only [α, β, Fin.snoc_last] using hqAlen j
    | cast l => simpa only [α, β, Fin.snoc_castSucc] using hqTlen l
  · simp only [α, β, Fin.snoc_castSucc] at hr
    exact ⟨qT l r, (hqTmem l r hr).1, (hqTmem l r hr).2.1⟩
  · simp only [α, β, Fin.snoc_last] at hr
    exact ⟨qA j r, (hqAmem j r hr).1, (hqAmem j r hr).2.1.symm⟩
  obtain ⟨c₁, c₂, c₃, s₁, s₂, d₁, d₂, e⟩ := hdata _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k
  rw [(hvce j k).1, (hvce j k).2]
  refine ⟨c₁, c₂, c₃, hxb k, hvb k, hyb k, s₁, s₂, d₁, d₂, e, ?_, ?_⟩ <;>
  · have hne : β j k - α k ≠ 0 := fun e0 => by simp [e0] at s₁
    rw [add_sub_cancel_left, mul_assoc]
    exact mul_pos hδ (mul_self_pos.2 hne)

end FloerTheory.NegativeDefinite

end
