/-
The parity of the index of a polygon is fixed by its vertices.
-/
import Canon.Lemmas.HeegaardFloer.MaslovParity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex

/-!
# The parity of the index of polygons

The torus of a family of curves has a direction and not only a line at each of its points, the
determinant of the velocities.  At a vertex the quotient of the directions of the two tori does
not depend on the frame, and along an edge the direction turns by half the turn of the edge.  So
two polygons with the same vertices have indices of one parity, and so do two classes of
triangles with the same vertices, whatever their domains.

## Main results

* `FloerAnalysis.Polygon.HasPolygonIndex.negOnePow_eq`: the parity, for two polygons.
* `FloerAnalysis.Polygon.negOnePow_eq_of_isTriangleIndex`: the parity, for two classes of
  triangles.
-/

noncomputable section

namespace FloerAnalysis.Polygon

open HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.TrivializationFamily
open Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Manifold Topology Real ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The factor of the determinant of the velocities that does not depend on the frame. -/
def velocityFactor (q : (Fin d → S) → X) (c : Fin d → Circle → S) (σ : Fin d → Circle) : ℂ :=
  (quotientDeriv q fun j => c j (σ j)).det * ∏ k, velocity (c k) (σ k)

variable [RiemannSurface S] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] [RiemannSurface S] in
/-- At a point of two tori the directions differ by a factor independent of the frame. -/
theorem direction_frameDet_change {c c' : Fin d → Circle → S} {σ σ' : Fin d → Circle}
    {A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (h : frameDet q c σ A ≠ 0) :
    direction (frameDet q c' σ' A) = direction (velocityFactor q c' σ') /
      direction (velocityFactor q c σ) * direction (frameDet q c σ A) := by
  have hK : direction (velocityFactor q c σ) ≠ 0 := by
    rw [frameDet_eq, ← velocityFactor] at h
    exact div_ne_zero (right_ne_zero_of_mul h) (by simpa using right_ne_zero_of_mul h)
  rw [frameDet_eq, frameDet_eq, ← velocityFactor, ← velocityFactor, direction_mul, direction_mul]
  field_simp

variable (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
/-- Along an edge the direction of the determinant turns by half the turn of the edge. -/
theorem direction_frameDet_edge {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : IsTrivialization u Ψ) {t₀ t₁ δ : ℝ} (ht : t₀ ≤ t₁)
    (hmem : ∀ s ∈ Icc t₀ t₁,
      diskExtension u (Complex.exp (s * I)) ∈ torus.model q fun k => range (c k))
    (hδ : HasEdgeTurn q c (fun s => diskExtension u (Complex.exp (s * I)))
      (fun s => Ψ (Complex.exp (s * I))) t₀ t₁ δ)
    {σ₀ σ₁ : Fin d → Circle} (h₀ : q (fun j => c j (σ₀ j)) = diskExtension u (Complex.exp (t₀ * I)))
    (h₁ : q (fun j => c j (σ₁ j)) = diskExtension u (Complex.exp (t₁ * I))) :
    frameDet q c σ₀ (Ψ (Complex.exp (t₀ * I))) ≠ 0 ∧
      direction (frameDet q c σ₁ (Ψ (Complex.exp (t₁ * I)))) =
        direction (frameDet q c σ₀ (Ψ (Complex.exp (t₀ * I)))) *
          Complex.exp (((δ / 2 : ℝ) : ℂ) * I) := by
  have hframe : IsFrameOn (fun p : ℝ × ℂ => diskExtension u p.2)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) (fun p => Ψ p.2) :=
    (isTrivialization_iff_isFrameOn.1 hΨ).pullback continuous_snd.continuousOn
      (fun p hp => hp.2) fun p _ => rfl
  obtain ⟨σ, hD, hσ⟩ := exists_frameDet_family hq hfib hbij hc
    (f := fun p : ℝ × ℂ => diskExtension u p.2)
    ((MultiplicityUnique.continuousOn_diskExtension u).comp continuous_snd.continuousOn
      fun p hp => hp.2) hframe (t₀ := t₀) (t₁ := t₁)
    (fun b hb => ⟨hb.1, mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩)
    fun b hb => hmem b.2 hb.2
  have hinj := (isClosedEmbedding_torus hq hfib hc).injective
  obtain ⟨σ', ϑ, hϑc, rfl, hϑ⟩ := hδ
  have hmem' : ∀ s ∈ Icc t₀ t₁, ((0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁ :=
    fun s hs => ⟨left_mem_Icc.2 zero_le_one, hs⟩
  have hE := MaslovParity.direction_eq_of_turn_lift ht
    (D := fun s => frameDet q c (σ (0, s)) (Ψ (Complex.exp (s * I))))
    (hD.comp (f := fun s : ℝ => ((0 : ℝ), s))
      (continuous_const.prodMk continuous_id).continuousOn hmem')
    (fun s hs => (hσ _ (hmem' s hs)).2) hϑc fun s hs => by
      rw [hinj ((hσ _ (hmem' s hs)).1.trans (hϑ s hs).1.symm)]
      exact (hϑ s hs).2.2
  have e₀ : σ (0, t₀) = σ₀ :=
    hinj ((hσ _ (hmem' _ (left_mem_Icc.2 ht))).1.trans h₀.symm)
  have e₁ : σ (0, t₁) = σ₁ :=
    hinj ((hσ _ (hmem' _ (right_mem_Icc.2 ht))).1.trans h₁.symm)
  have hne := (hσ _ (hmem' _ (left_mem_Icc.2 ht))).2
  simp only [e₀, e₁] at hE hne
  exact ⟨hne, hE⟩

include hq hfib hbij in
/-- **The parity of the index of a polygon is fixed by its vertices.** -/
theorem HasPolygonIndex.negOnePow_eq {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i < n, t i ≤ t (i + 1))
    (htn : t n = t 0 + 2 * π) {c : ℕ → Fin d → Circle → S} (hc : ∀ i ≤ n, IsCurveFamily (c i))
    (hcn : c n = c 0) {x : ℕ → X} {θ : ℕ → ℝ} {u v : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsPolygonMap q n t c x u) (hv : IsPolygonMap q n t c x v) {μ ν : ℤ}
    (hμ : HasPolygonIndex q n t c θ u μ) (hν : HasPolygonIndex q n t c θ v ν) :
    μ.negOnePow = ν.negOnePow := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at htn
  have hparam : ∀ {i : ℕ} {y : X}, y ∈ torus.model q (fun k => range (c i k)) →
      ∃ σ : Fin d → Circle, q (fun j => c i j (σ j)) = y := fun ⟨p, hp, hqp⟩ => by
    choose r hr using hp
    exact ⟨r, by rw [funext hr]; exact hqp⟩
  have hstart : ∀ i < n, ∃ σ : Fin d → Circle, q (fun j => c i j (σ j)) = x i := fun i hi =>
    hparam (hu.1 i hi.le ▸ hu.2 i hi (t i) (left_mem_Icc.2 (ht i hi)))
  have hend : ∀ i < n, ∃ σ : Fin d → Circle, q (fun j => c i j (σ j)) = x (i + 1) := fun i hi =>
    hparam (hu.1 (i + 1) hi ▸ hu.2 i hi (t (i + 1)) (right_mem_Icc.2 (ht i hi)))
  choose! σs hσs using hstart
  choose! σe hσe using hend
  set τ : ℕ → Fin d → Circle := fun i => if i < n then σs i else σs 0 with hτ
  set R : ℕ → ℂ := fun i => direction (velocityFactor q (c (i + 1)) (τ (i + 1))) /
    direction (velocityFactor q (c i) (σe i)) with hR
  have key : ∀ {w : C(closedBall (0 : ℂ) 1, X)} {m : ℤ}, IsPolygonMap q n t c x w →
      HasPolygonIndex q n t c θ w m →
        Complex.exp (((π * m : ℝ) : ℂ) * I) *
          (Complex.exp (((-(∑ i ∈ Finset.range n, θ i) / 2 : ℝ) : ℂ) * I) *
            ∏ i ∈ Finset.range n, R i) = 1 := by
    intro w m hw hm
    obtain ⟨Ψ, δ, hΨ, hδ, hsum⟩ := hm
    set D : ℕ → ℂ := fun i => direction (frameDet q (c i) (τ i) (Ψ (Complex.exp (t i * I))))
      with hD
    have step : ∀ i < n, frameDet q (c i) (τ i) (Ψ (Complex.exp (t i * I))) ≠ 0 ∧
        D (i + 1) = D i * (Complex.exp (((δ i / 2 : ℝ) : ℂ) * I) * R i) := fun i hi => by
      obtain ⟨hne, he⟩ := direction_frameDet_edge hq hfib hbij (hc i hi.le) hΨ (ht i hi)
        (hw.2 i hi) (hδ i hi)
        (σ₀ := τ i) (σ₁ := σe i)
        (by rw [hw.1 i hi.le]; simp only [hτ, if_pos hi]; exact hσs i hi)
        (by rw [hw.1 (i + 1) hi]; exact hσe i hi)
      refine ⟨hne, ?_⟩
      have hne' : frameDet q (c i) (σe i) (Ψ (Complex.exp (t (i + 1) * I))) ≠ 0 := by
        intro h0
        rw [h0] at he
        have : direction (0 : ℂ) = 0 := by simp [direction]
        rw [this] at he
        exact mul_ne_zero (div_ne_zero hne (by simpa using hne)) (Complex.exp_ne_zero _) he.symm
      simp only [hD, hR]
      rw [direction_frameDet_change (c' := c (i + 1)) (σ' := τ (i + 1)) hne', he]
      ring
    have hprod : ∀ m ≤ n, D m = D 0 *
        ((Complex.exp (((∑ i ∈ Finset.range m, δ i / 2 : ℝ) : ℂ) * I)) *
          ∏ i ∈ Finset.range m, R i) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [(step m hm).2, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ, Finset.prod_range_succ,
          Complex.ofReal_add, add_mul, Complex.exp_add]
        ring
    have hDn : D n = D 0 := by
      have hexp : Complex.exp (t n * I) = Complex.exp (t 0 * I) := by
        rw [htn, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
      simp only [hD, hτ, if_neg (lt_irrefl n), if_pos hn, hexp, hcn]
    have hD0 : D 0 ≠ 0 := div_ne_zero (step 0 hn).1 (by simpa using (step 0 hn).1)
    have h1 := hprod n le_rfl
    rw [hDn] at h1
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    refine mul_left_cancel₀ hD0 ?_
    rw [mul_one]
    refine Eq.trans ?_ h1.symm
    rw [show (π * m + -(∑ i ∈ Finset.range n, θ i) / 2) = ∑ i ∈ Finset.range n, δ i / 2 by
      rw [← Finset.sum_div]; linarith]
  have hu' := key hu hμ
  have hv' := key hv hν
  have hne : Complex.exp (((-(∑ i ∈ Finset.range n, θ i) / 2 : ℝ) : ℂ) * I) *
      ∏ i ∈ Finset.range n, R i ≠ 0 := right_ne_zero_of_mul_eq_one hu'
  have h := mul_right_cancel₀ hne (hu'.trans hv'.symm)
  have hexp : ∀ m : ℤ, Complex.exp (((π * m : ℝ) : ℂ) * I) = ((m.negOnePow : ℤ) : ℂ) := fun m => by
    rw [show ((π * m : ℝ) : ℂ) * I = m * ((π : ℂ) * I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, Int.cast_negOnePow ℂ]
  rw [hexp, hexp] at h
  exact Units.ext (Int.cast_injective h)

/-- **Two classes of triangles with the same vertices have indices of one parity.** -/
theorem negOnePow_eq_of_isTriangleIndex [Nonempty S] {a b c : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {x y v : SymmetricProductSpace S d}
    {ψ ψ' : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v} {μ μ' : ℤ}
    (h : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k)) ψ μ)
    (h' : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ' μ') :
    μ.negOnePow = μ'.negOnePow := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨u, hu, -, hμ⟩ := h
  obtain ⟨u', hu', -, hμ'⟩ := h'
  have hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1
      (SymmetricProductSpace.mk (S := S) (d := d)) := SymmetricProductSpace.contMDiff_mk
  obtain ⟨Θx, Θy, Θv, hx, hy, hv, -⟩ :=
    exists_triangleAngles hq SymmetricProductSpace.mk_eq_mk_iff ha hb hc hu
  have hbij := fun p hp => SymmetricProductSpace.bijective_mfderiv_mk (S := S) (d := d) (p := p) hp
  have hfam : ∀ i, IsCurveFamily (triangleFamilies a b c i)
    | 0 => ha
    | 1 => hc
    | 2 => hb
    | _ + 3 => ha
  exact (hasPolygonIndex_of_hasTriangleIndex hq SymmetricProductSpace.mk_eq_mk_iff hbij
      ha hb hc hab hbc hac hu hx hy hv hμ).negOnePow_eq hq SymmetricProductSpace.mk_eq_mk_iff
    hbij triangleTimes_le triangleTimes_three (fun i _ => hfam i) rfl
    (isPolygonMap_of_isWhitneyTriangle hu) (isPolygonMap_of_isWhitneyTriangle hu')
    (hasPolygonIndex_of_hasTriangleIndex hq SymmetricProductSpace.mk_eq_mk_iff hbij
      ha hb hc hab hbc hac hu' hx hy hv hμ')

end FloerAnalysis.Polygon

end
