/-
The Chern pairing of a member from four points in the bands of the first family.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.EulerField
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.DiagramValue
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.RegionPoints
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SectionShift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TransverseTriple

/-!
# The Chern pairing from band points

Choose a field which along each circle of the first family points upwards in its band.  The
pushes beside the ends of the arcs are then band points at opposite or equal small heights, and
the Euler term is that of a given tangent field, so the pairing is the indices and turns weighted
by the domain and its jumps plus the values at four band points in each coordinate.

## Main result

* `FloerTheory.NegativeDefinite.eventually_chern_band`: the formula.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField FloerAnalysis.Isotopy PoleDegree
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {z : S}

/-- **The Chern pairing from band points.**  For arcs as the pairing reads them, bands of the
first family with orientations `o` and a tangent field with indices and turns, the pairing is the
weighted indices and turns plus, in each coordinate, the values of the domain over `u₀`, below
`w₁` and above `w₀`, less that above `u₁`, at one small height. -/
theorem eventually_chern_band (h : IsPointedTriple a b c z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {vc : Fin d → ℝ → ℝ} (hvc : IsBoundaryLift c u (π / 2) π vc) {w : Fin d → ℝ}
    (hwb : ∀ l, ∀ t ∈ uIcc (vc l (π / 2)) (w l), c l (Circle.exp t) ∉ Manifold3.circleSet b)
    (hwa : ∀ l, ∀ t ∈ uIcc (w l) (vc l π), c l (Circle.exp t) ∉ Manifold3.circleSet a)
    (hwy : ∀ l, ∀ t ∈ uIcc (w l) (vc l π), t ≠ vc l π →
      c l (Circle.exp t) ∉ Manifold3.circleSet b)
    {i j : Fin d → Fin d} {α β φ φ' u₀ u₁ w₀ w₁ : Fin d → ℝ}
    (hxb : ∀ k, a (i k) (Circle.exp (α k)) = b (j k) (Circle.exp (φ k)))
    (hvb : ∀ k, a (i k) (Circle.exp (β k)) = c k (Circle.exp (vc k (π / 2))))
    (hyb : ∀ k, c k (Circle.exp (vc k π)) = b (j k) (Circle.exp (φ' k)))
    (hu₀₁ : ∀ k, (u₀ k - α k) * (u₁ k - α k) < 0) (hw₀₁ : ∀ k, (w₀ k - β k) * (w₁ k - β k) < 0)
    (hxarc : ∀ k, ∀ t ∈ uIcc (u₀ k) (u₁ k), t ≠ α k →
      a (i k) (Circle.exp t) ∉ Manifold3.circleSet b ∪ Manifold3.circleSet c)
    (hvarc : ∀ k, ∀ t ∈ uIcc (w₀ k) (w₁ k), t ≠ β k →
      a (i k) (Circle.exp t) ∉ Manifold3.circleSet b ∪ Manifold3.circleSet c)
    (hsign : ∀ k, 0 < (w k - vc k π) * (conj (velocity (c k) (Circle.exp (vc k π))) *
        velocity (b (j k)) (Circle.exp (φ' k))).im ↔
      0 < (u₁ k - α k) * (conj (velocity (a (i k)) (Circle.exp (α k))) *
        velocity (b (j k)) (Circle.exp (φ k))).im)
    -- the bands
    {Ga : Fin d → ℝ × ℝ → S} (hGa : ∀ l, IsBand (Ga l))
    (hGa₀ : ∀ l t, a l (Circle.exp t) = Ga l (t, 0)) {o : Fin d → ℤ}
    (hor : ∀ l t, 0 < (o l : ℝ) *
      (conj (bandDeriv (Ga l) (t, 0) (1, 0)) * bandDeriv (Ga l) (t, 0) (0, 1)).im)
    -- the field
    {ZY : Finset S} (hZY : ∀ q ∈ ZY, q ∈ offTriple a b c) {Y : S → ℂ}
    (hY : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (component Y φ) (φ.source \ ↑ZY))
    (hY0 : ∀ p ∉ ZY, Y p ≠ 0) {ind : S → ℤ}
    (hind : ∀ q ∈ ZY, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (ind q))
    {Ta Tb Tc : Fin d → ℤ}
    (hTa : ∀ l, Winds (fun θ => velocity (a l) (Circle.exp θ) / Y (a l (Circle.exp θ))) (Ta l))
    (hTb : ∀ l, Winds (fun θ => velocity (b l) (Circle.exp θ) / Y (b l (Circle.exp θ))) (Tb l))
    (hTc : ∀ l, Winds (fun θ => velocity (c l) (Circle.exp θ) / Y (c l (Circle.exp θ))) (Tc l))
    -- the domain
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) {l : ℤ}
    (hl : HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), l = ∑ q ∈ ZY, ind q * P q + ∑ k, ja k * Ta k + ∑ k, jb k * Tb k +
      ∑ k, jc k * Tc k + ∑ k, (P (Ga (i k) (u₀ k, r)) + P (Ga (i k) (w₁ k, -r)) +
        P (Ga (i k) (w₀ k, r)) - P (Ga (i k) (u₁ k, r))) := by
  classical
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hcross : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → Crosses g g' :=
    fun h' i j s t e h0 => h' i j s t e (by simp [crossingSign, h0])
  have hab := hcross h.2.2.2.2.1
  have hac := hcross h.2.2.2.2.2.1
  have hbc := hcross h.2.2.2.2.2.2.1
  have ho : ∀ k, (o k : ℝ) ≠ 0 := fun k hk => by simpa [hk] using hor k 0
  -- the field, the push and the section
  obtain ⟨V, hV, hPa, hPb, hPc⟩ := exists_transverse_triple ha hb hc hab hbc hac
    (fun i j k r s t e e' => (Set.ext_iff.1 h.2.2.2.2.2.2.2 (b j s)).1
      ⟨⟨mem_iUnion.2 ⟨i, r, e⟩, mem_iUnion.2 ⟨j, s, rfl⟩⟩, mem_iUnion.2 ⟨k, t, e'.symm⟩⟩)
    (sa := fun k => (o k : ℝ)) (sb := fun _ => 1) (sc := fun _ => 1) ho
    (fun _ => one_ne_zero) fun _ => one_ne_zero
  obtain ⟨Φ, hΦ⟩ := exists_push_of_hasCompactSupport hV (HasCompactSupport.of_compactSpace V)
  have hopen : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsOpen (⋃ k, range (e k))ᶜ :=
    fun he => (isClosed_iUnion_of_finite he.isClosed_range).isOpen_compl
  set C : Set S := (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) with hC
  have hCd : Dense Cᶜ := by
    rw [hC, compl_union, compl_union]
    exact (dense_compl_iUnion_range ha).inter_of_isOpen_left
      ((dense_compl_iUnion_range hb).inter_of_isOpen_left (dense_compl_iUnion_range hc)
        (hopen hb)) (hopen ha)
  obtain ⟨σ, Z, sgn, hσ, hzero, hsgn, hZC, -⟩ := exists_quarticSection_off hCd
  have hZoff : ∀ q ∈ Z, q ∈ offTriple a b c := fun q hq hq' =>
    hZC q hq (hq'.elim (fun h' => h'.elim Or.inl fun h'' => Or.inr (Or.inl h''))
      fun h' => Or.inr (Or.inr h'))
  have hval := eventually_chern_regions h hV hPa hPb hPc hΦ hσ hzero hsgn hZoff hu hvc hwb hwa
    hwy hxb hvb hyb hu₀₁ hw₀₁ hxarc hvarc hsign hP hl
  rw [eulerValue_eq_sum_of_field ha hb hc hab hac hbc hV hPa hPb hPc hσ hzero hsgn hZoff hZY hY
    hY0 hind hTa hTb hTc hP] at hval
  -- the pushes are band points
  have hconst : ∀ K : Set S, IsPreconnected K → K ⊆ ((⋃ k, range (a k)) ∪
      (Manifold3.circleSet b ∪ Manifold3.circleSet c))ᶜ → ∀ p ∈ K, ∀ q ∈ K, P p = P q :=
    fun K hK hKs p hp q hq => hP.1 q
      (fun hq' => hKs hq (by
        rcases hq' with (h' | h') | h'
        exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr h')]))
      p (hK.subset_connectedComponentIn hq (hKs.trans (compl_subset_compl.2 fun y hy => by
        rcases hy with (h' | h') | h'
        exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr h')])) hp)
  have hband : ∀ k t, a (i k) (Circle.exp t) ∉
      Manifold3.circleSet b ∪ Manifold3.circleSet c →
      ∀ᶠ r in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
        P (Ga (i k) (t, r.2)) = P (Φ r.1 (a (i k) (Circle.exp t))) ∧
          P (Ga (i k) (t, -r.2)) = P (Φ (-r.1) (a (i k) (Circle.exp t))) := fun k t ht => by
    simpa only [one_mul] using eventually_band_eq_push hΦ ha hPa
      ((isClosed_iUnion_of_finite hb.isClosed_range).union
        (isClosed_iUnion_of_finite hc.isClosed_range)) hconst ht (hGa (i k)) (hGa₀ (i k))
      (hor (i k) t) (σ := 1) (by rw [one_mul]; exact mul_self_pos.2 (ho _))
  have hne : ∀ {p q θ : ℝ}, (p - θ) * (q - θ) < 0 → p ≠ θ ∧ q ≠ θ := fun h =>
    ⟨fun e => by simp [e] at h, fun e => by simp [e] at h⟩
  have hall : ∀ᶠ r in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)), ∀ k,
      P (Ga (i k) (u₀ k, r.2)) + P (Ga (i k) (w₁ k, -r.2)) + P (Ga (i k) (w₀ k, r.2)) -
          P (Ga (i k) (u₁ k, r.2)) =
        P (Φ r.1 (a (i k) (Circle.exp (u₀ k)))) + P (Φ (-r.1) (a (i k) (Circle.exp (w₁ k)))) +
          P (Φ r.1 (a (i k) (Circle.exp (w₀ k)))) - P (Φ r.1 (a (i k) (Circle.exp (u₁ k)))) :=
    eventually_all.2 fun k => by
      filter_upwards [hband k _ (hxarc k _ left_mem_uIcc (hne (hu₀₁ k)).1),
        hband k _ (hxarc k _ right_mem_uIcc (hne (hu₀₁ k)).2),
        hband k _ (hvarc k _ left_mem_uIcc (hne (hw₀₁ k)).1),
        hband k _ (hvarc k _ right_mem_uIcc (hne (hw₀₁ k)).2)] with r e₁ e₂ e₃ e₄
      rw [e₁.1, e₂.1, e₃.1, e₄.2]
  obtain ⟨pa, hpa, pb, hpb, hpq⟩ := Filter.eventually_prod_iff.1 hall
  obtain ⟨s, hs, hsv⟩ := (hpa.and hval).exists
  filter_upwards [hpb] with r hr
  have e := hsv
  rw [← add_mul] at e
  have e' := mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) e
  rw [Finset.sum_congr rfl fun k _ => hpq hs hr k]
  have e'' : (4 * l : ℤ) = 4 * ∑ k, (P (Φ s (a (i k) (Circle.exp (u₀ k)))) +
      P (Φ (-s) (a (i k) (Circle.exp (w₁ k)))) + P (Φ s (a (i k) (Circle.exp (w₀ k)))) -
      P (Φ s (a (i k) (Circle.exp (u₁ k))))) + 4 * (∑ q ∈ ZY, ind q * P q + ∑ k, ja k * Ta k +
      ∑ k, jb k * Tb k + ∑ k, jc k * Tc k) := by exact_mod_cast e'
  linarith

end FloerTheory.NegativeDefinite

end
