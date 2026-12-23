/-
A closed curve which crosses all tori round the circles of a link once.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.LoopSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.ManyCrossings
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.TorusCollar
import Canon.Lemmas.FurtherProofs.TightWeb.Walls

/-!
# A curve that is odd on all tori

Let the exterior of a link with an even number of circles lie in a closed manifold such that the
tori round the circles have connected sides.  Then some closed curve crosses each of the tori once,
besides a given surface an odd number of times.

## Main result

* `FurtherProofs.TightWeb.IsInserted.exists_curve`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open InstantonFloer.Admissible PropertyP InstantonKnot

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [CompactSpace N] {n : ℕ} {L : Knot.Link (𝓡 3) N n} {T : Knot.Tube L}
  {oN : Manifold.Orientation (𝓡 3) N} {Z : Type} [TopologicalSpace Z] [ChartedSpace Space Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}
  {J : N → Z}

omit [CompactSpace Z] in
/-- **Loops through pairs of tori.**  The maps `θ` to the circle run round it in the collars of the
tori. -/
private theorem IsInserted.exists_loop (hJ : IsInserted T oN oZ J) {g : ℝ → ℝ} (hg : Continuous g)
    (hg2 : ∀ t, 2 ≤ t → g t = Real.pi ∧ g (-t) = -Real.pi) {θ : Fin n → Z → ℂ}
    (hθ : ∀ i p, θ i (torusCollar T J i p) = Complex.exp (g p.2 * Complex.I))
    (hθ' : ∀ i, ∀ z ∉ range (torusCollar T J i), θ i z = -1) (i j : Fin n) :
    ∃ c : ℝ → Z, IsClosedCurve univ c ∧
      ∀ k, HasDegree (θ k) c ((if k = i then 1 else 0) - if k = j then 1 else 0) := by
  have : LocallyPathConnectedSpace Z := ChartedSpace.locallyPathConnectedSpace Space Z
  have hA := (hJ.isClosed_image
    (by norm_num : (0 : ℝ) < 1 / 4)).isOpen_compl.isConnected_iff_isPathConnected.1
      hJ.isConnected_outside
  have hB := hJ.isOpen_inside.isConnected_iff_isPathConnected.1 hJ.isConnected_inside
  obtain ⟨a, ha, ha'⟩ := exists_collarRadius_eq
  have h0 : (2 * (0 : ℝ) - 1) * a = -a := by ring
  have h1 : (2 * (1 : ℝ) - 1) * a = a := by ring
  have hg3 (s : ℝ) (hs : 2 ≤ s) : Complex.exp (g s * Complex.I) = -1 := by
    rw [(hg2 s hs).1, Complex.exp_pi_mul_I]
  have hg4 (s : ℝ) (hs : 2 ≤ s) : Complex.exp (g (-s) * Complex.I) = -1 := by
    rw [(hg2 s hs).2, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg_one]
  refine exists_isClosedCurve_of_walls hA hB (E := θ) (fun k z hz => ?_) (fun k z hz => ?_)
    (r := fun k t => torusCollar T J k ((1, 1), (2 * t - 1) * a)) (fun k => ?_) (fun k => ?_)
    (fun k => ?_) (φ := fun t => (g ((2 * t - 1) * a) + Real.pi) / (2 * Real.pi)) (by fun_prop)
    ?_ ?_ (fun k t _ => ?_) (fun i k hik t _ => hθ' k _ ?_) i j
  · by_cases h : z ∈ range (torusCollar T J k)
    · obtain ⟨⟨⟨b, d⟩, s⟩, rfl⟩ := h
      rw [hθ, ← neg_neg s]
      refine hg4 _ (le_of_not_gt fun hs => hz (mem_image_of_mem J (?_ : 1 / 4 ≤ level T _)))
      have h1 := collarRadius_lt hs.le
      rw [collarRadius_neg] at h1
      rw [level_collarRadius]
      nlinarith
    · exact hθ' k z h
  · obtain ⟨y, hy, rfl⟩ := hz
    have hy' : 3 / 4 < level T y := hy
    by_cases h : J y ∈ range (torusCollar T J k)
    · obtain ⟨⟨⟨b, d⟩, s⟩, hp⟩ := h
      rw [← hp, hθ]
      refine hg3 s (le_of_not_gt fun hs => ?_)
      rw [← hJ.injOn (level_collarRadius_pos k _ d s) (lt_trans (by norm_num) hy') hp,
        level_collarRadius] at hy'
      nlinarith [collarRadius_lt hs.le, collarRadius_pos s]
    · exact hθ' k _ h
  · exact (hJ.isLocalDiffeomorph_torusCollar k).contMDiff.continuous.comp (by fun_prop)
  · rintro ⟨y, hy, hp⟩
    have hy' : 1 / 4 ≤ level T y := hy
    rw [hJ.injOn (lt_of_lt_of_le (by norm_num) hy') (level_collarRadius_pos k _ 1 _) hp,
      level_collarRadius, h0, collarRadius_neg, ha'] at hy'
    norm_num at hy'
  · refine mem_image_of_mem J (?_ : 3 / 4 < level T _)
    rw [level_collarRadius, h1, ha']
    norm_num
  · simp only [h0, (hg2 a ha).2, neg_add_cancel, zero_div]
  · simp only [h1, (hg2 a ha).1, ← two_mul]
    exact div_self (by positivity)
  · rw [hθ]
    push_cast
    rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, mul_neg_one, neg_neg]
  · rintro ⟨q, hq⟩
    exact hik (hJ.eq_of_torusCollar_eq hq).1.symm

/-- **A curve that crosses all tori once.**  The fibre of `η` over `1` is a surface outside the
tori, on which the curve `w₀`, also outside, is odd. -/
theorem IsInserted.exists_curve (hJ : IsInserted T oN oZ J) (hn : Even n) {η : Z → ℂ}
    (hη : IsCircleMap η) (hreg : ∀ z, η z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) η z ≠ 0)
    (hconn : IsConnected {z | η z = 1}) (hηJ : ∀ y, 0 < level T y → η (J y) ≠ 1) {w₀ : Set Z}
    (hw₀ : IsOdd w₀ η) (hw₀J : ∀ y, 0 < level T y → J y ∉ w₀) :
    ∃ w, IsTransverseCurve (𝓡 3) η w ∧ Odd (w ∩ {z | η z = 1}).ncard ∧
      ∀ i, ∀ᶠ r : ℝ in 𝓝 (5 / 4), ∀ (t : ℝ) (z : Circle),
        J (T i (t, r * z)) ∈ w ↔ Circle.exp t = 1 ∧ z = 1 := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨S, _, _, _, ⟨e⟩⟩ := GaugeAnalysis.Closure.exists_euclideanCopy (I := (𝓡 1).prod (𝓡 1))
    (n := 2) (by simp) (Circle × Circle)
  have : T2Space S := e.toHomeomorph.t2Space
  have : CompactSpace S := e.toHomeomorph.compactSpace
  have : ConnectedSpace S := e.toHomeomorph.surjective.connectedSpace e.continuous
  let u (i : Fin (m + m)) : S × ℝ → Z := torusCollar T J i ∘ Prod.map e.symm id
  have hur (i) : range (u i) = range (torusCollar T J i) :=
    (e.symm.surjective.prodMap Function.surjective_id).range_comp _
  have hu (i) : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (u i) := fun p =>
    ((e.symm.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph) p).comp
      _ _ (hJ.isLocalDiffeomorph_torusCollar i _)
  have hi (i) : Function.Injective (u i) := fun p q h =>
    (e.symm.injective.prodMap Function.injective_id) (hJ.eq_of_torusCollar_eq h).2
  obtain ⟨g, hg, hg2, hθ⟩ := exists_forall_isCollar Z S
  choose θ hθ1 hθ2 hθ3 hθ4 hθ5 using fun i => hθ (hu i) (hi i)
  have h4 (i) (p) : θ i (torusCollar T J i p) = Complex.exp (g p.2 * Complex.I) := by
    simpa [u] using hθ4 i (e p.1, p.2)
  have h5 (i) (z) (hz : z ∉ range (torusCollar T J i)) : θ i z = -1 := hθ5 i z (by rwa [hur])
  choose c hc hcθ using fun l : Fin m =>
    hJ.exists_loop hg hg2 h4 h5 (Fin.castAdd m l) (Fin.natAdd m l)
  choose d hd using fun l => exists_hasDegree (f := η) (c := c l)
    (hη.contMDiff.continuous.comp (hc l).continuous) (fun t => hη.norm_eq_one _) (hc l).periodic
  have hcd (i) : Odd (∑ l, ((if i = Fin.castAdd m l then 1 else 0) -
      if i = Fin.natAdd m l then (1 : ℤ) else 0)) := by
    have h (k l : Fin m) : Fin.castAdd m k ≠ Fin.natAdd m l := fun h =>
      Sum.inl_ne_inr (finSumFinEquiv.injective h)
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp [h, -Fin.natAdd_eq_addNat]
    · simp [(h _ _).symm, -Fin.natAdd_eq_addNat]
  obtain ⟨w, l, b, hb, hwη, hwθ⟩ : ∃ (w : Set Z) (l : ℕ) (b : Fin l → C^∞⟮𝓡 1, Circle; 𝓡 3, Z⟯),
      IsCircles w b ∧ IsOdd w η ∧ ∀ i, IsOdd w (θ i) := by
    by_cases h : Odd (∑ l, d l)
    · obtain ⟨w, l, b, hb, hw⟩ := exists_forall_isOdd_iff hc
      exact ⟨w, l, b, hb, (hw hη hd).2 h, fun i => (hw (hθ1 i) fun l => hcθ l i).2 (hcd i)⟩
    · obtain ⟨n', c', m', hc', hm', ho'⟩ := hw₀
      have hcc : ∀ k, IsClosedCurve univ
          (Fin.append c (fun k t => c' k (Circle.exp (2 * Real.pi * t))) k) := by
        refine Fin.addCases (fun k => ?_) fun k => ?_
        · simpa using hc k
        · simpa using ⟨continuous_circle (c' k), periodic_circle (c' k), fun _ => mem_univ _⟩
      obtain ⟨w, l, b, hb, hw⟩ := exists_forall_isOdd_iff hcc
      refine ⟨w, l, b, hb, (hw hη (d := Fin.append d m') ?_).2 ?_, fun i => (hw (hθ1 i)
        (d := Fin.append (fun l => (if i = Fin.castAdd m l then 1 else 0) -
          if i = Fin.natAdd m l then (1 : ℤ) else 0) 0) ?_).2 ?_⟩
      · refine Fin.addCases (fun k => ?_) fun k => ?_
        · simpa using hd k
        · simpa using hm' k
      · rw [Fin.sum_univ_add]
        simpa using (Int.not_odd_iff_even.1 h).add_odd ho'
      · refine Fin.addCases (fun k => ?_) fun k => ?_
        · simpa using hcθ k i
        · simp only [Fin.append_right, Pi.zero_apply]
          refine ⟨fun _ => 1 / 2, continuous_const, fun _ => by simp, fun t => ?_⟩
          rw [h5 i _ fun h => ?_, ← Complex.exp_pi_mul_I]
          · push_cast
            ring_nf
          · obtain ⟨y, hy, h'⟩ := hJ.exists_of_mem_closure (subset_closure h)
            exact hw₀J y hy (h' ▸ hc'.mem k _)
      · rw [Fin.sum_univ_add]
        simpa using hcd i
  have hdis : Pairwise fun i j => Disjoint (range (u i)) (range (u j)) := fun i j hij => by
    refine disjoint_iff_forall_ne.2 ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ h
    exact hij (hJ.eq_of_torusCollar_eq h).1
  have hηu (i) : ∀ z ∈ closure (range (u i)), η z ≠ 1 := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hJ.exists_of_mem_closure (hur i ▸ hz)
    exact hηJ y hy
  obtain ⟨v, hv, hvη, hvu⟩ := exists_single_crossings oZ hu hi hdis hθ1
    (fun i => isDual_of_isCollar_self (hθ1 i) (hθ2 i)) hη hreg hconn hηu hb hwη hwθ (e (1, 1))
  refine ⟨v, hv, hvη, fun i => ?_⟩
  rw [← map_collarRadius]
  refine mem_of_superset (image_mem_map (hvu i)) ?_
  rintro _ ⟨s, hs, rfl⟩ t z
  have h6 : u i (e (Circle.exp t, z), s) = J (T i (t, collarRadius s * z)) :=
    (congrArg (fun q => torusCollar T J i (q, s)) (e.symm_apply_apply _)).trans
      (torusCollar_exp i t z s)
  rw [← h6, hs]
  exact e.injective.eq_iff.trans Prod.mk_inj

end FurtherProofs.TightWeb

end
