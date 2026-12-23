/-
The map to the circle that labels the generators of the diagrams of surgeries.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.ComplementCircleMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.BruschlinskySurgery
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# Maps to the circle on the surfaces of surgery diagrams

On the complement of a knot in the three-sphere a map to the circle winds once about the meridian
of a positively oriented zero-framed tube and not at all along its parallel, so `p` times along a
closed curve of the torus that goes `p` times round the meridian.  A map to the circle on a
compact surface whose degree is zero on some disjoint circles can be changed, without changing
any degree, to be `1` on all of them.  Together these give the map that labels the generators of
the diagrams of the surgeries.

## Main results

* `FloerAnalysis.Surgery.exists_circleMap_eq_one`: making a map equal to `1` on circles.
* `FloerAnalysis.Surgery.degree_comp_eq_zero_of_disc`: degree zero round a disc.
* `FloerAnalysis.Surgery.exists_circleMap_degree_tube`: the map on the complement of a knot.
-/

open Set Function Topology Metric Bruschlinsky FurtherProofs.RationalSurgery.Bruschlinsky
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S]

/-- A map to the circle has degree zero round the boundary of a disc in its domain. -/
theorem degree_comp_eq_zero_of_disc (u : C(S, Circle)) {c : C(Circle, S)}
    {D : C(closedBall (0 : ℂ) 1, S)}
    (h : ∀ (x : closedBall (0 : ℂ) 1) (v : Circle), (x : ℂ) = v → D x = c v) :
    Circle.degree (u.comp c) = 0 := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let e : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  rw [show c = D.comp e from ContinuousMap.ext fun v => (h (e v) v rfl).symm]
  exact isNull_iff_degree_eq_zero.1 ((isNull_of_contractibleSpace (u.comp D)).comp e)

/-- **A map with degree zero on disjoint circles can be made `1` on them.**  On a compact
Hausdorff space the new map differs from the old one by a map with a logarithm, so it has the
same degree on every closed curve. -/
theorem exists_circleMap_eq_one [T2Space S] [CompactSpace S] {ι : Type*} [Finite ι]
    (u : C(S, Circle)) (a : ι → C(Circle, S)) (ha : ∀ i, Injective (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (h0 : ∀ i, Circle.degree (u.comp (a i)) = 0) :
    ∃ f : C(S, Circle), (∀ i v, f (a i v) = 1) ∧
      ∀ c : C(Circle, S), Circle.degree (f.comp c) = Circle.degree (u.comp c) := by
  classical
  choose L hL using fun i => isNull_iff_degree_eq_zero.2 (h0 i)
  have : Fintype ι := Fintype.ofFinite ι
  set U : Set S := ⋃ i, range (a i) with hU
  have hcl : ∀ i, IsClosedEmbedding (a i) := fun i => (a i).continuous.isClosedEmbedding (ha i)
  -- the logarithms on the union of the circles
  let g : S → ℝ := fun x => ∑ i, if h : x ∈ range (a i) then
    L i ((hcl i).isEmbedding.toHomeomorph.symm ⟨x, h⟩) else 0
  have hg : ∀ i v, g (a i v) = L i v := fun i v => by
    rw [show g (a i v) = _ from Finset.sum_eq_single i (fun j _ hji => dif_neg fun hmem =>
      disjoint_left.1 (hd hji) hmem (mem_range_self v)) (by simp), dif_pos (mem_range_self v)]
    congr 1
    exact (hcl i).isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)
  have hgc : ContinuousOn g U := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => (hcl i).isClosed_range)
      fun i => ?_
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((L i).continuous.comp
      (hcl i).isEmbedding.toHomeomorph.symm.continuous).congr fun x => ?_
    obtain ⟨x, v, rfl⟩ := x
    exact (congrArg (L i)
      ((hcl i).isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl))).trans (hg i v).symm
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension
    (isClosed_iUnion_of_finite fun i => (hcl i).isClosed_range).isClosedEmbedding_subtypeVal
    (⟨U.domRestrict g, continuousOn_iff_continuous_domRestrict.1 hgc⟩ : C(U, ℝ))
  let ω : C(S, Circle) := ⟨fun x => Circle.exp (-G x), by fun_prop⟩
  refine ⟨u * ω, fun i v => ?_, fun c => ?_⟩
  · have hv : G (a i v) = L i v :=
      (DFunLike.congr_fun hG ⟨a i v, mem_iUnion.2 ⟨i, mem_range_self v⟩⟩).trans (hg i v)
    have hu : u (a i v) = Circle.exp (L i v) := hL i v
    simp [ω, hv, hu, Circle.exp_neg]
  · rw [show (u * ω).comp c = u.comp c * ω.comp c from rfl, Circle.degree_mul,
      isNull_iff_degree_eq_zero.1 (⟨(-G).comp c, fun _ => rfl⟩ : IsNull (ω.comp c)), add_zero]

/-- **The map to the circle of a knot in the three-sphere.**  For a positively oriented
zero-framed tube it has degree `p` on every closed curve of the punctured tube that goes `p`
times round the meridian, however often it runs along the knot. -/
theorem exists_circleMap_degree_tube (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    1) (T : Knot.Tube K)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed) :
    ∃ u : C(↥K.complement, Circle),
      ∀ (c : C(Circle, ↥K.complement)) (A B R : ℝ → ℝ) (p q : ℤ), Continuous A → Continuous B →
        Continuous R → (∀ s, 0 < R s) → (∀ s, R (s + 2 * π) = R s) →
        (∀ s, A (s + 2 * π) = A s + q * (2 * π)) → (∀ s, B (s + 2 * π) = B s + p * (2 * π)) →
        (∀ s, (c (Circle.exp s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          T 0 (A s, R s * Complex.exp (B s * Complex.I))) →
        Circle.degree (u.comp c) = p := by
  obtain ⟨u, -, hu⟩ := K.exists_circle_map_complement
  refine ⟨u, ?_⟩
  let P : C(ℝ × ℝ × ℝ, ↥K.complement) :=
    ⟨fun x => ⟨T 0 (x.1, Real.exp x.2.2 * Complex.exp (x.2.1 * Complex.I)),
      T.mem_complement 0 _ (mul_ne_zero (by exact_mod_cast (Real.exp_ne_zero _))
        (Complex.exp_ne_zero _))⟩,
      ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  obtain ⟨L, hL⟩ := isNull_of_contractibleSpace (u.comp P)
  -- periods of the logarithm
  have hper : ∀ (v : ℝ × ℝ × ℝ) (k : ℤ), (∀ x, P (x + v) = P x) →
      L v = L 0 + k * (2 * π) → ∀ x, L (x + v) = L x + k * (2 * π) := fun v k hv h0 x => by
    obtain ⟨d, -, hd⟩ := exists_sub_eq_of_isPreconnected (S := (univ : Set (ℝ × ℝ × ℝ)))
      isPreconnected_univ (F := fun x => L (x + v)) (G := L) (by fun_prop) (by fun_prop)
      fun x _ => by rw [← hL, ← hL]; exact congrArg u (hv x)
    have h1 := hd x (mem_univ _)
    have h2 := hd 0 (mem_univ _)
    rw [zero_add, h0] at h2
    linarith
  have hP₁ : ∀ x, P (x + (2 * π, 0, 0)) = P x := fun x => Subtype.ext (by
    simp only [P, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, add_zero]
    exact T.periodic 0 _ _)
  have hP₂ : ∀ x, P (x + (0, 2 * π, 0)) = P x := fun x => Subtype.ext (by
    simp only [P, ContinuousMap.coe_mk, Prod.fst_add, Prod.snd_add, add_zero]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  have hpt : ∀ (q p : ℤ) (t : unitInterval),
      Circle.exp (L (q * (2 * π * t), p * (2 * π * t), 0)) = u (T.torusLoop 0 p q t) :=
    fun q p t => (hL _).symm.trans (congrArg u (Subtype.ext (by
      simp [P, Knot.Tube.torusLoop])))
  have hk : ∀ (q p k : ℤ), Circle.fundamentalGroupEquiv (u (T.basePoint 0))
      (FundamentalGroup.map u (T.basePoint 0)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 p q)))) =
        Multiplicative.ofAdd k →
      L (q * (2 * π), p * (2 * π), 0) = L 0 + k * (2 * π) := fun q p k h => by
    have := (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.torusLoop 0 p q).map u.continuous)
      ⟨fun t => L (q * (2 * π * t), p * (2 * π * t), 0), by fun_prop⟩ (hpt q p) k).1 h
    simpa [Prod.mk_eq_zero, ← Prod.mk_zero_zero] using this
  -- the meridian
  have hm : L (0, 2 * π, 0) = L 0 + (1 : ℤ) * (2 * π) := by
    have := hk 0 1 1 (hu (T.basePoint 0) (T.meridianClass 0)
      ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩)
    simpa using this
  -- the parallel
  have hl : L (2 * π, 0, 0) = L 0 + (0 : ℤ) * (2 * π) := by
    let j : C(↥(range (K 0))ᶜ, ↥K.complement) := ⟨fun x => ⟨x, (K.mem_complement x.1).2
      fun i t h => x.2 ⟨t, by rw [Subsingleton.elim i 0] at h; exact h⟩⟩,
      continuous_subtype_val.subtype_mk _⟩
    have h1 : loopDegree (T.framingBase 0) (u.comp j)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0))) =
          Multiplicative.ofAdd 0 := by
      rw [← Abelianization.lift_apply_of (loopDegree (T.framingBase 0) (u.comp j)),
        show Abelianization.of _ = 1 from hz 0, map_one]
      rfl
    have := (Circle.fundamentalGroupEquiv_apply_eq_iff
      ((T.parallelLoop 0).map (u.comp j).continuous)
      ⟨fun t => L (2 * π * t, 0, 0), by fun_prop⟩ (fun t => (hL _).symm.trans
        (congrArg u (Subtype.ext (by simp [P, j, Knot.Tube.parallelLoop])))) 0).1 h1
    simpa [← Prod.mk_zero_zero] using this
  intro c A B R p q hA hB hR hR0 hRp hAp hBp hc
  -- the degree is read off the logarithm along the curve
  have hshift : ∀ x : ℝ × ℝ × ℝ,
      L (x + (q * (2 * π), p * (2 * π), 0)) = L x + p * (2 * π) := by
    have key : ∀ (v : ℝ × ℝ × ℝ) (k n : ℤ), (∀ x, L (x + v) = L x + k * (2 * π)) →
        ∀ x, L (x + (n : ℝ) • v) = L x + n * k * (2 * π) := fun v k n hv x => by
      have hp : Periodic (fun t : ℝ => L (x + t • v) - t * (k * (2 * π))) 1 := fun t => by
        simp only [add_smul, one_smul, ← add_assoc, hv]
        ring
      have := (hp.int_mul n) 0
      simp only [zero_add, mul_one, zero_smul, add_zero, zero_mul, sub_zero] at this
      linarith
    intro x
    have e : x + (q * (2 * π), p * (2 * π), 0) =
        x + (q : ℝ) • (2 * π, (0 : ℝ), (0 : ℝ)) + (p : ℝ) • ((0 : ℝ), 2 * π, (0 : ℝ)) := by
      ext <;> simp
    rw [e, key _ 1 p (hper _ 1 hP₂ hm), key _ 0 q (hper _ 0 hP₁ hl)]
    push_cast
    ring
  refine Circle.degree_eq_of_lift (F := fun s => L (A s, B s, Real.log (R s)))
    (by fun_prop (disch := exact fun s => (hR0 s).ne')) (fun s => ?_) (t := 0) ?_
  · refine (hL _).symm.trans (congrArg u (Subtype.ext ?_))
    rw [hc]
    simp [P, -Complex.ofReal_exp, Real.exp_log (hR0 s)]
  · simp only [zero_add]
    have := hshift (A 0, B 0, Real.log (R 0))
    simp only [Prod.mk_add_mk, add_zero] at this
    have h2 := hAp 0
    have h3 := hBp 0
    have h4 := hRp 0
    rw [zero_add] at h2 h3 h4
    rwa [h2, h3, h4]

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
