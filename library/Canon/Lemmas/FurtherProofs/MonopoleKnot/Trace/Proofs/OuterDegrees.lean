/-
The values of the first Chern class on the boundaries of the tubes in a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ray
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Degrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Fields
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Flux
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Tubes
import Canon.Lemmas.SeibergWitten.DegreeConj

/-!
# Values on the boundaries of tubes

The part of the cylinder over a three-manifold outside two tubes has the product of the surface and
the circle as the slice of two of its ends.  There the first Chern class of a spin-c structure has
the same value on the surface as on its copy in the three-manifold, far down: a strip over the copy
leads from there to the tube.

## Main result

* `FurtherProofs.MonopoleKnot.TubeCut.IsOuter.sum_degree_eq`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Real SeibergWitten
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

section EndOf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {K : FramedSlice} {ε : ℝ}

/-- A spin-c structure on an end is that of a vector field. -/
private theorem exists_hasField (s : SpincStructure T) (c : K.EndOf T ε) :
    ∃ v, s.bundle.HasField c.map v :=
  s.bundle.exists_hasField (O := {r | 0 < ε * r})
    ⟨fun x hx y hy z hz => by
      rcases le_total 0 ε with h | h
      · exact (show 0 < ε * x from hx).trans_le (mul_le_mul_of_nonneg_left hz.1 h)
      · exact (show 0 < ε * y from hy).trans_le (mul_le_mul_of_nonpos_left hz.2 h)⟩
    (ext fun p => (c.mem_source_map p).trans (and_iff_left (mem_univ _)).symm)
    (s.isIdentification_frame c.isIdentification)

omit [FiniteDimensional ℝ E] in
/-- The values of a map to the circle on an end. -/
private theorem isCircleMap_of_end (c : K.EndOf T ε) (hε : ε ≠ 0) {Θ : M → ℂ}
    (hΘ : ContMDiff I 𝓘(ℝ, ℂ) ∞ Θ) (h1 : ∀ x, ‖Θ x‖ = 1) {η : K.Slice → ℂ}
    (h : ∀ p : ℝ × K.Slice, 0 < ε * p.1 → Θ (c.map p) = η p.2) : IsCircleMap η := by
  have h2 : 0 < ε * ε := mul_self_pos.2 hε
  refine ⟨?_, fun y => (congrArg norm (h (ε, y) h2)).symm.trans (h1 _)⟩
  refine (hΘ.comp (contMDiffOn_univ.1 (c.isIdentification.contMDiffOn.comp
    (contMDiff_const (c := ε).prodMk contMDiff_id).contMDiffOn fun y _ =>
      (c.mem_source_map _).2 h2))).congr fun y => (h (ε, y) h2).symm

private theorem degree_one {o : Manifold.Orientation (𝓡 3) K.Slice}
    {v : (y : K.Slice) → TangentSpace (𝓡 3) y} :
    IsTuraevClass.degree o K.isLocalFrameOn (fun _ => 1) v = 0 := by
  have h := degree_conj o K.isLocalFrameOn (θ := fun _ => 1) contMDiff_const v
  simp only [map_one] at h
  linarith

end EndOf

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  (hΨ : IsCrossing oS o o' u v Ψ)
  {K : FramedSlice} {oK : Manifold.Orientation (𝓡 3) K.Slice} (hK : K.metric.IsOriented oK)
  {q : S × ℝ → K.Slice} {e : K.Slice ≃ₜ S × Circle}
  (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * π * x))))
  {m : ℕ} {N : Fin m → FramedSlice} {a : ∀ i, (N i).Slice → Y} (ha : IsDivision o a)
  {oN : ∀ i, Manifold.Orientation (𝓡 3) (N i).Slice}
  (hN : ∀ i, (N i).metric.IsOriented (oN i)) {t : TubeCut o u K e}

omit [CompactSpace S] [IsManifold (𝓡 2) ∞ S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
include he in
/-- The map `θ` is the inverse of the second coordinate. -/
private theorem snd_eq_conj {θ : K.Slice → ℂ}
    (hθ : ∀ s x, θ (q (s, x)) = Complex.exp (2 * π * x * .I)) (y : K.Slice) :
    ((e y).2 : ℂ) = conj (θ y) := by
  have h1 : q ((e y).1, -(Complex.arg (e y).2 / (2 * π))) = y := e.injective <| by
    rw [he]
    refine Prod.ext rfl ?_
    rw [show -(2 * π * -(Complex.arg (e y).2 / (2 * π))) = Complex.arg (e y).2 by field_simp,
      Circle.exp_arg]
  conv_rhs => rw [← h1, hθ, ← Complex.exp_conj]
  conv_lhs => rw [← h1, he, Circle.coe_exp]
  congr 1
  simp [Complex.conj_ofNat]

/-- The values at the ends if the map is `1` on the outgoing ends but the first. -/
private theorem add_sum_degree_eq (hK : K.metric.IsOriented oK)
    (hN : ∀ i, (N i).metric.IsOriented (oN i)) {L : Bordism (Fin.cons K N) (Fin.cons K N)}
    {s : SpincStructure L.frame} {z z' : (y : K.Slice) → TangentSpace (𝓡 3) y}
    {w : ∀ i, (y : (N i).Slice) → TangentSpace (𝓡 3) y}
    (hz : s.bundle.HasField (Y := K) (L.incoming 0).map z)
    (hz' : s.bundle.HasField (Y := K) (L.outgoing 0).map z')
    (hw : ∀ i, s.bundle.HasField (Y := N i) (L.incoming i.succ).map (w i))
    {Θ : L.Space → ℂ} (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ Θ) (h1 : ∀ x, ‖Θ x‖ = 1)
    {η η' : K.Slice → ℂ} {ζ : ∀ i, (N i).Slice → ℂ}
    (hη : ∀ p : ℝ × K.Slice, p.1 < 0 → Θ ((L.incoming 0).map p) = η p.2)
    (hη' : ∀ p : ℝ × K.Slice, 0 < p.1 → Θ ((L.outgoing 0).map p) = η' p.2)
    (hζ : ∀ i (p : ℝ × (N i).Slice), p.1 < 0 → Θ ((L.incoming i.succ).map p) = ζ i p.2)
    (hζ' : ∀ i (p : ℝ × (N i).Slice), 0 < p.1 → Θ ((L.outgoing i.succ).map p) = 1) :
    IsTuraevClass.degree oK K.isLocalFrameOn η z +
        ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (ζ i) (w i) =
      IsTuraevClass.degree oK K.isLocalFrameOn η' z' := by
  choose w' hw' using fun i => exists_hasField (K := N i) s (L.outgoing i.succ)
  have h := Bordism.sum_degree_eq (X := L) (S := s) (v := Fin.cases z w) (w := Fin.cases z' w')
    (Fin.cases hz hw) (Fin.cases hz' hw') hΘ h1 (η := Fin.cases η ζ)
    (ζ := Fin.cases η' fun i _ => 1) (r := 0)
    (Fin.cases (fun p hp => hη p (by simpa using hp)) fun i p hp => hζ i p (by simpa using hp))
    (Fin.cases hη' hζ') (o := Fin.cases oK oN) (o' := Fin.cases oK oN) (Fin.cases hK hN)
    (Fin.cases hK hN)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
  exact h.trans ((congrArg _ (Finset.sum_eq_zero fun i _ => degree_one)).trans (add_zero _))

include hΨ hK he ha hN in
/-- **The degrees on the ends of the tubes.** -/
theorem TubeCut.IsOuter.sum_degree_eq {L : Bordism (Fin.cons K N) (Fin.cons K N)}
    (hL : t.IsOuter a L) {s : SpincStructure L.frame}
    {w : ∀ i, (y : (N i).Slice) → TangentSpace (𝓡 3) y}
    (hw : ∀ i, s.bundle.HasField (Y := N i) (L.incoming i.succ).map (w i)) {b : Bool} {D : Y → ℂ}
    (hD : IsCircleMap D) (hDu : IsDual D fun p : S × ℝ => u (copy b p.1, p.2))
    {θ : K.Slice → ℂ} (hθ : IsCircleMap θ)
    (hθq : ∀ s x, θ (q (s, x)) = Complex.exp (2 * π * x * .I))
    {z : (y : K.Slice) → TangentSpace (𝓡 3) y}
    (hz : s.bundle.HasField (Y := K)
      (bif b then (L.incoming 0).map else (L.outgoing 0).map) z) :
    ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => D (a i y)) (w i) =
      IsTuraevClass.degree oK K.isLocalFrameOn θ z := by
  obtain ⟨f, hf⟩ := hL
  obtain ⟨Θ, g, k, hΘ, hΘ1, hlate, hearly, hg, hgD, hk, hΘk, hΘb⟩ := hΨ.exists_ray b
  have hout (x : L.Space) : f x ∉ slits (collarTube u) := fun h =>
    disjoint_left.1 t.isCut.disjoint ((t.mem_inner_iff _).2 (.inl h))
      (hf.target_eq ▸ f.map_source (hf.source_eq ▸ mem_univ x))
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun x => Θ (f x) :=
    contMDiffOn_univ.1 (hΘ.comp (hf.source_eq ▸ hf.contMDiffOn) fun x _ => hout x)
  have hs1 (x) : ‖Θ (f x)‖ = 1 := hΘ1 _ (hout x)
  have htube {r τ : ℝ} (hr : 0 < r) (hτ : τ = (1 + r)⁻¹ / 2) (c : Circle) (x : S) :
      Θ (collarTube u (copy b x, fold ((exp (2 * π * (τ + 2)) : ℝ) * c))) =
        c * Complex.exp (k c * .I) := by
    have h1 : 0 < (1 + r)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (1 + r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h3 : ‖((exp (2 * π * (τ + 2)) : ℝ) : ℂ) * c‖ = exp (2 * π * (τ + 2)) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
    rw [hΘk _ _ (by rw [h3, one_lt_exp_iff, hτ]; positivity) ?_, direction_real_mul (exp_pos _)]
    rw [h3, exp_lt_exp, show 6 * π = 2 * π * 3 by ring]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  let η (y : K.Slice) : ℂ := bif b then (e y).2 * Complex.exp (k (e y).2 * .I) else 1
  let η' (y : K.Slice) : ℂ :=
    bif b then 1 else (-(e y).2⁻¹ : Circle) * Complex.exp (k (-(e y).2⁻¹) * .I)
  have hη (p : ℝ × K.Slice) (hp : p.1 < 0) : Θ (f ((L.incoming 0).map p)) = η p.2 := by
    have h1 : 0 < (1 - p.1)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (1 - p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [hf.incoming 0 p hp]
    refine (congrArg Θ (t.exit_apply ((1 - p.1)⁻¹ / 2, p.2) (by
      rw [t.isCut.source_eq ()]
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩))).trans ?_
    cases b
    · exact hΘb _ _
    · exact htube (neg_pos.2 hp) rfl _ _
  have hη' (p : ℝ × K.Slice) (hp : 0 < p.1) : Θ (f ((L.outgoing 0).map p)) = η' p.2 := by
    have h1 : 0 < (1 + p.1)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (1 + p.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [hf.outgoing 0 p hp]
    refine (congrArg Θ (t.entry_apply (-(1 + p.1)⁻¹ / 2, p.2) (by
      rw [t.isCut.source_eq' ()]
      exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩))).trans ?_
    cases b
    · rw [show fold ((exp (2 * π * (-(1 + p.1)⁻¹ / 2 - 2)) : ℝ) * (e p.2).2) =
          fold ((exp (2 * π * ((1 + p.1)⁻¹ / 2 + 2)) : ℝ) * (-(e p.2).2⁻¹ : Circle)) by
        rw [show 2 * π * (-(1 + p.1)⁻¹ / 2 - 2) = -(2 * π * ((1 + p.1)⁻¹ / 2 + 2)) by ring, exp_neg]
        simp only [fold, Circle.coe_neg, Circle.coe_inv, Complex.ofReal_inv, mul_inv, inv_inv,
          mul_neg, inv_neg]
        ring]
      exact htube hp rfl _ _
    · exact hΘb _ _
  have hζ (i) (p : ℝ × (N i).Slice) (hp : p.1 < 0) :
      Θ (f ((L.incoming i.succ).map p)) = g (a i p.2) := by
    rw [hf.incoming i.succ p hp]
    exact hearly _ (by change p.1 - far - 2 ≤ -far; linarith)
  have hζ' (i) (p : ℝ × (N i).Slice) (hp : 0 < p.1) :
      Θ (f ((L.outgoing i.succ).map p)) = 1 := by
    rw [hf.outgoing i.succ p hp]
    exact hlate _ (by change far ≤ p.1 + far + 2; linarith)
  have ha' (i) {E : Y → ℂ} (hE : IsCircleMap E) : IsCircleMap fun y => E (a i y) :=
    ⟨hE.contMDiff.comp (ha.isLocalDiffeomorph i).contMDiff, fun y => hE.norm_eq_one _⟩
  have hc := snd_eq_conj he hθq
  have hcs : Continuous fun y => (e y).2 := continuous_snd.comp e.continuous
  rw [show ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => D (a i y)) (w i) =
      ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => g (a i y)) (w i) from
    Finset.sum_congr rfl fun i _ => FramedSlice.degree_congr (hN i) (hw i).1 (hw i).2.1 (ha' i hD)
      (ha' i hg) ((hgD D hDu).comp (ha.isLocalDiffeomorph i).contMDiff.continuous.continuousOn
        (mapsTo_univ _ _))]
  cases b
  · obtain ⟨z', hz'⟩ := exists_hasField (K := K) s (L.incoming 0)
    refine ((zero_add _).symm.trans (congrArg (· + _) degree_one.symm)).trans ((add_sum_degree_eq hK
      hN hz' hz hw hs hs1 hη hη' (ζ := fun i y => g (a i y)) hζ hζ').trans ?_)
    refine (FramedSlice.degree_congr hK hz.1 hz.2.1 hθ
      (isCircleMap_of_end (K := K) (L.outgoing 0) one_ne_zero hs hs1
        fun p hp => hη' p (by simpa using hp))
      ⟨fun y => π + k (-(e y).2⁻¹), ?_, fun y _ => ?_⟩).symm
    · exact (continuous_const.add (hk.continuous.comp hcs.inv.neg)).continuousOn
    · show ((-(e y).2⁻¹ : Circle) : ℂ) * Complex.exp (k (-(e y).2⁻¹) * .I) = _
      rw [Circle.coe_neg, Circle.coe_inv_eq_conj, hc, Complex.conj_conj, Complex.ofReal_add,
        add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
  · obtain ⟨z', hz'⟩ := exists_hasField (K := K) s (L.outgoing 0)
    have h1 := (add_sum_degree_eq hK hN hz hz' hw hs hs1 hη hη' (ζ := fun i y => g (a i y)) hζ
      hζ').trans degree_one
    rw [← FramedSlice.degree_congr hK hz.1 hz.2.1 hθ.star
      (isCircleMap_of_end (K := K) (L.incoming 0) (by norm_num) hs hs1
        fun p hp => hη p (by simpa using hp))
      ⟨fun y => k (e y).2, (hk.continuous.comp hcs).continuousOn, fun y _ =>
        congrArg (· * Complex.exp (k (e y).2 * .I)) (hc y)⟩,
      degree_conj _ _ hθ.contMDiff, neg_add_eq_zero] at h1
    exact h1.symm

end FurtherProofs.MonopoleKnot
