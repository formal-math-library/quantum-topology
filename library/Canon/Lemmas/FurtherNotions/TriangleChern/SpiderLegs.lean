/-
The legs of a dual spider pushed off the circles.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.TripleArrangement
import Canon.Lemmas.FurtherNotions.TriangleChern.PathJump
import Canon.Lemmas.FurtherNotions.TriangleChern.PushCrossing

/-!
# The legs of a dual spider after a push

The legs of a dual spider of a triangle are pushed together with the surface.  Then the edges of
the triangle are off the circles that carry them, so the feet of the legs may slide along the edges:
those of the first and of the third leg to the vertex between their edges, that of the second leg to
the other end of the third edge.  So the value of a periodic domain at the centre and the crossings
of the legs with its boundary add up to its value at the pushed vertex and the crossings of the
pushed third edge with the circles of the second family.

## Main results

* `FurtherNotions.TriangleChern.eventually_legs_eq`: the identity.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerAnalysis.TransverseField FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

/-- A point of the first quadrant of the unit circle. -/
theorem exists_angle_quadrant {w : ℂ} (h : ‖w‖ = 1) (hre : 0 ≤ w.re) (him : 0 ≤ w.im) :
    ∃ θ ∈ Icc 0 (π / 2), Complex.exp (θ * Complex.I) = w :=
  ⟨w.arg, ⟨Complex.arg_nonneg_iff.2 him, (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hre)).2⟩, by
    simpa [h] using Complex.norm_mul_exp_arg_mul_I w⟩

/-- The feet of a dual spider have angles in the intervals of the edges. -/
theorem DualSpider.exists_angles (D : DualSpider) :
    (∃ θ ∈ Icc (-(π / 2)) (π / 2), Complex.exp (θ * Complex.I) = D.footA) ∧
      (∃ θ ∈ Icc π (3 * π / 2), Complex.exp (θ * Complex.I) = D.footB) ∧
      ∃ θ ∈ Icc (π / 2) π, Complex.exp (θ * Complex.I) = D.footC := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(D.footA : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 D.footA_mem.2), by
      simpa [D.footA_mem.1] using Complex.norm_mul_exp_arg_mul_I (D.footA : ℂ)⟩
  · obtain ⟨θ, hθ, e⟩ := exists_angle_quadrant (w := -D.footB) (by simpa using D.footB_mem.1)
      (by simpa using D.footB_mem.2.1) (by simpa using D.footB_mem.2.2)
    refine ⟨π + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, e, Complex.exp_pi_mul_I]
    ring
  · obtain ⟨θ, hθ, e⟩ := exists_angle_quadrant (w := -Complex.I * D.footC)
      (by simpa using D.footC_mem.1) (by simpa using D.footC_mem.2.2)
      (by simpa using D.footC_mem.2.1)
    refine ⟨π / 2 + θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, e, ModelDisk.exp_pi_div_two_mul_I']
    linear_combination -(D.footC : ℂ) * Complex.I_sq

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}
  {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The pushed legs** of a dual spider. -/
theorem eventually_legs_eq (h : IsPointedTriple a b c z) (hΦ : IsPush Φ V)
    (hVa : ∀ k t, 0 < (conj (velocity (a k) t) * V (a k t)).im)
    (hVb : ∀ k t, 0 < (conj (velocity (b k) t) * V (b k t)).im)
    (hVc : ∀ k t, 0 < (conj (velocity (c k) t) * V (c k t)).im)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {vb vc : Fin d → ℝ → ℝ} (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    (hvc : IsBoundaryLift c u (π / 2) π vc) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (D : DualSpider)
    (hD : ∀ p ∈ points (u D.centre), p ∈ offTriple a b c) : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      ((tupleSum P (u D.centre) +
        ∑ k, ja k * passNumber (fun x => map (Φ r) (u (D.legA.extend x)))
          (fun _ => loopAt (a k) 0) +
        ∑ k, jb k * passNumber (fun x => map (Φ r) (u (D.legB.extend x)))
          (fun _ => loopAt (b k) 0) +
        ∑ k, jc k * passNumber (fun x => map (Φ r) (u (D.legC.extend x)))
          (fun _ => loopAt (c k) 0) : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((∑ k, P (Φ r (c k (Circle.exp (vc k (π / 2))))) : ℤ) : ℂ) * (2 * π * Complex.I) -
        turnBox (Φ r) b c jb (fun k => vb k π) (fun k => vc k (π / 2)) fun k => vc k π := by
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc : IsCurveFamily c :=
    Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  have hPa : PointsTo a (fun _ => 1) V := fun k t => by simpa using hVa k t
  have hPb : PointsTo b (fun _ => 1) V := fun k t => by simpa using hVb k t
  have hPc : PointsTo c (fun _ => 1) V := fun k t => by simpa using hVc k t
  -- the vertices and small times
  set W : Set S := {p | p ∈ points x ∨ p ∈ points y ∨ p ∈ points v} with hW
  have hWf : W.Finite := (points x).finite_toSet.union
    ((points y).finite_toSet.union (points v).finite_toSet)
  obtain ⟨ε, hε, hsmall⟩ := exists_isSmallTime hΦ ha hb hc hPa hPb hPc hWf
  have hcentre : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ points (u D.centre),
      Φ r p ∈ offTriple a b c ∧ P (Φ r p) = P p := by
    refine (eventually_all_finite (points (u D.centre)).finite_toSet).2 fun p hp => ?_
    have hlim : Tendsto (fun r => Φ r p) (𝓝 0) (𝓝 p) := by
      have := (hΦ.continuous.comp (Continuous.prodMk_left p)).tendsto 0
      simpa only [Function.comp_def, hΦ.apply_zero] using this
    have hopen : IsOpen (offTriple a b c) :=
      ((((isClosed_iUnion_of_finite ha.isClosed_range).union
        (isClosed_iUnion_of_finite hb.isClosed_range)).union
          (isClosed_iUnion_of_finite hc.isClosed_range)).isOpen_compl :)
    exact hlim.eventually ((hopen.eventually_mem (hD p hp)).and
      (eventually_eq_triple ha hb hc hP (notMem_iUnion_triple_iff.2 (hD p hp))))
  filter_upwards [nhdsWithin_le_nhds hcentre, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε),
    self_mem_nhdsWithin] with r hr hrε hr0
  have hs := hsmall r hr0 (by simpa using hrε)
  -- the pushed triangle and the potentials of its crossings with a curve
  set f : ℂ → SymmetricProductSpace S d := fun w => map (Φ r) (diskExtension u w) with hfdef
  have hfu : ∀ w : closedBall (0 : ℂ) 1, f w = map (Φ r) (u w) := fun w =>
    congrArg (SymmetricProductSpace.map (Φ r)) (dif_pos w.2)
  have hf : ContinuousOn f (closedBall 0 1) :=
    ((continuous_map_push hΦ).comp (Continuous.prodMk_right r)).comp_continuousOn
      (MultiplicityUnique.continuousOn_diskExtension u)
  have hpot : ∀ g : {g : Circle → S // Continuous g}, ∃ τ : ℂ → ℤ, ∀ c : ℝ → ℂ,
      ContinuousOn c (Icc 0 1) → MapsTo c (Icc 0 1) (closedBall 0 1) →
      (∀ w, g.1 w ∉ points (f (c 0))) → (∀ w, g.1 w ∉ points (f (c 1))) →
      passNumber (fun x => f (c x)) (fun _ => loopAt g.1 0) = τ (c 1) - τ (c 0) := fun g =>
    exists_passNumber_eq_sub (isCompact_closedBall 0 1) (fun w hw t ht =>
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (by simp) hw ht) hf g.2
  choose τ hτ using hpot
  have hleg : ∀ {q : closedBall (0 : ℂ) 1} (l : Path D.centre q)
      (g : {g : Circle → S // Continuous g}),
      (∀ w, g.1 w ∉ points (f D.centre)) → (∀ w, g.1 w ∉ points (f q)) →
      passNumber (fun x => map (Φ r) (u (l.extend x))) (fun _ => loopAt g.1 0) =
        τ g q - τ g D.centre := fun l g h₀ h₁ => by
    have := hτ g (fun x => l.extend x)
      (continuous_subtype_val.comp l.continuous_extend).continuousOn
      (fun x _ => (l.extend x).2) (by simpa using h₀) (by simpa using h₁)
    simpa only [hfu, l.extend_zero, l.extend_one] using this
  -- points on an edge stay off the circles that carry it
  have hslide : ∀ {e : Fin d → Circle → S} (he : ∀ k, Continuous (e k)),
      PushApart Φ (⋃ k, range (e k)) (⋃ k, range (e k)) r → ∀ {α β : ℝ},
      (∀ t ∈ Icc α β, diskExtension u (Complex.exp (t * Complex.I)) ∈ torus (range ∘ e)) →
      ∀ {θ₀ θ₁ : ℝ}, θ₀ ∈ Icc α β → θ₁ ∈ Icc α β → ∀ k,
      (∀ w, e k w ∉ points (f (Complex.exp (θ₀ * Complex.I)))) ∧
      τ ⟨e k, he k⟩ (Complex.exp (θ₁ * Complex.I)) =
        τ ⟨e k, he k⟩ (Complex.exp (θ₀ * Complex.I)) := by
    intro e he hse α β hedge θ₀ θ₁ h₀ h₁ k
    have hoff : ∀ t ∈ Icc α β, ∀ w, e k w ∉ points (f (Complex.exp (t * Complex.I))) :=
      fun t ht w hw => by
        obtain ⟨q, hq, hqu⟩ := hedge t ht
        obtain ⟨p, hp, ep⟩ := Multiset.mem_map.1 (points_map (Φ r) _ ▸ hw)
        obtain ⟨j, rfl⟩ := mem_points_mk.1 (hqu.symm ▸ hp)
        exact hse.ne hΦ.apply_zero hr0 le_rfl (mem_iUnion.2 ⟨k, mem_range_self w⟩)
          (mem_iUnion.2 ⟨j, hq j⟩) ep.symm
    refine ⟨hoff θ₀ h₀, ?_⟩
    have hθ : ∀ x ∈ Icc (0 : ℝ) 1, θ₀ + x * (θ₁ - θ₀) ∈ Icc α β := fun x hx => by
      have := convex_Icc α β h₀ h₁ (sub_nonneg.2 hx.2) hx.1 (by ring)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    set l : ℝ → ℂ := fun x => Complex.exp ((θ₀ + x * (θ₁ - θ₀) : ℝ) * Complex.I) with hl
    have hlc : Continuous l := by fun_prop
    have hlm : MapsTo l (Icc 0 1) (closedBall 0 1) := fun x _ =>
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
    have key := hτ ⟨e k, he k⟩ l hlc.continuousOn hlm (hoff _ (hθ 0 (by simp)))
      (hoff _ (hθ 1 (by simp)))
    rw [passNumber_eq_zero (T := fun x => f (l x)) ⟨hf.comp hlc.continuousOn hlm,
      ((continuous_loopAt (he k) 0).comp continuous_snd).continuousOn,
      fun _ _ => loopAt_zero_eq _ 0⟩ fun x hx _ _ => hoff _ (hθ x hx) _] at key
    have e₀ : l 0 = Complex.exp (θ₀ * Complex.I) := by simp [hl]
    have e₁ : l 1 = Complex.exp (θ₁ * Complex.I) := by simp [hl]
    rw [e₀, e₁] at key
    linarith
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  have hedgeA : ∀ t ∈ Icc (-(π / 2)) (π / 2), diskExtension u (Complex.exp (t * Complex.I)) ∈
    torus (range ∘ a) := hedge 0 (by omega)
  have hedgeC : ∀ t ∈ Icc (π / 2) π, diskExtension u (Complex.exp (t * Complex.I)) ∈
    torus (range ∘ c) := hedge 1 (by omega)
  have hedgeB : ∀ t ∈ Icc π (3 * π / 2), diskExtension u (Complex.exp (t * Complex.I)) ∈
    torus (range ∘ b) := hedge 2 (by omega)
  have hπ := Real.pi_pos
  have h01 : -(π / 2) ≤ π / 2 := neg_pi_div_two_le_pi_div_two
  have h12 : π / 2 ≤ π := by linarith
  have h23 : π ≤ 3 * π / 2 := by linarith
  obtain ⟨⟨θA, hθA, eA⟩, ⟨θB, hθB, eB⟩, ⟨θC, hθC, eC⟩⟩ := D.exists_angles
  have sA := hslide ha.continuous hs.first hedgeA hθA (right_mem_Icc.2 h01)
  have sB := hslide hb.continuous hs.second hedgeB hθB (left_mem_Icc.2 h23)
  have sC := hslide hc.continuous hs.third hedgeC hθC (left_mem_Icc.2 h12)
  rw [ModelDisk.exp_pi_div_two_mul_I', eA] at sA
  rw [Complex.exp_pi_mul_I, eB] at sB
  rw [ModelDisk.exp_pi_div_two_mul_I', eC] at sC
  -- the centre and the vertices are pushed off all circles
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hWoff : ∀ q ∈ W, Φ r q ∈ offTriple a b c := fun q hq => by
    have h' : ∀ {p : S}, p ∈ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) →
        p ≠ Φ r q := fun {p} hp => hs.points.symm.ne hΦ.apply_zero hr0 le_rfl hp hq
    rintro ((h'' | h'') | h'')
    exacts [h' (Or.inl h'') rfl, h' (Or.inr (Or.inl h'')) rfl, h' (Or.inr (Or.inr h'')) rfl]
  have hcen : ∀ p ∈ points (f D.centre), p ∈ offTriple a b c := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (points_map (Φ r) _ ▸ hfu _ ▸ hp)
    exact (hr q hq).1
  have hver : ∀ w, (∀ q ∈ points (diskExtension u w), q ∈ W) →
      ∀ p ∈ points (f w), p ∈ offTriple a b c := fun w hw p hp => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (points_map (Φ r) _ ▸ hp)
    exact hWoff q (hw q hq)
  have hI := hver Complex.I fun q hq => Or.inr (Or.inr (hfv ▸ hq))
  have hneg := hver (-1) fun q hq => Or.inr (Or.inl (hfy ▸ hq))
  have hofa : ∀ {A : SymmetricProductSpace S d}, (∀ p ∈ points A, p ∈ offTriple a b c) → ∀ k t,
      a k t ∉ points A := fun h' k t ht => h' _ ht (Or.inl (Or.inl (mem_iUnion.2 ⟨k, t, rfl⟩)))
  have hofb : ∀ {A : SymmetricProductSpace S d}, (∀ p ∈ points A, p ∈ offTriple a b c) → ∀ k t,
      b k t ∉ points A := fun h' k t ht => h' _ ht (Or.inl (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)))
  have hofc : ∀ {A : SymmetricProductSpace S d}, (∀ p ∈ points A, p ∈ offTriple a b c) → ∀ k t,
      c k t ∉ points A := fun h' k t ht => h' _ ht (Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩))
  have lA : ∀ k, passNumber (fun x => map (Φ r) (u (D.legA.extend x))) (fun _ => loopAt (a k) 0) =
      τ ⟨a k, ha.continuous k⟩ Complex.I - τ ⟨a k, ha.continuous k⟩ D.centre := fun k => by
    rw [hleg D.legA ⟨a k, ha.continuous k⟩ (hofa hcen k) (sA k).1, (sA k).2]
  have lB : ∀ k, passNumber (fun x => map (Φ r) (u (D.legB.extend x))) (fun _ => loopAt (b k) 0) =
      τ ⟨b k, hb.continuous k⟩ (-1) - τ ⟨b k, hb.continuous k⟩ D.centre := fun k => by
    rw [hleg D.legB ⟨b k, hb.continuous k⟩ (hofb hcen k) (sB k).1, (sB k).2]
  have lC : ∀ k, passNumber (fun x => map (Φ r) (u (D.legC.extend x))) (fun _ => loopAt (c k) 0) =
      τ ⟨c k, hc.continuous k⟩ Complex.I - τ ⟨c k, hc.continuous k⟩ D.centre := fun k => by
    rw [hleg D.legC ⟨c k, hc.continuous k⟩ (hofc hcen k) (sC k).1, (sC k).2]
  -- the domain along a path from the centre to the vertex
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  set i : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩ with hi
  have hui : u i = v := hu.2.2.1 i rfl
  set l := PathConnectedSpace.somePath D.centre i
  have key := sum_passNumber_eq_tupleSum_sub h hu hP ((l.map u.continuous).map
    ((continuous_map_push hΦ (d := d)).comp (Continuous.prodMk_right r)))
    (fun p hp => hcen p (hfu _ ▸ hp)) fun p hp => hI p ((hfu i).symm ▸ hp)
  have la : ∀ k, passNumber ((l.map u.continuous).map ((continuous_map_push hΦ (d := d)).comp
      (Continuous.prodMk_right r))).extend (fun _ => loopAt (a k) 0) =
      τ ⟨a k, ha.continuous k⟩ Complex.I - τ ⟨a k, ha.continuous k⟩ D.centre := fun k =>
    hleg l ⟨a k, ha.continuous k⟩ (hofa hcen k) (hofa hI k)
  have lb : ∀ k, passNumber ((l.map u.continuous).map ((continuous_map_push hΦ (d := d)).comp
      (Continuous.prodMk_right r))).extend (fun _ => loopAt (b k) 0) =
      τ ⟨b k, hb.continuous k⟩ Complex.I - τ ⟨b k, hb.continuous k⟩ D.centre := fun k =>
    hleg l ⟨b k, hb.continuous k⟩ (hofb hcen k) (hofb hI k)
  have lc : ∀ k, passNumber ((l.map u.continuous).map ((continuous_map_push hΦ (d := d)).comp
      (Continuous.prodMk_right r))).extend (fun _ => loopAt (c k) 0) =
      τ ⟨c k, hc.continuous k⟩ Complex.I - τ ⟨c k, hc.continuous k⟩ D.centre := fun k =>
    hleg l ⟨c k, hc.continuous k⟩ (hofc hcen k) (hofc hI k)
  have hv : v = mk fun k => c k (Circle.exp (vc k (π / 2))) := by
    have := hvc.2 (π / 2) (left_mem_Icc.2 h12)
    rw [ModelDisk.exp_pi_div_two_mul_I', hfv] at this
    exact this.symm
  have hsum : ∑ k, P (Φ r (c k (Circle.exp (vc k (π / 2))))) = tupleSum P (map (Φ r) (u i)) := by
    rw [hui, hv, map_mk, tupleSum_mk]
    rfl
  have hsum' : tupleSum P (map (Φ r) (u D.centre)) = tupleSum P (u D.centre) := by
    rw [tupleSum, tupleSum, points_map, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun p hp => (hr p hp).2)
  have e₁ : tupleSum P (u D.centre) +
      ∑ k, ja k * passNumber (fun x => map (Φ r) (u (D.legA.extend x))) (fun _ => loopAt (a k) 0) +
      ∑ k, jb k * passNumber (fun x => map (Φ r) (u (D.legB.extend x))) (fun _ => loopAt (b k) 0) +
      ∑ k, jc k * passNumber (fun x => map (Φ r) (u (D.legC.extend x))) (fun _ => loopAt (c k) 0) =
      ∑ k, P (Φ r (c k (Circle.exp (vc k (π / 2))))) +
        ∑ k, jb k * (τ ⟨b k, hb.continuous k⟩ (-1) - τ ⟨b k, hb.continuous k⟩ Complex.I) := by
    simp only [la, lb, lc] at key
    have key' : _ = tupleSum P (map (Φ r) (u i)) - tupleSum P (map (Φ r) (u D.centre)) := key
    have hsplit : ∑ k, jb k * (τ ⟨b k, hb.continuous k⟩ (-1) - τ ⟨b k, hb.continuous k⟩ D.centre) =
        ∑ k, jb k * (τ ⟨b k, hb.continuous k⟩ (-1) - τ ⟨b k, hb.continuous k⟩ Complex.I) +
          ∑ k, jb k * (τ ⟨b k, hb.continuous k⟩ Complex.I - τ ⟨b k, hb.continuous k⟩ D.centre) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [lA, lB, lC]
    rw [hsum, hsplit]
    rw [hsum'] at key'
    linarith
  -- the pushed third edge
  rw [e₁, Int.cast_add, add_mul, sub_eq_add_neg]
  refine congrArg _ ?_
  set α : Fin d → ℝ → ℝ := fun l x => IccExtend h12 (fun t : Icc (π / 2) π => vc l t)
    (π / 2 + x * (π / 2)) with hα
  have hαc : ∀ l, Continuous (α l) := fun l =>
    ((hvc.1 l).domRestrict.Icc_extend').comp (by fun_prop)
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, π / 2 + x * (π / 2) ∈ Icc (π / 2) π := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hαe : ∀ l, ∀ x ∈ Icc (0 : ℝ) 1, α l x = vc l (π / 2 + x * (π / 2)) := fun l x hx =>
    IccExtend_of_mem _ _ (hmem x hx)
  have hα₀ : ∀ l, α l 0 = vc l (π / 2) := fun l => by rw [hαe l 0 (by simp)]; simp
  have hα₁ : ∀ l, α l 1 = vc l π := fun l => by
    rw [hαe l 1 (by simp), one_mul, add_halves]
  have hΦr : Continuous (Φ r) := hΦ.continuous.comp (Continuous.prodMk_right r)
  set p : Fin d → ℝ → S := fun l x => Φ r (c l (Circle.exp (α l x))) with hp
  have hpc : ∀ l, Continuous (p l) := fun l =>
    hΦr.comp ((hc.continuous l).comp (Circle.exp.continuous.comp (hαc l)))
  have hfp : ∀ x ∈ Icc (0 : ℝ) 1, f (Complex.exp ((π / 2 + x * (π / 2) : ℝ) * Complex.I)) =
      mk fun l => p l x := fun x hx => by
    have := hvc.2 _ (hmem x hx)
    simp only [← hαe _ x hx] at this
    rw [hfdef]
    simp only
    rw [← this, map_mk]
    rfl
  have hbase : ∀ k l w, Φ r (c l w) ≠ b k (Circle.exp (vb k π)) := fun k l w e => by
    obtain ⟨q, hq, hqu⟩ := hedgeC π (right_mem_Icc.2 h12)
    have hm : b k (Circle.exp (vb k π)) ∈ points (mk q) := by
      rw [hqu, ← hvb.2 π (left_mem_Icc.2 h23)]
      exact mem_points_mk.2 ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := mem_points_mk.1 hm
    exact hs.third.ne hΦ.apply_zero hr0 le_rfl (mem_iUnion.2 ⟨j, hj ▸ hq j⟩)
      (mem_iUnion.2 ⟨l, mem_range_self w⟩) e.symm
  have hend : ∀ k l w, p l 0 ≠ b k w ∧ p l 1 ≠ b k w := fun k l w => by
    have hcv : c l (Circle.exp (vc l (π / 2))) ∈ points v := hv ▸ mem_points_mk.2 ⟨l, rfl⟩
    have hcy : c l (Circle.exp (vc l π)) ∈ points y := by
      have := hvc.2 π (right_mem_Icc.2 h12)
      rw [Complex.exp_pi_mul_I, hfy] at this
      exact this ▸ mem_points_mk.2 ⟨l, rfl⟩
    simp only [hp, hα₀, hα₁]
    exact ⟨fun e => hWoff _ (Or.inr (Or.inr hcv)) (Or.inl (Or.inr (mem_iUnion.2 ⟨k, w, e.symm⟩))),
      fun e => hWoff _ (Or.inr (Or.inl hcy)) (Or.inl (Or.inr (mem_iUnion.2 ⟨k, w, e.symm⟩)))⟩
  have hk : ∀ k, ((τ ⟨b k, hb.continuous k⟩ (-1) - τ ⟨b k, hb.continuous k⟩ Complex.I : ℤ) : ℂ) *
      (2 * π * Complex.I) = -∑ l, pairIncrement (b k ∘ Circle.exp) ((Φ r ∘ c l) ∘ Circle.exp)
        (vb k π) (vb k π + 2 * π) (vc l (π / 2)) (vc l π) := fun k => by
    set m : ℝ → ℂ := fun x => Complex.exp ((π / 2 + x * (π / 2) : ℝ) * Complex.I) with hm
    have hmc : Continuous m := by fun_prop
    have hmm : MapsTo m (Icc 0 1) (closedBall 0 1) := fun x _ =>
      mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
    have m₀ : m 0 = Complex.I := by
      rw [hm]
      simp only [zero_mul, add_zero]
      exact ModelDisk.exp_pi_div_two_mul_I'
    have m₁ : m 1 = -1 := by
      rw [hm]
      simp only [one_mul, add_halves]
      exact Complex.exp_pi_mul_I
    have e₂ := hτ ⟨b k, hb.continuous k⟩ m hmc.continuousOn hmm (m₀ ▸ hofb hI k) (m₁ ▸ hofb hneg k)
    rw [m₀, m₁] at e₂
    have e₃ : passNumber (fun x => f (m x)) (fun _ => loopAt (b k) 0) =
        ∑ l, passNumber (fun x => single (p l x)) fun _ => loopAt (b k) (vb k π) := by
      have hloop : ContinuousOn (fun z : ℝ × ℝ => loopAt (b k) 0 z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
        ((continuous_loopAt (hb.continuous k) 0).comp continuous_snd).continuousOn
      rw [passNumber_congr (T := fun x => mk fun l => p l x) (Δ := fun _ => loopAt (b k) 0)
          ⟨(mk.continuous.comp (continuous_pi hpc)).continuousOn, hloop,
            fun _ _ => loopAt_zero_eq _ 0⟩
          (fun t _ ht => ?_) (fun t _ ht => ?_) hfp fun _ _ _ _ => rfl,
        passNumber_mk (fun l => (hpc l).continuousOn) hloop (fun _ _ => loopAt_zero_eq _ 0)
          (fun l t _ e => (hend k l _).1 e.symm) fun l t _ e => (hend k l _).2 e.symm]
      · exact Finset.sum_congr rfl fun l _ => passNumber_loopAt (hb.continuous k)
          (IND.continuous_single (hpc l)).continuousOn
          (fun w hw => (hend k l w).1 (mem_points_single.1 hw).symm)
          (fun w hw => (hend k l w).2 (mem_points_single.1 hw).symm) 0 (vb k π)
      · obtain ⟨l, hl⟩ := mem_points_mk.1 ht
        exact (hend k l _).1 hl
      · obtain ⟨l, hl⟩ := mem_points_mk.1 ht
        exact (hend k l _).2 hl
    rw [← e₂, e₃, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [passNumber_single_mul (hpc l) (hb.continuous k) (fun x => hbase k l _)
      (fun w => (hend k l w).1) fun w => (hend k l w).2]
    have hγ : Continuous ((Φ r ∘ c l) ∘ Circle.exp) :=
      (hΦr.comp (hc.continuous l)).comp Circle.exp.continuous
    have hδ : Continuous (b k ∘ Circle.exp) := (hb.continuous k).comp Circle.exp.continuous
    have hturn : b k (Circle.exp (vb k π + 2 * π)) = b k (Circle.exp (vb k π)) := by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    have e₄ := pairIncrement_comp (a := 0) (b := 1) (c := vb k π) (d' := vb k π + 2 * π) hγ hδ
      (hαc l) (β := id) continuous_id (fun x => ⟨hbase k l _, fun e => hbase k l _ (e.trans hturn)⟩)
      fun t => hend k l _
    rw [Function.comp_id, hα₀, hα₁] at e₄
    refine e₄.trans (pairIncrement_swap hδ hγ ?_)
    have h₀ : ∀ w, Φ r (c l (Circle.exp (vc l (π / 2)))) ≠ b k w := fun w => hα₀ l ▸ (hend k l w).1
    have h₁ : ∀ w, Φ r (c l (Circle.exp (vc l π))) ≠ b k w := fun w => hα₁ l ▸ (hend k l w).2
    rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [(h₀ _).symm, (h₁ _).symm, (hbase k l _).symm, fun e => hbase k l _ (e.symm.trans hturn)]
  rw [turnBox, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hk k
  push_cast at this ⊢
  linear_combination (jb k : ℂ) * this

end FurtherNotions.TriangleChern

end
