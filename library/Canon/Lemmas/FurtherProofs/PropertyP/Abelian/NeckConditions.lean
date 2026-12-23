/-
Anti-self-dual connections with conditions on surfaces in a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.LiftedWeights
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.Limit
import Canon.Lemmas.FurtherProofs.PropertyP.Abelian.RootPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.End.Vanishing

/-!
# Conditions in a long neck

Let the number of a space with insertions at copies of a surface in the slices of a neck not be
zero.  The surfaces are replaced by surfaces given by fourth roots, and the neck by a long one with
the surfaces at given times.  Then an anti-self-dual connection satisfies conditions on these
surfaces, up to finitely many points which cost a unit of the charge each.

## Main results

* `FurtherProofs.PropertyP.CountsSolutions.exists_neckConditions`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A cut-off of the time near the time `u`. -/
private def timeBump (u : ℝ) : ContDiffBump u := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

private theorem tsupport_timeBump (u : ℝ) :
    tsupport (timeBump u) ⊆ Ioo (u - 1 / 2) (u + 1 / 2) := by
  rw [ContDiffBump.tsupport_eq, Real.closedBall_eq_Icc]
  have h1 : (timeBump u).rOut = 3 / 8 := rfl
  rw [h1]
  exact Icc_subset_Ioo (by linarith) (by linarith)

private theorem timeBump_eq_one {u t : ℝ} (h : t ∈ Icc (u - 1 / 4) (u + 1 / 4)) :
    timeBump u t = 1 :=
  (timeBump u).one_of_mem_closedBall (by rwa [Real.closedBall_eq_Icc])

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {n : Counting} {c : TwistedSpace → ℝ} {x₀ : N}
  {X : TwistedSpace} {Ψ : ℝ × N → X} {S : Slab X.toPiece} {l₀ : List (Place X.toPiece)}

attribute [local instance] WeightedPaths.fintype

/-- **Conditions in a long neck.** -/
theorem CountsSolutions.exists_neckConditions (hn : CountsSolutions n c) (hi : IsInvariant n)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht' : IsTwist f pairTwist)
    (hX : X.IsConnected) (hΨ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo 0 1) Ψ)
    (hpos : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Ψ p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Ψ p (cylinderFrame f i p))).det)
    (hΨS : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → Ψ p ∈ S.region)
    (hSΨ : ∀ x ∈ S.region, x ∈ Ψ '' ({S.time x} ×ˢ univ)) (E : S.angles) (V : Fin 3 → S.angles)
    {E₀ : N → ℂ} {V₀ : Fin 3 → N → ℂ}
    (hE : ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → E.1 (Ψ p) = E₀ p.2)
    (hV : ∀ r, ∀ p : ℝ × N, p.1 ∈ Ioo (0 : ℝ) 1 → (V r).1 (Ψ p) = V₀ r p.2)
    (hl₀ : IsSeparated l₀) (hl₀S : ∀ p ∈ l₀, Disjoint p.zeros S.region) {t : ℕ → ℝ}
    (ht : ∀ p, t p + 1 ≤ t (p + 1)) (r : ℕ → Fin 3) {k : ℕ}
    (h0 : n X (S.places 0 (List.replicate k E) ++ l₀) ≠ 0) {b : ℝ} (hb : 1 / 2 ≤ b)
    (hb' : ∀ p < k, |t p| + 1 / 2 ≤ b) (W : Fin 3 → WeightedPaths f (Fin 2 → ℤˣ) x₀ ℂ) :
    ∃ (Y : TwistedSpace) (τ : Y → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ)
      (j : OpenPartialHomeomorph (ℝ × N) Y) (B : Fin 4 → Y → ℍ[ℝ]) (Z : Set Y), Measurable τ ∧
      IsProductPart (Fin 2 → ℤˣ) f Y.frame (Ioo (-b) b) τ R j ∧
      IsSolution Y.isLocalFrameOn (q := pairTwist) 0 B ∧ Z.Finite ∧
      (∀ (g : Fin 2 → ℤˣ), ∀ x ∈ Z, g • x ∈ Z) ∧
      charge Y.isLocalFrameOn B + Z.ncard ≤ c X + k + l₀.length ∧
      ∀ p < k, (∀ s ∈ Ioo (t p - 1 / 2) (t p + 1 / 2), ∀ y, j (s, y) ∉ Z) →
        ∃ s ∈ Ioo (t p - 1 / 2) (t p + 1 / 2), ∃ z y, z ^ 4 = V₀ (r p) y ∧
          1 / 2 ≤ ‖E₀ y - 1‖ ∧ (W (r p)).sum pairTwist
            (fun i y => productForm R j B i.succ (s, y)) z y = 0 := by
  classical
  have : Nonempty N := ⟨x₀⟩
  have hσ : ∀ s, Real.sigmoid s ∈ Ioo (0 : ℝ) 1 := fun s =>
    ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩
  -- the surfaces
  have hab : ∀ p, 0 < Real.sigmoid (t p - 1 / 4) ∧
      Real.sigmoid (t p - 1 / 4) < Real.sigmoid (t p + 1 / 4) ∧ Real.sigmoid (t p + 1 / 4) < 1 :=
    fun p => ⟨(hσ _).1, Real.sigmoid_lt (by linarith), (hσ _).2⟩
  obtain ⟨hs, h1⟩ := hi.rootPlaces hX E (fun p => V (r p)) hab
    (fun p => Real.sigmoid_lt (by linarith [ht p])) hl₀
    (fun p hp x hx hxS => (disjoint_left.1 (hl₀S p hp) hx hxS).elim) k
  set L := (List.range k).map (fun p => S.rootPlace E.2 (V (r p)).2 (hab p)) ++ l₀ with hL
  have h2 : n X L ≠ 0 := h1 ▸ mul_ne_zero (by positivity) h0
  -- the neck
  let Φ : ℝ × N → X := fun p => Ψ (Real.sigmoid (p.1 / 1), p.2)
  have hΦ := hΨ.comp_sigmoid isOpen_Ioo X.isLocalFrameOn hpos subset_rfl one_pos
  obtain ⟨Y, i, hi1, τ, R, j, hY, hcY, hτ, hj, hji, hMs, hM0⟩ :=
    hn.exists_longNeck hi hf ht' hX hΦ.1 hΦ.2 hs h2 b
  set M := L.map (Place.map hi1) with hM
  have hLl : L.length = k + l₀.length := by
    rw [hL, List.length_append, List.length_map, List.length_range]
  have hMl : M.length = k + l₀.length := by rw [hM, List.length_map, hLl]
  -- the slices
  let v : Fin M.length → ℝ := fun a => if (a : ℕ) < k then t a else 0
  have hv : ∀ a : Fin M.length, (a : ℕ) < k → v a = t a := fun a ha => if_pos ha
  have hvO : ∀ a, Ioo (v a - 1 / 2) (v a + 1 / 2) ⊆ Ioo (-b) b := fun a => by
    by_cases ha : (a : ℕ) < k
    · rw [hv a ha]
      have h3 := hb' a ha
      exact Ioo_subset_Ioo (by linarith [neg_abs_le (t a)]) (by linarith [le_abs_self (t a)])
    · rw [show v a = 0 from if_neg ha]
      exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hvv : ∀ a, v a ∈ Ioo (v a - 1 / 2) (v a + 1 / 2) := fun a => ⟨by linarith, by linarith⟩
  let ζ : ℕ → ℝ × N → ℂ := fun a p =>
    2 * S.placeFun E.1 (Real.sigmoid (t a - 1 / 4)) (Real.sigmoid (t a + 1 / 4)) (Φ p)
  have hζ : ∀ a p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (ζ a) p := fun a p => by
    have h3 := (Slab.contMDiffOn_placeFun (a := Real.sigmoid (t a - 1 / 4))
      (b := Real.sigmoid (t a + 1 / 4)) E.2).contMDiffAt
        (S.isOpen_region.mem_nhds (hΨS (Real.sigmoid (p.1 / 1), p.2) (hσ _)))
    exact ((contDiff_const.mul contDiff_id).contMDiff (f := fun z : ℂ => 2 * z)).contMDiffAt.comp p
      (h3.comp p (hΦ.1.contMDiffAt isOpen_univ (mem_univ p.1)))
  let O : Fin M.length → Set Y := fun a => if (a : ℕ) < k then
    j '' (Ioo (v a - 1 / 2) (v a + 1 / 2) ×ˢ univ) else ∅
  have hO : ∀ a, IsOpen (O a) ∧ ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O a, g • x ∈ O a := fun a => by
    by_cases ha : (a : ℕ) < k
    · simp only [O, if_pos ha]
      refine ⟨j.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ) fun _ hp =>
        hj.mem_source (hvO a hp.1), ?_⟩
      rintro g _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, g • p.2), ⟨hp.1, mem_univ _⟩, hj.smul g p.1 p.2 (hvO a hp.1)⟩
    · simp only [O, if_neg ha]
      exact ⟨isOpen_empty, fun _ _ hx => hx⟩
  have htt : ∀ a a', a < a' → t a + 1 ≤ t a' := fun a a' haa =>
    (ht a).trans ((monotone_nat_of_le_succ fun p => by linarith [ht p]) (Nat.succ_le_of_lt haa))
  have hO' : Pairwise fun a a' => Disjoint (O a) (O a') := fun a a' haa => by
    by_cases ha : (a : ℕ) < k
    · by_cases ha' : (a' : ℕ) < k
      · simp only [O, if_pos ha, if_pos ha']
        refine disjoint_left.2 ?_
        rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
        have h3 : p' = p := j.injOn (hj.mem_source (hvO a' hp'.1)) (hj.mem_source (hvO a hp.1)) hpp'
        subst h3
        have h4 := hp.1
        have h5 := hp'.1
        rw [hv a ha] at h4
        rw [hv a' ha'] at h5
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne haa) with h6 | h6 <;>
          linarith [htt _ _ h6, h4.1, h4.2, h5.1, h5.2]
      · simp only [O, if_neg ha', disjoint_empty]
    · simp only [O, if_neg ha, empty_disjoint]
  let w : Fin M.length → (Σ l, (W l).index) → Y → ℝ := fun a l => if (a : ℕ) < k then
    liftWeight j (slabWeight (WeightedPaths.only W (r a)) (timeBump (v a)) (ζ a) l) else 0
  obtain ⟨B, Z, hB, hZ, hZG, hBZ, hBM⟩ := hn.exists_antiSelfDual hY hMs hM0 hO hO'
    (γ := fun a l => hj.liftPaths (hvO a) (hvv a) ((WeightedPaths.only W (r a)).path l)) (w := w)
    fun a => by
      by_cases ha : (a : ℕ) < k
      · simp only [O, w, if_pos ha]
        obtain ⟨h3, h4⟩ := hj.isTransportWeight_slabWeight (hvO a) (hvv a)
          (WeightedPaths.only W (r a)) (timeBump (v a)).contDiff (timeBump (v a)).hasCompactSupport
          (tsupport_timeBump (v a)) (ζ := ζ a) fun p _ => hζ a p
        exact ⟨h3, fun l => ⟨(h4 l).2.1, (h4 l).2.2, fun y hy s =>
          (h4 l).1 y (h3.tsupport_subset l hy) s⟩⟩
      · simp only [O, w, if_neg ha]
        refine ⟨⟨fun _ => contMDiff_const, fun l => ?_⟩, fun l =>
          ⟨HasCompactSupport.zero, ?_, ?_⟩⟩ <;> simp [tsupport]
  refine ⟨Y, τ, R, j, B, Z, hτ, hj, hB, hZ, hZG, ?_, fun p hp hpZ => ?_⟩
  · rw [hcY, hMl] at hBZ
    push_cast at hBZ
    linarith
  have hpM : p < M.length := hp.trans_le (hMl ▸ Nat.le_add_right _ _)
  have hvp : v ⟨p, hpM⟩ = t p := hv ⟨p, hpM⟩ hp
  obtain ⟨x, hx, hx0⟩ := hBM ⟨p, hpM⟩ (by
    simp only [O, if_pos hp, hvp]
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hpZ q.1 hq.1 q.2)
  -- the point in the slices
  have hget : (M.get ⟨p, hpM⟩).zeros = i '' (S.rootPlace E.2 (V (r p)).2 (hab p)).zeros := by
    have hpL : p < ((List.range k).map fun p => S.rootPlace E.2 (V (r p)).2 (hab p)).length := by
      rwa [List.length_map, List.length_range]
    rw [← Place.zeros_map hi1, List.get_eq_getElem, List.getElem_map, List.getElem_append_left hpL,
      List.getElem_map]
    simp only [List.getElem_range]
  rw [hget] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨hxS, hxt, hxV, hxE⟩ := Slab.rootPlace_zeros E.2 (V (r p)).2 (hab p) hx
  obtain ⟨⟨s', y⟩, ⟨hs', -⟩, hsx⟩ := hSΨ x hxS
  obtain rfl : s' = S.time x := hs'
  obtain ⟨s, hs⟩ := Real.range_sigmoid.superset
    (⟨(hσ _).1.trans_le hxt.1, hxt.2.trans_lt (hσ _).2⟩ : S.time x ∈ Ioo (0 : ℝ) 1)
  rw [← hs] at hxt hsx
  have hst : s ∈ Icc (t p - 1 / 4) (t p + 1 / 4) :=
    ⟨Real.sigmoid_le_iff.1 hxt.1, Real.sigmoid_le_iff.1 hxt.2⟩
  have hst' : s ∈ Ioo (t p - 1 / 2) (t p + 1 / 2) := ⟨by linarith [hst.1], by linarith [hst.2]⟩
  have hΦx : Φ (s, y) = x := by
    show Ψ (Real.sigmoid (s / 1), y) = x
    rw [div_one]
    exact hsx
  rw [← hsx, hV _ _ (hσ s), hsx] at hxV
  rw [← hsx, hE _ (hσ s)] at hxE
  refine ⟨s, hst', ζ p (s, y), y, ?_, hxE, ?_⟩
  · simp only [ζ, hΦx]
    exact hxV
  · rw [← WeightedPaths.sum_only]
    refine hj.sum_eq_zero (hvO ⟨p, hpM⟩) (hvv ⟨p, hpM⟩) (WeightedPaths.only W (r p))
      (χ := timeBump (v ⟨p, hpM⟩)) (ζ := ζ p) hB.isConnection (by rwa [hvp])
      (timeBump_eq_one (by rwa [hvp])) ?_
    have hjx : i x = j (s, y) := ((hji _).trans (congrArg i hΦx)).symm
    rw [hjx] at hx0
    simp only [w, if_pos hp] at hx0
    exact hx0

end FurtherProofs.PropertyP
