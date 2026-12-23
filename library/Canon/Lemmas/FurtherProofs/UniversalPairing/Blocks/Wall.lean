/-
A smooth function on a union which separates the two pieces.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.UniversalPairing.Union
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The wall of a union

The time of a collar, cut off by a constant, is a smooth function on an `S`-manifold which is zero
exactly on the boundary.  On the union of two `S`-manifolds two such functions, one of them with the
opposite sign, fit together to a smooth function whose zeros are the points of `S` and regular.

## Main results

* `UniversalPairing.exists_collarTime`: the function on one manifold.
* `UniversalPairing.exists_wallFunction`: the function on a union.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold

noncomputable section

namespace UniversalPairing

/-- A smooth function of the line which is the identity near zero, positive for positive times, and
one from time one on. -/
theorem exists_cutoffTime : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ≤ 1 / 4, ψ t = t) ∧
    (∀ t, 1 ≤ t → ψ t = 1) ∧ ∀ t, 0 < t → 0 < ψ t := by
  let σ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨fun t => t + σ t * (1 - t), contDiff_id.add (hσ.mul (contDiff_const.sub contDiff_id)),
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [σ, Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 / 2 ≤ 0 by linarith)]
    ring
  · simp only [σ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 / 2 by linarith)]
    ring
  · have h0 := Real.smoothTransition.nonneg (2 * t - 1 / 2)
    have h1 := Real.smoothTransition.le_one (2 * t - 1 / 2)
    change 0 < t + Real.smoothTransition (2 * t - 1 / 2) * (1 - t)
    rcases h0.eq_or_lt with h | h
    · rwa [← h, zero_mul, add_zero]
    · nlinarith [mul_nonneg ht.le (sub_nonneg.2 h1)]

variable {m : ℕ} {S : ClosedOrientedManifold m} {A B : SigmaManifold S}

/-- **The time of a collar, cut off by a constant.** -/
theorem exists_collarTime {c : EuclideanHalfSpace 1 × S.carrier → A.carrier} (hc : A.IsCollar c) :
    ∃ u : A.carrier → ℝ, ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x ∉ range A.boundaryMap, 0 < u x) ∧
      ∀ q, halfLineCoord q.1 ≤ 1 / 4 → u (c q) = halfLineCoord q.1 := by
  classical
  obtain ⟨ψ, hψ, h0, h1, hpos⟩ := exists_cutoffTime
  let u : A.carrier → ℝ := fun x => if h : ∃ q, c q = x then ψ (halfLineCoord h.choose.1) else 1
  have hu : ∀ q, u (c q) = ψ (halfLineCoord q.1) := fun q => by
    have h : ∃ q', c q' = c q := ⟨q, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h, hc.2.1 h.choose_spec]
  refine ⟨u, fun x => ?_, fun x hx => ?_, fun q hq => (hu q).trans (h0 _ hq)⟩
  · by_cases hx : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := hx
      refine (hc.1 q).contMDiffAt_comp_iff.1 ?_
      have hcomp : u ∘ c = ψ ∘ halfLineCoord ∘ Prod.fst := funext hu
      rw [hcomp]
      exact (hψ.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)) q
    · have hK := isClosed_image_halfLineCoord_le (c := c) hc.1.contMDiff.continuous 1
      refine contMDiffAt_const.congr_of_eventuallyEq (f₁ := u) (f := fun _ => (1 : ℝ)) ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩] with y hy
      by_cases hy' : ∃ q, c q = y
      · obtain ⟨q, rfl⟩ := hy'
        exact (hu q).trans (h1 _ (not_le.1 fun h => hy ⟨q, h, rfl⟩).le)
      · exact dif_neg hy'
  · by_cases hx' : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := hx'
      rw [hu]
      refine hpos _ ((halfLineCoord_nonneg q.1).lt_of_ne fun h => hx ⟨q.2, ?_⟩)
      rw [← hc.2.2]
      exact congrArg c (Prod.ext (by rw [h, halfLineMk_coord]) rfl)
    · change 0 < dite _ _ _
      rw [dif_neg hx']
      exact one_pos

variable {X : ClosedOrientedManifold (m + 1)}

/-- A map of an `S`-manifold to a closed manifold which preserves orientation is a local
diffeomorphism off the boundary. -/
theorem isLocalDiffeomorphAt_of_notMem_range {o : Manifold.Orientation (𝓡 (m + 1)) X.carrier}
    {i : A.carrier → X.carrier} (hi : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i)
    (ho : A.orientation.Preserves o i) {x : A.carrier} (hx : x ∉ range A.boundaryMap) :
    IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) ?_ (.of_forall hi) ?_
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro hb
    apply hx
    rw [A.isBoundary_boundaryMap.2.2.1]
    exact hb
  · obtain ⟨L, hL, -⟩ := ho x
    rw [show ⇑(mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) i x) = ⇑L from funext fun v => (hL v).symm]
    exact L.bijective

/-- The sides of a function on a space covered by two pieces with a common edge, which is positive
inside the first and negative inside the second. -/
private theorem sides_eq {P A B Z : Type*} {f : P → A} {f' : P → B} {i : A → Z} {j : B → Z}
    (hcov : range i ∪ range j = univ) (hij : ∀ p, i (f p) = j (f' p)) {g : Z → ℝ}
    (h0 : ∀ p, g (i (f p)) = 0) (hpos : ∀ x ∉ range f, 0 < g (i x))
    (hneg : ∀ y ∉ range f', g (j y) < 0) :
    i '' (range f)ᶜ = {z | 0 < g z} ∧ range i = {z | 0 ≤ g z} ∧
      ∀ z, g z = 0 ↔ ∃ p, i (f p) = z := by
  have key : ∀ z, 0 ≤ g z → (∃ p, i (f p) = z) ∨ ∃ x ∉ range f, i x = z := fun z hz => by
    rcases hcov.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : x ∈ range f
      · obtain ⟨p, rfl⟩ := hx
        exact .inl ⟨p, rfl⟩
      · exact .inr ⟨x, hx, rfl⟩
    · obtain ⟨p, rfl⟩ := not_not.1 fun hy => (hneg y hy).not_ge hz
      exact .inl ⟨p, hij p⟩
  refine ⟨ext fun z => ⟨?_, fun hz => ?_⟩, ext fun z => ⟨?_, fun hz => ?_⟩, fun z =>
    ⟨fun hz => ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact hpos x hx
  · obtain ⟨p, rfl⟩ | h := key z (le_of_lt hz)
    exacts [absurd (h0 p) (ne_of_gt hz), h]
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ range f
    · obtain ⟨p, rfl⟩ := hx
      exact (h0 p).ge
    · exact (hpos x hx).le
  · obtain ⟨p, rfl⟩ | ⟨x, -, rfl⟩ := key z hz
    exacts [⟨_, rfl⟩, ⟨x, rfl⟩]
  · exact (key z hz.ge).resolve_right fun ⟨x, hx, hxz⟩ => (hxz ▸ hpos x hx).ne' hz
  · rintro ⟨p, rfl⟩
    exact h0 p

/-- **A union is cut by the regular zeros of a smooth function**: it is positive inside the first
manifold and negative inside the second. -/
theorem exists_wallFunction {c : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {d : EuclideanHalfSpace 1 × S.carrier → B.carrier} {i : A.carrier → X.carrier}
    {j : B.carrier → X.carrier} (h : A.IsUnionAlong B c d X i j) :
    ∃ g : X.carrier → ℝ, ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ x, g x = 0 → mfderiv (𝓡 (m + 1)) 𝓘(ℝ, ℝ) g x ≠ 0) ∧
      (∀ x, g x = 0 ↔ ∃ p, i (A.boundaryMap p) = x) ∧
      i '' (range A.boundaryMap)ᶜ = {x | 0 < g x} ∧ range i = {x | 0 ≤ g x} ∧
      j '' (range B.boundaryMap)ᶜ = {x | g x < 0} ∧ range j = {x | g x ≤ 0} := by
  obtain ⟨hc, hd, hi, hj, hi', hj', hcov, hmeet, hio, hjo, hij⟩ := h
  obtain ⟨u, hu, hupos, huc⟩ := exists_collarTime hc
  obtain ⟨v, hv, hvpos, hvd⟩ := exists_collarTime hd
  have hu0 : ∀ p, u (A.boundaryMap p) = 0 := fun p => by
    rw [← hc.2.2, huc _ (by simp)]
    simp
  have hv0 : ∀ p, v (B.boundaryMap p) = 0 := fun p => by
    rw [← hd.2.2, hvd _ (by simp)]
    simp
  let q : A.carrier ⊕ B.carrier → X.carrier := Sum.elim i j
  have hq : Surjective q := range_eq_univ.1 ((Sum.elim_range i j).trans hcov)
  let g : X.carrier → ℝ := fun z => Sum.elim u (fun y => -v y) (surjInv hq z)
  have huv : ∀ x y, i x = j y → u x = -v y := fun x y hxy => by
    obtain ⟨p, rfl, rfl⟩ := (hmeet x y).1 hxy
    rw [hu0, hv0, neg_zero]
  have hgq : ∀ w, g (q w) = Sum.elim u (fun y => -v y) w := fun w => by
    have hw : q (surjInv hq (q w)) = q w := surjInv_eq hq _
    change Sum.elim u _ (surjInv hq (q w)) = _
    generalize surjInv hq (q w) = w' at hw
    rcases w' with x | y <;> rcases w with x' | y'
    exacts [congrArg u (hi' hw), huv _ _ hw, (huv _ _ hw.symm).symm,
      congrArg (fun y => -v y) (hj' hw)]
  have hgi : ∀ x, g (i x) = u x := fun x => hgq (Sum.inl x)
  have hgj : ∀ y, g (j y) = -v y := fun y => hgq (Sum.inr y)
  have hseam : ∀ p,
      g ∘ SigmaManifold.unionBicollar c d i j =ᶠ[𝓝 (0, p)] fun q => -q.1 := fun p => by
    have hnear : ∀ᶠ q : ℝ × S.carrier in 𝓝 (0, p), |q.1| < 1 / 4 :=
      (continuous_fst.abs.tendsto' (0, p) 0 abs_zero).eventually_lt_const (by norm_num)
    filter_upwards [hnear] with q hq
    obtain ⟨h1, h2⟩ := abs_lt.1 hq
    rw [comp_apply, SigmaManifold.unionBicollar]
    split_ifs with h0
    · rw [hgi, huc] <;> rw [halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
    · rw [hgj, hvd] <;> rw [halfLineCoord_mk_of_nonneg (by linarith)]
      linarith
  have hbase : ∀ p, SigmaManifold.unionBicollar c d i j (0, p) = i (A.boundaryMap p) := fun p => by
    rw [SigmaManifold.unionBicollar, if_pos le_rfl, neg_zero, hc.2.2]
  have hat : ∀ p, ContMDiffAt (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ g (i (A.boundaryMap p)) := fun p => by
    rw [← hbase, ← (hij p).contMDiffAt_comp_iff]
    exact (contMDiff_fst.neg _).congr_of_eventuallyEq (hseam p)
  have hcase : ∀ z, (∃ p, z = i (A.boundaryMap p)) ∨ (∃ x ∉ range A.boundaryMap, z = i x) ∨
      ∃ y ∉ range B.boundaryMap, z = j y := fun z => by
    rcases hcov.symm.subset (mem_univ z) with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · by_cases hx : x ∈ range A.boundaryMap
      · obtain ⟨p, rfl⟩ := hx
        exact Or.inl ⟨p, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · by_cases hy : y ∈ range B.boundaryMap
      · obtain ⟨p, rfl⟩ := hy
        exact Or.inl ⟨p, ((hmeet _ _).2 ⟨p, rfl, rfl⟩).symm⟩
      · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
  have hAB : ∀ p, i (A.boundaryMap p) = j (B.boundaryMap p) := fun p =>
    (hmeet _ _).2 ⟨p, rfl, rfl⟩
  have hg0 : ∀ p, g (i (A.boundaryMap p)) = 0 := fun p => (hgi _).trans (hu0 p)
  have hpos : ∀ x ∉ range A.boundaryMap, 0 < g (i x) := fun x hx => (hgi x).symm ▸ hupos x hx
  have hneg : ∀ y ∉ range B.boundaryMap, g (j y) < 0 := fun y hy =>
    (hgj y).symm ▸ neg_neg_of_pos (hvpos y hy)
  obtain ⟨h1, h2, h3⟩ := sides_eq hcov hAB hg0 hpos hneg
  obtain ⟨h4, h5, -⟩ := sides_eq (g := fun x => -g x) ((union_comm _ _).trans hcov)
    (fun p => (hAB p).symm) (fun p => by rw [← hAB, hg0, neg_zero])
    (fun y hy => neg_pos_of_neg (hneg y hy)) fun x hx => neg_neg_of_pos (hpos x hx)
  simp only [neg_pos, neg_nonneg] at h4 h5
  refine ⟨g, fun z => ?_, fun z hz => ?_, h3, h1, h2, h4, h5⟩
  · rcases hcase z with ⟨p, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact hat p
    · rw [← (isLocalDiffeomorphAt_of_notMem_range hi hio hx).contMDiffAt_comp_iff,
        show g ∘ i = u from funext hgi]
      exact hu x
    · rw [← (isLocalDiffeomorphAt_of_notMem_range hj hjo hy).contMDiffAt_comp_iff,
        show g ∘ j = fun y => -v y from funext hgj]
      exact hv.neg y
  · obtain ⟨p, rfl⟩ : ∃ p, z = i (A.boundaryMap p) := by
      rcases hcase z with h | ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact h
      · exact absurd ((hgi x).symm.trans hz) (hupos x hx).ne'
      · exact absurd ((hgj y).symm.trans hz) (neg_neg_of_pos (hvpos y hy)).ne
    intro h0
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ).prod (𝓡 m)) ((0 : ℝ), p)
      (g := g) (f := SigmaManifold.unionBicollar c d i j)
      (by rw [hbase]; exact (hat p).mdifferentiableAt (by simp))
      ((hij p).mdifferentiableAt (by simp))
    rw [(hseam p).mfderiv_eq, hbase, h0] at hcomp
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ) (fun q : ℝ × S.carrier => -q.1) (0, p)
        (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))) :=
      HasMFDerivAt.neg (hasMFDerivAt_fst (0, p))
    rw [h1.mfderiv] at hcomp
    have h2 : (-ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))) (1, 0) = 0 :=
      DFunLike.congr_fun hcomp ((1, 0) : ℝ × EuclideanSpace ℝ (Fin m))
    simp at h2

end UniversalPairing
