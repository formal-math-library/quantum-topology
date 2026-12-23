/-
The components of a sheet beyond the last level of a pair.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LastLevel
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CutPieces

/-!
# Counting the pieces at the end of the levels

A sheet of a transversal pair is cut where the lift is a whole number.  No component of the part
beyond the cut is a disc off the edge, so its Euler characteristic is at most half the number of
ends of the crossing.  If the last level has this Euler characteristic, equality holds for each
component.

## Main results

* `FurtherTheorems.ZeroSurgery.mem_sheet_right_iff`
* `FurtherTheorems.ZeroSurgery.exists_count_sheet`
* `FurtherTheorems.ZeroSurgery.hasEulerChar_component_end`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
  Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- On one sheet the other one passes where the lift is a whole number. -/
theorem mem_sheet_right_iff (hd : P.IsLiftedPair φ ψ v V) {x : N} (hx : x ∈ P.sheet φ) :
    x ∈ P.sheet ψ ↔ ∃ n : ℤ, v x = n := by
  have h := hd.eq x (hd.side_subset hx.1)
  rw [hx.2, hd.isSheet_right.norm_eq_one x hx.1, norm_one, Complex.ofReal_one, mul_one,
    mul_one] at h
  constructor
  · intro h1
    rw [h1.2, one_mul, eq_comm, Circle.coe_eq_one] at h
    obtain ⟨n, hn⟩ := exists_int_of_exp_eq (s := v x) (t := 0)
      (by rw [h, mul_zero, Circle.exp_zero])
    exact ⟨n, by rw [hn, zero_add]⟩
  · rintro ⟨n, hn⟩
    refine ⟨hx.1, ?_⟩
    rw [hn, Circle.exp_eq_one.2 ⟨n, by ring⟩, Circle.coe_one, mul_one] at h
    exact h.symm

/-- At a crossing the differentials of the two maps differ by that of the lift. -/
theorem mfderiv_im_sub_im (hd : P.IsLiftedPair φ ψ v V) {x : N} (hx : x ∈ P.sheet φ ∩ P.sheet ψ)
    (z : TangentSpace (𝓡 3) x) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x z) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x z) +
        2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x z) := by
  obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x z
  obtain ⟨⟨hxs, h1⟩, -, h2⟩ := hx
  have hφ := hd.isSheet_left.contMDiff
  have hψ := hd.isSheet_right.contMDiff
  have hi {χ : N → ℂ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ) :=
    hc _ ((Complex.imCLM.contDiff.contMDiff.comp hχ).mdifferentiableAt (x := x) (n := ∞) (by simp))
  have hr := hc _ ((Complex.reCLM.contDiff.contMDiff.comp hψ).mdifferentiableAt (x := x)
    (n := ∞) (by simp))
  have hn {χ : N → ℂ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ) (h : χ x = 1) :=
    hc _ (((contDiffAt_norm ℝ (by rw [h]; exact one_ne_zero)).contMDiffAt.comp x
      (hχ x)).mdifferentiableAt (n := ∞) (by simp))
  have hv := (hc _ (hd.contMDiff.mdifferentiableAt (x := x) (by simp))).const_mul (2 * π)
  have hexp : (Circle.exp (2 * π * v x) : ℂ) = 1 := by
    have := hd.eq x (hd.side_subset hxs)
    rw [h1, h2, norm_one, Complex.ofReal_one, mul_one, one_mul] at this
    exact this.symm
  rw [Circle.coe_exp] at hexp
  have hcos : Real.cos (2 * π * v x) = 1 := by rw [← Complex.exp_ofReal_mul_I_re, hexp]; simp
  have hsin : Real.sin (2 * π * v x) = 0 := by rw [← Complex.exp_ofReal_mul_I_im, hexp]; simp
  have heq : ((fun y => (φ y).im) ∘ c) * ((fun y => ‖ψ y‖) ∘ c) =ᶠ[𝓝 0]
      ((fun y => ‖φ y‖) ∘ c) *
        (((fun y => (ψ y).im) ∘ c) * (fun t => Real.cos (2 * π * (v ∘ c) t)) +
          ((fun y => (ψ y).re) ∘ c) * fun t => Real.sin (2 * π * (v ∘ c) t)) := by
    have hV := hd.isOpen.mem_nhds (hd.side_subset hxs)
    rw [← hc0] at hV
    filter_upwards [hcc.eventually hV] with t ht
    have h := congrArg Complex.im (hd.eq _ ht)
    rw [Complex.im_mul_ofReal, mul_right_comm, Complex.im_mul_ofReal, Circle.coe_exp,
      Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    show (φ (c t)).im * ‖ψ (c t)‖ = ‖φ (c t)‖ * ((ψ (c t)).im * Real.cos (2 * π * v (c t)) +
      (ψ (c t)).re * Real.sin (2 * π * v (c t)))
    rw [h]
    ring
  have := ((hi hφ).mul (hn hψ h2)).unique
    (((hn hφ h1).mul (((hi hψ).mul hv.cos).add (hr.mul hv.sin))).congr_of_eventuallyEq heq)
  simp only [comp_apply, Pi.add_apply, Pi.mul_apply, hc0, h1, h2, hcos, hsin, norm_one,
    Complex.imCLM_apply, Complex.reCLM_apply, Complex.one_im, Complex.one_re, mul_one, one_mul,
    mul_zero, zero_mul, neg_zero, add_zero] at this
  have key {a b c d e f : ℝ} (h : a * 1 + 0 * b = c * 0 + (d * 1 + (e * 0 + 2 * π * f))) :
      a = d + 2 * π * f := by linarith
  exact key this

/-- A sheet is cut transversally where the lift is a whole number. -/
theorem isCut_sheet (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) (m : ℤ) {r : ℝ}
    (hr : r ≠ 0) : IsCut (P.sheet φ) {x | 0 < (φ x).re} P.height (fun x => (φ x).im)
      fun x => r * (v x - m) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := hp.isSheet_left
  have hφi := fun x => (hφ.contMDiff_im x).mdifferentiableAt hd0
  have hψi := fun x => (hp.isSheet_right.contMDiff_im x).mdifferentiableAt hd0
  have hh := fun x => (P.isCompactSide.contMDiff x).mdifferentiableAt (I := 𝓡 3) hd0
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => r * (v x - m) :=
    contMDiff_const.mul (hd.contMDiff.sub contMDiff_const)
  have hHd := fun x => (hH x).mdifferentiableAt hd0
  have hcross {x : N} (hx : x ∈ P.sheet φ) (h0 : r * (v x - m) = 0) : x ∈ P.sheet φ ∩ P.sheet ψ :=
    ⟨hx, (mem_sheet_right_iff hd hx).2 ⟨m, by linarith [(mul_eq_zero.1 h0).resolve_left hr]⟩⟩
  have key {x : N} (hx : x ∈ P.sheet φ ∩ P.sheet ψ) {a b : ℝ} {z : TangentSpace (𝓡 3) x}
      (h1 : mvfderiv (𝓡 3) (fun y => (φ y).im) x z = a)
      (h2 : mvfderiv (𝓡 3) (fun y => (ψ y).im) x z = a - 2 * π * (b / r)) :
      mvfderiv (𝓡 3) (fun x => r * (v x - m)) x z = b := by
    have h3 : mvfderiv (𝓡 3) (fun y => (φ y).im) x z = mvfderiv (𝓡 3) (fun y => (ψ y).im) x z +
      2 * π * mvfderiv (𝓡 3) v x z := mfderiv_im_sub_im hd hx z
    rw [mvfderiv_comp_real (a := fun t => r * (t - m)) (a' := r)
      (by simpa using ((hasDerivAt_id (v x)).sub_const (m : ℝ)).const_mul r)
      ((hd.contMDiff x).mdifferentiableAt hd0)]
    rw [h1, h2] at h3
    have h4 : mvfderiv (𝓡 3) v x z = b / r :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    rw [h4, mul_div_cancel₀ _ hr]
  refine ⟨⟨P.isCompactSide, hφ.contMDiff_im, isOpen_lt continuous_const
    (Complex.continuous_re.comp hφ.contMDiff.continuous), hφ.sheet_eq, hφ.isCompact_sheet,
    fun x hx => hφ.regular x hx.1 hx.2, fun x hx h0 =>
      surjective_mfderiv_swap_pair (hφi x) (hh x) (hφ.transverse x h0 hx.2)⟩, hH,
    fun x hx h0 => (surjective_mfderiv_pair_iff (hφi x) (hHd x)).2 fun a b => ?_,
    fun x hx h0 h1 => (surjective_mfderiv_triple_iff (hφi x) (hHd x) (hh x)).2 fun a b c => ?_⟩
  · have hx' := hcross hx h0
    obtain ⟨z, h1, h2⟩ := (surjective_mfderiv_pair_iff (hφi x) (hψi x)).1 (hp.regular x hx') a
      (a - 2 * π * (b / r))
    exact ⟨z, h1, key hx' h1 h2⟩
  · have hx' := hcross hx h0
    obtain ⟨z, h2, h3, h4⟩ := (surjective_mfderiv_triple_iff (hφi x) (hψi x) (hh x)).1
      (hp.transverse x ⟨⟨h1, hx'.1.2⟩, h1, hx'.2.2⟩) a (a - 2 * π * (b / r)) c
    exact ⟨z, h2, key hx' h2 h3, h4⟩

variable [T2Space N] [SigmaCompactSpace N]

/-- A component of a part of a cut surface that misses the cut is a component of the surface. -/
theorem connectedComponentIn_eq_of_isCut (hN : IsOrientableManifold 3 N) {S O : Set N}
    {h g H : N → ℝ} (hc : IsCut S O h g H) {x : N} (hx : x ∈ S ∩ {y | 0 ≤ H y})
    (h0 : ∀ y ∈ connectedComponentIn (S ∩ {y | 0 ≤ H y}) x, H y ≠ 0) :
    connectedComponentIn S x = connectedComponentIn (S ∩ {y | 0 ≤ H y}) x := by
  refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_mono _ inter_subset_left)
  obtain ⟨W, hW, hCW⟩ := hc.exists_isOpen_component hN hx
  have hO : S ∩ (W ∩ {y | 0 < H y}) ⊆ connectedComponentIn (S ∩ {y | 0 ≤ H y}) x :=
    fun z ⟨h1, h2, (h3 : 0 < H z)⟩ => hCW.superset ⟨⟨h1, h3.le⟩, h2⟩
  rcases isPreconnected_iff_subset_of_disjoint.1
    (isPreconnected_connectedComponentIn (F := S) (x := x)) _ _
    (hW.inter (isOpen_lt continuous_const hc.contMDiff.continuous))
    (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
      hc.isCompact_nonneg.isClosed x).isOpen_compl
    (fun z hz => or_iff_not_imp_right.2 fun h => ⟨(hCW.subset (not_not.1 h)).2,
      (connectedComponentIn_subset _ _ (not_not.1 h)).2.lt_of_ne (h0 z (not_not.1 h)).symm⟩)
    (eq_empty_of_forall_notMem fun z ⟨h1, h2, h3⟩ =>
      h3 (hO ⟨connectedComponentIn_subset _ _ h1, h2⟩)) with h | h
  · exact hO ⟨connectedComponentIn_subset _ _ hy, h hy⟩
  · exact absurd (mem_connectedComponentIn hx) (h (mem_connectedComponentIn hx.1))

/-- The part of a sheet on one side of a whole number `m` has at most half as large an Euler
characteristic as the crossing at `m` has ends.  If it is that large, then so is each component, and
it has no or two ends. -/
theorem exists_count_sheet (hN : IsOrientableManifold 3 N) (hd : P.IsLiftedPair φ ψ v V)
    (hp : P.IsTransversePair φ ψ) (hm : P.MeetsEdge φ) {m : ℤ} {r : ℝ} (hr : r ≠ 0)
    (hdisc : BoundsNoDisc P {x ∈ P.rim φ | 0 < r * (v x - m)})
    (hnot : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) {x | 0 < P.height x} →
      MapsTo D (sphere 0 1) (P.sheet φ ∩ P.sheet ψ) → ¬ MapsTo D (closedBall 0 1) (P.sheet φ))
    {A E : Set N} (hA : A = {x ∈ P.sheet φ | 0 ≤ r * (v x - m)})
    (hE : E = {x ∈ P.rim φ ∩ P.rim ψ | v x = m}) :
    ∃ χ : ℤ, HasEulerChar A χ ∧ 2 * χ ≤ E.ncard ∧ (E.ncard ≤ 2 * χ → ∀ x ∈ A,
      HasEulerChar (connectedComponentIn A x) 0 ∧ Disjoint (connectedComponentIn A x) E ∨
      HasEulerChar (connectedComponentIn A x) 1 ∧ (connectedComponentIn A x ∩ E).ncard = 2) := by
  have hc := isCut_sheet hd hp m hr
  have hzero {x : N} : r * (v x - m) = 0 ↔ v x = m := by
    rw [mul_eq_zero, or_iff_right hr, sub_eq_zero]
  have hE' : E = {x ∈ P.sheet φ | r * (v x - m) = 0 ∧ P.height x = 0} := by
    subst hE
    ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, hzero]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h1.1.ge, h1.2⟩, h2, h1.1⟩, fun ⟨h1, h2, h3⟩ =>
      ⟨⟨⟨h3, h1.2⟩, h3, ((mem_sheet_right_iff hd h1).2 ⟨m, h2⟩).2⟩, h2⟩⟩
  have hA' : A = P.sheet φ ∩ {x | 0 ≤ r * (v x - m)} := hA
  refine exists_hasEulerChar_of_isCut hN hc hA' hE' fun x hx χ hχ hpos => ?_
  by_contra hno
  have hAS : A ⊆ P.sheet φ := hA' ▸ inter_subset_left
  have hCA := connectedComponentIn_subset A x
  rcases (connectedComponentIn A x ∩ {y | r * (v y - m) = 0}).eq_empty_or_nonempty with h0 | h0
  · -- a component of the sheet
    have hpos' {y} (hy : y ∈ connectedComponentIn A x) : 0 < r * (v y - m) :=
      (hA'.subset (hCA hy)).2.lt_of_ne fun h => h0.subset ⟨hy, h.symm⟩
    have hxS := hAS hx
    have hKC : connectedComponentIn (P.sheet φ) x = connectedComponentIn A x :=
      hA' ▸ connectedComponentIn_eq_of_isCut hN hc (hA' ▸ hx) fun y hy => (hpos' (hA' ▸ hy)).ne'
    have himg := connectedComponentIn_eq_image hxS
    obtain ⟨y, hy, hye⟩ := hm x hxS
    obtain ⟨f, hf, hfi, hfA, hfS⟩ := exists_disc_levelPart hN hc.isLevelPart ⟨x, hxS⟩
      (hχ.of_homeomorph ((Homeomorph.setCongr (hKC.symm.trans himg)).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm)) hpos (by
        obtain ⟨y', hy', rfl⟩ := himg.subset hy
        exact ⟨y', hy', hye⟩)
    rw [← himg, hKC] at hfA hfS
    refine hdisc f hf (fun z hz => (hAS (hCA (hfA.subset (mem_image_of_mem f hz)))).1) hfi
      fun z hz => ?_
    obtain ⟨h1, h2⟩ := hfS.subset (mem_image_of_mem f hz)
    exact ⟨⟨h2, (hAS (hCA h1)).2⟩, hpos' h1⟩
  · subst hA'
    obtain ⟨χ', n, hχ', hfin, hcard, -, hD⟩ := exists_component_of_isCut hN hc hx h0
    obtain rfl := hχ.unique hχ'
    obtain ⟨D, hD, hDs, hDr⟩ := hD (by
      by_contra hn
      obtain ⟨y, hy, hy'⟩ := (ncard_pos hfin).1 (by omega)
      exact hno ⟨y, hy, hE'.superset ⟨hAS (hCA hy), hy'⟩⟩) hpos
    refine hnot D hD (fun z hz => (hDs hz).2) (fun z hz => ?_) fun z hz => (hDs hz).1
    have h1 := (hDs (sphere_subset_closedBall hz)).1
    exact ⟨h1, (mem_sheet_right_iff hd h1).2 ⟨m, hzero.1 (hDr hz)⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The pair in the other order. -/
theorem isLiftedPair_symm (hd : P.IsLiftedPair φ ψ v V) : P.IsLiftedPair ψ φ (-v) V where
  isSheet_left := hd.isSheet_right
  isSheet_right := hd.isSheet_left
  contMDiff := hd.contMDiff.neg
  isOpen := hd.isOpen
  side_subset := hd.side_subset
  normSq_left := hd.normSq_right
  normSq_right := hd.normSq_left
  eq x hx := by
    have h := hd.eq x hx
    rw [Pi.neg_apply, mul_neg, Circle.exp_neg, Circle.coe_inv, eq_mul_inv_iff_mul_eq₀
      (Circle.coe_ne_zero _), h]

/-- **The end of the levels.**  If the lift is more than `m - 1` on both sheets and the crossing at
`m` has at most twice as many ends as the Euler characteristic of the level next to `m - 1`, each
component of the part of a sheet where the lift is at most `m` has Euler characteristic zero and no
end, or Euler characteristic one and two ends. -/
theorem hasEulerChar_component_end (hN : IsOrientableManifold 3 N) (hd : P.IsLiftedPair φ ψ v V)
    (hp : P.IsTransversePair φ ψ) (hφ : P.MeetsEdge φ) (hψ : P.MeetsEdge ψ) {m c : ℤ}
    (hvφ : ∀ x ∈ P.sheet φ, (m : ℝ) - 1 < v x) (hvψ : ∀ x ∈ P.sheet ψ, (m : ℝ) - 1 < v x)
    (hφd : BoundsNoDisc P {x ∈ P.rim φ | v x < m}) (hψd : BoundsNoDisc P {x ∈ P.rim ψ | v x < m})
    (hnot : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) {x | 0 < P.height x} →
      MapsTo D (sphere 0 1) (P.sheet φ ∩ P.sheet ψ) →
      ¬ MapsTo D (closedBall 0 1) (P.sheet φ) ∧ ¬ MapsTo D (closedBall 0 1) (P.sheet ψ))
    (hc : ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, HasEulerChar ↥(P.levelSlice (levelFun w v φ ψ) (m - 1)) c)
    (hle : ({x ∈ P.rim φ ∩ P.rim ψ | v x = m}.ncard : ℤ) ≤ 2 * c) :
    ∀ χ, χ = φ ∨ χ = ψ → ∀ x ∈ {x ∈ P.sheet χ | v x ≤ m},
      let C := connectedComponentIn {x ∈ P.sheet χ | v x ≤ m} x
      HasEulerChar C 0 ∧ Disjoint C {x ∈ P.rim φ ∩ P.rim ψ | v x = m} ∨
      HasEulerChar C 1 ∧ (C ∩ {x ∈ P.rim φ ∩ P.rim ψ | v x = m}).ncard = 2 := by
  set E := {x ∈ P.rim φ ∩ P.rim ψ | v x = m}
  obtain ⟨a, ha, haE, hA⟩ := exists_count_sheet hN hd hp hφ (m := m) (r := -1) (by norm_num)
    (by simpa using hφd) (fun D h1 h2 h3 => (hnot D h1 h2 h3).1)
    (A := {x ∈ P.sheet φ | v x ≤ m}) (E := E) (by simp) rfl
  obtain ⟨b, hb, hbE, hB⟩ := exists_count_sheet hN (isLiftedPair_symm hd) hp.symm hψ (m := -m)
    one_ne_zero (by simpa using hψd) (fun D h1 h2 h3 => (hnot D h1 h2 (inter_comm _ _ ▸ h3)).2)
    (A := {x ∈ P.sheet ψ | v x ≤ m}) (E := E) (by simp) (by simp [E, inter_comm])
  -- the crossing
  set Z : Set N := {x ∈ P.sheet φ ∩ P.sheet ψ | v x = m}
  have hcut := isCut_sheet hd hp m (r := 1) one_ne_zero
  have hZ : Z = P.sheet φ ∩ univ ∩ {x | 1 * (v x - m) = 0} := by
    ext x
    rw [inter_univ]
    refine ⟨fun h => ⟨h.1.1, by simp [h.2]⟩, fun h => ?_⟩
    have h1 : v x = m := by simpa [sub_eq_zero] using h.2
    exact ⟨⟨h.1, (mem_sheet_right_iff hd h.1).2 ⟨m, h1⟩⟩, h1⟩
  have hone := oneManifoldBoundary_of_isCut hcut isOpen_univ hZ
  have : CompactSpace Z := isCompact_iff_compactSpace.1 (hp.isCompact_inter.inter_right
    (isClosed_eq hd.contMDiff.continuous continuous_const))
  obtain ⟨-, n, hn, hcard⟩ := hone.exists_ncard_eq
  have hE : E.ncard = 2 * n := by
    rw [← hcard, ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    exact ⟨fun h => ⟨⟨x, ⟨⟨h.1.1.1.ge, h.1.1.2⟩, h.1.2.1.ge, h.1.2.2⟩, h.2⟩, h.1.1.1, rfl⟩, by
      rintro ⟨x, hx, rfl⟩
      exact ⟨⟨⟨hx, x.2.1.1.2⟩, hx, x.2.1.2.2⟩, x.2.2⟩⟩
  obtain ⟨w₀, hw₀, hc⟩ := hc
  obtain ⟨w₁, hw₁, hlast⟩ := exists_hasEulerChar_lastLevel hd hp hvφ hvψ
  obtain ⟨w, hw, hlt⟩ := exists_between (lt_min hw₀ hw₁)
  rw [lt_min_iff] at hlt
  have hsum := (hc w ⟨hw, hlt.1⟩).unique (hlast w ⟨hw, hlt.2⟩ a b n ha hb hn)
  rw [hE] at haE hbE hle hA hB
  push_cast at haE hbE hle
  rintro χ (rfl | rfl)
  · exact hA (by push_cast; linarith)
  · exact hB (by push_cast; linarith)

end FurtherTheorems.ZeroSurgery

end
