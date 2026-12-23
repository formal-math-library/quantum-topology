/-
The degree of the class of triangles on a sum with a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.HandleData
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.IndexSplit
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Shift
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.SumTriangle

/-!
# The degree of a class on the sum

Fix data of pushes on a sum with a handle, a domain of the handle and one periodic domain of it.
To a class of triangles of the old triple with number `r - F` belongs one on the sum, over the
same corners, whose number exceeds `r - F` by a constant that knows of the fixed data alone, and
so is the same when the last two old families are interchanged.

## Main definitions

* `FloerTheory.AbsoluteGrading.handleIndex`: the change of `μ - 2 n_z` on the translates.
* `FloerTheory.AbsoluteGrading.handleShift`: the constant.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleSetting.exists_sumShift`: the class on the sum.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.exists_shift_both`: one constant for both orders.
-/

open Set Function Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.Stab
  FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerTheory.GradingAgreement (IsDualPair)
open SymmetricProductSpace (points)
open scoped Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- Whole turns on the old circles and on those of the handle are whole turns on the sum. -/
theorem snoc_add_turns {d : ℕ} (O : TriangleAngles d) (H : TriangleAngles 1) (ja jb jc : Fin d → ℤ)
    (ka kb kc : Fin 1 → ℤ) :
    (⟨(O.snoc H).startA,
        fun i => (O.snoc H).endA i + (Fin.snoc ja (ka 0) : Fin (d + 1) → ℤ) i * (2 * π),
        (O.snoc H).startC,
        fun i => (O.snoc H).endC i + (Fin.snoc jc (kc 0) : Fin (d + 1) → ℤ) i * (2 * π),
        (O.snoc H).startB,
        fun i => (O.snoc H).endB i + (Fin.snoc jb (kb 0) : Fin (d + 1) → ℤ) i * (2 * π)⟩ :
      TriangleAngles (d + 1)) =
    (⟨O.startA, fun i => O.endA i + ja i * (2 * π), O.startC,
        fun i => O.endC i + jc i * (2 * π), O.startB,
        fun i => O.endB i + jb i * (2 * π)⟩ : TriangleAngles d).snoc
      ⟨H.startA, fun i => H.endA i + ka i * (2 * π), H.startC,
        fun i => H.endC i + kc i * (2 * π), H.startB, fun i => H.endB i + kb i * (2 * π)⟩ := by
  simp only [TriangleAngles.snoc, TriangleAngles.mk.injEq, true_and]
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩ <;>
    induction i using Fin.lastCases <;> simp

/-- The change of `μ - 2 n_z` from a class of the old triple to one of the sum, on translates by a
multiple of a periodic domain of the handle. -/
def handleIndex (C : BoundaryCoordinates D.Surface 1) (δ : Fin 3 → Circle → AngleTorus)
    (I' : IndexData (ModelSurface C)) (η : AngleTorus → ℤ) (H : TriangleAngles 1)
    (R : AngleTorus → ℤ) (ka kb kc : Fin 1 → ℤ) (j : ℤ) : ℤ :=
  ⌊(handleValue C δ I' (η + j • R) ⟨H.startA, fun i => H.endA i + (j • ka) i * (2 * π), H.startC,
      fun i => H.endC i + (j • kc) i * (2 * π), H.startB,
      fun i => H.endB i + (j • kb) i * (2 * π)⟩).im / (8 * π)⌋

/-- The change of `r - F` from a class of the old triple to one of the sum. -/
def handleShift (C : BoundaryCoordinates D.Surface 1) (δ : Fin 3 → Circle → AngleTorus)
    (I' : IndexData (ModelSurface C)) (η : AngleTorus → ℤ) (H : TriangleAngles 1)
    (R : AngleTorus → ℤ) (ka kb kc : Fin 1 → ℤ) : ℚ :=
  (((handleIndex C δ I' η H R ka kb kc 1 - handleIndex C δ I' η H R ka kb kc (-1) : ℤ) : ℚ) ^ 2 /
      (4 * (kb 0 * kc 0 * algebraicIntersection (δ 1) (δ 2)) : ℤ) - 2 -
    3 * ((kb 0 * kc 0 * algebraicIntersection (δ 1) (δ 2)).sign : ℚ)) / 4 -
  handleIndex C δ I' η H R ka kb kc 0

/-- A point over a tuple: the appended tuple has the images of its points. -/
theorem oldMap_mem_points_of_snoc {g : Fin D.d → Circle → D.Surface} {e : Circle → AngleTorus}
    {s : Fin D.d → ℝ} {s₀ : ℝ} {x : SymmetricProductSpace D.Surface D.d}
    {x' : SymmetricProductSpace (ModelSurface C) (D.d + 1)}
    (h : SymmetricProductSpace.mk (fun k => g k (Circle.exp (s k))) = x)
    (h' : SymmetricProductSpace.mk (fun k => modelCircles D C g e k
      (Circle.exp ((Fin.snoc s s₀ : Fin (D.d + 1) → ℝ) k))) = x') :
    ∀ p ∈ points x, oldMap C p ∈ points x' := by
  intro p hp
  rw [← h, SymmetricProductSpace.mem_points_mk] at hp
  obtain ⟨k, rfl⟩ := hp
  rw [← h', SymmetricProductSpace.mem_points_mk]
  exact ⟨k.castSucc, by simp [modelCircles]⟩

variable {I : IndexData D.Surface} {W : Set D.Surface} {I' : IndexData (ModelSurface C)}
  {W' : Set (ModelSurface C)}

/-- **The class on the sum** over a class of the old triple, with the number higher by the constant
of the handle. -/
theorem IsHandleSetting.exists_sumShift [Nonempty D.Surface] (hs : IsHandleSetting C z a b c δ)
    (hdual : IsDualPair b c) (hd : IsHandleData C z a b c δ I W I' W')
    {x₁ y₁ v₁ : SymmetricProductSpace AngleTorus 1}
    {ψ₁ : TriangleClass (torus (range ∘ fun _ : Fin 1 => δ 0))
      (torus (range ∘ fun _ : Fin 1 => δ 1)) (torus (range ∘ fun _ : Fin 1 => δ 2)) x₁ y₁ v₁}
    {η : AngleTorus → ℤ} {H : TriangleAngles 1} {κ₁ : ℤ}
    (hH : IsTriangleDomain ψ₁ (fun q => η q + κ₁) H)
    (hη : ∀ p ∉ range (δ 0) ∪ range (δ 1) ∪ range (δ 2), ∀ᶠ q in nhds p, η q = η p)
    (hη₀ : ∀ p ∈ (torusCoordinates.coord 0).source, η p = 0)
    {R : AngleTorus → ℤ} {ka kb kc : Fin 1 → ℤ}
    (hR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter R
      ka kb kc) (hka : ka 0 ≠ 0)
    {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {F : ℤ} (hF : HasShiftedIndex z ψ F) {r : ℚ} (hr : HasTriangleShift z D.d ψ r) :
    ∃ (x' y' v' : SymmetricProductSpace (ModelSurface C) (D.d + 1))
      (ψ' : TriangleClass (torus (range ∘ modelCircles D C a (δ 0)))
        (torus (range ∘ modelCircles D C b (δ 1))) (torus (range ∘ modelCircles D C c (δ 2)))
        x' y' v') (F' : ℤ) (r' : ℚ),
      HasShiftedIndex (oldMap C z) ψ' F' ∧ HasTriangleShift (oldMap C z) (D.d + 1) ψ' r' ∧
      r' - F' = r - F + handleShift C δ I' η H R ka kb kc ∧
      (x' ∈ torus (range ∘ modelCircles D C a (δ 0)) ∩ torus (range ∘ modelCircles D C b (δ 1)) ∧
        ∀ p ∈ points x, oldMap C p ∈ points x') ∧
      y' ∈ torus (range ∘ modelCircles D C b (δ 1)) ∩ torus (range ∘ modelCircles D C c (δ 2)) ∧
      v' ∈ torus (range ∘ modelCircles D C a (δ 0)) ∩ torus (range ∘ modelCircles D C c (δ 2)) ∧
        ∀ p ∈ points v, oldMap C p ∈ points v' := by
  classical
  obtain ⟨hS, ha, hb, hc, -⟩ := id hs.triple
  have := hS.compactSpace
  have hT' := hs.isPointedTriple
  have : CompactSpace (ModelSurface C) := hT'.1.compactSpace
  obtain ⟨f, O, hfO, hf⟩ :=
    exists_isTriangleDomain ha.isCurveFamily hb.isCurveFamily hc.isCurveFamily ψ
  obtain ⟨x', y', v', ψ', κ, hψ'⟩ := hs.exists_sumTriangle hfO hf hH hη hη₀
  have hQ' : HasQuadraticIndex (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) x' y' v' :=
    hasQuadraticIndex_of_pos (Nat.succ_pos _) hT'
  -- the functions are constant on the coordinate discs
  have hz : z ∈ offTriple a b c :=
    connectedComponentIn_nonempty_iff.1 ⟨_, hs.subset (C.point_mem 0)⟩
  have hconst : ∀ {g : D.Surface → ℤ}, (∀ w ∈ offTriple a b c,
      ∀ w' ∈ connectedComponentIn (offTriple a b c) w, g w' = g w) →
      ∀ p ∈ (C.coord 0).source, g p = g (C.point 0) := fun hg p hp =>
    (hg z hz p (hs.subset hp)).trans (hg z hz _ (hs.subset (C.point_mem 0))).symm
  have hR₀ : ∀ p ∈ (torusCoordinates.coord 0).source, R p = 0 := fun p hp => by
    have hsub : (torusCoordinates.coord 0).source ⊆
        offTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) := by
      simp only [offTriple, circleSet, iUnion_const]
      rintro q hq ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) <;> exact hs.handle.notMem _ t hq
    have hc₀ := torusCoordinates.point_mem 0
    rw [hR.1 _ (hsub hc₀) p ((isPreconnected_coord_source torusCoordinates_target)
      |>.subset_connectedComponentIn hc₀ hsub hp)]
    exact hR.2.1
  -- the numbers of the translates
  have hindex : ∀ (P : D.Surface → ℤ) (j : ℤ) ψa ψa' G G', IsTriplyPeriodicDomain a b c z P →
      IsTranslatedBy ψ ψa P → IsTranslatedBy ψ' ψa' (handleDomain C P (j • R)) →
      HasShiftedIndex z ψa G → HasShiftedIndex (oldMap C z) ψa' G' →
      G' = G + handleIndex C δ I' η H R ka kb kc j := by
    intro P j ψa ψa' G G' hP ht ht' hG hG'
    obtain ⟨ja, jb, jc, hPb⟩ := hP
    have hjR : HasPeriodicBoundary (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter
        (j • R) (j • ka) (j • kb) (j • kc) := by
      simpa using hR.combination j 0 hR
    obtain ⟨k, hk⟩ := hfO.translate hs.triple hPb ht
    obtain ⟨k', hk'⟩ := hψ'.translate hT' (hasPeriodicBoundary_handleDomain hs hPb hjR) ht'
    rw [snoc_add_turns] at hk'
    have e := hd.four_mul_shiftedIndex hs hk (f' := _) (η := η + j • R) (κ := κ + k' - k)
      (hconst fun w hw w' hw' => by simp only [hf w hw w' hw', hPb.1 w hw w' hw'])
      (fun p hp => by simp [hη₀ p hp, hR₀ p hp]) hk'
      (fun q _ _ _ => by
        simp only [handleDomain, Pi.add_apply]
        split_ifs <;> ring) hG hG'
    have him := congrArg Complex.im e
    simp only [Complex.mul_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Int.cast_mul, Int.cast_ofNat, mul_zero, mul_one, zero_mul,
      sub_zero, add_zero] at him
    have hval : (handleValue C δ I' (η + j • R) ⟨H.startA,
        fun i => H.endA i + (j • ka) i * (2 * π), H.startC,
        fun i => H.endC i + (j • kc) i * (2 * π), H.startB,
        fun i => H.endB i + (j • kb) i * (2 * π)⟩).im / (8 * π) = ((G' - G : ℤ) : ℝ) := by
      rw [div_eq_iff (by positivity : (8 * π : ℝ) ≠ 0)]
      push_cast
      linarith
    rw [handleIndex, hval, Int.floor_intCast]
    exact le_antisymm (sub_le_iff_le_add'.1 le_rfl) (le_sub_iff_add_le'.1 le_rfl)
  obtain ⟨F', hF'⟩ := hQ'.exists_index ψ'
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _⟩
  have hrefl : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] {n : ℕ}
      {a b c : Fin n → Circle → S} {x y v : SymmetricProductSpace S n}
      (χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v),
      IsTranslatedBy χ χ 0 := by
    intro S _ _ _ _ n a b c x y v χ
    refine ⟨0, fun p hp => ?_⟩
    simp only [offTriple, circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at hp
    obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
      (c := range ∘ c) hp.1.1 hp.1.2 hp.2 χ
    exact ⟨n, hn, by simpa using hn⟩
  have e₀ := hindex 0 0 ψ ψ' F F' ⟨_, _, _, hzero⟩ (hrefl ψ)
    (by
      rw [show handleDomain C (0 : D.Surface → ℤ) ((0 : ℤ) • R) = 0 from funext fun q => by
        simp [handleDomain]]
      exact hrefl ψ') hF hF'
  have hr' := hs.hasTriangleShift hdual hR hka hQ' hF _ hindex hr
  refine ⟨x', y', v', ψ', F', _, hF', hr', ?_, ⟨⟨⟨_, fun k => mem_range_self _, hψ'.edgeA.start⟩,
    ⟨_, fun k => mem_range_self _, hψ'.edgeB.finish⟩⟩,
      oldMap_mem_points_of_snoc hfO.edgeA.start hψ'.edgeA.start⟩,
    ⟨⟨_, fun k => mem_range_self _, hψ'.edgeB.start⟩,
      ⟨_, fun k => mem_range_self _, hψ'.edgeC.finish⟩⟩,
    ⟨⟨_, fun k => mem_range_self _, hψ'.edgeA.finish⟩,
      ⟨_, fun k => mem_range_self _, hψ'.edgeC.start⟩⟩,
    oldMap_mem_points_of_snoc hfO.edgeA.finish hψ'.edgeA.finish⟩
  rw [e₀, handleShift]
  push_cast
  exact add_sub_add_comm _ _ _ _

/-- **One constant for both orders** of the last two old families. -/
theorem IsHandleSetting.exists_shift_both [Nonempty D.Surface] (hs : IsHandleSetting C z a b c δ)
    (hdual : IsDualPair b c) {x y v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ K : ℚ, ∀ g g', (g = b ∧ g' = c ∨ g = c ∧ g' = b) →
      ∀ {u w t : SymmetricProductSpace D.Surface D.d}
        (χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ g)) (torus (range ∘ g')) u w t)
        (F : ℤ) (r : ℚ), HasShiftedIndex z χ F → HasTriangleShift z D.d χ r →
      ∃ (u' w' t' : SymmetricProductSpace (ModelSurface C) (D.d + 1))
        (χ' : TriangleClass (torus (range ∘ modelCircles D C a (δ 0)))
          (torus (range ∘ modelCircles D C g (δ 1))) (torus (range ∘ modelCircles D C g' (δ 2)))
          u' w' t') (F' : ℤ) (r' : ℚ),
        HasShiftedIndex (oldMap C z) χ' F' ∧ HasTriangleShift (oldMap C z) (D.d + 1) χ' r' ∧
        r' - F' = r - F + K ∧
        (u' ∈ torus (range ∘ modelCircles D C a (δ 0)) ∩ torus (range ∘ modelCircles D C g (δ 1)) ∧
          ∀ p ∈ points u, oldMap C p ∈ points u') ∧
        w' ∈ torus (range ∘ modelCircles D C g (δ 1)) ∩ torus (range ∘ modelCircles D C g' (δ 2)) ∧
        t' ∈ torus (range ∘ modelCircles D C a (δ 0)) ∩ torus (range ∘ modelCircles D C g' (δ 2)) ∧
          ∀ p ∈ points t, oldMap C p ∈ points t' := by
  by_contra hG
  obtain ⟨I, W, I', W', hd⟩ := hs.exists_handleData
  obtain ⟨x₁, y₁, v₁, ψ₁, η, H, κ₁, hH, hη, hη₀⟩ := hs.handle.exists_torusDomain
  obtain ⟨hS, ha, hb, hc, -⟩ := id hs.triple
  obtain ⟨f, O, hfO, hf⟩ :=
    exists_isTriangleDomain ha.isCurveFamily hb.isCurveFamily hc.isCurveFamily ψ
  obtain ⟨x', y', v', ψ', -, -⟩ := hs.exists_sumTriangle hfO hf hH hη hη₀
  obtain ⟨R, ka, kb, kc, hR, hka⟩ := hs.exists_handlePeriod hdual ψ'
  refine hG ⟨handleShift C δ I' η H R ka kb kc, fun g g' hg => ?_⟩
  have hka' : ka 0 ≠ 0 := by omega
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> intro u w t χ F r hF hr
  · exact hs.exists_sumShift hdual hd hH hη hη₀ hR hka' hF hr
  · exact hs.swap.exists_sumShift hdual.symm hd.swap hH hη hη₀ hR hka' hF hr

end FloerTheory.AbsoluteGrading

end
