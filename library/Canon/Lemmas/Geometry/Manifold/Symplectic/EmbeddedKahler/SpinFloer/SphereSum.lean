/-
Sums with spheres keep the signs that spin structures give.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SpinSign

/-!
# Sums with spheres

A strip with a sphere spliced in has a spin frame that agrees on the edges with a given one of the
strip.  In the two frames the sum is an insertion of zeros between two normal forms.  So signs of
the normal forms that splicings keep give the two strips the same sign.

## Main results

* `SpinFloer.IsSpinFrame.exists_isSpinFrame_sphereSum`: the frame of the sum.
* `SpinFloer.IsSpinFrame.isInsertion_gaugedField`: the insertion.
* `SpinFloer.spinSign_sphereSum`: the signs agree.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open Links5 (IsSplicingInvariant)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d n : ℕ} {N G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The field read in two frames, on sections. -/
theorem fieldMul_gaugedField (hu : ∀ q ∈ strip, IsUnit (G' q)) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ∀ q ∉ strip, ξ q = 0) :
    fieldMul G' (fun q => gaugedField N G G' q (ξ q)) = fun q => N q (fieldMul G ξ q) :=
  funext fun q => by
    by_cases hq : q ∈ strip
    · exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu q hq)) (N q (G q (ξ q)))
    · simp [hξ q hq]

/-- The border of a sum, read in the frame of the sum. -/
theorem changeBorder_gaugedSum (hu : ∀ q ∈ strip, IsUnit (G q)) {m₀ n₀ : ℕ}
    {ψ : Fin m₀ → ℝ × ℝ → Fin d → ℂ} (hψ : ∀ j, ∀ q ∉ strip, ψ j q = 0)
    (P Q : (ℝ × ℝ → Fin d → ℂ) → Fin n₀ → ℝ) (B : Matrix (Fin n₀) (Fin m₀) ℝ) :
    changeBorder G' (fun q => Ring.inverse (G' q))
        (StripRep.sphereSumBorder (⟨m₀, n₀, ψ, P, B⟩ : StripBorder d) N Q p v) =
      StripRep.sphereSumBorder (changeBorder G (fun q => Ring.inverse (G q))
        (⟨m₀, n₀, ψ, P, B⟩ : StripBorder d)) (gaugedField N G G') (fun u => Q (fieldMul G' u)) p
          fun i => (v i).comp (G' (p i)) := by
  refine (transport_append (fieldMul fun q => Ring.inverse (G' q)) (fieldMul G')
    (⟨m₀, n₀, fun j q => N q (ψ j q), Q, B⟩ : StripBorder d)
    (Border.ofComplex id 0 n Fin.elim0 (fun ξ i => v i (ξ (p i))) 0)).trans
      (congrArg₂ Border.append ?_ ?_)
  · refine congrArg (fun a => (⟨m₀, n₀, a, fun u => Q (fieldMul G' u), B⟩ : StripBorder d))
      (funext fun j => funext fun q => ?_)
    by_cases hq : q ∈ strip
    · exact congrArg (fun w => Ring.inverse (G' q) (N q w))
        (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu q hq)) (ψ j q)).symm
    · show Ring.inverse (G' q) (N q (ψ j q)) = gaugedField N G G' q (Ring.inverse (G q) (ψ j q))
      rw [hψ j q hq, map_zero, map_zero, map_zero, map_zero]
  · exact congrArg₂ (fun a b => (⟨0 * 2, n * 2, a, b, _⟩ : StripBorder d))
      (funext fun j => absurd j.2 (by simp)) rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {A₀ : SpinSubmanifold d T₀}
  {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁} {x y : ↥(T₀ ∩ T₁)}
  {φ φ' : WhitneyClass T₀ T₁ (x : M) y} {r r' : StripRep d M} {k : ℤ} (hr' : r'.IsOver φ')
  (hS : r.IsSphereSum (complexPath d M) r' N p v)

section Sum

include hr' hS

/-- On the edges and late the field of a sum changes the frame. -/
theorem exists_frame_mul_sphereSum :
    ∃ R : ℝ, ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 ∨ R ≤ |q.2| →
      r'.map q = r.map q ∧ r'.frame q * N q = r.frame q := by
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff hS
  obtain ⟨R, hR⟩ := hχ.cutoff.late
  refine ⟨R, fun q hq h => ?_⟩
  have h0 : χ q = 0 := by
    rcases h with h | h | h
    exacts [hχ.cutoff.edge q (.inl h), hχ.cutoff.edge q (.inr h), hR q h]
  obtain ⟨e1, e2⟩ := hχ.outside q hq (by rw [h0]; exact zero_ne_one)
  refine ⟨e1, ContinuousLinearMap.ext fun w => ?_⟩
  rw [e2]
  simpa [frameChange] using DFunLike.congr_fun (hr'.2.1 q hq).1 (r.frame q w)

/-- At an end the field carries a frame to one with the same limit. -/
theorem endLimit_frame_sphereSum {z : M} {σ : ℤˣ} {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : EndLimit (fun q => r.frameInChart z q * G q) l σ) :
    EndLimit (fun q => r'.frameInChart z q * (N q * G q)) l σ := by
  obtain ⟨R, hR⟩ := exists_frame_mul_sphereSum hr' hS
  refine h.congr (T₀ := R) fun q hq hT => ?_
  obtain ⟨e1, e2⟩ := hR q hq (.inr (.inr (hT.trans (by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]))))
  rw [frameInChart_eq, frameInChart_eq, e1, ← e2]
  rfl

end Sum

variable (hI : IsTamedPath T₀ T₁ (complexPath d M)) (hr : r.IsOver φ)
  (hG : IsSpinFrame c r x y k G)
include hI hr hG

/-- A spin frame carries decaying sections to decaying sections. -/
theorem IsSpinFrame.fieldMul_mem {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    fieldMul G ξ ∈ stripSections d := by
  obtain ⟨C, -, hC, -⟩ := exists_intertwines (J := complexPath d M) (fun _ _ _ _ => rfl) hr
    (hG.isNormalStrip hI hr).isOver hG.contDiffOn (hG.isStripGauge hr).isUnit
    (fun _ _ => ⟨rfl, rfl, rfl⟩) hI.1
  exact hC ▸ C.bijOn_back.mapsTo hξ

include hr' hS

/-- **A spin frame of the sum** that agrees on the edges with the one of the strip. -/
theorem IsSpinFrame.exists_isSpinFrame_sphereSum [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] :
    ∃ k' G', IsSpinFrame c r' x y k' G' ∧
      ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → G' q = N q * G q := by
  obtain ⟨R, hR⟩ := exists_frame_mul_sphereSum hr' hS
  have hg := hG.isStripGauge hr
  have hst {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) (t : ℝ) : (s, t) ∈ strip := by
    rcases hs with rfl | rfl <;> simp [strip]
  have hR' {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) (t : ℝ) := hR (s, t) (hst hs t) (by
    rcases hs with rfl | rfl <;> simp)
  have hu {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) (t : ℝ) : IsUnit (N (s, t) * G (s, t)) := by
    obtain ⟨u, hu⟩ := isUnit_frame hr' (hst hs t)
    refine IsUnit.mul ((Units.isUnit_units_mul u _).1 ?_) (hg.isUnit _ (hst hs t))
    rw [hu, (hR' hs t).2]
    exact isUnit_frame hr (hst hs t)
  have hc {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) (t : ℝ) :
      frameStructure r' (s, t) * (N (s, t) * G (s, t)) = N (s, t) * G (s, t) * Gauge.mulI d :=
    ContinuousLinearMap.ext fun w => (hS.map_complexStructure _ (hst hs t) _).symm.trans
      (congrArg (N (s, t)) (DFunLike.congr_fun (hG.frameStructure_mul hr (hst hs t)) w))
  obtain ⟨k', G', hGs, hGu, hGe, hGx, hGy, -⟩ := exists_frame_of_edges hr'
    (e := fun s t => N (s, t) * G (s, t)) (isEndBasis_base hI c x).isUnit
    (isEndBasis_base hI c y).isUnit (θ := c.angle x) (η := shiftEnd k (c.angle y)) fun s hs =>
      ⟨(hS.contDiffOn.mul hG.contDiffOn).comp_contDiff (contDiff_const.prodMk contDiff_id) (hst hs),
        fun t => ⟨hu hs t, hc hs t⟩,
        (endLimit_frame_sphereSum hr' hS hg.left).atEdge (hst hs 0).1,
        (endLimit_frame_sphereSum hr' hS hg.right).atEdge (hst hs 0).1⟩
  have he {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) :
      (fun t => r'.map (s, t)) = (fun t => r.map (s, t)) ∧
      (fun t w => r'.frame (s, t) (G' (s, t) w)) = fun t w => r.frame (s, t) (G (s, t) w) := by
    refine ⟨funext fun t => (hR' hs t).1, funext fun t => funext fun w => ?_⟩
    rw [hGe s hs t, ← (hR' hs t).2]
    rfl
  refine ⟨k' + k, G', ⟨hGs, fun q hq => ContinuousLinearMap.isUnit_iff_bijective.1 (hGu q hq).1,
    fun q hq w => ?_, ?_, ?_, hGx.convergesAtEnd, ?_⟩, ?_⟩
  · rw [← frame_frameStructure hr' hq]
    exact congrArg (r'.frame q) (DFunLike.congr_fun (hGu q hq).2 w).symm
  · rw [(he (by simp)).1, (he (by simp)).2]
    exact hG.edge_fst
  · rw [(he (by simp)).1, (he (by simp)).2]
    exact hG.edge_snd
  · rw [← shiftEnd_shiftEnd]
    exact hGy.convergesAtEnd
  · rintro ⟨s, t⟩ - h
    exact hGe s h t

/-- **In two frames that agree on the edges the sum is an insertion of zeros.** -/
theorem IsSpinFrame.isInsertion_gaugedField (hG' : IsSpinFrame c r' x y (n + k) G')
    (he : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → G' q = N q * G q) :
    IsInsertion (c.angle x) (shiftEnd k (c.angle y)) (gaugePotential r G) (gaugePotential r' G')
      (gaugedField N G G') p fun i => (v i).comp (G' (p i)) := by
  have hg := hG.isStripGauge hr
  have hg' := hG'.isStripGauge hr'
  have hn := hG.isNormalStrip hI hr
  have hn' := hG'.isNormalStrip hI hr'
  have hi := fun (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) => complexPath_apply (d := d) (X := M) s
  obtain ⟨χ, hχ⟩ := exists_spliceCutoff hS
  have hp (i) : p i ∈ strip := ⟨Ioo_subset_Icc_self (hχ.interior i).1, mem_univ _⟩
  have hF (q) (hq : q ∈ strip) (w) : G' q (gaugedField N G G' q w) = N q (G q w) :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hg'.isUnit q hq)) _
  have hFs : ContDiffOn ℝ ∞ (gaugedField N G G') strip :=
    (contDiffOn_inverse hG'.contDiffOn hg'.isUnit).mul (hS.contDiffOn.mul hG.contDiffOn)
  have hd {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContDiffOn ℝ ∞ A strip) (i) :
      DifferentiableWithinAt ℝ A strip (p i) := (hA _ (hp i)).differentiableWithinAt (by simp)
  have hN (i w) : v i (N (p i) w) = 0 := (hS.eq_zero_iff i _).2 ⟨w, rfl⟩
  have hinj (q) (hq : q ∈ strip) : Injective (G' q) := (hG'.bijective q hq).1
  have key (i w) (hw : N (p i) (G (p i) w) = 0) (e : ℝ × ℝ) :
      v i (G' (p i) (fderivWithin ℝ (gaugedField N G G') strip (p i) e w)) =
        v i (fderivWithin ℝ N strip (p i) e (G (p i) w)) := by
    have h0 : gaugedField N G G' (p i) w = 0 :=
      hinj _ (hp i) ((hF _ (hp i) w).trans (hw.trans (map_zero _).symm))
    have h := fderivWithin_congr (𝕜 := ℝ) (f₁ := fun q => G' q * gaugedField N G G' q)
      (f := fun q => N q * G q) (fun q hq => ContinuousLinearMap.ext (hF q hq))
      (ContinuousLinearMap.ext (hF _ (hp i)))
    rw [fderivWithin_fun_mul' (uniqueDiffOn_strip _ (hp i)) (hd hG'.contDiffOn i) (hd hFs i),
      fderivWithin_fun_mul' (uniqueDiffOn_strip _ (hp i)) (hd hS.contDiffOn i)
        (hd hG.contDiffOn i)] at h
    have h1 : G' (p i) (fderivWithin ℝ (gaugedField N G G') strip (p i) e w) +
        fderivWithin ℝ G' strip (p i) e (gaugedField N G G' (p i) w) =
          N (p i) (fderivWithin ℝ G strip (p i) e w) +
            fderivWithin ℝ N strip (p i) e (G (p i) w) :=
      congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L e w) h
    rw [h0, map_zero, add_zero] at h1
    rw [h1, map_add, hN, zero_add]
  exact
  { potential := hn.isPotential
    potential' := by
      rw [shiftEnd_shiftEnd]
      exact hn'.isPotential
    contDiffOn := hFs
    map_smul_I := fun q hq w => hinj q hq <| by
      rw [hF q hq]
      exact (congrArg (N q) (DFunLike.congr_fun (hG.frameStructure_mul hr hq) w).symm).trans
        ((hS.map_complexStructure q hq _).trans ((congrArg (frameStructure r' q)
          (hF q hq w).symm).trans (DFunLike.congr_fun (hG'.frameStructure_mul hr' hq) _)))
    edges := fun t => by
      have h1 (q) (hq : q ∈ strip) (h : q.1 = 0 ∨ q.1 = 1) :
          gaugedField N G G' q = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext fun w =>
        hinj q hq ((hF q hq w).trans (DFunLike.congr_fun (he q hq h) w).symm)
      exact ⟨h1 _ (by simp [strip]) (.inl rfl), h1 _ (by simp [strip]) (.inr rfl)⟩
    left := ((endLimit_div hr' hr'.2.2.2.2.2.1 (isEndBasis_base hI c x).isUnit
      (endLimit_frame_sphereSum hr' hS hg.left) hg'.left).congr_limit fun s _ => by
        ext w i
        simp).convergesAtEnd
    right := ((endLimit_div hr' hr'.2.2.2.2.2.2 (isEndBasis_base hI c y).isUnit
      (endLimit_frame_sphereSum hr' hS hg.right) hg'.right).congr_limit fun s _ => by
        show TR.endRotation _ s = TR.endRotation _ s
        congr 1
        funext i
        simp only [shiftEnd, Pi.sub_apply, Pi.zero_apply]
        split_ifs <;> push_cast <;> ring).convergesAtEnd
    injective := hS.injective
    interior := hχ.interior
    bijective := fun q hq h => ContinuousLinearMap.isUnit_iff_bijective.1
      ((hg'.isUnit q hq).ringInverse.mul
        ((ContinuousLinearMap.isUnit_iff_bijective.2 (hS.bijective q hq h)).mul (hg.isUnit q hq)))
    surjective := fun i => (hS.surjective i).comp (hG'.bijective _ (hp i)).2
    eq_zero_iff := fun i w => by
      refine (hS.eq_zero_iff i (G' (p i) w)).trans ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        obtain ⟨u, rfl⟩ := (hG.bijective _ (hp i)).2 u
        exact ⟨u, hinj _ (hp i) ((hF _ (hp i) u).trans hu)⟩
      · rintro ⟨u, rfl⟩
        exact ⟨_, (hF _ (hp i) u).symm⟩
    simpleZero := fun i => by
      obtain ⟨w, hw, hne, hw'⟩ := hS.simpleZero i
      obtain ⟨w, rfl⟩ := (hG.bijective _ (hp i)).2 w
      refine ⟨w, hinj _ (hp i) ((hF _ (hp i) w).trans (hw.trans (map_zero _).symm)), fun h => ?_,
        ?_⟩
      · exact hne ((key i w hw _).symm.trans h)
      · exact (key i w hw _).trans (hw'.trans (congrArg _ (key i w hw _).symm))
    apply_smul_I := fun i w =>
      (congrArg (v i) (DFunLike.congr_fun (hG'.frameStructure_mul hr' (hp i)) w).symm).trans
        (hS.apply_complexStructure i _)
    operator_comp := fun ξ hξ => by
      have h1 := operator_fieldMul hi hr hn.isOver hG.contDiffOn hg.isUnit
        (fun _ _ => ⟨rfl, rfl, rfl⟩) hξ.1.2.1
      have h2 := operator_fieldMul hi hr' hn'.isOver hG'.contDiffOn hg'.isUnit
        (fun _ _ => ⟨rfl, rfl, rfl⟩) (hFs.clm_apply hξ.1.2.1)
      rw [hn.operator_eq hi] at h1
      rw [hn'.operator_eq hi, fieldMul_gaugedField hg'.isUnit hξ.1.1,
        hS.operator_comp _ (hG.fieldMul_mem hI hr hξ), h1] at h2
      funext q
      by_cases hq : q ∈ strip
      · exact hinj q hq ((congrFun h2 q).symm.trans (hF q hq _).symm)
      · simp [modelOperator, fieldOperator_of_notMem _ _ _ hq] }

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit hG in
/-- **Sums with spheres keep the sign**, if splicings keep the signs of the normal forms. -/
theorem spinSign_sphereSum (hs : IsSignSystem fun _ _ => sgn)
    (hsph : IsSplicingInvariant fun _ _ => sgn) (hd : 2 ≤ d) {b : StripBorder d}
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin b.n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => N q (ξ q)) = b.Q ξ)
    (hb : b.IsFraming (r.operator (complexPath d M)) (stripSections d) (stripTargets d)
      (stripForms d))
    (hb' : (StripRep.sphereSumBorder b N Q p v).IsFraming (r'.operator (complexPath d M))
      (stripSections d) (stripTargets d) (stripForms d)) :
    spinSign c sgn x y r' (StripRep.sphereSumBorder b N Q p v) = spinSign c sgn x y r b := by
  obtain ⟨k, G, hG, -⟩ := exists_isSpinFrame hI c hd hr
  obtain ⟨k', G', hG', he⟩ := hG.exists_isSpinFrame_sphereSum hr' hS hI hr
  have ha := c.isGeneric x
  have hB := (c.isGeneric y).shiftEnd k
  have hf := hG.isModelFraming hI hr hb
  obtain rfl : k' = n + k := by
    have := NeZero.of_pos (show 0 < d by omega)
    have e := hf.index_eq ha hB (hG.isNormalStrip hI hr).isPotential
    have e' := (hG'.isModelFraming hI hr' hb').index_eq ha ((c.isGeneric y).shiftEnd k')
      (hG'.isNormalStrip hI hr').isPotential
    rw [sum_floor_shiftEnd, (changeBorder_level _ _ _).1, (changeBorder_level _ _ _).2] at e e'
    rw [(sphereSumBorder_level b N Q p v).1, (sphereSumBorder_level b N Q p v).2] at e'
    push_cast at e'
    linarith
  rw [spinSign_eq hI hr' hs hG' hb', spinSign_eq hI hr hs hG hb]
  have hl := isLift_of_isFraming hQ hb'
  have hu := (hG.isStripGauge hr).isUnit
  have hψ := hb.1
  obtain ⟨m₀, n₀, ψ, P, B⟩ := b
  refine (congrArg (sgn _) (changeBorder_gaugedSum hu (fun j => (hψ j).1) P Q B)).trans ?_
  refine (Links5.isInsertionSign_one hs hsph ha hB (hG.isInsertion_gaugedField hr' hS hI hr hG' he)
    (changeBorder G (fun q => Ring.inverse (G q)) (⟨m₀, n₀, ψ, P, B⟩ : StripBorder d))
    (fun u => Q (fieldMul G' u)) hf ⟨fun i => ?_, fun ξ hξ => ?_⟩).trans (one_mul _)
  · obtain ⟨q, ℓ, hq, e⟩ := hl.mem i
    exact ⟨q, ℓ.comp (G' q), hq, funext fun u => congrFun e (fieldMul G' u)⟩
  · rw [fieldMul_gaugedField (hG'.isStripGauge hr').isUnit hξ.1.1]
    exact hQ _ (hG.fieldMul_mem hI hr hξ)

end SpinFloer
