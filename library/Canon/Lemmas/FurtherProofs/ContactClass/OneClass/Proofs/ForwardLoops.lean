/-
Fields transverse to the contact structure turn the pages along Legendrian dual loops.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.ContactIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ReebField

/-!
# Fields that turn the pages along dual loops

Let the dual loops of an open book be Legendrian for an adapted contact form.  The Reeb field turns
the pages forward.  Between it and another field on which the form is positive no field is tangent
to the loops, so an isotopy that fixes the loops moves the pages so that this field turns them too.

## Main results

* `ContactClass.reeb_turns_forward`: the Reeb field turns the pages forward.
* `ContactClass.IsDualLoops.exists_isotopy_of_isLegendrianCurve`: the isotopy.
-/

open Set Filter Topology Manifold3 GaugeAnalysis.ContactExistence FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The Reeb vector of an adapted contact form turns the pages forward.** -/
theorem reeb_turns_forward (hB : IsSupportingOpenBook.IsOpenBook o L π) (hβ : IsContactForm o β)
    (hβ' : IsSupportingOpenBook.IsAdapted o L π β) {x : M} (hx : x ∉ ⋃ i, range (L i))
    {v : TangentSpace (𝓡 3) x} (hv : 0 < β x ![v])
    (hvd : ∀ u, Manifold.extDeriv (𝓡 3) β x ![v, u] = 0) : 0 < (conj (π x) * dC π x v).im := by
  obtain ⟨b, hb, h0, h1, ⟨r, hr, h2⟩, hpos⟩ := exists_page_frame hB hβ' hx
  obtain ⟨A, B, hA, hB', hBn⟩ :=
    ContactOpenBook.exists_linear_bilinear (β x) (Manifold.extDeriv (𝓡 3) β x)
  have hvol : 0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β
      (Manifold.extDeriv (𝓡 3) β) x ![frame b 0, frame b 1, frame b 2] := by
    rw [show ![frame b 0, frame b 1, frame b 2] = frame b by funext k; fin_cases k <;> rfl]
    exact hβ.2 x b hb
  rw [Manifold.wedgeOne_apply_two] at hvol
  simp only [hA, hB', ContinuousLinearMap.mul_apply'] at hvol hpos hv hvd
  let b' : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) :=
    b.reindex (finCongr finrank_euclideanSpace_fin)
  have hb' : ∀ k, b' k = frame b k := fun k => Module.Basis.reindex_apply _ _ _
  obtain ⟨s, t, c, rfl⟩ : ∃ s t c : ℝ, v = s • frame b 0 + t • frame b 1 + c • frame b 2 :=
    ⟨b'.repr v 0, b'.repr v 1, b'.repr v 2, by
      rw [← hb', ← hb', ← hb', ← Fin.sum_univ_three fun i => b'.repr v i • b' i, b'.sum_repr]⟩
  have e0 := hvd (frame b 0)
  have e1 := hvd (frame b 1)
  have hself : ∀ u, B u u = 0 := fun u => by linarith [hBn u u]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself,
    hBn (frame b 0), hBn (frame b 1) (frame b 2)] at e0 e1 hv
  have hc : 0 < c := by
    refine (pos_iff_pos_of_mul_pos ((mul_pos hpos hv).trans_eq ?_)).2 hvol
    linear_combination A (frame b 0) * e1 - A (frame b 1) * e0
  let D : TangentSpace (𝓡 3) x →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x
  have hd : dC π x (s • frame b 0 + t • frame b 1 + c • frame b 2) =
      s • dC π x (frame b 0) + t • dC π x (frame b 1) + c • dC π x (frame b 2) := by
    change D _ = s • D _ + t • D _ + c • D _
    rw [map_add, map_add, map_smul, map_smul, map_smul]
  have hone : conj (π x) * π x = 1 := by
    rw [Complex.conj_mul', (hB.1 x hx).2.1]
    norm_num
  have h3 : conj (π x) * (c • (r * (Complex.I * π x))) = ((c * r : ℝ) : ℂ) * Complex.I := by
    rw [Complex.real_smul]
    push_cast
    linear_combination (c * r * Complex.I : ℂ) * hone
  rw [hd, h0, h1, h2, smul_zero, smul_zero, zero_add, zero_add, h3]
  simpa using mul_pos hc hr

variable [CompactSpace M] {κ : Type*} [Finite κ] {F : κ → ℝ × ℝ → M} {w : M} {g : κ → ℝ → M}

/-- **Fields transverse to the contact structure turn the pages.**  Dual loops are Legendrian for an
adapted contact form `β`, which vanishes on the tangent plane of the page at their common point.  If
`β` is positive on a field along the loops, then an isotopy that fixes the loops moves the pages so
that the field turns them forward. -/
theorem IsDualLoops.exists_isotopy_of_isLegendrianCurve (hg : IsDualLoops π L F w g)
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hβ : IsContactForm o β)
    (hβ' : IsSupportingOpenBook.IsAdapted o L π β) (hgβ : ∀ i, IsLegendrianCurve β (g i))
    (hβw : ∀ v, dC π w v = 0 → β w ![v] = 0) {V : (x : M) → TangentSpace (𝓡 3) x}
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M))
    (hβV : ∀ x ∈ ⋃ i, g i '' Icc 0 1, 0 < β x ![V x]) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∈ ⋃ i, g i '' Icc 0 1, ψ t x = x) ∧
      ∀ x ∈ ⋃ i, g i '' Icc 0 1, 0 < rate (fun y => -(π ((ψ 1).symm y)).im) x (V x) := by
  set Γ := ⋃ i, g i '' Icc (0 : ℝ) 1
  have hΓ : IsCompact Γ := isCompact_iUnion fun i => isCompact_Icc.image (hg.contMDiff i).continuous
  have hΓL : ∀ x ∈ Γ, π x = -1 ∧ x ∉ ⋃ i, range (L i) := fun x hx => by
    obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
    exact hg.mem_page i u
  obtain ⟨R, hR, hR1, hRd⟩ := FurtherProofs.ContactClass.exists_reebField hβ
  have hf : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => -(π y).im) x :=
    fun x hx => (Complex.imCLM.contDiff.neg.contMDiff.contMDiffAt.comp x (hB.1 x hx).1)
  have hrate : ∀ x ∈ Γ, ∀ v, rate (fun y => -(π y).im) x v = (conj (π x) * dC π x v).im :=
    fun x hx v => by
      have h := mfderiv_comp_apply x (I' := 𝓘(ℝ, ℂ)) (g := -Complex.imCLM) (f := π)
        (-Complex.imCLM).differentiableAt.mdifferentiableAt
        ((hB.1 x (hΓL x hx).2).1.mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv, (-Complex.imCLM).fderiv] at h
      refine h.trans ?_
      have h1 : conj (-1 : ℂ) = -1 := by simp
      rw [(hΓL x hx).1, h1, neg_one_mul, Complex.neg_im]
      rfl
  have hfR : ∀ x ∈ Γ, 0 < rate (fun y => -(π y).im) x (R x) := fun x hx => by
    rw [hrate x hx]
    exact reeb_turns_forward hB hβ hβ' (hΓL x hx).2 (by rw [hR1]; exact one_pos) (hRd x)
  have hside : ∀ x ∈ Γ, 0 < rate (fun y => -(π y).im) x (V x) ∨
      ∃ (c : ℝ → M) (u : ℝ) (e : EuclideanSpace ℝ (Fin 3)), c u = x ∧
        (∀ᶠ s in 𝓝 u, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c u (1 : ℝ) = e ∧ e ≠ 0 ∧
        (∀ V ∈ 𝓝 u, ∀ᶠ y in 𝓝 x, y ∈ Γ → y ∈ c '' V) ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ∀ b : ℝ, (1 - a) • R x + a • V x ≠ b • e := fun x hx => by
    obtain ⟨A, -, hA, -⟩ :=
      ContactOpenBook.exists_linear_bilinear (β x) (Manifold.extDeriv (𝓡 3) β x)
    have hAR : A (R x) = 1 := (hA _).symm.trans (hR1 x)
    have hAV : 0 < A (V x) := hA (V x) ▸ hβV x hx
    by_cases hxw : x = w
    · left
      subst hxw
      set t := rate (fun y => -(π y).im) x (V x) / rate (fun y => -(π y).im) x (R x) with ht
      have h1 : A (V x - t • R x) = 0 := by
        rw [← hA]
        refine hβw _ (dC_eq_zero_of_im_eq_zero hB (hΓL x hx).2 ?_)
        rw [← hrate x hx, rate, map_sub, map_smul]
        exact sub_eq_zero.2 (div_mul_cancel₀ _ (hfR x hx).ne').symm
      rw [map_sub, map_smul, hAR, smul_eq_mul, mul_one, sub_eq_zero] at h1
      rw [h1, ht] at hAV
      exact (div_pos_iff_of_pos_right (hfR x hx)).1 hAV
    · right
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.lt_of_ne fun h => hxw (h ▸ hg.apply_zero i),
        hu.2.lt_of_ne fun h => hxw (h ▸ hg.apply_one i)⟩
      refine ⟨g i, u, _, rfl, Eventually.of_forall fun s => hg.contMDiff i s, rfl,
        hg.mfderiv_ne_zero i u, fun N hN => ?_, fun a ha b h => ?_⟩
      · classical
        refine (FurtherProofs.ContactClass.eventually_exists_eq_of_mem
          (V := fun k => if k = i then N else ∅) (fun k => (hg.contMDiff k).continuous)
          fun k v hv he => ?_).mono fun z hz hzΓ => ?_
        · obtain ⟨rfl, rfl⟩ := hg.eq_of_eq i k u hu' v hv he.symm
          simpa using hN
        · obtain ⟨k, s, ⟨-, hs⟩, rfl⟩ := hz hzΓ
          split_ifs at hs with hk
          · exact ⟨s, hs, by rw [hk]⟩
          · exact hs.elim
      · have h1 : A ((1 - a) • R (g i u) + a • V (g i u)) = b * A _ :=
          (congrArg A h).trans (map_smul A b _)
        rw [← hA (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (g i) u (1 : ℝ)), (hgβ i).apply_eq_zero, mul_zero, map_add,
          map_smul, map_smul, hAR, smul_eq_mul, smul_eq_mul, mul_one] at h1
        rcases ha.1.eq_or_lt with rfl | ha0
        · simp at h1
        · linarith [mul_pos ha0 hAV, ha.2]
  obtain ⟨k, ψ, hk, hk0, hkV, hψ, hψΓ, hkψ⟩ :=
    FurtherProofs.ContactClass.exists_isotopy_of_sameSide hΓ hR hV (f := fun y => -(π y).im)
      (Eventually.mono (L.isClosed_carrier.isOpen_compl.mem_nhdsSet.2 fun x hx => (hΓL x hx).2) hf)
      (fun x hx => by simp [(hΓL x hx).1]) hfR hside
  refine ⟨ψ, hψ, hψΓ, fun x hx => ?_⟩
  have h1 : (ψ 1).symm x = x := by
    conv_lhs => rw [← hψΓ 1 x hx]
    exact (ψ 1).symm_apply_apply x
  have h2 : (fun y => -(π ((ψ 1).symm y)).im) =ᶠ[𝓝 x] k := by
    have h3 : Tendsto (ψ 1).symm (𝓝 x) (𝓝 x) := by
      simpa only [h1] using (ψ 1).symm.continuous.tendsto x
    filter_upwards [h3.eventually (hkψ.filter_mono (nhds_le_nhdsSet hx))] with y hy
    rw [← hy, (ψ 1).apply_symm_apply]
  rw [rate, h2.mfderiv_eq]
  exact hkV x hx

end ContactClass
