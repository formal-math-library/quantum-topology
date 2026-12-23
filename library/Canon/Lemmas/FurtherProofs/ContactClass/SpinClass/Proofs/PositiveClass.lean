/-
The class of the fields that are positive on a contact form, and fields across the pages.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold3.ReebVector
import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookField

/-!
# The class of a contact structure

The fields on which a contact form is positive have one class, which isotopies of the structure do
not change.  If an open book supports the structure, it is the class of the fields across the
pages.

## Main results

* `FurtherProofs.ContactClass.mk_eq_mk_of_isContactIsotopic`: isotopies keep the class.
* `FurtherProofs.ContactClass.mk_eq_mk_of_isSupportingOpenBook`: the fields across the pages.
-/

open Set Function Filter Module ComplexConjugate SmoothEulerStructure Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Fields joined by segments without zeros have one class. -/
theorem mk_eq_mk_of_segment {u v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, (1 - t) • u q + t • v q ≠ 0) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv := by
  refine Quotient.sound (fun x => ⟨fun t q => (1 - t) • u q + t • v q, ?_, fun t ht y _ =>
    ⟨h t ht y, fun hb => ?_⟩, fun y _ => ⟨by simp, by simp⟩⟩)
  · exact (Manifold.continuous_tangent_smul_add_smul (p := fun p : ℝ × M => p.2)
      (σ := fun p => u p.2) (τ := fun p => v p.2) (hu.1.comp continuous_snd)
      (hv.1.comp continuous_snd) (by fun_prop) (by fun_prop)).continuousOn
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact absurd hb (notMem_empty y)

/-- A smooth family of one-forms is continuous on a continuous field. -/
theorem continuous_family_apply {A : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hA : ∀ x₀ : M, ContDiffOn ℝ ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Manifold.formInChartB (𝓡 3) x₀ (A p.1) p.2)
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target)) {v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun p : ℝ × M => A p.1 p.2 fun _ => v p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ => ?_
  have hsrc : (extChartAt (𝓡 3) x₀).source ∈ 𝓝 x₀ := extChartAt_source_mem_nhds x₀
  have h1 := ((hA x₀).continuousOn).comp (f := fun p : ℝ × M => (p.1, extChartAt (𝓡 3) x₀ p.2))
    (s := univ ×ˢ (extChartAt (𝓡 3) x₀).source)
    (continuous_fst.continuousOn.prodMk ((continuousOn_extChartAt x₀).comp continuousOn_snd
      fun p hp => hp.2)) fun p hp => ⟨trivial, (extChartAt (𝓡 3) x₀).map_source hp.2⟩
  have h2 := ((FiberBundle.continuousAt_totalSpace (EuclideanSpace ℝ (Fin 3))
    (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) (x₀ := x₀)).1 hv.continuousAt).2
  have h3 : ContinuousAt (fun p : ℝ × M => Manifold.formInChartB (𝓡 3) x₀ (A p.1)
      (extChartAt (𝓡 3) x₀ p.2) fun _ => (trivializationAt (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3)) x₀ ⟨p.2, v p.2⟩).2) (t₀, x₀) :=
    (h1.continuousAt (prod_mem_nhds univ_mem hsrc)).eval
      (continuousAt_pi.2 fun _ => ContinuousAt.comp (f := Prod.snd) (x := (t₀, x₀)) h2
        continuousAt_snd)
  refine h3.congr ?_
  filter_upwards [continuousAt_snd.eventually_mem hsrc] with p hp
  have key : ∀ x, x = p.2 → ∀ w : EuclideanSpace ℝ (Fin 3),
      tangentCoordChange (𝓡 3) x₀ p.2 p.2 w = v p.2 →
      A p.1 x (fun _ => tangentCoordChange (𝓡 3) x₀ x x w) = A p.1 p.2 fun _ => v p.2 := by
    rintro x rfl w hw
    rw [hw]
  refine (Manifold.formInChart_apply _ _ _ _).trans
    (key _ ((extChartAt (𝓡 3) x₀).left_inv hp) _ ?_)
  have h4 := mem_extChartAt_source (I := 𝓡 3) p.2
  exact (tangentCoordChange_comp ⟨⟨h4, hp⟩, h4⟩).trans (tangentCoordChange_self h4)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A one-form is linear. -/
theorem apply_add_smul (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) {q : M} (a b : ℝ)
    (u v : TangentSpace (𝓡 3) q) :
    (α q fun _ => a • u + b • v) = a * (α q fun _ => u) + b * α q fun _ => v := by
  let l : TangentSpace (𝓡 3) q →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm (α q)
  show l (a • u + b • v) = a * l u + b * l v
  simp

/-- Fields on which one form is positive have one class. -/
theorem mk_eq_mk_of_pos {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {u v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (hαu : ∀ q, 0 < α q fun _ => u q) (hαv : ∀ q, 0 < α q fun _ => v q) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv := by
  refine mk_eq_mk_of_segment hu hv fun t ht q e => ?_
  have h := apply_add_smul α (1 - t) t (u q) (v q)
  rw [e] at h
  have h0 : (α q fun _ => (0 : TangentSpace (𝓡 3) q)) = 0 := by
    simpa using apply_add_smul α 0 0 (u q) (v q)
  have h1 := mul_nonneg (sub_nonneg.2 ht.2) (hαu q).le
  rcases ht.1.eq_or_lt with h2 | h2
  · rw [← h2] at h
    linarith [hαu q]
  · linarith [mul_pos h2 (hαv q)]

/-- A smooth one-form is continuous on a continuous field. -/
theorem continuous_apply {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : Manifold.IsSmoothForm (𝓡 3) α) {v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun q : M => α q fun _ => v q :=
  (continuous_family_apply (A := fun _ => α)
    (fun x₀ => (hα x₀).comp contDiffOn_snd fun _ hp => hp.2) hv).comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

variable [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A field on which a contact form is positive. -/
theorem exists_field_pos (hα : IsContactForm o α) : ∃ v : ∀ q : M, TangentSpace (𝓡 3) q,
    IsRelativeVectorField (𝓡 3) v ∧ ∀ q, 0 < α q fun _ => v q := by
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {v | 0 < α x fun _ => v})
    (fun x => ?_) (fun x₀ => ?_)).elim fun v hv => ⟨v, ⟨v.contMDiff.continuous, fun q e => ?_,
      fun q hq => ?_⟩, hv⟩
  · intro u hu v hv a b ha hb hab
    show 0 < α x fun _ => a • u + b • v
    rw [apply_add_smul]
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      simpa [hab] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hu) (mul_nonneg hb hv.le)
  · obtain ⟨r, hr, -⟩ := Reeb.existsUnique_isReebVector hα x₀
    obtain ⟨σ, hσ, hσ₀⟩ := FiberBundle.exists_contMDiff_section_eq (I := 𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) (V := (TangentSpace (𝓡 3) : M → Type _)) (x := x₀)
      (show TangentSpace (𝓡 3) x₀ from r)
    have h0 : 0 < α x₀ fun _ => σ x₀ := by
      rw [hσ₀, hr.1]
      exact one_pos
    exact ⟨_, (continuous_apply hα.1 hσ.continuous).continuousAt.eventually_const_lt h0, σ,
      hσ.contMDiffOn, fun y hy => hy⟩
  · have h : 0 < α q fun _ => v q := hv q
    have h0 : (α q fun _ => (0 : TangentSpace (𝓡 3) q)) = 0 := by
      simpa using apply_add_smul α 0 0 (v q) (v q)
    rw [e, h0] at h
    exact lt_irrefl _ h
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

/-- **Isotopies keep the class** of the fields on which the form is positive. -/
theorem mk_eq_mk_of_isContactIsotopic (h : IsContactIsotopic o α β)
    {u v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (hαu : ∀ q, 0 < α q fun _ => u q) (hβv : ∀ q, 0 < β q fun _ => v q) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv := by
  obtain ⟨-, -, A, hA, hc, rfl, rfl⟩ := h
  choose w hw hAw using fun t => exists_field_pos (hc t)
  have hloc : IsLocallyConstant fun t => Manifold.VectorFieldClass.mk (w t) (hw t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t₀)
      (P := fun t q => 0 < A t q fun _ => w t₀ q) fun q _ =>
        (continuous_family_apply hA (hw t₀).1).continuousAt.eventually_const_lt (hAw t₀ q)
    filter_upwards [h1] with t ht
    exact mk_eq_mk_of_pos (hw t) (hw t₀) (hAw t) fun q => ht q trivial
  exact (mk_eq_mk_of_pos hu (hw 0) hαu (hAw 0)).trans
    ((hloc.apply_eq_of_preconnectedSpace 0 1).trans (mk_eq_mk_of_pos (hw 1) hv (hAw 1) hβv))

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}

omit [CompactSpace M] in
/-- Off the binding some vector turns forward and is positive on an adapted contact form. -/
theorem exists_vector_pos (hB : IsSupportingOpenBook.IsOpenBook o L θ) (hα : IsContactForm o α)
    (hα' : IsSupportingOpenBook.IsAdapted o L θ α) {x : M} (hx : x ∉ ⋃ i, range (L i)) :
    ∃ v : TangentSpace (𝓡 3) x, (0 < α x fun _ => v) ∧ 0 < angularSpeed θ x v := by
  have hθ : angularSpeed θ x ≠ 0 := fun h => (hB.1 x hx).2.2 <| ContinuousLinearMap.ext fun v =>
    _root_.ContactClass.dC_eq_zero_of_im_eq_zero hB hx (LinearMap.congr_fun h v)
  obtain ⟨b, hb, h0, h1, h2⟩ := _root_.ContactClass.exists_orientation_frame (o.toFun x) hθ
  have hpos := hα'.2 x hx b hb (fun k hk => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    exacts [h0, h1]) h2
  let c : Fin 3 → TangentSpace (𝓡 3) x := fun k => b (finCongr finrank_euclideanSpace_fin.symm k)
  let κ := Manifold.extDeriv (𝓡 3) α x
  have hvol : 0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x ![c 0, c 1, c 2] := by
    rw [show ![c 0, c 1, c 2] = c by funext k; fin_cases k <;> rfl]
    exact hα.2 x b hb
  rw [Manifold.wedgeOne_apply_two] at hvol
  have h3 : ∀ v : TangentSpace (𝓡 3) x, α x ![v] = α x fun _ => v := fun v =>
    congrArg (α x) (funext fun k => by fin_cases k; rfl)
  refine ⟨(1 : ℝ) • (κ ![c 1, c 2] • c 0 + -κ ![c 0, c 2] • c 1) + κ ![c 0, c 1] • c 2, ?_, ?_⟩
  · rw [apply_add_smul, apply_add_smul]
    simp only [h3, ContinuousLinearMap.mul_apply'] at hvol
    exact hvol.trans_eq (by ring)
  · have h4 : angularSpeed θ x (c 0) = 0 := h0
    have h5 : angularSpeed θ x (c 1) = 0 := h1
    simp only [map_add, map_smul, h4, h5, smul_eq_mul, mul_zero, add_zero, zero_add]
    exact mul_pos hpos h2

/-- **A field across the pages on which an adapted form is positive.** -/
theorem exists_isBookField_pos (hB : IsSupportingOpenBook.IsOpenBook o L θ) (hα : IsContactForm o α)
    (hα' : IsSupportingOpenBook.IsAdapted o L θ α) : ∃ v : ∀ q : M, TangentSpace (𝓡 3) q,
    IsRelativeVectorField (𝓡 3) v ∧ IsBookField L θ v ∧ ∀ q, 0 < α q fun _ => v q := by
  obtain ⟨T, hT, hθ⟩ := hB.2.2
  obtain ⟨b, hb, hbook⟩ := exists_isBookField hB.1 hθ
  have hBc : IsClosed (⋃ i, range (L i)) := L.isClosed_carrier
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {v | (0 < α x fun _ => v) ∧ (x ∉ ⋃ i, range (L i) → 0 < angularSpeed θ x v) ∧
      ∀ i t, L i t = x → ∃ a : ℝ, 0 < a ∧ (show EuclideanSpace ℝ (Fin 3) from v) =
        a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)})
    (fun x => ?_) (fun x₀ => ?_)).elim fun v hv => ⟨v, ⟨v.contMDiff.continuous, fun q e => ?_,
      fun q hq => ?_⟩, ⟨fun q hq => (hv q).2.1 hq, fun i t => (hv _).2.2 i t rfl⟩,
      fun q => (hv q).1⟩
  · rintro u ⟨hu, hu', hu''⟩ v ⟨hv, hv', hv''⟩ a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab, zero_smul, zero_add, one_smul]
      exact ⟨hv, hv', hv''⟩
    refine ⟨?_, fun hx => ?_, fun i t ht => ?_⟩
    · rw [apply_add_smul]
      exact add_pos_of_pos_of_nonneg (mul_pos ha hu) (mul_nonneg hb hv.le)
    · rw [map_add, map_smul, map_smul]
      exact add_pos_of_pos_of_nonneg (mul_pos ha (hu' hx)) (mul_nonneg hb (hv' hx).le)
    · obtain ⟨c, hc, hc'⟩ := hu'' i t ht
      obtain ⟨d, hd, hd'⟩ := hv'' i t ht
      refine ⟨a * c + b * d, add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb hd.le), ?_⟩
      rw [add_smul, mul_smul, mul_smul, ← hc', ← hd']
      rfl
  · by_cases hx₀ : x₀ ∈ ⋃ i, range (L i)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx₀
      have h0 : 0 < α (L i t) fun _ => b (L i t) := by
        obtain ⟨a, ha, ha'⟩ := hbook.core i t
        have h1 := apply_add_smul α a 0 (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t (1 : ℝ)) (b (L i t))
        rw [zero_smul, add_zero, zero_mul, add_zero] at h1
        rw [ha']
        exact (mul_pos ha (hα'.1 i t)).trans_eq h1.symm
      exact ⟨_, (continuous_apply hα.1 hb.continuous).continuousAt.eventually_const_lt h0, b,
        hb.contMDiffOn, fun y hy => ⟨hy, hbook.pos y, fun j r hr => hr ▸ hbook.core j r⟩⟩
    · obtain ⟨v, hv, hv'⟩ := exists_vector_pos hB hα hα' hx₀
      obtain ⟨σ, hσ, hσ₀⟩ := FiberBundle.exists_contMDiff_section_eq (I := 𝓡 3)
        (EuclideanSpace ℝ (Fin 3)) (V := (TangentSpace (𝓡 3) : M → Type _)) (x := x₀) v
      rw [← hσ₀] at hv hv'
      have h1 := (continuousOn_angularSpeed (fun x hx => (hB.1 x hx).1) hσ hBc).continuousAt
        (hBc.isOpen_compl.mem_nhds hx₀)
      exact ⟨_, ((continuous_apply hα.1 hσ.continuous).continuousAt.eventually_const_lt hv).and
        ((h1.eventually_const_lt hv').and (hBc.isOpen_compl.mem_nhds hx₀)), σ, hσ.contMDiffOn,
        fun y hy => ⟨hy.1, fun _ => hy.2.1, fun j r hr => (hy.2.2 (mem_iUnion.2 ⟨j, r, hr⟩)).elim⟩⟩
  · have h : 0 < α q fun _ => v q := (hv q).1
    have h0 : (α q fun _ => (0 : TangentSpace (𝓡 3) q)) = 0 := by
      simpa using apply_add_smul α 0 0 (v q) (v q)
    rw [e, h0] at h
    exact lt_irrefl _ h
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

omit [T2Space M] [CompactSpace M] in
/-- Fields across the pages of one open book have one class. -/
theorem IsBookField.mk_eq_mk {u v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (hu' : IsBookField L θ u) (hv' : IsBookField L θ v) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv := by
  refine mk_eq_mk_of_segment hu hv fun t ht q e => ?_
  by_cases hq : q ∈ ⋃ i, range (L i)
  · obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨a, ha, ha'⟩ := hu'.core i r
    obtain ⟨b, hb, hb'⟩ := hv'.core i r
    have h0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) r (1 : ℝ) ≠ 0 := fun h =>
      L.mfderiv_ne_zero i r (ContinuousLinearMap.ext_ring h)
    rw [ha', hb', smul_smul, smul_smul, ← add_smul] at e
    have h1 := (smul_eq_zero.1 e).resolve_right h0
    have h2 := mul_nonneg (sub_nonneg.2 ht.2) ha.le
    rcases ht.1.eq_or_lt with h3 | h3
    · rw [← h3] at h1
      linarith
    · linarith [mul_pos h3 hb]
  · have h := congrArg (angularSpeed θ q) e
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h
    have h1 := mul_nonneg (sub_nonneg.2 ht.2) (hu'.pos q hq).le
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2] at h
      linarith [hu'.pos q hq]
    · linarith [mul_pos h2 (hv'.pos q hq)]

/-- **The class of a contact structure** that an open book supports is the class of the fields
across the pages. -/
theorem mk_eq_mk_of_isSupportingOpenBook (h : IsSupportingOpenBook o α L θ)
    {u v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (hαu : ∀ q, 0 < α q fun _ => u q) (hv' : IsBookField L θ v) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv := by
  obtain ⟨-, hB, α', hαα', hα'⟩ := h
  obtain ⟨w, hw, hw', hαw⟩ := exists_isBookField_pos hB (by
    obtain ⟨-, -, A, -, hA, -, rfl⟩ := hαα'
    exact hA 1) hα'
  exact (mk_eq_mk_of_isContactIsotopic hαα' hu hw hαu hαw).trans (hw'.mk_eq_mk hw hv hv')

end FurtherProofs.ContactClass
