/-
Open books have explicit pages.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.BandedLiouville
import Canon.Lemmas.FurtherProofs.ContactClass.BandedPage
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BindingPositive
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.NormalContact
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PageOrientation
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.GreatCircleFix

/-!
# Explicit pages

An open book of a closed connected three-manifold has a page with coordinates in a disc with bands,
as they are needed for an adapted contact form in normal form.

## Main results

* `ContactClass.exists_isBookPage_scale`: the explicit page of given coordinates.
* `ContactClass.exists_isBookPage`: the explicit page.
* `ContactClass.exists_isContactForm_isAdapted`: every open book has an adapted contact form.
-/

open Set Function Module Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

/-- Two independent vectors of the plane are a basis. -/
theorem exists_basis_apply {a b : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![a, b]) :
    ∃ A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      A (finCongr finrank_euclideanSpace_fin.symm 0) = a ∧
      A (finCongr finrank_euclideanSpace_fin.symm 1) = b := by
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank h (by simp)).reindex
    (finCongr finrank_euclideanSpace_fin.symm), ?_, ?_⟩ <;>
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, coe_basisOfLinearIndependentOfCardEqFinrank] <;>
  rfl

/-- A two-form that is positive on the positive bases does not vanish on independent vectors. -/
theorem apply_ne_zero_of_forall_pos {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {β : EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      A.orientation = o → 0 < β ![A (finCongr finrank_euclideanSpace_fin.symm 0),
        A (finCongr finrank_euclideanSpace_fin.symm 1)])
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : LinearIndependent ℝ ![a, b]) : β ![a, b] ≠ 0 := by
  obtain ⟨A, rfl, rfl⟩ := exists_basis_apply hab
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
  have h1 := h _ (A.orientation_adjustToOrientation o)
  have hu (a b c : EuclideanSpace ℝ (Fin 2)) :
      update ![a, b] 0 c = ![c, b] ∧ update ![a, b] 1 c = ![a, c] := by
    constructor <;> funext i <;> fin_cases i <;> rfl
  have h2 (a b) : β.toMultilinearMap ![-a, b] = -β.toMultilinearMap ![a, b] := by
    simpa only [hu] using β.toMultilinearMap.map_update_neg ![a, b] 0 a
  have h3 (a b) : β.toMultilinearMap ![a, -b] = -β.toMultilinearMap ![a, b] := by
    simpa only [hu] using β.toMultilinearMap.map_update_neg ![a, b] 1 b
  intro h0
  refine h1.ne' ?_
  change β.toMultilinearMap _ = 0
  change β.toMultilinearMap _ = 0 at h0
  rcases A.adjustToOrientation_apply_eq_or_eq_neg o
    (finCongr finrank_euclideanSpace_fin.symm 0) with h4 | h4 <;>
  rcases A.adjustToOrientation_apply_eq_or_eq_neg o
    (finCongr finrank_euclideanSpace_fin.symm 1) with h5 | h5 <;>
  simp only [h4, h5, h2, h3, h0, neg_zero]

/-- Vectors that are mapped to the first two vectors of a frame are independent. -/
theorem linearIndependent_of_frame {V : Type*} [AddCommGroup V] [Module ℝ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] {x : M}
    (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x))
    {f : V →ₗ[ℝ] TangentSpace (𝓡 3) x} {a b : V}
    (h0 : frame c 0 = f a) (h1 : frame c 1 = f b) : LinearIndependent ℝ ![a, b] := by
  refine LinearIndependent.of_comp f ?_
  have h2 := c.linearIndependent.comp (finCongr finrank_euclideanSpace_fin.symm ∘ ![0, 1])
    ((Equiv.injective _).comp (by decide))
  convert h2 using 1
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **Coordinates of a page that keep its orientation make an explicit page**, with a turn of the
pages and thin tubes. -/
theorem exists_isBookPage_scale (hB : IsSupportingOpenBook.IsOpenBook o L π) {T : Knot.Tube L}
    (hT : T.PreservesOrientation o) (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] {j : P → M} (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) (hj : Injective j)
    (hj' : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j p))
    (hjr : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hjl : ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → P} {s : Set Z},
      ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s)
    {oP : Manifold.Orientation (𝓡∂ 2) P}
    (hoP : ∀ p, j p ∉ ⋃ i, range (L i) → ∀ (A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡∂ 2) p)) (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (j p))),
      c.orientation = o.toFun (j p) →
      frame c 0 = mfderiv (𝓡∂ 2) (𝓡 3) j p (A (finCongr finrank_euclideanSpace_fin.symm 0)) →
      frame c 1 = mfderiv (𝓡∂ 2) (𝓡 3) j p (A (finCongr finrank_euclideanSpace_fin.symm 1)) →
      0 < (conj (π (j p)) * dC π (j p) (frame c 2)).im → A.orientation = oP.toFun p)
    {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] [T2Space Y]
    {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hlam : B.IsLiouville lam) {φ : P → Y} (hφ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ) (hφi : Injective φ)
    (hφr : range φ = {y | 0 ≤ B.height y})
    (hφb : ∀ p, B.height (φ p) = 0 ↔ j p ∈ ⋃ i, range (L i))
    (hφp : ∀ p, ∀ A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) p), A.orientation = oP.toFun p → 0 < Manifold.extDeriv (𝓡 2) lam (φ p)
        fun i => mfderiv (𝓡∂ 2) (𝓡 2) φ p (A (finCongr finrank_euclideanSpace_fin.symm i))) :
    ∃ (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (ρ : ℝ), 0 < ρ ∧ ∀ (r : ℝ) (hr : 0 < r), r ≤ ρ →
      IsBookPage o π (T.scale r hr.ne') (fun t => H t) j B lam φ := by
  obtain ⟨H, hH, hHadd, ⟨-, hH0, hHL, hHπ⟩, hHT⟩ := exists_pageTurn hB.1 hπ
  have hpos : ∀ p, ∀ A : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) p), A.orientation = oP.toFun p → 0 < Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p (A (finCongr finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡∂ 2) (𝓡 2) φ p (A (finCongr finrank_euclideanSpace_fin.symm 1))] :=
    fun p A hA => lt_of_lt_of_eq (hφp p A hA) (congrArg _ (funext fun i => by
      fin_cases i <;> rfl))
  have hφp' : ∀ p, j p ∉ ⋃ i, range (L i) → ∀ (a b : TangentSpace (𝓡∂ 2) p)
      (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (j p))),
      c.orientation = o.toFun (j p) → frame c 0 = mfderiv (𝓡∂ 2) (𝓡 3) j p a →
      frame c 1 = mfderiv (𝓡∂ 2) (𝓡 3) j p b →
      0 < (conj (π (j p)) * dC π (j p) (frame c 2)).im → 0 < Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p b] := by
    intro p hp a b c hc h0 h1 h2
    obtain ⟨A, rfl, rfl⟩ := exists_basis_apply (linearIndependent_of_frame c
      (f := (mfderiv (𝓡∂ 2) (𝓡 3) j p).toLinearMap) h0 h1)
    exact hpos p A (hoP p hp A c hc h0 h1 h2)
  have hφn : ∀ p, ∀ a b : TangentSpace (𝓡∂ 2) p, LinearIndependent ℝ ![a, b] →
      Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p b] ≠ 0 := fun p a b h => by
    let β := (Manifold.extDeriv (𝓡 2) lam (φ p)).compContinuousLinearMap
      (mfderiv (𝓡∂ 2) (𝓡 2) φ p)
    have h1 : ∀ a b, β ![a, b] = Manifold.extDeriv (𝓡 2) lam (φ p)
        ![mfderiv (𝓡∂ 2) (𝓡 2) φ p a, mfderiv (𝓡∂ 2) (𝓡 2) φ p b] := fun a b =>
      congrArg (Manifold.extDeriv (𝓡 2) lam (φ p))
        (funext fun i : Fin 2 => by fin_cases i <;> rfl)
    rw [← h1]
    exact apply_ne_zero_of_forall_pos (o := oP.toFun p)
      (fun A hA => lt_of_lt_of_eq (hpos p A hA) (h1 _ _).symm) h
  obtain ⟨ρ, hρ, hρ'⟩ := hlam.exists_pos_tube hB hT hπ hjs hj hj' hjr hjl hφ
    (fun p => hφr.le (mem_range_self p)) hφb hφp' hφn
  refine ⟨H, min ρ 1, lt_min hρ one_pos, fun r hr hrρ => ⟨hB,
    Knot.Tube.scale_preservesOrientation' hT hr, fun i t w hw => ?_, hH, hH0, hHadd,
    fun t => hHL t, fun t x hx => ?_, fun i p hp t => ?_, hjs, hj, hj', hjr, hjl, hlam,
    hφ, hφi, hφr, hφb, hφp', fun i t s hs0 hs1 p hp a ha => ?_⟩⟩
  · rw [Knot.Tube.scale_apply, hπ i t _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hw),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  · exact (hHπ t x hx).trans (by rw [Circle.coe_exp])
  · refine (hHT i (p.1, (r : ℂ) * p.2) ?_ t).trans (congrArg (fun w => T i (p.1, w)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_le_one₀ (hrρ.trans (min_le_right _ _)) (norm_nonneg _) hp
    · rw [Circle.coe_exp]
      exact mul_left_comm _ _ _
  · have h1 : (r : ℂ) * -(s : ℂ) = -((r * s : ℝ) : ℂ) := by
      push_cast
      exact mul_neg _ _
    refine hρ' i t (r * s) (mul_nonneg hr.le hs0)
      ((mul_le_of_le_one_right hr.le hs1).trans (hrρ.trans (min_le_left _ _))) p
      (hp.trans (congrArg (fun w => T i (t, w)) h1)) a (ha.trans ?_)
    refine (mfderiv_scale_self T hr.ne' i (t, -(s : ℂ)) ((1 : ℝ), (0 : ℂ))).trans ?_
    rw [mul_zero]
    exact congrArg (fun w : ℂ => (show Space3 from
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) ((1 : ℝ), (0 : ℂ)))) h1

/-- **Every open book has an explicit page.** -/
theorem exists_isBookPage [ConnectedSpace M] (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hn : 0 < n) :
    ∃ (T : Knot.Tube L) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
      (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanHalfSpace 2) P)
      (_ : IsManifold (𝓡∂ 2) ∞ P) (_ : CompactSpace P) (_ : T2Space P) (_ : ConnectedSpace P)
      (j : P → M) (d : ℕ) (e : Fin d × Bool → Fin (2 * d)) (Y : Type) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y)
      (B : BandedPlane e Y) (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ) (φ : P → Y),
      IsBookPage o π T (fun t => H t) j B lam φ := by
  obtain ⟨T, hT, hπ⟩ := hB.2.2
  obtain ⟨P, _, _, _, _, _, _, -, j, hj, hjs, hj', hjr, hjb, -, hjl⟩ :=
    exists_pageSurface o hn hB.1 hπ
  obtain ⟨oP, hoP⟩ := exists_pageOrientation (o := o) hB hπ hjs hj' hjr
  have hP : ((𝓡∂ 2).boundary P).Nonempty := by
    rw [hjb]
    have h1 : L ⟨0, hn⟩ 0 ∈ ⋃ i, range (L i) := mem_iUnion.2 ⟨_, mem_range_self 0⟩
    obtain ⟨p, hp⟩ : L ⟨0, hn⟩ 0 ∈ range j := hjr ▸ Or.inl h1
    exact ⟨p, show j p ∈ _ from hp ▸ h1⟩
  obtain ⟨d, e, Y, _, _, _, _, B, -, hB'⟩ := exists_bandedPage oP hP
  obtain ⟨lam, hlam⟩ := B.exists_isLiouville
  obtain ⟨φ, hφ, hφi, hφr, hφb, hφp⟩ := hB' (Manifold.extDeriv (𝓡 2) lam)
    hlam.isSmoothForm.extDeriv fun y hy => hlam.extDeriv_ne_zero hy
  obtain ⟨H, ρ, hρ, h⟩ := exists_isBookPage_scale hB hT hπ hjs hj.injective hj' hjr hjl hoP hlam hφ
    hφi hφr (fun p => by rw [hφb, hjb]; rfl) hφp
  exact ⟨T.scale ρ hρ.ne', H, P, _, _, ‹_›, ‹_›, ‹_›, ‹_›, j, d, e, Y, _, _, ‹_›, ‹_›, B, lam, φ,
    h ρ hρ le_rfl⟩

/-- **Every open book supports a contact structure** (Thurston, Winkelnkemper). -/
theorem exists_isContactForm_isAdapted [ConnectedSpace M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) (hn : 0 < n) :
    ∃ α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
      IsContactForm o α ∧ IsSupportingOpenBook.IsAdapted o L π α := by
  obtain ⟨T, H, P, _, _, _, _, _, _, j, d, e, Y, _, _, _, _, B, lam, φ, h⟩ :=
    exists_isBookPage hB hn
  obtain ⟨α, -, hα, hα', -⟩ := h.exists_isSlabChart
  exact ⟨α, hα, hα'⟩

end ContactClass
