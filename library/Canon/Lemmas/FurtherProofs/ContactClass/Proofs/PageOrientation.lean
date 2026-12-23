/-
The closed page of an open book is oriented.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedExistence

/-!
# The orientation of a page

The closed page of angle `π` of an open book, given as an immersed surface with boundary, has an
orientation which, off the binding and followed by a vector that turns forward, is that of the
three-manifold.  The page is a regular level set of the imaginary part of the book function.

## Main results

* `ContactClass.exists_pageOrientation`: the orientation.
-/

open Set Function Module Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace ContactClass

/-- A basis of a space of dimension three that extends one of an immersed plane by a vector has
the orientation of the plane followed by the line of the vector. -/
theorem carriesOrientation_normalExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E]
    (h : finrank ℝ E = 2) (h' : finrank ℝ E' = 3) {ι : E →L[ℝ] E'}
    (a : Basis (Fin (finrank ℝ E)) ℝ E) (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (c : Basis (Fin (finrank ℝ E')) ℝ E') {w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))}
    (hc : c.orientation = w) (hb : ∀ i, b i = 1)
    (h0 : c (finCongr h'.symm 0) = ι (a (finCongr h.symm 0)))
    (h1 : c (finCongr h'.symm 1) = ι (a (finCongr h.symm 1))) :
    Manifold.CarriesOrientation (E := E × ℝ) (E' := E')
      (_root_.Orientation.prod a.orientation b.orientation) w
      (Manifold.normalExtension ι (c (finCongr h'.symm 2))) := by
  subst hc
  have hE : finrank ℝ (E × ℝ) = finrank ℝ E' := by
    rw [finrank_prod, finrank_self, h, h']
  let e := _root_.Orientation.finSumFinrankEquiv ℝ E ℝ
  let B := (a.prod b).reindex e
  have hk : ∀ k, Manifold.normalExtension ι (c (finCongr h'.symm 2)) (B k) =
      c (finCongr hE k) := by
    intro k
    obtain ⟨s, rfl⟩ := e.surjective k
    rcases s with i | i
    · obtain ⟨i, rfl⟩ := (finCongr h.symm).surjective i
      have hB : B (e (Sum.inl (finCongr h.symm i))) = (a (finCongr h.symm i), 0) := by
        simp [B]
      rw [hB, Manifold.normalExtension_apply, zero_smul, add_zero]
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    · have hB : B (e (Sum.inr i)) = (0, 1) := by simp [B, hb]
      rw [hB, Manifold.normalExtension_apply, map_zero, zero_add, one_smul]
      congr 1
      have hi : (i : ℕ) = 0 := by have := i.2; simp only [finrank_self] at this; omega
      refine Fin.ext ?_
      simp [e, _root_.Orientation.finSumFinrankEquiv, h, hi]
  refine ⟨B.equiv c (finCongr hE), fun v => ?_, ?_⟩
  · refine LinearMap.congr_fun (B.ext (f₁ := (B.equiv c (finCongr hE) : E × ℝ →ₗ[ℝ] E'))
      (f₂ := (Manifold.normalExtension ι (c (finCongr h'.symm 2)) : E × ℝ →ₗ[ℝ] E'))
      fun k => ?_) v
    exact (B.equiv_apply k c _).trans (hk k).symm
  · rw [_root_.Orientation.prod_basis_orientation, ← Basis.orientation_map,
      ← Basis.orientation_reindex]
    refine congrArg _ (Basis.eq_of_apply_eq fun k => ?_)
    simp [B, e]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {T : Knot.Tube L} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [IsManifold (𝓡∂ 2) ∞ P] {j : P → M}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The differential of the negative of the imaginary part of a complex function. -/
theorem mvfderiv_neg_im {F : M → ℂ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (x : M)
    (v : TangentSpace (𝓡 3) x) : mvfderiv (𝓡 3) (fun y => -(F y).im) x v = -(dC F x v).im := by
  have h := mfderiv_comp_apply (g := -Complex.imCLM) (f := F) x
    (-Complex.imCLM).mdifferentiableAt (hF.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact h

/-- **The orientation of a page.**  The closed page of angle `π` of an open book has an orientation
which, at a point off the binding and followed by a vector that turns forward, is that of the
three-manifold. -/
theorem exists_pageOrientation (hB : IsSupportingOpenBook.IsOpenBook o L π)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hj : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j) (hj' : ∀ p, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j p))
    (hjr : range j = (⋃ i, range (L i)) ∪ {x | π x = -1}) :
    ∃ oP : Manifold.Orientation (𝓡∂ 2) P, ∀ p, j p ∉ ⋃ i, range (L i) →
      ∀ (a : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) p))
        (c : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) (j p))),
        c.orientation = o.toFun (j p) →
        frame c 0 = mfderiv (𝓡∂ 2) (𝓡 3) j p (a (finCongr finrank_euclideanSpace_fin.symm 0)) →
        frame c 1 = mfderiv (𝓡∂ 2) (𝓡 3) j p (a (finCongr finrank_euclideanSpace_fin.symm 1)) →
        0 < (conj (π (j p)) * dC π (j p) (frame c 2)).im → a.orientation = oP.toFun p := by
  have hF := contMDiff_bookFunction (T := T) (fun x hx => (hB.1 x hx).1) hπ
  have hone := fun x hx => (hB.1 x hx).2.1
  have hoff : ∀ p, j p ∉ ⋃ i, range (L i) → π (j p) = -1 := fun p hp =>
    ((hjr ▸ mem_range_self p : j p ∈ (⋃ i, range (L i)) ∪ {x | π x = -1})).resolve_left hp
  -- off the binding the function grows in the direction in which the book turns
  have hdir : ∀ p, j p ∉ ⋃ i, range (L i) → ∀ v : TangentSpace (𝓡 3) (j p),
      mvfderiv (𝓡 3) (fun y => -(bookFunction π T y).im) (j p) v =
        ‖bookFunction π T (j p)‖ * (conj (π (j p)) * dC π (j p) v).im := by
    intro p hp v
    obtain ⟨r, hr⟩ := exists_dC_bookFunction_eq_add hB hπ hp v
    rw [mvfderiv_neg_im hF, hr, hoff p hp]
    simp
  have hFj : ∀ p, -(bookFunction π T (j p)).im = 0 := by
    intro p
    by_cases hp : j p ∈ ⋃ i, range (L i)
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
      rw [← ht, ← T.core i t, bookFunction_apply, radialMap_of_le (by norm_num)]
      simp
    · rw [(bookFunction_eq_norm_mul hone hπ hp).1, hoff p hp]
      simp
  have hreg : ∀ p, mvfderiv (𝓡 3) (fun y => -(bookFunction π T y).im) (j p) ≠ 0 := by
    intro p h
    by_cases hp : j p ∈ ⋃ i, range (L i)
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hp
      have h1 := mfderiv_bookFunction_apply (T := T) (fun x hx => (hB.1 x hx).1) hπ i (t, 0)
        (0, Complex.I)
      rw [fderiv_radialMap_zero] at h1
      have h2 := mvfderiv_neg_im hF (T i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, 0)
        (0, Complex.I))
      rw [dC, h1] at h2
      rw [← ht, ← T.core i t] at h
      rw [h] at h2
      simp at h2
    · refine (hB.1 _ hp).2.2 (ContinuousLinearMap.ext fun v =>
        dC_eq_zero_of_im_eq_zero hB hp ?_)
      have h1 := hdir p hp v
      rw [h] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left
        (norm_ne_zero_iff.2 (bookFunction_eq_norm_mul hone hπ hp).2)
  let b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  have : IsManifold (𝓡∂ 2) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨oP, hoP⟩ := o.exists_coorientation b.orientation (hj.of_le (by simp))
    (((-Complex.imCLM).contMDiff.comp hF).of_le (by simp)) hFj hj' hreg (by simp)
  refine ⟨oP, fun p hp a c hc h0 h1 h2 => ?_⟩
  have h3 := hoP p (frame c 2) (lt_of_lt_of_eq
    (mul_pos (norm_pos_iff.2 (bookFunction_eq_norm_mul hone hπ hp).2) h2) (hdir p hp _).symm)
  have h4 := carriesOrientation_normalExtension (E := EuclideanSpace ℝ (Fin 2)) (E' := Space3)
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin (ι := mfderiv (𝓡∂ 2) (𝓡 3) j p)
    a b c hc (fun i => by simp [b]) h0 h1
  exact Manifold.eq_of_orientation_prod_eq (h4.eq_left h3)

end ContactClass
