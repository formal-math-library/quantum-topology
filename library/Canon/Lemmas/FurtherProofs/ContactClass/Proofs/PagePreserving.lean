/-
Contact forms adapted to an open book and diffeomorphisms that keep the pages.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms

/-!
# Diffeomorphisms that keep the pages

The pull-back of a form adapted to an open book, along a map that carries another open book to it,
is adapted to the other open book.  So on a closed manifold the pull-back of an adapted contact form
along a diffeomorphism that carries every page to itself is isotopic to the form, whether or not
the diffeomorphism is isotopic to the identity: a Legendrian curve may be moved by it.

## Main results

* `ContactClass.isAdapted_pullback`, `ContactClass.isAdapted_pullback_of_turn`: pull-backs of
  adapted forms are adapted.
* `ContactClass.isContactIsotopic_pullback`: moving the points inside the pages does not change the
  contact structure.
-/

open Set Filter Module GaugeAnalysis.ContactExistence Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ContactClass

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace Space3 N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n} {π : M → ℂ} {π' : N → ℂ}

/-- The pull-back of an adapted form along a map that carries the pages of one open book to those of
another, with all angles turned by the same amount, is adapted. -/
theorem isAdapted_pullback_of_turn [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o' L' π')
    {ψ : M → N} (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (ho : o.Preserves o' ψ)
    (hL : ∀ i t, ψ (L i t) = L' i t) {u : ℂ} (hu : ‖u‖ = 1)
    (hπ : ∀ x ∉ ⋃ i, range (L i), ψ x ∉ ⋃ i, range (L' i) ∧ π' (ψ x) = u * π x)
    {α : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hα' : IsSupportingOpenBook.IsAdapted o' L' π' α) :
    IsSupportingOpenBook.IsAdapted o L π (Manifold.pullback (𝓡 3) (𝓡 3) ψ α) := by
  refine ⟨fun i t => ?_, fun x hx b hb h01 h2 => ?_⟩
  · have h := mfderiv_comp_apply t (hψ.mdifferentiableAt (by simp))
      ((L.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)
    have h' := hα'.1 i t
    rw [← funext (hL i)] at h'
    rw [Manifold.pullback_apply]
    refine lt_of_lt_of_eq h' (congrArg _ (funext fun _ => ?_))
    exact h
  · obtain ⟨A, hA, hAo⟩ := ho x
    obtain ⟨hx', hπx⟩ := hπ x hx
    have hd : ∀ v, conj (π x) * dC π x v = conj (π' (ψ x)) * dC π' (ψ x) (A v) := fun v => by
      have hu' : conj u * u = 1 := by rw [Complex.conj_mul', hu]; simp
      have he : π =ᶠ[𝓝 x] (ContinuousLinearMap.mul ℝ ℂ (conj u)) ∘ π' ∘ ψ := by
        filter_upwards [L.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
        simp [(hπ y hy).2, ← mul_assoc, hu']
      have h1 := (hB.1 _ hx').1.mdifferentiableAt (by simp)
      have h2 := hψ.mdifferentiableAt (x := x) (by simp)
      have h := mfderiv_comp_apply x
        (ContinuousLinearMap.mul ℝ ℂ (conj u)).differentiableAt.mdifferentiableAt (h1.comp x h2) v
      rw [← he.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
      have h3 : dC π x v = conj u * dC π' (ψ x) (A v) :=
        h.trans (congrArg (conj u * ·) ((mfderiv_comp_apply x h1 h2 v).trans
          (congrArg (dC π' (ψ x)) (hA v)).symm))
      rw [h3, hπx, map_mul, mul_left_comm, ← mul_assoc]
    have hb' : (b.map A).orientation = o'.toFun (ψ x) := by
      rw [Basis.orientation_map, hb]
      refine Eq.trans ?_ hAo
      generalize Orientation.map (Fin (finrank ℝ Space3)) A (o.toFun x) = w
      induction w using Module.Ray.ind with | _ u hu => ?_
      rfl
    have h := hα'.2 (ψ x) hx' (b.map A) hb'
      (fun k hk => (congrArg Complex.im (hd _)).symm.trans (h01 k hk))
      (lt_of_lt_of_eq h2 (congrArg Complex.im (hd _)))
    rw [Manifold.extDeriv_pullback hα hψ, Manifold.pullback_apply]
    refine lt_of_lt_of_eq h (congrArg _ (funext fun i => ?_))
    fin_cases i
    exacts [hA _, hA _]

/-- The pull-back of an adapted form along a map of open books is adapted. -/
theorem isAdapted_pullback [T2Space M] (hB : IsSupportingOpenBook.IsOpenBook o' L' π') {ψ : M → N}
    (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ) (ho : o.Preserves o' ψ) (hL : ∀ i t, ψ (L i t) = L' i t)
    (hπ : ∀ x ∉ ⋃ i, range (L i), ψ x ∉ ⋃ i, range (L' i) ∧ π' (ψ x) = π x)
    {α : (y : N) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold.IsSmoothForm (𝓡 3) α)
    (hα' : IsSupportingOpenBook.IsAdapted o' L' π' α) :
    IsSupportingOpenBook.IsAdapted o L π (Manifold.pullback (𝓡 3) (𝓡 3) ψ α) :=
  isAdapted_pullback_of_turn hB hψ ho hL (u := 1) (by simp)
    (fun x hx => by simpa only [one_mul] using hπ x hx) hα hα'

/-- **Moving the points inside the pages does not change the contact structure**: the pull-back of
an adapted contact form along a map that keeps the pages and the binding is isotopic to the form. -/
theorem isContactIsotopic_pullback [T2Space M] [CompactSpace M]
    (hB : IsSupportingOpenBook.IsOpenBook o L π) {ψ : M → M} (hψ : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ)
    (ho : o.Preserves o ψ) (hL : ∀ i t, ψ (L i t) = L i t)
    (hπ : ∀ x ∉ ⋃ i, range (L i), ψ x ∉ ⋃ i, range (L i) ∧ π (ψ x) = π x)
    {α : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsContactForm o α)
    (hα' : IsSupportingOpenBook.IsAdapted o L π α) :
    IsContactIsotopic o α (Manifold.pullback (𝓡 3) (𝓡 3) ψ α) :=
  isContactIsotopic_of_isAdapted hB hα hα' (isContactForm_pullback hα hψ ho)
    (isAdapted_pullback hB hψ ho hL hπ hα.1 hα')

end ContactClass
