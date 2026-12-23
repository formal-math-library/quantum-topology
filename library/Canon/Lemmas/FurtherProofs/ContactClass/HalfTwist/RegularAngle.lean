/-
A complex function with regular zeros and regular angle is an open book.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Manifold3.OpenBook

/-!
# The open book of a function with regular zeros and regular angle

Let `s` be a smooth complex function on a closed three-manifold.  If its differential is onto at
its zeros and its angle has no critical point elsewhere, then the zeros are the binding and
`s / ‖s‖` is the angle of an open book.

## Main results

* `FurtherProofs.ContactClass.exists_openBook_of_regular_angle`: the open book.
-/

open Set Function ContactOpenBook
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **The open book of a function.**  A smooth complex function with a zero, with regular zeros and
without critical points of its angle off them is the angle of an open book with binding its
zeros. -/
theorem exists_openBook_of_regular_angle (o : Manifold.Orientation (𝓡 3) M) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x))
    (hang : ∀ x, s x ≠ 0 → ∃ v : TangentSpace (𝓡 3) x,
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im ≠ 0)
    (hzero : ∃ x, s x = 0) :
    ∃ B : Manifold3.OpenBook o, B.binding.carrier = {x | s x = 0} ∧
      B.proj = fun x => s x / (‖s x‖ : ℂ) := by
  obtain ⟨n, L, T, hL, hT, hTs⟩ := exists_link_tube_of_regular o hs hreg
  have hmem : ∀ x, x ∉ ⋃ i, range (L i) ↔ s x ≠ 0 := fun x => by
    rw [show (⋃ i, range (L i)) = L.carrier from rfl, hL]
    rfl
  set π : M → ℂ := fun x => s x / (‖s x‖ : ℂ)
  have hπd : ∀ x, s x ≠ 0 → ∀ v, (conj (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v)).im =
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im / ‖s x‖ ^ 2 := fun x hx v => by
    have hg := (contDiffAt_unit hx).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h := mfderiv_comp_apply x hg.mdifferentiableAt ((hs x).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h
    rw [show π = (fun z : ℂ => z / (‖z‖ : ℂ)) ∘ s from rfl, h]
    exact im_conj_unit_fderiv hx _
  have hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0 := fun x hx => by
    have hx' := (hmem x).1 hx
    refine ⟨(contDiffAt_unit hx').contMDiffAt.comp x (hs x), by simp [π, hx'], fun h0 => ?_⟩
    obtain ⟨v, hv⟩ := hang x hx'
    have h := hπd x hx' v
    rw [h0] at h
    have h' : (0 : ℝ) =
        (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im / ‖s x‖ ^ 2 := by
      rw [← h]
      show (0 : ℝ) = (conj (π x) * (0 : ℂ)).im
      simp
    exact (div_ne_zero hv (pow_ne_zero 2 (norm_ne_zero_iff.2 hx'))) h'.symm
  have hπT : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ) := fun i t w _ => by
    obtain ⟨c, hc, he⟩ := hTs i t w
    show s _ / (‖s _‖ : ℂ) = _
    rw [he, norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  obtain ⟨X, hX, -, hXπ⟩ := FarFloer.Contact.exists_turningField hsm hπT
  have hturn : ∀ x, 1 * ‖s x‖ ^ 2 ≤
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x))).im := fun x => by
    rcases eq_or_ne (s x) 0 with hx | hx
    · rw [hx, norm_zero, map_zero]
      refine le_of_eq ?_
      rw [zero_pow two_ne_zero, mul_zero]
      exact (congrArg Complex.im (zero_mul (M₀ := ℂ) _)).symm
    · have h := hπd x hx (X x)
      rw [hXπ x ((hmem x).2 hx)] at h
      have h1 : (conj (π x) * (Complex.I * π x)).im = 1 := by
        have h2 : ‖π x‖ = 1 := (hsm x ((hmem x).2 hx)).2.1
        rw [mul_left_comm, Complex.conj_mul', h2]
        simp
      rw [h1, eq_comm, div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))] at h
      exact h.symm.le
  have hopen : Manifold3.IsSupportingOpenBook.IsOpenBook o L π := by
    refine ⟨hsm, ?_, T, hT, hπT⟩
    have key : ∀ S : Set M, S = {x | s x = 0} →
        ∃ p : ↥(Sᶜ) → Circle, (∀ x, (p x : ℂ) = π x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
      rintro S rfl
      exact exists_isFiberBundle_arg hs hreg hX one_pos hturn
    exact key _ hL
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := hzero
    have : x ∈ L.carrier := by rw [hL]; exact hx
    obtain ⟨i, -⟩ := mem_iUnion.1 this
    exact i.pos
  exact ⟨⟨n, hn, L, π, hopen⟩, hL, rfl⟩

end FurtherProofs.ContactClass
