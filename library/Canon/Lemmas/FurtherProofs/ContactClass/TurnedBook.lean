/-
The open book of a complex function whose argument a Reeb field turns, with its binding and angle.
-/
import Canon.Lemmas.ContactOpenBook.Existence

/-!
# The argument of a turned function is an open book

Let `α` be a positive contact form on a closed three-manifold, `H` a positive function, and `s` a
complex function with zeros whose argument the Reeb field of `α / H` turns forward at a rate bounded
below.  If `ds` is positive on the planes of `α` at the zeros of `s`, then the zeros are the binding
and `s / ‖s‖` is the angle of an open book that supports `α`.

* `FurtherProofs.ContactClass.exists_isAdapted_of_turning`: the open book, to which `α / H` is
  adapted.
* `FurtherProofs.ContactClass.exists_supportingOpenBook_of_turning`: it supports `α`.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function Module ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

section LinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : V →ₗ[ℝ] ℝ} {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
  {S : V →ₗ[ℝ] ℂ} (hB : ∀ u v, B v u = -B u v)
  (hpair : ∀ u v, A u = 0 → A v = 0 → 0 < B u v → 0 < (conj (S u) * S v).im)

include hB hpair in
/-- A map to the plane that is positive on the kernel of `A` is onto. -/
theorem surjective_of_pairing {X : V} (hX : A X ≠ 0) {b : Fin 3 → V}
    (hb : A (b 0) * B (b 1) (b 2) - A (b 1) * B (b 0) (b 2) + A (b 2) * B (b 0) (b 1) ≠ 0) :
    Surjective S := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_pos_area hB hX hb
  have hp := hpair u v hu hv huv
  have hli : LinearIndependent ℝ ![S u, S v] := by
    refine LinearIndependent.pair_iff.2 fun x y h => ?_
    have h1 : (conj (S u) * (x • S u + y • S v)).im = y * (conj (S u) * S v).im := by
      simp [Complex.mul_im]
      ring
    have h2 : (conj (x • S u + y • S v) * S v).im = x * (conj (S u) * S v).im := by
      simp [Complex.mul_im]
      ring
    rw [h, mul_zero, Complex.zero_im] at h1
    rw [h, map_zero, zero_mul, Complex.zero_im] at h2
    exact ⟨(mul_eq_zero.1 h2.symm).resolve_right hp.ne',
      (mul_eq_zero.1 h1.symm).resolve_right hp.ne'⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hle : Submodule.span ℝ (range ![S u, S v]) ≤ LinearMap.range S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [⟨u, rfl⟩, ⟨v, rfl⟩]
  rw [hspan] at hle
  exact LinearMap.range_eq_top.1 (top_le_iff.1 hle)

include hB hpair in
/-- If `μ X`, `a`, `b` have positive volume, `X` lies in the kernel of a map to the plane that is
positive on the kernel of `A`, and the images of `a` and `b` are a positive basis, then `μ` is
positive. -/
theorem pos_of_volume {X : V} (hX : 0 < A X) (hS : S X = 0) {a b : V}
    (hab : 0 < (conj (S a) * S b).im) {μ : ℝ}
    (hvol : 0 < A (μ • X) * B a b - A a * B (μ • X) b + A b * B (μ • X) a) : 0 < μ := by
  rw [volume_smul_eq hB hX.ne'] at hvol
  have hproj : ∀ c, A (c - (A c / A X) • X) = 0 ∧ S (c - (A c / A X) • X) = S c := fun c =>
    ⟨by simp [hX.ne'], by simp [hS]⟩
  rcases lt_trichotomy (B (a - (A a / A X) • X) (b - (A b / A X) • X)) 0 with h | h | h
  · have h' := hpair _ _ (hproj b).1 (hproj a).1 (by rw [hB]; linarith)
    rw [(hproj a).2, (hproj b).2] at h'
    have : (conj (S b) * S a).im = -(conj (S a) * S b).im := by
      simp [Complex.mul_im]
      ring
    linarith
  · rw [h, mul_zero] at hvol
    exact (lt_irrefl _ hvol).elim
  · exact (mul_pos_iff_of_pos_right hX).1 ((mul_pos_iff_of_pos_right h).1 hvol)

end LinearAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The volume of a contact form is positive on positive frames. -/
theorem volume_pos_of_isContactForm (hα : Manifold3.IsContactForm o α) {x : M}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = o.toFun x) {e : Fin 3 → TangentSpace (𝓡 3) x}
    (he : ∀ k, b (finCongr finrank_euclideanSpace_fin.symm k) = e k)
    {A : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ} {B : TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ}
    (hA : ∀ v, α x ![v] = A v) (hB : ∀ u v, Manifold.extDeriv (𝓡 3) α x ![u, v] = B u v) :
    0 < A (e 0) * B (e 1) (e 2) - A (e 1) * B (e 0) (e 2) + A (e 2) * B (e 0) (e 1) := by
  have h := hα.2 x b hb
  rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) = ![e 0, e 1, e 2] by
    funext i; fin_cases i <;> exact he _, Manifold.wedgeOne_apply_two] at h
  simpa only [ContinuousLinearMap.mul_apply', hA, hB] using h

omit [IsManifold (𝓡 3) ∞ M] in
/-- The pairing of the radial projection of a function with its differential. -/
theorem im_conj_unit_mfderiv {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {x : M} (hx : s x ≠ 0)
    (v : TangentSpace (𝓡 3) x) :
    (conj (s x / (‖s x‖ : ℂ)) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => s y / (‖s y‖ : ℂ)) x v)).im =
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im / ‖s x‖ ^ 2 := by
  have h := mfderiv_comp_apply x
    ((contDiffAt_unit hx).differentiableAt (by simp)).mdifferentiableAt
    ((hs x).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun z : ℂ => (conj (s x / (‖s x‖ : ℂ)) * z).im) h).trans
    (im_conj_unit_fderiv hx _)

/-- Along a curve in the zeros of `s`, about which `s` is a positive multiple of the disc coordinate
of a positively oriented tube, a contact form is positive, if `ds` is positive on its planes and a
field on which the form is positive lies in the kernel of `ds`. -/
theorem pos_core_of_tube (hα : Manifold3.IsContactForm o α) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {T : ℝ × ℂ → M}
    (hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T) {t : ℝ}
    (hTo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o T (t, 0))
    (hTs : ∀ r w, ∃ c : ℝ, 0 < c ∧ s (T (r, w)) = c • w)
    (hpair : ∀ u v, α (T (t, 0)) ![u] = 0 → α (T (t, 0)) ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α (T (t, 0)) ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (T (t, 0)) u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (T (t, 0)) v)).im)
    {X : TangentSpace (𝓡 3) (T (t, 0))} (hX : 0 < α (T (t, 0)) ![X])
    (hXs : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (T (t, 0)) X = 0) :
    0 < α (T (t, 0)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0) ((1 : ℝ), (0 : ℂ))] := by
  obtain ⟨b, hb, hbe⟩ := exists_basis_of_preservesAt hTo
  obtain ⟨A, B, hA, hB, hBs⟩ :=
    exists_linear_bilinear (α (T (t, 0))) (Manifold.extDeriv (𝓡 3) α (T (t, 0)))
  have hv := volume_pos_of_isContactForm hα hb hbe hA hB
  let S : TangentSpace (𝓡 3) (T (t, 0)) →ₗ[ℝ] ℂ :=
    (show TangentSpace (𝓡 3) (T (t, 0)) →L[ℝ] ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (T (t, 0))).toLinearMap
  have hp : ∀ u v, A u = 0 → A v = 0 → 0 < B u v → 0 < (conj (S u) * S v).im := fun u v hu hv h =>
    hpair u v (by rw [hA, hu]) (by rw [hA, hv]) (by rwa [hB])
  have hSsurj : Surjective S := surjective_of_pairing hBs hp (X := X) (by rw [← hA]; exact hX.ne')
    (b := fun k => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0) (Manifold3.realComplexBasis k)) hv.ne'
  -- the differential of `s` in the coordinates of the tube
  let d : ℝ × ℂ → TangentSpace (𝓡 3) (T (t, 0)) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0)
  have hv' : 0 < A (d (1, 0)) * B (d (0, 1)) (d (0, Complex.I)) -
      A (d (0, 1)) * B (d (1, 0)) (d (0, Complex.I)) +
        A (d (0, Complex.I)) * B (d (1, 0)) (d (0, 1)) := by
    simpa only [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two] using hv
  have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, 0) := (hT _).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) s (T (t, 0)) := (hs _).mdifferentiableAt (by simp)
  have hd : ∀ v, S (d v) = fderiv ℝ (s ∘ T) (t, 0) v := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact (mfderiv_comp_apply (t, 0) hsd hTd v).symm
  have hD := (mdifferentiableAt_iff_differentiableAt.1 (hsd.comp (t, 0) hTd)).hasFDerivAt
  have hu : S (d (1, 0)) = 0 := by
    rw [hd]
    refine (hD.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))).unique ?_
    refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun r => ?_)
    obtain ⟨c, -, hc⟩ := hTs r 0
    simpa using hc
  have hray : ∀ w : ℂ, w ≠ 0 → ∃ c : ℝ, 0 < c ∧ S (d (0, w)) = c • w := fun w hw => by
    have hw' := exists_pos_fderiv_eq_smul
      (hD.comp (0 : ℂ) ((hasFDerivAt_const t (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ)))) (hTs t)
      (fun z => ?_) hw
    · obtain ⟨c, hc, h⟩ := hw'
      exact ⟨c, hc, (hd _).trans h⟩
    · obtain ⟨v, rfl⟩ := hSsurj z
      obtain ⟨A', hA', -⟩ := hTo
      obtain ⟨y, rfl⟩ : ∃ y, d y = v := ⟨A'.symm v, (hA' _).symm.trans (A'.apply_symm_apply v)⟩
      refine ⟨y.2, Eq.trans ?_ (hd y).symm⟩
      have h1 := (hd (1, 0)).symm.trans hu
      rw [show y = y.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), y.2) by ext <;> simp, map_add, map_smul, h1]
      simp
  obtain ⟨p, hp0, hpe⟩ := hray 1 one_ne_zero
  obtain ⟨q, hq0, hqe⟩ := hray Complex.I Complex.I_ne_zero
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ • X = d (1, 0) := by
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (T (t, 0))) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    have h3 : finrank ℝ (TangentSpace (𝓡 3) (T (t, 0))) = 3 := finrank_euclideanSpace_fin
    have hker := S.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hSsurj, finrank_top, Complex.finrank_real_complex, h3] at hker
    have hX0 : (⟨X, hXs⟩ : LinearMap.ker S) ≠ 0 := fun h => by
      rw [hA, show X = 0 from congrArg Subtype.val h, map_zero] at hX
      exact lt_irrefl _ hX
    have h1 : finrank ℝ (LinearMap.ker S) = 1 := by omega
    obtain ⟨μ, hμ⟩ := (finrank_eq_one_iff_of_nonzero' _ hX0).1 h1 ⟨_, hu⟩
    exact ⟨μ, congrArg Subtype.val hμ⟩
  rw [← hμ] at hv'
  have hμ0 := pos_of_volume hBs hp (by rwa [← hA]) hXs (by
    rw [hpe, hqe]
    simp [hp0, hq0]) hv'
  rw [hA]
  change 0 < A (d (1, 0))
  rw [← hμ, map_smul, smul_eq_mul, ← hA]
  exact mul_pos hμ0 hX

/-- Where a Reeb field turns the argument of a function forward, the differential of the contact
form is positive on the levels of the argument. -/
theorem pos_page (hα : Manifold3.IsContactForm o α) {x : M} {X : TangentSpace (𝓡 3) x}
    (hX : α x ![X] = 1) (hXd : ∀ v, Manifold.extDeriv (𝓡 3) α x ![X, v] = 0)
    {θ : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ} (hθ : 0 < θ X)
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)}
    (hb : b.orientation = o.toFun x) {e : Fin 3 → TangentSpace (𝓡 3) x}
    (he : ∀ k, b (finCongr finrank_euclideanSpace_fin.symm k) = e k)
    (h0 : θ (e 0) = 0) (h1 : θ (e 1) = 0) (h2 : 0 < θ (e 2)) :
    0 < Manifold.extDeriv (𝓡 3) α x ![e 0, e 1] := by
  obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
  let y : Fin 3 → ℝ := fun k => b.repr X (finCongr finrank_euclideanSpace_fin.symm k)
  have hy : y 0 • e 0 + y 1 • e 1 + y 2 • e 2 = X := by
    rw [← Fin.sum_univ_three fun k => y k • e k]
    refine Eq.trans ?_ (b.sum_repr X)
    rw [← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm)]
    exact Finset.sum_congr rfl fun k _ => by rw [he]
  rw [hB, area_eq_coordinate_mul_volume hBs (by rw [← hA, hX]) (fun v => by rw [← hB, hXd]) hy]
  refine mul_pos ?_ (volume_pos_of_isContactForm hα hb he hA hB)
  rw [← hy, map_add, map_add, map_smul, map_smul, map_smul, h0, h1, smul_zero, smul_zero, zero_add,
    zero_add, smul_eq_mul] at hθ
  exact (mul_pos_iff_of_pos_right h2).1 hθ

variable [T2Space M] [CompactSpace M]

/-- **The open book of a turned function.**  If the Reeb field of `α / H` turns the argument of `s`
forward at a rate bounded below, and `ds` is positive on the planes of `α` at the zeros of `s`, of
which there is one, then the zeros of `s` are the binding and `s / ‖s‖` is the angle of an open book
to which `α / H` is adapted. -/
theorem exists_isAdapted_of_turning (hα : Manifold3.IsContactForm o α)
    {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    {H : M → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hHpos : ∀ x, 0 < H x)
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXα : ∀ x, α x ![X x] = H x)
    (hXd : ∀ x v, Manifold.extDeriv (𝓡 3) (fun y => (H y)⁻¹ • α y) x ![X x, v] = 0)
    {c : ℝ} (hc : 0 < c)
    (hturn : ∀ x, c * ‖s x‖ ^ 2 ≤
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x))).im)
    (hpair : ∀ x, s x = 0 → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im)
    (hzero : ∃ x, s x = 0) :
    ∃ B : Manifold3.OpenBook o, B.binding.carrier = {x | s x = 0} ∧
      B.proj = (fun x => s x / (‖s x‖ : ℂ)) ∧
      Manifold3.IsSupportingOpenBook.IsAdapted o B.binding B.proj fun y => (H y)⁻¹ • α y := by
  have hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x) := fun x hx => by
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
      ⟨finCongr finrank_euclideanSpace_fin.symm 0⟩
    obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace (𝓡 3) x), b.orientation = o.toFun x :=
      ⟨_, Basis.orientation_adjustToOrientation
        (finBasis ℝ (EuclideanSpace ℝ (Fin 3)) : Basis _ ℝ (TangentSpace (𝓡 3) x)) _⟩
    obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    exact surjective_of_pairing (S := (show TangentSpace (𝓡 3) x →L[ℝ] ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x).toLinearMap) hBs
      (fun u v hu hv h => hpair x hx u v (by rw [hA, hu]) (by rw [hA, hv]) (by rwa [hB]))
      (X := X x) (b := fun k => b (finCongr finrank_euclideanSpace_fin.symm k))
      (by rw [← hA, hXα]; exact (hHpos x).ne')
      (volume_pos_of_isContactForm hα hb (fun _ => rfl) hA hB).ne'
  have hXs : ∀ x, s x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x) = 0 := fun x hx =>
    mfderiv_eq_zero_of_turning hs (contMDiff_mfderiv_field hs hX)
      (fun y => le_trans (by positivity) (hturn y)) hx (hreg x hx)
  obtain ⟨n, L, T, hL, hT, hTs⟩ := exists_link_tube_of_regular o hs hreg
  have hmem : ∀ x, x ∉ ⋃ i, range (L i) → s x ≠ 0 := fun x hx h => hx (hL.ge h)
  have hθ : ∀ x, s x ≠ 0 → 0 < (conj (s x / (‖s x‖ : ℂ)) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => s y / (‖s y‖ : ℂ)) x (X x))).im := fun x hx => by
    have hn := norm_pos_iff.2 hx
    rw [im_conj_unit_mfderiv hs hx]
    exact div_pos (lt_of_lt_of_le (by positivity) (hturn x)) (by positivity)
  have hopen : Manifold3.IsSupportingOpenBook.IsOpenBook o L fun x => s x / (‖s x‖ : ℂ) := by
    refine ⟨fun x hx => ⟨(contDiffAt_unit (hmem x hx)).contMDiffAt.comp x (hs x), ?_, fun h => ?_⟩,
      ?_, T, hT, fun i t w hw => ?_⟩
    · simp [hmem x hx]
    · have h1 := hθ x (hmem x hx)
      rw [h] at h1
      have h2 : 0 < (conj (s x / (‖s x‖ : ℂ)) * (0 : ℂ)).im := h1
      simp at h2
    · have h := exists_isFiberBundle_arg hs hreg hX hc hturn
      rw [← hL] at h
      exact h
    · obtain ⟨r, hr, h⟩ := hTs i t w
      beta_reduce
      rw [h, norm_smul, Real.norm_of_nonneg hr.le, Complex.real_smul, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := hzero
    obtain ⟨i, -⟩ := mem_iUnion.1 (hL.ge hx)
    exact i.pos
  refine ⟨⟨n, hn, L, _, hopen⟩, hL, rfl, fun i t => ?_, fun x hx b hb hpage hfwd => ?_⟩
  · have hLi : L.toFun i = fun r => T.toFun i (r, 0) := funext fun r => (T.core' i r).symm
    have hTi : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.toFun i) := by
      have h := T.contMDiff' i
      rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    have hx : s (T.toFun i (t, 0)) = 0 := by
      obtain ⟨r, -, h⟩ := hTs i t 0
      exact h.trans (smul_zero r)
    have h := pos_core_of_tube hα hs hTi (hT i (t, 0)) (hTs i) (hpair _ hx)
      (by rw [hXα]; exact hHpos _) (hXs _ hx)
    have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => T.toFun i (r, 0)) t (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T.toFun i) (t, 0) ((1 : ℝ), (0 : ℂ)) := by
      have h1 : HasFDerivAt (fun r : ℝ => (r, (0 : ℂ)))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
      have h2 := mfderiv_comp_apply t ((hTi (t, 0)).mdifferentiableAt (by simp))
        h1.differentiableAt.mdifferentiableAt (1 : ℝ)
      rw [mfderiv_eq_fderiv, h1.fderiv] at h2
      exact h2
    rw [hLi, hd]
    refine (mul_pos (inv_pos.2 (hHpos (T.toFun i (t, 0)))) h).trans_eq ?_
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 2
    funext k
    fin_cases k
    rfl
  · have hx' := hmem x hx
    have hβ : Manifold3.IsContactForm o fun y => (H y)⁻¹ • α y := by
      obtain ⟨-, -, A, -, hA, -, h1⟩ := isContactIsotopic_smul hα
        (hH.inv₀ fun x => (hHpos x).ne') fun x => inv_pos.2 (hHpos x)
      exact h1 ▸ hA 1
    refine pos_page hβ (X := X x) ?_ (hXd x) (θ := ((Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ
        (conj (s x / (‖s x‖ : ℂ))))).comp (show TangentSpace (𝓡 3) x →L[ℝ] ℂ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun y => s y / (‖s y‖ : ℂ)) x)).toLinearMap) (hθ x hx') hb
      (fun _ => rfl) (hpage 0 (by norm_num)) (hpage 1 (by norm_num)) hfwd
    rw [ContinuousAlternatingMap.smul_apply, hXα, smul_eq_mul, inv_mul_cancel₀ (hHpos x).ne']

/-- The open book of a turned function supports the contact form. -/
theorem exists_supportingOpenBook_of_turning (hα : Manifold3.IsContactForm o α)
    {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    {H : M → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hHpos : ∀ x, 0 < H x)
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXα : ∀ x, α x ![X x] = H x)
    (hXd : ∀ x v, Manifold.extDeriv (𝓡 3) (fun y => (H y)⁻¹ • α y) x ![X x, v] = 0)
    {c : ℝ} (hc : 0 < c)
    (hturn : ∀ x, c * ‖s x‖ ^ 2 ≤
      (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x (X x))).im)
    (hpair : ∀ x, s x = 0 → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im)
    (hzero : ∃ x, s x = 0) :
    ∃ B : Manifold3.OpenBook o, Manifold3.IsSupportingOpenBook o α B.binding B.proj ∧
      B.binding.carrier = {x | s x = 0} ∧ B.proj = fun x => s x / (‖s x‖ : ℂ) := by
  obtain ⟨B, hL, hπ, hB⟩ :=
    exists_isAdapted_of_turning hα hs hH hHpos hX hXα hXd hc hturn hpair hzero
  exact ⟨B, ⟨B.numBinding_pos, B.isOpenBook, _, isContactIsotopic_smul hα
    (hH.inv₀ fun x => (hHpos x).ne') fun x => inv_pos.2 (hHpos x), hB⟩, hL, hπ⟩

end FurtherProofs.ContactClass
