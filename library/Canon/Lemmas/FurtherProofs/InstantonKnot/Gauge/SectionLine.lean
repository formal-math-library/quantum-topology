/-
Complex lines with two sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTensor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairLine

/-!
# Lines with two sections

A field of complex lines in `ℂ^m` with two sections which have no common zero is isomorphic to a
field of lines in `ℂ²`.  These lines are dual to the zeros of the first section, if they are simple.

## Main results

* `FurtherProofs.InstantonKnot.IsLineField.exists_isLineOf`: the lines in `ℂ²`.
* `FurtherProofs.InstantonKnot.IsLineField.exists_isLineOf_tensor`: products with dual lines.
* `FurtherProofs.InstantonKnot.IsLineOf.comp`: dual lines are pulled back.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Matrix
open Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}
  {P : M → Matrix (Fin m) (Fin m) ℂ}

/-- The vectors of a line are the multiples of a unit vector. -/
theorem ProjectsOnto.mulVec_eq_iff {P : Matrix (Fin m) (Fin m) ℂ} {s u : Fin m → ℂ}
    (h : ProjectsOnto P s) : P *ᵥ u = u ↔ ∃ c : ℂ, ∀ a, u a = c * s a := by
  have h1 (a : Fin m) : (P *ᵥ u) a = (∑ b, conj (s b) * u b) * s a := by
    simp only [Matrix.mulVec, dotProduct, h.apply_eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun hu => ⟨_, fun a => (congrFun hu a).symm.trans (h1 a)⟩, fun ⟨c, hc⟩ => funext fun a =>
    (h1 a).trans ?_⟩
  have h2 : ∑ b, conj (s b) * u b = c * ∑ b, s b * conj (s b) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hc]; ring
  rw [h2, h.sum_eq, mul_one, hc]

/-- The product of a submersion to the plane with a function is one at the zeros. -/
theorem surjective_mfderiv_mul {f g : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (h0 : f x = 0) (h1 : g x ≠ 0)
    (h : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => f y * g y) x) :=
  fun (w : ℂ) => (h (w * (g x)⁻¹ : ℂ)).imp fun t ht =>
    (congrArg (fun L : E →L[ℝ] ℂ => L t) (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv).trans <|
      (congrArg₂ (· + ·) (congrArg (· * _) h0) (congrArg (g x * ·) ht)).trans (by
        rw [zero_mul, zero_add, mul_comm, inv_mul_cancel_right₀ h1])

/-- The conjugate of a submersion to the plane. -/
theorem surjective_mfderiv_conj {f : M → ℂ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (h : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => conj (f y)) x) :=
  fun (w : ℂ) => (h (conj w : ℂ)).imp fun t ht =>
    (congrArg (fun L : E →L[ℝ] ℂ => L t)
      (Complex.conjCLE.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv).trans <|
        (congrArg conj ht).trans (Complex.conj_conj w)

/-- The conjugate quotient of two functions is smooth. -/
private theorem contMDiffAt_conj_div {f g : M → ℂ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (h0 : g x ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => conj (f y * (g y)⁻¹)) x := by
  have h : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => conj (y.1 * y.2⁻¹)) (f x, g x) :=
    Complex.conjCLE.contDiff.contDiffAt.comp (f x, g x)
      (contDiffAt_fst.mul (contDiffAt_snd.inv h0))
  exact h.contMDiffAt.comp (g := fun y : ℂ × ℂ => conj (y.1 * y.2⁻¹)) x (hf.prodMk_space hg)

/-- **A line with two sections which have no common zero** is isomorphic to a line in `ℂ²` which is
dual to the zeros of the first section. -/
theorem IsLineField.exists_isLineOf (hP : IsLineField I P) {u v : M → Fin m → ℂ}
    (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => u x a)
    (hv : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => v x a) (hPu : ∀ x, P x *ᵥ u x = u x)
    (hPv : ∀ x, P x *ᵥ v x = v x) (huv : ∀ x, u x = 0 → v x ≠ 0)
    (ht : ∀ x, u x = 0 → ∃ a, P x a a ≠ 0 ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => u y a) x)) :
    ∃ (P' : M → Matrix (Fin 2) (Fin 2) ℂ) (R : M → Matrix (Fin m) (Fin 2) ℂ),
      IsLineOf I {x | u x = 0} P' ∧ (∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => R x a b) ∧
        ∀ x, MapsLine (R x) (P' x) (P x) := by
  choose s hs using hP.exists_projectsOnto
  choose α hα using fun x => (hs x).mulVec_eq_iff.1 (hPu x)
  choose β hβ using fun x => (hs x).mulVec_eq_iff.1 (hPv x)
  have h0 (x : M) (h : α x = 0) : β x ≠ 0 := fun h' =>
    huv x (funext fun a => by simp [hα, h]) (funext fun a => by simp [hβ, h'])
  let z (x : M) : ℂ × ℂ := (conj (α x), conj (β x))
  have hz (x : M) : z x ≠ 0 := fun h => h0 x ((map_eq_zero _).1 (congrArg Prod.fst h))
    ((map_eq_zero _).1 (congrArg Prod.snd h))
  refine ⟨fun x => pairLine (z x), fun x => .of fun a b => s x a * conj (unitPair (z x) b),
    isLineOf_of_eventuallyEq (fun x hx => ?_) fun x hx => ?_, fun a b => ?_,
    fun x => ⟨_, s x, projectsOnto_pairLine (hz x), hs x, fun _ _ => rfl⟩⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
    refine ⟨_, contMDiffAt_conj_div (hv a x) (hu a x) ha, ?_⟩
    filter_upwards [(hu a).continuous.continuousAt.eventually_ne ha] with y hy
    rw [hα] at hy
    rw [← pairLine_smul ((map_ne_zero conj).2 (left_ne_zero_of_mul hy)) (1, _), hα, hβ]
    refine congrArg pairLine (Prod.ext (mul_one _).symm ?_)
    have h1 := right_ne_zero_of_mul hy
    have h2 := left_ne_zero_of_mul hy
    rw [← map_mul]
    refine congrArg conj ?_
    field_simp
  · obtain ⟨a, ha, hs'⟩ := ht x hx
    have h1 : v x a ≠ 0 := by
      have h2 : α x * s x a = 0 := (hα x a).symm.trans (congrFun hx a)
      have h3 := (hs x).ne_zero ha
      exact (hβ x a).trans_ne (mul_ne_zero (h0 x ((mul_eq_zero.1 h2).resolve_right h3)) h3)
    have hx' : u x a = 0 := congrFun hx a
    refine ⟨_, contMDiffAt_conj_div (hu a x) (hv a x) h1, by simp [hx'], ?_, ?_⟩
    · have h2 := (hu a).mdifferentiableAt (x := x) (by simp)
      have h3 := ((contDiffAt_inv ℝ h1).contMDiffAt.comp x (hv a x)).mdifferentiableAt
        (n := ∞) (by simp)
      exact surjective_mfderiv_conj (h2.mul h3)
        (surjective_mfderiv_mul h2 h3 hx' (inv_ne_zero h1) hs')
    · filter_upwards [(hv a).continuous.continuousAt.eventually_ne h1] with y hy
      rw [hβ] at hy
      rw [← pairLine_smul ((map_ne_zero conj).2 (left_ne_zero_of_mul hy)) (_, 1), hα, hβ]
      refine congrArg pairLine (Prod.ext ?_ (mul_one _).symm)
      have h1 := right_ne_zero_of_mul hy
      have h2 := left_ne_zero_of_mul hy
      rw [← map_mul]
      refine congrArg conj ?_
      field_simp
  · have h1 (x : M) : ∑ a, (‖u x a‖ ^ 2 + ‖v x a‖ ^ 2) = lengthSq (z x) := by
      simp only [hα, hβ, norm_mul, mul_pow, ← add_mul, ← Finset.mul_sum, (hs x).sum_norm_sq]
      simp [lengthSq, z, Complex.normSq_eq_norm_sq]
    have h2 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (√(lengthSq (z x)))⁻¹ := fun x => by
      have h3 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => lengthSq (z x) := by
        simp only [← h1]
        exact contMDiff_finsetSum fun a _ => ((contDiff_norm_sq ℝ).comp_contMDiff (hu a)).add
          ((contDiff_norm_sq ℝ).comp_contMDiff (hv a))
      have h4 := lengthSq_pos (hz x)
      have h5 : ContDiffAt ℝ ∞ (fun t : ℝ => (√t)⁻¹) (lengthSq (z x)) :=
        (contDiffAt_id.sqrt h4.ne').inv (Real.sqrt_pos.2 h4).ne'
      exact h5.contMDiffAt.comp (g := fun t : ℝ => (√t)⁻¹) x (h3 x)
    fin_cases b
    · refine (h2.smul (hu a)).congr fun x => ?_
      simp [unitPair, hα, z]
      ring
    · refine (h2.smul (hv a)).congr fun x => ?_
      simp [unitPair, hβ, z]
      ring

/-- **Products of dual lines.**  The product of a line which has a section with simple zeros and a
line which is dual to `w` is dual to the union of the zeros and `w`, if these are disjoint. -/
theorem IsLineField.exists_isLineOf_tensor (hP : IsLineField I P) {s s' : M → Fin m → ℂ}
    (hs : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => s x a)
    (hs' : ∀ a, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => s' x a) (hPs : ∀ x, P x *ᵥ s x = s x)
    (hPs' : ∀ x, P x *ᵥ s' x = s' x) (hss : ∀ x, s x = 0 → s' x ≠ 0)
    (ht : ∀ x, s x = 0 → ∃ a, P x a a ≠ 0 ∧ Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => s y a) x))
    {w : Set M} {L : M → Matrix (Fin 2) (Fin 2) ℂ} (hL : IsLineOf I w L) (hw : ∀ x ∈ w, s x ≠ 0) :
    ∃ (P' : M → Matrix (Fin 2) (Fin 2) ℂ) (R : M → Matrix (Fin (m * 2)) (Fin 2) ℂ),
      IsLineOf I ({x | s x = 0} ∪ w) P' ∧ (∀ a b, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => R x a b) ∧
        ∀ x, MapsLine (R x) (P' x) (tensorLine (P x) (L x)) := by
  let e : Fin (m * 2) ≃ Fin m × Fin 2 := finProdFinEquiv.symm
  let u (x : M) (i : Fin (m * 2)) : ℂ := s x (e i).1 * L x (e i).2 0
  let v (x : M) (i : Fin (m * 2)) : ℂ := s' x (e i).1 * L x (e i).2 0 + s x (e i).1 * L x (e i).2 1
  have hue (x : M) (a : Fin m) (b : Fin 2) : u x (e.symm (a, b)) = s x a * L x b 0 := by simp [u]
  -- the sections in terms of unit vectors
  have key (x : M) : ∃ (t : Fin m → ℂ) (t' : Fin 2 → ℂ) (c c' : ℂ), ProjectsOnto (P x) t ∧
      ProjectsOnto (L x) t' ∧ (∀ a, s x a = c * t a) ∧ (∀ a, s' x a = c' * t a) ∧
        (∀ i, u x i = c * conj (t' 0) * (t (e i).1 * t' (e i).2)) ∧
          ∀ i, v x i = (c' * conj (t' 0) + c * conj (t' 1)) * (t (e i).1 * t' (e i).2) := by
    obtain ⟨t, ht⟩ := hP.exists_projectsOnto x
    obtain ⟨t', ht'⟩ := hL.exists_projectsOnto x
    obtain ⟨c, hc⟩ := ht.mulVec_eq_iff.1 (hPs x)
    obtain ⟨c', hc'⟩ := ht.mulVec_eq_iff.1 (hPs' x)
    refine ⟨t, t', c, c', ht, ht', hc, hc', fun i => ?_, fun i => ?_⟩
    · simp only [u, hc, ht'.apply_eq]
      ring
    · simp only [v, hc, hc', ht'.apply_eq]
      ring
  have hw0 {x : M} (hx : x ∈ w) {t' : Fin 2 → ℂ} (ht' : ProjectsOnto (L x) t') :
      t' 0 = 0 ∧ t' 1 ≠ 0 := by
    have h1 := (hL.eq_zero_iff x).2 hx
    rw [ht'.apply_eq, mul_eq_zero, map_eq_zero, or_self] at h1
    exact ⟨h1, fun h2 => by simpa [h1, h2] using ht'.sum_eq⟩
  have hu (x : M) : u x = 0 ↔ s x = 0 ∨ x ∈ w := by
    refine ⟨fun hx => ?_, fun hx => funext fun i => ?_⟩
    · by_contra! hc
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hc.1
      exact mul_ne_zero ha (fun h => hc.2 ((hL.eq_zero_iff x).1 h))
        ((hue x a 0).symm.trans (congrFun hx _))
    · rcases hx with hx | hx
      · exact (congrArg (· * _) (congrFun hx _)).trans (zero_mul _)
      · obtain ⟨t, t', c, c', -, ht', -, -, h, -⟩ := key x
        simp [h, (hw0 hx ht').1]
  have hmul {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) :
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => f x * g x :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hf.prodMk_space hg)
  rw [show {x | s x = 0} ∪ w = {x | u x = 0} from ext fun x => (hu x).symm]
  refine (hP.tensor hL.toIsLineField).exists_isLineOf (u := u) (v := v)
    (fun i => hmul (hs _) (hL.contMDiff _ _))
    (fun i => (hmul (hs' _) (hL.contMDiff _ _)).add (hmul (hs _) (hL.contMDiff _ _)))
    (fun x => ?_) (fun x => ?_) (fun x hx hx' => ?_) fun x hx => ?_
  · obtain ⟨t, t', c, c', ht, ht', -, -, h, -⟩ := key x
    exact (ht.tensor ht').mulVec_eq_iff.2 ⟨_, h⟩
  · obtain ⟨t, t', c, c', ht, ht', -, -, -, h⟩ := key x
    exact (ht.tensor ht').mulVec_eq_iff.2 ⟨_, h⟩
  · obtain ⟨t, t', c, c', ht, ht', hc, hc', -, h⟩ := key x
    rcases (hu x).1 hx with hx | hx
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 (hss x hx)
      rw [hc'] at ha
      have h1 : t' 0 ≠ 0 := ht'.ne_zero fun h0 => hw x ((hL.eq_zero_iff x).1 h0) hx
      have h2 : c = 0 := (mul_eq_zero.1 ((hc a).symm.trans (congrFun hx a))).resolve_right
        (right_ne_zero_of_mul ha)
      have h3 := (h (e.symm (a, 0))).symm.trans (congrFun hx' _)
      simp [h1, h2, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha] at h3
    · obtain ⟨h1, h2⟩ := hw0 hx ht'
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (hw x hx)
      have h3 := (h (e.symm (a, 1))).symm.trans (congrFun hx' _)
      rw [hc] at ha
      simp [h1, h2, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha] at h3
  · obtain ⟨t, t', c, c', ht₁, ht', hc, -, -, -⟩ := key x
    have hl (a : Fin m) (b : Fin 2) : tensorLine (P x) (L x) (e.symm (a, b)) (e.symm (a, b)) =
        P x a a * L x b b := by simp [tensorLine, e]
    have hsd (a : Fin m) := (hs a).mdifferentiableAt (x := x) (by simp)
    have hLd (a b : Fin 2) := (hL.contMDiff a b).mdifferentiableAt (x := x) (by simp)
    rcases (hu x).1 hx with hx | hx
    · obtain ⟨a, ha, ha'⟩ := ht x hx
      have h0 : L x 0 0 ≠ 0 := fun h0 => hw x ((hL.eq_zero_iff x).1 h0) hx
      refine ⟨e.symm (a, 0), (hl a 0).trans_ne (mul_ne_zero ha h0), ?_⟩
      rw [show (fun y => u y (e.symm (a, 0))) = fun y => s y a * L y 0 0 from
        funext fun y => hue y a 0]
      exact surjective_mfderiv_mul (hsd a) (hLd 0 0) (congrFun hx a) h0 ha'
    · obtain ⟨a, ha⟩ := Function.ne_iff.1 (hw x hx)
      have h1 := right_ne_zero_of_mul (hc a ▸ ha : c * t a ≠ 0)
      have h2 := hw0 hx ht'
      refine ⟨e.symm (a, 1), (hl a 1).trans_ne (by simp [ht₁.apply_eq, ht'.apply_eq, h1, h2.2]), ?_⟩
      rw [show (fun y => u y (e.symm (a, 1))) = fun y => conj (L y 0 1) * s y a from
        funext fun y => by
          obtain ⟨t, ht⟩ := hL.exists_projectsOnto y
          rw [hue, ht.apply_eq, ht.apply_eq, map_mul, Complex.conj_conj, mul_comm, mul_comm (t 1)]]
      exact surjective_mfderiv_mul ((Complex.conjCLE.contDiff.contMDiff.comp
        (hL.contMDiff 0 1)).mdifferentiableAt (by simp)) (hsd a) (by simp [ht'.apply_eq, h2.1]) ha
          (surjective_mfderiv_conj (hLd 0 1) (hL.surjective_mfderiv x hx))

/-- **Dual lines are pulled back** along maps which are submersions over the submanifold. -/
theorem IsLineOf.comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {w : Set M} {P : M → Matrix (Fin 2) (Fin 2) ℂ} (h : IsLineOf I w P)
    {f : N → M} (hf : ContMDiff I' I ∞ f) (hs : ∀ x, f x ∈ w → Surjective (mfderiv I' I f x)) :
    IsLineOf I' (f ⁻¹' w) fun x => P (f x) where
  toIsLineField := h.toIsLineField.comp hf
  eq_zero_iff x := h.eq_zero_iff (f x)
  surjective_mfderiv x hx := by
    have h1 := mfderiv_comp x ((h.contMDiff 0 1).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (x := x) (by simp))
    exact Eq.subst (motive := fun L => Surjective (L : _ → _)) (congrArg _ h1.symm)
      ((h.surjective_mfderiv _ hx).comp (hs x hx))

end FurtherProofs.InstantonKnot
