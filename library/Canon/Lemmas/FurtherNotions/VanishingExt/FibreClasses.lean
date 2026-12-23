/-
Classes on the product of the fibre of a tube with itself that are supported near the pairs of
points with the same limit.
-/
import Canon.Lemmas.FurtherNotions.VanishingExt.Fibre
import Canon.Lemmas.FurtherNotions.VanishingExt.LeviForm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Classes supported near the pairs with the same limit

Let `F` be the fibre of a tube of complex dimension `m`.  There are no classes on `F × F` of degree
less than `2 m` with support in the set of pairs of points with the same limit.

## Main results

* `FurtherNotions.VanishingExt.exists_productCutoff`: cutoff functions for pairs of points.
* `FurtherNotions.VanishingExt.exists_levelChart`: holomorphic charts of regular level sets.
* `FurtherNotions.VanishingExt.isRelCoboundary_iSup`: relative classes on the union of a sequence.
* `FurtherNotions.VanishingExt.Tube.exists_isRelCoboundary_res`: classes supported near the pairs.
* `FurtherNotions.VanishingExt.Tube.isRelCoboundary_of_limit`: classes supported in the set of pairs.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Set Topology Metric Module TopCat
open TopCat.SheafComplex

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Cutoff functions on a product

A product of two bump functions, as a function of a pair of points, is a smooth cutoff function
whose second derivative is bounded. -/

/-- The second derivative of a function with compact support is bounded. -/
theorem exists_abs_fderiv_fderiv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : V → ℝ} (hcs : HasCompactSupport χ) (hχ : ContDiff ℝ 2 χ) :
    ∃ C, 0 ≤ C ∧ ∀ q w, |fderiv ℝ (fderiv ℝ χ) q w w| ≤ C * (‖w‖ * ‖w‖) := by
  have h₁ : Continuous fun q => ‖fderiv ℝ (fderiv ℝ χ) q‖ :=
    Continuous.norm (E := V →L[ℝ] V →L[ℝ] ℝ)
      ((hχ.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := hcs.isCompact.exists_bound_of_continuousOn h₁.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun q w => ?_⟩
  by_cases hq : q ∈ tsupport χ
  · have h₂ : |fderiv ℝ (fderiv ℝ χ) q w w| ≤ ‖fderiv ℝ (fderiv ℝ χ) q‖ * ‖w‖ * ‖w‖ :=
      (fderiv ℝ (fderiv ℝ χ) q).le_opNorm₂ w w
    rw [mul_assoc] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((hC q hq).trans (le_max_left _ _))) (by positivity))
  · have h₂ := (notMem_tsupport_iff_eventuallyEq.1 hq).fderiv (𝕜 := ℝ)
    have h₃ : fderiv ℝ (fderiv ℝ χ) q = 0 := by
      rw [h₂.fderiv_eq, show fderiv ℝ (0 : V → ℝ) = fun _ => 0 from
        funext fun x => fderiv_const_apply _]
      exact fderiv_const_apply _
    have h₄ : fderiv ℝ (fderiv ℝ χ) q w w = 0 :=
      congrArg (fun L : V →L[ℝ] V →L[ℝ] ℝ => L w w) h₃
    rw [h₄, abs_zero]
    positivity

/-- A cutoff function for pairs of points near `c`. -/
theorem exists_productCutoff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (c : H) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ (χ : H × H → ℝ) (C : ℝ), ContDiff ℝ 2 χ ∧ (∀ q, 0 ≤ χ q) ∧ 0 ≤ C ∧
      (∀ q w, |fderiv ℝ (fderiv ℝ χ) q w w| ≤ C * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ∧
      (∀ q, dist q.1 c ≤ r → dist q.2 c ≤ r → χ q = 1) ∧
      ∀ q, χ q ≠ 0 → dist q.1 c < R ∧ dist q.2 c < R := by
  obtain ⟨ψ, hψ, h0, h1, hs⟩ : ∃ ψ : H → ℝ, ContDiff ℝ 2 ψ ∧ (∀ q, 0 ≤ ψ q) ∧
      (∀ q, dist q c ≤ r → ψ q = 1) ∧ ∀ q, ψ q ≠ 0 → dist q c < R := by
    let ψ : ContDiffBump c := ⟨r, R, hr, hrR⟩
    exact ⟨ψ, ψ.contDiff, fun q => ψ.nonneg, fun q hq => ψ.one_of_mem_closedBall hq, fun q hq => by
      have h : q ∈ Function.support ψ := hq
      rwa [ψ.support_eq] at h⟩
  let χ : H × H → ℝ := fun q => ψ q.1 * ψ q.2
  have hχ : ContDiff ℝ 2 χ := (hψ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hsupp : ∀ q, χ q ≠ 0 → dist q.1 c < R ∧ dist q.2 c < R := fun q hq =>
    ⟨hs _ (left_ne_zero_of_mul hq), hs _ (right_ne_zero_of_mul hq)⟩
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (c, c) R) fun q hq =>
      max_le (hsupp q hq).1.le (hsupp q hq).2.le
  obtain ⟨C, hC0, hC⟩ := exists_abs_fderiv_fderiv_le hcs hχ
  refine ⟨χ, C, hχ, fun q => mul_nonneg (h0 _) (h0 _), hC0, fun q w => ?_, fun q hq hq' => ?_,
    hsupp⟩
  · refine (hC q w).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rcases max_choice ‖w.1‖ ‖w.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
      nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
  · show ψ q.1 * ψ q.2 = 1
    rw [h1 _ hq, h1 _ hq', one_mul]

/-! ### Charts of regular level sets

Near a point where the derivative of a holomorphic function does not vanish, its level set has a
chart whose inverse is a holomorphic immersion. -/

section LevelChart

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]

/-- A non-zero linear form is a coordinate. -/
theorem exists_prod_equiv (hY : finrank ℂ Y + 1 = finrank ℂ E) {l : E →L[ℂ] ℂ} (hl : l ≠ 0) :
    ∃ A : E ≃L[ℂ] ℂ × Y, ∀ v, (A v).1 = l v := by
  obtain ⟨u, hu⟩ : ∃ u, l u = 1 := by
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hl
    exact ⟨(l v)⁻¹ • v, by simp [hv]⟩
  have hk : finrank ℂ l.ker = finrank ℂ Y := by
    have h0 : (l : E →ₗ[ℂ] ℂ) ≠ 0 := fun h => hl (ContinuousLinearMap.coe_injective h)
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    have h2 : finrank ℂ l.ker = finrank ℂ (LinearMap.ker (l : E →ₗ[ℂ] ℂ)) := rfl
    omega
  let B : l.ker ≃ₗ[ℂ] Y := LinearEquiv.ofFinrankEq _ _ hk
  let P : E →ₗ[ℂ] l.ker := LinearMap.codRestrict _ (LinearMap.id - (l : E →ₗ[ℂ] ℂ).smulRight u)
    fun v => by simp [hu]
  have hP : ∀ v, (P v : E) = v - l v • u := fun v => rfl
  let A : E →ₗ[ℂ] ℂ × Y := (l : E →ₗ[ℂ] ℂ).prod (B.toLinearMap ∘ₗ P)
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
    have h1 : l v = 0 := congrArg Prod.fst hv
    have h2 : P v = 0 := B.map_eq_zero_iff.1 (congrArg Prod.snd hv)
    simpa [h1, h2] using (hP v).symm
  have hd : finrank ℂ E = finrank ℂ (ℂ × Y) := by
    rw [finrank_prod, finrank_self, ← hY, add_comm]
  exact ⟨(LinearMap.linearEquivOfInjective A hA hd).toContinuousLinearEquiv, fun v => rfl⟩

/-- **Charts of level sets.** The level set of a holomorphic function through a point where its
derivative does not vanish has a chart there whose inverse is a holomorphic immersion. -/
theorem exists_levelChart (hY : finrank ℂ Y + 1 = finrank ℂ E) {f : E → ℂ} {c : ℂ}
    (a : {b // f b = c}) (hf : ContDiffAt ℂ 2 f a) (hdf : fderiv ℂ f a ≠ 0) :
    ∃ (e : OpenPartialHomeomorph {b // f b = c} Y) (g : Y → E), a ∈ e.source ∧
      ContDiffAt ℂ 2 g (e a) ∧ Function.Injective (fderiv ℂ g (e a)) ∧
      ∀ q ∈ e.target, (e.symm q : E) = g q := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨A, hA⟩ := exists_prod_equiv hY hdf
  let π : E →L[ℂ] Y := (ContinuousLinearMap.snd ℂ ℂ Y).comp (A : E →L[ℂ] ℂ × Y)
  let F : E → ℂ × Y := fun b => (f b, π b)
  have hF : ContDiffAt ℂ 2 F a := hf.prodMk π.contDiff.contDiffAt
  have hF' : HasFDerivAt F (A : E →L[ℂ] ℂ × Y) a := by
    refine ((hf.differentiableAt two_ne_zero).hasFDerivAt.prodMk π.hasFDerivAt).congr_fderiv ?_
    ext v
    · exact (hA v).symm
    · rfl
  let φ : OpenPartialHomeomorph E (ℂ × Y) := hF.toOpenPartialHomeomorph F hF' two_ne_zero
  have hφ : ∀ b, φ b = (f b, π b) := fun b => rfl
  have hφa : (a : E) ∈ φ.source := hF.mem_toOpenPartialHomeomorph_source hF' two_ne_zero
  have hφz : ∀ z : {b // f b = c}, (c, π z) = φ z := fun z => Prod.ext z.2.symm rfl
  have hinv : ∀ y, (c, y) ∈ φ.target → f (φ.symm (c, y)) = c := fun y hy =>
    congrArg Prod.fst (φ.right_inv hy)
  let inv : Y → {b // f b = c} := fun y =>
    if hy : (c, y) ∈ φ.target then ⟨φ.symm (c, y), hinv y hy⟩ else a
  have hinv' : ∀ y, (c, y) ∈ φ.target → (inv y : E) = φ.symm (c, y) := fun y hy => by
    simp only [inv, dif_pos hy]
  let e : OpenPartialHomeomorph {b // f b = c} Y :=
    { toFun := fun z => π z
      invFun := inv
      source := {z | (z : E) ∈ φ.source}
      target := {y | (c, y) ∈ φ.target}
      map_source' := fun z hz => by
        rw [mem_ofPred_eq, hφz]
        exact φ.map_source hz
      map_target' := fun y hy => by
        rw [mem_ofPred_eq, hinv' y hy]
        exact φ.map_target hy
      left_inv' := fun z hz => by
        have h1 : (c, π z) ∈ φ.target := by
          rw [hφz]
          exact φ.map_source hz
        exact Subtype.ext (by rw [hinv' _ h1, hφz, φ.left_inv hz])
      right_inv' := fun y hy => by
        rw [hinv' y hy]
        exact congrArg Prod.snd (φ.right_inv hy)
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage (by fun_prop)
      continuousOn_toFun := (π.continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        have h1 : ContinuousOn (fun y => φ.symm (c, y)) {y | (c, y) ∈ φ.target} :=
          φ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) fun y hy => hy
        exact (IsInducing.mk rfl : IsInducing (Subtype.val : {b // f b = c} → E)).continuousOn_iff.2
          (h1.congr hinv') }
  have hg : ContDiffAt ℂ 2 (fun y => φ.symm (c, y)) (π a) := by
    have h1 : ContDiffAt ℂ 2 φ.symm (c, π a) := by
      rw [hφz]
      exact hF.to_localInverse hF' two_ne_zero
    exact h1.comp (π a) (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨e, fun y => φ.symm (c, y), hφa, hg, ?_, fun q hq => hinv' q hq⟩
  have h1 : (fun y => π (φ.symm (c, y))) =ᶠ[𝓝 (π a)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hφa)] with y hy
    exact congrArg Prod.snd (φ.right_inv hy)
  have h2 : π.comp (fderiv ℂ (fun y => φ.symm (c, y)) (π a)) = ContinuousLinearMap.id ℂ Y :=
    (π.hasFDerivAt.comp (π a) (hg.differentiableAt two_ne_zero).hasFDerivAt).unique
      ((hasFDerivAt_id (π a)).congr_of_eventuallyEq h1)
  exact Function.LeftInverse.injective (g := π) fun v => DFunLike.congr_fun h2 v

end LevelChart

/-! ### Relative cohomology of the union of a sequence

Let `O j` and `Ω j` be increasing sequences of open sets and `F` a complex of flasque sheaves. If
the classes of degree less than `N` on `O (j + 1)` relative to `Ω (j + 1)` vanish on `O j`, then
the union of the `O j` has no cohomology of degree less than `N` relative to the union of the
`Ω j`. -/

section Telescope

variable {R : Type u} [Ring R] {X : TopCat.{u}}
  {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} {i k N : ℤ} {O Ω : ℕ → Opens X}

/-- A compatible sequence of sections over an increasing sequence of open sets glues. -/
theorem exists_res_eq_of_monotone (hO : Monotone O) (s : ∀ j, sec F i (O j))
    (hs : ∀ j, SheafComplex.res F (hO j.le_succ) (s (j + 1)) = s j) :
    ∃ t : sec F i (⨆ j, O j), ∀ j, SheafComplex.res F (le_iSup O j) t = s j := by
  have h : ∀ a b (hab : a ≤ b), SheafComplex.res F (hO hab) (s b) = s a := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact res_self _ _
    | succ b hab ih => rw [← res_res (hO hab) (hO b.le_succ), hs, ih]
  refine exists_glue (fun j => le_iSup O j) le_rfl s fun a b => ?_
  rcases le_total a b with hab | hab
  · rw [← h a b hab, res_res]
  · rw [← h b a hab, res_res]

/-- Relative sections over the members of an increasing sequence are the differences of consecutive
members of a sequence of relative sections. -/
theorem exists_sub_res_eq (hfl : ∀ i, (F.X i).IsFlasque) (hO : Monotone O) (hΩ : Monotone Ω)
    (e : ∀ j, sec F i (O j)) (he : ∀ j, IsRel (Ω j) (e j)) :
    ∃ x : ∀ j, sec F i (O j), (∀ j, IsRel (Ω j) (x j)) ∧
      ∀ j, x j - SheafComplex.res F (hO j.le_succ) (x (j + 1)) = e j := by
  have := hfl i
  choose ext hext using fun j : ℕ => res_surjective (F := F) (i := i) (hO j.le_succ)
  let y : ∀ j, sec F i (O j) := fun j => Nat.rec 0 (fun j y => ext j (y - e j)) j
  have hy : ∀ j, SheafComplex.res F (hO j.le_succ) (y (j + 1)) = y j - e j := fun j => hext j _
  have hS : Monotone fun j => O j ⊓ Ω j := fun a b hab => inf_le_inf (hO hab) (hΩ hab)
  obtain ⟨t, ht⟩ := exists_res_eq_of_monotone hS
    (fun j => SheafComplex.res F (inf_le_left : O j ⊓ Ω j ≤ O j) (y j)) fun j => by
      rw [res_res, ← res_res (inf_le_left : O j ⊓ Ω j ≤ O j) (hO j.le_succ), hy, map_sub,
        show SheafComplex.res F _ (e j) = 0 from he j, sub_zero]
  obtain ⟨t, rfl⟩ := res_surjective (F := F) (le_top : ⨆ j, O j ⊓ Ω j ≤ ⊤) t
  refine ⟨fun j => y j - SheafComplex.res F le_top t, fun j => ?_, fun j => ?_⟩
  · rw [IsRel, map_sub, res_res, ← ht j, res_res, sub_self]
  · rw [map_sub, hy, res_res, sub_sub_sub_cancel_right, sub_sub_cancel]

/-- **The union of a sequence of pairs.** If the relative classes below a degree die one step
earlier in the sequence, the union has no relative cohomology below this degree. -/
theorem isRelCoboundary_iSup (hfl : ∀ i, (F.X i).IsFlasque) (hO : Monotone O) (hΩ : Monotone Ω)
    (h : ∀ j, ∀ k < N, ∀ c : sec F k (O (j + 1)), IsRelCocycle (Ω (j + 1)) c →
      IsRelCoboundary (Ω (j + 1)) (SheafComplex.res F (hO j.le_succ) c)) (hk : k < N)
    {c : sec F k (⨆ j, O j)} (hc : IsRelCocycle (⨆ j, Ω j) c) : IsRelCoboundary (⨆ j, Ω j) c := by
  choose b hb hdb using fun j : ℕ => h j k hk (SheafComplex.res F (le_iSup O (j + 1)) c)
    ⟨(hc.res _).1, (hc.res _).2.mono (le_iSup Ω (j + 1))⟩
  simp only [res_res] at hdb
  have hz : ∀ j, IsRelCocycle (Ω (j + 1)) (b j - SheafComplex.res F (hO j.le_succ) (b (j + 1))) :=
    fun j => isRelCocycle_sub (hb j) (((hb (j + 1)).mono (hΩ (j + 1).le_succ)).res _) (by
      rw [← res_diff, hdb, hdb, res_res])
  choose u hu hdu using fun j : ℕ => h j (k - 1) (by omega) _
    ⟨(hz (j + 1)).1, (hz (j + 1)).2.mono (hΩ (j + 1).le_succ)⟩
  obtain ⟨x, hx, hxu⟩ := exists_sub_res_eq hfl hO hΩ u fun j => (hu j).mono (hΩ j.le_succ)
  obtain ⟨t, ht⟩ := exists_res_eq_of_monotone hO (fun j => SheafComplex.res F (hO j.le_succ)
    (b (j + 1)) - diff F (k - 1 - 1) (k - 1) (O j) (x j)) fun j => by
      have h1 := hdu j
      rw [← hxu j, map_sub, map_sub, ← res_diff] at h1
      rw [map_sub, ← sub_eq_zero, sub_sub_sub_comm, ← neg_sub (diff F _ _ _ (x j)), h1]
      simp
  refine ⟨t, ?_, ?_⟩
  · refine eq_of_cover (Vs := fun j => O j ⊓ Ω j)
      (fun j => inf_le_inf (le_iSup O j) (le_iSup Ω j)) ?_ fun j => ?_
    · exact (iSup_inf_of_monotone hO hΩ).ge
    · rw [res_res, map_zero, ← res_res (inf_le_left : O j ⊓ Ω j ≤ O j) (le_iSup O j), ht]
      exact (((hb (j + 1)).mono (hΩ (j.le_succ.trans (j + 1).le_succ))).res _).sub (hx j).diff
  · refine eq_of_cover (le_iSup O) le_rfl fun j => ?_
    rw [res_diff, ht, map_sub, SheafComplex.diff_diff, sub_zero, ← res_diff, hdb, res_res]

end Telescope

/-! ### The pairs of points of a fibre with the same limit

These pairs have a decreasing sequence of neighbourhoods in `F × F` such that a class of degree less
than `2 m` with support in one of them vanishes on a slightly smaller open set. -/

namespace Tube

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {f : E → ℂ}
  {x : E} {T : Tube f x} {η ρ t : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (L : E ≃L[ℂ] H)

/-- The flow towards the zeros is an open embedding of the fibre in a fibre closer to the zeros. -/
theorem isOpenEmbedding_stretch (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) (ht : t ≤ 0) :
    IsOpenEmbedding fun a : T.fibre η ρ => (⟨T.stretch t a, by
      rw [map_stretch_of_nonpos ht a.2.1, a.2.2.1]⟩ : {b // f b = (Real.exp t : ℂ) * η}) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hc : ∀ s, Continuous (T.stretch s) := fun s =>
    T.continuous_stretch.comp (Continuous.prodMk_right s)
  let h : E ≃ₜ E :=
    { toFun := T.stretch t
      invFun := T.stretch (-t)
      left_inv := fun b => by rw [← T.stretch_add, neg_add_cancel, T.stretch_zero]
      right_inv := fun b => by rw [← T.stretch_add, add_neg_cancel, T.stretch_zero]
      continuous_toFun := hc t
      continuous_invFun := hc (-t) }
  refine ⟨(IsEmbedding.of_comp ((hc t).comp continuous_subtype_val |>.subtype_mk _)
    continuous_subtype_val (h.isEmbedding.comp IsEmbedding.subtypeVal)), ?_⟩
  obtain ⟨V, hV, -, hVt⟩ := exists_isOpen_image_stretch hη hρ ht
  convert hV.preimage (continuous_subtype_val (p := fun b => f b = (Real.exp t : ℂ) * η)) using 1
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    exact (hVt.subset ⟨a, a.2, rfl⟩).1
  · intro hb
    obtain ⟨a, ha, hab⟩ := hVt.superset ⟨hb, b.2⟩
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

/-- The fibre has charts in which the flow towards the zeros is a holomorphic immersion. -/
theorem exists_fibreChart {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y] (hY : finrank ℂ Y + 1 = finrank ℂ E)
    (hf : ∀ b ∈ ball x T.r, ContDiffAt ℂ 2 f b)
    (hdf : ∀ b ∈ ball x T.r, f b ≠ 0 → fderiv ℂ f b ≠ 0) (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r)
    (ht : t ≤ 0) (a : T.fibre η ρ) :
    ∃ (e : OpenPartialHomeomorph (T.fibre η ρ) Y) (g : Y → H), a ∈ e.source ∧
      ContDiffAt ℂ 2 g (e a) ∧ Function.Injective (fderiv ℂ g (e a)) ∧
      ∀ q ∈ e.target, L (T.stretch t (e.symm q)) = g q := by
  have hj := isOpenEmbedding_stretch (T := T) hη hρ ht
  have : Nonempty (T.fibre η ρ) := ⟨a⟩
  have ha := T.core_subset_ball (stretch_mem_core ht a.2.1)
  obtain ⟨e, g, hae, hg, hg', he⟩ := exists_levelChart hY
    (⟨T.stretch t a, by rw [map_stretch_of_nonpos ht a.2.1, a.2.2.1]⟩ :
      {b // f b = (Real.exp t : ℂ) * η}) (hf _ ha) (hdf _ ha (by
        rw [map_stretch_of_nonpos ht a.2.1, a.2.2.1]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
          (Complex.ofReal_ne_zero.2 hη.ne')))
  refine ⟨(hj.toOpenPartialHomeomorph _).trans e, L ∘ g, ⟨trivial, hae⟩,
    L.contDiff.contDiffAt.comp _ hg, ?_, fun q hq => ?_⟩
  · rw [L.comp_fderiv]
    exact L.injective.comp hg'
  · have h1 := congrArg Subtype.val ((hj.toOpenPartialHomeomorph _).right_inv hq.2)
    exact congrArg L (h1.trans (he q hq.1))

/-- The points of the fibre whose limit lies in a compact part of the ball form a compact set. -/
theorem isCompact_limit_preimage (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) {K : Set E}
    (hK : IsCompact K) (hKρ : K ⊆ ball x ρ) : IsCompact {a : T.fibre η ρ | T.limit a ∈ K} := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have hρr : ρ ≤ T.r := by
    have : 0 ≤ T.reach η := by
      have := T.K_nonneg
      have := T.κ_pos
      rw [reach]
      positivity
    linarith
  have h1 : IsCompact (K ∩ f ⁻¹' {0}) := hK.of_isClosed_subset
    ((T.continuousOn.mono (hKρ.trans (ball_subset_ball hρr))).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_singleton) inter_subset_left
  have h2 : IsCompact ((↑) ⁻¹' (K ∩ f ⁻¹' {0}) : Set {b | b ∈ ball x ρ ∧ f b = 0}) := by
    refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 h1
    rintro b ⟨hb, hb'⟩
    exact ⟨⟨b, hKρ hb, hb'⟩, rfl⟩
  convert (isProperMap_limit hη hρ).isCompact_preimage h2 using 1
  ext a
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  exact ⟨fun h => ⟨h, map_limit a.2.1⟩, fun h => h.1⟩

variable {R : Type u} [Ring R]
  {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (T.fibre η ρ × T.fibre η ρ))) ℤ}
  {n₀ k : ℤ} {m : ℕ} {y : H}

/-- One step: a class that lives near the pairs of points which the flow brings close to each other
dies on a smaller open set. -/
theorem exists_isRelCoboundary_res_step (hF : HasConvexVanishing F) (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hm : m + 1 = finrank ℂ E)
    (hf : ∀ b ∈ ball x T.r, ContDiffAt ℂ 2 f b)
    (hdf : ∀ b ∈ ball x T.r, f b ≠ 0 → fderiv ℂ f b ≠ 0) (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r)
    {r r' : ℝ} (hr : 0 < r) (hrr' : r < r') :
    ∃ D > 0, ∀ d, 0 < d → d ≤ D → ∀ t ≤ 0, ∀ ε,
      (∀ a ∈ T.fibre η ρ, ‖L (T.stretch t a) - L (T.limit a)‖ ≤ ε) →
      (∀ z, ‖L z - y‖ ≤ r' + ε → z ∈ ball x ρ) →
      ∀ {W O Ω : Opens (TopCat.of (T.fibre η ρ × T.fibre η ρ))} (hOW : O ≤ W),
      (∀ p ∈ O, ‖L (T.limit p.1) - y‖ + ε ≤ r ∧ ‖L (T.limit p.2) - y‖ + ε ≤ r) →
      (∀ p : T.fibre η ρ × T.fibre η ρ, ‖L (T.limit p.1) - y‖ ≤ r' + ε →
        ‖L (T.limit p.2) - y‖ ≤ r' + ε → p ∈ W) →
      (∀ p, p ∈ Ω ↔ d < ‖L (T.stretch t p.1) - L (T.stretch t p.2)‖) →
      ∀ k < 2 * (m : ℤ), ∀ c : sec F k W, IsRelCocycle Ω c →
        IsRelCoboundary Ω (SheafComplex.res F hOW c) := by
  have : FiniteDimensional ℂ H := L.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ H := FiniteDimensional.trans ℝ ℂ H
  have : ProperSpace H := FiniteDimensional.proper ℂ H
  obtain ⟨χ, C, hχ, h0, hC0, hC, h1, hs⟩ := exists_productCutoff y hr hrr'
  refine ⟨(C + 1)⁻¹, by positivity, fun d hd hdD t ht ε hε hball W O Ω hOW hO hW hΩ k hk c hc => ?_⟩
  have hsc : Continuous (T.stretch t) := T.continuous_stretch.comp (Continuous.prodMk_right t)
  let v : T.fibre η ρ → H := fun a => L (T.stretch t a)
  have hv : Continuous v := L.continuous.comp (hsc.comp continuous_subtype_val)
  -- the support of the cutoff function is compact
  have hle : ∀ a : T.fibre η ρ, ‖v a - y‖ ≤ r' → ‖L (T.limit a) - y‖ ≤ r' + ε := fun a ha => by
    have h2 := norm_add_le (L (T.limit a) - v a) (v a - y)
    rw [sub_add_sub_cancel, norm_sub_rev (L (T.limit a)) (v a)] at h2
    linarith [hε a a.2]
  have hsub : tsupport (fun p : T.fibre η ρ × T.fibre η ρ => χ (v p.1, v p.2)) ⊆
      {a | ‖v a - y‖ ≤ r'} ×ˢ {a | ‖v a - y‖ ≤ r'} := by
    have hcl : IsClosed {a | ‖v a - y‖ ≤ r'} :=
      isClosed_le (hv.sub continuous_const).norm continuous_const
    refine closure_minimal (fun p hp => ?_) (hcl.prod hcl)
    have h2 := hs _ hp
    rw [dist_eq_norm, dist_eq_norm] at h2
    exact ⟨h2.1.le, h2.2.le⟩
  have hK : IsCompact {a : T.fibre η ρ | T.limit a ∈ L ⁻¹' closedBall y (r' + ε)} :=
    isCompact_limit_preimage hη hρ (L.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
      fun z hz => hball z (mem_closedBall_iff_norm.1 hz)
  refine isRelCoboundary_res_of_norm_sub (X := TopCat.of (T.fibre η ρ × T.fibre η ρ))
    (Y := EuclideanSpace ℂ (Fin m)) (β := fun p => v p.1) (α := fun p => v p.2) (χ := χ) hF hfl hb
    (hv.comp continuous_fst) (hv.comp continuous_snd) hχ h0 hC ?_ ?_ (fun p _ => ?_) hd ?_ ?_ hOW
    (fun p hp => ?_) hΩ hc
  · exact (hK.prod hK).of_isClosed_subset (isClosed_tsupport _) fun p hp =>
      ⟨mem_closedBall_iff_norm.2 (hle _ (hsub hp).1), mem_closedBall_iff_norm.2 (hle _ (hsub hp).2)⟩
  · exact fun p hp => hW p (hle _ (hsub hp).1) (hle _ (hsub hp).2)
  · obtain ⟨e, g, hpe, hg, hg', he⟩ := exists_fibreChart (Y := EuclideanSpace ℂ (Fin m)) L
      (by rwa [finrank_euclideanSpace_fin]) hf hdf hη hρ ht p.1
    obtain ⟨e', g', hpe', hh, hh', he'⟩ := exists_fibreChart (Y := EuclideanSpace ℂ (Fin m)) L
      (by rwa [finrank_euclideanSpace_fin]) hf hdf hη hρ ht p.2
    exact ⟨e.prod e', g, g', ⟨hpe, hpe'⟩, hg, hh, hg', hh', fun q hq => ⟨he _ hq.1, he' _ hq.2⟩⟩
  · have h2 : d ^ 2 * C ≤ (C + 1)⁻¹ * C := by
      have h3 : (C + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hC0
    refine h2.trans_lt ?_
    rw [inv_mul_lt_one₀ (by positivity)]
    linarith
  · rwa [finrank_euclideanSpace_fin]
  · have h2 : ∀ a : T.fibre η ρ, ‖L (T.limit a) - y‖ + ε ≤ r → dist (v a) y ≤ r := fun a ha => by
      have h3 := norm_add_le (v a - L (T.limit a)) (L (T.limit a) - y)
      rw [sub_add_sub_cancel] at h3
      rw [dist_eq_norm]
      linarith [hε a a.2]
    exact (h1 (v p.1, v p.2) (h2 _ (hO p hp).1) (h2 _ (hO p hp).2)).ge

/-- The flow towards the zeros comes uniformly close to the limit. -/
theorem exists_norm_stretch_sub_limit_le (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t ≤ 0, ∀ a ∈ T.fibre η ρ, ‖L (T.stretch t a) - L (T.limit a)‖ ≤ ε := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨m, hm⟩ := exists_norm_point_sub_limit_lt (T := T) hη hρ
    (show 0 < ε / (‖(L : E →L[ℂ] H)‖ + 1) by positivity)
  refine ⟨min 0 (m - Real.log η), min_le_left _ _, fun a ha => ?_⟩
  have h1 := hm a ha ((Real.log η + min 0 (m - Real.log η) : ℝ) : ℂ)
    (by simp [sector]) (by
      rw [Complex.ofReal_re]
      linarith [min_le_right 0 (m - Real.log η)])
  rw [point, Complex.ofReal_re, Complex.ofReal_im, T.turn_zero, add_sub_cancel_left,
    lt_div_iff₀ (by positivity)] at h1
  rw [← map_sub]
  refine ((L : E →L[ℂ] H).le_opNorm _).trans (le_trans ?_ h1.le)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

/-- **Classes supported near the pairs with the same limit.** The open sets `Ω j` exhaust the pairs
with different limits, the open sets `O j` exhaust the pairs whose limits lie in a ball, and a class
of degree less than `2 m` over `O (j + 1)` that vanishes on `Ω (j + 1)` is zero over `O j`. -/
theorem exists_isRelCoboundary_res (hF : HasConvexVanishing F) (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hm : m + 1 = finrank ℂ E)
    (hf : ∀ b ∈ ball x T.r, ContDiffAt ℂ 2 f b)
    (hdf : ∀ b ∈ ball x T.r, f b ≠ 0 → fderiv ℂ f b ≠ 0) (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r)
    {δ : ℝ} (hδ : 0 < δ) (hball : ∀ z, ‖L z - y‖ ≤ δ → z ∈ ball x ρ) :
    ∃ (Ω O : ℕ → Opens (TopCat.of (T.fibre η ρ × T.fibre η ρ))) (hO : Monotone O), Monotone Ω ∧
      (∀ p : T.fibre η ρ × T.fibre η ρ, (∃ j, p ∈ Ω j) ↔ T.limit p.1 ≠ T.limit p.2) ∧
      (∀ p : T.fibre η ρ × T.fibre η ρ, (∃ j, p ∈ O j) ↔
        ‖L (T.limit p.1) - y‖ < δ ∧ ‖L (T.limit p.2) - y‖ < δ) ∧
      ∀ j, ∀ k < 2 * (m : ℤ), ∀ c : sec F k (O (j + 1)), IsRelCocycle (Ω (j + 1)) c →
        IsRelCoboundary (Ω (j + 1)) (SheafComplex.res F (hO j.le_succ) c) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  -- the radii
  let e : ℕ → ℝ := fun j => δ * (1 - (1 / 2) ^ (j + 1))
  let g : ℕ → ℝ := fun j => δ * (1 / 2) ^ (j + 2)
  have hg : ∀ j, 0 < g j := fun j => by positivity
  have heg : ∀ j, e (j + 1) = e j + g j := fun j => by
    simp only [e, g]
    ring
  have he0 : ∀ j, 0 < e j := fun j =>
    mul_pos hδ (sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) j.succ_ne_zero))
  have heδ : ∀ j, e j < δ := fun j => by
    have : 0 < δ * (1 / 2) ^ (j + 1) := by positivity
    simp only [e]
    linarith
  choose b hb0 hstep using fun j => exists_isRelCoboundary_res_step (F := F) (y := y) L hF hfl hb hm
    hf hdf hη hρ (r := e j + g j / 3) (r' := e j + 2 * g j / 3) (by linarith [he0 j, hg j])
    (by linarith [hg j])
  -- the distances
  obtain ⟨D, hD0, hD4, hDb⟩ : ∃ D : ℕ → ℝ, (∀ j, 0 < D j) ∧ (∀ j, D (j + 1) ≤ D j / 4) ∧
      ∀ j, D (j + 1) ≤ b j := by
    refine ⟨fun j => Nat.rec 1 (fun j d => min (d / 4) (b j)) j, fun j => ?_,
      fun j => min_le_left _ _, fun j => min_le_right _ _⟩
    induction j with
    | zero => exact one_pos
    | succ j ih => exact lt_min (by linarith) (hb0 j)
  have hε : ∀ j, 0 < min (D j / 16) (g (j - 1) / 4) := fun j =>
    lt_min (by linarith [hD0 j]) (by linarith [hg (j - 1)])
  choose t ht0 ht using fun j => exists_norm_stretch_sub_limit_le L hη hρ (hε j)
  let ℓ : T.fibre η ρ → H := fun a => L (T.limit a)
  let v : ℕ → T.fibre η ρ → H := fun j a => L (T.stretch (t j) a)
  have hℓ : Continuous ℓ := L.continuous.comp
    (continuousOn_limit.mono fun a ha => ha.1).domRestrict
  have hv : ∀ j, Continuous (v j) := fun j => L.continuous.comp
    ((T.continuous_stretch.comp (Continuous.prodMk_right (t j))).comp continuous_subtype_val)
  have hvℓ : ∀ j a, ‖v j a - ℓ a‖ ≤ D j / 16 := fun j a => (ht j a a.2).trans (min_le_left _ _)
  have h1 : ∀ j a a', ‖v j a - v j a'‖ ≤ ‖ℓ a - ℓ a'‖ + D j / 8 := fun j a a' => by
    have h2 := norm_add₃_le (a := v j a - ℓ a) (b := ℓ a - ℓ a') (c := ℓ a' - v j a')
    rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (ℓ a') (v j a')] at h2
    linarith [hvℓ j a, hvℓ j a']
  have h2 : ∀ j a a', ‖ℓ a - ℓ a'‖ ≤ ‖v j a - v j a'‖ + D j / 8 := fun j a a' => by
    have h2 := norm_add₃_le (a := ℓ a - v j a) (b := v j a - v j a') (c := v j a' - ℓ a')
    rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (ℓ a) (v j a)] at h2
    linarith [hvℓ j a, hvℓ j a']
  have hemono : Monotone e := monotone_nat_of_le_succ fun j => by linarith [heg j, hg j]
  let Ω : ℕ → Opens (TopCat.of (T.fibre η ρ × T.fibre η ρ)) := fun j =>
    ⟨{p | D j < ‖v j p.1 - v j p.2‖}, isOpen_lt continuous_const
      (((hv j).comp continuous_fst).sub ((hv j).comp continuous_snd)).norm⟩
  let O : ℕ → Opens (TopCat.of (T.fibre η ρ × T.fibre η ρ)) := fun j =>
    ⟨{p | ‖ℓ p.1 - y‖ < e j ∧ ‖ℓ p.2 - y‖ < e j}, (isOpen_lt
      ((hℓ.comp continuous_fst).sub continuous_const).norm continuous_const).inter (isOpen_lt
      ((hℓ.comp continuous_snd).sub continuous_const).norm continuous_const)⟩
  have hO : Monotone O := fun i j hij p hp =>
    ⟨hp.1.trans_le (hemono hij), hp.2.trans_le (hemono hij)⟩
  refine ⟨Ω, O, hO, monotone_nat_of_le_succ fun j p hp => ?_, fun p => ⟨?_, fun hp => ?_⟩,
    fun p => ⟨?_, fun hp => ?_⟩, fun j k hk c hc => ?_⟩
  · have hp : D j < ‖v j p.1 - v j p.2‖ := hp
    show D (j + 1) < ‖v (j + 1) p.1 - v (j + 1) p.2‖
    linarith [h1 j p.1 p.2, h2 (j + 1) p.1 p.2, hD4 j, hD0 j, hD0 (j + 1)]
  · rintro ⟨j, hp⟩ h
    have hp : D j < ‖v j p.1 - v j p.2‖ := hp
    have h3 : ℓ p.1 = ℓ p.2 := congrArg L h
    have h4 := h1 j p.1 p.2
    rw [h3, sub_self, norm_zero] at h4
    linarith [hD0 j]
  · have h3 : 0 < ‖ℓ p.1 - ℓ p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hp (L.injective h))
    have h4 : ∀ j, D j ≤ D 0 * (1 / 4) ^ j := fun j => by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        linarith [hD4 j]
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ‖ℓ p.1 - ℓ p.2‖ / (2 * D 0) by
      have := hD0 0
      positivity) (show (1 / 4 : ℝ) < 1 by norm_num)
    rw [lt_div_iff₀ (by linarith [hD0 0])] at hj
    refine ⟨j, show D j < ‖v j p.1 - v j p.2‖ from ?_⟩
    linarith [h4 j, h2 j p.1 p.2, hD0 j]
  · rintro ⟨j, hp⟩
    exact ⟨hp.1.trans (heδ j), hp.2.trans (heδ j)⟩
  · obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - max ‖ℓ p.1 - y‖ ‖ℓ p.2 - y‖ / δ from
      sub_pos.2 ((div_lt_one hδ).2 (max_lt hp.1 hp.2))) (show (1 / 2 : ℝ) < 1 by norm_num)
    have h3 : max ‖ℓ p.1 - y‖ ‖ℓ p.2 - y‖ < e j := by
      have h4 : max ‖ℓ p.1 - y‖ ‖ℓ p.2 - y‖ / δ < 1 - (1 / 2) ^ j := by linarith
      rw [div_lt_iff₀ hδ] at h4
      have h5 : 0 < δ * (1 / 2) ^ j := by positivity
      have h6 : e j = (1 - (1 / 2) ^ j) * δ + δ * (1 / 2) ^ j / 2 := by
        simp only [e]
        ring
      linarith
    exact ⟨j, (le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3⟩
  · have hεg : min (D (j + 1) / 16) (g (j + 1 - 1) / 4) ≤ g j / 4 := min_le_right _ _
    refine hstep j (D (j + 1)) (hD0 _) (hDb j) (t (j + 1)) (ht0 _) _ (ht (j + 1))
      (fun z hz => hball z ?_) (hO j.le_succ) (fun p hp => ⟨?_, ?_⟩) (fun p hp hp' => ⟨?_, ?_⟩)
      (fun p => Iff.rfl) k hk c hc
    · linarith [heδ (j + 1), heg j, hg j]
    · linarith [hp.1, hg j]
    · linarith [hp.2, hg j]
    · show ‖ℓ p.1 - y‖ < e (j + 1)
      linarith [heg j, hg j]
    · show ‖ℓ p.2 - y‖ < e (j + 1)
      linarith [heg j, hg j]

/-- **Classes supported in the set of pairs with the same limit vanish** in degrees less than `2 m`,
over the pairs whose limits lie in a ball. -/
theorem isRelCoboundary_of_limit (hF : HasConvexVanishing F) (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hm : m + 1 = finrank ℂ E)
    (hf : ∀ b ∈ ball x T.r, ContDiffAt ℂ 2 f b)
    (hdf : ∀ b ∈ ball x T.r, f b ≠ 0 → fderiv ℂ f b ≠ 0) (hη : 0 < η) (hρ : ρ + T.reach η ≤ T.r)
    {δ : ℝ} (hδ : 0 < δ) (hball : ∀ z, ‖L z - y‖ ≤ δ → z ∈ ball x ρ)
    {W U : Opens (TopCat.of (T.fibre η ρ × T.fibre η ρ))}
    (hW : ∀ p : T.fibre η ρ × T.fibre η ρ, p ∈ W ↔
      ‖L (T.limit p.1) - y‖ < δ ∧ ‖L (T.limit p.2) - y‖ < δ)
    (hU : ∀ p : T.fibre η ρ × T.fibre η ρ, p ∈ U ↔ T.limit p.1 ≠ T.limit p.2)
    (hk : k < 2 * (m : ℤ)) {c : sec F k W} (hc : IsRelCocycle U c) : IsRelCoboundary U c := by
  obtain ⟨Ω, O, hO, hΩ, hΩU, hOW, h⟩ := exists_isRelCoboundary_res L hF hfl hb hm hf hdf hη hρ hδ
    hball
  obtain rfl : W = ⨆ j, O j := Opens.ext (Set.ext fun p =>
    (hW p).trans ((hOW p).symm.trans Opens.mem_iSup.symm))
  obtain rfl : U = ⨆ j, Ω j := Opens.ext (Set.ext fun p =>
    (hU p).trans ((hΩU p).symm.trans Opens.mem_iSup.symm))
  exact isRelCoboundary_iSup hfl hO hΩ h hk hc

end Tube

end FurtherNotions.VanishingExt

end
