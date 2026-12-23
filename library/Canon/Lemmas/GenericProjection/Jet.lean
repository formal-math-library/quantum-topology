/-
Second order flatness and interpolation of second order jets by polynomial maps.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Interpolation of second order jets

* `GenericProjection.Flat f w`: the map `f` is of class `C²` at `w` and vanishes there together
  with its first two derivatives.
* `GenericProjection.polyMap`: the polynomial maps of bounded degree, linear in their coefficients.
* `GenericProjection.exists_polyMap_flat_sub`: at finitely many immersed points with distinct
  images, a polynomial map on the ambient space pulls back to any prescribed second order jets.
-/

open Filter Topology
open scoped ContDiff

namespace GenericProjection

/-! ### Flatness of order two -/

section Flat

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The map `f` is of class `C²` at `w` and vanishes there with its first two derivatives. -/
structure Flat (f : E → F) (w : E) : Prop where
  contDiffAt : ContDiffAt ℝ 2 f w
  apply_eq : f w = 0
  fderiv_eq : fderiv ℝ f w = 0
  fderiv_fderiv_eq : fderiv ℝ (fderiv ℝ f) w = 0

/-- A map of class `C²` is differentiable near the point and so is its derivative at the point. -/
theorem eventually_differentiableAt {f : E → F} {w : E} (hf : ContDiffAt ℝ 2 f w) :
    (∀ᶠ x in 𝓝 w, DifferentiableAt ℝ f x) ∧ DifferentiableAt ℝ (fderiv ℝ f) w :=
  ⟨(hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num),
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)⟩

/-- A map near zero is flat. -/
theorem Flat.zero (w : E) : Flat (fun _ : E => (0 : F)) w :=
  ⟨contDiffAt_const, rfl, by simp, by simp⟩

/-- A sum of flat maps is flat. -/
theorem Flat.add {f g : E → F} {w : E} (hf : Flat f w) (hg : Flat g w) :
    Flat (fun x => f x + g x) w := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf.contDiffAt
  obtain ⟨g1, g2⟩ := eventually_differentiableAt hg.contDiffAt
  refine ⟨hf.contDiffAt.add hg.contDiffAt, by simp [hf.apply_eq, hg.apply_eq], ?_, ?_⟩
  · rw [fderiv_fun_add f1.self_of_nhds g1.self_of_nhds, hf.fderiv_eq, hg.fderiv_eq, add_zero]
  · have h : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 w] fun x => fderiv ℝ f x + fderiv ℝ g x := by
      filter_upwards [f1, g1] with x h1 h2 using fderiv_fun_add h1 h2
    rw [h.fderiv_eq, fderiv_fun_add f2 g2, hf.fderiv_fderiv_eq, hg.fderiv_fderiv_eq, add_zero]

/-- A finite sum of flat maps is flat. -/
theorem Flat.sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {w : E}
    (hf : ∀ i ∈ s, Flat (f i) w) : Flat (fun x => ∑ i ∈ s, f i x) w := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Flat.zero (F := F) w
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h

/-- A flat map followed by a bounded bilinear pairing with a `C²` map is flat. -/
theorem Flat.bilinear {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : F →L[ℝ] G →L[ℝ] H) {f : E → F} {g : E → G} {w : E} (hf : Flat f w)
    (hg : ContDiffAt ℝ 2 g w) : Flat (fun x => B (f x) (g x)) w := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf.contDiffAt
  obtain ⟨g1, g2⟩ := eventually_differentiableAt hg
  have h : fderiv ℝ (fun x => B (f x) (g x)) =ᶠ[𝓝 w] fun x =>
      (B (f x)).comp (fderiv ℝ g x) + (B.flip (g x)).comp (fderiv ℝ f x) := by
    filter_upwards [f1, g1] with x h1 h2
    have hB : HasFDerivAt (fun y => B (f y)) (B.comp (fderiv ℝ f x)) x :=
      B.hasFDerivAt.comp x h1.hasFDerivAt
    rw [(hB.clm_apply h2.hasFDerivAt).fderiv]
    ext v
    simp
  refine ⟨(B.contDiff.contDiffAt.comp w hf.contDiffAt).clm_apply hg, by simp [hf.apply_eq], ?_, ?_⟩
  · rw [h.eq_of_nhds]
    simp [hf.apply_eq, hf.fderiv_eq]
  · rw [h.fderiv_eq]
    have d1 : DifferentiableAt ℝ (fun x => B (f x)) w :=
      B.differentiableAt.comp w f1.self_of_nhds
    have d2 : DifferentiableAt ℝ (fun x => B.flip (g x)) w :=
      B.flip.differentiableAt.comp w g1.self_of_nhds
    have e1 : fderiv ℝ (fun x => B (f x)) w = 0 := by
      have hB : HasFDerivAt (fun x => B (f x)) (B.comp (fderiv ℝ f w)) w :=
        B.hasFDerivAt.comp w f1.self_of_nhds.hasFDerivAt
      rw [hB.fderiv, hf.fderiv_eq]
      simp
    rw [fderiv_fun_add (d1.clm_comp g2) (d2.clm_comp f2), fderiv_clm_comp d1 g2,
      fderiv_clm_comp d2 f2, hf.fderiv_fderiv_eq, hf.fderiv_eq, e1, hf.apply_eq]
    ext a b
    simp

/-- A flat map composed with a `C²` map is flat. -/
theorem Flat.comp {f : F → G} {e : E → F} {w : E} (hf : Flat f (e w))
    (he : ContDiffAt ℝ 2 e w) : Flat (fun x => f (e x)) w := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf.contDiffAt
  obtain ⟨e1, e2⟩ := eventually_differentiableAt he
  have h : fderiv ℝ (fun x => f (e x)) =ᶠ[𝓝 w] fun x =>
      (fderiv ℝ f (e x)).comp (fderiv ℝ e x) := by
    filter_upwards [he.continuousAt.eventually f1, e1] with x h1 h2 using fderiv_comp x h1 h2
  refine ⟨hf.contDiffAt.comp w he, hf.apply_eq, ?_, ?_⟩
  · rw [h.eq_of_nhds]
    simp [hf.fderiv_eq]
  · have d : DifferentiableAt ℝ (fun x => fderiv ℝ f (e x)) w := f2.comp w e1.self_of_nhds
    have d0 : fderiv ℝ (fun x => fderiv ℝ f (e x)) w = 0 := by
      have hc : HasFDerivAt (fun x => fderiv ℝ f (e x))
          ((fderiv ℝ (fderiv ℝ f) (e w)).comp (fderiv ℝ e w)) w :=
        f2.hasFDerivAt.comp w e1.self_of_nhds.hasFDerivAt
      rw [hc.fderiv, hf.fderiv_fderiv_eq]
      simp
    rw [h.fderiv_eq, fderiv_clm_comp d e2, d0, hf.fderiv_eq]
    ext a b
    simp

/-- Maps with flat difference have the same value and first two derivatives. -/
theorem Flat.jet_eq {f g : E → F} {w : E} (hf : ContDiffAt ℝ 2 f w) (hg : ContDiffAt ℝ 2 g w)
    (h : Flat (fun x => f x - g x) w) :
    f w = g w ∧ fderiv ℝ f w = fderiv ℝ g w ∧
      fderiv ℝ (fderiv ℝ f) w = fderiv ℝ (fderiv ℝ g) w := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf
  obtain ⟨g1, g2⟩ := eventually_differentiableAt hg
  refine ⟨sub_eq_zero.1 h.apply_eq, ?_, ?_⟩
  · have := h.fderiv_eq
    rwa [fderiv_fun_sub f1.self_of_nhds g1.self_of_nhds, sub_eq_zero] at this
  · have h' : fderiv ℝ (fun x => f x - g x) =ᶠ[𝓝 w] fun x => fderiv ℝ f x - fderiv ℝ g x := by
      filter_upwards [f1, g1] with x h1 h2 using fderiv_fun_sub h1 h2
    have := h.fderiv_fderiv_eq
    rwa [h'.fderiv_eq, fderiv_fun_sub f2 g2, sub_eq_zero] at this

end Flat

/-- The cube of a real function vanishing at a point is flat there. -/
theorem Flat.cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {w : E}
    (hf : ContDiffAt ℝ 2 f w) (h0 : f w = 0) : Flat (fun x => f x ^ 3) w := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf
  have h : fderiv ℝ (fun x => f x ^ 3) =ᶠ[𝓝 w] fun x => (3 * f x ^ 2) • fderiv ℝ f x := by
    filter_upwards [f1] with x hx
    rw [fderiv_fun_pow 3 hx]
    ext v
    simp [nsmul_eq_mul, mul_assoc]
  refine ⟨hf.pow 3, by simp [h0], ?_, ?_⟩
  · rw [h.eq_of_nhds]
    simp [h0]
  · have d : DifferentiableAt ℝ (fun x => 3 * f x ^ 2) w :=
      (f1.self_of_nhds.pow 2).const_mul 3
    have d0 : fderiv ℝ (fun x => 3 * f x ^ 2) w = 0 := by
      rw [((f1.self_of_nhds.hasFDerivAt.pow 2).const_mul 3).fderiv]
      simp [h0]
    rw [h.fderiv_eq, fderiv_fun_smul d f2, d0]
    ext a b
    simp [h0]

/-! ### Polynomial maps of bounded degree -/

section Poly

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- A real function given by a polynomial of total degree at most `D`. -/
def IsPolyLE (D : ℕ) (f : (σ → ℝ) → ℝ) : Prop :=
  ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ D ∧ ∀ x, MvPolynomial.eval x p = f x

omit [Fintype σ] in
/-- Constants are polynomials of degree `0`. -/
theorem IsPolyLE.const (D : ℕ) (r : ℝ) : IsPolyLE (σ := σ) D fun _ => r :=
  ⟨MvPolynomial.C r, by simp, by simp⟩

omit [Fintype σ] in
/-- Coordinates are polynomials of degree `1`. -/
theorem IsPolyLE.coord (i : σ) : IsPolyLE 1 fun x : σ → ℝ => x i :=
  ⟨MvPolynomial.X i, by simp, by simp⟩

omit [Fintype σ] in
/-- The degree bound can be enlarged. -/
theorem IsPolyLE.mono {D D' : ℕ} {f : (σ → ℝ) → ℝ} (hf : IsPolyLE D f) (h : D ≤ D') :
    IsPolyLE D' f :=
  hf.imp fun _ hp => ⟨hp.1.trans h, hp.2⟩

omit [Fintype σ] in
/-- Sums of polynomials. -/
theorem IsPolyLE.add {D : ℕ} {f g : (σ → ℝ) → ℝ} (hf : IsPolyLE D f) (hg : IsPolyLE D g) :
    IsPolyLE D fun x => f x + g x := by
  obtain ⟨p, hp, hp'⟩ := hf
  obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq), by simp [hp', hq']⟩

omit [Fintype σ] in
/-- Differences of polynomials. -/
theorem IsPolyLE.sub {D : ℕ} {f g : (σ → ℝ) → ℝ} (hf : IsPolyLE D f) (hg : IsPolyLE D g) :
    IsPolyLE D fun x => f x - g x := by
  obtain ⟨p, hp, hp'⟩ := hf
  obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨p - q, (MvPolynomial.totalDegree_sub _ _).trans (max_le hp hq), by simp [hp', hq']⟩

omit [Fintype σ] in
/-- Products of polynomials. -/
theorem IsPolyLE.mul {D D' : ℕ} {f g : (σ → ℝ) → ℝ} (hf : IsPolyLE D f) (hg : IsPolyLE D' g) :
    IsPolyLE (D + D') fun x => f x * g x := by
  obtain ⟨p, hp, hp'⟩ := hf
  obtain ⟨q, hq, hq'⟩ := hg
  exact ⟨p * q, (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp hq), by simp [hp', hq']⟩

omit [Fintype σ] in
/-- Powers of polynomials. -/
theorem IsPolyLE.pow {D : ℕ} {f : (σ → ℝ) → ℝ} (hf : IsPolyLE D f) :
    ∀ n : ℕ, IsPolyLE (n * D) fun x => f x ^ n
  | 0 => by simpa using IsPolyLE.const (σ := σ) 0 1
  | n + 1 => by simpa [pow_succ, Nat.add_mul] using (hf.pow n).mul hf

omit [Fintype σ] in
/-- Finite sums of polynomials. -/
theorem IsPolyLE.sum {ι : Type*} {D : ℕ} (s : Finset ι) {f : ι → (σ → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsPolyLE D (f i)) : IsPolyLE D fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsPolyLE.const (σ := σ) D 0
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Fintype σ] in
/-- Finite products of polynomials. -/
theorem IsPolyLE.prod {ι : Type*} {D : ℕ} (s : Finset ι) {f : ι → (σ → ℝ) → ℝ}
    (hf : ∀ i ∈ s, IsPolyLE D (f i)) : IsPolyLE (s.card * D) fun x => ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsPolyLE.const (σ := σ) 0 1
  | insert a s ha ih =>
    have h := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, add_comm] using h

/-- Affine functions are polynomials of degree `1`. -/
theorem IsPolyLE.affine (ℓ : (σ → ℝ) →ₗ[ℝ] ℝ) (r : ℝ) : IsPolyLE 1 fun x => ℓ x + r := by
  classical
  have h : IsPolyLE 1 fun x : σ → ℝ => ∑ i, ℓ (Pi.single i 1) * x i :=
    IsPolyLE.sum _ fun i _ => by
      simpa using (IsPolyLE.const (σ := σ) 0 (ℓ (Pi.single i 1))).mul (IsPolyLE.coord i)
  refine (IsPolyLE.add ?_ (IsPolyLE.const 1 r))
  convert h using 2 with x
  conv_lhs => rw [show x = ∑ i, x i • (Pi.single i (1 : ℝ) : σ → ℝ) from
    funext fun j => by simp [Pi.single_apply]]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

variable [DecidableEq σ]

/-- The coefficient space of the polynomial maps `(σ → ℝ) → (τ → ℝ)` of degree at most `D` in each
variable. -/
abbrev PolyCoeff (σ τ : Type*) (D : ℕ) : Type _ := (σ → Fin (D + 1)) → τ → ℝ

/-- The polynomial map with given coefficients. -/
noncomputable def polyMap {D : ℕ} (c : PolyCoeff σ τ D) (x : σ → ℝ) : τ → ℝ :=
  ∑ a, (∏ i, x i ^ (a i : ℕ)) • c a

/-- The polynomial map is smooth jointly in coefficients and variable. -/
theorem contDiff_polyMap {D : ℕ} {n : ℕ∞} :
    ContDiff ℝ n fun z : PolyCoeff σ τ D × (σ → ℝ) => polyMap z.1 z.2 := by
  unfold polyMap
  refine ContDiff.sum fun a _ => ?_
  have h1 : ContDiff ℝ n fun z : PolyCoeff σ τ D × (σ → ℝ) => ∏ i, z.2 i ^ (a i : ℕ) :=
    contDiff_prod fun i _ => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).pow _
  exact h1.smul ((contDiff_apply ℝ (τ → ℝ) a).comp contDiff_fst)

/-- Each polynomial map is smooth. -/
theorem contDiff_polyMap_apply {D : ℕ} {n : ℕ∞} (c : PolyCoeff σ τ D) :
    ContDiff ℝ n (polyMap c) := by
  have h := (contDiff_polyMap (σ := σ) (τ := τ) (D := D) (n := n)).comp
    ((contDiff_const (c := c)).prodMk contDiff_id)
  exact h

omit [Fintype τ] in
/-- The polynomial map is additive in its coefficients. -/
theorem polyMap_add {D : ℕ} (c c' : PolyCoeff σ τ D) (x : σ → ℝ) :
    polyMap (c + c') x = polyMap c x + polyMap c' x := by
  classical
  simp [polyMap, smul_add, Finset.sum_add_distrib]

omit [Fintype τ] in
/-- The polynomial map is homogeneous in its coefficients. -/
theorem polyMap_smul {D : ℕ} (r : ℝ) (c : PolyCoeff σ τ D) (x : σ → ℝ) :
    polyMap (r • c) x = r • polyMap c x := by
  classical
  simp [polyMap, smul_comm r, Finset.smul_sum]

omit [Fintype τ] in
/-- Polynomials of total degree at most `D` are polynomial maps with coefficients. -/
theorem exists_polyMap_eq {D : ℕ} {f : (σ → ℝ) → τ → ℝ}
    (hf : ∀ j, IsPolyLE D fun x => f x j) : ∃ c : PolyCoeff σ τ D, polyMap c = f := by
  classical
  choose p hp hp' using hf
  refine ⟨fun a j => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)) (p j),
    funext fun x => funext fun j => ?_⟩
  simp only [polyMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show f x j = (MvPolynomial.eval x) (p j) from (hp' j x).symm, MvPolynomial.eval_eq']
  let emb : (σ → Fin (D + 1)) → (σ →₀ ℕ) := fun a =>
    Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ)
  have hinj : Function.Injective emb := fun a b h => funext fun i => Fin.ext <| by
    simpa [emb] using DFunLike.congr_fun h i
  rw [Finset.sum_subset (s₁ := (p j).support) (s₂ := Finset.univ.image emb), Finset.sum_image
    hinj.injOn]
  · exact Finset.sum_congr rfl fun a _ => by simp [emb, mul_comm]
  · intro d hd
    refine Finset.mem_image.2 ⟨fun i => ⟨d i, Nat.lt_succ_of_le ?_⟩, Finset.mem_univ _, ?_⟩
    · exact ((MvPolynomial.monomial_le_degreeOf i hd).trans
        (MvPolynomial.degreeOf_le_totalDegree _ _)).trans (hp j)
    · ext i
      simp [emb]
  · intro d _ hd
    simp [MvPolynomial.notMem_support_iff.1 hd]

end Poly

/-! ### Interpolation -/

section Interpolation

variable {σ τ E : Type*} [Fintype σ] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- At an immersed point some polynomial map of degree `2` pulls back to a given jet of order
two. -/
theorem exists_quadratic_flat_sub {e : E → σ → ℝ} {w : E} (he : ContDiffAt ℝ 2 e w)
    (hinj : Function.Injective (fderiv ℝ e w)) {q : E → τ → ℝ} (hq : ContDiffAt ℝ 2 q w) :
    ∃ T : (σ → ℝ) → τ → ℝ, ContDiff ℝ 2 T ∧ (∀ j, IsPolyLE 2 fun x => T x j) ∧
      Flat (fun x => T (e x) - q x) w := by
  classical
  obtain ⟨r₀, hr₀⟩ := (fderiv ℝ e w).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let r : (σ → ℝ) →L[ℝ] E := LinearMap.toContinuousLinearMap r₀
  have hr : ∀ v, r (fderiv ℝ e w v) = v := fun v => LinearMap.congr_fun hr₀ v
  let A : (σ → ℝ) →L[ℝ] τ → ℝ := (fderiv ℝ q w).comp r
  let T₁ : (σ → ℝ) → τ → ℝ := fun x => q w + A (x - e w)
  have hT₁ : ContDiff ℝ 2 T₁ := contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  obtain ⟨e1, e2⟩ := eventually_differentiableAt he
  obtain ⟨q1, q2⟩ := eventually_differentiableAt hq
  let d : E → τ → ℝ := fun x => q x - T₁ (e x)
  have hd : ContDiffAt ℝ 2 d w := hq.sub (hT₁.contDiffAt.comp w he)
  have hT₁d : ∀ x, DifferentiableAt ℝ e x →
      HasFDerivAt (fun x => T₁ (e x)) (A.comp (fderiv ℝ e x)) x := fun x hx =>
    (((A.hasFDerivAt.comp (e x) ((hasFDerivAt_id (e x)).sub_const (e w))).const_add (q w)).congr_fderiv
      (by simp)).comp x hx.hasFDerivAt
  have hd0 : d w = 0 := by simp [d, T₁]
  have hd1 : fderiv ℝ d w = 0 := by
    rw [show fderiv ℝ d w = _ from
      (q1.self_of_nhds.hasFDerivAt.sub (hT₁d w e1.self_of_nhds)).fderiv]
    ext v
    simp [A, hr]
  let B : E →L[ℝ] E →L[ℝ] τ → ℝ := fderiv ℝ (fderiv ℝ d) w
  have hB : ∀ u v, B u v = B v u := fun u v => (hd.isSymmSndFDerivAt (by simp)) u v
  let v : (σ → ℝ) → E := fun x => r (x - e w)
  have hv : ContDiff ℝ 2 v := r.contDiff.comp (contDiff_id.sub contDiff_const)
  let T₂ : (σ → ℝ) → τ → ℝ := fun x => (2⁻¹ : ℝ) • B (v x) (v x)
  have hT₂ : ContDiff ℝ 2 T₂ :=
    (((B.contDiff.comp hv).clm_apply hv).const_smul (2⁻¹ : ℝ))
  refine ⟨fun x => T₁ x + T₂ x, hT₁.add hT₂, fun j => ?_, ?_⟩
  · refine IsPolyLE.add ?_ ?_
    · have : IsPolyLE 1 fun x : σ → ℝ =>
          ((LinearMap.proj j).comp A.toLinearMap) x + (q w j - A (e w) j) :=
        IsPolyLE.affine _ _
      refine (congrArg (IsPolyLE 2) (funext fun x => ?_)).mp (this.mono (by norm_num))
      simp [T₁]
      ring
    · let b := Module.finBasis ℝ E
      have hc : ∀ k, IsPolyLE 1 fun x : σ → ℝ => b.repr (v x) k := fun k => by
        have h := IsPolyLE.affine ((b.coord k).comp r.toLinearMap) (-(b.repr (r (e w)) k))
        refine (congrArg (IsPolyLE 1) (funext fun x => ?_)).mp h
        simp [v, sub_eq_add_neg]
      have : IsPolyLE 2 fun x : σ → ℝ => ∑ k, ∑ l,
          (2⁻¹ * B (b k) (b l) j) * (b.repr (v x) k * b.repr (v x) l) :=
        IsPolyLE.sum _ fun k _ => IsPolyLE.sum _ fun l _ => by
          simpa using (IsPolyLE.const (σ := σ) 0 (2⁻¹ * B (b k) (b l) j)).mul ((hc k).mul (hc l))
      refine (congrArg (IsPolyLE 2) (funext fun x => ?_)).mp this
      conv_rhs => rw [show T₂ x j = 2⁻¹ * B (v x) (v x) j from rfl, ← b.sum_repr (v x)]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        _root_.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        ring
  · let u : E → E := fun x => v (e x)
    have hu : ContDiffAt ℝ 2 u w := hv.contDiffAt.comp w he
    obtain ⟨u1, u2⟩ := eventually_differentiableAt hu
    have hu0 : u w = 0 := by simp [u, v]
    have hu1 : fderiv ℝ u w = ContinuousLinearMap.id ℝ E := by
      rw [show fderiv ℝ u w = _ from ((r.hasFDerivAt.comp (e w)
        ((hasFDerivAt_id (e w)).sub_const (e w))).comp w e1.self_of_nhds.hasFDerivAt).fderiv]
      ext a
      simp [hr]
    let K : E → τ → ℝ := fun x => (2⁻¹ : ℝ) • B (u x) (u x)
    have hK : fderiv ℝ K =ᶠ[𝓝 w] fun x => (B (u x)).comp (fderiv ℝ u x) := by
      filter_upwards [u1] with x hx
      rw [show fderiv ℝ K x = _ from (((B.hasFDerivAt.comp x hx.hasFDerivAt).clm_apply
        hx.hasFDerivAt).const_smul (2⁻¹ : ℝ)).fderiv]
      ext a : 1
      simp [hB (u x), ← two_smul ℝ]
    have hK2 : fderiv ℝ (fderiv ℝ K) w = B := by
      have hBu : HasFDerivAt (fun x => B (u x)) (B.comp (fderiv ℝ u w)) w :=
        B.hasFDerivAt.comp w u1.self_of_nhds.hasFDerivAt
      rw [hK.fderiv_eq, fderiv_clm_comp hBu.differentiableAt u2, hBu.fderiv]
      ext a b : 2
      simp [hu0, hu1]
    have hKc : ContDiffAt ℝ 2 K w :=
      ((B.contDiff.contDiffAt.comp w hu).clm_apply hu).const_smul (2⁻¹ : ℝ)
    obtain ⟨K1, K2⟩ := eventually_differentiableAt hKc
    obtain ⟨d1, d2⟩ := eventually_differentiableAt hd
    have hKd : fderiv ℝ (fun x => K x - d x) =ᶠ[𝓝 w] fun x => fderiv ℝ K x - fderiv ℝ d x := by
      filter_upwards [K1, d1] with x h1 h2 using fderiv_fun_sub h1 h2
    have : Flat (fun x => K x - d x) w := by
      refine ⟨hKc.sub hd, by simp [K, hu0, hd0], ?_, ?_⟩
      · rw [hKd.eq_of_nhds, hK.eq_of_nhds, hd1]
        simp [hu0]
      · rw [hKd.fderiv_eq, fderiv_fun_sub K2 d2, hK2]
        exact sub_self B
    refine (congrArg (fun f => Flat f w) (funext fun x => ?_)).mp this
    simp only [K, d, u, T₂]
    abel

variable {ι : Type*} [Fintype ι] [DecidableEq σ]

/-- **Jet interpolation.**  At finitely many immersed points with distinct images in `σ → ℝ`, one
polynomial map pulls back to any prescribed jets of order two. -/
theorem exists_polyMap_flat_sub {D : ℕ} (hD : 9 * Fintype.card ι + 2 ≤ D)
    (e : ι → E → σ → ℝ) (w : ι → E) (he : ∀ i, ContDiffAt ℝ 2 (e i) (w i))
    (hinj : ∀ i, Function.Injective (fderiv ℝ (e i) (w i)))
    (hne : Function.Injective fun i => e i (w i))
    (q : ι → E → τ → ℝ) (hq : ∀ i, ContDiffAt ℝ 2 (q i) (w i)) :
    ∃ c : PolyCoeff σ τ D, ∀ i, Flat (fun x => polyMap c (e i x) - q i x) (w i) := by
  classical
  choose T hTc hTp hTf using fun i => exists_quadratic_flat_sub (he i) (hinj i) (hq i)
  set z := fun i => e i (w i) with hz
  have hℓ : ∀ i j, ∃ ℓ : (σ → ℝ) → ℝ, ContDiff ℝ 2 ℓ ∧ IsPolyLE 1 ℓ ∧
      (j ≠ i → ℓ (z j) = 0 ∧ ℓ (z i) = 1) := by
    intro i j
    rcases eq_or_ne j i with h | h
    · exact ⟨fun _ => 0, contDiff_const, IsPolyLE.const 1 0, fun h' => absurd h h'⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.1 (hne.ne h)
      have hk' : z i k - z j k ≠ 0 := sub_ne_zero.2 (Ne.symm hk)
      refine ⟨fun x => (z i k - z j k)⁻¹ * (x k - z j k), ?_, ?_, fun _ => ⟨by simp, ?_⟩⟩
      · exact contDiff_const.mul ((contDiff_apply ℝ ℝ k).sub contDiff_const)
      · simpa using (IsPolyLE.const (σ := σ) 0 (z i k - z j k)⁻¹).mul
          ((IsPolyLE.coord k).sub (IsPolyLE.const 1 (z j k)))
      · exact inv_mul_cancel₀ hk'
  choose ℓ hℓc hℓp hℓv using hℓ
  let M : ι → (σ → ℝ) → ℝ := fun i x => ∏ j ∈ Finset.univ.erase i, ℓ i j x ^ 3
  have hMc : ∀ i, ContDiff ℝ 2 (M i) := fun i => contDiff_prod fun j _ => (hℓc i j).pow 3
  let L : ι → (σ → ℝ) → ℝ := fun i x => 1 - (1 - M i x) ^ 3
  have hLc : ∀ i, ContDiff ℝ 2 (L i) := fun i =>
    contDiff_const.sub ((contDiff_const.sub (hMc i)).pow 3)
  have hLp : ∀ i, IsPolyLE (9 * Fintype.card ι) (L i) := by
    intro i
    have hM : IsPolyLE (3 * Fintype.card ι) (M i) :=
      (IsPolyLE.prod _ fun j _ => (hℓp i j).pow 3).mono <| by
        have := Finset.card_le_univ (Finset.univ.erase i)
        omega
    exact (IsPolyLE.const _ 1).sub
      ((((IsPolyLE.const _ 1).sub hM).pow 3).mono (by omega))
  have hMi : ∀ i, M i (z i) = 1 := fun i => Finset.prod_eq_one fun j hj => by
    rw [(hℓv i j (Finset.ne_of_mem_erase hj)).2, one_pow]
  have hLi : ∀ i, Flat (fun x => L i x - 1) (z i) := by
    intro i
    have h := (Flat.cube (f := fun x => M i x - 1) ((hMc i).sub contDiff_const).contDiffAt
      (sub_eq_zero.2 (hMi i)))
    refine (congrArg (fun f => Flat f (z i)) (funext fun x => ?_)).mp h
    simp only [L]
    ring
  have hLj : ∀ i j, j ≠ i → Flat (L i) (z j) := by
    intro i j hji
    have h0 := Flat.cube (hℓc i j).contDiffAt (hℓv i j hji).1
    have hrest : ContDiffAt ℝ 2
        (fun x => (∏ k ∈ (Finset.univ.erase i).erase j, ℓ i k x ^ 3) *
          (1 + (1 - M i x) + (1 - M i x) ^ 2)) (z j) :=
      ((contDiff_prod fun k _ => (hℓc i k).pow 3).mul ((contDiff_const.add
        (contDiff_const.sub (hMc i))).add ((contDiff_const.sub (hMc i)).pow 2))).contDiffAt
    have h := Flat.bilinear (ContinuousLinearMap.mul ℝ ℝ) h0 hrest
    refine (congrArg (fun f => Flat f (z j)) (funext fun x => ?_)).mp h
    have hmem : j ∈ Finset.univ.erase i := by simp [hji]
    simp only [ContinuousLinearMap.mul_apply', L, M,
      ← Finset.mul_prod_erase _ (fun k => ℓ i k x ^ 3) hmem]
    ring
  obtain ⟨c, hc⟩ := exists_polyMap_eq (D := D) (f := fun x => ∑ i, L i x • T i x) (fun k => by
    refine (congrArg (IsPolyLE D) (funext fun x => ?_)).mp
      ((IsPolyLE.sum Finset.univ fun i _ => ((hLp i).mul (hTp i k))).mono hD)
    simp)
  refine ⟨c, fun j => ?_⟩
  have hS : Flat (fun x => (∑ i, L i x • T i x) - T j x) (z j) := by
    have h1 := Flat.bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (hLi j) (hTc j).contDiffAt
    have h2 := Flat.sum (Finset.univ.erase j) fun i hi => Flat.bilinear
      (ContinuousLinearMap.lsmul ℝ ℝ) (hLj i j (Finset.ne_of_mem_erase hi).symm)
      (hTc i).contDiffAt
    refine (congrArg (fun f => Flat f (z j)) (funext fun x => ?_)).mp (h1.add h2)
    simp only [ContinuousLinearMap.lsmul_apply, sub_smul, one_smul]
    rw [← Finset.add_sum_erase Finset.univ (fun i => L i x • T i x) (Finset.mem_univ j)]
    abel
  refine (congrArg (fun f => Flat f (w j)) (funext fun x => ?_)).mp
    ((Flat.comp (e := e j) hS (he j)).add (hTf j))
  simp only [hc]
  abel

end Interpolation

end GenericProjection
