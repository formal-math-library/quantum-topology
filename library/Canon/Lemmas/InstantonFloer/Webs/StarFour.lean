/-
The star of 2-forms in 4-dimensional charts: an involution, and the Hodge star of a manifold.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.Manifold.HodgeStarFour
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SelfDual

/-!
# The star of 2-forms in 4-dimensional charts

The star `InstantonWeb.starFour` is written with the Gram matrix `G` of a chart and the sign of an
arrangement of the four coordinates.  For every positive definite `G` it is an involution on
alternating families, so the self-dual part is self-dual.  In a chart of an oriented Riemannian
manifold which keeps the orientation it is the Hodge star of the manifold.

## Main results

* `InstantonWeb.starFour_starFour`: the star is an involution.
* `InstantonWeb.starFour_selfDualPart`: the self-dual part is self-dual.
* `InstantonWeb.hodgeStar_apply_basis`: the Hodge star of an oriented Riemannian four-manifold in
  any positively oriented basis of a tangent space.
* `InstantonWeb.selfDualPart_eq_manifold`: the self-dual part in components is
  `Manifold.selfDualPart`.
-/

open scoped Matrix Manifold ContDiff Bundle
open Module InstantonWeb.CylinderModel

noncomputable section

namespace InstantonWeb

/-! ### Arrangements and determinants -/

/-- A determinant as a sum over the arrangements of the columns. -/
theorem det_eq_sum_arrangement (P : Matrix (Fin 4) (Fin 4) ℝ) :
    P.det = ∑ κ, ∑ l, ∑ r, ∑ σ,
      P 0 κ * P 1 l * P 2 r * P 3 σ * (arrangementSign κ l r σ : ℝ) := by
  have h := (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).toMultilinearMap.map_sum
    fun i k => P i k • (Pi.single k 1 : Fin 4 → ℝ)
  have e : (fun i => ∑ k, P i k • (Pi.single k 1 : Fin 4 → ℝ)) = P := by
    ext i k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e] at h
  refine h.trans ?_
  simp only [MultilinearMap.map_smul_univ]
  simp only [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type,
    Finset.univ_unique, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← det_arrangement, Fin.prod_univ_four, smul_eq_mul]
  refine congrArg₂ (· * ·) rfl (congrArg Matrix.det (Matrix.ext fun a c => ?_))
  fin_cases a <;> exact (Pi.single_apply _ _ _).trans (if_congr eq_comm rfl rfl)

/-- Four rows of a matrix against the signs of the arrangements. -/
theorem sum_mul_arrangement (P : Matrix (Fin 4) (Fin 4) ℝ) (p q s t : Fin 4) :
    ∑ κ, ∑ l, ∑ r, ∑ σ, P p κ * P q l * P s r * P t σ * (arrangementSign κ l r σ : ℝ) =
      arrangementSign p q s t * P.det := by
  have e : (Matrix.of fun a c : Fin 4 => if ![p, q, s, t] a = c then (1 : ℝ) else 0) * P =
      P.submatrix ![p, q, s, t] id := by
    ext a c
    rw [Matrix.mul_apply, Finset.sum_eq_single (![p, q, s, t] a)]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  rw [← det_arrangement, ← Matrix.det_mul, e, det_eq_sum_arrangement]
  rfl

/-- The contraction of two signs over two coordinates. -/
theorem sum_arrangement_mul (μ ν p q : Fin 4) :
    ∑ a, ∑ c, arrangementSign μ ν a c * arrangementSign a c p q =
      2 * ((if μ = p ∧ ν = q then 1 else 0) - if μ = q ∧ ν = p then 1 else 0) := by
  revert μ ν p q
  decide +kernel

/-- Two sums before four. -/
theorem sum_four_comm_two {V : Type*} [AddCommMonoid V]
    (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    ∑ κ, ∑ l, ∑ r, ∑ σ, ∑ a, ∑ c, F κ l r σ a c =
      ∑ a, ∑ c, ∑ κ, ∑ l, ∑ r, ∑ σ, F κ l r σ a c := by
  have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (k : Fin 4 × Fin 4 × Fin 4 × Fin 4) (m : Fin 4 × Fin 4) =>
      F k.1 k.2.1 k.2.2.1 k.2.2.2 m.1 m.2)
  simpa only [Fintype.sum_prod_type] using h

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The signs against two rows of a matrix and a family carried by two of its columns. -/
theorem sum_arrangement_smul (P : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4)
    (b : Fin 4 → Fin 4 → V) :
    ∑ κ, ∑ l, ∑ r, ∑ σ, (P p κ * P q l * (arrangementSign κ l r σ : ℝ)) •
        ∑ a, ∑ c, (P a r * P c σ) • b a c =
      P.det • ∑ a, ∑ c, (arrangementSign p q a c : ℝ) • b a c := by
  simp only [Finset.smul_sum, smul_smul]
  rw [sum_four_comm_two]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [← Finset.sum_smul]
  rw [mul_comm P.det, ← sum_mul_arrangement]
  congr 1
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- Two signs against an alternating family. -/
theorem sum_arrangement_sum_arrangement {b : Fin 4 → Fin 4 → V} (hb : ∀ μ ν, b ν μ = -b μ ν)
    (μ ν : Fin 4) :
    ∑ a, ∑ c, (arrangementSign μ ν a c : ℝ) • ∑ p, ∑ q, (arrangementSign a c p q : ℝ) • b p q =
      (4 : ℝ) • b μ ν := by
  have h : ∀ p q, ∑ a, ∑ c, (arrangementSign μ ν a c : ℝ) * (arrangementSign a c p q : ℝ) =
      2 * ((if μ = p ∧ ν = q then 1 else 0) - if μ = q ∧ ν = p then 1 else 0) := fun p q => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (sum_arrangement_mul μ ν p q)
  have h' := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (k m : Fin 4 × Fin 4) => ((arrangementSign μ ν k.1 k.2 : ℝ) *
      (arrangementSign k.1 k.2 m.1 m.2 : ℝ)) • b m.1 m.2)
  simp only [Fintype.sum_prod_type] at h'
  simp only [Finset.smul_sum, smul_smul]
  rw [h']
  simp only [← Finset.sum_smul, h, mul_sub, sub_smul, Finset.sum_sub_distrib, ite_and]
  simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [hb μ ν]
  module

/-- The signs against two rows of `G = P * Pᵀ` and a family carried by two rows of `P`. -/
theorem sum_arrangement_smul_mul {G P : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ μ κ, G μ κ = ∑ d, P μ d * P κ d) (μ ν : Fin 4) (b : Fin 4 → Fin 4 → V) :
    ∑ κ, ∑ l, ∑ r, ∑ σ, (G μ κ * G ν l * (arrangementSign κ l r σ : ℝ)) •
        ∑ a, ∑ c, (P r a * P σ c) • b a c =
      P.det • ∑ d, ∑ f, (P μ d * P ν f) • ∑ a, ∑ c, (arrangementSign d f a c : ℝ) • b a c := by
  have h : ∀ d f, P.det • ∑ a, ∑ c, (arrangementSign d f a c : ℝ) • b a c =
      ∑ κ, ∑ l, ∑ r, ∑ σ, (P κ d * P l f * (arrangementSign κ l r σ : ℝ)) •
        ∑ a, ∑ c, (P r a * P σ c) • b a c := fun d f => by
    simpa only [Matrix.transpose_apply, Matrix.det_transpose] using
      (sum_arrangement_smul Pᵀ d f b).symm
  obtain ⟨S, hS⟩ : ∃ S : Fin 4 → Fin 4 → V, ∀ r σ, ∑ a, ∑ c, (P r a * P σ c) • b a c = S r σ :=
    ⟨_, fun _ _ => rfl⟩
  simp only [hS] at h ⊢
  calc ∑ κ, ∑ l, ∑ r, ∑ σ, (G μ κ * G ν l * (arrangementSign κ l r σ : ℝ)) • S r σ
      = ∑ κ, ∑ l, ∑ r, ∑ σ, ∑ d, ∑ f, (P μ d * P ν f) •
          (P κ d * P l f * (arrangementSign κ l r σ : ℝ)) • S r σ := by
        refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => ?_
        rw [hG, hG, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [smul_smul]
        congr 1
        ring
    _ = ∑ d, ∑ f, (P μ d * P ν f) • ∑ κ, ∑ l, ∑ r, ∑ σ,
          (P κ d * P l f * (arrangementSign κ l r σ : ℝ)) • S r σ := by
        rw [sum_four_comm_two]
        simp only [Finset.smul_sum]
    _ = _ := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun f _ => by rw [← h, smul_comm]

/-- The star of a positive definite matrix is an involution on alternating families. -/
theorem star_star_four {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.PosDef) {b : Fin 4 → Fin 4 → V}
    (hb : ∀ μ ν, b ν μ = -b μ ν) (μ ν : Fin 4) :
    (2 * Real.sqrt G.det)⁻¹ • ∑ κ, ∑ l, ∑ r, ∑ σ,
      (G μ κ * G ν l * (arrangementSign κ l r σ : ℝ)) •
        ((2 * Real.sqrt G.det)⁻¹ • ∑ a, ∑ c, ∑ p, ∑ q,
          (G r a * G σ c * (arrangementSign a c p q : ℝ)) • b p q) = b μ ν := by
  have hd : 0 < G.det := hG.det_pos
  have hs : ∀ a b, G a b = G b a := fun a b => by
    simpa using congrFun (congrFun hG.isHermitian b) a
  have h : ∀ r σ, (2 * Real.sqrt G.det)⁻¹ • ∑ a, ∑ c, ∑ p, ∑ q,
      (G r a * G σ c * (arrangementSign a c p q : ℝ)) • b p q = ∑ a, ∑ c, (G a r * G c σ) •
      ((2 * Real.sqrt G.det)⁻¹ • ∑ p, ∑ q, (arrangementSign a c p q : ℝ) • b p q) := by
    intro r σ
    simp only [Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [hs r κ, hs σ l]
    congr 1
    ring
  simp only [h]
  rw [sum_arrangement_smul]
  have e : ∀ a c, (arrangementSign μ ν a c : ℝ) • ((2 * Real.sqrt G.det)⁻¹ •
      ∑ p, ∑ q, (arrangementSign a c p q : ℝ) • b p q) = (2 * Real.sqrt G.det)⁻¹ •
      ((arrangementSign μ ν a c : ℝ) • ∑ p, ∑ q, (arrangementSign a c p q : ℝ) • b p q) :=
    fun a c => smul_comm _ _ _
  simp only [e, ← Finset.smul_sum (r := (2 * Real.sqrt G.det)⁻¹)]
  rw [sum_arrangement_sum_arrangement hb, smul_smul, smul_smul, smul_smul]
  refine (congrArg (· • b μ ν) ?_).trans (one_smul ℝ _)
  have h0 : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  field_simp
  rw [Real.sq_sqrt hd.le]
  ring

/-- Four sums with coefficients of half a sum. -/
theorem smul_sum_half_add (c : ℝ) (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (b b' : Fin 4 → Fin 4 → V) :
    c • ∑ κ, ∑ l, ∑ r, ∑ σ, F κ l r σ • ((2 : ℝ)⁻¹ • (b r σ + b' r σ)) =
      (2 : ℝ)⁻¹ • (c • ∑ κ, ∑ l, ∑ r, ∑ σ, F κ l r σ • b r σ +
        c • ∑ κ, ∑ l, ∑ r, ∑ σ, F κ l r σ • b' r σ) := by
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => ?_
  module

/-! ### The star of a bifold -/

section Bifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}

/-- The star of 2-forms in 4-dimensional charts is an involution. -/
theorem starFour_starFour (g : BifoldMetric A) {β : FrameTwoForm A} {i : A.Index} {x : Coord 4}
    (hx : x ∈ A.domain i) (hβ : ∀ μ ν, β i x ν μ = -β i x μ ν) (μ ν : Fin 4) :
    starFour g (starFour g β) i x μ ν = β i x μ ν := by
  have h := star_star_four (V := End3) (b := β i x) (g.posDef_gram i x hx) hβ μ ν
  simp only [starFour, det_arrangement]
  convert h

/-- The self-dual part is self-dual. -/
theorem starFour_selfDualPart (g : BifoldMetric A) {β : FrameTwoForm A} {i : A.Index}
    {x : Coord 4} (hx : x ∈ A.domain i) (hβ : ∀ μ ν, β i x ν μ = -β i x μ ν) (μ ν : Fin 4) :
    starFour g (selfDualPart g β) i x μ ν = selfDualPart g β i x μ ν := by
  have h : ∀ b b' : FrameTwoForm A,
      starFour g (fun i x μ ν => (2 : ℝ)⁻¹ • (b i x μ ν + b' i x μ ν)) i x μ ν =
        (2 : ℝ)⁻¹ • (starFour g b i x μ ν + starFour g b' i x μ ν) := fun b b' => by
    have h := smul_sum_half_add (V := End3) (2 * Real.sqrt (g.gram i x).det)⁻¹
      (fun κ l r σ => g.gram i x μ κ * g.gram i x ν l * (arrangementSign κ l r σ : ℝ))
      (b i x) (b' i x)
    simp only [starFour, det_arrangement]
    convert h
  refine (h β (starFour g β)).trans ?_
  rw [starFour_starFour g hx hβ, selfDualPart, add_comm]

end Bifold

/-! ### The Hodge star of a manifold -/

section Manifold

/-- A two-form at two combinations of vectors. -/
theorem twoForm_apply_sum {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : W [⋀^Fin 2]→L[ℝ] V)
    {ι : Type*} [Fintype ι] (B : ι → W) (p q : ι → ℝ) :
    a ![∑ c, p c • B c, ∑ c, q c • B c] = ∑ c, ∑ d, (p c * q d) • a ![B c, B d] := by
  classical
  have h := a.toMultilinearMap.map_sum (fun (t : Fin 2) c => ![p, q] t c • B c)
  rw [← (finTwoArrowEquiv ι).symm.sum_comp, Fintype.sum_prod_type] at h
  refine (congrArg a (funext fun t => by fin_cases t <;> rfl)).trans (h.trans ?_)
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  refine (a.toMultilinearMap.map_smul_univ _ _).trans ?_
  rw [Fin.prod_univ_two]
  exact congrArg _ (congrArg a (funext fun t => by fin_cases t <;> rfl))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M) (h4 : finrank ℝ E = 4) {x : M}

/-- The Hodge star of a two-form in a positively oriented orthonormal basis. -/
theorem hodgeStar_apply_orthonormal (B : Basis (Fin 4) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (ho : (B.reindex (finCongr h4.symm)).orientation = o.toFun x)
    (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) (d f : Fin 4) :
    Manifold.hodgeStar g o 2 a x ![B d, B f] =
      (2 : ℝ)⁻¹ • ∑ r, ∑ σ, (arrangementSign d f r σ : ℝ) • a x ![B r, B σ] := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ :=
    Manifold.hodgeStar_two_form_four_values g o h4 B hB ho a
  have hs : ∀ r σ, a x ![B σ, B r] = -a x ![B r, B σ] := fun r σ => (a x).apply_pair_swap _ _
  have hs' : ∀ r σ, Manifold.hodgeStar g o 2 a x ![B σ, B r] =
      -Manifold.hodgeStar g o 2 a x ![B r, B σ] :=
    fun r σ => (Manifold.hodgeStar g o (k := 2) 2 a x).apply_pair_swap _ _
  have hz : ∀ r, Manifold.hodgeStar g o 2 a x ![B r, B r] = 0 := fun r =>
    (Manifold.hodgeStar g o (k := 2) 2 a x).map_eq_zero_of_eq ![B r, B r] (i := 0) (j := 1) rfl
      (by decide)
  fin_cases d <;> fin_cases f <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hz, a1, a2, a3, a4, a5, a6, hs' 2 3,
      hs' 0 1, hs' 3 1, hs' 0 2, hs' 1 2, hs' 0 3] <;>
    norm_num [arrangementSign, Fin.sum_univ_four, hs 2 3, hs 0 1, hs 1 3, hs 0 2, hs 1 2,
      hs 0 3] <;>
    module

/-- The Hodge star of a two-form in any positively oriented basis with the Gram matrix `G`. -/
theorem hodgeStar_apply_basis (e : Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : (e.reindex (finCongr h4.symm)).orientation = o.toFun x)
    (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) {G : Matrix (Fin 4) (Fin 4) ℝ}
    (hG : ∀ μ ν, G μ ν = g.inner x (e μ) (e ν)) (μ ν : Fin 4) :
    Manifold.hodgeStar g o 2 a x ![e μ, e ν] =
      (2 * Real.sqrt G.det)⁻¹ • ∑ κ, ∑ l, ∑ r, ∑ σ,
        (G μ κ * G ν l * (arrangementSign κ l r σ : ℝ)) • a x ![e r, e σ] := by
  obtain ⟨B, hB, hBo⟩ := Manifold.exists_orthonormal_oriented_basis_four g o h4 x
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin 4) (Fin 4) ℝ, P = (B.toMatrix e)ᵀ := ⟨_, rfl⟩
  have he : ∀ μ, e μ = ∑ d, P μ d • B d := fun μ => by
    rw [hP]
    exact (B.sum_repr (e μ)).symm
  have hGP : ∀ μ κ, G μ κ = ∑ d, P μ d * P κ d := fun μ κ => by
    rw [hG, he μ, he κ]
    simp [map_sum, hB, mul_comm]
  have hpos : 0 < P.det := by
    have h := (Basis.orientation_eq_iff_det_pos _ _).1 (hBo.trans ho.symm)
    rwa [Basis.det_reindex, show ⇑(e.reindex (finCongr h4.symm)) ∘ ⇑(finCongr h4.symm) = e from
      funext fun k => by simp, Basis.det_apply, ← Matrix.det_transpose, ← hP] at h
  have hdet : G.det = P.det ^ 2 := by
    have : G = P * Pᵀ := by
      ext μ κ
      rw [hGP, Matrix.mul_apply]
      rfl
    rw [this, Matrix.det_mul, Matrix.det_transpose, sq]
  have h1 : ∀ r σ, a x ![e r, e σ] = ∑ c, ∑ d, (P r c * P σ d) • a x ![B c, B d] := fun r σ => by
    rw [he, he, twoForm_apply_sum]
  rw [he μ, he ν, twoForm_apply_sum]
  simp only [h1, hodgeStar_apply_orthonormal g o h4 B hB hBo]
  rw [sum_arrangement_smul_mul hGP, hdet, Real.sqrt_sq hpos.le, smul_smul,
    show (2 * P.det)⁻¹ * P.det = 2⁻¹ by field_simp]
  simp only [Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun σ _ => by congr 1; ring

/-- The basis that a linear isomorphism carries from the standard one, with its orientation. -/
theorem orientation_basisFun_map {W : Type*} [AddCommGroup W] [Module ℝ W] {m : ℕ}
    (L : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] W) (h : 4 = m)
    (h' : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = m) :
    (((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L).reindex (finCongr h)).orientation =
      Orientation.reindex ℝ W (finCongr h')
        (Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) L
          (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation)) := by
  rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  exact Basis.eq_of_apply_eq fun k => by simp

/-- In a chart that keeps the orientation, with the Gram matrix of a Riemannian metric of the
manifold, the self-dual part of a two-form in components is that of the manifold. -/
theorem selfDualPart_eq_manifold {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
    (g : BifoldMetric A)
    (G : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod I) ∞ (ℝ × E)
      (fun p : ℝ × M => TangentSpace (𝓘(ℝ, ℝ).prod I) p))
    (o : Manifold.Orientation (𝓘(ℝ, ℝ).prod I) (ℝ × M)) {i : A.Index} {x : Coord 4}
    (ho : (Manifold.Orientation.euclidean 4).PreservesAt o (A.chart i) x)
    {e : Fin 4 → TangentSpace (𝓘(ℝ, ℝ).prod I) (A.chart i x)}
    (he : ∀ μ, e μ = mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod I) (A.chart i) x (EuclideanSpace.single μ 1))
    (hg : ∀ μ ν, g.gram i x μ ν = G.inner (A.chart i x) (e μ) (e ν))
    (a : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p [⋀^Fin 2]→L[ℝ] End3)
    {β : FrameTwoForm A} (hβ : ∀ μ ν, β i x μ ν = a (A.chart i x) ![e μ, e ν]) (μ ν : Fin 4) :
    selfDualPart g β i x μ ν = Manifold.selfDualPart G o a (A.chart i x) ![e μ, e ν] := by
  obtain ⟨L, hL, hLo⟩ := ho
  have h4 : finrank ℝ (ℝ × E) = 4 := L.finrank_eq.symm.trans (finrank_euclideanSpace_fin (n := 4))
  let L' : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] TangentSpace (𝓘(ℝ, ℝ).prod I) (A.chart i x) := L
  let b : Basis (Fin 4) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod I) (A.chart i x)) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map L'
  have hb : ∀ μ, b μ = e μ := fun μ => by
    refine (?_ : b μ = L' (EuclideanSpace.single μ 1)).trans ((hL _).trans (he μ).symm)
    simp [b]
  have hbo : (b.reindex (finCongr h4.symm)).orientation = o.toFun (A.chart i x) :=
    (orientation_basisFun_map L' h4.symm L.finrank_eq).trans hLo
  have h := hodgeStar_apply_basis G o h4 b hbo a (G := g.gram i x)
    (fun μ ν => by rw [hb, hb, hg]) μ ν
  simp only [hb, ← hβ] at h
  have h' : starFour g β i x μ ν = Manifold.hodgeStar G o 2 a (A.chart i x) ![e μ, e ν] := by
    simp only [starFour, det_arrangement]
    convert h.symm
  rw [selfDualPart, h', hβ]
  rfl

end Manifold

end InstantonWeb
