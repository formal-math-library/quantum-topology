/-
The orientation of the moduli space over a family of cobordisms, fibre first, and the signs of its
isolated points.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.BasisChange
import Canon.Lemmas.InstantonFloer.SobolevSections.Classes

/-!
# Signs over a family of cobordisms and the orientation fibre first

The moduli space `M` over the space `G = ℝ^I` of translation vectors is oriented fibre first, and
its quotient `M̆` by the simultaneous translations by `M = ℝ × M̆`, with `ℝ` first.  At an isolated
point of `M̆` the operator `D_A` is injective, and `M` is a line of translations.  The fibre of `M`
over `G` is the kernel of `D_A` minus its cokernel.  So fibre first means that `coker D_A × T M` is
`ker D_A × T G` as an oriented space, where `ker D_A = 0`.

## Main definitions

* `SingularInstanton.TranslationFamily.basisSign`: the orientation of `ℝ^I`.
* `SingularInstanton.TranslationFamily.dualBorder`: the orientation of `D_A` by a basis of its
  cokernel.
* `SingularInstanton.TranslationFamily.HasDualSign`: its sign for orientations of the limits.
* `SingularInstanton.TranslationFamily.HasTangentSign`: the orientation of `M` fibre first.

## Main results

* `SingularInstanton.TranslationFamily.dualBorder_append`: the sign of products of families.
* `SingularInstanton.TranslationFamily.hasSign_iff_hasTangentSign`: **the sign of an isolated
  point** is its sign in `M̆`, oriented by `M = ℝ × M̆`.
* `SingularInstanton.TranslationFamily.hasTangentSign_one_iff`: this is `(-1)^(dim G - 1)` times its
  sign in `M̆` as a moduli space over `Ğ`.
-/

open scoped Quaternion
open MeasureTheory Filter Set

noncomputable section

namespace SingularInstanton

/-- The sign of the order backwards. -/
theorem sign_revPerm (d : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤ) = (-1) ^ (d * (d - 1) / 2) := by
  have h : Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) = (-1) ^ ∑ r : Fin d, (r : ℕ) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_eq_pow_card (b := -1) fun i hi => if_neg ?_, Fin.card_Iio]
    simpa [Fin.rev_lt_rev] using (Finset.mem_Iio.1 hi).le
  rw [h, Fin.sum_univ_eq_sum_range (fun r => r), Finset.sum_range_id]
  push_cast
  rfl

/-! ### The unknowns of a framing -/

/-- An unknown of a framing that does not enter the equations enters the operator. -/
theorem Border.IsFraming.ψ_ne_zero {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {b : Border U T} {D : U → T} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (h : b.IsFraming D U0 T0 Q0) (hD : D 0 = 0) {j : Fin b.m}
    (hM : ∀ i, b.M i j = 0) : b.ψ j ≠ 0 := by
  intro hψ
  have hQ : b.Q 0 = 0 := by simpa using h.2.2.2.1 0 0 U0.zero_mem
  have e := (h.2.2.2.2 0 T0.zero_mem 0).unique (y₁ := (0, 0)) (y₂ := (0, Pi.single j 1))
    ⟨U0.zero_mem, by simp [Border.extend, hD, hQ]⟩ ⟨U0.zero_mem, by
      refine Prod.ext ?_ ?_
      · simp [Border.extend, hD, Pi.single_apply, hψ]
      · funext i
        simp [Border.extend, hQ, hM]⟩
  simpa using congrFun (congrArg Prod.snd e) j

/-- The unknowns at the start of a framing that is transported with a sign are measurable
sections. -/
theorem SobolevData.IsTransportSign.aestronglyMeasurable {X : SobolevData}
    {D : ℝ → ℝ → PairPath → PairPath} {b : Border PairPath PairPath} (hb : b.n = 0)
    {k f : ℝ → Border PairPath PairPath} {s : ℤ} (hs : s ≠ 0)
    (h : X.IsTransportSign D (fun T => b.append (k T)) f s) (j : Fin b.m) :
    AEStronglyMeasurable (valueAt (b.ψ j)) cylinderMeasure := by
  by_contra hm
  obtain ⟨ε, T, hT⟩ := Eventually.exists h
  obtain ⟨hl, N, r, g, -, -, -, -, -, rfl⟩ := hT T le_rfl
  obtain ⟨⟨E, hE, hD⟩, F, hF⟩ := hl 0 ⟨le_rfl, zero_le_one⟩
  rw [← hE, ← hF] at hs
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain rfl : n = 0 := hb
  change Fin m at j
  beta_reduce at hs
  generalize k T = c at hs
  obtain ⟨μ, ν, φ, R, L⟩ := c
  have hf := (of_not_not fun h => hs (by
    rw [relSign, if_neg fun h' => h h'.1, zero_mul, zero_mul]) : Border.IsFraming _ _ _ _ _)
  refine hf.ψ_ne_zero (j := j.castAdd μ) (by simpa using hD.map_zero) (fun i => ?_) ?_
  · refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    simp only [classBorder, Border.append, Border.M, Matrix.of_apply, Fin.addCases_right,
      Fin.addCases_left, Pi.zero_apply]
  · change toClass (Fin.append ψ φ _) = 0
    rw [Fin.append_left]
    exact dif_neg hm

/-- Borders without equations are equal if they have the same unknowns. -/
theorem Border.ext_of_n_eq_zero {U T : Type*} {b b' : Border U T} (hb : b.n = 0) (hb' : b'.n = 0)
    (hm : b.m = b'.m) (h : ∀ j, b.ψ j = b'.ψ (Fin.cast hm j)) : b = b' := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  obtain rfl : n = 0 := hb
  obtain rfl : n' = 0 := hb'
  obtain rfl : m = m' := hm
  obtain rfl : ψ = ψ' := funext h
  rw [Subsingleton.elim Q' Q, Subsingleton.elim M' M]

/-- The class of a linear combination of measurable paths. -/
theorem toClass_sum_smul {ι : Type*} (s : Finset ι) {p : ι → ℝ} {ψ : ι → PairPath}
    (h : ∀ j, AEStronglyMeasurable (valueAt (ψ j)) cylinderMeasure) :
    AEStronglyMeasurable (valueAt (∑ j ∈ s, p j • ψ j)) cylinderMeasure ∧
      toClass (∑ j ∈ s, p j • ψ j) = ∑ j ∈ s, p j • toClass (ψ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨aestronglyMeasurable_zero, toClass_zero⟩
  | insert j s hj ih =>
    have h1 : AEStronglyMeasurable (valueAt (p j • ψ j)) cylinderMeasure := (h j).const_smul (p j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, toClass_add h1 ih.1, toClass_smul (h j), ih.2]
    exact ⟨h1.add ih.1, rfl⟩

namespace TranslationFamily

variable {N : ℕ} (I : Finset (Fin N)) (hI : I.Nonempty) (W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ])
  (G : (Fin N → ℝ) → Gram4) (P : (Fin N → ℝ) → ℝ → Form → Form) (A₀ : (Fin N → ℝ) → PairPath)
  (χ : Fin N → ℍ[ℝ] → ℝ) {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}

/-! ### Orientations at an isolated point -/

variable {I} in
/-- The sign of the vectors `w` for the orientation of `ℝ^I` with the coordinates in increasing
order: `1` for a positive basis, `-1` for a negative one, and `0` if they are no basis. -/
def basisSign {d : ℕ} (h : I.card = d) (w : Fin d → Fin N → ℝ) : ℤ :=
  SignType.sign (Matrix.of fun i j => w i (I.orderEmbOfFin h j)).det

/-- The orientation `c₁^* ∧ ⋯ ∧ c_d^*` of the determinant line of the injective operator `D_A`,
where `c₁, …, c_d` are the classes in `coker D_A` of the derivatives of the equations along the
vectors `v` of `Ğ`.  As a framing it has these derivatives as its unknowns, with the last one first:
so the product of framings, with the sign `Border.productSign`, is their exterior product, by
`SingularInstanton.ιMulti_mul_rev_mul`, and the map of a product of two families has the sign of
p. 47, by `dualBorder_append`. -/
def dualBorder (τ : Fin N → ℝ) (A : PairPath) {d : ℕ} (v : Fin d → parameterSpace I) :
    Border PairPath PairPath :=
  ⟨d, 0, fun j => variationField I W G P χ τ A (v j.rev), fun _ => Fin.elim0, 0⟩

variable {I W G P χ} in
/-- **Products of families.**  For vectors `v` that move earlier pieces and `v'` that move later
pieces the orientation `c₁^* ∧ ⋯ ∧ c_d^* ∧ c'₁^* ∧ ⋯` is `(-1)^(d d')` times the product of the
orientation of the later pieces with that of the earlier ones, in this order. -/
theorem dualBorder_append {τ : Fin N → ℝ} {A : PairPath} {d d' : ℕ} (v : Fin d → parameterSpace I)
    (v' : Fin d' → parameterSpace I) :
    dualBorder I W G P χ τ A (Fin.append v v') =
        (dualBorder I W G P χ τ A v').append (dualBorder I W G P χ τ A v) ∧
      (dualBorder I W G P χ τ A v').productSign (dualBorder I W G P χ τ A v) = (-1) ^ (d * d') := by
  refine ⟨Border.ext_of_n_eq_zero rfl rfl (Nat.add_comm d d') fun j => ?_, ?_⟩
  · change Fin (d + d') at j
    change variationField I W G P χ τ A (Fin.append v v' j.rev) =
      Fin.append (fun i : Fin d' => variationField I W G P χ τ A (v' i.rev))
        (fun i : Fin d => variationField I W G P χ τ A (v i.rev)) (j.cast (Nat.add_comm d d'))
    rw [Fin.append_rev]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) (j.cast (Nat.add_comm d d')) <;> simp
  · rw [mul_comm d]
    rfl

/-- For the vectors `v` of `Ğ` the orientation `c₁^* ∧ ⋯ ∧ c_d^*` of `D_A` (`dualBorder`) is `s`
times the orientation `o` of `D_A` that `μ`, `o₁` and `o₀` give, where `s` is `1` or `-1`.  The
latter is the one with `o κ₁ = κ₀ μ`, for the elements `κ₁` of `Λ(β₁)` and `κ₀` of `Λ(β₀)` that the
pairs `o₁` and `o₀` give. -/
def HasDualSign (a₁ : AuxData Γ₁ M₁) (J₁ : TangentField Γ₁.link) (a₀ : AuxData Γ₀ M₀)
    (J₀ : TangentField Γ₀.link) (μ : Set (Border PairPath PairPath)) (β₁ β₀ : Form)
    (o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath))
    (τ : parameterSpace I) (A : PairPath) {d : ℕ} (v : Fin d → parameterSpace I) (s : ℤ) : Prop :=
  ∃ κ₁ κ₀, a₁.IsPathOrientation J₁ β₁ o₁ κ₁ ∧ a₀.IsPathOrientation J₀ β₀ o₀ κ₀ ∧
    HasJoinedSign (W τ) (G τ) (P τ) a₁.basepoint a₀.basepoint β₁ β₀ A
      (baseConnection I hI A₀ a₁ a₀ τ) {dualBorder I W G P χ τ A v} κ₁ κ₀ μ s

/-- **The orientation of `M` fibre first over `G = ℝ^I`**, from `μ`, `o₁` and `o₀`, at an isolated
point: the tangent vector `t` of `M` has the sign `σ`, which is `1` if it is positive and `-1` if it
is negative.  There `D_A` is injective, and `T M` is the line of the vectors `(c, …, c)` in `T G`.
Fibre first means that `coker D_A × T M = T G` as oriented spaces.  So for vectors `v₁, …, v_d` of
`Ğ` with the classes `c₁, …, c_d` in `coker D_A` the sign of the basis `v₁, …, v_d, t` of `ℝ^I` is
`σ` times that of `c₁^* ∧ ⋯ ∧ c_d^*` as an orientation of `D_A`. -/
def HasTangentSign (a₁ : AuxData Γ₁ M₁) (J₁ : TangentField Γ₁.link) (a₀ : AuxData Γ₀ M₀)
    (J₀ : TangentField Γ₀.link) (μ : Set (Border PairPath PairPath)) (β₁ β₀ : Form)
    (o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath))
    (τ : parameterSpace I) (A : PairPath) (t : Fin N → ℝ) (σ : ℤ) : Prop :=
  ∀ (d : ℕ) (h : I.card = d + 1) (v : Fin d → parameterSpace I),
    let s := basisSign h (Fin.snoc (fun i => (v i).1) t)
    s ≠ 0 → HasDualSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A v (σ * s)

/-! ### Vectors of `Ğ` -/

section Parameters

variable {I W G P χ}

theorem basisSign_snoc {d : ℕ} (h : I.card = d + 1) (v : Fin d → Fin N → ℝ) (t : Fin N → ℝ) :
    basisSign h (Fin.snoc v t) = (-1) ^ d * basisSign h (Fin.cons t v) := by
  have e := Matrix.det_permute (finRotate (d + 1)) (Matrix.of fun i j =>
    (Fin.cons t v : Fin (d + 1) → Fin N → ℝ) i (I.orderEmbOfFin h j))
  rw [sign_finRotate, Nat.add_sub_cancel] at e
  rw [Fin.snoc_eq_cons_rotate]
  refine (congrArg (fun r : ℝ => (SignType.sign r : ℤ)) e).trans ?_
  have h1 : SignType.sign ((-1 : ℝ) ^ d) = (-1) ^ d := by
    rw [sign_pow, Left.sign_neg, sign_one]
  push_cast
  rw [sign_mul, h1]
  push_cast
  rw [SignType.coe_one]
  rfl

theorem sum_orderEmbOfFin {ι M : Type*} [LinearOrder ι] [AddCommMonoid M] {I : Finset ι} {d : ℕ}
    (h : I.card = d) (f : ι → M) : ∑ j, f (I.orderEmbOfFin h j) = ∑ i ∈ I, f i := by
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ I h]
  rw [Finset.sum_image fun _ _ _ _ e => (I.orderEmbOfFin h).injective e]

theorem orderEmbOfFin_succ {d : ℕ} (h : I.card = d + 1) (h' : (I.erase (I.min' hI)).card = d)
    (j : Fin d) : I.orderEmbOfFin h j.succ = (I.erase (I.min' hI)).orderEmbOfFin h' j := by
  refine congrFun (Finset.orderEmbOfFin_unique h' (f := fun j => I.orderEmbOfFin h j.succ)
    (fun j => Finset.mem_erase.2 ⟨?_, I.orderEmbOfFin_mem h _⟩) fun i j hij =>
      (I.orderEmbOfFin h).strictMono (Fin.succ_lt_succ_iff.2 hij)) j
  rw [← Finset.orderEmbOfFin_zero h (Nat.succ_pos d)]
  exact fun e => j.succ_ne_zero ((I.orderEmbOfFin h).injective e)

theorem basisSign_cons_one {d : ℕ} (h : I.card = d + 1) (h' : (I.erase (I.min' hI)).card = d)
    (v : Fin d → parameterSpace I) : basisSign h (Fin.cons 1 fun i => (v i).1) =
      basisSign h' fun i => (v i).1 := by
  unfold basisSign
  set R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j =>
    (Fin.cons 1 fun i => (v i).1 : Fin (d + 1) → Fin N → ℝ) i (I.orderEmbOfFin h j)
  have e := R.det_updateCol_sum 0 fun _ => 1
  rw [one_smul] at e
  rw [← e, Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have e1 : (R.updateCol 0 fun k => ∑ i, (1 : ℝ) • R k i) 0 0 = d + 1 := by
      simp [R]
    have e2 : (R.updateCol 0 fun k => ∑ i, (1 : ℝ) • R k i).submatrix (0 : Fin (d + 1)).succAbove
        Fin.succ = Matrix.of fun i j => (v i).1 ((I.erase (I.min' hI)).orderEmbOfFin h' j) := by
      ext i j
      simp [R, ← orderEmbOfFin_succ hI h h']
    have e3 : SignType.sign ((d : ℝ) + 1) = 1 := sign_pos (by positivity)
    rw [add_zero, e1, e2, Fin.val_zero, pow_zero, one_mul, sign_mul, e3, one_mul]
  · intro i _
    have e1 : (R.updateCol 0 fun k => ∑ i, (1 : ℝ) • R k i) i.succ 0 = 0 := by
      have e2 := (Finset.sum_subset I.subset_univ fun j _ => (v i).2.1 j).trans (v i).2.2
      simpa [R, e2] using sum_orderEmbOfFin h (v i).1
    rw [e1, mul_zero, zero_mul]

theorem basisSign_eq {d : ℕ} (h : I.card = d) (v : Fin d → Fin N → ℝ) :
    basisSign h v = (-1) ^ (d * (d - 1) / 2) *
      SignType.sign (Matrix.of fun i j => v j.rev (I.orderEmbOfFin h i)).det := by
  have e := Matrix.det_permute' Fin.revPerm (Matrix.of fun i j => v j.rev (I.orderEmbOfFin h i))
  have e1 : (Matrix.of fun i j => v j.rev (I.orderEmbOfFin h i)).submatrix id Fin.revPerm =
      (Matrix.of fun i j => v i (I.orderEmbOfFin h j)).transpose := by
    ext i j
    simp
  rw [basisSign, ← Matrix.det_transpose, ← e1, e, sign_revPerm, sign_mul]
  push_cast
  rw [sign_pow, Left.sign_neg, sign_one]
  push_cast
  rw [SignType.coe_one]

/-- The vectors `e_i - e_{i₀}` span `Ğ`. -/
theorem eq_sum_direction (v : parameterSpace I) :
    v = ∑ j, v.1 ((I.erase (I.min' hI)).orderEmbOfFin rfl j) • direction I hI j := by
  have h0 := v.2.2
  have h (f : Fin N → Fin N → ℝ) : ∑ i ∈ I, v.1 i • f i = ∑ i, v.1 i • f i :=
    Finset.sum_subset I.subset_univ fun i _ hi => by rw [v.2.1 i hi, zero_smul]
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  refine Eq.trans ?_ (sum_orderEmbOfFin rfl fun i =>
    v.1 i • (Pi.single i 1 - Pi.single (I.min' hI) 1 : Fin N → ℝ)).symm
  rw [Finset.sum_erase _ (by rw [sub_self, smul_zero]), h]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [h0, zero_smul, sub_zero]
  simpa using pi_eq_sum_univ' v.1

/-- The derivative of the equations is linear in the direction. -/
theorem variationField_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ) (v : ι → parameterSpace I)
    (τ : Fin N → ℝ) (A : PairPath) : variationField I W G P χ τ A (∑ j ∈ s, p j • v j) =
      ∑ j ∈ s, p j • variationField I W G P χ τ A (v j) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W τ t <;>
    simp [variationField, restrict, hx, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]

/-- The derivatives along the vectors `v` of `Ğ` give the orientation by the derivatives along the
vectors `e_i - e_{i₀}`, times the sign of the determinant. -/
theorem isTransportSign_dualBorder {X : SobolevData} {D : ℝ → ℝ → PairPath → PairPath}
    {k f : ℝ → Border PairPath PairPath} {s : ℤ} {τ : Fin N → ℝ} {A : PairPath}
    (h : X.IsTransportSign D (fun T => (border I hI W G P χ τ A).append (k T)) f s) (hs : s ≠ 0)
    {v : Fin (I.erase (I.min' hI)).card → parameterSpace I}
    (hv : (Matrix.of fun i j =>
      (v j.rev).1 ((I.erase (I.min' hI)).orderEmbOfFin rfl i)).det ≠ 0) :
    X.IsTransportSign D (fun T => (dualBorder I W G P χ τ A v).append (k T)) f
      (SignType.sign (Matrix.of fun i j =>
        (v j.rev).1 ((I.erase (I.min' hI)).orderEmbOfFin rfl i)).det * s) := by
  refine ComplementaryLemmas.isTransportSign_changeBasis (b := border I hI W G P χ τ A)
    (b' := dualBorder I W G P χ τ A v) rfl rfl rfl hv (fun j => ?_) h
  change toClass (variationField I W G P χ τ A (v j.rev)) = _
  conv_lhs => rw [eq_sum_direction hI (v j.rev), variationField_sum]
  exact (toClass_sum_smul _ (h.aestronglyMeasurable (b := border I hI W G P χ τ A) rfl hs)).2

end Parameters

variable {I hI W G P A₀ χ} {a₁ : AuxData Γ₁ M₁} {J₁ : TangentField Γ₁.link} {a₀ : AuxData Γ₀ M₀}
  {J₀ : TangentField Γ₀.link} {μ : Set (Border PairPath PairPath)} {β₁ β₀ : Form}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  {τ : parameterSpace I} {A : PairPath} {σ : ℤ}

/-- The sign of an isolated point in `M̆`, oriented by `M = ℝ × M̆`, is `(-1)^(dim G - 1)` times its
sign in `M̆` oriented fibre first as a moduli space over `Ğ`, where `ℝ^I = ℝ × Ğ`. -/
theorem hasTangentSign_one_iff :
    HasTangentSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A 1 σ ↔
      ∀ (d : ℕ) (h : I.card = d + 1) (v : Fin d → parameterSpace I),
        let s := basisSign h (Fin.cons 1 fun i => (v i).1)
        s ≠ 0 → HasDualSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A v
          (quotientSign d * σ * s) := by
  refine forall₃_congr fun d h v => ?_
  have h0 : (-1 : ℤ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [basisSign_snoc, quotientSign, mul_ne_zero_iff, ne_eq, h0, not_false_eq_true, true_and]
  rw [mul_left_comm, mul_assoc]

/-- **The sign of an isolated point.**  For any number of moving pieces the point `(τ, [A])` of `M̆`
carries `o₁` to `σ o₀`, for the I-orientation `μ`, if and only if `σ` is its sign in `M̆`, oriented
from `μ`, `o₁` and `o₀` by `M = ℝ × M̆`, with `ℝ` first, and by `M` fibre first over `G = ℝ^I`: the
vector `(1, …, 1)` of the translations has the sign `σ` in `M`. -/
theorem hasSign_iff_hasTangentSign : HasSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A σ ↔
    (IsIsolated I hI W G P A₀ χ a₁ a₀ τ β₁ β₀ A ∧ μ ∈ orientations I hI W G P A₀ a₁ a₀ τ ∧
      o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁ ∧
      o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀) ∧
    HasTangentSign I hI W G P A₀ χ a₁ J₁ a₀ J₀ μ β₁ β₀ o₁ o₀ τ A 1 σ := by
  rw [hasTangentSign_one_iff]
  have hI' : (I.erase (I.min' hI)).card + 1 = I.card := Finset.card_erase_add_one (I.min'_mem hI)
  constructor
  · rintro ⟨hA, hμ, ho, κ₁, κ₀, h₁, h₀, hs, H⟩
    refine ⟨⟨hA, hμ, ho⟩, ?_⟩
    intro d h v s hv
    refine ⟨κ₁, κ₀, h₁, h₀, ?_⟩
    obtain rfl : (I.erase (I.min' hI)).card = d := by omega
    have e : s = basisSign rfl fun i => (v i).1 := basisSign_cons_one hI h rfl v
    rw [basisSign_eq] at e
    refine ⟨?_, ?_⟩
    · have h2 := (by decide : ∀ x : SignType, (x : ℤ) ≠ 0 → (x : ℤ) = 1 ∨ (x : ℤ) = -1) _ hv
      rw [← Int.isUnit_iff] at hs ⊢
      exact ((isUnit_one.neg.pow _).mul (isUnit_of_mul_isUnit_right hs)).mul (Int.isUnit_iff.2 h2)
    · rintro _ rfl k₁ hk₁ k₀ hk₀ m hm
      have H := isTransportSign_dualBorder hI (v := v) (H _ rfl k₁ hk₁ k₀ hk₀ m hm)
        (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
          (by omega)) fun h0 => hv (by rw [e, h0, sign_zero, SignType.coe_zero, mul_zero])
      refine (congrArg _ ?_).mp H
      change _ = (border I hI W G P χ τ A).productSign k₁ * _ * _
      rw [e, pointWeight]
      ring
  · rintro ⟨⟨hA, hμ, ho⟩, H⟩
    have e : basisSign hI'.symm (Fin.cons 1 fun i => (direction I hI i.rev).1) =
        (-1) ^ ((I.erase (I.min' hI)).card * ((I.erase (I.min' hI)).card - 1) / 2) := by
      have h1 : (Matrix.of fun i (j : Fin _) => (direction I hI j.rev.rev).1
          ((I.erase (I.min' hI)).orderEmbOfFin rfl i)) = 1 := by
        ext i j
        have h := Finset.ne_of_mem_erase ((I.erase (I.min' hI)).orderEmbOfFin_mem rfl i)
        simp [direction, Pi.single_apply, h, Matrix.one_apply]
      rw [basisSign_cons_one hI _ rfl, basisSign_eq, h1, Matrix.det_one, sign_one,
        SignType.coe_one, mul_one]
    obtain ⟨κ₁, κ₀, h₁, h₀, H⟩ := H _ hI'.symm (fun j => direction I hI j.rev) (by
      rw [e]
      exact pow_ne_zero _ (by norm_num))
    refine ⟨hA, hμ, ho, κ₁, κ₀, h₁, h₀, ?_⟩
    have hb : dualBorder I W G P χ τ A (fun j => direction I hI j.rev) =
        border I hI W G P χ τ A := by
      simp only [dualBorder, Fin.rev_rev]
      rfl
    rw [hb, e] at H
    rwa [pointWeight, mul_right_comm]

end TranslationFamily

end SingularInstanton
