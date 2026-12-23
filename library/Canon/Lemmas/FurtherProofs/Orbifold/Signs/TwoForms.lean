/-
Complex structures of the forms over a four-orbifold from self-dual two-forms of length one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.AttachedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms

/-!
# Complex structures from self-dual two-forms of length one

An almost complex structure on a four-manifold which is compatible with the metric and the
orientation is given by a self-dual two-form of length one.  It gives complex structures of the
imaginary one-forms and of the pairs of a function and a self-dual two-form, and the linearised
equation of instantons is complex linear up to a term of order zero.  If the two-form is the given
one on the ends of a four-orbifold, then the operators with complex linear limits at the ends are
complex linear up to limits of operators of finite rank.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm`: self-dual two-forms of length one.
* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.complexPart`: complex linear parts.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.operators`: the operators with given limits at the
  ends.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds`: the two-form is given at the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.eventually_isComplex`: cutting far out is
  complex linear.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.complexPart_mem`: limits of complex
  linear parts.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.isAlmostComplex`: operators with complex
  linear limits.
-/

open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (IsAlmostComplex approximable comp_mem_approximable
  mem_approximable_comp neckLeft neckLeft_eq_zero)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm Pieces core endClass fieldForm imaginaryProduct
  imaginaryProduct_imaginaryProduct imaginarySymbol)

set_option maxSynthPendingDepth 3

section Abstract

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T D : E →L[ℝ] F} {J : E →L[ℝ] E} {J' : F →L[ℝ] F}

private theorem norm_half_sub_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {x x' : X} {u v : Y} {A : Y →L[ℝ] Y} {a c ε : ℝ} (hε : 0 ≤ ε)
    (hu : ‖u‖ ≤ ε * ‖x‖) (hv : ‖v‖ ≤ ε * ‖x'‖) (hx : ‖x'‖ ≤ a * ‖x‖) (hc : 1 + ‖A‖ * a ≤ c) :
    ‖(2⁻¹ : ℝ) • (u - A v)‖ ≤ ε * c * ‖x‖ := by
  have h3 := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left hx hε)) (norm_nonneg A))
  have h4 := mul_le_mul_of_nonneg_left hc (mul_nonneg hε (norm_nonneg x))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [norm_sub_le u (A v), norm_nonneg (u - A v)]

/-- The complex linear part of an operator splits if the operator does. -/
private theorem isSplit_complexPart {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : Pieces E F E' F'} {S : E' →L[ℝ] F'}
    {K : E' →L[ℝ] E'} {K' : F' →L[ℝ] F'} {c ε : ℝ} (h : P.IsSplit T S ε)
    (hP : P.IsComplex J J' K K') (hε : 0 ≤ ε) (h1 : 1 + ‖K'‖ * ‖J‖ ≤ c)
    (h2 : 1 + ‖J'‖ * ‖K‖ ≤ c) : P.IsSplit (PropertyP.complexPart J J' T)
      (PropertyP.complexPart K K' S) (ε * c) := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · refine (congrArg norm ?_).trans_le
      (norm_half_sub_le hε (h.comm_cut u) (h.comm_cut (J u)) (J.le_opNorm u) h1)
    simp only [PropertyP.complexPart, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub, hP.cut_comm, hP.cutF_comm]
    module
  · refine (congrArg norm ?_).trans_le
      (norm_half_sub_le hε (h.comm_glue v) (h.comm_glue (K v)) (K.le_opNorm v) h2)
    simp only [PropertyP.complexPart, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_sub, hP.glue_comm, hP.glueF_comm]
    module

variable {ι κ : Type*} {l : Filter ι} [Fintype κ] {E₀ F₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)] {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {K : ∀ k, E₀ k →L[ℝ] F₀ k} {J₀ : ∀ k, E₀ k →L[ℝ] E₀ k} {J₀' : ∀ k, F₀ k →L[ℝ] F₀ k}

/-- The complex linear part of an operator has the complex linear parts of its limits. -/
private theorem complexPart_mem_endClass (hJ' : J' ∘L J' = -.id ℝ F)
    (hJ : ∀ k, ∀ᶠ a in l, (P k a).IsComplex J J' (J.prodMap (J₀ k)) (J'.prodMap (J₀' k)))
    (hD : ∀ᶠ a in l, (D ∘L J - J' ∘L D) ∘L core P a ∈ approximable E F)
    (hT : T ∈ endClass l P D K) : PropertyP.complexPart J J' T ∈
      endClass l P D fun k => PropertyP.complexPart (J₀ k) (J₀' k) (K k) := by
  refine ⟨?_, fun k ε hε => ?_⟩
  · filter_upwards [hT.1, hD, eventually_all.2 hJ] with a h1 h2 h3
    have h4 (u : E) : core P a (J u) = J (core P a u) := by
      have h5 (k : κ) : J ((P k a).tail u) = (P k a).tail (J u) := by
        rw [Pieces.tail_apply, Pieces.tail_apply, (h3 k).cut_comm, ← (h3 k).glue_comm]
        exact congrArg _ (Prod.ext (map_zero J) rfl)
      simp [core, h5]
    have h5 : (PropertyP.complexPart J J' T - D) ∘L core P a = (2⁻¹ : ℝ) •
        ((T - D) ∘L core P a - J' ∘L ((T - D) ∘L core P a) ∘L J -
          J' ∘L (D ∘L J - J' ∘L D) ∘L core P a) := by
      ext u
      have h6 := DFunLike.congr_fun hJ' (D (core P a u))
      rw [ContinuousLinearMap.comp_apply] at h6
      simp only [PropertyP.complexPart, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, map_sub, h4, h6]
      simp only [neg_apply, ContinuousLinearMap.id_apply]
      module
    rw [h5]
    exact Submodule.smul_mem _ _ (sub_mem (sub_mem h1 (comp_mem_approximable J'
      (mem_approximable_comp h1 J))) (comp_mem_approximable J' h2))
  · obtain ⟨c, hc⟩ : ∃ c, c = 1 + (‖J'.prodMap (J₀' k)‖ * ‖J‖ + ‖J'‖ * ‖J.prodMap (J₀ k)‖) :=
      ⟨_, rfl⟩
    have hc0 : 0 < c := hc ▸ by positivity
    filter_upwards [hJ k, hT.2 k (ε / c) (by positivity)] with a h1 h2
    have h3 := isSplit_complexPart h2 h1 (by positivity) (c := c)
      (by rw [hc]; have := mul_nonneg (norm_nonneg J') (norm_nonneg (J.prodMap (J₀ k))); linarith)
      (by rw [hc]; have := mul_nonneg (norm_nonneg (J'.prodMap (J₀' k))) (norm_nonneg J); linarith)
    rw [div_mul_cancel₀ _ hc0.ne'] at h3
    exact h3

end Abstract

section Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I' N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear maps of the values which agree where the cut-off lives commute with cutting off. -/
private theorem cutLp_comm (h : T'.IsSharedCutoff T j δ χ χ') {Y : M → V →ₗ[ℝ] V}
    {Y' : N → V →ₗ[ℝ] V} {A : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
    {A' : Lp V 2 T'.volume →L[ℝ] Lp V 2 T'.volume}
    (hA : ∀ f, A f =ᵐ[T.volume] fun x => Y x (f x))
    (hA' : ∀ f, A' f =ᵐ[T'.volume] fun x => Y' x (f x))
    (hY : ∀ x ∈ j.source, χ x ≠ 0 → Y' x = Y (j x)) (f : Lp V 2 T.volume) :
    h.cutLp V (A f) = A' (h.cutLp V f) := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_cutLp (A f), h.toIsIdentification.ae_comp (hA f), hA' (h.cutLp V f),
    h.coeFn_cutLp f] with x h1 h2 h3 h4
  rw [h1, h3, h4, map_smul]
  by_cases hx : χ x = 0
  · rw [hx, zero_smul, zero_smul]
  · have hxj : x ∈ j.source := by
      by_contra hxj
      exact hx (h.eq_zero hxj)
    rw [h2 hxj, hY x hxj hx]

end Cut

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ L n}
  {T₂ : MetricFrame I₂ R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F₁ : MetricBundle T₁ V}
  {F₂ : MetricBundle T₂ V}

/-- Linear maps of the values which agree on the halves of a long neck commute with cutting and
glueing. -/
theorem LongNeck.isComplex_pieces (X : LongNeck T₁ s T₂ s' T r)
    (hF₁ : F₁.IsIdentification F X.left) (hF₂ : F₂.IsIdentification F X.right)
    {Y : M → V →ₗ[ℝ] V} {Y₁ : L → V →ₗ[ℝ] V} {Y₂ : R → V →ₗ[ℝ] V}
    {A : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume} {B : F.jets →L[ℝ] F.jets}
    {A₁ : Lp V 2 T₁.volume →L[ℝ] Lp V 2 T₁.volume} {B₁ : F₁.jets →L[ℝ] F₁.jets}
    {A₂ : Lp V 2 T₂.volume →L[ℝ] Lp V 2 T₂.volume} {B₂ : F₂.jets →L[ℝ] F₂.jets}
    (hA : ∀ f, A f =ᵐ[T.volume] fun x => Y x (f x))
    (hA₁ : ∀ f, A₁ f =ᵐ[T₁.volume] fun x => Y₁ x (f x))
    (hA₂ : ∀ f, A₂ f =ᵐ[T₂.volume] fun x => Y₂ x (f x))
    (hB : ∀ K, F.jetValue (B K) = A (F.jetValue K))
    (hB₁ : ∀ K, F₁.jetValue (B₁ K) = A₁ (F₁.jetValue K))
    (hB₂ : ∀ K, F₂.jetValue (B₂ K) = A₂ (F₂.jetValue K))
    (hY₁ : ∀ x, s x < 3 / 2 * r → Y₁ x = Y (X.left x))
    (hY₂ : ∀ x, s' x < 3 / 2 * r → Y₂ x = Y (X.right x)) :
    (X.pieces V hF₁ hF₂).IsComplex B A (B₁.prodMap B₂) (A₁.prodMap A₂) := by
  have h1 {t : ℝ} (ht : neckLeft (t / r - 1) ≠ 0) : t < 3 / 2 * r := by
    by_contra h
    refine ht (neckLeft_eq_zero ?_)
    rw [not_lt, ← le_div_iff₀ X.pos] at h
    linarith
  have h2 (u : Lp V 2 T.volume) : (X.pieces V hF₁ hF₂).cutF (A u) =
      A₁.prodMap A₂ ((X.pieces V hF₁ hF₂).cutF u) :=
    Prod.ext (cutLp_comm X.isSharedCutoff hA hA₁ (fun x _ hx => hY₁ x (h1 hx)) u)
      (cutLp_comm X.swap.isSharedCutoff hA hA₂ (fun x _ hx => hY₂ x (h1 hx)) u)
  have h3 (u : Lp V 2 T₁.volume × Lp V 2 T₂.volume) :
      (X.pieces V hF₁ hF₂).glueF (A₁.prodMap A₂ u) = A ((X.pieces V hF₁ hF₂).glueF u) := by
    refine (congrArg₂ (· + ·) (cutLp_comm X.isSharedCutoff.symm hA₁ hA (fun y hy h3 => ?_) u.1)
      (cutLp_comm X.swap.isSharedCutoff.symm hA₂ hA (fun y hy h3 => ?_) u.2)).trans
        (map_add A _ _).symm
    · have h4 := X.isSharedCutoff.apply_eq _ (X.left.map_target hy)
      have h5 : X.left (X.left.symm y) = y := X.left.right_inv hy
      rw [h5] at h4
      exact (congrArg Y h5.symm).trans (hY₁ _ (h1 (h4 ▸ h3))).symm
    · have h4 := X.swap.isSharedCutoff.apply_eq _ (X.right.map_target hy)
      have h5 : X.right (X.right.symm y) = y := X.right.right_inv hy
      have h6 := h1 (t := s' (X.right.symm y)) (by rw [← h4]; exact h5.symm ▸ h3)
      exact (congrArg Y h5.symm).trans (hY₂ _ h6).symm
  have h4 (K : F.jets) : (X.pieces V hF₁ hF₂).cutF (F.jetValue K) =
      F₁.jetValue.prodMap F₂.jetValue ((X.pieces V hF₁ hF₂).cut K) :=
    Prod.ext (X.isSharedCutoff.jetValue_cutJets hF₁ K).symm
      (X.swap.isSharedCutoff.jetValue_cutJets hF₂ K).symm
  have h5 (K : F₁.jets × F₂.jets) : F.jetValue ((X.pieces V hF₁ hF₂).glue K) =
      (X.pieces V hF₁ hF₂).glueF (F₁.jetValue.prodMap F₂.jetValue K) :=
    (map_add F.jetValue _ _).trans (congrArg₂ (· + ·)
      (X.isSharedCutoff.symm.jetValue_cutJets hF₁.symm K.1)
      (X.swap.isSharedCutoff.symm.jetValue_cutJets hF₂.symm K.2))
  refine ⟨fun K => (F₁.injective_jetValue.prodMap F₂.injective_jetValue) ?_, h2,
    fun K => F.injective_jetValue ?_, h3⟩
  · refine (h4 (B K)).symm.trans ?_
    rw [hB, h2, h4]
    exact Prod.ext (hB₁ _).symm (hB₂ _).symm
  · rw [hB, h5, h5, ← h3]
    exact congrArg _ (Prod.ext (hB₁ _) (hB₂ _))

end Neck

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4}

variable (F : QuaternionBundle T)

namespace QuaternionBundle

/-- The principal part of the linearised equations. -/
def principalPart : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  F.imaginaryForms.diracOperator imaginarySymbol 0

/-- The self-dual two-forms of length one on a four-orbifold, with their complex structures of the
imaginary forms.  A two-form need not be smooth, but the commutator of its complex structures and
the linearised equation is of order zero. -/
structure TwoForm where
  /-- The two-form. -/
  toFun : M → PiLp 2 fun _ : Fin 3 => ℝ
  norm_eq_one (x : M) : ‖toFun x‖ = 1
  /-- **The complex structure** of the square integrable forms. -/
  lpStructure : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume
  /-- The commutator of the complex structures and the linearised equation. -/
  commutator : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume
  /-- **The complex structure** of the forms of class `L²_1`. -/
  jetStructure : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets
  coeFn_lpStructure (f : Lp (ImaginaryForm 4) 2 T.volume) :
    lpStructure f =ᵐ[T.volume] fun x => -imaginaryProduct (fieldForm (toFun x)) (f x)
  jetValue_jetStructure (K : F.imaginaryForms.jets) :
    F.imaginaryForms.jetValue (jetStructure K) = lpStructure (F.imaginaryForms.jetValue K)
  principalPart_jetStructure (K : F.imaginaryForms.jets) : F.principalPart (jetStructure K) =
    lpStructure (F.principalPart K) + commutator (F.imaginaryForms.jetValue K)

namespace TwoForm

variable {F} (w : F.TwoForm)

omit [I.Boundaryless] in
theorem lpStructure_comp_self : w.lpStructure ∘L w.lpStructure = -.id ℝ _ := by
  refine ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [w.coeFn_lpStructure (w.lpStructure f), w.coeFn_lpStructure f,
    Lp.coeFn_neg f] with x h1 h2 h3
  have h4 : ‖fieldForm (w.toFun x)‖ = 1 := by
    rw [← w.norm_eq_one x]
    simp [fieldForm, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, map_neg, neg_neg, imaginaryProduct_imaginaryProduct rfl, h4, one_pow, one_smul]
  rfl

theorem jetStructure_comp_self : w.jetStructure ∘L w.jetStructure = -.id ℝ _ :=
  ContinuousLinearMap.ext fun K => F.imaginaryForms.injective_jetValue <| by
    rw [ContinuousLinearMap.comp_apply, w.jetValue_jetStructure, w.jetValue_jetStructure]
    exact (DFunLike.congr_fun w.lpStructure_comp_self _).trans
      (map_neg F.imaginaryForms.jetValue K).symm

/-- **The complex linear part** of an operator on the forms. -/
def complexPart (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume :=
  PropertyP.complexPart w.jetStructure w.lpStructure L

theorem complexPart_comp_jetStructure
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :
    w.complexPart L ∘L w.jetStructure = w.lpStructure ∘L w.complexPart L :=
  PropertyP.complexPart_comp w.jetStructure_comp_self w.lpStructure_comp_self L

end TwoForm

namespace Ends

variable {F} [T2Space M] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- **The operators with given limits** `d/dt + D₀ + β k` at the ends. -/
def operators [Fintype κ] (β : ∀ k, (N k).ZeroTerm) :
    Set (F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) :=
  endClass atTop W.pieces F.principalPart fun k => (N k).line (.const ℝ (β k))

/-- Off the ends the commutator of the complex structures and the linearised equation is a limit of
operators of finite rank. -/
private theorem commutator_core_mem [Fintype κ] {w : F.TwoForm} (a : Ioi (0 : ℝ)) :
    (F.principalPart ∘L w.jetStructure - w.lpStructure ∘L F.principalPart) ∘L core W.pieces a ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) := by
  have h1 : F.principalPart ∘L w.jetStructure - w.lpStructure ∘L F.principalPart =
      w.commutator ∘L F.imaginaryForms.jetValue :=
    ContinuousLinearMap.ext fun K => sub_eq_of_eq_add' (w.principalPart_jetStructure K)
  rw [h1]
  exact W.isEndSystem.comp_core_mem _ _ _ a

/-- Far out on the ends the self-dual two-form `w` is that of the one-forms `v`. -/
def IsAtEnds (v : ∀ k, (N k).UnitForm) (w : F.TwoForm) : Prop :=
  ∃ R, ∀ k (p : ℝ × (N k).Slice), R < ε k * p.1 → w.toFun ((W.endAt k).map p) = (v k).toFun p.2

namespace IsAtEnds

variable {W} {v : ∀ k, (N k).UnitForm} {w : F.TwoForm} (h : W.IsAtEnds v w)
include h

/-- **Cutting and glueing far out** on an end is complex linear. -/
theorem eventually_isComplex (k : κ) : ∀ᶠ r in atTop, (W.pieces k r).IsComplex w.jetStructure
    w.lpStructure (w.jetStructure.prodMap (v k).jetStructure)
      (w.lpStructure.prodMap (v k).lpStructure) := by
  obtain ⟨R, hR⟩ := h
  filter_upwards [eventually_ge_atTop (⟨max (2 * R) 1, by simp⟩ : Ioi (0 : ℝ))] with r hr
  have h1 : 2 * R ≤ r.1 := (le_max_left _ _).trans hr
  refine (W.isEndSystem.neck k r.2).isComplex_pieces _ _
    (Y := fun x => -imaginaryProduct (fieldForm (w.toFun x)))
    (Y₁ := fun x => -imaginaryProduct (fieldForm (w.toFun x)))
    (Y₂ := fun p => -imaginaryProduct (fieldForm ((v k).toFun p.2))) w.coeFn_lpStructure
    w.coeFn_lpStructure (v k).coeFn_valueTerm w.jetValue_jetStructure w.jetValue_jetStructure
    (v k).jetValue_jetStructure (fun _ _ => rfl) fun p hp => congrArg
      (fun a => -imaginaryProduct (fieldForm a)) (hR k (p.1 + ε k * (2 * r + 3), p.2) ?_).symm
  have h2 : -ε k * p.1 < 3 / 2 * r := hp
  change R < ε k * (p.1 + ε k * (2 * r + 3))
  rw [mul_add, ← mul_assoc, W.sign_mul_self]
  linarith

variable [Fintype κ] {β : ∀ k, (N k).ZeroTerm}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : L ∈ W.operators β)
include hL

/-- **The limits of the complex linear part** are the complex linear parts of the limits. -/
theorem complexPart_mem : w.complexPart L ∈ W.operators fun k => (v k).complexPart (β k) := by
  have h1 := complexPart_mem_endClass w.lpStructure_comp_self h.eventually_isComplex
    (.of_forall W.commutator_core_mem) hL
  have h2 (k : κ) : (N k).line (.const ℝ ((v k).complexPart (β k))) =
      PropertyP.complexPart (v k).jetStructure (v k).lpStructure ((N k).line (.const ℝ (β k))) :=
    ContinuousLinearMap.ext fun K => ((v k).line_complexPart (β k) K).trans (by
      rw [one_div]
      rfl)
  rw [operators, funext h2]
  exact h1

/-- **Operators with complex linear limits** at the ends are complex linear up to limits of
operators of finite rank. -/
theorem isAlmostComplex (hβ : ∀ k, (N k).line (.const ℝ (β k)) ∘L (v k).jetStructure =
    (v k).lpStructure ∘L (N k).line (.const ℝ (β k))) :
    IsAlmostComplex w.jetStructure w.lpStructure L :=
  InstantonKnot.isAlmostComplex_of_mem_endClass
    (fun k => W.isEndSystem.isExhausting_pieces k (ImaginaryForm 4) _ _) h.eventually_isComplex
    (.of_forall W.commutator_core_mem) hβ hL

end IsAtEnds

end Ends

end QuaternionBundle

end FurtherProofs.Orbifold
