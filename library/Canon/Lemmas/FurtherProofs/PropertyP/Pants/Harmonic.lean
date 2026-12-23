/-
Closed and coclosed forms on a product are constant along the factors.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance

/-!
# Closed and coclosed forms on a product

Let `X` and `Y` be two finite families of fields on a framed manifold with
`∑ X a ⊗ X a + ∑ Y i ⊗ Y i = 1`, for instance the gradients of the coordinates of two factors in
Euclidean spaces.  Suppose that the fields of the first family commute with those of the second,
whose divergences are constant along the first.  Then a closed and coclosed one-form of class `L²_1`
has values on the fields along one factor which are constant along the other, if the manifold has an
exhaustion of bounded slope: the sum of the squares of these derivatives is a divergence.

## Main results

* `FurtherProofs.PropertyP.sum_smul_extDeriv`: the exterior derivative on combinations of the
  fields of a frame.
* `FurtherProofs.PropertyP.exists_divergence_eq_sum_sq`: the field with this divergence.
* `FurtherProofs.PropertyP.frameDeriv_eq_zero_of_closed_of_coclosed`: closed and coclosed forms
  are constant along the factors.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory VectorField

noncomputable section

namespace FurtherProofs.PropertyP

/-- Combinations of square integrable functions with bounded coefficients are square integrable. -/
theorem memLp_sum_smul {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [Fintype ι] {μ : Measure M} {ζ : ι → M → ℝ} {C : ℝ} {F : ι → M → ℍ[ℝ]}
    (hζ : ∀ k, Continuous (ζ k)) (hC : ∀ k x, |ζ k x| ≤ C) (hF : ∀ k, MemLp (F k) 2 μ) :
    MemLp (fun x => ∑ k, ζ k x • F k x) 2 μ :=
  memLp_finsetSum _ fun k _ => (hF k).smul (memLp_top_of_bound (hζ k).aestronglyMeasurable _
    (ae_of_all _ (hC k)))

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι α β : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {X : α → (x : M) → TangentSpace I x} {Y : β → (x : M) → TangentSpace I x}
  {ξ : α → ι → M → ℝ} {η : β → ι → M → ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : M}

/-- The derivative along a combination of the fields of a frame. -/
theorem frameDeriv_eq_sum_smul (hX : ∀ a x, X a x = ∑ k, ξ a k x • e k x) (a : α) (f : M → V)
    (x : M) : frameDeriv X a f x = ∑ k, ξ a k x • frameDeriv e k f x := by
  unfold frameDeriv
  rw [hX, map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

/-- The derivative of the value of a form on a combination of the fields of a frame. -/
theorem frameDeriv_sum_smul (Z : α → (x : M) → TangentSpace I x) (a : α) {ζ : ι → M → ℝ}
    {J : ι → M → V} (hζ : ∀ k, MDifferentiableAt I 𝓘(ℝ) (ζ k) x)
    (hJ : ∀ k, MDifferentiableAt I 𝓘(ℝ, V) (J k) x) :
    frameDeriv Z a (fun y => ∑ k, ζ k y • J k y) x =
      ∑ k, (ζ k x • frameDeriv Z a (J k) x + frameDeriv Z a (ζ k) x • J k x) :=
  (frameDeriv_finsetSum Z a _ fun k _ => (hζ k).smul (hJ k)).trans
    (Finset.sum_congr rfl fun k _ => frameDeriv_fun_smul Z a (hζ k) (hJ k))

/-- The derivative of the inner product of two functions with values in the quaternions. -/
theorem frameDeriv_real_inner (Z : α → (x : M) → TangentSpace I x) (a : α) {f g : M → ℍ[ℝ]}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (hg : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) g x) :
    frameDeriv Z a (fun y => inner ℝ (f y) (g y)) x =
      inner ℝ (frameDeriv Z a f x) (g x) + inner ℝ (f x) (frameDeriv Z a g x) :=
  frameDeriv_fun_bilin Z a (innerSL ℝ) hf hg

variable [IsManifold I ∞ M]

/-- The divergence of a combination of fields whose coefficients are functions. -/
theorem sum_frameDeriv_sum_smul [Fintype α] (he : IsLocalFrameOn I E ∞ e univ)
    (hX : ∀ a x, X a x = ∑ k, ξ a k x • e k x) (hξ : ∀ a k, MDifferentiableAt I 𝓘(ℝ) (ξ a k) x)
    {f : α → M → V} (hf : ∀ a, MDifferentiableAt I 𝓘(ℝ, V) (f a) x) :
    ∑ k, (frameDeriv e k (fun y => ∑ a, ξ a k y • f a y) x +
        frameDivergence he k x • ∑ a, ξ a k x • f a x) =
      ∑ a, (frameDeriv X a (f a) x +
        (∑ k, (frameDeriv e k (ξ a k) x + ξ a k x * frameDivergence he k x)) • f a x) := by
  simp only [frameDeriv_eq_sum_smul hX, Finset.sum_smul, ← Finset.sum_add_distrib, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [frameDeriv_sum_smul e k (fun a => hξ a k) hf, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by module

variable [CompleteSpace E]

/-- The coefficients of the bracket of two combinations of the fields of a frame. -/
theorem coeff_mlieBracket (he : IsLocalFrameOn I E ∞ e univ)
    (hX : ∀ a x, X a x = ∑ k, ξ a k x • e k x) (hY : ∀ i x, Y i x = ∑ k, η i k x • e k x)
    {a : α} {i : β} (hξ : ∀ k, MDifferentiableAt I 𝓘(ℝ) (ξ a k) x)
    (hη : ∀ k, MDifferentiableAt I 𝓘(ℝ) (η i k) x) (m : ι) :
    he.coeff m x (mlieBracket I (X a) (Y i) x) =
      frameDeriv X a (η i m) x - frameDeriv Y i (ξ a m) x +
        ∑ k, ∑ l, ξ a k x * η i l x * structureFunction he k l m x := by
  classical
  have hE : ∀ l, MDifferentiableAt I I.tangent (fun y => (⟨y, e l y⟩ : TangentBundle I M)) x :=
    fun l => ((he.contMDiffOn l).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have h1 : mlieBracket I (X a) (Y i) x = ∑ l, (frameDeriv X a (η i l) x • e l x +
      η i l x • mlieBracket I (X a) (e l) x) := by
    rw [show Y i = fun y => ∑ l, η i l y • e l y from funext (hY i)]
    exact mlieBracket_sum_fun_smul_right Finset.univ (X a) hη hE
  have h2 : ∀ l, mlieBracket I (X a) (e l) x = ∑ k, (-(frameDeriv e l (ξ a k) x • e k x) +
      ξ a k x • mlieBracket I (e k) (e l) x) := fun l => by
    rw [show X a = fun y => ∑ k, ξ a k y • e k y from funext (hX a)]
    exact mlieBracket_sum_fun_smul_left Finset.univ (e l) hξ hE
  rw [h1, map_sum, frameDeriv_eq_sum_smul hY]
  simp only [map_add, map_smul, smul_eq_mul, h2, map_sum, map_neg, he.coeff_self (mem_univ x),
    structureFunction, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_neg_distrib, Finset.mul_sum, mul_add, mul_neg]
  rw [Finset.sum_comm (f := fun l k => η i l x * (ξ a k x * _))]
  simp only [mul_left_comm (η i _ x), mul_assoc]
  ring

/-- **The exterior derivative on two combinations** of the fields of a frame. -/
theorem sum_smul_extDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (hX : ∀ a x, X a x = ∑ k, ξ a k x • e k x) (hY : ∀ i x, Y i x = ∑ k, η i k x • e k x)
    {a : α} {i : β} (hξ : ∀ k, MDifferentiableAt I 𝓘(ℝ) (ξ a k) x)
    (hη : ∀ k, MDifferentiableAt I 𝓘(ℝ) (η i k) x) {J : ι → M → ℍ[ℝ]}
    (hJ : ∀ k, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (J k) x) :
    ∑ k, ∑ l, (ξ a k x * η i l x) • extDeriv he J k l x =
      frameDeriv X a (fun y => ∑ l, η i l y • J l y) x -
        frameDeriv Y i (fun y => ∑ k, ξ a k y • J k y) x -
          ∑ m, he.coeff m x (mlieBracket I (X a) (Y i) x) • J m x := by
  rw [frameDeriv_sum_smul X a hη hJ, frameDeriv_sum_smul Y i hξ hJ]
  simp only [coeff_mlieBracket he hX hY hξ hη, frameDeriv_eq_sum_smul hX a (J _),
    frameDeriv_eq_sum_smul hY i (J _), extDeriv, smul_sub, Finset.sum_sub_distrib, add_smul,
    sub_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Finset.sum_smul]
  have h1 : ∑ l, ∑ k, (η i l x * ξ a k x) • frameDeriv e k (J l) x =
      ∑ k, ∑ l, (ξ a k x * η i l x) • frameDeriv e k (J l) x :=
    Finset.sum_comm.trans (by simp only [mul_comm])
  have h2 (f : ι → ι → ι → ℍ[ℝ]) : ∑ m, ∑ k, ∑ l, f k l m = ∑ k, ∑ l, ∑ m, f k l m :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm)
  rw [h1, h2 fun k l m => (ξ a k x * η i l x * structureFunction he k l m x) • J m x]
  abel

omit [CompleteSpace E] in
/-- Derivatives along commuting fields commute. -/
theorem frameDeriv_comm [FiniteDimensional ℝ E] [BoundarylessManifold I M] {a : α} {i : β}
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X a x⟩ : TangentBundle I M))
    (hY : ContMDiff I I.tangent ∞ fun x => (⟨x, Y i x⟩ : TangentBundle I M))
    (h : mlieBracket I (X a) (Y i) x = 0) {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    frameDeriv Y i (frameDeriv X a f) x = frameDeriv X a (frameDeriv Y i f) x := by
  have h1 := mfderiv_mlieBracket_apply (X := fun b : Bool => bif b then X a else Y i)
    (Bool.forall_bool.2 ⟨hY, hX⟩) true false hf x
  refine (sub_eq_zero.1 (h1.symm.trans ?_)).symm
  exact (congrArg _ h).trans (map_zero _)

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
  {e : ι → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {X : α → (x : M) → TangentSpace I x} {Y : β → (x : M) → TangentSpace I x}
  {ξ : α → ι → M → ℝ} {η : β → ι → M → ℝ} {J : ι → M → ℍ[ℝ]}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
/-- An integrable field whose divergence is a sum of squares. -/
theorem exists_divergence_eq_sum_sq (he : IsLocalFrameOn I E ∞ e univ)
    (hX : ∀ a x, X a x = ∑ k, ξ a k x • e k x) (hY : ∀ i x, Y i x = ∑ k, η i k x • e k x)
    (hξ : ∀ a k, ContMDiff I 𝓘(ℝ) ∞ (ξ a k)) (hη : ∀ i k, ContMDiff I 𝓘(ℝ) ∞ (η i k))
    (hξ1 : ∀ a k x, |ξ a k x| ≤ 1) (hη1 : ∀ i k x, |η i k x| ≤ 1)
    {f : β → M → ℍ[ℝ]} {g : α → M → ℍ[ℝ]} {Q : M → ℍ[ℝ]} (hg : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g a))
    (hQ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Q)
    (hXf : ∀ a i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv X a (f i)))
    (hg2 : ∀ a, MemLp (g a) 2 (frameVolume e)) (hQ2 : MemLp Q 2 (frameVolume e))
    (hXf2 : ∀ a i, MemLp (frameDeriv X a (f i)) 2 (frameVolume e))
    (hfg : ∀ a i x, frameDeriv X a (f i) x = frameDeriv Y i (g a) x)
    (hP : ∀ x, ∑ a, (frameDeriv X a (g a) x + (∑ k, (frameDeriv e k (ξ a k) x +
      ξ a k x * frameDivergence he k x)) • g a x) = -Q x)
    (hXQ : ∀ a x, frameDeriv X a Q x = ∑ i, (frameDeriv Y i (frameDeriv X a (f i)) x +
      (∑ k, (frameDeriv e k (η i k) x + η i k x * frameDivergence he k x)) •
        frameDeriv X a (f i) x)) :
    ∃ T : ι → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ) ∞ (T k)) ∧ (∀ k, Integrable (T k) (frameVolume e)) ∧
      ∀ x, ∑ k, (frameDeriv e k (T k) x + frameDivergence he k x * T k x) =
        ‖Q x‖ ^ 2 + ∑ i, ∑ a, ‖frameDeriv X a (f i) x‖ ^ 2 := by
  have md : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V},
      ContMDiff I 𝓘(ℝ, V) ∞ F → ∀ x, MDifferentiableAt I 𝓘(ℝ, V) F x := fun hF x =>
    (hF x).mdifferentiableAt (by simp)
  have hin : ∀ {F G : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ F → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ G →
      ContMDiff I 𝓘(ℝ) ∞ fun x => inner ℝ (F x) (G x) := fun hF hG =>
    contMDiff_bilin (innerSL ℝ) hF hG
  have hii : ∀ {F G : M → ℍ[ℝ]}, MemLp F 2 (frameVolume e) → MemLp G 2 (frameVolume e) →
      Integrable (fun x => inner ℝ (F x) (G x)) (frameVolume e) := fun hF hG =>
    (hF.norm.integrable_mul hG.norm).mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have hZ : ∀ (j : α ⊕ β) x, Sum.elim X Y j x = ∑ k, Sum.elim ξ η j k x • e k x :=
    Sum.forall.2 ⟨hX, hY⟩
  have hζ : ∀ (j : α ⊕ β) k, ContMDiff I 𝓘(ℝ) ∞ (Sum.elim ξ η j k) := Sum.forall.2 ⟨hξ, hη⟩
  have hζ1 : ∀ (j : α ⊕ β) k x, |Sum.elim ξ η j k x| ≤ 1 := Sum.forall.2 ⟨hξ1, hη1⟩
  set u : α ⊕ β → M → ℝ := Sum.elim (fun a x => -inner ℝ (g a x) (Q x))
    fun i x => ∑ a, inner ℝ (g a x) (frameDeriv X a (f i) x) with hu
  have hus : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (u j) := Sum.forall.2 ⟨fun a => (hin (hg a) hQ).neg,
    fun i => ContMDiff.sum fun a _ => hin (hg a) (hXf a i)⟩
  have hui : ∀ j, Integrable (u j) (frameVolume e) := Sum.forall.2 ⟨fun a => (hii (hg2 a) hQ2).neg,
    fun i => integrable_finsetSum _ fun a _ => hii (hg2 a) (hXf2 a i)⟩
  refine ⟨fun k x => ∑ j, Sum.elim ξ η j k x * u j x, fun k =>
    ContMDiff.sum fun j _ => (hζ j k).mul (hus j), fun k => integrable_finsetSum _ fun j _ =>
      (hui j).bdd_mul (hζ j k).continuous.aestronglyMeasurable (ae_of_all _ (hζ1 j k)),
    fun x => ?_⟩
  have h := sum_frameDeriv_sum_smul he hZ (fun j k => md (hζ j k) x) fun j => md (hus j) x
  simp only [smul_eq_mul] at h
  have h1 : ∀ a, frameDeriv X a (u (Sum.inl a)) x +
      (∑ k, (frameDeriv e k (ξ a k) x + ξ a k x * frameDivergence he k x)) * u (Sum.inl a) x =
        -inner ℝ (frameDeriv X a (g a) x + (∑ k, (frameDeriv e k (ξ a k) x +
          ξ a k x * frameDivergence he k x)) • g a x) (Q x) -
            inner ℝ (g a x) (frameDeriv X a Q x) := fun a => by
    have h := frameDeriv_clm_apply X a (-ContinuousLinearMap.id ℝ ℝ) (md (hin (hg a) hQ) x)
    refine (congrArg (· + _) h).trans ?_
    rw [frameDeriv_real_inner X a (md (hg a) x) (md hQ x), inner_add_left, real_inner_smul_left]
    simp only [hu, Sum.elim_inl, _root_.neg_apply, ContinuousLinearMap.id_apply]
    ring
  have h2 : ∀ i, frameDeriv Y i (u (Sum.inr i)) x +
      (∑ k, (frameDeriv e k (η i k) x + η i k x * frameDivergence he k x)) * u (Sum.inr i) x =
        ∑ a, (‖frameDeriv X a (f i) x‖ ^ 2 + inner ℝ (g a x)
          (frameDeriv Y i (frameDeriv X a (f i)) x + (∑ k, (frameDeriv e k (η i k) x +
            η i k x * frameDivergence he k x)) • frameDeriv X a (f i) x)) := fun i => by
    have h := frameDeriv_finsetSum Y i Finset.univ fun a _ => md (hin (hg a) (hXf a i)) x
    refine (congrArg (· + _) h).trans ?_
    rw [hu, Sum.elim_inr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frameDeriv_real_inner Y i (md (hg a) x) (md (hXf a i) x), ← hfg,
      real_inner_self_eq_norm_sq, inner_add_right, real_inner_smul_right, add_assoc]
  rw [h, Fintype.sum_sum_type]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => h1 a)
    (Finset.sum_congr rfl fun i _ => h2 i)).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← sum_inner, hP, inner_neg_left,
    real_inner_self_eq_norm_sq, neg_neg]
  simp only [hXQ, inner_sum, Finset.sum_add_distrib (M := ℝ)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset α))]
  ring

/-- **Closed and coclosed forms on a product are constant along the factors.** -/
theorem frameDeriv_eq_zero_of_closed_of_coclosed (he : IsLocalFrameOn I E ∞ e univ)
    (hτ : IsExhaustion e τ) (hX : ∀ a x, X a x = ∑ k, ξ a k x • e k x)
    (hY : ∀ i x, Y i x = ∑ k, η i k x • e k x) (hξ : ∀ a k, ContMDiff I 𝓘(ℝ) ∞ (ξ a k))
    (hη : ∀ i k, ContMDiff I 𝓘(ℝ) ∞ (η i k)) {B : ℝ}
    (hηB : ∀ i k l x, |frameDeriv e l (η i k) x| ≤ B) (hdB : ∀ k x, |frameDivergence he k x| ≤ B)
    (hunit : ∀ k l x, ∑ a, ξ a k x * ξ a l x + ∑ i, η i k x * η i l x = if k = l then 1 else 0)
    (hlie : ∀ a i x, mlieBracket I (X a) (Y i) x = 0)
    (hdiv : ∀ a i x, frameDeriv X a (fun x => ∑ k, (frameDeriv e k (η i k) x +
      η i k x * frameDivergence he k x)) x = 0)
    (hJ : ∀ k, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (J k)) (hJ2 : ∀ k, MemLp (J k) 2 (frameVolume e))
    (hJ2' : ∀ k l, MemLp (frameDeriv e l (J k)) 2 (frameVolume e))
    (hd : ∀ k l x, extDeriv he J k l x = 0) (hδ : ∀ x, covDivergence he 0 J x = 0) (a : α) (i : β)
    (x : M) : frameDeriv X a (fun x => ∑ k, η i k x • J k x) x = 0 ∧
      frameDeriv Y i (fun x => ∑ k, ξ a k x • J k x) x = 0 := by
  have hes := fun k => contMDiffOn_univ.1 (he.contMDiffOn k)
  have hXs : ∀ a, ContMDiff I I.tangent ∞ fun x => (⟨x, X a x⟩ : TangentBundle I M) := fun a => by
    simp only [hX]
    exact .sum_section fun k _ => (hξ a k).smul_section (hes k)
  have hYs : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, Y i x⟩ : TangentBundle I M) := fun i => by
    simp only [hY]
    exact .sum_section fun k _ => (hη i k).smul_section (hes k)
  have md : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V},
      ContMDiff I 𝓘(ℝ, V) ∞ F → ∀ x, MDifferentiableAt I 𝓘(ℝ, V) F x := fun hF x =>
    (hF x).mdifferentiableAt (by simp)
  -- the values of the form and the divergences of the fields
  set f : β → M → ℍ[ℝ] := fun i x => ∑ k, η i k x • J k x with hf
  set g : α → M → ℍ[ℝ] := fun a x => ∑ k, ξ a k x • J k x with hg
  set D : β → M → ℝ := fun i x => ∑ k, (frameDeriv e k (η i k) x +
    η i k x * frameDivergence he k x) with hD
  set D' : α → M → ℝ := fun a x => ∑ k, (frameDeriv e k (ξ a k) x +
    ξ a k x * frameDivergence he k x) with hD'
  have hfs : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (f i) := fun i =>
    ContMDiff.sum fun k _ => (hη i k).smul (hJ k)
  have hgs : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (g a) := fun a =>
    ContMDiff.sum fun k _ => (hξ a k).smul (hJ k)
  have hDs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (D i) := fun i => ContMDiff.sum fun k _ =>
    (contMDiff_frameDeriv (hes k) (hη i k)).add ((hη i k).mul
      (ContMDiff.sum fun j _ => contMDiff_structureFunction he j k j))
  -- the form is closed
  have hfg : ∀ a i x, frameDeriv X a (f i) x = frameDeriv Y i (g a) x := fun a i x => by
    have h := sum_smul_extDeriv he hX hY (fun k => md (hξ a k) x) (fun k => md (hη i k) x)
      fun k => md (hJ k) x
    simp only [hd, hlie, map_zero, smul_zero, zero_smul, Finset.sum_const_zero, sub_zero] at h
    exact (sub_eq_zero.1 h.symm)
  -- the form is coclosed
  set Q : M → ℍ[ℝ] := fun x => ∑ i, (frameDeriv Y i (f i) x + D i x • f i x) with hQ
  have hQs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Q := ContMDiff.sum fun i _ =>
    (contMDiff_frameDeriv (hYs i) (hfs i)).add ((hDs i).smul (hfs i))
  have hZ : ∀ (j : α ⊕ β) x, Sum.elim X Y j x = ∑ k, Sum.elim ξ η j k x • e k x := by
    rintro (a | i) x
    exacts [hX a x, hY i x]
  have hζ : ∀ (j : α ⊕ β) k, ContMDiff I 𝓘(ℝ) ∞ (Sum.elim ξ η j k) := by
    rintro (a | i) k
    exacts [hξ a k, hη i k]
  have hJk : ∀ k, J k = fun x => ∑ j : α ⊕ β, Sum.elim ξ η j k x • Sum.elim g f j x := fun k => by
    funext x
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hf, hg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset β)), ← Finset.sum_add_distrib]
    simp only [← Finset.sum_smul, ← add_smul, hunit, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hP : ∀ x, ∑ a, (frameDeriv X a (g a) x + D' a x • g a x) = -Q x := fun x => by
    have h0 := hδ x
    simp only [covDivergence, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero,
      add_zero] at h0
    rw [Finset.sum_congr rfl fun k _ => congrArg (fun F : M → ℍ[ℝ] =>
      frameDeriv e k F x + frameDivergence he k x • F x) (hJk k)] at h0
    have h := sum_frameDeriv_sum_smul he hZ (fun j k => md (hζ j k) x) (f := Sum.elim g f)
      (Sum.forall.2 ⟨fun a => md (hgs a) x, fun i => md (hfs i) x⟩)
    rw [Fintype.sum_sum_type] at h
    exact eq_neg_of_add_eq_zero_left (h.symm.trans h0)
  -- the divergence of a field along the second factor is constant along the first
  have hXQ : ∀ a x, frameDeriv X a Q x = ∑ i, (frameDeriv Y i (frameDeriv X a (f i)) x +
      D i x • frameDeriv X a (f i) x) := fun a x => by
    have h1 : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv Y i (f i)) := fun i =>
      contMDiff_frameDeriv (hYs i) (hfs i)
    have h2 : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => D i x • f i x := fun i => (hDs i).smul (hfs i)
    rw [hQ, frameDeriv_finsetSum X a _ (f := fun i x => frameDeriv Y i (f i) x + D i x • f i x)
      fun i _ => md ((h1 i).add (h2 i)) x]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_fun_add X a (md (h1 i) x) (md (h2 i) x), frameDeriv_fun_smul X a (md (hDs i) x)
      (md (hfs i) x), hdiv, zero_smul, add_zero, frameDeriv_comm (hXs a) (hYs i) (hlie a i x)
      (hfs i)]
  -- everything is square integrable
  have hξ1 : ∀ a k x, |ξ a k x| ≤ 1 := fun a k x => by
    have h := hunit k k x
    rw [if_pos rfl] at h
    exact abs_le_one_iff_mul_self_le_one.2 ((Finset.single_le_sum
      (f := fun a => ξ a k x * ξ a k x) (fun a _ => mul_self_nonneg _) (Finset.mem_univ a)).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_self_nonneg _)).trans_eq h))
  have hη1 : ∀ i k x, |η i k x| ≤ 1 := fun i k x => by
    have h := hunit k k x
    rw [if_pos rfl] at h
    exact abs_le_one_iff_mul_self_le_one.2 ((Finset.single_le_sum
      (f := fun i => η i k x * η i k x) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)).trans
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun a _ => mul_self_nonneg _)).trans_eq h))
  have hdf : ∀ i l, MemLp (frameDeriv e l (f i)) 2 (frameVolume e) := fun i l => by
    rw [show frameDeriv e l (f i) = fun x => ∑ k, η i k x • frameDeriv e l (J k) x +
        ∑ k, frameDeriv e l (η i k) x • J k x from funext fun x =>
      (frameDeriv_sum_smul e l (fun k => md (hη i k) x) fun k => md (hJ k) x).trans
        Finset.sum_add_distrib]
    exact (memLp_sum_smul (fun k => (hη i k).continuous) (hη1 i) fun k => hJ2' k l).add
      (memLp_sum_smul (fun k => (contMDiff_frameDeriv (hes l) (hη i k)).continuous)
        (fun k => hηB i k l) hJ2)
  have hXf : ∀ a i, MemLp (frameDeriv X a (f i)) 2 (frameVolume e) := fun a i => by
    rw [show frameDeriv X a (f i) = fun x => ∑ k, ξ a k x • frameDeriv e k (f i) x from
      funext (frameDeriv_eq_sum_smul hX a _)]
    exact memLp_sum_smul (fun k => (hξ a k).continuous) (hξ1 a) (hdf i)
  have hQ2 : MemLp Q 2 (frameVolume e) := by
    rw [show Q = fun x => ∑ i, ∑ k, η i k x • frameDeriv e k (f i) x + ∑ i, D i x • f i x from
      funext fun x => Finset.sum_add_distrib.trans (congrArg (· + _) (Finset.sum_congr rfl
        fun i _ => frameDeriv_eq_sum_smul hY i _ x))]
    refine (memLp_finsetSum _ fun i _ => memLp_sum_smul (fun k => (hη i k).continuous) (hη1 i)
      (hdf i)).add (memLp_sum_smul (C := ∑ _k : ι, (B + 1 * B)) (fun i => (hDs i).continuous)
        (fun i x => ?_) fun i => memLp_sum_smul (fun k => (hη i k).continuous) (hη1 i) hJ2)
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
      (abs_add_le _ _).trans (add_le_add (hηB i k k x) ((abs_mul _ _).trans_le
        (mul_le_mul (hη1 i k x) (hdB k x) (abs_nonneg _) zero_le_one))))
  -- the sum of squares is zero
  obtain ⟨T, hT, hTi, hdT⟩ := exists_divergence_eq_sum_sq he hX hY hξ hη hξ1 hη1 hgs hQs
    (fun a i => contMDiff_frameDeriv (hXs a) (hfs i)) (fun a => memLp_sum_smul
      (fun k => (hξ a k).continuous) (hξ1 a) hJ2) hQ2 hXf hfg hP hXQ
  have hint : Integrable (fun x => ‖Q x‖ ^ 2 + ∑ i, ∑ a, ‖frameDeriv X a (f i) x‖ ^ 2)
      (frameVolume e) :=
    (hQ2.integrable_norm_pow two_ne_zero).add (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun a _ => (hXf a i).integrable_norm_pow two_ne_zero)
  have h0 := integral_divergence_eq_zero he hτ hT hTi
    (hint.congr (ae_of_all _ fun x => (hdT x).symm))
  simp only [hdT] at h0
  have := isOpenPosMeasure_frameVolume he
  have hc : Continuous fun x => ‖Q x‖ ^ 2 + ∑ i, ∑ a, ‖frameDeriv X a (f i) x‖ ^ 2 :=
    (hQs.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun a _ => (contMDiff_frameDeriv (hXs a) (hfs i)).continuous.norm.pow 2)
  have hz := congrFun ((hc.ae_eq_iff_eq (frameVolume e) continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1 h0)) x
  have h1 := ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).1 hz).2
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h1 i (Finset.mem_univ i)
  have h3 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).1 h2 a (Finset.mem_univ a)))
  exact ⟨h3, (hfg a i x).symm.trans h3⟩

end FurtherProofs.PropertyP
