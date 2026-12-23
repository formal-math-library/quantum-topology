import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder

/-!
# Copies of a Hilbert space on a set of sites

The Hilbert space of square-summable functions on a set of sites with values in a Hilbert space,
with the operators that act at every site and those that move sites.

## Main definitions

* `FurtherNotions.Copies`: the Hilbert space of square-summable functions on a set of sites.
* `FurtherNotions.Copies.map`, `FurtherNotions.Copies.mapC`: a map applied at every site.
* `FurtherNotions.Copies.pull`: the values at the images of the sites under an injective map.
* `FurtherNotions.Copies.swap`: the exchange of sites by an involution, zero at its fixed points.
-/

open scoped InnerProductSpace ENNReal

noncomputable section

namespace FurtherNotions

/-- The Hilbert space of square-summable functions on a set of sites with values in `H`. -/
def Copies (ι H : Type*) [NormedAddCommGroup H] : Type _ := lp (fun _ : ι => H) 2

namespace Copies

variable {ι κ H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

instance : NormedAddCommGroup (Copies ι H) := inferInstanceAs (NormedAddCommGroup (lp _ 2))

instance : InnerProductSpace ℂ (Copies ι H) := inferInstanceAs (InnerProductSpace ℂ (lp _ 2))

instance [CompleteSpace H] : CompleteSpace (Copies ι H) := inferInstanceAs (CompleteSpace (lp _ 2))

instance : FunLike (Copies ι H) ι H where
  coe f i := f.1 i
  coe_injective _ _ h := Subtype.ext h

omit [InnerProductSpace ℂ H] in
@[ext]
lemma ext {f g : Copies ι H} (h : ∀ i, f i = g i) : f = g := DFunLike.ext f g h

omit [InnerProductSpace ℂ H] in
@[simp]
lemma add_apply (f g : Copies ι H) (i : ι) : (f + g) i = f i + g i := rfl

omit [InnerProductSpace ℂ H] in
@[simp]
lemma neg_apply (f : Copies ι H) (i : ι) : (-f) i = -f i := rfl

@[simp]
lemma smul_apply (c : ℂ) (f : Copies ι H) (i : ι) : (c • f) i = c • f i := rfl

/-- The inner product is the sum over the sites. -/
lemma hasSum_inner (f g : Copies ι H) : HasSum (fun i => ⟪f i, g i⟫_ℂ) ⟪f, g⟫_ℂ :=
  lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : ι => H) f g

/-- The square of the norm is the sum over the sites. -/
lemma hasSum_norm_sq (f : Copies ι H) : HasSum (fun i => ‖f i‖ ^ 2) (‖f‖ ^ 2) := by
  simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using
    Complex.reCLM.hasSum (hasSum_inner f f)

omit [InnerProductSpace ℂ H] in
/-- A square-summable function. -/
def mk (f : ι → H) (hf : Summable fun i => ‖f i‖ ^ 2) : Copies ι H :=
  ⟨f, (memℓp_gen_iff (by norm_num)).2 (by simpa using hf)⟩

/-- A real-linear map applied at every site. -/
def map (A : H →L[ℝ] H') : Copies ι H →L[ℝ] Copies ι H' :=
  lp.mapCLM 2 (fun _ => A) (norm_nonneg A) fun _ => le_rfl

@[simp]
lemma map_apply (A : H →L[ℝ] H') (f : Copies ι H) (i : ι) : map A f i = A (f i) := rfl

/-- A linear map applied at every site. -/
def mapC (A : H →L[ℂ] H') : Copies ι H →L[ℂ] Copies ι H' :=
  lp.mapCLM 2 (fun _ => A) (norm_nonneg A) fun _ => le_rfl

@[simp]
lemma mapC_apply (A : H →L[ℂ] H') (f : Copies ι H) (i : ι) : mapC A f i = A (f i) := rfl

/-- Acting at every site is continuous in the map. -/
lemma continuous_map : Continuous (map : (H →L[ℝ] H') → (Copies ι H →L[ℝ] Copies ι H')) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (map : (H →L[ℝ] H') → (Copies ι H →L[ℝ] Copies ι H')) fun _ _ => rfl) 1
    fun A => by
      rw [one_mul]
      exact lp.norm_mapCLM_le 2 (fun _ => A) (norm_nonneg A) fun _ => le_rfl

/-- Acting at every site is continuous in the map. -/
lemma continuous_mapC : Continuous (mapC : (H →L[ℂ] H') → (Copies ι H →L[ℂ] Copies ι H')) :=
  AddMonoidHomClass.continuous_of_bound
    (AddMonoidHom.mk' (mapC : (H →L[ℂ] H') → (Copies ι H →L[ℂ] Copies ι H')) fun _ _ => rfl) 1
    fun A => by
      rw [one_mul]
      exact lp.norm_mapCLM_le 2 (fun _ => A) (norm_nonneg A) fun _ => le_rfl

/-- A self-adjoint map is self-adjoint at every site. -/
lemma isSelfAdjoint_mapC [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (mapC A : Copies ι H →L[ℂ] Copies ι H) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g =>
    (hasSum_inner _ _).unique ((hasSum_inner f (mapC A g)).congr_fun fun _ =>
      hA.isSymmetric _ _)

/-- The values at some of the sites, with changed signs or dropped. -/
def mulSign (c : ι → SignType) : Copies ι H →L[ℂ] Copies ι H :=
  lp.mapCLM 2 (fun i => (c i : ℂ) • ContinuousLinearMap.id ℂ H) zero_le_one fun i => by
    cases c i <;> simp [ContinuousLinearMap.norm_id_le]

@[simp]
lemma mulSign_apply (c : ι → SignType) (f : Copies ι H) (i : ι) : mulSign c f i = (c i : ℂ) • f i :=
  rfl

/-- The values at the images of the sites under an injective map. -/
def pull (j : ι → κ) (hj : Function.Injective j) : Copies κ H →L[ℂ] Copies ι H :=
  LinearMap.mkContinuous
    { toFun := fun f => mk (fun i => f (j i)) ((hasSum_norm_sq f).summable.comp_injective hj)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul, ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      ← (hasSum_norm_sq f).tsum_eq, ← (hasSum_norm_sq _).tsum_eq]
    exact tsum_comp_le_tsum_of_inj (hasSum_norm_sq f).summable (fun _ => sq_nonneg _) hj

@[simp]
lemma pull_apply (j : ι → κ) (hj : Function.Injective j) (f : Copies κ H) (i : ι) :
    pull j hj f i = f (j i) := rfl

variable [DecidableEq ι]

/-- The vectors at one site. -/
def single (i : ι) : H →L[ℂ] Copies ι H :=
  lp.singleContinuousLinearMap ℂ (fun _ : ι => H) 2 i

lemma single_apply (i : ι) (v : H) (j : ι) : single i v j = if j = i then v else 0 :=
  Pi.single_apply i v j

/-- The value at one site. -/
def eval (i : ι) : Copies ι H →L[ℂ] H := lp.evalCLM ℂ (fun _ : ι => H) 2 i

omit [DecidableEq ι] in
@[simp]
lemma eval_apply (i : ι) (f : Copies ι H) : eval i f = f i := rfl

omit [DecidableEq ι] in
/-- The norm is that at one site and that at the others. -/
lemma norm_sq_add_norm_pull_sq {j : κ → ι} (hj : Function.Injective j) {i₀ : ι}
    (h₀ : ∀ k, j k ≠ i₀) (h : ∀ i ≠ i₀, i ∈ Set.range j) (f : Copies ι H) :
    ‖f i₀‖ ^ 2 + ‖pull j hj f‖ ^ 2 = ‖f‖ ^ 2 := by
  classical
  have h₁ : HasSum (fun i => if i = i₀ then 0 else ‖f i‖ ^ 2) (‖pull j hj f‖ ^ 2) :=
    (hj.hasSum_iff fun i hi => if_pos (not_not.1 fun hne => hi (h i hne))).1
      ((hasSum_norm_sq (pull j hj f)).congr_fun fun k => by simp [h₀])
  exact (((hasSum_ite_eq i₀ (‖f i₀‖ ^ 2)).add h₁).congr_fun fun i => by
    split_ifs with hi <;> simp [hi]).unique (hasSum_norm_sq f)

/-- Values at one site and at the others make up a function. -/
lemma exists_eq_of_pull {j : κ → ι} (hj : Function.Injective j) {i₀ : ι} (h₀ : ∀ k, j k ≠ i₀)
    (v : H) (g : Copies κ H) : ∃ f : Copies ι H, f i₀ = v ∧ pull j hj f = g := by
  classical
  have h₁ (i : ι) (hi : i ∉ Set.range j) : Function.extend j g 0 i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hs : Summable fun i => ‖Function.extend j g 0 i‖ ^ 2 :=
    (hj.summable_iff fun i hi => by rw [h₁ i hi]; simp).1
      ((hasSum_norm_sq g).summable.congr fun k => by simp [hj.extend_apply])
  refine ⟨single i₀ v + mk _ hs, ?_, ext fun k => ?_⟩
  · show single i₀ v i₀ + Function.extend j g 0 i₀ = v
    rw [h₁ i₀ fun ⟨k, hk⟩ => h₀ k hk]
    simp [single_apply]
  · show single i₀ v (j k) + Function.extend j g 0 (j k) = g k
    simp [single_apply, h₀, hj.extend_apply]

variable {σ : ι → ι} (hσ : Function.Involutive σ)

/-- The exchange of the sites by an involution, zero at its fixed points. -/
def swap : Copies ι H →L[ℂ] Copies ι H :=
  (mulSign fun i => if σ i = i then 0 else 1).comp (pull σ hσ.injective)

@[simp]
lemma swap_apply (f : Copies ι H) (i : ι) : swap hσ f i = if σ i = i then 0 else f (σ i) := by
  show ((if σ i = i then 0 else 1 : SignType) : ℂ) • f (σ i) = _
  split_ifs <;> simp

/-- The exchange of sites is self-adjoint. -/
lemma inner_swap (f g : Copies ι H) : ⟪swap hσ f, g⟫_ℂ = ⟪f, swap hσ g⟫_ℂ := by
  refine (hasSum_inner _ _).unique
    (((hσ.toPerm.hasSum_iff).2 (hasSum_inner f (swap hσ g))).congr_fun fun i => ?_)
  simp only [Function.comp, Function.Involutive.coe_toPerm, swap_apply, hσ i, eq_comm (a := i)]
  split_ifs <;> simp

/-- A self-adjoint map applied after an exchange of sites is self-adjoint. -/
lemma isSelfAdjoint_mapC_comp_swap [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint ((mapC A).comp (swap hσ) : Copies ι H →L[ℂ] Copies ι H) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => by
    have e : mapC A (swap hσ g) = swap hσ (mapC A g) := by
      ext i
      simp only [mapC_apply, swap_apply]
      split_ifs <;> simp
    exact ((isSelfAdjoint_mapC hA).isSymmetric _ _).trans ((inner_swap hσ _ _).trans
      (congrArg (inner ℂ f) e.symm))

end Copies

end FurtherNotions

end
