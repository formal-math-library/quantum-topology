/-
The signs of gluing at the lower end of the dual height and at the upper end of the height.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Nearby
import Canon.Lemmas.FloerTheory.RectangleSigns.PushAppend
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndPatched
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndVectors
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndValues

/-!
# The turn and the signs of gluing at the infinite ends

The turn of a rectangle carries a gluing of a strip at the lower end of the dual height, up to
small changes of the vectors, forms and operators, to the gluing of the half turned strip at the
upper end of the height, the rectangle first in both.  So when orientations of the rectangles
differ by `η` and `η'` under the turn and those of the strip by `c` under the half turn, the two
signs of gluing differ by `η' η c`.

## Main results

* `FloerTheory.RectangleSigns.vertexSign_eq_of_turn`: the two signs of gluing.
* `FloerTheory.RectangleSigns.exists_flipSign`: the sign of the half turn on the strip.
-/

open scoped ComplexConjugate
open Set Filter Topology MeasureTheory
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open FloerAnalysis.StripTurn (turn turn_apply turn_mem_strip_iff)
open ContinuousLinearMap (IsFredholm)
open scoped Real ENNReal Matrix

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ} {φ φ' : Fin 4 → Fin d → ℝ} {e e' : Fin d → ℝ}

/-- **Evaluations late in the lower end of the dual height**, read at the turned points. -/
theorem exists_norm_turned_eval_sub_le (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (a : (Fin d → ℂ) →L[ℝ] ℝ) {y : ℝ × ℝ} (hy : y ∈ strip) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ T ≥ L, ((turn y).1, (turn y).2 + sideShift 1 T) ∈ puncturedStrip ({0, k} : Finset ℝ) →
      ‖(a.comp (pointEval two_lt_four four_ne_top (y.1, y.2 + sideShift (-1) (T - k / 2)))).comp
          (turnSections (d := d) hk hk').symm.toContinuousLinearMap -
        a.comp (pointEval two_lt_four four_ne_top
          ((turn y).1, (turn y).2 + sideShift 1 T))‖ ≤ δ := by
  have hk0 := pos_of_fifth_le hk
  obtain ⟨K, hK, hH⟩ := exists_norm_pointEval_sub_le (d := d) (hC := isSpaced_pair hk') two_lt_four
    four_ne_top
  set P : RectangleW d hk →L[ℝ] RectangleW d hk' :=
    (turnSections (d := d) hk hk').symm.toContinuousLinearMap
  obtain ⟨r, hr, hrδ⟩ := exists_pos_forall_mul_lt
    (mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg a) hK)
      (ContinuousLinearMap.opNorm_nonneg P)) hδ
  obtain ⟨L, hL⟩ := exists_turnStrip_near hk0 (lt_min one_pos (pow_pos hr 2))
  refine ⟨|L| + |y.2| + k + dualHeight k + 3, fun T hT hx => ?_⟩
  have hH0 := dualHeight_pos hk0
  set x : ℝ × ℝ := ((turn y).1, (turn y).2 + sideShift 1 T)
  set z : ℝ × ℝ := (y.1, y.2 + sideShift (-1) (T - k / 2))
  have hx' : x = (1 - y.1, 2 * T - y.2) := by
    simp [x, turn_apply, sideShift]
    ring
  have hz : z = (y.1, y.2 + k - 2 * T) := by
    simp [z, sideShift]
    ring
  obtain ⟨hy', -⟩ := hL x hx (by
    rw [hx']
    show L ≤ 2 * T - y.2
    linarith [le_abs_self L, le_abs_self y.2, abs_nonneg L, abs_nonneg y.2])
  set w := holoMap (turnStrip k) x
  have hd : ‖w - z‖ ≤ min 1 (r ^ 2) := by
    refine le_of_eq_of_le (congrArg norm ?_) hy'
    rw [hz, hx']
    exact Prod.ext (by simp) (by simp only [Prod.snd_sub]; ring)
  have hd2 : |w.2 - z.2| ≤ 1 := le_trans (norm_snd_le (w - z)) (hd.trans (min_le_left _ _))
  have hz2 : z.2 = y.2 + k - 2 * T := by rw [hz]
  rw [abs_le] at hd2
  have hfar : ∀ t : ℝ, t ≤ -1 → ∀ c ∈ ({0, dualHeight k} : Finset ℝ), 1 ≤ |t - c| :=
      fun t ht c hc => by
    rw [abs_of_nonpos (by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · linarith
      · rw [Finset.mem_singleton.1 hc]; linarith)]
    rcases Finset.mem_insert.1 hc with rfl | hc
    · linarith
    · rw [Finset.mem_singleton.1 hc]; linarith
  have hb := hH w (puncturedStrip_subset (mapsTo_turnStrip_puncturedStrip hk0 hx)) z
    ⟨hy.1, trivial⟩
    (hfar _ (by linarith [le_abs_self y.2, abs_nonneg L, abs_nonneg y.2]))
    (hfar _ (by linarith [le_abs_self y.2, abs_nonneg L, abs_nonneg y.2]))
  rw [show (1 : ℝ) - 2 / (4 : ℝ≥0∞).toReal = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    norm_sub_rev z w] at hb
  have hsq : √‖w - z‖ ≤ r := Real.sqrt_le_iff.2 ⟨hr.le, hd.trans (min_le_right _ _)⟩
  have heq : pointEval two_lt_four four_ne_top x =
      (pointEval (d := d) (hC := isSpaced_pair hk') two_lt_four four_ne_top w).comp P :=
    ContinuousLinearMap.ext fun ξ => by
      show rep ξ x = rep ((turnSections hk hk').symm ξ) w
      rw [← rep_turnSections (hh := hk) _ hx, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq, ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.sub_comp,
    ← ContinuousLinearMap.comp_sub]
  have hab : ‖a.comp (pointEval (d := d) (hC := isSpaced_pair hk') two_lt_four four_ne_top z -
      pointEval two_lt_four four_ne_top w)‖ ≤ ‖a‖ * (K * r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left hsq hK)) (ContinuousLinearMap.opNorm_nonneg a))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hab (ContinuousLinearMap.opNorm_nonneg P)).trans ?_)
  exact le_of_eq_of_le (by ring) (hrδ r le_rfl).le

/-- **Blocks at an infinite end**: the vectors of the rectangle themselves with their evaluations,
those of the strip inserted, with the evaluations at the moved points. -/
theorem exists_endBlocks {h : ℝ} (hh : 1 / 5 ≤ h) (σ : ℤˣ) {m n m₂ n₂ : ℕ}
    (ψ : Fin m → RectangleE d h) {x : Fin n → ℝ × ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip ({0, h} : Finset ℝ)) (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ)
    {χ : Fin m₂ → ℝ × ℝ → Fin d → ℂ} (hχ : ∀ j, χ j ∈ targetSubmodule d)
    {y : Fin n₂ → ℝ × ℝ} (hy : ∀ i, y i ∈ strip) (b : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T),
      (∀ i, ((y i).1, (y i).2 + sideShift σ T) ∈ puncturedStrip ({0, h} : Finset ℝ)) ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsBorderBlock
        (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
        (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) ψ
        (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i))) ψ
        (fun u i => a i (rep u (x i)))
        (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i))) η ∧
      (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).swap.IsBorderBlock (stripSpaces d)
        (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top) χ
        (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i)))
        (fun j => (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).cutE'
          ((stripSpaces d).tgt ⟨χ j, hχ j⟩))
        (fun u i => b i (rep u ((y i).1, (y i).2 + sideShift σ T)))
        (fun i => (b i).comp
          (pointEval two_lt_four four_ne_top ((y i).1, (y i).2 + sideShift σ T))) η := by
  obtain ⟨b₁, hb₁, L₁, hL₁⟩ := exists_isBlock_main (hC := isSpaced_pair hh) two_lt_four four_ne_top
    ψ hx a hη
  obtain ⟨b₂, hb₂, L₂, hL₂⟩ := exists_isBlock_strip (C := ({0, h} : Finset ℝ))
    (hC := isSpaced_pair hh) two_lt_four four_ne_top
    (fun j => (stripSpaces d).tgt ⟨χ j, hχ j⟩) hy b hη
  choose M hM using fun j => exists_norm_cutE_main_sub_le (hC := isSpaced_pair hh) four_ne_top
    (ψ j) hb₁
  filter_upwards [eventually_ge_atTop L₁, eventually_ge_atTop L₂,
    eventually_all.2 fun j => eventually_ge_atTop (M j),
    eventually_all.2 fun i => eventually_ge_atTop (4 * |(y i).2|)]
    with T hT₁ hT₂ hTM hTy hT hF
  have hz : ∀ i, ((y i).1, (y i).2 + sideShift σ T) ∈ puncturedStrip ({0, h} : Finset ℝ) :=
    fun i => (moved_mem_puncturedStrip le_rfl hT hF (hy i) (by linarith [hTy i])).1
  exact ⟨hz, ⟨fun _ => trivial, fun _ => trivial, fun i => ⟨_, hx i, a i, rfl⟩, fun _ _ => rfl,
      hL₁ σ T T hT₁ le_rfl hT hF _ fun j => hM j σ T T (hTM j) le_rfl hT hF⟩,
    hχ, fun _ => trivial, fun i => ⟨_, hz i, b i, rfl⟩, fun _ _ => rfl,
    hL₂ σ T T hT₂ le_rfl hT hF _ fun j =>
      le_of_eq_of_le ((congrArg norm (sub_self _)).trans norm_zero) hb₂.le⟩

variable {hk : 1 / 5 ≤ k} {hk' : 1 / 5 ≤ dualHeight k}

variable (hk) in
/-- **A framing at the height and the one carried to it from the dual height**, by evaluations. -/
theorem exists_turned_border {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hφ : IsGenericEnds φ) (hB : IsRectanglePotential (dualHeight k) φ B) :
    ∃ (m n : ℕ) (ψ : Fin m → RectangleE d k) (A : Matrix (Fin n) (Fin m) ℝ) (x : Fin n → ℝ × ℝ)
      (a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ),
      (∀ i, x i ∈ puncturedStrip ({0, k} : Finset ℝ)) ∧
      Border.IsFraming (⟨m, n, ψ, fun u i => a i (rep u (x i)), A⟩ : RectangleBorder d hk)
        (rectangleModelMap hk (turnedPotential k B)) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hk)) ∧
      Border.IsFraming (⟨m, n, fun j => (turnTarget (pos_of_fifth_le hk)).symm (ψ j),
          fun u i => a i (rep u (holoMap (turnStrip k) (x i))), A⟩ : RectangleBorder d hk')
        (rectangleModelMap hk' B) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hk')) ∧
      (operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push
          ⟨m, n, fun j => (turnTarget (pos_of_fifth_le hk)).symm (ψ j),
            fun u i => a i (rep u (holoMap (turnStrip k) (x i))), A⟩ =
        (⟨m, n, ψ, fun u i => a i (rep u (x i)), A⟩ : RectangleBorder d hk) := by
  have hk0 := pos_of_fifth_le hk
  have hBT := isRectanglePotential_turned hk0 hB
  have : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hk) 4) :=
    instCompleteRectangleW (hh := hk)
  obtain ⟨⟨m, n, ψ, Q, A⟩, hf⟩ :=
    (pointRealisation d (isSpaced_pair hk) two_lt_four four_ne_top).exists_framing
      (pointRealisation_realises _ _ (rectangleModelMap hk (turnedPotential k B)))
      (hBT.isFredholm_index (isGenericEnds_turnedEnds hφ) hk).1
  have hex : ∀ i : Fin n, ∃ x ∈ puncturedStrip ({0, k} : Finset ℝ),
      ∃ a : (Fin d → ℂ) →L[ℝ] ℝ, ∀ u : RectangleW d hk, Q u i = a (rep u x) := fun i => by
    obtain ⟨x, hx, a, ha⟩ := exists_eval_of_pointForms (hh := hk) two_lt_four four_ne_top (hf.2.1 i)
    exact ⟨x, hx, a, fun u => ha ⟨u, trivial⟩⟩
  choose x hx a ha using hex
  obtain rfl : Q = fun u i => a i (rep u (x i)) :=
    funext fun u => funext fun i => ha i u
  set C := operatorEquiv (turnSections (d := d) hk hk') (turnTarget (d := d) hk0)
  have hpush : C.push ⟨m, n, fun j => (turnTarget hk0).symm (ψ j),
      fun u i => a i (rep u (holoMap (turnStrip k) (x i))), A⟩ =
        (⟨m, n, ψ, fun u i => a i (rep u (x i)), A⟩ : RectangleBorder d hk) := by
    show (⟨m, n, fun j => turnTarget hk0 ((turnTarget hk0).symm (ψ j)), fun u i =>
      a i (rep ((turnSections hk hk').symm u) (holoMap (turnStrip k) (x i))), A⟩ :
        RectangleBorder d hk) = _
    rw [show (fun j => turnTarget hk0 ((turnTarget hk0).symm (ψ j))) = ψ from
      funext fun j => (turnTarget hk0).apply_symm_apply _,
      show (fun u i => a i (rep ((turnSections hk hk').symm u) (holoMap (turnStrip k) (x i)))) =
        fun u i => a i (rep u (x i)) from funext fun u => funext fun i => by
          rw [← rep_turnSections (hh := hk) _ (hx i), ContinuousLinearEquiv.apply_symm_apply]]
  have hfB := (C.isFraming_push_iff (fun u => rectangleModelMap_turned hB u) _).1
    (hpush ▸ isFraming_mono hf (pointForms_subset two_lt_four four_ne_top))
  exact ⟨m, n, ψ, A, x, a, hx, hf,
    ⟨hfB.1, fun i => ⟨_, mapsTo_turnStrip_puncturedStrip hk0 (hx i), a i, rfl⟩, hfB.2.2⟩, hpush⟩

/-- The matrix of two borders appended, on a vector in two blocks. -/
theorem mk_append_mulVec {U T : Type*} {m n m' n' : ℕ} (ψ : Fin m → T) (Q : U → Fin n → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (ψ' : Fin m' → T) (Q' : U → Fin n' → ℝ)
    (A' : Matrix (Fin n') (Fin m') ℝ) (p : Fin m → ℝ) (p' : Fin m' → ℝ) :
    (Border.append (⟨m, n, ψ, Q, A⟩ : Border U T) ⟨m', n', ψ', Q', A'⟩).M *ᵥ Fin.append p p' =
      Fin.append (A *ᵥ p) (A' *ᵥ p') := by
  obtain ⟨_, _, hm⟩ := append_mulVec (⟨m, n, ψ, Q, A⟩ : Border U T) ⟨m', n', ψ', Q', A'⟩ p p'
  exact hm

/-- **Patched borders and nearby ones frame alike.**  When bordered pieces are isomorphisms and
an operator is well patched from them, their borders glued and any border with nearby second
vectors and forms are framings of the whole of relative sign one. -/
theorem exists_framing_append_near {X X' W Y Y' E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m n m' n' : ℕ} {L₁ : X →L[ℝ] Y} {L₂ : X' →L[ℝ] Y'} {v : Fin m → Y}
    {ℓ : Fin n → X →L[ℝ] ℝ} {v' : Fin m' → Y'} {ℓ' : Fin n' → X' →L[ℝ] ℝ}
    {A : Matrix (Fin n) (Fin m) ℝ} {A' : Matrix (Fin n') (Fin m') ℝ}
    (eqv : (X × (Fin m → ℝ)) ≃L[ℝ] Y × (Fin n → ℝ))
    (eqv' : (X' × (Fin m' → ℝ)) ≃L[ℝ] Y' × (Fin n' → ℝ))
    (heqv : ∀ x, eqv x = bordered L₁ v ℓ A x) (heqv' : ∀ x, eqv' x = bordered L₂ v' ℓ' A' x)
    (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ η' δ : ℝ, 0 < η' ∧ η' ≤ η ∧ 0 < δ ∧
      ∀ (P : Patching X X' W Y Y' E) (L : W →L[ℝ] E), IsFredholm L → P.IsPatched L L₁ L₂ c η' →
      ∀ (eG : Fin m → E) (ℓG : Fin n → W →L[ℝ] ℝ) (eG' eD : Fin m' → E)
        (ℓG' ℓD : Fin n' → W →L[ℝ] ℝ),
        P.IsBlock v ℓ eG ℓG η' → P.swap.IsBlock v' ℓ' eG' ℓG' η' →
        (∀ j, ‖eD j - eG' j‖ ≤ δ) → (∀ i, ‖ℓD i - ℓG' i‖ ≤ δ) →
        let bK := Border.append (⟨m, n, eG, fun u i => ℓG i u, A⟩ : Border W E)
          ⟨m', n', eG', fun u i => ℓG' i u, A'⟩
        let bD := Border.append (⟨m, n, eG, fun u i => ℓG i u, A⟩ : Border W E)
          ⟨m', n', eD, fun u i => ℓD i u, A'⟩
        bK.IsFraming L ⊤ ⊤ (boundedForms W) ∧ bD.IsFraming L ⊤ ⊤ (boundedForms W) ∧
          relSign L ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) bK bD =
            1 := by
  obtain ⟨M₀, hM₀, haM, haM'⟩ : ∃ M₀ : ℝ, 0 ≤ M₀ ∧
      ‖eqv.symm.toContinuousLinearMap‖ ≤ M₀ ∧ ‖eqv'.symm.toContinuousLinearMap‖ ≤ M₀ :=
    ⟨_, (ContinuousLinearMap.opNorm_nonneg _).trans (le_max_left _ _), le_max_left _ _,
      le_max_right _ _⟩
  obtain ⟨δ, hδ, hnear⟩ := exists_framing_of_near
    (banachRealisation W E) (4 * c * c * M₀) (m + m') (n + n')
  obtain ⟨η₀, hη₀, hsmall⟩ := exists_pos_forall_mul_lt
    (K := 2 * |c| * M₀ * (1 + (m + m' : ℝ))) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min η η₀, δ, lt_min hη hη₀, min_le_left _ _, hδ,
    fun P L hL hP eG ℓG eG' eD ℓG' ℓD hb hb' hvec hform => ?_⟩
  intro bK bD
  have hsm : 2 * c * M₀ * (min η η₀ + ((m : ℝ) + m') * min η η₀) ≤ 1 / 2 := by
    refine le_of_eq_of_le ?_ (hsmall (min η η₀) (min_le_right _ _)).le
    rw [abs_of_nonneg (zero_le_one.trans hP.one_le)]
    ring
  obtain ⟨AA, hAA, hAAn⟩ := Patching.exists_inverse hP hb hb' (MG := bK.M)
    (mk_append_mulVec eG (fun u i => ℓG i u) A eG' (fun u i => ℓG' i u) A')
    eqv eqv' heqv heqv' haM haM' (lt_min hη hη₀).le (lt_min hη hη₀).le hsm
  refine hnear L L L (banachRealisation_realises L) hL (by simpa using hδ.le)
    (Fin.append eG eG') (Fin.append eG eD) (fun u => Fin.append (fun i => ℓG i u) fun i => ℓG' i u)
    (fun u => Fin.append (fun i => ℓG i u) fun i => ℓD i u) bK.M
    (fun _ => trivial) (fun _ => trivial)
    (fun i => ⟨Fin.append ℓG ℓG' i, funext fun u => ?_⟩)
    (fun i => ⟨Fin.append ℓG ℓD i, funext fun u => ?_⟩)
    (Fin.append ℓG ℓG') (Fin.append ℓG ℓD) (fun i u => ?_) (fun i u => ?_) AA hAA hAAn
    (fun j => ?_) fun i => ?_
  · induction i using Fin.addCases <;> simp
  · induction i using Fin.addCases <;> simp
  · induction i using Fin.addCases <;> simp [banachRealisation]
  · induction i using Fin.addCases <;> simp [banachRealisation]
  · induction j using Fin.addCases with
    | left j => simpa [banachRealisation] using hδ.le
    | right j => simpa [banachRealisation] using hvec j
  · induction i using Fin.addCases with
    | left i => simpa using hδ.le
    | right i => simpa using hform i

variable (hk hk') in
/-- **The two glued borders frame alike.**  When the operator of the whole at the height is patched
from framed pieces, the border of both pieces glued there and the one glued at the dual height and
carried by the turn are framings of relative sign one, for long windows. -/
theorem exists_turned_framings {m n m₂ n₂ : ℕ} {ψ : Fin m → RectangleE d k}
    {A : Matrix (Fin n) (Fin m) ℝ} {x : Fin n → ℝ × ℝ} {a : Fin n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hx : ∀ i, x i ∈ puncturedStrip ({0, k} : Finset ℝ))
    {L₁ : RectangleW d hk →L[ℝ] RectangleE d k} (hL₁ : IsFredholm L₁)
    (hf : Border.IsFraming (⟨m, n, ψ, fun u i => a i (rep u (x i)), A⟩ : RectangleBorder d hk)
      L₁ ⊤ ⊤ (pointForms d 4 (isSpaced_pair hk)))
    {χ : Fin m₂ → ℝ × ℝ → Fin d → ℂ} (hχ : ∀ j, χ j ∈ targetSubmodule d)
    {G : (ℝ × ℝ → Fin d → ℂ) → Fin n₂ → ℝ} {A₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    {y : Fin n₂ → ℝ × ℝ} (hy : ∀ i, y i ∈ strip) {b : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ}
    {D₂ : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {L₂ : FarFloer.Signs.StripW d →L[ℝ] FarFloer.Signs.StripE d}
    (hR₂ : (stripSpaces d).Realises D₂ L₂ ∧ IsFredholm L₂)
    (hg : Border.IsFraming (⟨m₂, n₂, fun j => flipOut d (χ j), G, A₂⟩ : StripBorder d) D₂
      (sectionSubmodule d) (targetSubmodule d) (stripForms d))
    (hG : ∀ i, ∀ u : sectionSubmodule d, G u i = ((b i).comp (pointEval (d := d)
      (hC := isSpaced_empty) two_lt_four four_ne_top (turn (y i)))) ((stripSpaces d).emb u))
    (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ η' > 0, η' ≤ η ∧ ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, k} : Finset ℝ) T)
      (hT' : 4 ≤ T - k / 2) (hF' : IsFarBelow ({0, dualHeight k} : Finset ℝ) (T - k / 2))
      (L : RectangleW d hk →L[ℝ] RectangleE d k), IsFredholm L →
      (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).IsPatched L L₁ L₂ c η' →
      let bK := Border.append (⟨m, n, ψ, fun u i => a i (rep u (x i)), A⟩ : RectangleBorder d hk)
        ⟨m₂, n₂, fun j => (endPatching d 4 1 (isSpaced_pair hk) le_rfl hT hF).cutE'
            ((stripSpaces d).tgt ⟨flipOut d (χ j), hg.1 j⟩),
          fun u i => b i (rep u ((turn (y i)).1, (turn (y i)).2 + sideShift 1 T)), A₂⟩
      let bD := Border.append (⟨m, n, ψ, fun u i => a i (rep u (x i)), A⟩ : RectangleBorder d hk)
        ((operatorEquiv (turnSections (d := d) hk hk')
            (turnTarget (d := d) (pos_of_fifth_le hk))).push
          ⟨m₂, n₂, fun j => (endPatching d 4 (-1) (isSpaced_pair hk') le_rfl hT' hF').cutE'
              ((stripSpaces d).tgt ⟨χ j, hχ j⟩),
            fun u i => b i (rep u ((y i).1, (y i).2 + sideShift (-1) (T - k / 2))), A₂⟩)
      IsRectangleFraming bK L ∧ IsRectangleFraming bD L ∧
        relSign L ((⊤ : Submodule ℝ (RectangleW d hk)) : Set (RectangleW d hk))
          (⊤ : Submodule ℝ (RectangleE d k)) (boundedForms (RectangleW d hk)) bK bD = 1 := by
  have : CompleteSpace ↥(PuncturedSections d (isSpaced_pair hk) 4) :=
    instCompleteRectangleW (hh := hk)
  let R₁ := pointRealisation d (isSpaced_pair hk) two_lt_four four_ne_top
  obtain ⟨eqv, heqv⟩ := exists_equiv_of_isFraming R₁ (pointRealisation_realises _ _ _) hL₁ hf
    (ℓ := fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i))) fun _ _ => rfl
  obtain ⟨eqv', heqv'⟩ := exists_equiv_of_isFraming (stripSpaces d) hR₂.1 hR₂.2 hg
    (ℓ := fun i => (b i).comp (pointEval two_lt_four four_ne_top (turn (y i)))) hG
  obtain ⟨η', δ, hη', hη'η, hδ, hgen⟩ := exists_framing_append_near (W := RectangleW d hk)
    (E := RectangleE d k) eqv eqv' heqv heqv' c hη
  choose M hM using fun j => exists_norm_turned_cutE_flip_le hk hk'
    ⟨χ j, hχ j⟩ ⟨flipOut d (χ j), hg.1 j⟩ rfl hδ
  choose M' hM' using fun i => exists_norm_turned_eval_sub_le hk hk' (b i) (hy i) hδ
  refine ⟨η', hη', hη'η, ?_⟩
  filter_upwards [exists_endBlocks hk 1 ψ hx a (χ := fun j => flipOut d (χ j)) hg.1
      (y := fun i => turn (y i)) (fun i => turn_mem_strip_iff.2 (hy i)) b hη',
    eventually_all.2 fun j => eventually_ge_atTop (M j),
    eventually_all.2 fun i => eventually_ge_atTop (M' i)]
    with T hblocks hTM hTM' hT hF hT' hF' L hL hP
  obtain ⟨hz, hbm, hbs⟩ := hblocks hT hF
  exact hgen _ L hL hP ψ (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i))) _ _ _ _
    hbm.block hbs.block (fun j => hM j T (hTM j) hT hF hT' hF')
    fun i => hM' i T (hTM' i) (hz i)

variable {s s' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
  {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hk' → ℤ}
  {sgnK sgnK' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hk → ℤ}
  {η η' c κ κ' : ℤ}

/-- An orientation read on a border near one carried from the dual height. -/
theorem sign_eq_of_relSign {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK' : IsRectangleModelSign hk (turnedEnds φ') sgnK')
    (hrel' : ∀ B f, IsRectanglePotential (dualHeight k) φ' B →
      IsRectangleFraming f (rectangleModelMap hk' B) → sgnK' (turnedPotential k B)
        ((operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push f) =
          η' * sgn' B f)
    (hW : IsRectanglePotential (dualHeight k) φ' W) {f g : RectangleBorder d hk'}
    {fK bK : RectangleBorder d hk}
    (hp : (operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push f = fK)
    (hbK : IsRectangleFraming bK (rectangleModelMap hk (turnedPotential k W)))
    (hbD : IsRectangleFraming (fK.append ((operatorEquiv (turnSections hk hk')
        (turnTarget (pos_of_fifth_le hk))).push g))
      (rectangleModelMap hk (turnedPotential k W)))
    (hr : relSign (rectangleModelMap hk (turnedPotential k W))
      ((⊤ : Submodule ℝ (RectangleW d hk)) : Set (RectangleW d hk))
      (⊤ : Submodule ℝ (RectangleE d k)) (boundedForms (RectangleW d hk)) bK
        (fK.append ((operatorEquiv (turnSections hk hk')
          (turnTarget (pos_of_fifth_le hk))).push g)) = 1) :
    sgnK' (turnedPotential k W) bK = η' * sgn' W (f.append g) := by
  subst hp
  set C := operatorEquiv (turnSections (d := d) hk hk') (turnTarget (d := d) (pos_of_fifth_le hk))
  rw [← borderEquiv_push_append C] at hbD hr
  have e := hrel' W _ hW ((C.isFraming_push_iff (fun u => rectangleModelMap_turned hW u) _).1 hbD)
  rw [hK'.mul_relSign _ bK _ (isRectanglePotential_turned (pos_of_fifth_le hk) hW) hbK hbD, hr,
    mul_one] at e
  exact e

/-- **The turn intertwines the signs of gluing at the two infinite ends**: the sign at the upper
end of the height for the turned ends is that at the lower end of the dual height times the signs
of the turn on the two rectangles and of the half turn on the strip. -/
theorem vertexSign_eq_of_turn (hφ : IsGenericEnds φ) (hφ' : IsGenericEnds φ')
    (he : IsGluedEnds (-1) φ φ' e e') (hB : ∃ B, IsRectanglePotential (dualHeight k) φ B)
    (hB' : ∃ B, IsRectanglePotential (dualHeight k) φ' B)
    (hK' : IsRectangleModelSign hk (turnedEnds φ') sgnK')
    (hrel : ∀ B f, IsRectanglePotential (dualHeight k) φ B →
      IsRectangleFraming f (rectangleModelMap hk' B) → sgnK (turnedPotential k B)
        ((operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push f) =
          η * sgn B f)
    (hrel' : ∀ B f, IsRectanglePotential (dualHeight k) φ' B →
      IsRectangleFraming f (rectangleModelMap hk' B) → sgnK' (turnedPotential k B)
        ((operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push f) =
          η' * sgn' B f)
    (hflip : ∀ S g, IsPotential e e' S → IsModelFraming g S →
      s' (flipField S) (g.transport (flipOut d) (flipBack d)) = c * s S g)
    (h : IsVertexSign (-1) hk' φ φ' e e' s sgn sgn' κ)
    (h' : IsVertexSign 1 hk (turnedEnds φ) (turnedEnds φ') (-e') (-e) s' sgnK sgnK' κ') :
    κ' = η' * η * c * κ := by
  have hk0 := pos_of_fifth_le hk
  have hH0 : (0 : ℝ) ≤ dualHeight k := (dualHeight_pos hk0).le
  obtain ⟨hge, hge'⟩ := he.isGeneric hφ hφ'
  obtain ⟨B, hBp, hst⟩ := exists_static_rectanglePotential hB.choose_spec hH0 (-1)
  obtain ⟨S, hS, hSs⟩ := exists_static_potential e e'
  have hBT := isRectanglePotential_turned hk0 hBp
  have hST := isPotential_flip hS
  have hR₂ := realises_stripModelMap (isGeneric_neg hge') (isGeneric_neg hge) hST
  obtain ⟨m, n, ψ, A, x, a, hx, hfK, hf, hpush⟩ := exists_turned_border hk (hk' := hk') hφ hBp
  obtain ⟨⟨m₂, n₂, χ, G, A₂⟩, hg⟩ := (stripSpaces d).exists_framing
    (realises_stripModelMap hge hge' hS).1 (realises_stripModelMap hge hge' hS).2
  have hey : ∀ i : Fin n₂, ∃ y ∈ strip, ∃ b : (Fin d → ℂ) →L[ℝ] ℝ, ∀ u : sectionSubmodule d,
      G u i = b (rep ((stripSpaces d).emb u) y) := fun i =>
    exists_eval_of_stripForms (d := d) two_lt_four four_ne_top (hg.2.1 i)
  choose y hy b hb using hey
  have hgT : Border.IsFraming (⟨m₂, n₂, fun j => flipOut d (χ j), fun u => G (flipBack d u), A₂⟩ :
      StripBorder d) (modelOperator (flipField S)) (sectionSubmodule d)
      (targetSubmodule d) (stripForms d) :=
    (flipChange d).isFraming
      ⟨((Orientation.stripModel d).realises _ _ _ hge hge' hS).isLinearMap,
        fun u hu => ((Orientation.stripModel d).realises _ _ _ hge hge' hS).mapsTo ⟨u, hu⟩,
        fun u hu => modelOperator_flip hu⟩ hg
  have hGT : ∀ i, ∀ u : sectionSubmodule d, G (flipBack d (u : ℝ × ℝ → Fin d → ℂ)) i = ((b i).comp
      (pointEval two_lt_four four_ne_top (turn (y i)))) ((stripSpaces d).emb u) := fun i u =>
    ((hb i ⟨_, flipBack_mem_stripSections u.2⟩).trans (congrArg (b i)
      (rep_spacedStrip_emb two_lt_four four_ne_top _ (hy i)))).trans (congrArg (b i)
      (rep_spacedStrip_emb two_lt_four four_ne_top u (turn_mem_strip_iff.2 (hy i))).symm)
  obtain ⟨cd, hcd⟩ := exists_isPatched_endGlueField (hh := hk') he hBp hst hS hSs
  obtain ⟨cK, hcK⟩ := exists_isPatched_turned hk he hBp
    (fun x hx => by simpa [endIndex] using hst x (by simpa using hx)) hS hSs
  obtain ⟨ηd, hηd, Hd⟩ := h B S hBp hS _ _ hf hg
    (fun i => (a i).comp (pointEval two_lt_four four_ne_top (holoMap (turnStrip k) (x i))))
    (fun i => (b i).comp (pointEval two_lt_four four_ne_top (y i))) (fun _ _ => rfl) hb cd
  obtain ⟨ηK, hηK, HK⟩ := h' _ _ hBT hST _ _ hfK hgT
    (fun i => (a i).comp (pointEval two_lt_four four_ne_top (x i)))
    (fun i => (b i).comp (pointEval two_lt_four four_ne_top (turn (y i)))) (fun _ _ => rfl) hGT cK
  obtain ⟨η₁, hη₁, hη₁K, hfr⟩ := exists_turned_framings hk hk' hx
    (hBT.isFredholm_index (isGenericEnds_turnedEnds hφ) hk).1 hfK hg.1 hy hR₂ hgT hGT cK hηK
  obtain ⟨LW, hLW⟩ := exists_isRectanglePotential_endGlueField hH0 hB'.choose_spec he hS hSs
  have hshift : Tendsto (fun T : ℝ => T - k / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  obtain ⟨T, ⟨HdT, hcdT, hLT, hblD⟩, HKT, hcKT, hfrT, hblK, hT, hT', hF, hF'⟩ :=
    ((hshift.eventually (Hd.and ((hcd ηd hηd).and ((eventually_ge_atTop LW).and
      (exists_endBlocks hk' (-1) (fun j => (turnTarget hk0).symm (ψ j))
        (fun i => mapsTo_turnStrip_puncturedStrip hk0 (hx i)) a hg.1 hy b hηd))))).and
    (HK.and ((hcK η₁ hη₁).and (hfr.and ((exists_endBlocks hk 1 ψ hx a
        (χ := fun j => flipOut d (χ j)) hgT.1 (y := fun i => turn (y i))
        (fun i => turn_mem_strip_iff.2 (hy i)) b hηK).and
      ((eventually_ge_atTop 4).and ((hshift.eventually (eventually_ge_atTop 4)).and
        ((eventually_isFarBelow ({0, k} : Finset ℝ)).and
          (hshift.eventually (eventually_isFarBelow ({0, dualHeight k} : Finset ℝ))))))))))).exists
  have hW := hLW _ hLT B hBp
  have hWT := isRectanglePotential_turned hk0 hW
  obtain ⟨-, hKm, hKs⟩ := hblK hT hF
  obtain ⟨-, hDm, hDs⟩ := hblD hT' hF'
  obtain ⟨hfrK, hfrD, hrs⟩ := hfrT hT hF hT' hF' _
    (hWT.isFredholm_index (isGenericEnds_turnedEnds hφ') hk).1 (hcKT hT hF hW)
  have hvK := HKT hT hF _ hWT (isPatched_mono_const (hcKT hT hF hW) le_rfl hη₁K) _ _ _ _ _ _
    hKm hKs
  have hvD := HdT hT' hF' _ hW (hcdT _ le_rfl hT' hF' hW) _ _ _ _ _ _ hDm hDs
  have e₁ := sign_eq_of_relSign hK' hrel' hW hpush hfrK hfrD hrs
  have e₂ := (congrArg (sgnK (turnedPotential k B)) hpush).symm.trans
    (hrel B _ hBp ⟨hf.1, fun i => pointForms_subset two_lt_four four_ne_top (hf.2.1 i), hf.2.2⟩)
  have e₃ : s' (flipField S) ⟨m₂, n₂, fun j => flipOut d (χ j), fun u => G (flipBack d u), A₂⟩ =
      c * s S ⟨m₂, n₂, χ, G, A₂⟩ := hflip S _ hS hg
  have alg : ∀ {p A B D A' B' D' : ℤ}, A = η' * A' → B = η * B' → D = c * D' →
      A * (p * (B * D)) = η' * η * c * (A' * (p * (B' * D'))) := by
    rintro p A B D A' B' D' rfl rfl rfl
    ring
  exact hvK.symm.trans ((alg e₁ e₂ e₃).trans (congrArg (η' * η * c * ·) hvD))

/-- **The sign of the half turn on the strip.** -/
theorem exists_flipSign (hge : IsGeneric e) (hge' : IsGeneric e') (hs : IsModelSign e e' s)
    (hs' : IsModelSign (-e') (-e) s') :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ S g, IsPotential e e' S → IsModelFraming g S →
      s' (flipField S) (g.transport (flipOut d) (flipBack d)) = c * s S g :=
  hs.exists_eq_mul (stripModel d) hge hge' (isModelSign_flip hge hge' hs')

end FloerTheory.RectangleSigns

end
