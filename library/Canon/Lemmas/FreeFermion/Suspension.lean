import Canon.Lemmas.FreeFermion.LocalizerHom

/-!
# The suspension maps

For signs `e` of the generators, `beta` sends a pair for the data with one generator more to the
pair of its suspensions on `X × [-1, 1]`, and `alpha` closes a pair on `X × [-1, 1]` to a pair
of loops and takes the spectral localizer.
-/

namespace FreeFermion

open Matrix
open scoped unitInterval

variable {G : Symm} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {τ : G.ι → C(X, X)}
  {τ' : G.ι → C(X', X')} {Y : Set X} {Y' : Set X'} {e : G.ι → ℤˣ}
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The suspension interval. -/
abbrev SI : Type := ↥(Set.Icc (-1 : ℝ) 1)

/-- A sign acts on the interval by multiplication. -/
noncomputable def siAct (e : ℤˣ) : C(SI, SI) :=
  ⟨fun t => ⟨((e : ℤ) : ℝ) * t, by
    have := t.2
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp <;> constructor <;> linarith [this.1, this.2]⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

/-- The action on a suspension. -/
noncomputable def suspAct (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) : G.ι → C(X × SI, X × SI) :=
  fun i => (τ i).prodMap (siAct (e i))

/-- The set collapsed in a suspension. -/
def suspSet (Y : Set X) : Set (X × SI) := {p | p.1 ∈ Y ∨ |(p.2 : ℝ)| = 1}

/-- The old generators of a representation of the extended data. -/
def Rep.forget (R : Rep (G.ext e) n) : Rep G n where
  U i := R.U (some i)
  unitary i := R.unitary (some i)
  sq_mul i := by simpa using R.sq_mul (some i)
  comm i j := by simpa using R.comm (some i) (some j)

/-- The new generator of the extended data. -/
def Rep.gam (R : Rep (G.ext e) n) : Matrix n n ℂ := R.U none

/-- The new generator squares to one. -/
lemma Rep.gam_mul_self (R : Rep (G.ext e) n) : R.gam * R.gam = 1 := by
  simpa [Rep.gam] using R.sq_mul none

/-- The new generator is Hermitian. -/
lemma Rep.gam_herm (R : Rep (G.ext e) n) : R.gam.IsHermitian :=
  left_inv_eq_right_inv (R.unitary none) R.gam_mul_self

/-- The exchange of the new generator with an old one. -/
lemma Rep.forget_gam (R : Rep (G.ext e) n) (i : G.ι) :
    (R.forget).U i * cj (G.anti i) R.gam = sgn (G.c i * e i) • (R.gam * (R.forget).U i) := by
  simpa [Rep.gam, Rep.forget] using R.comm (some i) none

/-- A Hamiltonian of the extended data anticommutes with the new generator. -/
lemma IsHam.gam_anticomm {R : Rep (G.ext e) n} {H : X → Matrix n n ℂ}
    (h : IsHam R (extAct e τ) H) (x : X) : R.gam * H x = -(H x * R.gam) := by
  have := h.equiv none x
  simpa [EquivAt, Rep.gam, extAct] using this

/-- `M + b Γ` is invertible if `Γ` is an involution anticommuting with `M` and `b ≠ 0` or `M` is
invertible. -/
lemma isUnit_add_smul {M P : Matrix n n ℂ} (hM : M.IsHermitian) (hPP : P * P = 1)
    (hanti : P * M = -(M * P)) {b : ℝ} (h : b ≠ 0 ∨ IsUnit M) : IsUnit (M + (b : ℂ) • P) := by
  by_cases hb : b = 0
  · simp only [hb, Complex.ofReal_zero, zero_smul, add_zero]
    exact h.resolve_left (not_not.2 hb)
  refine isUnit_of_injective fun v hv => ?_
  have hsq : (M + (b : ℂ) • P) * (M + (b : ℂ) • P) = M * M + ((b ^ 2 : ℝ) : ℂ) • 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hPP, hanti,
      smul_smul, smul_neg]
    push_cast
    module
  have h1 : (M * M + ((b ^ 2 : ℝ) : ℂ) • 1) *ᵥ v = 0 := by
    rw [← hsq, ← mulVec_mulVec, hv, mulVec_zero]
  have h2 := congrArg (fun w => star v ⬝ᵥ w) h1
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_zero, ← mulVec_mulVec] at h2
  have e1 : star v ⬝ᵥ M *ᵥ M *ᵥ v = star (M *ᵥ v) ⬝ᵥ M *ᵥ v := by
    rw [star_mulVec, hM.eq, dotProduct_mulVec]
  have sq : ∀ w : n → ℂ, star w ⬝ᵥ w = ((nrm w ^ 2 : ℝ) : ℂ) := fun w => by
    rw [nrm_sq]; push_cast
    exact Finset.sum_congr rfl fun i _ => by simpa [mul_comm] using Complex.conj_mul' (w i)
  rw [e1, sq, sq, smul_eq_mul] at h2
  have h3 : nrm (M *ᵥ v) ^ 2 + b ^ 2 * nrm v ^ 2 = 0 := by exact_mod_cast h2
  refine nrm_eq_zero.1 (sq_eq_zero_iff.1 ?_)
  have hb2 : 0 < b ^ 2 := by positivity
  nlinarith [sq_nonneg (nrm (M *ᵥ v)), sq_nonneg (nrm v)]

/-- The suspension of a Hamiltonian. -/
noncomputable def suspHam (R : Rep (G.ext e) n) (H : X → Matrix n n ℂ) (p : X × SI) :
    Matrix n n ℂ :=
  (Real.sqrt (1 - (p.2 : ℝ) ^ 2) : ℂ) • H p.1 + ((p.2 : ℝ) : ℂ) • R.gam

/-- The suspension of a Hamiltonian is a Hamiltonian for the old data. -/
lemma isHam_suspHam {R : Rep (G.ext e) n} {H : X → Matrix n n ℂ} (h : IsHam R (extAct e τ) H) :
    IsHam R.forget (suspAct τ e) (suspHam R H) where
  continuous := by
    have hc := h.continuous
    unfold suspHam
    fun_prop
  herm p := (Phases.isHermitian_real_smul _ (h.herm _)).add
    (Phases.isHermitian_real_smul _ R.gam_herm)
  unit p := by
    refine isUnit_add_smul (Phases.isHermitian_real_smul _ (h.herm _)) R.gam_mul_self ?_ ?_
    · rw [Matrix.mul_smul, Matrix.smul_mul, h.gam_anticomm, smul_neg]
    · rcases eq_or_ne (p.2 : ℝ) 0 with h0 | h0
      · right; simpa [h0] using h.unit p.1
      · exact Or.inl h0
  equiv i p := by
    have ha := h.equiv (some i) p.1
    simp only [EquivAt, extAct, Option.elim, Symm.ext_anti, Symm.ext_c] at ha
    simp only [EquivAt, suspHam, suspAct, cj_add, cj_real_smul, Matrix.mul_add, Matrix.mul_smul,
      ContinuousMap.prodMap_apply, Prod.map_fst, Prod.map_snd, R.forget_gam, Matrix.add_mul,
      Matrix.smul_mul]
    rw [show R.forget.U i * cj (G.anti i) (H p.1) = _ from ha]
    rcases Int.units_eq_one_or (e i) with he | he <;>
      rcases Int.units_eq_one_or (G.c i) with hc | hc <;>
      simp [siAct, he, hc, Rep.forget] <;> module

/-- The pair of suspensions. -/
noncomputable def suspData (d : Data (G.ext e) (extAct e τ) Y n) :
    Data G (suspAct τ e) (suspSet Y) n where
  rep := d.rep.forget
  H := suspHam d.rep d.H
  H₀ := suspHam d.rep d.H₀
  ham := isHam_suspHam d.ham
  ham₀ := isHam_suspHam d.ham₀
  eqOn p hp := by
    rcases hp with hp | hp
    · simp only [suspHam, d.eqOn hp]
    · have : (p.2 : ℝ) ^ 2 = 1 := by rw [← sq_abs, hp, one_pow]
      simp [suspHam, this]

/-- The suspension homomorphism. -/
noncomputable def beta (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X) :
    Phases (G.ext e) (extAct e τ) Y →+ Phases G (suspAct τ e) (suspSet Y) :=
  Phases.lift (fun d => Phases.cls (suspData d))
    (fun {k l} _ _ _ _ {d d'} W h => by
      have hg : W * d'.rep.gam = d.rep.gam * W := by simpa [Rep.gam] using h.rep none
      refine Phases.cls_iso (W := W)
        ⟨h.isometry, h.coisometry, fun i => h.rep (some i), fun p => ?_, fun p => ?_⟩ <;>
        simp [suspData, suspHam, Matrix.mul_add, Matrix.add_mul, h.ham, h.ham₀, hg])
    (fun d h => Phases.cls_eq_zero _ (by simp [suspData, h]))
    (fun {k l} _ _ _ _ d d' => by
      rw [← Phases.cls_sum]
      refine Phases.cls_iso (W := 1) ⟨by simp, by simp, fun i => ?_, fun p => ?_, fun p => ?_⟩ <;>
        simp [suspData, suspHam, Rep.forget, Rep.gam, Rep.sum, fromBlocks_smul, fromBlocks_add])
    (fun {k} _ _ P => by
      let shuffle : C((X × SI) × I, (X × I) × SI) :=
        ⟨fun p => ((p.1.1, p.2), p.1.2), by fun_prop⟩
      let P' : Data (G.ext e) (extAct e (cylinderAct τ)) (Y ×ˢ Set.univ) k :=
        have hact : cylinderAct (extAct e τ) = extAct e (cylinderAct τ) := by
          funext i; cases i <;> ext p <;> rfl
        ⟨P.rep, P.H, P.H₀, hact ▸ P.ham, hact ▸ P.ham₀, P.eqOn⟩
      exact Phases.cls_homotopy ((suspData P').comap shuffle
        ⟨fun _ _ => rfl, fun p hp => hp.1.imp (fun h => ⟨h, trivial⟩) id⟩))

/-- The suspension of a class. -/
lemma beta_cls (d : Data (G.ext e) (extAct e τ) Y n) :
    beta G τ e Y (Phases.cls d) = Phases.cls (suspData d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- The imaginary part of a point of the circle lies in the suspension interval. -/
lemma im_mem_Icc (z : Circle) : (z : ℂ).im ∈ Set.Icc (-1 : ℝ) 1 := by
  have := Complex.abs_im_le_norm (z : ℂ)
  rwa [Circle.norm_coe, abs_le] at this

/-- The imaginary part, as a map to the suspension interval. -/
noncomputable def imSI : C(Circle, SI) :=
  ⟨fun z => ⟨(z : ℂ).im, im_mem_Icc z⟩,
    (Complex.continuous_im.comp continuous_subtype_val).subtype_mk im_mem_Icc⟩

/-- The value of the imaginary part map. -/
@[simp] lemma imSI_coe (z : Circle) : (imSI z : ℝ) = (z : ℂ).im := rfl

/-- The sign action commutes with taking the imaginary part. -/
lemma imSI_circAct (u : ℤˣ) (z : Circle) : imSI (circAct u z) = siAct u (imSI z) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    · apply Subtype.ext
      simp [circAct, siAct, Complex.inv_im]

/-- The real part is unchanged by the sign action. -/
lemma re_circAct (u : ℤˣ) (z : Circle) : (circAct u z : ℂ).re = (z : ℂ).re := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [circAct, Complex.inv_re]

/-- A pair on the suspension, closed to a loop: the Hamiltonian on the right half of the circle
and the reference on the left half. -/
noncomputable def foldHam (H H₀ : X × SI → Matrix n n ℂ) (p : X × Circle) : Matrix n n ℂ :=
  if 0 ≤ (p.2 : ℂ).re then H (p.1, imSI p.2) else H₀ (p.1, imSI p.2)

/-- The loop of a pair on the suspension is a Hamiltonian. -/
lemma isHam_foldHam {R : Rep G n} {H H₀ : X × SI → Matrix n n ℂ}
    (h : IsHam R (suspAct τ e) H) (h₀ : IsHam R (suspAct τ e) H₀)
    (heq : Set.EqOn H H₀ (suspSet Y)) : IsHam R (loopAct τ e) (foldHam H H₀) where
  continuous := by
    have hre : Continuous fun p : X × Circle => (p.2 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.if_le (h.continuous.comp (continuous_fst.prodMk
      (imSI.continuous.comp continuous_snd))) (h₀.continuous.comp (continuous_fst.prodMk
      (imSI.continuous.comp continuous_snd))) continuous_const hre fun p hp => heq (Or.inr ?_)
    have hn := Complex.normSq_eq_norm_sq (p.2 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, ← hp] at hn
    have : (p.2 : ℂ).im ^ 2 = 1 := by nlinarith
    simpa using abs_eq (zero_le_one' ℝ) |>.2 (sq_eq_one_iff.1 this)
  herm p := by
    unfold foldHam
    split_ifs
    · exact h.herm _
    · exact h₀.herm _
  unit p := by
    unfold foldHam
    split_ifs
    · exact h.unit _
    · exact h₀.unit _
  equiv i p := by
    simp only [foldHam, loopAct, ContinuousMap.prodMap_apply, Prod.map_fst, Prod.map_snd,
      re_circAct, imSI_circAct]
    split_ifs
    · exact h.equiv i (p.1, imSI p.2)
    · exact h₀.equiv i (p.1, imSI p.2)

/-- The pair of loops of a pair on the suspension. -/
noncomputable def foldData (d : Data G (suspAct τ e) (suspSet Y) n) :
    Data G (loopAct τ e) (Y ×ˢ Set.univ) n where
  rep := d.rep
  H := foldHam d.H d.H₀
  H₀ := foldHam d.H₀ d.H₀
  ham := isHam_foldHam d.ham d.ham₀ d.eqOn
  ham₀ := isHam_foldHam d.ham₀ d.ham₀ (Set.eqOn_refl _ (suspSet Y))
  eqOn p hp := by
    have := d.eqOn (x := (p.1, imSI p.2)) (Or.inl hp.1)
    simp [foldHam, this]

/-- The homomorphism closing a pair to loops. -/
noncomputable def fold (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ) (Y : Set X) :
    Phases G (suspAct τ e) (suspSet Y) →+ Phases G (loopAct τ e) (Y ×ˢ Set.univ) :=
  Phases.lift (fun d => Phases.cls (foldData d))
    (fun {k l} _ _ _ _ {d d'} W h => by
      refine Phases.cls_iso (W := W)
        ⟨h.isometry, h.coisometry, h.rep, fun p => ?_, fun p => ?_⟩ <;>
        simp only [foldData, foldHam] <;> split_ifs <;> simp [h.ham, h.ham₀])
    (fun d h => Phases.cls_eq_zero _ (by simp [foldData, h]))
    (fun {k l} _ _ _ _ d d' => by
      rw [← Phases.cls_sum]
      refine Phases.cls_iso (W := 1) ⟨by simp, by simp, fun i => ?_, fun p => ?_, fun p => ?_⟩ <;>
        simp [foldData, foldHam] <;> split_ifs <;> rfl)
    (fun {k} _ _ P => by
      let shuffle : C((X × Circle) × I, (X × I) × Circle) :=
        ⟨fun p => ((p.1.1, p.2), p.1.2), by fun_prop⟩
      let sh : C((X × I) × SI, (X × SI) × I) := ⟨fun p => ((p.1.1, p.2), p.1.2), by fun_prop⟩
      exact Phases.cls_homotopy ((foldData (Y := Y ×ˢ Set.univ) (τ := cylinderAct τ) (e := e)
        (P.comap sh ⟨fun _ _ => rfl, fun p hp => ⟨hp.imp (fun h => h.1) id, trivial⟩⟩)).comap
          shuffle ⟨fun _ _ => rfl, fun p hp => ⟨⟨hp.1.1, trivial⟩, trivial⟩⟩))

/-- The loops of a class. -/
lemma fold_cls (d : Data G (suspAct τ e) (suspSet Y) n) :
    fold G τ e Y (Phases.cls d) = Phases.cls (foldData d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- The inverse of the suspension: close to loops and take the spectral localizer. -/
noncomputable def alpha [CompactSpace X] (G : Symm) (τ : G.ι → C(X, X)) (e : G.ι → ℤˣ)
    (Y : Set X) : Phases G (suspAct τ e) (suspSet Y) →+ Phases (G.ext e) (extAct e τ) Y :=
  (loc G τ e Y).comp (fold G τ e Y)

/-- The inverse suspension of a class. -/
lemma alpha_cls [CompactSpace X] (d : Data G (suspAct τ e) (suspSet Y) n) :
    alpha G τ e Y (Phases.cls d) = locClass (foldData d) := by
  rw [alpha, AddMonoidHom.comp_apply, fold_cls, loc_cls]

end FreeFermion
