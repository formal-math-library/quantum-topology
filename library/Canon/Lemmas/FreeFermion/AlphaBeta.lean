import Canon.Lemmas.FreeFermion.SpinShape
import Canon.Lemmas.FreeFermion.DegreeOne

/-!
# The loop of a suspension gives back the pair

The localizer of the loop of a suspended pair deforms to the chain of two-level blocks, and this to
the pair itself next to blocks shared with the reference: `α ∘ β = 1`.
-/

namespace FreeFermion

open Matrix Finset Filter Topology
open scoped unitInterval Kronecker

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {e : G.ι → ℤˣ} {n : Type} [Fintype n] [DecidableEq n]

/-- The representation in the spin eigenbasis. -/
noncomputable def spinRep (R : Rep (G.ext e) n) (j : ℕ) : Rep (G.ext e) (SpinIdx n j) :=
  ((R.forget.onSites e j).double e).restrict (spinChange R j) (spinChange_isometry R j)
    (spinRepU R j) (spinChange_rep R j)

/-- The chain along the scaling path is a Hamiltonian on the cylinder. -/
lemma isHam_spinPath {R : Rep (G.ext e) n} {A B : X → Matrix n n ℂ}
    (hA : IsHam R (extAct e τ) A) (hB : IsHam R (extAct e τ) B) {j : ℕ} (hj : 0 < j) {C : ℝ}
    (hC : ∀ x v, nrm ((B x - A x) *ᵥ v) ≤ C * nrm v) (hCj : C ^ 2 < 32 * j) :
    IsHam (spinRep R j) (cylinderAct (extAct e τ))
      fun p => spinPath R j (A p.1) (B p.1) (1 - p.2) := by
  rw [← extAct_cylinderAct]
  have hfst : ∀ (i : (G.ext e).ι) (p : X × I),
      (⟨Prod.fst, continuous_fst⟩ : C(X × I, X)) (extAct e (cylinderAct τ) i p) =
        extAct e τ i ((⟨Prod.fst, continuous_fst⟩ : C(X × I, X)) p) := fun i p => by
    cases i <;> rfl
  refine isHam_spinOp (hA.comp _ hfst) (hB.comp _ hfst) ?_ (fun i p => ⟨rfl, rfl, rfl, rfl⟩)
    (S := spinRep R j) (fun g => rfl) fun p => ?_
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · refine continuous_pi fun k => ?_
      unfold endScale
      split_ifs <;> fun_prop
  · exact isUnit_spinPath hj (hA.herm _) (hB.herm _) (hA.unit _) (hB.unit _)
      (hA.gam_anticomm _) (hB.gam_anticomm _) (hC _) hCj
      (by nlinarith [p.2.2.1, p.2.2.2] : (1 - (p.2 : ℝ)) ^ 2 ≤ 1)

/-- The position of the pair in the chain. -/
def spinStart (n : Type) (j : ℕ) (a : n) : SpinIdx n j := Sum.inl (a, 0)

/-- The chain at the end of the path is split at the first basis vector. -/
lemma isSplit_spinPath_zero (R : Rep (G.ext e) n) (j : ℕ) (A B : Matrix n n ℂ) :
    IsSplit (Set.range (spinStart n j)) (spinPath R j A B 0) := by
  intro p q hpq
  rcases p with ⟨s, k⟩ | ⟨s, k⟩ <;> rcases q with ⟨t, l⟩ | ⟨t, l⟩ <;>
    simp only [spinStart, Set.mem_range, Sum.inl.injEq, Prod.mk.injEq, exists_eq_left,
      exists_false, reduceCtorEq, not_false_eq_true, iff_true, false_iff,
      not_not] at hpq <;>
    simp only [spinPath, spinOp, blockComb, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, Matrix.add_apply, Matrix.smul_apply,
      kroneckerMap_apply, diagonal_apply, conjTranspose_apply, stepUp, of_apply, smul_eq_mul]
  · by_cases hkl : k = l
    · subst hkl; exact absurd hpq iff_not_self
    · simp [hkl]
  · subst hpq; simp
  · subst hpq; simp

/-- The chain at the end of the path agrees, off the first basis vector, with the reference's. -/
lemma spinPath_zero_eq (R : Rep (G.ext e) n) {j : ℕ} (hj : 0 < j) (A B : Matrix n n ℂ)
    {p q : SpinIdx n j} (hp : p ∉ Set.range (spinStart n j)) :
    spinPath R j A B 0 p q = spinPath R j B B 0 p q := by
  rcases p with ⟨s, k⟩ | ⟨s, k⟩ <;> rcases q with ⟨t, l⟩ | ⟨t, l⟩ <;>
    simp only [spinPath, spinOp, blockComb, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply, kroneckerMap_apply, diagonal_apply]
  · have : k ≠ 0 := fun h => hp ⟨s, by rw [h]; rfl⟩
    by_cases hkl : k = l
    · simp [← hkl, endScale, this]
    · simp [hkl]
  · by_cases hkl : k = l
    · subst hkl
      by_cases hk : k = Fin.last _
      · subst hk
        have : (2 * (j : ℝ)) / (2 * j) = 1 := div_self (by positivity)
        simp [endScale, endShare, this]
      · simp [endScale, hk]
    · simp [hkl]

/-- The end of the path, on the first basis vector, is the first Hamiltonian. -/
lemma spinPath_zero_start (R : Rep (G.ext e) n) (j : ℕ) (A B : Matrix n n ℂ) :
    (spinPath R j A B 0).submatrix (spinStart n j) (spinStart n j) = A := by
  ext a b
  simp [spinPath, spinOp, blockComb, spinStart, endScale, endShare]

/-- The loop of a suspension gives back the pair. -/
theorem alpha_beta_cls [CompactSpace X] (d : Data (G.ext e) (extAct e τ) Y n) :
    alpha G τ e Y (beta G τ e Y (Phases.cls d)) = Phases.cls d := by
  obtain ⟨B, hB0, hB⟩ := exists_entry_bound (F := fun p : X × Circle => d.H₀ p.1 - d.H p.1)
    ((d.ham₀.continuous.sub d.ham.continuous).comp continuous_fst)
  set C : ℝ := Fintype.card n * B
  have hC0 : 0 ≤ C := by positivity
  have hC : ∀ x v, nrm ((d.H₀ x - d.H x) *ᵥ v) ≤ C * nrm v := fun x v =>
    nrm_mulVec_le_of_entry _ hB0 (fun s t => hB (x, 1) s t) v
  have hlau : ∀ {F : X → Matrix n n ℂ}, IsHam d.rep (extAct e τ) F → ∀ p : X × Circle,
      IsUnit (lau 1 (linCoef d.rep F d.H₀) p.1 p.2) := fun {F} hF p => by
    rw [lau_linCoef]; exact (isHam_linHam hF d.ham₀).unit p
  obtain ⟨j, hstd, hu, hu₀, hj, hCj⟩ :=
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_alpha_beta d)).and
      ((eventually_isUnit_spinMix (isCoef_linCoef d.ham d.ham₀) (hlau d.ham)).and
        ((eventually_isUnit_spinMix (isCoef_linCoef d.ham₀ d.ham₀) (hlau d.ham₀)).and
          ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
            (eventually_gt_atTop (C ^ 2 / 32))))))).exists
  have hCj' : C ^ 2 < 32 * j := by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 32)).1 hCj]
  have hzero : ∀ x (F : X → Matrix n n ℂ) , localizer (linCoef d.rep F d.H₀)
      (fun _ => spinMix (M := j + 1) j ((0 : I) : ℝ)) (fun _ => prof (j : ℝ)) x =
      localizer (linCoef d.rep F d.H₀) (fun _ => stdWeight (M := j + 1) (j : ℝ))
        (fun _ => prof (j : ℝ)) x := fun x F => by simp [localizer, locMat, spinMix]
  have heq : ∀ k, ∀ x ∈ Y, linCoef d.rep d.H d.H₀ k x = linCoef d.rep d.H₀ d.H₀ k x :=
    fun k x hx => by simp [linCoef, d.eqOn hx]
  rw [hstd (j + 1) (by push_cast; exact le_rfl) (fun x => hzero x _ ▸ hu x 0)
    (fun x => hzero x _ ▸ hu₀ x 0)]
  -- the same data at the spin weights on the large and on the small window
  have hshape : ∀ M, IsShape (M := M) τ (fun _ => spinWeight j) (fun _ => prof (j : ℝ)) := fun M =>
    ⟨fun _ _ => continuous_const, fun _ => continuous_const, fun _ => isWeight_spinWeight j,
      fun _ r i => prof_siteAct _ r i, fun _ _ => rfl, fun _ _ => rfl⟩
  have hone : ∀ x (F : X → Matrix n n ℂ), localizer (linCoef d.rep F d.H₀)
      (fun _ => spinMix (M := j + 1) j ((1 : I) : ℝ)) (fun _ => prof (j : ℝ)) x =
      localizer (linCoef d.rep F d.H₀) (fun _ => spinWeight (M := j + 1) j)
        (fun _ => prof (j : ℝ)) x := fun x F => by simp [localizer, locMat, spinMix]
  let big := localizerPair (Y := Y) d.rep.forget e _ _ _ _ (isCoef_linCoef d.ham d.ham₀)
    (isCoef_linCoef d.ham₀ d.ham₀) heq (hshape (j + 1)) (fun x => hone x _ ▸ hu x 1)
    (fun x => hone x _ ▸ hu₀ x 1)
  have hsmall : ∀ x, IsUnit (localizer (linCoef d.rep d.H d.H₀) (fun _ => spinWeight (M := j) j)
      (fun _ => prof (j : ℝ)) x) := fun x =>
    isUnit_localizer_spin d.ham d.ham₀ hj x (hC x) hCj'
  have hsmall₀ : ∀ x, IsUnit (localizer (linCoef d.rep d.H₀ d.H₀) (fun _ => spinWeight (M := j) j)
      (fun _ => prof (j : ℝ)) x) := fun x =>
    isUnit_localizer_spin d.ham₀ d.ham₀ hj x (C := 0) (fun v => by simp) (by simpa using hj)
  let small := localizerPair (Y := Y) d.rep.forget e _ _ _ _ (isCoef_linCoef d.ham d.ham₀)
    (isCoef_linCoef d.ham₀ d.ham₀) heq (hshape j) hsmall hsmall₀
  have cyl : ∀ {F : X → Matrix n n ℂ}, IsHam d.rep (extAct e τ) F →
      IsCoef d.rep.forget (cylinderAct τ) e 1 fun k (p : X × I) => linCoef d.rep F d.H₀ k p.1 :=
    fun hF =>
      have h := isCoef_linCoef hF d.ham₀
      ⟨fun k => (h.continuous k).comp continuous_fst, fun k p => h.band k p.1,
        fun k p => h.herm k p.1, fun i k p => h.equiv i k p.1⟩
  rw [cls_localizer_homotopy d.rep.forget (cyl d.ham) (cyl d.ham₀) (fun k p hp => heq k p.1 hp.1)
    (isShape_spinMix τ j) (fun p => hu p.1 p.2) (fun p => hu₀ p.1 p.2) _ big rfl rfl
    (fun x => (hzero x _).symm) (fun x => (hzero x _).symm) (fun x => (hone x _).symm)
    (fun x => (hone x _).symm)]
  rw [cls_localizer_padding (Nat.le_succ j) d.rep.forget
    (fun x i l i' l' hi hl => by simp only [spinWeight, hi, hl])
    (fun x i i' hi => by simp only [prof, hi])
    (fun x i l hil => if_neg fun h => by omega)
    small big rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
  -- the chain and its deformation
  let P : Data (G.ext e) (cylinderAct (extAct e τ)) (Y ×ˢ Set.univ) (SpinIdx n j) :=
    { rep := spinRep d.rep j
      H := fun p => spinPath d.rep j (d.H p.1) (d.H₀ p.1) (1 - p.2)
      H₀ := fun p => spinPath d.rep j (d.H₀ p.1) (d.H₀ p.1) (1 - p.2)
      ham := isHam_spinPath d.ham d.ham₀ hj hC hCj'
      ham₀ := isHam_spinPath d.ham₀ d.ham₀ hj (C := 0) (fun x v => by simp) (by simpa using hj)
      eqOn := fun p hp => by simp only [d.eqOn hp.1] }
  have hiso : Data.IsIso small (P.comap (cylinderSection 0) (isMap_cylinderSection 0))
      (spinChange d.rep j) :=
    { isometry := spinChange_isometry _ j
      coisometry := spinChange_coisometry _ j
      rep := spinChange_rep d.rep j
      ham := fun x => by
        simp only [Data.comap_H, cylinderSection, P]
        simpa [small, localizerPair] using localizer_mul_spinChange d.ham d.ham₀ hj x
      ham₀ := fun x => by
        simp only [Data.comap_H₀, cylinderSection, P]
        simpa [small, localizerPair] using localizer_mul_spinChange d.ham₀ d.ham₀ hj x }
  rw [Phases.cls_iso hiso, Phases.cls_homotopy P]
  refine Phases.cls_of_injection _ d (spinStart n j) (fun a b h => by simpa [spinStart] using h)
    (fun g => ?_) (fun x => ?_) (fun x => ?_) (fun g => ?_) (fun x => ?_) (fun x => ?_)
    fun x a b ha _ => ?_
  · intro p q hpq
    cases g <;>
      rcases p with ⟨s, k⟩ | ⟨s, k⟩ <;> rcases q with ⟨t, l⟩ | ⟨t, l⟩ <;>
      simp only [spinStart, Set.mem_range, Sum.inl.injEq, Prod.mk.injEq, exists_eq_left,
        exists_false, reduceCtorEq] at hpq <;>
      simp [P, spinRep, Rep.restrict, spinRepU] <;>
      (right; by_cases hkl : k = l
       · subst hkl; exact absurd hpq iff_not_self
       · simp [one_apply, hkl])
  · simpa [P, cylinderSection] using isSplit_spinPath_zero d.rep j (d.H x) (d.H₀ x)
  · simpa [P, cylinderSection] using isSplit_spinPath_zero d.rep j (d.H₀ x) (d.H₀ x)
  · cases g <;> ext a b <;>
      simp [P, spinRep, Rep.restrict, spinRepU, spinStart, Rep.gam, Rep.forget]
  · simpa [P, cylinderSection] using (spinPath_zero_start d.rep j (d.H x) (d.H₀ x)).symm
  · simpa [P, cylinderSection] using (spinPath_zero_start d.rep j (d.H₀ x) (d.H₀ x)).symm
  · simpa [P, cylinderSection] using spinPath_zero_eq d.rep hj (d.H x) (d.H₀ x) ha

/-- The loop is a left inverse of the suspension. -/
theorem alpha_comp_beta [CompactSpace X] :
    (alpha G τ e Y).comp (beta G τ e Y) = AddMonoidHom.id _ :=
  Phases.hom_ext fun d => alpha_beta_cls d

end FreeFermion
