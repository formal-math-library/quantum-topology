import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Basic

/-!
# The DGA of a link is a chain complex

The differential of the DGA of a link lowers degrees by one and squares to zero.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The permutation of a word begins with the transposition of its first letter. -/
theorem toPerm_cons (g : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk (g :: w))) =
      Equiv.swap (letterFst g.1) (letterSnd g.1) *
        Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [show FreeGroup.mk (g :: w) = FreeGroup.mk [g] * FreeGroup.mk w from rfl, map_mul, map_mul]
  congr 1
  obtain ⟨k, _ | _⟩ := g
  · rw [show FreeGroup.mk [(k, false)] = (FreeGroup.of k)⁻¹ from rfl, map_inv, map_inv,
      Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm_σ_eq_swap, Equiv.swap_inv]
    rfl
  · rw [show FreeGroup.mk [(k, true)] = FreeGroup.of k from rfl,
      Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm_σ_eq_swap]
    rfl

/-- A braid moves the meridians by its permutation. -/
theorem homologyBraidAction_meridian (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    homologyBraidAction R n w (meridian R i) = meridian R
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i) := by
  induction w with
  | nil => simp [homologyBraidAction, ← FreeGroup.one_eq_mk]
  | cons g w ih =>
    rw [homologyBraidAction, AlgHom.comp_apply, ih, toPerm_cons]
    simp [homologyLetterAction]

/-- The scalar `t` as a unit of `Ã⁰_n`. -/
def scalarUnit (n : ℕ) (t : Rˣ) : (HomologyCordAlgebra R n)ˣ :=
  Units.map (algebraMap R (HomologyCordAlgebra R n) : R →* _) t

theorem scalarUnit_comm (t : Rˣ) (x : (HomologyCordAlgebra R n)ˣ) :
    scalarUnit n t * x = x * scalarUnit n t :=
  Units.ext (Algebra.commutes _ _)

theorem scalarUnit_conj (t : Rˣ) (x : HomologyCordAlgebra R n) :
    (scalarUnit n t : HomologyCordAlgebra R n) * x * ↑(scalarUnit n t)⁻¹ = x := by
  rw [show (scalarUnit n t : HomologyCordAlgebra R n) * x = x * scalarUnit n t from
    Algebra.commutes _ _, mul_assoc, Units.mul_inv, mul_one]

/-- The map that multiplies all meridians by the scalar `t`. -/
def rescale (n : ℕ) (t : Rˣ) : HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n :=
  homologyLift (fun p => homologyCord R p.1.1 p.1.2) (fun i => scalarUnit n t * meridian R i)
    fun i j => by
      rw [mul_assoc, mul_assoc, ← mul_assoc (meridian R i), ← mul_assoc (meridian R j),
        ← scalarUnit_comm, ← scalarUnit_comm, mul_assoc, mul_assoc, meridian_mul_comm]

@[simp]
theorem rescale_cord (t : Rˣ) (i j : Fin n) :
    rescale n t (homologyCord R i j) = homologyCord R i j := by
  by_cases h : i = j
  · simp [h]
  · exact homologyLift_cord _ _ _ h

@[simp]
theorem rescale_meridian (t : Rˣ) (i : Fin n) :
    rescale n t (meridian R i) = scalarUnit n t * meridian R i :=
  homologyLift_meridian _ _ _ _

/-- A conjugate by two meridians does not see a common factor of theirs. -/
theorem rescale_conj (t : Rˣ) (i j k l : Fin n) :
    rescale n t (meridian R i * homologyCord R k l * ↑(meridian R j)⁻¹) =
        meridian R i * homologyCord R k l * ↑(meridian R j)⁻¹ ∧
      rescale n t (↑(meridian R j)⁻¹ * homologyCord R k l * meridian R i) =
        ↑(meridian R j)⁻¹ * homologyCord R k l * meridian R i := by
  have h : rescale n t ↑(meridian R j)⁻¹ =
      (↑(meridian R j)⁻¹ * ↑(scalarUnit n t)⁻¹ : HomologyCordAlgebra R n) := by
    rw [rescale, homologyLift_meridian_inv, mul_inv_rev, Units.val_mul]
  have h' : (↑(scalarUnit n t)⁻¹ : HomologyCordAlgebra R n) * homologyCord R k l *
      scalarUnit n t = homologyCord R k l := by
    simpa [scalarUnit] using scalarUnit_conj (n := n) t⁻¹ (homologyCord R k l)
  simp only [map_mul, rescale_cord, h, rescale_meridian]
  constructor
  · refine Eq.trans ?_ (scalarUnit_conj t _)
    simp only [mul_assoc]
  · conv_rhs => rw [← h']
    simp only [mul_assoc]

/-- The action and the matrices of a letter do not see a common factor of the meridians. -/
theorem rescale_letter (t : Rˣ) (g : Fin (n - 1) × Bool) :
    (rescale n t).comp (homologyLetterAction R n g) =
        (homologyLetterAction R n g).comp (rescale n t) ∧
      (homologyLetterLeft R n g).map (rescale n t) = homologyLetterLeft R n g ∧
      (homologyLetterRight R n g).map (rescale n t) = homologyLetterRight R n g := by
  obtain ⟨k, b⟩ := g
  have hc := fun i j : Fin n => rescale_conj t i j
  refine ⟨homologyHom_ext (fun i j hij => ?_) (fun i => ?_), ?_, ?_⟩
  · simp only [AlgHom.comp_apply, rescale_cord, homologyLetterAction, homologyLift_cord _ _ _ hij]
    cases b
    · have h := (rescale_conj t (letterFst k) (letterSnd k) (letterSnd k) (letterFst k)).2
      simp only [Bool.false_eq_true, ↓reduceIte, homologyInverseCrossingImage]
      generalize (↑(meridian R (letterSnd k))⁻¹ * homologyCord R (letterSnd k) (letterFst k) *
        meridian R (letterFst k) : HomologyCordAlgebra R n) = c at h ⊢
      split_ifs <;> simp [h]
    · have h := (rescale_conj t (letterFst k) (letterSnd k) (letterFst k) (letterSnd k)).1
      simp only [↓reduceIte, homologyCrossingImage]
      generalize (meridian R (letterFst k) * homologyCord R (letterFst k) (letterSnd k) *
        ↑(meridian R (letterSnd k))⁻¹ : HomologyCordAlgebra R n) = c at h ⊢
      split_ifs <;> simp [h]
  · have h : ∀ x : HomologyCordAlgebra R n →ₐ[R] HomologyCordAlgebra R n,
        x (scalarUnit n t) = scalarUnit n t := fun x => x.commutes _
    simp [homologyLetterAction, h]
  · ext i j
    cases b <;> simp [homologyLetterLeft, blockMatrix, apply_ite (rescale n t)]
  · ext i j
    cases b
    · have h := (rescale_conj t (letterFst k) (letterSnd k) (letterSnd k) (letterFst k)).2
      simp only [homologyLetterRight, blockMatrix, Matrix.map_apply]
      generalize (↑(meridian R (letterSnd k))⁻¹ * homologyCord R (letterSnd k) (letterFst k) *
        meridian R (letterFst k) : HomologyCordAlgebra R n) = c at h ⊢
      split_ifs <;> simp [h]
    · simp [homologyLetterRight, blockMatrix, apply_ite (rescale n t)]

/-- The matrices and the action on the cords do not see a common factor of the meridians. -/
theorem rescale_braid (t : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    (rescale n t).comp (homologyBraidAction R n w) =
        (homologyBraidAction R n w).comp (rescale n t) ∧
      (homologyLeftMatrix R n w).map (rescale n t) = homologyLeftMatrix R n w ∧
      (homologyRightMatrix R n w).map (rescale n t) = homologyRightMatrix R n w := by
  induction w with
  | nil => simp [homologyBraidAction, homologyLeftMatrix, homologyRightMatrix, Matrix.map_one]
  | cons g w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := rescale_letter t g
    have h : ∀ M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra R n),
        (M.map (homologyLetterAction R n g)).map (rescale n t) =
          (M.map (rescale n t)).map (homologyLetterAction R n g) := fun M => by
      simp only [Matrix.map_map, ← AlgHom.coe_comp, h₁]
    refine ⟨?_, ?_, ?_⟩
    · rw [homologyBraidAction, ← AlgHom.comp_assoc, h₁, AlgHom.comp_assoc, ih.1, AlgHom.comp_assoc]
    · rw [homologyLeftMatrix, Matrix.map_mul, h, ih.2.1, h₂]
    · rw [homologyRightMatrix, Matrix.map_mul, h, ih.2.2, h₃]

/-- `φ (A) = Φ^L A Φ^R` and `φ (Â) = Φ^L Â Φ^R` at scalar values of the meridians, which the
permutation of the braid moves. -/
theorem linkMatrix_action {S : Type*} [Ring S] [Algebra R S] {χ : HomologyCordAlgebra R n →ₐ[R] S}
    {μ : Fin n → Rˣ} (hχ : ∀ i, χ (meridian R i) = algebraMap R S (μ i))
    (w : List (Fin (n - 1) × Bool)) (x : Rˣ) :
    let π := Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))
    linkMatrix (x : R) (μ ∘ π) (fun i => x - μ (π i))
        (fun p => χ (homologyBraidAction R n w (homologyCord R p.1.1 p.1.2))) =
      (homologyLeftMatrix R n w).map χ *
        linkMatrix (x : R) μ (fun i => x - μ i) (fun p => χ (homologyCord R p.1.1 p.1.2)) *
        (homologyRightMatrix R n w).map χ := by
  intro π
  obtain ⟨h₁, h₂, h₃⟩ := rescale_braid (n := n) (-x⁻¹) w
  have h := congrArg (fun M => (x : R) • (M.map (rescale n (-x⁻¹))).map χ)
    (homologyBraidAction_cordMatrix (R := R) w)
  simp only [Matrix.map_mul, h₂, h₃] at h
  have hs : χ (scalarUnit n (-x⁻¹)) = algebraMap R _ (-↑x⁻¹) := AlgHom.commutes _ _
  have hφ : ∀ y, rescale n (-x⁻¹) (homologyBraidAction R n w y) =
      homologyBraidAction R n w (rescale n (-x⁻¹) y) := DFunLike.congr_fun h₁
  have e : ∀ (i : Fin n) (y : S),
      (x : R) • (y * (algebraMap R S ↑x⁻¹ * algebraMap R S (μ i : R))) = (μ i : R) • y :=
    fun i y => by
      rw [← map_mul, ← Algebra.commutes, ← Algebra.smul_def, smul_smul, Units.mul_inv_cancel_left]
  have e' : ∀ i, (x : R) • (algebraMap R S ↑x⁻¹ * algebraMap R S (μ i : R)) =
      algebraMap R S (μ i : R) := fun i => by
    simpa only [one_mul, ← Algebra.algebraMap_eq_smul_one] using e i 1
  have key₁ : (x : R) • ((homologyCordMatrix R n).map (rescale n (-x⁻¹))).map χ =
      linkMatrix (x : R) μ (fun i => x - μ i) fun p => χ (homologyCord R p.1.1 p.1.2) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [homologyCordMatrix, linkMatrix, hs, hχ, sub_eq_add_neg, e',
        Algebra.algebraMap_eq_smul_one (x : R)]
    · by_cases hlt : i < j
      · simp [homologyCordMatrix, linkMatrix, hij, hlt]
      · simp [homologyCordMatrix, linkMatrix, hij, hlt, hs, hχ, e]
  have key₂ : (x : R) • (((homologyCordMatrix R n).map (homologyBraidAction R n w)).map
      (rescale n (-x⁻¹))).map χ = linkMatrix (x : R) (μ ∘ π) (fun i => x - μ (π i))
        fun p => χ (homologyBraidAction R n w (homologyCord R p.1.1 p.1.2)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [homologyCordMatrix, linkMatrix, hs, hχ, sub_eq_add_neg, e',
        homologyBraidAction_meridian, π, Algebra.algebraMap_eq_smul_one (x : R)]
    · by_cases hlt : i < j
      · simp [homologyCordMatrix, linkMatrix, hij, hlt, hφ]
      · simp [homologyCordMatrix, linkMatrix, hij, hlt, hφ, hs, hχ, e,
          homologyBraidAction_meridian, π]
  rw [← key₁, ← key₂, h]
  simp

/-- `φ (A) = Φ^L A Φ^R` and `φ (Â) = Φ^L Â Φ^R`, with values of the meridians that the permutation
of the braid preserves. -/
theorem linkMatrix_braid {w : List (Fin (n - 1) × Bool)} {μ : Fin n → Rˣ}
    (hμ : ∀ i j, SameComponent w i j → μ i = μ j) (x : Rˣ) :
    linkMatrix (x : R) μ (fun i => x - μ i)
        (fun p => ofLinkCord μ (homologyBraidAction R n w (homologyCord R p.1.1 p.1.2))) =
      (homologyLeftMatrix R n w).map (ofLinkCord μ) *
        linkMatrix (x : R) μ (fun i => x - μ i) (fun p => FreeAlgebra.ι R (.a p)) *
        (homologyRightMatrix R n w).map (ofLinkCord μ) := by
  have h := linkMatrix_action (χ := ofLinkCord μ) (μ := μ) (fun i => by simp [ofLinkCord]) w x
  have hπ : ∀ i, μ (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)) i) = μ i :=
    fun i => (hμ _ _ (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))).symm
  have hc : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, ofLinkCord μ (homologyCord R p.1.1 p.1.2) =
      FreeAlgebra.ι R (.a p) := fun p => homologyLift_cord _ _ _ p.2
  simpa only [Function.comp_def, hπ, hc] using h

open NgDGA in
/-- The cords over a single meridian have degree `0`. -/
theorem ofCord_mem_homog (x : CordAlgebra R (Fin n)) : ofCord x ∈ homog R Generator.degree 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simpa using algebraMap_mem_homog r
  | grade1 p =>
    simpa [ofCord, Generator.degree] using ι_mem_homog (R := R) Generator.degree (Generator.a p)
  | mul a b ha hb => simpa using mul_mem_homog ha hb
  | add a b ha hb => simpa using add_mem ha hb

open NgDGA in
/-- The cords and the meridians have degree zero. -/
theorem ofLinkCord_mem_homog (μ : Fin n → Rˣ) (x : HomologyCordAlgebra R n) :
    ofLinkCord μ x ∈ homog R Generator.degree 0 := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (MeridianRel R n) x
  change ofLinkCord μ (homologyMk R n y) ∈ _
  induction y using FreeAlgebra.induction with
  | grade0 r => simpa using algebraMap_mem_homog r
  | grade1 s =>
    rw [ofLinkCord, homologyLift_mk, FreeAlgebra.lift_ι_apply]
    rcases s with p | ⟨i, _ | _⟩
    · exact ι_mem_homog (R := R) Generator.degree (Generator.a p)
    · simpa [← map_inv] using algebraMap_mem_homog (R := R) (deg := Generator.degree) (↑(μ i)⁻¹ : R)
    · simpa using algebraMap_mem_homog (R := R) (deg := Generator.degree) (μ i : R)
  | mul a b ha hb => simpa using mul_mem_homog ha hb
  | add a b ha hb => simpa using add_mem ha hb

section Square

open NgDGA

variable (w : List (Fin (n - 1) × Bool)) (lam μ : Fin n → Rˣ) (Q : Rˣ)

/-- The differential of a link lowers degrees by one. -/
theorem linkDifferentialGen_mem_homog (g : Generator (Fin n)) :
    linkDifferentialGen n w lam μ Q g ∈ homog R Generator.degree (g.degree - 1) := by
  have htri : ∀ (x : R) (z : Fin n → R) (v : {p : Fin n × Fin n // p.1 ≠ p.2} → Generator (Fin n))
      (k : ℕ), (∀ p, (v p).degree = k) → (k ≠ 0 → z = 0) → ∀ i j,
      linkMatrix x (μ ∘ firstStrand w) z (fun p => FreeAlgebra.ι R (v p)) i j ∈
        homog R Generator.degree k := by
    intro x z v k hv hz i j
    simp only [linkMatrix]
    split_ifs with h
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact algebraMap_mem_homog _
      · simp [hz hk.ne']
    all_goals exact Submodule.smul_mem _ _ (hv _ ▸ ι_mem_homog Generator.degree _)
  have hdiag : ∀ (f : Fin n → R) i j, (Matrix.diagonal fun k =>
      algebraMap R (FreeAlgebra R (Generator (Fin n))) (f k)) i j ∈
        homog R Generator.degree 0 := by
    intro f i j
    by_cases h : i = j
    · subst h; simpa using algebraMap_mem_homog (f i)
    · simp [h]
  have hmul : ∀ {k l : ℕ} {M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))},
      (∀ i j, M i j ∈ homog R Generator.degree k) →
      (∀ i j, N i j ∈ homog R Generator.degree l) → ∀ i j,
      (M * N) i j ∈ homog R Generator.degree (k + l) := fun hM hN i j => by
    rw [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun m _ => mul_mem_homog (hM i m) (hN m j)
  have hcord := ofLinkCord_mem_homog (μ ∘ firstStrand w)
  cases g with
  | a p => exact zero_mem _
  | b p =>
    exact sub_mem (ι_mem_homog (R := R) Generator.degree (Generator.a p))
      (Submodule.smul_mem _ _ (hcord _))
  | c i j =>
    exact sub_mem (htri _ _ _ 0 (fun _ => rfl) (by simp) i j)
      (hmul (hmul (hdiag _) (fun _ _ => hcord _)) (htri _ _ _ 0 (fun _ => rfl) (by simp)) i j)
  | d i j =>
    exact sub_mem (htri _ _ _ 0 (fun _ => rfl) (by simp) i j)
      (hmul (htri _ _ _ 0 (fun _ => rfl) (by simp)) (hmul (fun _ _ => hcord _) (hdiag _)) i j)
  | e i j =>
    exact sub_mem (sub_mem (htri _ _ _ 1 (fun _ => rfl) (fun _ => rfl) i j)
      (ι_mem_homog (R := R) Generator.degree (Generator.c i j)))
      (hmul (hmul (hdiag _) (fun _ _ => hcord _))
        (fun i j => ι_mem_homog (R := R) Generator.degree (Generator.d i j)) i j)
  | f i j =>
    exact sub_mem (sub_mem (htri _ _ _ 1 (fun _ => rfl) (fun _ => rfl) i j)
      (ι_mem_homog (R := R) Generator.degree (Generator.d i j)))
      (hmul (fun i j => ι_mem_homog (R := R) Generator.degree (Generator.c i j))
        (hmul (fun _ _ => hcord _) (hdiag _)) i j)

/-- The coefficients of the differential have degree zero. -/
theorem coefficient_mem_homog (m : Fin n → Rˣ) (i j : Fin n) :
    (matΛ w lam μ Q * (homologyLeftMatrix R n w).map (ofLinkCord m)) i j ∈
        homog R Generator.degree 0 ∧
      ((homologyRightMatrix R n w).map (ofLinkCord m) * matΛ' w lam μ Q) i j ∈
        homog R Generator.degree 0 := by
  rw [matΛ, matΛ', Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply]
  exact ⟨mul_mem_homog (k := 0) (l := 0) (algebraMap_mem_homog _) (ofLinkCord_mem_homog m _),
    mul_mem_homog (k := 0) (l := 0) (ofLinkCord_mem_homog m _) (algebraMap_mem_homog _)⟩

/-- The differential of a link squares to zero. -/
theorem linkDifferential_linkDifferential (p : FreeAlgebra R (Generator (Fin n))) :
    linkDifferential n w lam μ Q (linkDifferential n w lam μ Q p) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, μ ∘ firstStrand w = m := ⟨_, rfl⟩
  set D := linkDifferential n w lam μ Q with hD
  have hgen : ∀ g, D (FreeAlgebra.ι R g) = linkDifferentialGen n w lam μ Q g := signedDer_ι _ _
  have h0 : ∀ x ∈ homog R Generator.degree 0, D x = 0 := fun x hx =>
    signedDer_eq_zero_of_mem_homog_zero (fun g hg => by cases g <;> simp_all [Generator.degree,
      linkDifferentialGen]) hx
  have hl : ∀ {M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))},
      (∀ i j, M i j ∈ homog R Generator.degree 0) → (M * N).map D = M * N.map D := by
    intro M N hM
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hD, linkDifferential, signedDer_mul_of_mem (hM i k), ← linkDifferential, ← hD,
      h0 _ (hM i k)]
    simp
  have hr : ∀ {M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n)))},
      (∀ i j, M i j ∈ homog R Generator.degree 0) → (N * M).map D = N.map D * M := by
    intro M N hM
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hD, linkDifferential, signedDer_mul, ← linkDifferential, ← hD, h0 _ (hM k j)]
    simp
  have hb : ∀ x : Rˣ, (linkMatrix (x : R) m 0 fun p => FreeAlgebra.ι R (Generator.b p)).map D =
      (linkMatrix (x : R) m (fun i => x - m i) fun p => FreeAlgebra.ι R (Generator.a p)) -
        matΛ w lam μ Q * ((homologyLeftMatrix R n w).map (ofLinkCord m) *
          (linkMatrix (x : R) m (fun i => x - m i) fun p => FreeAlgebra.ι R (Generator.a p)) *
          (homologyRightMatrix R n w).map (ofLinkCord m)) * matΛ' w lam μ Q := by
    intro x
    rw [← linkMatrix_braid fun i j h => by simp only [← hm, Function.comp_apply, firstStrand_eq h]]
    ext i j
    rw [Matrix.sub_apply, matΛ, matΛ', Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      simp only [linkMatrix, ↓reduceDIte, Pi.zero_apply, map_zero]
      rw [← map_mul, ← map_mul, mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_mul, sub_self]
    · simp only [linkMatrix, hij, ↓reduceDIte, map_smul, hgen]
      generalize (if i < j then (x : R) else -(m j : R)) = y
      simp only [linkDifferentialGen, hm]
      rw [smul_sub]
      congr 1
      rw [mul_smul_comm, smul_mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul,
        ← Algebra.smul_def, Units.val_mul, mul_comm (linkLongitude w lam μ Q i : R)]
  have key := linkDifferentialGen_matrix w lam μ Q hm
  have hc : (matC R n).map D =
      matA' m Q - matΛ w lam μ Q * (homologyLeftMatrix R n w).map (ofLinkCord m) * matA m := by
    ext i j
    exact (hgen _).trans (key i j).1
  have hd : (matD R n).map D = matA m - matA' m Q *
      ((homologyRightMatrix R n w).map (ofLinkCord m) * matΛ' w lam μ Q) := by
    ext i j
    exact (hgen _).trans (key i j).2.1
  have hB : (matB m).map D = matA m - matΛ w lam μ Q * ((homologyLeftMatrix R n w).map
      (ofLinkCord m) * matA m * (homologyRightMatrix R n w).map (ofLinkCord m)) *
        matΛ' w lam μ Q := by
    have := hb 1
    rwa [Units.val_one] at this
  have hB' : (matB' m Q).map D = matA' m Q - matΛ w lam μ Q * ((homologyLeftMatrix R n w).map
      (ofLinkCord m) * matA' m Q * (homologyRightMatrix R n w).map (ofLinkCord m)) *
        matΛ' w lam μ Q := hb Q
  have hsub : ∀ M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (Generator (Fin n))),
      (M - N).map D = M.map D - N.map D := fun M N => Matrix.map_sub _ (map_sub _) M N
  have hL := fun i j => (coefficient_mem_homog w lam μ Q m i j).1
  have hR := fun i j => (coefficient_mem_homog w lam μ Q m i j).2
  refine signedDer_signedDer (fun g => ?_) (fun g => ?_) p
  · rw [parity_of_mem_homog (linkDifferentialGen_mem_homog w lam μ Q g)]
    cases g <;> simp [Generator.degree, linkDifferentialGen]
  · change D _ = 0
    have hg := linkDifferentialGen_mem_homog w lam μ Q g
    cases g with
    | a p => exact map_zero D
    | b p => exact h0 _ hg
    | c i j => exact h0 _ hg
    | d i j => exact h0 _ hg
    | e i j =>
      rw [(key i j).2.2.1]
      refine congrFun (congrFun (?_ : Matrix.map _ D = 0) i) j
      rw [hsub, hsub, hl hL, hB', hc, hd]
      simp only [Matrix.mul_sub, Matrix.mul_assoc]
      abel
    | f i j =>
      rw [(key i j).2.2.2]
      refine congrFun (congrFun (?_ : Matrix.map _ D = 0) i) j
      rw [hsub, hsub, hr hR, hB, hc, hd]
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
      abel

end Square

end FurtherTheory.LinkAugmentation
