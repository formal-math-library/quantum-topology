/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusLine.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Bundles with a frame over a quotient map

Let `p` be a quotient map onto a space `X`.  A bundle over `X` whose pull-back along `p` has a
continuous frame is determined by the matrices by which the frame changes along the fibres of `p`.
We say this for the classes of idempotent matrices of functions, together with the frames of sums,
of pull-backs and of products of lines.

## Main definitions

* `KTheory.SpaceK.HasFrame`: the classes of bundles with a frame of given transitions.
* `KTheory.SpaceK.HasSection`: those of the lines.

## Main results

* `KTheory.SpaceK.HasFrame.unique`: the transitions determine the class.
* `KTheory.SpaceK.HasFrame.change`: another frame.
* `KTheory.SpaceK.hasSection_ofIdem`: the line of the eigenvectors of an idempotent matrix.
* `KTheory.SpaceK.exists_hasSection`: lines with given transitions.
-/

noncomputable section

open Matrix Topology
open scoped ComplexOrder

namespace KTheory.SpaceK

variable {G X Y P Q : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]

/-- The value of a function at a point. -/
abbrev eval (x : X) : C(X, ℂ) →ₐ[ℂ] ℂ :=
  ContinuousMap.evalAlgHom ℂ ℂ x

omit [TopologicalSpace G] in
/-- Every matrix of functions commutes with the trivial representations. -/
theorem intertwines_trivial {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (u : Matrix m n C(X, ℂ)) : Intertwines (1 : G →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ)))
      (1 : G →* Matrix m m ℂ) (1 : G →* Matrix n n ℂ) u := fun g => by
  have h : ((1 : G →* Matrix m m ℂ) g).map (algebraMap ℂ C(X, ℂ)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have h' : ((1 : G →* Matrix n n ℂ) g).map (algebraMap ℂ C(X, ℂ)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [h, h', Matrix.one_mul, Matrix.mul_one]
  exact Matrix.ext fun _ _ => rfl

/-- The class `a` is that of a bundle whose pull-back along `p` has a frame `F` with
`F y = F x * C x y` whenever `x` and `y` have one image. -/
def HasFrame {ρ : Type*} [Fintype ρ] [DecidableEq ρ] (p : P → X) (C : P → P → Matrix ρ ρ ℂ)
    (a : SpaceK G X) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : Matrix κ κ C(X, ℂ))
    (he : IsIdempotentElem e) (F : P → Matrix κ ρ ℂ) (H : P → Matrix ρ κ ℂ),
    Continuous F ∧ Continuous H ∧ (∀ x, H x * F x = 1) ∧ (∀ x, e.map (eval (p x)) = F x * H x) ∧
    (∀ x y, p x = p y → F y = F x * C x y) ∧ ofIdem e he = a

/-- A matrix of functions that is constant along the fibres of a quotient map. -/
theorem exists_map_eval_eq {p : P → X} (hp : IsQuotientMap p) {m n : Type*} {M : P → Matrix m n ℂ}
    (hM : Continuous M) (h : ∀ x y, p x = p y → M x = M y) :
    ∃ u : Matrix m n C(X, ℂ), ∀ x, u.map (eval (p x)) = M x := by
  let q : C(P, X) := ⟨p, hp.continuous⟩
  have hq : IsQuotientMap q := hp
  let f (i : m) (j : n) : C(P, ℂ) := ⟨fun x => M x i j, hM.matrix_elem i j⟩
  have hf (i : m) (j : n) : Function.FactorsThrough (f i j) q := fun x y hxy =>
    congrFun (congrFun (h x y hxy) i) j
  exact ⟨fun i j => hq.lift (f i j) (hf i j), fun x => Matrix.ext fun i j =>
    DFunLike.congr_fun (hq.lift_comp (f i j) (hf i j)) x⟩

omit [TopologicalSpace P] in
/-- Matrices of functions are determined by their values. -/
theorem ext_of_eval {p : P → X} (hp : Function.Surjective p) {m n : Type*}
    {u v : Matrix m n C(X, ℂ)} (h : ∀ x, u.map (eval (p x)) = v.map (eval (p x))) : u = v :=
  Matrix.ext fun i j => ContinuousMap.ext fun z => by
    obtain ⟨x, rfl⟩ := hp z
    exact congrFun (congrFun (h x) i) j

section Frame

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {p : P → X} {C D : P → P → Matrix ρ ρ ℂ}
  {a b : SpaceK G X}

/-- **The transitions determine the class.** -/
theorem HasFrame.unique (hp : IsQuotientMap p) (ha : HasFrame p C a) (hb : HasFrame p C b) :
    a = b := by
  obtain ⟨κ, _, _, e, he, F, H, hF, hH, h1, h2, h3, rfl⟩ := ha
  obtain ⟨κ', _, _, e', he', F', H', hF', hH', h1', h2', h3', rfl⟩ := hb
  have key {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ C(X, ℂ)} {F : P → Matrix κ ρ ℂ}
      {H : P → Matrix ρ κ ℂ} (h1 : ∀ x, H x * F x = 1) (h2 : ∀ x, e.map (eval (p x)) = F x * H x)
      (h3 : ∀ x y, p x = p y → F y = F x * C x y) (x y : P) (hxy : p x = p y) :
      C x y * H y = H x := by
    calc C x y * H y = H x * (F x * C x y) * H y := by
          rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      _ = H x * e.map (eval (p y)) := by rw [← h3 x y hxy, Matrix.mul_assoc, h2]
      _ = H x := by rw [← hxy, h2, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  obtain ⟨u, hu⟩ := exists_map_eval_eq hp (hF'.matrix_mul hH) fun x y hxy => by
    rw [h3' x y hxy, Matrix.mul_assoc, key h1 h2 h3 x y hxy]
  obtain ⟨v, hv⟩ := exists_map_eval_eq hp (hF.matrix_mul hH') fun x y hxy => by
    rw [h3 x y hxy, Matrix.mul_assoc, key h1' h2' h3' x y hxy]
  refine idemClass_congr _ _ he he' _ _ ⟨u, v, ext_of_eval hp.surjective fun x => ?_,
    ext_of_eval hp.surjective fun x => ?_, intertwines_trivial u, intertwines_trivial v⟩
  · rw [Matrix.map_mul, hu, hv, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (H' x), h1',
      Matrix.one_mul]
  · rw [Matrix.map_mul, hu, hv, h2', Matrix.mul_assoc, ← Matrix.mul_assoc (H x), h1,
      Matrix.one_mul]

/-- Another frame. -/
theorem HasFrame.change (ha : HasFrame p C a) {B B' : P → Matrix ρ ρ ℂ} (hB : Continuous B)
    (hB' : Continuous B') (h : ∀ x, B' x * B x = 1)
    (hD : ∀ x y, p x = p y → C x y * B y = B x * D x y) : HasFrame p D a := by
  obtain ⟨κ, _, _, e, he, F, H, hF, hH, h1, h2, h3, h4⟩ := ha
  refine ⟨κ, _, _, e, he, fun x => F x * B x, fun x => B' x * H x, hF.matrix_mul hB,
    hB'.matrix_mul hH, fun x => ?_, fun x => ?_, fun x y hxy => ?_, h4⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (H x), h1, Matrix.one_mul, h]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (B x), mul_eq_one_comm.1 (h x), Matrix.one_mul, h2]
  · change F y * B y = F x * B x * D x y
    rw [h3 x y hxy, Matrix.mul_assoc, hD x y hxy, Matrix.mul_assoc]

/-- The frame over another space. -/
theorem HasFrame.comp (ha : HasFrame p C a) {g : Q → P} (hg : Continuous g) :
    HasFrame (fun x => p (g x)) (fun x y => C (g x) (g y)) a := by
  obtain ⟨κ, _, _, e, he, F, H, hF, hH, h1, h2, h3, h4⟩ := ha
  exact ⟨κ, _, _, e, he, fun x => F (g x), fun x => H (g x), hF.comp hg, hH.comp hg, fun x => h1 _,
    fun x => h2 _, fun x y hxy => h3 _ _ hxy, h4⟩

/-- The pull-back of a bundle with a frame. -/
theorem HasFrame.pull (ha : HasFrame p C a) (f : C(Y, X)) {q : Q → Y} {g : Q → P}
    (hg : Continuous g) (h : ∀ x, p (g x) = f (q x)) :
    HasFrame q (fun x y => C (g x) (g y)) (pull f a) := by
  obtain ⟨κ, _, _, e, he, F, H, hF, hH, h1, h2, h3, rfl⟩ := ha
  refine ⟨κ, _, _, e.map (ContinuousMap.compRightAlgHom ℂ ℂ f), isIdempotentElem_map_algHom he _,
    fun x => F (g x), fun x => H (g x), hF.comp hg, hH.comp hg, fun x => h1 _, fun x => ?_,
    fun x y hxy => h3 _ _ (by rw [h, h, hxy]), (map_idemClass _ _ _ _ _).symm⟩
  rw [← h2, h]
  rfl

/-- A class of an idempotent matrix with a trivial representation. -/
theorem idemClass_eq_ofIdem {κ : Type*} [Fintype κ] [DecidableEq κ] {r : G →* Matrix κ κ ℂ}
    (hr : r = 1) (hr' : Continuous r) {e : Matrix κ κ C(X, ℂ)} (he : IsIdempotentElem e)
    (heq : Intertwines (1 : G →* (C(X, ℂ) →ₐ[ℂ] C(X, ℂ))) r r e) :
    idemClass 1 r hr' e he heq = ofIdem e he := by
  subst hr
  rfl

/-- The sum of two bundles with frames. -/
theorem HasFrame.add {ρ' : Type*} [Fintype ρ'] [DecidableEq ρ'] {C' : P → P → Matrix ρ' ρ' ℂ}
    (ha : HasFrame p C a) (hb : HasFrame p C' b) :
    HasFrame p (fun x y => fromBlocks (C x y) 0 0 (C' x y)) (a + b) := by
  obtain ⟨κ, _, _, e, he, F, H, hF, hH, h1, h2, h3, rfl⟩ := ha
  obtain ⟨κ', _, _, e', he', F', H', hF', hH', h1', h2', h3', rfl⟩ := hb
  refine ⟨κ ⊕ κ', inferInstance, inferInstance, fromBlocks e 0 0 e',
    isIdempotentElem_fromBlocks he he', fun x => fromBlocks (F x) 0 0 (F' x),
    fun x => fromBlocks (H x) 0 0 (H' x),
    hF.matrix_fromBlocks continuous_const continuous_const hF',
    hH.matrix_fromBlocks continuous_const continuous_const hH', fun x => ?_, fun x => ?_,
    fun x y hxy => ?_, ?_⟩
  · simp [fromBlocks_multiply, h1, h1']
  · simp [fromBlocks_multiply, fromBlocks_map, h2, h2', Matrix.map_zero]
  · simp [fromBlocks_multiply, h3 x y hxy, h3' x y hxy]
  · exact ((idemClass_fromBlocks _ _ he he' _ _).symm.trans
      (idemClass_eq_ofIdem (MonoidHom.ext fun g => fromBlocks_one) _ _ _)).symm

end Frame

section Line

variable {p : P → X} {c d : P → P → ℂ} {a b : SpaceK G X}

/-- The class `a` is that of a line whose pull-back along `p` has a section `s` without zeros with
`s y = c x y • s x` whenever `x` and `y` have one image. -/
abbrev HasSection (p : P → X) (c : P → P → ℂ) (a : SpaceK G X) : Prop :=
  HasFrame p (fun x y => c x y • (1 : Matrix Unit Unit ℂ)) a

theorem HasSection.congr (ha : HasSection p c a) (h : ∀ x y, p x = p y → c x y = d x y) :
    HasSection p d a :=
  HasFrame.change ha (B := 1) (B' := 1) continuous_const continuous_const (fun _ => one_mul 1)
    fun x y hxy => by simp [h x y hxy]

/-- The line of the eigenvectors of an idempotent matrix. -/
theorem hasSection_ofIdem (hp : Continuous p) {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : Matrix κ κ C(X, ℂ)} (he : IsIdempotentElem e) {s : P → κ → ℂ} (hs : Continuous s)
    (h0 : ∀ x, s x ≠ 0) (h1 : ∀ x, e.map (eval (p x)) *ᵥ s x = s x)
    (h2 : ∀ x v, ∃ t : ℂ, e.map (eval (p x)) *ᵥ v = t • s x)
    (hc : ∀ x y, p x = p y → s y = c x y • s x) : HasSection p c (ofIdem (G := G) e he) := by
  have hn (x : P) : star (s x) ⬝ᵥ s x ≠ 0 := fun h => h0 x (dotProduct_star_self_eq_zero.1 h)
  have hE : Continuous fun x => e.map (eval (p x)) :=
    continuous_matrix fun i j => (e i j).continuous.comp hp
  refine ⟨κ, _, _, e, he, fun x => replicateCol Unit (s x), fun x => (star (s x) ⬝ᵥ s x)⁻¹ •
    (replicateRow Unit (star (s x)) * e.map (eval (p x))), hs.matrix_replicateCol,
    ((hs.star.dotProduct hs).inv₀ hn).smul (hs.star.matrix_replicateRow.matrix_mul hE),
    fun x => ?_, fun x => ?_, fun x y hxy => ?_, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_assoc, ← replicateCol_mulVec, h1]
    ext
    simp [hn x]
  · refine Matrix.ext_of_mulVec_single fun i => ?_
    obtain ⟨t, ht⟩ := h2 x (Pi.single i 1)
    rw [← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec, ht, mulVec_smul, mulVec_smul, mulVec_smul,
      mulVec_mulVec, ← vecMulVec_eq, vecMulVec_mulVec, op_smul_eq_smul, smul_comm t,
      inv_smul_smul₀ (hn x)]
  · ext i j
    simp [hc x y hxy]

/-- A line with a given section. -/
theorem exists_hasSection (hp : IsQuotientMap p) {κ : Type} [Fintype κ] [DecidableEq κ]
    {s : P → κ → ℂ} (hs : Continuous s) (h0 : ∀ x, s x ≠ 0)
    (hc : ∀ x y, p x = p y → s y = c x y • s x) : ∃ a : SpaceK G X, HasSection p c a := by
  have hn (x : P) : star (s x) ⬝ᵥ s x ≠ 0 := fun h => h0 x (dotProduct_star_self_eq_zero.1 h)
  obtain ⟨e, he⟩ := exists_map_eval_eq hp (M := fun x =>
    (star (s x) ⬝ᵥ s x)⁻¹ • vecMulVec (s x) (star (s x)))
    (((hs.star.dotProduct hs).inv₀ hn).smul (hs.matrix_vecMulVec hs.star)) fun x y hxy => by
      have h : c x y ≠ 0 := fun h => h0 y (by rw [hc x y hxy, h, zero_smul])
      have h' : star (c x y) ≠ 0 := star_ne_zero.2 h
      simp only [hc x y hxy, star_smul, smul_dotProduct, dotProduct_smul, smul_vecMulVec,
        vecMulVec_smul, smul_smul, smul_eq_mul]
      congr 1
      field_simp
  have he' : IsIdempotentElem e := ext_of_eval hp.surjective fun x => by
    rw [Matrix.map_mul, he, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec,
      vecMulVec_smul, inv_smul_smul₀ (hn x)]
  refine ⟨_, hasSection_ofIdem hp.continuous he' hs h0 (fun x => ?_) (fun x v => ?_) hc⟩
  · rw [he, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, inv_smul_smul₀ (hn x)]
  · rw [he, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    exact ⟨_, smul_smul _ _ _⟩

variable (G) in
/-- The trivial line has a constant section. -/
theorem hasSection_ofIdem_one (hp : Continuous p) {κ : Type} [Fintype κ] [DecidableEq κ]
    [Unique κ] (he : IsIdempotentElem (1 : Matrix κ κ C(X, ℂ))) :
    HasSection p (fun _ _ => 1) (ofIdem (G := G) 1 he) :=
  hasSection_ofIdem hp he (s := fun _ _ => 1) continuous_const
    (fun _ h => one_ne_zero (congrFun h default)) (fun x => by simp) (fun x v => ⟨v default, by
      ext i; simp [Unique.eq_default i]⟩) fun _ _ _ => (one_smul _ _).symm

variable (G) in
/-- The trivial line has a constant section. -/
theorem hasSection_one (hp : Continuous p) : HasSection p (fun _ _ => 1) (one G X) :=
  hasSection_ofIdem_one G hp IsIdempotentElem.one

/-- The product of two lines. -/
theorem HasSection.mul (ha : HasSection p c a) (hb : HasSection p d b) :
    HasSection p (fun x y => c x y * d x y) (mul a b) := by
  obtain ⟨κ, _, _, e, he, F, H, hF, hH, h1, h2, h3, rfl⟩ := ha
  obtain ⟨κ', _, _, e', he', F', H', hF', hH', h1', h2', h3', rfl⟩ := hb
  refine ⟨κ × κ', inferInstance, inferInstance, tensorMatrix (AlgHom.id ℂ _) (AlgHom.id ℂ _) e e',
    isIdempotentElem_tensorMatrix (isCommutingPair_id G X) he he',
    fun x => of fun k i => F x k.1 i * F' x k.2 i, fun x => of fun i k => H x i k.1 * H' x i k.2,
    continuous_matrix fun k i => (hF.matrix_elem _ _).mul (hF'.matrix_elem _ _),
    continuous_matrix fun i k => (hH.matrix_elem _ _).mul (hH'.matrix_elem _ _), fun x => ?_,
    fun x => ?_, fun x y hxy => ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun (h1 x) i) j
    have h' := congrFun (congrFun (h1' x) i) j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, of_apply] at h h' ⊢
    refine Eq.trans ?_ (congrArg₂ (· * ·) h h' |>.trans (one_mul _))
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_mul_mul_comm ..
  · ext i j
    refine (congrArg₂ (· * ·) (congrFun (congrFun (h2 x) i.1) j.1)
      (congrFun (congrFun (h2' x) i.2) j.2)).trans ?_
    simp [Matrix.mul_apply, mul_mul_mul_comm]
  · ext i j
    simp [h3 x y hxy, h3' x y hxy, mul_mul_mul_comm]
  · exact ((k0Product_idemClass (isCommutingPair_id G X) _ he _ _ he' _).trans
      (idemClass_eq_ofIdem (MonoidHom.ext fun g => one_kronecker_one) _ _ _)).symm

/-- The product of several lines. -/
theorem HasSection.prod (hp : Continuous p) : ∀ {n : ℕ} {c : Fin n → P → P → ℂ}
    {a : Fin n → SpaceK G X}, (∀ i, HasSection p (c i) (a i)) →
      HasSection p (fun x y => ∏ i, c i x y) (prod a)
  | 0, _, _, _ => hasSection_one G hp
  | _ + 1, c, _, h => ((h 0).mul (HasSection.prod hp fun i => h i.succ)).congr fun x y _ =>
    (Fin.prod_univ_succ fun i => c i x y).symm

end Line

end KTheory.SpaceK

end
