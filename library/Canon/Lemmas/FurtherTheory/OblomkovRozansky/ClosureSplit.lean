/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FibreDivision
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LeadingRetract
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictDescent
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.OblomkovRozansky.ClosureRestriction

/-!
# The closure of a factorization on two strands

On two strands the closure of a factorization is a complex of polynomials in the entry of `Y'`.  If
its differential multiplies by the difference of the entries of `Y'` and `Y`, from one half of the
factorization to the other, then only the second half survives, at `Y' = Y`.

## Main results

* `FurtherTheory.nonempty_closure_iso_of_split`: the isomorphism in the derived category.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

/-- The map of a linear map that commutes with the group, the parities and the differentials. -/
def homOfLinear {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
    {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {X Y : MixedFactorization S F}
    (J : X.carrier →ₗ[ℂ] Y.carrier) (heven : ∀ w, Y.sign (J w) = J (X.sign w))
    (hrep : ∀ g w, J (X.rep g w) = Y.rep g (J w))
    (hdiff : ∀ T z w, J (X.diff T z w) = Y.diff T z (J w)) : X ⟶ Y where
  field := Forms.single ∅ fun _ => J
  homogeneous := isHomogeneous_single_empty (fun _ => const_mem_regularMaps _)
    (by simpa using fun _ => heven) fun _ _ _ => by simpa using hrep _ _
  comm := by
    have h : S.IsHomogeneous X.rep X.sign Y.rep Y.sign 0 (Forms.single ∅ fun _ => J) :=
      isHomogeneous_single_empty (fun _ => const_mem_regularMaps _)
        (by simpa using fun _ => heven) fun _ _ _ => by simpa using hrep _ _
    refine EquivariantFactorization.comm_of_const X.rational Y.rational X.sign_sign Y.sign_sign
      h.regular h.parity X.homogeneous.parity Y.homogeneous.parity fun w => ?_
    have hw : (fun (T : Finset (Root n ℓ)) z => J (Forms.single ∅ (fun _ : S.Point => w) T z)) =
        Forms.single ∅ fun _ => J w := funext fun T => funext fun z => by
      by_cases hT : T = ∅
      · simp [hT, Forms.single_apply_self]
      · simp [Forms.single_apply_ne hT]
    have hc := ceOn_pointwise (L := fun _ => J) X.rational Y.rational
      (fun _ => const_mem_regularMaps _) (fun a t _ => hrep (rootSubgroup (G := G) a t))
      Finset.univ (const_mem_cochains (S := S) w)
    rw [act_single_empty_of_even X.sign_sign fun _ => heven,
      act_single_empty_of_even X.sign_sign fun _ => heven, hw]
    rw [hw] at hc
    funext T z
    have e : J (S.totalOp X.rep X.sign X.diff (Forms.single ∅ fun _ => w) T z) =
      J (S.ce X.rep (Forms.single ∅ fun _ => w) T z) +
        J (S.act X.sign X.sign X.diff (Forms.single ∅ fun _ => w) T z) := map_add J _ _
    rw [e, act_single_const, hdiff, ← act_single_const (σ := Y.sign) (σ' := Y.sign)]
    exact congrArg (· + _) (congrFun (congrFun hc T) z).symm

open KnorrerPair (divide coordinate_smul_divide eq_of_coordinate_smul)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-! ### Division by the difference from a point of the fibre -/

theorem comp_mem_of_entries {n : ℕ} {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {y : Z → strictUpper n}
    (hy : ∀ i j, (fun z => (y z).1 i j) ∈ R) {a : strictUpper n → ℂ} (ha : a ∈ strictRing n) :
    (fun z => a (y z)) ∈ R := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact hy p.1 p.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The regular maps on the fibre, translated. -/
def translateFibre (y : strictUpper 2) : fibreMaps 2 W →ₗ[ℂ] fibreMaps 2 W where
  toFun u := ⟨fun A : strictUpper 2 => u.1 (A + y : strictUpper 2),
    comp_mem_regularMaps (R := strictRing 2) (fun A : strictUpper 2 => A + y)
      (fun _ => comp_mem_of_entries fun i j =>
        add_mem (entry_mem_strictRing i j) (Subalgebra.algebraMap_mem _ (y.1 i j))) u.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The quotient of a regular map on the fibre, without its value at `y`, by the difference of the
coordinate from that of `y`. -/
def divideAt (y : strictUpper 2) : fibreMaps 2 W →ₗ[ℂ] fibreMaps 2 W :=
  translateFibre (-y) ∘ₗ divide ∘ₗ translateFibre y

theorem coordinate_smul_divideAt (y : strictUpper 2) (u : fibreMaps 2 W) (A : strictUpper 2) :
    (A.1 0 1 - y.1 0 1) • (divideAt y u).1 A = u.1 A - u.1 y := by
  have h := coordinate_smul_divide (translateFibre y u) (A + -y)
  have e₁ : (translateFibre y u).1 (A + -y : strictUpper 2) = u.1 A :=
    congrArg u.1 (neg_add_cancel_right A y)
  have e₂ : (translateFibre y u).1 (0 : strictUpper 2) = u.1 y := congrArg u.1 (zero_add y)
  rw [e₁, e₂] at h
  refine Eq.trans ?_ h
  rw [show (A + -y : strictUpper 2).1 0 1 = A.1 0 1 - y.1 0 1 from (sub_eq_add_neg _ _).symm]
  rfl

/-- The quotient is determined by its product with the difference. -/
theorem divideAt_eq {y : strictUpper 2} {u g : fibreMaps 2 W}
    (h : ∀ A : strictUpper 2, (A.1 0 1 - y.1 0 1) • g.1 A = u.1 A - u.1 y) : divideAt y u = g := by
  have e : translateFibre y (divideAt y u) = translateFibre y g :=
    eq_of_coordinate_smul fun A => by
      have h₁ := coordinate_smul_divideAt y u (A + y)
      have h₂ := h (A + y)
      have hc : (A + y : strictUpper 2).1 0 1 - y.1 0 1 = A.1 0 1 := add_sub_cancel_right _ _
      rw [hc] at h₁ h₂
      exact h₁.trans h₂.symm
  refine Subtype.ext (funext fun A : strictUpper 2 => ?_)
  have h := congrFun (congrArg Subtype.val e) (A - y : strictUpper 2)
  have hA : (A - y + y : strictUpper 2) = A := sub_add_cancel A y
  exact (congrArg (divideAt y u).1 hA).symm.trans (h.trans (congrArg g.1 hA))

/-- The quotient of a product by a difference. -/
private theorem smul_quotient_mul {a a' b b' c : ℂ} {v q r : W} (hq : c • q = b • v - b' • v)
    (hr : c • r = a • v - a' • v) :
    c • (a • q + b' • r) = (a * b) • v - (a' * b') • v := by
  rw [smul_add, smul_comm c a, smul_comm c b', hq, hr]
  module

/-- The quotient depends regularly on the point. -/
theorem divideAt_mem_regularMaps {Z : Type*} {R : Subalgebra ℂ (Z → ℂ)} {y : Z → strictUpper 2}
    (hy : ∀ i j, (fun z => (y z).1 i j) ∈ R) (u : fibreMaps 2 W) :
    (fun z => divideAt (y z) u) ∈ regularMaps R (fibreMaps 2 W) := by
  suffices key : ∀ a (ha : a ∈ strictRing 2) (v : W), (fun z => divideAt (y z)
      (⟨fun A => a A • v, smul_vec_mem_regularMaps ha v⟩ : fibreMaps 2 W)) ∈
        regularMaps R (fibreMaps 2 W) by
    obtain ⟨_, h⟩ := regularMaps_induction (P := fun u => ∃ hu : u ∈ fibreMaps 2 W,
      (fun z => divideAt (y z) (⟨u, hu⟩ : fibreMaps 2 W)) ∈ regularMaps R (fibreMaps 2 W)) u.2
      (fun a ha v => ⟨_, key a ha v⟩) fun f g ⟨hf, hf'⟩ ⟨hg, hg'⟩ =>
        ⟨add_mem hf hg, by
          convert add_mem hf' hg' using 1
          exact funext fun z => map_add (divideAt (y z)) ⟨f, hf⟩ ⟨g, hg⟩⟩
    exact h
  intro a ha v
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    by_cases h : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := h
      convert const_mem_regularMaps (R := R) (⟨fun _ => v, const_mem_regularMaps v⟩ : fibreMaps 2 W)
        using 1
      exact funext fun z => divideAt_eq fun A => sub_smul _ _ _
    · have h0 : ∀ A : strictUpper 2, A.1 i j = 0 := fun A => A.2 i j (by
        fin_cases i <;> fin_cases j <;> simp at h ⊢)
      convert Submodule.zero_mem (regularMaps R (fibreMaps 2 W)) using 1
      exact funext fun z => divideAt_eq fun A => (smul_zero _).trans <| Eq.symm <|
        (congrArg₂ (fun s t : ℂ => s • v - t • v) (h0 A) (h0 (y z))).trans (sub_self _)
  | algebraMap c =>
    convert Submodule.zero_mem (regularMaps R (fibreMaps 2 W)) using 1
    exact funext fun z => divideAt_eq fun A => (smul_zero _).trans (sub_self (c • v)).symm
  | add a b ha hb iha ihb =>
    convert add_mem iha ihb using 1
    refine funext fun z => ?_
    refine Eq.trans ?_ (map_add (divideAt (y z)) _ _)
    exact congrArg _ (Subtype.ext (funext fun A => add_smul _ _ _))
  | mul a b ha hb iha ihb =>
    let m : fibreMaps 2 W →ₗ[ℂ] fibreMaps 2 W :=
      { toFun := fun u => ⟨fun A => a A • u.1 A, smul_mem_regularMaps ha u.2⟩
        map_add' := fun u w => Subtype.ext (funext fun A => smul_add _ _ _)
        map_smul' := fun c u => Subtype.ext (funext fun A => smul_comm _ _ _) }
    convert add_mem (linearMap_comp_mem_regularMaps m ihb)
      (smul_mem_regularMaps (comp_mem_of_entries hy hb) iha) using 1
    refine funext fun z => divideAt_eq fun A => ?_
    have h₁ := coordinate_smul_divideAt (y z) ⟨_, smul_vec_mem_regularMaps hb v⟩ A
    have h₂ := coordinate_smul_divideAt (y z) ⟨_, smul_vec_mem_regularMaps ha v⟩ A
    exact smul_quotient_mul h₁ h₂

theorem divideAt_fibreMap {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] (L : W →ₗ[ℂ] W') (y : strictUpper 2) (u : fibreMaps 2 W) :
    divideAt y (fibreMap L u) = fibreMap L (divideAt y u) :=
  divideAt_eq fun A => ((map_smul L _ _).symm.trans
    (congrArg L (coordinate_smul_divideAt y u A))).trans (map_sub L _ _)

/-! ### The retract -/

/-- The matrix `Y` of a triple, in `𝔫`. -/
def lastStrict {n : ℕ} (p : (freeTripleSpace n).Point) : strictUpper n :=
  ⟨p.Y, fun _ _ h => p.strictlyUpper h⟩

/-- The character `λ² μ b₁₁ / b₂₂` of the difference of the entries of `Y'` and `Y`, divided by the
weight `μ` of a differential. -/
def differenceCharacter : EquivGroup Unit 2 1 →* ℂˣ where
  toFun h := h.2.2.1 ^ 2 * h.2.2.2 * OblomkovRozansky.borelEntry 0 (h.2.1 0) *
    (OblomkovRozansky.borelEntry 1 (h.2.1 0))⁻¹
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, mul_pow, _root_.mul_inv_rev]
    ac_rfl

/-- The coordinate of the fibre has the character of the difference, times `μ`. -/
theorem diagonalHom_smul_apply (h : EquivGroup Unit 2 1) (A : strictUpper 2) :
    (diagonalHom 2 h • A).1 0 1 = ((differenceCharacter h * h.2.2.2 : ℂˣ) : ℂ) * A.1 0 1 := by
  have hb : ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val 1 1 =
      ((OblomkovRozansky.borelEntry 1 (h.2.1 0))⁻¹ : ℂˣ) :=
    (eq_inv_of_mul_eq_one_right (borel_diag_mul_inv (h.2.1 0) 1)).trans
      (Units.val_inv_eq_inv_val (OblomkovRozansky.borelEntry 1 (h.2.1 0))).symm
  have e : (diagonalHom 2 h • A).1 0 1 = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) *
      ((h.2.1 0 : GL (Fin 2) ℂ).val * A.1 * ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val) 0 1 := rfl
  have h00 : A.1 0 0 = 0 := A.2 0 0 le_rfl
  have h10 : A.1 1 0 = 0 := A.2 1 0 (by decide)
  have h11 : A.1 1 1 = 0 := A.2 1 1 le_rfl
  rw [e]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, h11, hb]
  simp only [differenceCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
    Units.val_pow_eq_pow_val]
  rw [show ((OblomkovRozansky.borelEntry 0 (h.2.1 0) : ℂˣ) : ℂ) = (h.2.1 0 : GL (Fin 2) ℂ).val 0 0
    from rfl]
  ring

theorem lastStrict_smul {n : ℕ} (h : EquivGroup Unit n 1) (p : (freeTripleSpace n).Point) :
    lastStrict (h • p) = diagonalHom n h • lastStrict p :=
  strictPart_smul (n := n) h (p, lastStrict p)

variable {P K : MixedFactorization (freeTripleSpace 2) fun _ => 0}

/-- **A factorization whose differential divides by the difference of two matrices.**  If the
elements of `P` are the regular maps of a matrix `Y'` to two copies of those of `K`, and if the
differential multiplies by the difference of the entries of `Y'` and `Y`, from the first copy to the
second, then `P` has the descent of `K`. -/
theorem nonempty_descent_iso_of_split (e : P.carrier ≃ₗ[ℂ] fibreMaps 2 (K.carrier × K.carrier))
    (hsign : ∀ u (A : strictUpper 2),
      (e (P.sign u)).1 A = (-K.sign ((e u).1 A).1, K.sign ((e u).1 A).2))
    (hrep : ∀ h u (A : strictUpper 2), (e (P.rep h u)).1 A =
      ((differenceCharacter h : ℂ)⁻¹ • K.rep h ((e u).1 ((diagonalHom 2 h)⁻¹ • A)).1,
        K.rep h ((e u).1 ((diagonalHom 2 h)⁻¹ • A)).2))
    (hdiff : ∀ p u (A : strictUpper 2), (e (P.diff ∅ p u)).1 A = (-K.diff ∅ p ((e u).1 A).1,
      (A.1 0 1 - (lastStrict p).1 0 1) • ((e u).1 A).1 + K.diff ∅ p ((e u).1 A).2))
    (hcorr : ∀ T, T ≠ ∅ → ∀ p u, (∀ A : strictUpper 2, ((e u).1 A).1 = 0) → P.diff T p u = 0)
    (hK : ∀ T, T ≠ ∅ → K.diff T = 0) : Nonempty ((stableQuasiIsos 2).Q.obj ((descent 2).obj K) ≅
      (stableQuasiIsos 2).Q.obj ((descent 2).obj P)) := by
  have hext : ∀ {u u' : P.carrier}, (∀ A : strictUpper 2, (e u).1 A = (e u').1 A) → u = u' :=
    fun h => e.injective (Subtype.ext (funext h))
  let J : K.carrier →ₗ[ℂ] P.carrier := e.symm.toLinearMap ∘ₗ
    (LinearMap.pi fun _ => LinearMap.inr ℂ _ _).codRestrict
      (fibreMaps 2 (K.carrier × K.carrier)) fun _ => const_mem_regularMaps _
  have hJ : ∀ v (A : strictUpper 2), (e (J v)).1 A = (0, v) := fun v A =>
    congrFun (congrArg Subtype.val (e.apply_symm_apply _)) A
  let i : K ⟶ P := homOfLinear J
    (fun v => hext fun A => by rw [hsign, hJ, hJ, map_zero, neg_zero])
    (fun h v => hext fun A => by rw [hrep, hJ, hJ, map_zero, smul_zero])
    (fun T p v => by
      by_cases hT : T = ∅
      · exact hext fun A => by rw [hT, hdiff, hJ, hJ, map_zero, neg_zero, smul_zero, zero_add]
      · rw [hcorr T hT p (J v) fun A => by rw [hJ], hK T hT]
        exact map_zero J)
  let p : (freeTripleSpace 2).Point → P.carrier →ₗ[ℂ] K.carrier := fun z =>
    LinearMap.snd ℂ _ _ ∘ₗ LinearMap.proj (lastStrict z) ∘ₗ
      (fibreMaps 2 (K.carrier × K.carrier)).subtype ∘ₗ e.toLinearMap
  let second : P.carrier →ₗ[ℂ] fibreMaps 2 K.carrier :=
    fibreMap (LinearMap.snd ℂ _ _) ∘ₗ e.toLinearMap
  let h : (freeTripleSpace 2).Point → P.carrier →ₗ[ℂ] P.carrier := fun z =>
    e.symm.toLinearMap ∘ₗ fibreMap (LinearMap.inl ℂ _ _) ∘ₗ divideAt (lastStrict z) ∘ₗ second
  have hh : ∀ z u (A : strictUpper 2), (e (h z u)).1 A =
      ((divideAt (lastStrict z) (second u)).1 A, 0) := fun z u A =>
    congrFun (congrArg Subtype.val (e.apply_symm_apply _)) A
  have hreg : ∀ i j, (fun z : FreeTriple 2 => (lastStrict z).1 i j) ∈ FreeTriple.functions 2 :=
    fun i j => (FreeTriple.entry 1 i j).2
  have hi := stableQuasiIsos_map_descent i (I := fun _ => J) rfl (p := p) (h := h)
    (isHomogeneous_single_empty (fun u => ?_) (fun z u => ?_) fun s z u => ?_)
    (isHomogeneous_single_empty (fun u => ?_) (fun z u => ?_) fun s z u => ?_)
    (fun z v => ?_) (fun z v => ?_) fun z u => ?_
  · have := (stableQuasiIsos 2).Q_inverts _ hi
    exact ⟨asIso ((stableQuasiIsos 2).Q.map ((descent 2).map i))⟩
  · exact linearMap_comp_mem_regularMaps (LinearMap.snd ℂ _ _)
      (comp_mem_regularMaps lastStrict (fun _ => comp_mem_of_entries hreg) (e u).2)
  · rw [zpow_zero, one_smul]
    exact (congrArg Prod.snd (hsign u (lastStrict z))).symm
  · rw [zpow_zero, one_smul]
    refine (congrArg Prod.snd (hrep _ u (lastStrict (strongIncl Unit 2 1 s • z)))).trans ?_
    rw [lastStrict_smul, inv_smul_smul]
    rfl
  · exact linearMap_comp_mem_regularMaps (e.symm.toLinearMap ∘ₗ fibreMap (LinearMap.inl ℂ _ _))
      (divideAt_mem_regularMaps hreg _)
  · have hu : second (P.sign u) = fibreMap K.sign (second u) :=
      Subtype.ext (funext fun A => congrArg Prod.snd (hsign u A))
    refine hext fun A => ?_
    rw [zpow_neg_one, inv_neg_one, neg_one_smul, hsign, hh, map_neg]
    refine Eq.trans ?_ (congrArg Neg.neg (hh z (P.sign u) A).symm)
    rw [hu, divideAt_fibreMap K.sign, Prod.neg_mk, map_zero, neg_zero]
    rfl
  · let g := strongIncl Unit 2 1 s
    let q := divideAt (lastStrict z) (second u)
    have hf : ∀ A : strictUpper 2, (e ((s.2.2.2 : ℂ) ^ (-1 : ℤ) • P.rep g (h z u))).1 A =
        (((differenceCharacter g * g.2.2.2 : ℂˣ) : ℂ)⁻¹ • K.rep g (q.1 ((diagonalHom 2 g)⁻¹ • A)),
          0) := fun A => by
      refine (congrFun (congrArg Subtype.val (map_smul e ((s.2.2.2 : ℂ) ^ (-1 : ℤ)) _)) A).trans
        ((congrArg (fun w => (s.2.2.2 : ℂ) ^ (-1 : ℤ) • w) (hrep g (h z u) A)).trans ?_)
      rw [hh, map_zero, Prod.smul_mk, smul_zero, smul_smul, zpow_neg_one, Units.val_mul,
        mul_inv_rev]
      rfl
    refine hext fun A => (hh (g • z) (P.rep g u) A).trans (Eq.trans ?_ (hf A).symm)
    refine congrArg (·, (0 : K.carrier)) ((congrFun (congrArg Subtype.val (divideAt_eq
      (g := fibreMap (LinearMap.fst ℂ _ _) (e ((s.2.2.2 : ℂ) ^ (-1 : ℤ) • P.rep g (h z u))))
      fun A => ?_)) A).trans (congrArg Prod.fst (hf A)))
    have hc := (differenceCharacter g * g.2.2.2).ne_zero
    have hr : ∀ A : strictUpper 2, (second (P.rep g u)).1 A =
        K.rep g ((second u).1 ((diagonalHom 2 g)⁻¹ • A)) := fun A => congrArg Prod.snd (hrep g u A)
    have hA := diagonalHom_smul_apply g ((diagonalHom 2 g)⁻¹ • A)
    rw [smul_inv_smul] at hA
    rw [hr, hr, lastStrict_smul, inv_smul_smul, ← map_sub, ← coordinate_smul_divideAt,
      map_smul (K.rep g), hA, diagonalHom_smul_apply, ← mul_sub]
    refine (congrArg (_ • ·) (congrArg Prod.fst (hf A))).trans ?_
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ hc, one_mul]
  · exact congrArg Prod.snd (hJ v (lastStrict z))
  · refine hext fun A => ?_
    rw [hh, map_zero, divideAt_eq (g := 0) fun A => ?_]
    · rfl
    · refine (smul_zero _).trans (sub_eq_zero.2 ?_).symm
      exact congrArg Prod.snd ((hJ v A).trans (hJ v _).symm)
  · have hq := coordinate_smul_divideAt (lastStrict z) (second u)
    have hs : ∀ A : strictUpper 2, (second (P.diff ∅ z u)).1 A =
        (A.1 0 1 - (lastStrict z).1 0 1) • ((e u).1 A).1 + K.diff ∅ z ((second u).1 A) := fun A =>
      congrArg Prod.snd (hdiff z u A)
    have hd : divideAt (lastStrict z) (second (P.diff ∅ z u)) =
        fibreMap (LinearMap.fst ℂ _ _) (e u) +
          fibreMap (K.diff ∅ z) (divideAt (lastStrict z) (second u)) := divideAt_eq fun A => by
      rw [hs, hs, sub_self, zero_smul, zero_add, add_sub_assoc, ← map_sub, ← hq, map_smul]
      exact smul_add _ _ _
    refine hext fun A => ?_
    have e₁ : (e (P.diff ∅ z (h z u) + h z (P.diff ∅ z u) + J (p z u))).1 A =
        (e (P.diff ∅ z (h z u))).1 A + (e (h z (P.diff ∅ z u))).1 A + (e (J (p z u))).1 A := by
      rw [map_add, map_add]
      rfl
    refine e₁.trans ?_
    rw [hdiff, hh, hh, hJ, hd, hq]
    refine Prod.ext ?_ ?_
    · show -K.diff ∅ z ((divideAt (lastStrict z) (second u)).1 A) +
        (((e u).1 A).1 + K.diff ∅ z ((divideAt (lastStrict z) (second u)).1 A)) + 0 = ((e u).1 A).1
      abel
    · show (second u).1 A - (second u).1 (lastStrict z) + K.diff ∅ z 0 + 0 +
        (second u).1 (lastStrict z) = (second u).1 A
      rw [map_zero]
      abel

variable {X : MixedFactorization (configurationSpace 2 2) (potential 2)}

theorem restrictField_empty {n : ℕ} {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V]
    [Module ℂ V] (f : (configurationSpace n 2).Field W V) (q : RestrictedPoint n) :
    OblomkovRozansky.restrictField f ∅ q = f ∅ (closurePoint q) := by
  refine LinearMap.ext fun w => ?_
  simp [OblomkovRozansky.restrictField, mergeField, mergeForms, splitRoots]

/-- **The closure of a factorization on two strands.**  If the differential at the points
`(X, 1, Y', 1, Y)` multiplies by the difference of the entries of `Y'` and `Y`, from one half of the
factorization to the other, then its complex is that of the other half. -/
theorem nonempty_closure_iso_of_split (φ : X.carrier ≃ₗ[ℂ] K.carrier × K.carrier)
    (hsign : ∀ w, φ (closureSign X w) = (-K.sign (φ w).1, K.sign (φ w).2))
    (hrep : ∀ h w, φ (closureRep X h w) =
      ((differenceCharacter h : ℂ)⁻¹ • K.rep h (φ w).1, K.rep h (φ w).2))
    (hdiff : ∀ (q : RestrictedPoint 2) w, φ (X.diff ∅ (closurePoint q) w) =
      (-K.diff ∅ q.triple (φ w).1,
        (q.Y' 0 1 - q.triple.Y 0 1) • (φ w).1 + K.diff ∅ q.triple (φ w).2))
    (hcorr : ∀ T, T ≠ ∅ → ∀ q v, OblomkovRozansky.restrictField X.diff T q (φ.symm (0, v)) = 0)
    (hK : ∀ T, T ≠ ∅ → K.diff T = 0) (hs : IsStrict K.rep K.rep 1 K.diff) :
    Nonempty ((stableQuasiIsos 2).Q.obj (invariantComplex (restrictToClosureObj X)) ≅
      (stableQuasiIsos 2).Q.obj (sectionsComplex K hs)) := by
  obtain ⟨i⟩ := nonempty_descent_iso_of_split (P := closedReduction X) (K := K)
    (LinearEquiv.ofLinearMap (fibreMap φ.toLinearMap) (fibreMap φ.symm.toLinearMap)
      (LinearMap.ext fun u => Subtype.ext (funext fun A => φ.apply_symm_apply _))
      (LinearMap.ext fun u => Subtype.ext (funext fun A => φ.symm_apply_apply _)))
    (fun u A => (congrArg φ (sign_closedReduction X u A)).trans (hsign _))
    (fun h u A => (congrArg φ (rep_closedReduction X h u A)).trans (hrep h _))
    (fun p u A => (congrArg φ ((diff_closedReduction X ∅ p u A).trans
      (LinearMap.congr_fun (restrictField_empty X.diff (p, A)) _))).trans (hdiff (p, A) _))
    (fun T hT p u hu => Subtype.ext (funext fun A => by
      refine (diff_closedReduction X T p u A).trans ?_
      have h : u.1 A = φ.symm (0, (φ (u.1 A)).2) :=
        φ.eq_symm_apply.2 (Prod.ext (hu A) rfl)
      exact (congrArg _ h).trans (hcorr T hT (p, A) _))) hK
  obtain ⟨j⟩ := nonempty_sectionsComplex_iso hK hs
  obtain ⟨k⟩ := nonempty_closure_iso X
  exact ⟨((stableQuasiIsos 2).Q.mapIso k).symm ≪≫ i.symm ≪≫ j.symm⟩

end FurtherTheory
