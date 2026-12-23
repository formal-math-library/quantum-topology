import Canon.Lemmas.FreeFermion.Phases
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Changes of generators

A natural way of turning representations of one set of symmetry data into representations of
another induces a homomorphism of phases.  The basic changes are renaming or forgetting generators
and adjoining the product of two generators times a fourth root of unity.

## Main definitions

* `FreeFermion.Change`, `FreeFermion.Change.relabel`, `FreeFermion.Change.adjoin`.
* `FreeFermion.Change.push`, `FreeFermion.Change.equiv`: the induced maps of phases.
-/

namespace FreeFermion

open Matrix

/-- A conjugation by the exclusive or of two flags. -/
lemma cj_xor {n m : Type*} (a b : Bool) (A : Matrix n m ℂ) : cj (a ^^ b) A = cj a (cj b A) := by
  cases a <;> cases b <;> simp

/-- A natural transformation of representations of `G` into representations of `G'`. -/
structure Change (G G' : Symm) where
  /-- The new representation. -/
  rep : ∀ {n : Type} [Fintype n] [DecidableEq n], Rep G n → Rep G' n
  /-- Intertwiners are preserved. -/
  nat : ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (R : Rep G n)
    (S : Rep G m) (W : Matrix n m ℂ), (∀ i, W * S.U i = R.U i * cj (G.anti i) W) →
      ∀ k, W * (rep S).U k = (rep R).U k * cj (G'.anti k) W

namespace Change

variable {G G' G'' : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {τ' : G'.ι → C(X, X)} {τ'' : G''.ι → C(X, X)} {Y : Set X}
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- One change after another. -/
def trans (F : Change G G') (F' : Change G' G'') : Change G G'' where
  rep R := F'.rep (F.rep R)
  nat R S W h := F'.nat _ _ W (F.nat R S W h)

/-- The change of a direct sum. -/
lemma rep_sum (F : Change G G') (R : Rep G n) (S : Rep G m) :
    F.rep (R.sum S) = (F.rep R).sum (F.rep S) := by
  ext1; funext k
  have h₁ := F.nat (R.sum S) R (fromRows (1 : Matrix n n ℂ) (0 : Matrix m n ℂ))
    (fun i => by
      cases G.anti i <;>
        simp [Rep.sum, cj, fromRows_mul, fromBlocks_mul_fromRows, fromRows_map]) k
  have h₂ := F.nat (R.sum S) S (fromRows (0 : Matrix n m ℂ) (1 : Matrix m m ℂ))
    (fun i => by
      cases G.anti i <;>
        simp [Rep.sum, cj, fromRows_mul, fromBlocks_mul_fromRows, fromRows_map]) k
  have hcj : ∀ {p : Type} (A : Matrix n p ℂ) (B : Matrix m p ℂ),
      cj (G'.anti k) (fromRows A B) =
        fromRows (cj (G'.anti k) A) (cj (G'.anti k) B) := fun A B => by
    cases G'.anti k <;> simp [cj, fromRows_map]
  rw [hcj, fromRows_mul, Matrix.one_mul, Matrix.zero_mul, cj_one, cj_zero,
    ← fromBlocks_toBlocks ((F.rep (R.sum S)).U k), fromBlocks_mul_fromRows, fromRows_inj.eq_iff]
    at h₁ h₂
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add] at h₁ h₂
  rw [← fromBlocks_toBlocks ((F.rep (R.sum S)).U k), ← h₁.1, ← h₁.2, ← h₂.1, ← h₂.2]
  rfl

/-- The change keeps Hamiltonians for the actions `τ` and `τ'`. -/
def Respects (F : Change G G') (τ : G.ι → C(X, X)) (τ' : G'.ι → C(X, X)) : Prop :=
  ∀ {n : Type} [Fintype n] [DecidableEq n] (R : Rep G n) (H : X → Matrix n n ℂ),
    IsHam R τ H → IsHam (F.rep R) τ' H

/-- Respecting actions composes. -/
lemma Respects.trans {F : Change G G'} {F' : Change G' G''} (h : F.Respects τ τ')
    (h' : F'.Respects τ' τ'') : (F.trans F').Respects τ τ'' :=
  fun R H hH => h' _ H (h R H hH)

/-- Respecting actions passes to the cylinder. -/
lemma Respects.cylinder {F : Change G G'} (h : F.Respects τ τ') :
    F.Respects (cylinderAct τ) (cylinderAct τ') := by
  intro n _ _ R H hH
  refine ⟨hH.continuous, hH.herm, hH.unit, fun i p => ?_⟩
  exact (h R (fun x => H (x, p.2)) (hH.comp (cylinderSection p.2) fun _ _ => rfl)).equiv i p.1

/-- The pair obtained by a change. -/
@[simps]
def data (F : Change G G') (h : F.Respects τ τ') (d : Data G τ Y n) : Data G' τ' Y n where
  rep := F.rep d.rep
  H := d.H
  H₀ := d.H₀
  ham := h _ _ d.ham
  ham₀ := h _ _ d.ham₀
  eqOn := d.eqOn

/-- The homomorphism of phases induced by a change. -/
noncomputable def push (F : Change G G') (h : F.Respects τ τ') :
    Phases G τ Y →+ Phases G' τ' Y :=
  Phases.lift (fun d => Phases.cls (F.data h d))
    (fun W hW => Phases.cls_iso (W := W)
      ⟨hW.isometry, hW.coisometry, F.nat _ _ W hW.rep, hW.ham, hW.ham₀⟩)
    (fun _ hd => Phases.cls_eq_zero _ hd)
    (fun d d' => by
      rw [← Phases.cls_sum]
      congr 1
      simp only [data, Data.sum, rep_sum])
    (fun P => Phases.cls_homotopy (F.data h.cylinder P))

/-- The induced map on a class. -/
@[simp] lemma push_cls (F : Change G G') (h : F.Respects τ τ') (d : Data G τ Y n) :
    F.push h (Phases.cls d) = Phases.cls (F.data h d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- Mutually inverse changes give an isomorphism of phases. -/
noncomputable def equiv (F : Change G G') (F' : Change G' G) (h : F.Respects τ τ')
    (h' : F'.Respects τ' τ)
    (left : ∀ {n : Type} [Fintype n] [DecidableEq n] (R : Rep G n) (i : G.ι),
      (F'.rep (F.rep R)).U i = R.U i)
    (right : ∀ {n : Type} [Fintype n] [DecidableEq n] (R : Rep G' n) (i : G'.ι),
      (F.rep (F'.rep R)).U i = R.U i) :
    Phases G τ Y ≃+ Phases G' τ' Y :=
  AddMonoidHom.toAddEquiv (F.push h) (F'.push h')
    (Phases.hom_ext fun d => by
      simp only [AddMonoidHom.comp_apply, push_cls, AddMonoidHom.id_apply]
      congr 1
      obtain ⟨R, H, H₀, _, _, _⟩ := d
      simp only [data, Data.mk.injEq, and_true]
      exact Rep.ext (funext (left R)))
    (Phases.hom_ext fun d => by
      simp only [AddMonoidHom.comp_apply, push_cls, AddMonoidHom.id_apply]
      congr 1
      obtain ⟨R, H, H₀, _, _, _⟩ := d
      simp only [data, Data.mk.injEq, and_true]
      exact Rep.ext (funext (right R)))

/-- Renaming or forgetting generators. -/
def relabel (f : G'.ι → G.ι) (hanti : ∀ k, G.anti (f k) = G'.anti k)
    (hsq : ∀ k, G.sq (f k) = G'.sq k) (hrel : ∀ k l, G.rel (f k) (f l) = G'.rel k l) :
    Change G G' where
  rep R :=
    { U := fun k => R.U (f k)
      unitary := fun k => R.unitary _
      sq_mul := fun k => by rw [← hanti, ← hsq]; exact R.sq_mul _
      comm := fun k l => by rw [← hanti k, ← hanti l, ← hrel]; exact R.comm _ _ }
  nat R S W h k := by
    simp only
    rw [← hanti]
    exact h _

/-- Renaming respects actions renamed alike. -/
lemma respects_relabel (f : G'.ι → G.ι) (hanti) (hsq) (hrel) (hc : ∀ k, G.c (f k) = G'.c k)
    (hτ : ∀ k x, τ' k x = τ (f k) x) :
    (relabel (G := G) (G' := G') f hanti hsq hrel).Respects τ τ' := by
  intro n _ _ R H hH
  refine ⟨hH.continuous, hH.herm, hH.unit, fun k x => ?_⟩
  have := hH.equiv (f k) x
  simp only [EquivAt, relabel] at this ⊢
  rw [← hanti, ← hc, hτ]
  exact this

end Change

/-- `-1` if the flag is set. -/
def flagSign (w : Bool) : ℤˣ := bif w then -1 else 1

/-- The data with the product of the generators `i` and `j` adjoined, times the phase `s` or, if
`w`, `s * I`. -/
@[simps]
def Symm.adjoin (G : Symm) (i j : G.ι) (w : Bool) : Symm where
  ι := Option G.ι
  anti k := k.elim (G.anti i ^^ G.anti j) G.anti
  c k := k.elim (G.c i * G.c j) G.c
  sq k := k.elim (flagSign (w && !(G.anti i ^^ G.anti j)) * (G.rel j i * G.sq i * G.sq j)) G.sq
  rel k l := k.elim (l.elim 1 fun l => flagSign (w && G.anti l) * (G.rel i l * G.rel j l))
    fun k => l.elim (flagSign (w && G.anti k) * (G.rel k i * G.rel k j)) fun l => G.rel k l

/-- The action of the adjoined product. -/
def adjoinAct {G : Symm} {X : Type} [TopologicalSpace X] (τ : G.ι → C(X, X)) (i j : G.ι)
    (w : Bool) : (G.adjoin i j w).ι → C(X, X) :=
  fun k => k.elim ((τ i).comp (τ j)) τ

namespace Change

/-- The phase of an adjoined product. -/
noncomputable def phase (s : ℤˣ) (w : Bool) : ℂ := sgn s * bif w then Complex.I else 1

/-- The phase has modulus one. -/
lemma conj_mul_phase (s : ℤˣ) (w : Bool) : (starRingEnd ℂ) (phase s w) * phase s w = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases w <;> simp [phase]

/-- The phase is real up to its flag. -/
lemma phase_eq (s : ℤˣ) (w a : Bool) :
    phase s w =
      sgn (flagSign (w && a)) * bif a then (starRingEnd ℂ) (phase s w) else phase s w := by
  cases w <;> cases a <;> simp [phase, flagSign]

/-- The square of the phase. -/
lemma phase_mul (s : ℤˣ) (w a : Bool) :
    (phase s w * bif a then (starRingEnd ℂ) (phase s w) else phase s w) =
      sgn (flagSign (w && !a)) := by
  cases a
  · rcases Int.units_eq_one_or s with rfl | rfl <;> cases w <;> simp [phase, flagSign]
  · simpa [flagSign, mul_comm] using conj_mul_phase s w

variable {G : Symm} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The matrix of an adjoined product. -/
noncomputable def prodU (R : Rep G n) (i j : G.ι) : Matrix n n ℂ :=
  R.U i * cj (G.anti i) (R.U j)

/-- A product commutes past a generator up to both signs. -/
lemma prodU_comm (R : Rep G n) (i j k : G.ι) :
    prodU R i j * cj (G.anti i ^^ G.anti j) (R.U k) =
      (sgn (G.rel i k) * sgn (G.rel j k)) • (R.U k * cj (G.anti k) (prodU R i j)) := by
  calc prodU R i j * cj (G.anti i ^^ G.anti j) (R.U k)
      = R.U i * cj (G.anti i) (R.U j * cj (G.anti j) (R.U k)) := by
        rw [prodU, cj_xor, cj_mul, Matrix.mul_assoc]
    _ = sgn (G.rel j k) • (R.U i * cj (G.anti i) (R.U k) *
          cj (G.anti i) (cj (G.anti k) (R.U j))) := by
        rw [R.comm, cj_sgn_smul, cj_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = _ := by
        rw [R.comm i k, Matrix.smul_mul, smul_smul, mul_comm (sgn (G.rel j k)), Matrix.mul_assoc,
          cj_comm (G.anti i), ← cj_mul, prodU]

/-- A generator commutes past a product up to both signs. -/
lemma comm_prodU (R : Rep G n) (i j k : G.ι) :
    R.U k * cj (G.anti k) (prodU R i j) =
      (sgn (G.rel k i) * sgn (G.rel k j)) •
        (prodU R i j * cj (G.anti i ^^ G.anti j) (R.U k)) := by
  calc R.U k * cj (G.anti k) (prodU R i j)
      = R.U k * cj (G.anti k) (R.U i) * cj (G.anti i) (cj (G.anti k) (R.U j)) := by
        rw [prodU, cj_mul, Matrix.mul_assoc, cj_comm (G.anti i)]
    _ = sgn (G.rel k i) • (R.U i * cj (G.anti i) (R.U k * cj (G.anti k) (R.U j))) := by
        rw [R.comm k i, Matrix.smul_mul, Matrix.mul_assoc, ← cj_mul]
    _ = _ := by
        rw [R.comm k j, cj_sgn_smul, Matrix.mul_smul, smul_smul, cj_mul, ← Matrix.mul_assoc,
          ← cj_xor, prodU]

/-- The square of a product. -/
lemma prodU_sq (R : Rep G n) (i j : G.ι) :
    prodU R i j * cj (G.anti i ^^ G.anti j) (prodU R i j) =
      (sgn (G.rel j i) * sgn (G.sq i) * sgn (G.sq j)) • (1 : Matrix n n ℂ) := by
  calc prodU R i j * cj (G.anti i ^^ G.anti j) (prodU R i j)
      = R.U i * cj (G.anti i) (R.U j * cj (G.anti j) (R.U i)) * cj (G.anti j) (R.U j) := by
        rw [prodU, cj_mul, cj_xor, cj_xor, cj_mul (G.anti i), 
          cj_comm (G.anti i) (G.anti j) (cj _ _),
          cj_cj]
        simp only [Matrix.mul_assoc]
    _ = sgn (G.rel j i) • (R.U i * cj (G.anti i) (R.U i) *
          (R.U j * cj (G.anti j) (R.U j))) := by
        rw [R.comm, cj_sgn_smul, cj_mul (G.anti i), cj_cj, Matrix.mul_smul, Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [R.sq_mul, R.sq_mul, smul_mul_smul_comm, smul_smul, Matrix.one_mul, mul_assoc]

/-- Adjoining the product of two generators times a phase. -/
noncomputable def adjoin (i j : G.ι) (s : ℤˣ) (w : Bool) : Change G (G.adjoin i j w) where
  rep R :=
    { U := fun k => k.elim (phase s w • prodU R i j) R.U
      unitary := by
        rintro (_ | k)
        · have h : (prodU R i j)ᴴ * prodU R i j = 1 := by
            rw [prodU, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.U i)ᴴ, R.unitary,
              Matrix.one_mul, ← cj_conjTranspose, ← cj_mul, R.unitary, cj_one]
          simp [conjTranspose_smul, smul_smul, h, mul_comm (phase s w), conj_mul_phase]
        · exact R.unitary k
      sq_mul := by
        rintro (_ | k)
        · simp only [Symm.adjoin_anti, Symm.adjoin_sq, Option.elim]
          rw [cj_smul, smul_mul_smul_comm, prodU_sq, smul_smul, phase_mul, sgn_mul, sgn_mul,
            sgn_mul]
        · exact R.sq_mul k
      comm := by
        rintro (_ | k) (_ | l)
        · simp
        · simp only [Symm.adjoin_anti, Symm.adjoin_rel, Option.elim]
          rw [Matrix.smul_mul, prodU_comm, cj_smul, Matrix.mul_smul, smul_smul, smul_smul, sgn_mul,
            sgn_mul]
          congr 1
          conv_lhs => rw [phase_eq s w (G.anti l)]
          ring
        · simp only [Symm.adjoin_anti, Symm.adjoin_rel, Option.elim]
          rw [cj_smul, Matrix.mul_smul, comm_prodU, Matrix.smul_mul, smul_smul, smul_smul, sgn_mul,
            sgn_mul]
          congr 1
          conv_rhs => rw [phase_eq s w (G.anti k)]
          linear_combination (-(sgn (G.rel k i) * sgn (G.rel k j) *
            bif G.anti k then (starRingEnd ℂ) (phase s w) else phase s w)) *
              sgn_mul_self (flagSign (w && G.anti k))
        · exact R.comm k l }
  nat R S W h := by
    rintro (_ | k)
    · simp only [Option.elim, Symm.adjoin_anti]
      rw [Matrix.mul_smul, Matrix.smul_mul, prodU, prodU, ← Matrix.mul_assoc, h,
        Matrix.mul_assoc, ← cj_mul, h, cj_mul, ← Matrix.mul_assoc, ← cj_xor]
    · exact h k

/-- An adjoined product respects the composed action. -/
lemma respects_adjoin {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} (i j : G.ι) (s : ℤˣ)
    (w : Bool) : (adjoin i j s w).Respects τ (adjoinAct τ i j w) := by
  intro n _ _ R H hH
  refine ⟨hH.continuous, hH.herm, hH.unit, ?_⟩
  rintro (_ | k) x
  · have hj := hH.equiv j x
    have hi := hH.equiv i (τ j x)
    simp only [EquivAt, adjoin, adjoinAct, Symm.adjoin_anti, Symm.adjoin_c, Option.elim,
      ContinuousMap.comp_apply] at hi hj ⊢
    rw [Matrix.smul_mul, prodU, cj_xor, Matrix.mul_assoc, ← cj_mul, hj, cj_sgn_smul, cj_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, hi, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_smul,
      smul_smul, smul_smul, smul_smul, sgn_mul]
    congr 1
    ring
  · exact hH.equiv k x

end Change

end FreeFermion
