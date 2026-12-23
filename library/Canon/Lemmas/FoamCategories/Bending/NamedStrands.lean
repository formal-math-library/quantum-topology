import Canon.Lemmas.KLR.Positivity.QuiverBasis
import Canon.Lemmas.FoamCategories.Bending.DemazureChain

/-!
# The polynomial representation with named strands

The algebra `R(ν)` of a quiver acts on the sum over the sequences of polynomial rings in the
positions of the strands. When the strands keep names, a crossing of different colours only
multiplies by its factor and a crossing of equal colours is a divided difference in the names.
This file transports the representation along such namings, follows a strand through a block,
and gives the criterion by which the faithfulness of the representation proves equalities of
elements that are cut by a symmetrising element.

## Main results

* `FoamCat.Strands.Acts`: an element carries one named sequence to another by an operator.
* `FoamCat.Strands.acts_moveRight_of_ne`, `FoamCat.Strands.acts_moveRight_of_eq` and the moves
  to the left: a strand passes a block.
* `FoamCat.Strands.mul_eq_mul_of_acts`: equal operators on symmetric polynomials give equal
  elements after cutting.
-/

universe u v w

open MvPolynomial KLRAlgebra

namespace FoamCat.Strands

variable {I : Type u} {k : Type v} [CommRing k] (Γ : Quiver.{w} I) {ν : Multiset I}
  {Λ : Type*} (col : Λ → I)

/-- A naming of the strands of sequences in `ν`: a bijection of the positions with the names,
under which the colours of the names make up `ν`. -/
structure Naming (ν : Multiset I) (col : Λ → I) where
  /-- The bijection of the positions with the names. -/
  equiv : Fin (Multiset.card ν) ≃ Λ
  /-- The colours of the names make up `ν`. -/
  map_eq : (Finset.univ : Finset (Fin (Multiset.card ν))).val.map (col ∘ equiv) = ν

variable {col}

namespace Naming

/-- The name of the strand at a position. -/
abbrev name (e : Naming ν col) (p : Fin (Multiset.card ν)) : Λ := e.equiv p

/-- The sequence of a naming. -/
def seq (e : Naming ν col) : Seq ν := ⟨col ∘ e.equiv, e.map_eq⟩

/-- The colour at a position is that of the name. -/
@[simp]
theorem seq_apply (e : Naming ν col) (p : Fin (Multiset.card ν)) : e.seq p = col (e.name p) := rfl

/-- The naming after exchanging two neighbouring strands. -/
def swap (e : Naming ν col) (a : Fin (Multiset.card ν - 1)) : Naming ν col :=
  ⟨(Equiv.swap (lo a) (hi a)).trans e.equiv, by
    rw [Equiv.coe_trans, ← Function.comp_assoc]
    exact (e.seq.swap a).2⟩

/-- The names after an exchange. -/
theorem name_swap (e : Naming ν col) (a : Fin (Multiset.card ν - 1))
    (p : Fin (Multiset.card ν)) : (e.swap a).name p = e.name (Equiv.swap (lo a) (hi a) p) := rfl

/-- The sequence after an exchange. -/
theorem seq_swap (e : Naming ν col) (a : Fin (Multiset.card ν - 1)) :
    (e.swap a).seq = e.seq.swap a := rfl

/-- Different positions have different names. -/
theorem name_injective (e : Naming ν col) : Function.Injective e.name := e.equiv.injective

/-- The polynomials in the names as a summand of the representation. -/
noncomputable def embed (e : Naming ν col) (f : MvPolynomial Λ k) :
    Seq ν → MvPolynomial (Fin (Multiset.card ν)) k :=
  open Classical in Pi.single e.seq (rename e.equiv.symm f)

end Naming

/-- The element `r` carries the polynomials in the names of `e` to those of `e'` by `A`. -/
def Acts (r : KLRAlgebra (orientedDatum (k := k) Γ) ν) (e e' : Naming ν col)
    (A : MvPolynomial Λ k → MvPolynomial Λ k) : Prop :=
  ∀ f, quiverRep Γ r (e.embed f) = e'.embed (A f)

variable {Γ} {e e' e'' : Naming ν col}
  {r r' : KLRAlgebra (orientedDatum (k := k) Γ) ν} {A B : MvPolynomial Λ k → MvPolynomial Λ k}

/-- The operator can be replaced by an equal one. -/
theorem Acts.congr (h : Acts Γ r e e' A) (hAB : ∀ f, A f = B f) : Acts Γ r e e' B :=
  fun f => by rw [h f, hAB]

/-- The composite of two actions. -/
theorem Acts.mul (h : Acts Γ r e e' A) (h' : Acts Γ r' e' e'' B) :
    Acts Γ (r' * r) e e'' fun f => B (A f) := fun f => by
  rw [map_mul, Module.End.mul_apply, h f, h' (A f)]

/-- The sum of two actions. -/
theorem Acts.add (h : Acts Γ r e e' A) (h' : Acts Γ r' e e' B) :
    Acts Γ (r + r') e e' fun f => A f + B f := fun f => by
  classical
  rw [map_add, LinearMap.add_apply, h f, h' f]
  simp [Naming.embed, Pi.single_add]

/-- A multiple of an action. -/
theorem Acts.smul (c : k) (h : Acts Γ r e e' A) : Acts Γ (c • r) e e' fun f => c • A f :=
  fun f => by
  classical
  rw [map_smul, LinearMap.smul_apply, h f]
  simp [Naming.embed, Pi.single_smul]

/-- The zero element acts by zero. -/
theorem acts_zero (e e' : Naming ν col) :
    Acts Γ (0 : KLRAlgebra (orientedDatum (k := k) Γ) ν) e e' fun _ => 0 := fun f => by
  classical
  simp [Naming.embed]

/-- A finite sum of actions. -/
theorem Acts.sum {ι : Type*} (s : Finset ι) {r : ι → KLRAlgebra (orientedDatum (k := k) Γ) ν}
    {A : ι → MvPolynomial Λ k → MvPolynomial Λ k} (h : ∀ i ∈ s, Acts Γ (r i) e e' (A i)) :
    Acts Γ (∑ i ∈ s, r i) e e' fun f => ∑ i ∈ s, A i f := fun f => by
  classical
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i hi => h i hi f]
  simp only [Naming.embed, map_sum]
  exact (map_sum (AddMonoidHom.single (fun _ : Seq ν => MvPolynomial (Fin (Multiset.card ν)) k)
    e'.seq) (fun i => rename e'.equiv.symm (A i f)) s).symm

/-- The idempotent of a sequence acts as the identity. -/
theorem acts_idem (e : Naming ν col) :
    Acts Γ (idem (orientedDatum (k := k) Γ) e.seq) e e id := fun f => by
  classical
  rw [quiverRep, factorRep_idem_apply]
  simp [Naming.embed]

/-- A dot multiplies by the variable of the name. -/
theorem acts_dot (e : Naming ν col) (p : Fin (Multiset.card ν)) :
    Acts Γ (dot (orientedDatum (k := k) Γ) p e.seq) e e fun f => X (e.name p) * f := fun f => by
  classical
  rw [quiverRep, factorRep_dot_apply, Naming.embed, Naming.embed, Pi.single_eq_same, map_mul,
    rename_X, Naming.name, Equiv.symm_apply_apply]

/-- Every polynomial in the names is the operator of an element. -/
theorem exists_acts_mul (e : Naming ν col) (g : MvPolynomial Λ k) :
    ∃ r : KLRAlgebra (orientedDatum (k := k) Γ) ν, Acts Γ r e e fun f => g * f := by
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨_, ((acts_idem e).smul c).congr fun f => smul_eq_C_mul f c⟩
  | add p q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨r', hr'⟩ := hq
    exact ⟨r + r', (hr.add hr').congr fun f => (add_mul p q f).symm⟩
  | mul_X p v hp =>
    obtain ⟨r, hr⟩ := hp
    refine ⟨_, ((acts_dot e (e.equiv.symm v)).mul hr).congr fun f => ?_⟩
    simp only [Naming.name, Equiv.apply_symm_apply, mul_assoc]

/-- Renaming the variables into those of another type carries a factor to the factor of the
renamed variables. -/
theorem rename_crossFactor' {σ τ : Type*} (F : I → I → MvPolynomial (Fin 2) k) (h : σ → τ)
    (c d : I) (x y : MvPolynomial σ k) :
    rename h (crossFactor F c d x y) = crossFactor F c d (rename h x) (rename h y) := by
  rw [crossFactor, ← AlgHom.comp_apply, comp_aeval, crossFactor]
  congr 2
  funext i
  fin_cases i <;> rfl

section Crossings

variable [DecidableEq Λ]

omit [DecidableEq Λ] in
/-- A crossing of different colours multiplies by the factor of the arrows from the left colour
to the right one and exchanges the names. -/
theorem acts_cross_of_ne (e : Naming ν col) (a : Fin (Multiset.card ν - 1))
    (hne : col (e.name (lo a)) ≠ col (e.name (hi a))) :
    Acts Γ (cross (orientedDatum (k := k) Γ) a e.seq) e (e.swap a) fun f =>
      crossFactor (arrowFactor Γ) (col (e.name (lo a))) (col (e.name (hi a)))
        (X (e.name (hi a))) (X (e.name (lo a))) * f := fun f => by
  classical
  rw [quiverRep, factorRep_cross_apply, Naming.embed, Naming.embed, Pi.single_eq_same,
    factorCrossOp, Naming.seq_apply, Naming.seq_apply, factorOp_of_ne _ hne, Naming.seq_swap,
    map_mul, rename_crossFactor', rename_X, rename_X, rename_rename]
  have h : ∀ q, ((e.swap a).equiv.symm : Λ → Fin (Multiset.card ν)) q =
      Equiv.swap (lo a) (hi a) (e.equiv.symm q) := fun q => by
    simp [Naming.swap]
  simp only [h, Naming.name, Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  congr 3

/-- A crossing of equal colours is the divided difference in the two names. -/
theorem acts_cross_of_eq (e : Naming ν col) (a : Fin (Multiset.card ν - 1))
    (heq : col (e.name (lo a)) = col (e.name (hi a))) :
    Acts Γ (cross (orientedDatum (k := k) Γ) a e.seq) e e fun f =>
      Soergel.demazure (e.name (lo a)) (e.name (hi a)) f := fun f => by
  classical
  have hs : e.seq.swap a = e.seq := Seq.swap_eq_self (by simpa using heq)
  rw [quiverRep, factorRep_cross_apply, hs, Naming.embed, Naming.embed, Pi.single_eq_same,
    factorCrossOp, Naming.seq_apply, Naming.seq_apply, ← heq, factorOp_self]
  congr 1
  refine Soergel.demazure_eq_of_mul_eq (lo_ne_hi a) ?_
  have h := congrArg (rename e.equiv.symm) (Soergel.demazure_spec (e.name (lo a)) (e.name (hi a)) f)
  simp only [map_mul, map_sub, rename_X, Naming.name, Equiv.symm_apply_apply, rename_rename] at h
  rw [rename_rename]
  convert h using 4
  funext q
  simp only [Function.comp_apply, Equiv.swap_apply_def, ← Equiv.eq_symm_apply]
  split_ifs <;> simp_all

omit [DecidableEq Λ] in
/-- The crossing element at a position, in whatever sequence. -/
theorem acts_tau_of_ne (e : Naming ν col) {p : ℕ} (hp : p + 1 < Multiset.card ν) {c d : I}
    {u v : Λ} (hu : e.name ⟨p, by omega⟩ = u) (hv : e.name ⟨p + 1, hp⟩ = v)
    (hc : col u = c) (hd : col v = d) (hne : c ≠ d) :
    ∃ e' : Naming ν col, e'.name ⟨p, by omega⟩ = v ∧ e'.name ⟨p + 1, hp⟩ = u ∧
      (∀ q : Fin (Multiset.card ν), q.1 ≠ p → q.1 ≠ p + 1 → e'.name q = e.name q) ∧
      Acts Γ (tau (orientedDatum (k := k) Γ) ν p) e e' fun f =>
        crossFactor (arrowFactor Γ) c d (X v) (X u) * f := by
  subst hu hv hc hd
  have ha : p < Multiset.card ν - 1 := by omega
  refine ⟨e.swap ⟨p, ha⟩, congrArg e.name (Equiv.swap_apply_left _ _),
    congrArg e.name (Equiv.swap_apply_right _ _), fun q h1 h2 => ?_, fun f => ?_⟩
  · rw [Naming.name_swap, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => h1 (congrArg Fin.val h)
    · exact fun h => h2 (congrArg Fin.val h)
  · have h1 := ((acts_idem (Γ := Γ) e).mul (acts_cross_of_ne e ⟨p, ha⟩ hne)) f
    rw [cross_mul_idem, ← crossSum_mul_idem, ← tau_of_lt, map_mul, Module.End.mul_apply,
      acts_idem e f] at h1
    exact h1

/-- The crossing element at a position between equal colours. -/
theorem acts_tau_of_eq (e : Naming ν col) {p : ℕ} (hp : p + 1 < Multiset.card ν)
    {u v : Λ} (hu : e.name ⟨p, by omega⟩ = u) (hv : e.name ⟨p + 1, hp⟩ = v)
    (heq : col u = col v) :
    Acts Γ (tau (orientedDatum (k := k) Γ) ν p) e e fun f => Soergel.demazure u v f := by
  subst hu hv
  have ha : p < Multiset.card ν - 1 := by omega
  intro f
  have h1 := ((acts_idem (Γ := Γ) e).mul (acts_cross_of_eq e ⟨p, ha⟩ heq)) f
  rw [cross_mul_idem, ← crossSum_mul_idem, ← tau_of_lt, map_mul, Module.End.mul_apply,
    acts_idem e f] at h1
  exact h1

/-- The word that moves the strand at `p` to the right past `n` strands. -/
def rightWord (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (p + n) :: rightWord p n

/-- The word that moves the strand at `p + n` to the left past `n` strands. -/
def leftWord (p : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => leftWord p n ++ [p + n]

omit [DecidableEq Λ] in
/-- The empty word acts as the identity. -/
theorem acts_tauWord_nil (e : Naming ν col) :
    Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) []) e e id := fun f => by
  rw [tauWord_nil, map_one, Module.End.one_apply]
  rfl

omit [DecidableEq Λ] in
/-- A strand of colour `c` moves to the right past `n` strands of colour `d ≠ c`. -/
theorem acts_moveRight_of_ne {c d : I} (hne : c ≠ d) :
    ∀ (n p : ℕ) (e : Naming ν col) (hp : p + n < Multiset.card ν) (u : Λ) (v : ℕ → Λ),
      e.name ⟨p, by omega⟩ = u → col u = c →
      (∀ j (hj : j < n), e.name ⟨p + 1 + j, by omega⟩ = v j) → (∀ j < n, col (v j) = d) →
      ∃ e' : Naming ν col, e'.name ⟨p + n, hp⟩ = u ∧
        (∀ j (hj : j < n), e'.name ⟨p + j, by omega⟩ = v j) ∧
        (∀ q : Fin (Multiset.card ν), q.1 < p ∨ p + n < q.1 → e'.name q = e.name q) ∧
        Acts Γ (tauWord (orientedDatum (k := k) Γ) (rightWord p n)) e e' fun f =>
          (∏ j ∈ Finset.range n, crossFactor (arrowFactor Γ) c d (X (v j)) (X u)) * f
  | 0, p, e, hp, u, v, hu, _, _, _ =>
    ⟨e, hu, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl,
      (acts_tauWord_nil e).congr fun f => by simp⟩
  | n + 1, p, e, hp, u, v, hu, hc, hv, hd => by
    obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveRight_of_ne hne n p e (by omega) u v hu hc
      (fun j hj => hv j (by omega)) fun j hj => hd j (by omega)
    have hn : e₁.name ⟨p + n + 1, by omega⟩ = v n := by
      rw [h1o _ (Or.inr (by simp)), ← hv n (by omega)]
      exact congrArg _ (Fin.ext (by simp; omega))
    obtain ⟨e₂, h2v, h2u, h2o, h2a⟩ :=
      acts_tau_of_ne (Γ := Γ) (k := k) e₁ (by omega) h1u hn hc (hd n (by omega)) hne
    refine ⟨e₂, ?_, fun j hj => ?_, fun q hq => ?_, ?_⟩
    · rw [← h2u]
      rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · rw [h2o _ (by simp; omega) (by simp; omega), h1v j hj']
      · exact h2v
    · rw [h2o q (by omega) (by omega), h1o q (by omega)]
    · rw [rightWord, tauWord_cons]
      refine (h1a.mul h2a).congr fun f => ?_
      rw [Finset.prod_range_succ]
      ring

omit [DecidableEq Λ] in
/-- A strand of colour `d` moves to the left past `n` strands of colour `c ≠ d`. -/
theorem acts_moveLeft_of_ne {c d : I} (hne : c ≠ d) :
    ∀ (n p : ℕ) (e : Naming ν col) (hp : p + n < Multiset.card ν) (u : Λ) (v : ℕ → Λ),
      e.name ⟨p + n, hp⟩ = u → col u = d →
      (∀ j (hj : j < n), e.name ⟨p + j, by omega⟩ = v j) → (∀ j < n, col (v j) = c) →
      ∃ e' : Naming ν col, e'.name ⟨p, by omega⟩ = u ∧
        (∀ j (hj : j < n), e'.name ⟨p + 1 + j, by omega⟩ = v j) ∧
        (∀ q : Fin (Multiset.card ν), q.1 < p ∨ p + n < q.1 → e'.name q = e.name q) ∧
        Acts Γ (tauWord (orientedDatum (k := k) Γ) (leftWord p n)) e e' fun f =>
          (∏ j ∈ Finset.range n, crossFactor (arrowFactor Γ) c d (X u) (X (v j))) * f
  | 0, p, e, hp, u, v, hu, _, _, _ =>
    ⟨e, hu, fun j hj => absurd hj (Nat.not_lt_zero j), fun _ _ => rfl,
      (acts_tauWord_nil e).congr fun f => by simp⟩
  | n + 1, p, e, hp, u, v, hu, hd, hv, hc => by
    obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_tau_of_ne (Γ := Γ) (k := k) e (p := p + n) (by omega)
      (hv n (by omega)) hu (hc n (by omega)) hd hne
    obtain ⟨e₂, h2u, h2v, h2o, h2a⟩ := acts_moveLeft_of_ne hne n p e₁ (by omega) u v h1u hd
      (fun j hj => by rw [h1o _ (by simp; omega) (by simp; omega), hv j (by omega)])
      fun j hj => hc j (by omega)
    refine ⟨e₂, h2u, fun j hj => ?_, fun q hq => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · exact h2v j hj'
      · rw [h2o _ (Or.inr (by simp)), ← h1v]
        exact congrArg _ (Fin.ext (by simp; omega))
    · rw [h2o q (by omega), h1o q (by omega) (by omega)]
    · rw [leftWord, tauWord_append, tauWord_cons, tauWord_nil, mul_one]
      refine (h1a.mul h2a).congr fun f => ?_
      rw [Finset.prod_range_succ]
      ring

/-- A strand moves to the right through strands of its colour: a chain of divided
differences. -/
theorem acts_moveRight_of_eq :
    ∀ (n p : ℕ) (e : Naming ν col) (hp : p + n < Multiset.card ν) (v : ℕ → Λ),
      (∀ j (hj : j ≤ n), e.name ⟨p + j, by omega⟩ = v j) → (∀ j ≤ n, col (v j) = col (v 0)) →
      Acts Γ (tauWord (orientedDatum (k := k) Γ) (rightWord p n)) e e fun f => chain v n f
  | 0, p, e, hp, v, _, _ => (acts_tauWord_nil e).congr fun f => rfl
  | n + 1, p, e, hp, v, hv, hc => by
    rw [rightWord, tauWord_cons]
    exact ((acts_moveRight_of_eq n p e (by omega) v (fun j hj => hv j (by omega))
      fun j hj => hc j (by omega)).mul (acts_tau_of_eq e (by omega) (hv n (by omega))
        (hv (n + 1) le_rfl) (by rw [hc n (by omega), hc (n + 1) le_rfl]))).congr fun f => rfl

omit [DecidableEq Λ] in
/-- The divided difference changes sign with the order of the variables. -/
theorem demazure_swap [DecidableEq Λ] {u v : Λ} (h : u ≠ v) (f : MvPolynomial Λ k) :
    Soergel.demazure v u f = -Soergel.demazure u v f := by
  refine Soergel.demazure_eq_of_mul_eq h.symm ?_
  rw [Equiv.swap_comm, mul_neg, ← neg_mul, neg_sub, Soergel.demazure_spec]

/-- A strand moves to the left through strands of its colour: the chain, with a sign. -/
theorem acts_moveLeft_of_eq :
    ∀ (n p : ℕ) (e : Naming ν col) (hp : p + n < Multiset.card ν) (v : ℕ → Λ),
      (∀ j (hj : j ≤ n), e.name ⟨p + (n - j), by omega⟩ = v j) →
      (∀ j ≤ n, col (v j) = col (v 0)) →
      Acts Γ (tauWord (orientedDatum (k := k) Γ) (leftWord p n)) e e fun f =>
        (-1) ^ n * chain v n f
  | 0, p, e, hp, v, _, _ => (acts_tauWord_nil e).congr fun f => by simp [chain]
  | n + 1, p, e, hp, v, hv, hc => by
    have ih := acts_moveLeft_of_eq n (p + 1) e (by omega) v
      (fun j hj => by
        rw [← hv j (by omega)]
        exact congrArg _ (Fin.ext (by simp; omega)))
      fun j hj => hc j (by omega)
    have hw : ∀ m q, leftWord q (m + 1) = q :: leftWord (q + 1) m := by
      intro m
      induction m with
      | zero => intro q; rfl
      | succ m ihm =>
        intro q
        rw [leftWord, ihm q, leftWord, List.cons_append, show q + (m + 1) = q + 1 + m by omega]
    have hl : e.name ⟨p, by omega⟩ = v (n + 1) := by
      rw [← hv (n + 1) le_rfl]
      exact congrArg _ (Fin.ext (by simp))
    have hr : e.name ⟨p + 1, by omega⟩ = v n := by
      rw [← hv n (by omega)]
      exact congrArg _ (Fin.ext (by simp))
    have hne : v n ≠ v (n + 1) := by
      rw [← hl, ← hr]
      exact fun h => by
        have := congrArg Fin.val (e.name_injective h)
        simp at this
    rw [hw, tauWord_cons]
    refine (ih.mul (acts_tau_of_eq e (by omega) hl hr
      (by rw [hc n (by omega), hc (n + 1) le_rfl]))).congr fun f => ?_
    rw [chain, LinearMap.comp_apply, demazure_swap hne,
      show ((-1 : MvPolynomial Λ k) ^ n) = C ((-1) ^ n) by simp, ← smul_eq_C_mul, map_smul,
      smul_eq_C_mul, pow_succ (-1 : MvPolynomial Λ k) n]
    simp

end Crossings

/-- Elements with equal operators on the polynomials killed by some crossings are equal after
multiplication by an element killed by these crossings. -/
theorem mul_eq_mul_of_acts [IsDomain k] [DecidableEq Λ] (S : Set ℕ)
    {E : KLRAlgebra (orientedDatum (k := k) Γ) ν}
    (hr : Acts Γ r e e' A) (hr' : Acts Γ r' e e' B)
    (hE : idem (orientedDatum Γ) e.seq * E = E)
    (hS : ∀ p ∈ S, ∀ hp : p + 1 < Multiset.card ν,
      col (e.name ⟨p, by omega⟩) = col (e.name ⟨p + 1, hp⟩) ∧
        tau (orientedDatum Γ) ν p * E = 0)
    (hAB : ∀ f, (∀ p ∈ S, ∀ hp : p + 1 < Multiset.card ν,
      Soergel.demazure (e.name ⟨p, by omega⟩) (e.name ⟨p + 1, hp⟩) f = 0) → A f = B f) :
    r * E = r' * E := by
  classical
  apply quiverRep_injective Γ
  refine LinearMap.ext fun F => ?_
  have hF : ∃ f, quiverRep Γ E F = e.embed f := by
    rw [← hE, map_mul, Module.End.mul_apply, quiverRep, factorRep_idem_apply]
    refine ⟨rename e.equiv (factorRep (isFactorisation_orientedDatum Γ) E F e.seq), ?_⟩
    rw [Naming.embed, rename_rename, Equiv.symm_comp_self, rename_id]
    rfl
  obtain ⟨f, hf⟩ := hF
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hf, hr f, hr' f]
  congr 1
  refine hAB f fun p hp hp' => ?_
  obtain ⟨heq, hkill⟩ := hS p hp hp'
  have h := acts_tau_of_eq (Γ := Γ) (k := k) e hp' rfl rfl heq f
  rw [← hf, ← Module.End.mul_apply, ← map_mul, hkill, map_zero, LinearMap.zero_apply,
    Naming.embed, eq_comm] at h
  exact rename_injective _ e.equiv.symm.injective
    (by rw [map_zero]; exact Pi.single_eq_zero_iff.1 h)

end FoamCat.Strands
