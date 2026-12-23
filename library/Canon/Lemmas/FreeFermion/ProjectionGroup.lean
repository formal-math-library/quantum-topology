import Canon.Lemmas.FreeFermion.Projection

/-!
# Phases and fields of projections

An invariant of symmetric fields of projections which is additive and constant on isomorphism
classes induces a homomorphism on the phases of a compact space.  It is an isomorphism when the
values generate and the phase of a field is determined by the invariant.

## Main definitions

* `FreeFermion.FieldInvariant`: an additive invariant of fields of projections.
* `FreeFermion.FieldInvariant.hom`, `FreeFermion.FieldInvariant.equiv`: the induced maps.
-/

namespace FreeFermion

open Matrix Filter
open scoped unitInterval Topology

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)}
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- An additive isomorphism invariant of symmetric fields of projections. -/
structure FieldInvariant (G : Symm) {X : Type} [TopologicalSpace X] (τ : G.ι → C(X, X))
    (A : Type*) [AddCommGroup A] where
  /-- The value on a field. -/
  val : ∀ {n : Type} [Fintype n] [DecidableEq n] {R : Rep G n} {P : X → Matrix n n ℂ},
    ProjField R τ P → A
  /-- Isomorphic fields have equal values. -/
  iso : ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {R : Rep G n}
    {S : Rep G m} {P : X → Matrix n n ℂ} {Q : X → Matrix m m ℂ} (h : ProjField R τ P)
    (h' : ProjField S τ Q) {a : X → Matrix m n ℂ} {b : X → Matrix n m ℂ},
    ProjField.Iso R S τ P Q a b → val h = val h'
  /-- The value on a sum. -/
  sum : ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {R : Rep G n}
    {S : Rep G m} {P : X → Matrix n n ℂ} {Q : X → Matrix m m ℂ} (h : ProjField R τ P)
    (h' : ProjField S τ Q), val (h.sum h') = val h + val h'

namespace FieldInvariant

variable {A : Type*} [AddCommGroup A] (F : FieldInvariant G τ A) {R : Rep G n}
  {P Q : X → Matrix n n ℂ}

/-- Equal fields have equal values. -/
theorem val_congr (h : ProjField R τ P) (h' : ProjField R τ Q) (e : P = Q) : F.val h = F.val h' :=
  by cases e; rfl

/-- A zero field has value zero. -/
theorem val_eq_zero (h : ProjField R τ P) (e : ∀ x, P x = 0) : F.val h = 0 := by
  have hi : ProjField.Iso R (R.sum R) τ P (fun x => fromBlocks (P x) 0 0 (P x))
      (fun _ => 0) fun _ => 0 := by
    refine ⟨continuous_const, continuous_const, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_,
      fun i x => ?_, fun i x => ?_⟩ <;> simp [e]
  simpa [F.sum h h] using F.iso h (h.sum h) hi

/-- The value of the positive part of a Hamiltonian. -/
noncomputable def posVal {H : X → Matrix n n ℂ} (h : IsHam R τ H) (hc : ∀ i, G.c i = 1) : A :=
  F.val (ProjField.of_isHam h hc)

/-- Nearby members of a path of Hamiltonians have the same value. -/
theorem posVal_path [CompactSpace X] {H : X × I → Matrix n n ℂ}
    (h : IsHam R (cylinderAct τ) H) (hc : ∀ i, G.c i = 1) :
    F.posVal (h.comp (cylinderSection 0) (τ' := τ) fun _ _ => rfl) hc =
      F.posVal (h.comp (cylinderSection 1) (τ' := τ) fun _ _ => rfl) hc := by
  have ht : ∀ t : I, ProjField R τ fun x => (1 / 2 : ℂ) • (flat (H (x, t)) + 1) := fun t =>
    ProjField.of_isHam (h.comp (cylinderSection t) (τ' := τ) fun _ _ => rfl) hc
  have hcont : Continuous fun p : I × X => (1 / 2 : ℂ) • (flat (H (p.2, p.1)) + 1) :=
    ((ProjField.of_isHam h hc).continuous).comp (continuous_snd.prodMk continuous_fst)
  exact Point.eq_ends_of_eventually (fun t => F.val (ht t)) fun s =>
    (ProjField.eventually_iso hcont ht s).mono fun t ⟨_, _, hi⟩ => F.iso (ht t) (ht s) hi

/-- The homomorphism of phases of an invariant. -/
noncomputable def hom [CompactSpace X] (hc : ∀ i, G.c i = 1) : Phases G τ (∅ : Set X) →+ A :=
  Phases.lift (fun d => F.posVal d.ham hc - F.posVal d.ham₀ hc)
    (fun {k l _ _ _ _ d d'} W h => by
      have key : ∀ {H : X → Matrix k k ℂ} {K : X → Matrix l l ℂ} (hH : IsHam d.rep τ H)
          (hK : IsHam d'.rep τ K), (∀ x, W * K x = H x * W) →
          F.posVal hH hc = F.posVal hK hc := fun hH hK hHK =>
        (F.iso _ _ (ProjField.iso_of_intertwine (ProjField.of_isHam hH hc)
          (ProjField.of_isHam hK hc) h.isometry h.coisometry h.rep fun x => by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
              Matrix.one_mul, flat_intertwine (hH.herm x) (hK.herm x) (hHK x)])).symm
      rw [key d.ham d'.ham h.ham, key d.ham₀ d'.ham₀ h.ham₀])
    (fun d h => by
      rw [sub_eq_zero]
      exact F.val_congr _ _ (by simp only [h]))
    (fun {k l _ _ _ _} d d' => by
      have key : ∀ {H : X → Matrix k k ℂ} {K : X → Matrix l l ℂ} (hH : IsHam d.rep τ H)
          (hK : IsHam d'.rep τ K),
          F.posVal (hH.sum hK) hc = F.posVal hH hc + F.posVal hK hc := fun {H K} hH hK => by
        rw [posVal, posVal, posVal, ← F.sum]
        refine F.val_congr _ _ (funext fun x => ?_)
        rw [flat_fromBlocks (hH.herm x) (hK.herm x), ← fromBlocks_one, fromBlocks_add,
          fromBlocks_smul]
        simp
      show F.posVal (d.ham.sum d'.ham) hc - F.posVal (d.ham₀.sum d'.ham₀) hc = _
      rw [key d.ham d'.ham, key d.ham₀ d'.ham₀]
      abel)
    fun P => by
      show F.posVal (P.ham.comp (cylinderSection 0) (τ' := τ) fun _ _ => rfl) hc -
          F.posVal (P.ham₀.comp (cylinderSection 0) (τ' := τ) fun _ _ => rfl) hc =
        F.posVal (P.ham.comp (cylinderSection 1) (τ' := τ) fun _ _ => rfl) hc -
          F.posVal (P.ham₀.comp (cylinderSection 1) (τ' := τ) fun _ _ => rfl) hc
      rw [F.posVal_path P.ham hc, F.posVal_path P.ham₀ hc]

/-- The homomorphism on a class. -/
theorem hom_cls [CompactSpace X] (hc : ∀ i, G.c i = 1) (d : Data G τ (∅ : Set X) n) :
    F.hom hc (Phases.cls d) = F.posVal d.ham hc - F.posVal d.ham₀ hc :=
  Phases.lift_cls _ _ _ _ _ d

/-- The homomorphism on the class of a field. -/
theorem hom_data [CompactSpace X] (hc : ∀ i, G.c i = 1) (h : ProjField R τ P) :
    F.hom hc (Phases.cls (h.data hc)) = F.val h := by
  rw [hom_cls]
  have h0 : F.posVal (h.data hc).ham₀ hc = 0 := F.val_eq_zero _ fun x => by
    show (1 / 2 : ℂ) • (flat (-1 : Matrix n n ℂ) + 1) = 0
    rw [Point.flat_of_mul_self isHermitian_one.neg (by simp)]
    simp
  rw [h0, sub_zero]
  refine F.val_congr _ h (funext fun x => ?_)
  show (1 / 2 : ℂ) • (flat ((2 : ℂ) • P x - 1) + 1) = P x
  rw [Point.flat_of_mul_self ((h.isHam hc).herm x)]
  · module
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_smul_comm, h.idem, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
    module

/-- The pair of two fields of projections. -/
noncomputable def fieldPair (h : ProjField R τ P) (h' : ProjField R τ Q) (hc : ∀ i, G.c i = 1) :
    Data G τ (∅ : Set X) n where
  rep := R
  H := (h.data hc).H
  H₀ := (h'.data hc).H
  ham := (h.data hc).ham
  ham₀ := (h'.data hc).ham
  eqOn _ hx := hx.elim

/-- The pair of two fields is the difference of their classes. -/
theorem cls_fieldPair (h : ProjField R τ P) (h' : ProjField R τ Q) (hc : ∀ i, G.c i = 1) :
    Phases.cls (fieldPair h h' hc) = Phases.cls (h.data hc) - Phases.cls (h'.data hc) :=
  eq_sub_of_add_eq
    (Phases.cls_add_cls (d := fieldPair h h' hc) (e := h'.data hc) rfl rfl (h.data hc) rfl rfl rfl)

omit F in
/-- A pair on a space without marked points is the difference of its two positive parts. -/
theorem cls_eq_sub (hc : ∀ i, G.c i = 1) (d : Data G τ (∅ : Set X) n) :
    Phases.cls d = Phases.cls ((ProjField.of_isHam d.ham hc).data hc) -
      Phases.cls ((ProjField.of_isHam d.ham₀ hc).data hc) := by
  have hp : ∀ J : Matrix n n ℂ, (2 : ℂ) • ((1 / 2 : ℂ) • (J + 1)) - 1 = J := fun J => by module
  rw [← cls_fieldPair (ProjField.of_isHam d.ham hc) (ProjField.of_isHam d.ham₀ hc) hc]
  refine Phases.cls_eq_of_segment rfl (fun x t => ?_) fun x t => ?_
  · simp only [fieldPair, ProjField.data, hp]
    exact isUnit_segment_flat (d.ham.herm x) (d.ham.unit x) t t.2
  · simp only [fieldPair, ProjField.data, hp]
    exact isUnit_segment_flat (d.ham₀.herm x) (d.ham₀.unit x) t t.2

/-- An invariant whose values generate and determine the phases is an isomorphism. -/
noncomputable def equiv [CompactSpace X] (hc : ∀ i, G.c i = 1) (Φ : A →+ Phases G τ (∅ : Set X))
    (hΦ : ∀ {n : Type} [Fintype n] [DecidableEq n] {R : Rep G n} {P : X → Matrix n n ℂ}
      (h : ProjField R τ P), Φ (F.val h) = Phases.cls (h.data hc))
    (hgen : ∀ a : A, a ∈ AddSubgroup.closure
      {a | ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (R : Rep G k) (P : X → Matrix k k ℂ)
        (h : ProjField R τ P), F.val h = a}) :
    Phases G τ (∅ : Set X) ≃+ A :=
  AddMonoidHom.toAddEquiv (F.hom hc) Φ
    (Phases.hom_ext fun {k} d => by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, hom_cls, posVal, posVal, map_sub, hΦ, hΦ]
      exact (cls_eq_sub hc d).symm)
    (AddMonoidHom.ext fun a => by
      refine AddSubgroup.closure_induction (p := fun a _ => ((F.hom hc).comp Φ) a = a)
        (fun a ha => ?_) (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb])
        (fun a _ ha => by rw [map_neg, ha]) (hgen a)
      obtain ⟨k, _, _, R, P, h, rfl⟩ := ha
      rw [AddMonoidHom.comp_apply, hΦ, hom_data])

end FieldInvariant

end FreeFermion
