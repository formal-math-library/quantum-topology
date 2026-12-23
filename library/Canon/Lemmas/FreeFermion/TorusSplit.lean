import Canon.Lemmas.FreeFermion.Circle
import Mathlib.Data.Fintype.Powerset

/-!
# The torus of momenta

Each circle of momenta doubles the phases: one copy in the same degree and one in the degree
lower by one.  So the torus of dimension `d` has `d choose j` copies of the phases of a point in
the degree lowered by `j`.

## Main results

* `FreeFermion.torusPhases_realClass`, `FreeFermion.torusPhases_complexClass`: the splitting.
-/

namespace FreeFermion

/-- The torus of momenta. -/
abbrev Torus (d : ℕ) : Type := Fin d → Circle

/-- The reversal of momenta on the torus. -/
noncomputable def torusInv (d : ℕ) : C(Torus d, Torus d) := ⟨fun z i => (z i)⁻¹, by fun_prop⟩

/-- The number of coordinates in a set of coordinates. -/
def weight {d : ℕ} (S : Fin d → Bool) : ℕ := ∑ i, (S i).toNat

/-- There are `d choose j` sets of `j` coordinates. -/
theorem card_weight_eq (d j : ℕ) :
    Fintype.card {S : Fin d → Bool // weight S = j} = Nat.choose d j := by
  have hw : ∀ S : Fin d → Bool, weight S = (Finset.univ.filter fun i => S i = true).card :=
    fun S => by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => by cases S i <;> rfl
  refine Eq.trans ?_ ((Fintype.card_finset_len (α := Fin d) j).trans (by rw [Fintype.card_fin]))
  exact Fintype.card_congr
    { toFun := fun S => ⟨Finset.univ.filter fun i => S.1 i = true, (hw S.1).symm.trans S.2⟩
      invFun := fun s => ⟨fun i => decide (i ∈ s.1), by
        rw [hw]; refine Eq.trans (congrArg Finset.card ?_) s.2; ext; simp⟩
      left_inv := fun S => Subtype.ext (funext fun i => by simp)
      right_inv := fun s => Subtype.ext (by ext; simp) }

/-- A product over a renamed index set. -/
def piReindex {α β : Type*} (e : α ≃ β) (F : β → Type*) [∀ b, AddCommGroup (F b)] :
    (∀ b, F b) ≃+ ∀ a, F (e a) :=
  { Equiv.piCongrLeft' F e.symm with map_add' := fun _ _ => rfl }

/-- A product over two copies of an index set. -/
def piBool {ι : Type*} (F : Bool × ι → Type*) [∀ p, AddCommGroup (F p)] :
    (∀ p, F p) ≃+ (∀ i, F (false, i)) × ∀ i, F (true, i) where
  toFun v := (fun i => v (false, i), fun i => v (true, i))
  invFun w p := match p with
    | (false, i) => w.1 i
    | (true, i) => w.2 i
  left_inv v := by funext ⟨b, i⟩; cases b <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable {G : Symm} {A : Type*}

/-- The torus of dimension `d + 1` is one of dimension `d` times a circle. -/
noncomputable def torusSucc (G : Symm) (d : ℕ) :
    Phases G (momAct G (torusInv (d + 1))) ∅ ≃+
      Phases G (momAct G ((torusInv d).prodMap circInv)) ∅ :=
  Phases.mapEquiv ⟨fun p => Fin.snoc p.1 p.2, by fun_prop⟩
    ⟨fun z => (Fin.init z, z (Fin.last d)), by fun_prop⟩
    ⟨fun i p => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true]
        · rfl
        · funext j
          induction j using Fin.lastCases <;> simp [torusInv, circInv],
      fun _ h => h.elim⟩
    ⟨fun i z => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true] <;> rfl,
      fun _ h => h.elim⟩
    (fun z => by simp) (fun p => by simp)

/-- The torus of dimension zero is a point. -/
noncomputable def torusZero (G : Symm) :
    Phases G (momAct G (torusInv 0)) ∅ ≃+ PointPhases G :=
  Phases.mapEquiv (ContinuousMap.const Unit default) (ContinuousMap.const (Torus 0) ())
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ h => h.elim⟩ ⟨fun _ _ => rfl, fun _ h => h.elim⟩
    (fun _ => Subsingleton.elim _ _) fun _ => rfl

/-- A family of classes whose degree is lowered by a reversed interval splits on the torus. -/
theorem torusPhases [AddCommGroupWithOne A] (C : A → Symm)
    (step : ∀ (d : ℕ) (s : A), Nonempty
      (Phases (C s) (momAct _ ((torusInv d).prodMap (siAct (-1)))) (suspSet ∅) ≃+
        Phases (C (s - 1)) (momAct _ (torusInv d)) ∅)) (d : ℕ) (s : A) :
    Nonempty (Phases (C s) (momAct _ (torusInv d)) ∅ ≃+
      ∀ S : Fin d → Bool, PointPhases (C (s - weight S))) := by
  induction d generalizing s with
  | zero =>
    refine ⟨(torusZero _).trans ?_⟩
    exact (congrPoint (congrArg C (by simp [weight]))).trans
      (AddEquiv.piUnique fun S : Fin 0 → Bool => PointPhases (C (s - weight S))).symm
  | succ d ih =>
    obtain ⟨f⟩ := step d s
    obtain ⟨g⟩ := ih s
    obtain ⟨g'⟩ := ih (s - 1)
    have h₀ : ∀ S : Fin d → Bool, s - (weight S : A) =
        s - (weight (Fin.snoc (α := fun _ => Bool) S false) : A) := fun S => by
      simp [weight, Fin.sum_univ_castSucc]
    have h₁ : ∀ S : Fin d → Bool, s - 1 - (weight S : A) =
        s - (weight (Fin.snoc (α := fun _ => Bool) S true) : A) := fun S => by
      simp [weight, Fin.sum_univ_castSucc, sub_sub, add_comm]
    refine ⟨(torusSucc _ d).trans ((circleSplit _ _).trans
      (((g.trans (AddEquiv.piCongrRight fun S => congrPoint (congrArg C (h₀ S)))).prodCongr
        (f.trans (g'.trans (AddEquiv.piCongrRight fun S =>
          congrPoint (congrArg C (h₁ S)))))).trans ?_))⟩
    exact ((piReindex (Fin.snocEquiv fun _ => Bool)
      fun S : Fin (d + 1) → Bool => PointPhases (C (s - weight S))).trans (piBool _)).symm

/-- The number of coordinates, as an index. -/
def weightFin (d : ℕ) (S : Fin d → Bool) : Fin (d + 1) :=
  ⟨weight S, Nat.lt_succ_iff.2
    ((Finset.sum_le_sum fun i _ => Bool.toNat_le (S i)).trans (by simp))⟩

/-- The sets of a given number of coordinates, numbered. -/
noncomputable def fibreEquiv (d : ℕ) (j : Fin (d + 1)) :
    Fin (Nat.choose d j) ≃ {S // weightFin d S = j} :=
  (Fintype.equivFinOfCardEq
    ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Fin.ext_iff)).trans
      (card_weight_eq d j))).symm

/-- The sets of coordinates by their number. -/
noncomputable def weightEquiv (d : ℕ) :
    (Σ j : Fin (d + 1), Fin (Nat.choose d j)) ≃ (Fin d → Bool) :=
  (Equiv.sigmaCongrRight (fibreEquiv d)).trans (Equiv.sigmaFiberEquiv (weightFin d))

/-- The weight of a set of coordinates numbered by its weight. -/
theorem weight_weightEquiv (d : ℕ) (p : Σ j : Fin (d + 1), Fin (Nat.choose d j)) :
    weight (weightEquiv d p) = p.1 :=
  congrArg Fin.val (fibreEquiv d p.1 p.2).2

/-- The torus by the number of coordinates. -/
theorem torusPhases_choose [AddCommGroupWithOne A] (C : A → Symm)
    (step : ∀ (d : ℕ) (s : A), Nonempty
      (Phases (C s) (momAct _ ((torusInv d).prodMap (siAct (-1)))) (suspSet ∅) ≃+
        Phases (C (s - 1)) (momAct _ (torusInv d)) ∅)) (d : ℕ) (s : A) :
    Nonempty (Phases (C s) (momAct _ (torusInv d)) ∅ ≃+
      ((j : Fin (d + 1)) → Fin (Nat.choose d j) → PointPhases (C (s - ((j : ℕ) : A))))) := by
  obtain ⟨f⟩ := torusPhases C step d s
  exact ⟨f.trans ((piReindex (weightEquiv d) fun S => PointPhases (C (s - weight S))).trans
    ((AddEquiv.piCongrRight fun p => congrPoint (congrArg C (by rw [weight_weightEquiv]))).trans
      { toFun := fun v j k => v ⟨j, k⟩
        invFun := fun w p => w p.1 p.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }))⟩

/-- Inversion of the torus is an involution. -/
theorem torusInv_torusInv (d : ℕ) (z : Torus d) : torusInv d (torusInv d z) = z :=
  funext fun _ => inv_inv _

/-- **The phases of a real class on the torus of momenta.** -/
theorem torusPhases_realClass (s : ZMod 8) (d : ℕ) :
    Nonempty (Phases (realClass s) (momAct _ (torusInv d)) ∅ ≃+
      ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
        PointPhases (realClass (s - ((j : ℕ) : ZMod 8))))) :=
  torusPhases_choose realClass (fun d s => (realStep (torusInv_torusInv d) ∅ (-1) s).map fun f =>
    f.trans (congrSymm (congrArg realClass (by simp [sub_eq_add_neg])) _ ∅)) d s

/-- **The phases of a complex class on the torus of momenta.** -/
theorem torusPhases_complexClass (s : ZMod 2) (d : ℕ) :
    Nonempty (Phases (complexClass s) (momAct _ (torusInv d)) ∅ ≃+
      ((j : Fin (d + 1)) → Fin (Nat.choose d j) →
        PointPhases (complexClass (s - ((j : ℕ) : ZMod 2))))) :=
  torusPhases_choose complexClass (fun d s => (complexStep (torusInv d) ∅ (-1) s).map fun f =>
    f.trans (congrSymm (congrArg complexClass (by simp [sub_eq_add_neg])) _ ∅)) d s

end FreeFermion
