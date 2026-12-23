import Canon.Lemmas.FreeFermion.Table
import Canon.Lemmas.FreeFermion.SuspEquiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Descent from the cube to the point

On a cube with a sign for each coordinate the antiunitary symmetries reverse the coordinates of
sign `-1` and fix the others.  A coordinate of sign `u` is removed by the suspension isomorphism
and changes the degree of the class by `u`.

## Main definitions

* `FreeFermion.cubeFlip`, `FreeFermion.FlipPhases`: the signed cube and its phases.

## Main results

* `FreeFermion.descend_realClass`, `FreeFermion.descend_complexClass`: the descent over a space.
* `FreeFermion.flipPhases_realClass`, `FreeFermion.flipPhases_complexClass`: over a point.
* `FreeFermion.cubePhases_realClass`, `FreeFermion.cubePhases_complexClass`: the cube of momenta.
-/

namespace FreeFermion

variable {G : Symm} {X : Type} [TopologicalSpace X] {d : ℕ}

/-- The sign `u` on the antiunitary generators and `1` on the others. -/
def antiSign (G : Symm) (u : ℤˣ) (i : G.ι) : ℤˣ := bif G.anti i then u else 1

/-- Equal actions have the same phases. -/
noncomputable def congrAct {τ τ' : G.ι → C(X, X)} (h : τ = τ') (Y : Set X) :
    Phases G τ Y ≃+ Phases G τ' Y :=
  h ▸ AddEquiv.refl _

/-- Equal data have the same phases of a point. -/
noncomputable def congrPoint {G' : Symm} (h : G = G') : PointPhases G ≃+ PointPhases G' :=
  h ▸ AddEquiv.refl _

/-- The suspension of a momentum action is a momentum action. -/
theorem suspAct_momAct (G : Symm) (τ : C(X, X)) (u : ℤˣ) :
    suspAct (momAct G τ) (antiSign G u) = momAct G (τ.prodMap (siAct u)) := by
  funext i
  ext p : 1
  cases h : G.anti i
  · simp [suspAct, momAct, antiSign, h, siAct, Prod.ext_iff]
  · simp [suspAct, momAct, antiSign, h]

/-- Momentum actions of the data with one generator more. -/
theorem extAct_momAct (G : Symm) (τ : C(X, X)) (u : ℤˣ) :
    extAct (antiSign G u) (momAct G τ) = momAct (G.ext (antiSign G u)) τ :=
  funext fun i => by cases i <;> rfl

/-- The suspension isomorphism for momentum actions. -/
noncomputable def suspend [CompactSpace X] (G : Symm) (τ : C(X, X)) (u : ℤˣ) (Y : Set X) :
    Phases G (momAct G (τ.prodMap (siAct u))) (suspSet Y) ≃+
      Phases (G.ext (antiSign G u)) (momAct _ τ) Y :=
  (congrAct (suspAct_momAct G τ u).symm _).trans
    ((suspEquiv G (momAct G τ) (antiSign G u) Y).symm.trans (congrAct (extAct_momAct G τ u) Y))

/-- A generator which is fixed by the antiunitaries undoes one which is reversed. -/
noncomputable def undoExt (G : Symm) (τ : C(X, X)) (Y : Set X) :
    Phases ((G.ext G.phi).ext (antiSign _ 1)) (momAct _ τ) Y ≃+ Phases G (momAct G τ) Y :=
  (Change.equiv
    (Change.relabel (G := (G.ext G.phi).ext (antiSign _ 1)) (G' := G.dbl G.c)
      (Sum.elim (fun i => some (some i)) fun b => bif b then none else some none)
      (by rintro (i | (_ | _)) <;> rfl) (by rintro (i | (_ | _)) <;> rfl)
      (by rintro (i | (_ | _)) (j | (_ | _)) <;>
            simp [Symm.dbl, Symm.ext, antiSign, Symm.phi, Option.elim]))
    (Change.relabel (G := G.dbl G.c) (G' := (G.ext G.phi).ext (antiSign _ 1))
      (fun k => k.elim (Sum.inr true) fun k => k.elim (Sum.inr false) Sum.inl)
      (by rintro (_ | _ | i) <;> rfl) (by rintro (_ | _ | i) <;> rfl)
      (by rintro (_ | _ | i) (_ | _ | j) <;>
            simp [Symm.dbl, Symm.ext, antiSign, Symm.phi, Option.elim]))
    (Change.respects_relabel_momAct _ _ _ _ (by rintro (i | (_ | _)) <;> rfl) τ)
    (Change.respects_relabel_momAct _ _ _ _ (by rintro (_ | _ | i) <;> rfl) τ)
    (fun R i => by rcases i with _ | _ | i <;> rfl)
    (fun R i => by rcases i with i | (_ | _) <;> rfl)).trans
  ((congrAct (momAct_dbl (G := G) G.c τ).symm Y).trans (Morita.equiv _))

/-- A coordinate of sign `u` changes the degree of a real class by `u`. -/
theorem realStep [CompactSpace X] {τ : C(X, X)} (hτ : ∀ x, τ (τ x) = x) (Y : Set X) (u : ℤˣ)
    (s : ZMod 8) :
    Nonempty (Phases (realClass s) (momAct _ (τ.prodMap (siAct u))) (suspSet Y) ≃+
      Phases (realClass (s + ((u : ℤ) : ZMod 8))) (momAct _ τ) Y) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · have hτ' : ∀ p : X × SI, τ.prodMap (siAct 1) (τ.prodMap (siAct 1) p) = p := fun p =>
      Prod.ext (hτ p.1) (Subtype.ext (by simp [siAct]))
    exact ⟨((congrSymm (congrArg realClass (add_sub_cancel_right s 1).symm) _ _).trans
      (realShift hτ' _ (s + 1)).symm).trans ((suspend _ τ 1 Y).trans
      ((undoExt _ τ Y).trans (congrSymm (congrArg realClass (by simp)) τ Y)))⟩
  · exact ⟨(suspend _ τ (-1) Y).trans ((realShift hτ Y s).trans
      (congrSymm (congrArg realClass (by simp [sub_eq_add_neg])) τ Y))⟩

/-- A coordinate of sign `u` changes the degree of a complex class by `u`. -/
theorem complexStep [CompactSpace X] (τ : C(X, X)) (Y : Set X) (u : ℤˣ) (s : ZMod 2) :
    Nonempty (Phases (complexClass s) (momAct _ (τ.prodMap (siAct u))) (suspSet Y) ≃+
      Phases (complexClass (s + ((u : ℤ) : ZMod 2))) (momAct _ τ) Y) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨((congrSymm (congrArg complexClass (add_sub_cancel_right s 1).symm) _ _).trans
      (complexShift _ _ (s + 1)).symm).trans ((suspend _ τ 1 Y).trans
      ((undoExt _ τ Y).trans (congrSymm (congrArg complexClass (by simp)) τ Y)))⟩
  · exact ⟨(suspend _ τ (-1) Y).trans ((complexShift τ Y s).trans
      (congrSymm (congrArg complexClass (by simp [sub_eq_add_neg])) τ Y))⟩

/-! ### The signed cube -/

/-- The coordinates of sign `-1` reversed. -/
noncomputable def cubeFlip (e : Fin d → ℤˣ) : C(Cube d, Cube d) :=
  ⟨fun x i => siAct (e i) (x i),
    continuous_pi fun i => (siAct (e i)).continuous.comp (continuous_apply i)⟩

/-- Flipping twice does nothing. -/
theorem cubeFlip_cubeFlip (e : Fin d → ℤˣ) (x : Cube d) : cubeFlip e (cubeFlip e x) = x :=
  funext fun i => Subtype.ext (by
    rcases Int.units_eq_one_or (e i) with h | h <;> simp [cubeFlip, siAct, h])

/-- The phases of the data `G` on a signed cube relative to its boundary. -/
abbrev FlipPhases (G : Symm) (e : Fin d → ℤˣ) : Type :=
  Phases G (momAct G (cubeFlip e)) (cubeBoundary d)

/-- The points of `X × [-1, 1]^d` over `Y` or over the boundary of the cube. -/
def flipSet (Y : Set X) (d : ℕ) : Set (X × Cube d) := {p | p.1 ∈ Y ∨ p.2 ∈ cubeBoundary d}

/-- The last coordinate split off. -/
noncomputable def cubeSplit (X : Type) [TopologicalSpace X] (d : ℕ) :
    C(X × Cube (d + 1), (X × Cube d) × SI) :=
  ⟨fun p => ((p.1, Fin.init p.2), p.2 (Fin.last d)), by fun_prop⟩

/-- A coordinate appended. -/
noncomputable def cubeJoin (X : Type) [TopologicalSpace X] (d : ℕ) :
    C((X × Cube d) × SI, X × Cube (d + 1)) :=
  ⟨fun p => (p.1.1, Fin.snoc p.1.2 p.2), by fun_prop⟩

/-- The signed cube of dimension `d + 1` over a space is a suspension of one of dimension `d`. -/
noncomputable def flipSucc (G : Symm) (τ : C(X, X)) (Y : Set X) (e : Fin (d + 1) → ℤˣ) :
    Phases G (momAct G (τ.prodMap (cubeFlip e))) (flipSet Y (d + 1)) ≃+
      Phases G (momAct G ((τ.prodMap (cubeFlip (Fin.init e))).prodMap (siAct (e (Fin.last d)))))
        (suspSet (flipSet Y d)) :=
  Phases.mapEquiv (cubeJoin X d) (cubeSplit X d)
    ⟨fun i p => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true]
        · rfl
        · refine Prod.ext rfl (funext fun j => ?_)
          induction j using Fin.lastCases <;> simp [cubeJoin, cubeFlip, Fin.init],
      fun p hp => by
        rcases hp with (hY | ⟨i, hi⟩) | h
        · exact Or.inl hY
        · exact Or.inr ⟨i.castSucc, by simpa [cubeJoin] using hi⟩
        · exact Or.inr ⟨Fin.last d, by simpa [cubeJoin] using h⟩⟩
    ⟨fun i x => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true] <;> rfl,
      fun x hx => by
        rcases hx with hY | ⟨i, hi⟩
        · exact Or.inl (Or.inl hY)
        · induction i using Fin.lastCases with
          | last => exact Or.inr hi
          | cast i => exact Or.inl (Or.inr ⟨i, hi⟩)⟩
    (fun x => by simp [cubeJoin, cubeSplit])
    (fun p => by simp [cubeJoin, cubeSplit])

/-- In dimension zero nothing is added to the space. -/
noncomputable def flipZero (G : Symm) (τ : C(X, X)) (Y : Set X) (e : Fin 0 → ℤˣ) :
    Phases G (momAct G (τ.prodMap (cubeFlip e))) (flipSet Y 0) ≃+ Phases G (momAct G τ) Y :=
  Phases.mapEquiv ((ContinuousMap.id X).prodMk (ContinuousMap.const X default))
    ⟨Prod.fst, continuous_fst⟩
    ⟨fun i _ => by
        cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true]
        · rfl
        · exact Prod.ext rfl (Subsingleton.elim _ _),
      fun _ hx => Or.inl hx⟩
    ⟨fun i _ => by cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true] <;> rfl,
      fun _ hp => hp.resolve_right fun ⟨i, _⟩ => i.elim0⟩
    (fun _ => Prod.ext rfl (Subsingleton.elim _ _)) (fun _ => rfl)

/-- **Descent of the real classes over a space.** -/
theorem descend_realClass [CompactSpace X] {τ : C(X, X)} (hτ : ∀ x, τ (τ x) = x) (Y : Set X) :
    ∀ {d : ℕ} (e : Fin d → ℤˣ) (s : ZMod 8),
      Nonempty (Phases (realClass s) (momAct _ (τ.prodMap (cubeFlip e))) (flipSet Y d) ≃+
        Phases (realClass (s + ∑ i, ((e i : ℤ) : ZMod 8))) (momAct _ τ) Y)
  | 0, e, s => ⟨(flipZero _ τ Y e).trans (congrSymm (congrArg realClass (by simp)) τ Y)⟩
  | d + 1, e, s => by
    obtain ⟨f⟩ := realStep (τ := τ.prodMap (cubeFlip (Fin.init e)))
      (fun p => Prod.ext (hτ p.1) (cubeFlip_cubeFlip _ p.2)) (flipSet Y d) (e (Fin.last d)) s
    obtain ⟨g⟩ := descend_realClass hτ Y (Fin.init e) (s + ((e (Fin.last d) : ℤ) : ZMod 8))
    rw [Fin.sum_univ_castSucc, add_comm (∑ _, _), ← add_assoc]
    exact ⟨(flipSucc _ τ Y e).trans (f.trans g)⟩

/-- **Descent of the complex classes over a space.** -/
theorem descend_complexClass [CompactSpace X] (τ : C(X, X)) (Y : Set X) :
    ∀ {d : ℕ} (e : Fin d → ℤˣ) (s : ZMod 2),
      Nonempty (Phases (complexClass s) (momAct _ (τ.prodMap (cubeFlip e))) (flipSet Y d) ≃+
        Phases (complexClass (s + ∑ i, ((e i : ℤ) : ZMod 2))) (momAct _ τ) Y)
  | 0, e, s => ⟨(flipZero _ τ Y e).trans (congrSymm (congrArg complexClass (by simp)) τ Y)⟩
  | d + 1, e, s => by
    obtain ⟨f⟩ := complexStep (τ.prodMap (cubeFlip (Fin.init e))) (flipSet Y d) (e (Fin.last d)) s
    obtain ⟨g⟩ := descend_complexClass τ Y (Fin.init e) (s + ((e (Fin.last d) : ℤ) : ZMod 2))
    rw [Fin.sum_univ_castSucc, add_comm (∑ _, _), ← add_assoc]
    exact ⟨(flipSucc _ τ Y e).trans (f.trans g)⟩

/-- A signed cube is a signed cube over a point. -/
noncomputable def flipPoint (G : Symm) (e : Fin d → ℤˣ) : FlipPhases G e ≃+
    Phases G (momAct G ((ContinuousMap.id Unit).prodMap (cubeFlip e)))
      (flipSet (∅ : Set Unit) d) :=
  Phases.mapEquiv ⟨Prod.snd, continuous_snd⟩
    ((ContinuousMap.const (Cube d) ()).prodMk (ContinuousMap.id _))
    ⟨fun i _ => by cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true] <;> rfl,
      fun _ hp => hp.resolve_left id⟩
    ⟨fun i _ => by cases h : G.anti i <;> simp only [momAct, h, cond_false, cond_true] <;> rfl,
      fun _ hx => Or.inr hx⟩
    (fun _ => rfl) (fun _ => Prod.ext (Subsingleton.elim _ _) rfl)

/-- **Descent of the real classes.** -/
theorem flipPhases_realClass (e : Fin d → ℤˣ) (s : ZMod 8) :
    Nonempty (FlipPhases (realClass s) e ≃+
      PointPhases (realClass (s + ∑ i, ((e i : ℤ) : ZMod 8)))) :=
  (descend_realClass (X := Unit) (τ := ContinuousMap.id Unit) (fun _ => rfl) ∅ e s).map fun f =>
    (flipPoint _ e).trans (f.trans (congrAct (momAct_point _) ∅))

/-- **Descent of the complex classes.** -/
theorem flipPhases_complexClass (e : Fin d → ℤˣ) (s : ZMod 2) :
    Nonempty (FlipPhases (complexClass s) e ≃+
      PointPhases (complexClass (s + ∑ i, ((e i : ℤ) : ZMod 2)))) :=
  (descend_complexClass (X := Unit) (ContinuousMap.id Unit) ∅ e s).map fun f =>
    (flipPoint _ e).trans (f.trans (congrAct (momAct_point _) ∅))

/-- The phases of a real class on the cube of momenta. -/
theorem cubePhases_realClass (s : ZMod 8) (d : ℕ) :
    Nonempty (CubePhases (realClass s) d ≃+ PointPhases (realClass (s - (d : ZMod 8)))) := by
  obtain ⟨f⟩ := flipPhases_realClass (fun _ : Fin d => (-1 : ℤˣ)) s
  exact ⟨f.trans (congrPoint (congrArg realClass (by simp [sub_eq_add_neg])))⟩

/-- The phases of a complex class on the cube of momenta. -/
theorem cubePhases_complexClass (s : ZMod 2) (d : ℕ) :
    Nonempty (CubePhases (complexClass s) d ≃+ PointPhases (complexClass (s - (d : ZMod 2)))) := by
  obtain ⟨f⟩ := flipPhases_complexClass (fun _ : Fin d => (-1 : ℤˣ)) s
  exact ⟨f.trans (congrPoint (congrArg complexClass (by simp [sub_eq_add_neg])))⟩

end FreeFermion
