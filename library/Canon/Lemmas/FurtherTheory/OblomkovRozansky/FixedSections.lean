import Canon.Lemmas.OblomkovRozansky.PushInvariants
import Canon.OblomkovRozansky.BorelProduct
import Canon.OblomkovRozansky.ClosureInvariants

/-!
# The cochains in the descent that the Borel subgroup fixes

The values of the descent of a factorization are cochains on the points `(b, z)`, with `b` in the
Borel subgroup `B`, which acts on them by left translations of `b`.  The ones that `B` fixes do not
depend on `b`: they are the cochains of the unipotent radical that the torus of `B` fixes.  On them
the differential is that of the factorization with its corrections plus `d_ce`.

## Main definitions

* `FurtherTheory.torusForms P`: the cochains that the torus fixes.
* `FurtherTheory.fixedCochain`: such a cochain in the values of the descent.

## Main results

* `FurtherTheory.exists_eq_fixedCochain`: every value that `B` fixes is one of them.
* `FurtherTheory.total_fixedCochain`: their differential.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n 1}

/-! ### The cochains that the torus fixes -/

/-- The cochains of a factorization of zero that the torus fixes. -/
def torusForms (P : MixedFactorization S fun _ => 0) :
    Submodule ℂ (Finset (Root n 1) → S.Point → P.carrier) where
  carrier := {x | x ∈ S.cochains P.carrier ∧ ∀ t, S.formRep P.rep (1, t, 1) x = x}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun t => by rw [formRep_add, h.2, h'.2]⟩
  zero_mem' := ⟨zero_mem _, fun t => by
    funext T
    simp [formRep]⟩
  smul_mem' c x h := ⟨Submodule.smul_mem _ c h.1, fun t => by
    conv_rhs => rw [← h.2 t]
    funext T
    simp [formRep, smul_comm c]⟩

variable {P Q : MixedFactorization S fun _ => 0}

namespace torusForms

/-- The differential of the factorization with its corrections plus `d_ce`. -/
def total (x : torusForms P) : torusForms P :=
  ⟨P.total x, P.total_mem_cochains x.2.1, fun t => by
    have e₁ := ceOn_formRep (ρ := P.rep) (1, t, 1) P.rational Finset.univ x.2.1
    have e₂ := act_formRep (1, t, 1) P.sign_sign P.homogeneous x.1
    rw [x.2.2, zpow_one] at e₂
    rw [x.2.2] at e₁
    exact (formRep_add (S := S) (ρ := P.rep) (1, t, 1) _ _).trans (congrArg₂ (· + ·)
      ((one_smul ℂ _).symm.trans e₁.symm) ((one_smul ℂ _).symm.trans e₂.symm))⟩

/-- The sign of the parity. -/
def sign (x : torusForms P) : torusForms P :=
  ⟨Forms.totalSign P.sign x, totalSign_mem_cochains _ x.2.1, fun t => by
    conv_rhs => rw [← x.2.2 t]
    funext T z
    simp [formRep, Forms.totalSign, P.sign_rep, smul_comm ((-1 : ℂ) ^ T.card)]⟩

/-- The action of `T_sc`. -/
def scale (τ : ℂˣ × ℂˣ) (x : torusForms P) : torusForms P :=
  ⟨S.formRep P.rep (1, 1, τ) x, formRep_mem_cochains _ x.2.1, fun t => by
    have hc : Commute (strongIncl G n 1 (1, t, 1)) (strongIncl G n 1 (1, 1, τ)) :=
      Commute.map (x := ((1, t, 1) : StrongGroup G n 1)) (y := (1, 1, τ))
        (Prod.ext rfl (by simp)) _
    conv_rhs => rw [← x.2.2 t]
    funext T
    rw [formRep, formRep, formRep, formRep, map_smul, map_smul, smul_comm,
      ← Module.End.mul_apply, ← Module.End.mul_apply, (hc.map (S.mapRep P.rep)).eq]⟩

/-- The action of a map of factorizations. -/
def map (f : P ⟶ Q) (x : torusForms P) : torusForms Q :=
  ⟨S.act P.sign Q.sign f.field x, act_mem_cochains f.homogeneous.regular x.2.1, fun t => by
    have e := act_formRep (1, t, 1) P.sign_sign f.homogeneous x.1
    rw [x.2.2, zpow_zero, one_smul] at e
    exact e.symm⟩

end torusForms

/-! ### Their values in the descent -/

section Fixed

variable {S : BorelSpace Unit unitFunctions n 1} {P Q : MixedFactorization S fun _ => 0}

/-- A cochain that the torus fixes, as a cochain on the points `(b, z)` that does not depend on `b`.
-/
def fixedCochain (x : torusForms P) : invariantCochains (productPullback P) :=
  ⟨(productSnd S).comap x.1, (productSnd S).comap_mem_cochains x.2.1, fun t =>
    ((productSnd S).comap_formRep P.rep ((), t, 1) x.1).trans
      (congrArg (productSnd S).comap (x.2.2 t))⟩

theorem fixedCochain_apply (x : torusForms P) (T : Finset (Root n 1)) (y : ProductPoint S) :
    (fixedCochain x).1 T y = x.1 T y.2 := by
  have hT : T = T.map (Root.mapCopy (productSnd S).copies) := by
    refine (Finset.map_refl (s := T)).symm.trans (congrArg (fun f => T.map f) ?_)
    exact Function.Embedding.ext fun _ => rfl
  conv_lhs => rw [hT]
  exact congrFun (Forms.comap_apply_map _ x.1 T) _

theorem fixedCochain_injective : Function.Injective (fixedCochain (P := P)) := fun x y h =>
  Subtype.ext (funext fun T => funext fun z => ((fixedCochain_apply x T (1, z)).symm.trans
    (congrFun (congrFun (congrArg Subtype.val h) T) _)).trans (fixedCochain_apply y T (1, z)))

/-- On these cochains the differential is that of the factorization plus `d_ce`. -/
theorem total_fixedCochain (x : torusForms P) :
    (productPullback P).total (fixedCochain x).1 = (fixedCochain (torusForms.total x)).1 :=
  (productSnd S).comap_totalOp P.rational P.sign P.diff x.2.1

theorem totalSign_fixedCochain (x : torusForms P) :
    Forms.totalSign (productPullback P).sign (fixedCochain x).1 =
      (fixedCochain (torusForms.sign x)).1 :=
  funext fun T => funext fun y =>
    (congrArg (fun u => (-1 : ℂ) ^ T.card • P.sign u) (fixedCochain_apply x T y)).trans
      (fixedCochain_apply (torusForms.sign x) T y).symm

/-- A map of factorizations acts on these cochains as on those of the factorization. -/
theorem act_fixedCochain (f : P ⟶ Q) (x : torusForms P) :
    (productSpace S).act P.sign Q.sign ((productSnd S).comap f.field) (fixedCochain x).1 =
      (fixedCochain (torusForms.map f x)).1 :=
  (productSnd S).act_comap P.sign Q.sign f.field x.1

/-- The Borel subgroup fixes these cochains, and `T_sc` acts on them as on those of the
factorization. -/
theorem actCochain_fixedCochain (h : EquivGroup Unit n 1) (x : torusForms P) :
    actCochain (productPullback P).rep h (fixedCochain x).1 =
      (fixedCochain (torusForms.scale h.2.2 x)).1 :=
  (congrArg ((productSpace S).formRep (productPullback P).rep (scalingStrong n h))
    (funext fun T => funext fun y : ProductPoint S => (fixedCochain_apply x T
      (translatePoint (h.2.1 0)⁻¹ y)).trans (fixedCochain_apply x T y).symm)).trans
        ((productSnd S).comap_formRep P.rep (scalingStrong n h) x.1)

/-- The Borel subgroup acts on the values of the descent by left translations. -/
theorem actCochain_borelIncl (c : borelSubgroup n)
    (m : Finset (Root n 1) → (productSpace S).Point → (productPullback P).carrier) :
    actCochain (productPullback P).rep (borelIncl Unit n c) m = translateCochain c m :=
  formRep_one _

/-- The cochains that the Borel subgroup fixes are given by those that the torus fixes. -/
theorem exists_eq_fixedCochain {m : invariantCochains (productPullback P)}
    (h : ∀ c, actCochain (productPullback P).rep (borelIncl Unit n c) m.1 = m.1) :
    ∃ x, m = fixedCochain x := by
  have hfix (c : borelSubgroup n) := (actCochain_borelIncl c m.1).symm.trans (h c)
  have hm (T : Finset (Root n 1)) (y : ProductPoint S) :
      m.1 T y = m.1 T ((1, y.2) : ProductPoint S) :=
    (congrFun (congrFun (hfix y.1) T) y).symm.trans
      (congrArg (fun b => m.1 T ((b, y.2) : ProductPoint S)) (inv_mul_cancel y.1))
  let x (T : Finset (Root n 1)) (z : S.Point) : P.carrier := m.1 T ((1, z) : ProductPoint S)
  have hx : x ∈ S.cochains P.carrier := fun T =>
    comp_mem_regularMaps (fun z : S.Point => ((1, z) : ProductPoint S)) (fun _ ha =>
      comp_productRing_mem (f := fun z : S.Point => ((1, z) : ProductPoint S))
        (fun i j => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j))
        (fun i => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i i)⁻¹) (fun _ hc => hc) ha)
      (m.2.1 T)
  have ht (t : Fin 1 → Fin n → ℂˣ) : S.formRep P.rep (1, t, 1) x = x :=
    funext fun T => funext fun z =>
      let y : ProductPoint S := (1, z)
      (congrArg (fun u => (monomialWeight Unit T ((), t, 1) : ℂ) •
        P.rep (strongIncl Unit n 1 ((), t, 1)) u)
          (hm T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • y)).symm).trans
            (congrFun (congrFun (m.2.2 t) T) y)
  exact ⟨⟨x, hx, ht⟩, Subtype.ext (funext fun T => funext fun y =>
    (hm T y).trans (fixedCochain_apply ⟨x, hx, ht⟩ T y).symm)⟩

end Fixed

end FurtherTheory
