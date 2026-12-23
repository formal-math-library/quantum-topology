import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.CentralSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.Eigenvector

/-!
# Operators on the sections of bundles over a curve

On a curve with a global vector field a connection on a torsor acts on the global sections of the
associated bundles. So do the central elements of the Lie algebra, as vertical derivations, and
these operators commute.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.sectionValue`: the value of a functional on a section.
* `ClassicalLanglands.BunG.TwoChartTorsor.constantConnection`: the vertical derivations of a central
  element.

## Main results

* `HopfAlgebra.AffineTorsor.IsConnectionOver.apply_constantRow`: central elements commute with
  connections.
* `ClassicalLanglands.BunG.TwoChartTorsor.Connection.exists_operators`: the operators.
-/

noncomputable section

open TensorProduct Module
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

attribute [local instance] AffineTorsor.rowsModule

namespace HopfAlgebra.AffineTorsor

variable {k M B : Type u} [Field k] [CommRing M] [HopfAlgebra k M] [CommRing B] [Algebra k B]
  {T : AffineTorsor k M B}

/-- A connection acts on the sections of associated bundles. -/
theorem IsConnectionOver.comp_mem_rows {n : ℕ} {c : Fin n → Fin n → M} {D : Derivation k B B}
    {δ : Derivation k T.A T.A} (h : T.IsConnectionOver D δ) (x : T.rows c) :
    (fun j ↦ δ ((x : Fin n → T.A) j)) ∈ T.rows c := by
  simpa using h.mul_mem_rows x.2 1

variable {m : ℕ} {d : Fin m → Fin m → M} {b : Basis (Fin m) k (PointDerivation k M)}

/-- Constant rows are carried to constant rows. -/
theorem Hom.mapRows_constantRow {B' : Type u} [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
    {P : AffineTorsor k M B} {P' : AffineTorsor k M B'} (f : Hom φ P P') {ξ : Fin m → k}
    (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)) :
    f.mapRows (P.constantRow hξ) = P'.constantRow hξ :=
  Subtype.ext (funext fun _ ↦ f.toAlgHom.commutes _)

variable [Algebra.FiniteType k M] (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The values of the vertical derivation of a constant row. -/
theorem rowDerivation_constantRow {ξ : Fin m → k}
    (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)) (a : T.A) :
    T.rowDerivation hb (T.constantRow hξ) a = TensorProduct.rid k T.A
      ((PointDerivation.toForm k M (∑ i, ξ i • b i)).lTensor T.A (T.coaction.coact a)) := by
  rw [rowDerivation_apply]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f =>
    simp [RightComodule.formOfRow_apply, constantRow, Algebra.algebraMap_eq_smul_one, smul_smul,
      Finset.mul_sum, Finset.sum_smul, mul_comm]

/-- The vertical derivation of a constant row commutes with connections. -/
theorem IsConnectionOver.apply_constantRow {D : Derivation k B B} {δ : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) {ξ : Fin m → k}
    (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)) (a : T.A) :
    δ (T.rowDerivation hb (T.constantRow hξ) a) =
      T.rowDerivation hb (T.constantRow hξ) (δ a) := by
  rw [rowDerivation_constantRow, rowDerivation_constantRow,
    show T.coaction.coact (δ a) = _ from (h.isEquivariant.apply a).symm]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f => simp

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k M R : Type u} [Field k] [CommRing M] [HopfAlgebra k M] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → M}

/-- A connection on a chart acts on the sections of bundles. -/
theorem exists_rowsEnd {A : Type u} [CommRing A] [Algebra k A] {P : AffineTorsor k M (R ⊗[k] A)}
    {D : Derivation k A A} {δ : Derivation k P.A P.A}
    (h : P.IsConnectionOver (baseDerivation R D) δ) :
    ∃ f : Module.End R (P.rows c), ∀ x j, (f x : Fin n → P.A) j = δ ((x : Fin n → P.A) j) := by
  refine ⟨{ toFun := fun x ↦ ⟨_, h.comp_mem_rows x⟩, map_add' := fun x y ↦ ?_,
            map_smul' := fun r x ↦ ?_ }, fun _ _ ↦ rfl⟩
  · exact Subtype.ext (funext fun j ↦ map_add δ _ _)
  · refine Subtype.ext (funext fun j ↦ ?_)
    change δ (algebraMap R (R ⊗[k] A) r • (x : Fin n → P.A) j) =
      algebraMap R (R ⊗[k] A) r • δ ((x : Fin n → P.A) j)
    rw [Algebra.smul_def, Derivation.leibniz, h.apply_algebraMap]
    simp [Algebra.smul_def]

variable {F : C.CoordinateFields} {U : TwoChartTorsor M C R}

/-- Global sections are sections on the charts that agree on the overlap. -/
theorem mem_ker_cechBase_zero {x : U.P₀.rows c × U.P₁.rows c} :
    x ∈ LinearMap.ker (U.cechBase c 0) ↔ ∀ j, U.ι₀.toAlgHom ((x.1 : Fin n → U.P₀.A) j) =
      U.ι₁.toAlgHom ((x.2 : Fin n → U.P₁.A) j) := by
  rw [LinearMap.mem_ker, cechBase_apply, cech, LinearMap.coe_mk, AddHom.coe_mk, zpow_zero,
    Units.val_one, one_smul, sub_eq_zero, Subtype.ext_iff, funext_iff]
  rfl

/-- A connection over global vector fields acts on the global sections of bundles. -/
theorem Connection.exists_end (hF : F.g = 1) (D : U.Connection F) :
    ∃ f : Module.End R (LinearMap.ker (U.cechBase c 0)), ∀ x, (∀ j,
      ((f x).1.1 : Fin n → U.P₀.A) j = D.conn₀ ((x.1.1 : Fin n → U.P₀.A) j)) ∧
        ∀ j, ((f x).1.2 : Fin n → U.P₁.A) j = D.conn₁ ((x.1.2 : Fin n → U.P₁.A) j) := by
  obtain ⟨f₀, h₀⟩ := exists_rowsEnd (c := c) D.isConnection₀
  obtain ⟨f₁, h₁⟩ := exists_rowsEnd (c := c) D.isConnection₁
  refine ⟨(f₀.prodMap f₁).restrict fun x hx ↦ mem_ker_cechBase_zero.2 fun j ↦ ?_,
    fun x ↦ ⟨h₀ _, h₁ _⟩⟩
  have e₀ := D.isRestriction₀ ((x.1 : Fin n → U.P₀.A) j)
  have e₁ := D.isRestriction₁ ((x.2 : Fin n → U.P₁.A) j)
  rw [hF, Units.val_one, ← Algebra.TensorProduct.one_def, map_one, one_mul] at e₀
  rw [map_one, one_mul, ← mem_ker_cechBase_zero.1 hx j] at e₁
  rw [LinearMap.prodMap_apply, h₀, h₁, ← e₀, ← e₁]

variable (U c) in
/-- The value of a functional on global sections, on the overlap. -/
def sectionValue (l : Fin n → k) : LinearMap.ker (U.cechBase c 0) →+ U.P.A where
  toFun x := ∑ j, l j • U.ι₀.toAlgHom ((x.1.1 : Fin n → U.P₀.A) j)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

/-- It is linear over the parameters. -/
theorem sectionValue_smul (l : Fin n → k) (r : R) (x : LinearMap.ker (U.cechBase c 0)) :
    U.sectionValue c l (r • x) =
      algebraMap (R ⊗[k] C.A) U.P.A (r ⊗ₜ 1) * U.sectionValue c l x := by
  have h (j) : U.ι₀.toAlgHom (((r • x).1.1 : Fin n → U.P₀.A) j) =
      algebraMap (R ⊗[k] C.A) U.P.A (r ⊗ₜ 1) * U.ι₀.toAlgHom ((x.1.1 : Fin n → U.P₀.A) j) := by
    change U.ι₀.toAlgHom (algebraMap R (R ⊗[k] C.A₀) r • (x.1.1 : Fin n → U.P₀.A) j) = _
    rw [Algebra.smul_def, map_mul, U.ι₀.map_algebraMap]
    simp
  simp only [sectionValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, Finset.mul_sum, mul_smul_comm]

/-- Values of functionals on derived sections. -/
theorem Connection.sectionValue_apply (hF : F.g = 1) (D : U.Connection F)
    {f : LinearMap.ker (U.cechBase c 0) → LinearMap.ker (U.cechBase c 0)}
    (hf : ∀ x j, ((f x).1.1 : Fin n → U.P₀.A) j = D.conn₀ ((x.1.1 : Fin n → U.P₀.A) j))
    (l : Fin n → k) (x) : U.sectionValue c l (f x) = D.conn (U.sectionValue c l x) := by
  have e (a) : D.conn (U.ι₀.toAlgHom a) = U.ι₀.toAlgHom (D.conn₀ a) := by
    have e₀ := D.isRestriction₀ a
    rwa [hF, Units.val_one, ← Algebra.TensorProduct.one_def, map_one, one_mul] at e₀
  simp only [sectionValue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hf, map_sum, Derivation.map_smul, e]

/-- Operators on global sections commute if they do so on functions. -/
theorem commute_of_forall_apply {f f' : Module.End R (LinearMap.ker (U.cechBase c 0))}
    {δ₀ δ₀' : U.P₀.A → U.P₀.A} {δ₁ δ₁' : U.P₁.A → U.P₁.A}
    (hf : ∀ x, (∀ j, ((f x).1.1 : Fin n → U.P₀.A) j = δ₀ ((x.1.1 : Fin n → U.P₀.A) j)) ∧
      ∀ j, ((f x).1.2 : Fin n → U.P₁.A) j = δ₁ ((x.1.2 : Fin n → U.P₁.A) j))
    (hf' : ∀ x, (∀ j, ((f' x).1.1 : Fin n → U.P₀.A) j = δ₀' ((x.1.1 : Fin n → U.P₀.A) j)) ∧
      ∀ j, ((f' x).1.2 : Fin n → U.P₁.A) j = δ₁' ((x.1.2 : Fin n → U.P₁.A) j))
    (h₀ : ∀ a, δ₀ (δ₀' a) = δ₀' (δ₀ a)) (h₁ : ∀ a, δ₁ (δ₁' a) = δ₁' (δ₁ a)) : Commute f f' := by
  have key (x) : f (f' x) = f' (f x) :=
    Subtype.ext (Prod.ext
      (Subtype.ext (funext fun l ↦ ((hf (f' x)).1 l).trans ((congrArg δ₀ ((hf' x).1 l)).trans
        ((h₀ _).trans ((congrArg δ₀' ((hf x).1 l).symm).trans ((hf' (f x)).1 l).symm)))))
      (Subtype.ext (funext fun l ↦ ((hf (f' x)).2 l).trans ((congrArg δ₁ ((hf' x).2 l)).trans
        ((h₁ _).trans ((congrArg δ₁' ((hf x).2 l).symm).trans ((hf' (f x)).2 l).symm))))))
  exact LinearMap.ext key

variable {m : ℕ} {d : Fin m → Fin m → M} {b : Basis (Fin m) k (PointDerivation k M)}
  [Algebra.FiniteType k M] (hb : ∀ j, adjointCoact k M (b j) = ∑ i, b i ⊗ₜ d i j)

variable (U) in
/-- The vertical derivations of a constant row. -/
def constantConnection {ξ : Fin m → k} (hξ : ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)) :
    U.Connection ⟨0, 0, 0, 1, by simp, by simp⟩ :=
  have h {A : Type u} [CommRing A] [Algebra k A] (P : AffineTorsor k M (R ⊗[k] A)) :
      P.IsConnectionOver (baseDerivation R (0 : Derivation k A A))
        (P.rowDerivation hb (P.constantRow hξ)) := by
    have h₀ : P.IsConnectionOver (baseDerivation R (0 : Derivation k A A)) 0 :=
      ⟨LinearMap.ext fun a ↦ by simp, fun b ↦ by
        induction b with
        | zero => simp
        | add x y hx hy => simpa using congrArg₂ (· + ·) hx hy
        | tmul r a => simp⟩
    simpa using h₀.add_row hb (P.constantRow hξ)
  { conn₀ := U.P₀.rowDerivation hb (U.P₀.constantRow hξ)
    conn₁ := U.P₁.rowDerivation hb (U.P₁.constantRow hξ)
    conn := U.P.rowDerivation hb (U.P.constantRow hξ)
    isConnection₀ := h _
    isConnection₁ := h _
    isConnection := h _
    isRestriction₀ a := by
      rw [Units.val_one, ← Algebra.TensorProduct.one_def, map_one, one_mul,
        AffineTorsor.Hom.apply_rowDerivation, AffineTorsor.Hom.mapRows_constantRow]
    isRestriction₁ a := by
      rw [map_one, one_mul, AffineTorsor.Hom.apply_rowDerivation,
        AffineTorsor.Hom.mapRows_constantRow] }

variable (c) in
/-- A connection and the centre act on the global sections by commuting operators. -/
theorem Connection.exists_operators (hF : F.g = 1) (D : U.Connection F) :
    ∃ f : Option {ξ : Fin m → k // ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)} →
        Module.End R (LinearMap.ker (U.cechBase c 0)),
      (∀ i j, Commute (f i) (f j)) ∧
      (∀ l x, U.sectionValue c l (f none x) = D.conn (U.sectionValue c l x)) ∧
      ∀ ξ l x, U.sectionValue c l (f (some ξ) x) =
        U.P.rowDerivation hb (U.P.constantRow ξ.2) (U.sectionValue c l x) := by
  refine (D.exists_end (c := c) hF).elim fun f hf ↦ ?_
  choose g hg using fun ξ : {ξ : Fin m → k // ∀ i, ∑ j, ξ j • d i j = algebraMap k M (ξ i)} ↦
    (constantConnection U hb ξ.2).exists_end (c := c) rfl
  have hfg (ξ) : Commute f (g ξ) := commute_of_forall_apply hf (hg ξ)
    (D.isConnection₀.apply_constantRow hb ξ.2) (D.isConnection₁.apply_constantRow hb ξ.2)
  have hgg (ξ ξ') : Commute (g ξ) (g ξ') := commute_of_forall_apply (hg ξ) (hg ξ')
    ((constantConnection U hb ξ.2).isConnection₀.apply_constantRow hb ξ'.2)
    ((constantConnection U hb ξ.2).isConnection₁.apply_constantRow hb ξ'.2)
  refine ⟨fun i ↦ i.elim f g, fun i j ↦ ?_, D.sectionValue_apply hF (f := f) fun x ↦ (hf x).1,
    fun ξ ↦ (constantConnection U hb ξ.2).sectionValue_apply rfl (f := g ξ) fun x ↦ (hg ξ x).1⟩
  rcases i with _ | ξ <;> rcases j with _ | ξ'
  exacts [.refl _, hfg _, (hfg _).symm, hgg _ _]

end ClassicalLanglands.BunG.TwoChartTorsor
