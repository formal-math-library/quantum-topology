import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object
import Canon.MatrixFactorization.Equivariant.Linear

/-!
# Factorizations and their maps as operators on cochains

An equivariant factorization is a total operator on cochains, a map of factorizations is an operator
that is linear over the forms and commutes with the totals, and a homotopy is an operator of degree
`-1`.

## Main definitions

* `FurtherTheory.cochainTotal`: the total operator of a factorization.
* `FurtherTheory.cochainMap`: the operator of a map.
* `FurtherTheory.ofTotal`: the factorization with a given total operator.
* `FurtherTheory.homOfCochainMap`: the map with a given operator.

## Main results

* `FurtherTheory.homotopic_iff`: homotopies as operators.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

section Field

variable {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}
  {Γ : Subgroup (StrongGroup G n ℓ)}

/-- The field of an operator: its values on the constants. -/
def operatorField (A : S.cochains W →ₗ[ℂ] S.cochains W') : S.Field W W' := fun T z =>
  LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ (S.cochains W').subtype ∘ₗ A ∘ₗ constC

theorem isHomogeneousFor_operatorField (h : IsParityRep R₀ ρ σ) (h' : IsParityRep R₀ ρ' σ')
    {A : S.cochains W →ₗ[ℂ] S.cochains W'} (hA : IsFormMap Γ p ρ σ ρ' σ' A) :
    IsHomogeneousFor S Γ ρ σ ρ' σ' p (operatorField A) ∧
      ∀ m : S.cochains W, S.act σ σ' (operatorField A) m.1 = (A m).1 := by
  obtain ⟨f, hf, e⟩ := hA.exists_field h h'
  have : f = operatorField A := funext fun T => funext fun z => LinearMap.ext fun w =>
    congrFun (congrFun ((coe_actC_constC f hf.regular w).symm.trans (e (constC w))) T) z
  rw [← this]
  exact ⟨hf, e⟩

theorem isHomogeneous_of_for {f : S.Field W W'} (hf : IsHomogeneousFor S ⊤ ρ σ ρ' σ' p f) :
    S.IsHomogeneous ρ σ ρ' σ' p f :=
  ⟨hf.regular, hf.parity, fun s => hf.equivariant s trivial⟩

theorem isHomogeneousFor_top {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f) :
    IsHomogeneousFor S ⊤ ρ σ ρ' σ' p f :=
  ⟨hf.regular, hf.parity, fun s _ => hf.equivariant s⟩

end Field

variable {F : S.Point → ℂ} (X : MixedFactorization S F) {Y Z : MixedFactorization S F}

/-- The total operator of a factorization, as a linear map of cochains. -/
def cochainTotal : Module.End ℂ (S.cochains X.carrier) :=
  totalC X.rational X.sign (isHomogeneousFor_top X.homogeneous).regular

theorem cochainTotal_sub_ceC : cochainTotal X - ceC X.rational =
    actC X.sign X.sign X.diff (isHomogeneousFor_top X.homogeneous).regular :=
  LinearMap.ext fun m => add_sub_cancel_left (ceC X.rational m) _

theorem isFormMap_cochainTotal_sub :
    IsFormMap ⊤ 1 X.rep X.sign X.rep X.sign (cochainTotal X - ceC X.rational) := by
  rw [cochainTotal_sub_ceC]
  exact isFormMap_actC (isParityRep_rep X) (isParityRep_rep X) (isHomogeneousFor_top X.homogeneous)

theorem cochainTotal_cochainTotal (m : S.cochains X.carrier) :
    (cochainTotal X (cochainTotal X m)).1 = fun T z => F z • m.1 T z :=
  X.total_total m.1 m.2

variable {X}

/-- The operator of a map of factorizations. -/
def cochainMap (f : X ⟶ Y) : S.cochains X.carrier →ₗ[ℂ] S.cochains Y.carrier :=
  actC X.sign Y.sign f.field f.homogeneous.regular

theorem isFormMap_cochainMap (f : X ⟶ Y) :
    IsFormMap ⊤ 0 X.rep X.sign Y.rep Y.sign (cochainMap f) :=
  isFormMap_actC (isParityRep_rep X) (isParityRep_rep Y) (isHomogeneousFor_top f.homogeneous)

theorem cochainMap_cochainTotal (f : X ⟶ Y) (m : S.cochains X.carrier) :
    cochainMap f (cochainTotal X m) = cochainTotal Y (cochainMap f m) :=
  Subtype.ext (f.comm m.1 m.2)

theorem cochainMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (m : S.cochains X.carrier) :
    cochainMap (f ≫ g) m = cochainMap g (cochainMap f m) :=
  Subtype.ext (act_compField Y.sign_sign g.field f.field m.1)

theorem cochainMap_injective {f g : X ⟶ Y} (h : ∀ m, cochainMap f m = cochainMap g m) : f = g :=
  EquivariantFactorization.Hom.ext (field_ext_of_const fun v =>
    congrArg Subtype.val (h (constC v)))

/-- The map of factorizations with a given operator. -/
def homOfCochainMap (A : S.cochains X.carrier →ₗ[ℂ] S.cochains Y.carrier)
    (hA : IsFormMap ⊤ 0 X.rep X.sign Y.rep Y.sign A)
    (hc : ∀ m, A (cochainTotal X m) = cochainTotal Y (A m)) : X ⟶ Y where
  field := operatorField A
  homogeneous := isHomogeneous_of_for
    (isHomogeneousFor_operatorField (isParityRep_rep X) (isParityRep_rep Y) hA).1
  comm m hm := by
    have e := (isHomogeneousFor_operatorField (isParityRep_rep X) (isParityRep_rep Y) hA).2
    exact (e (cochainTotal X ⟨m, hm⟩)).trans ((congrArg Subtype.val (hc ⟨m, hm⟩)).trans
      (congrArg Y.total (e ⟨m, hm⟩).symm))

@[simp] theorem cochainMap_homOfCochainMap {A : S.cochains X.carrier →ₗ[ℂ] S.cochains Y.carrier}
    (hA : IsFormMap ⊤ 0 X.rep X.sign Y.rep Y.sign A)
    (hc : ∀ m, A (cochainTotal X m) = cochainTotal Y (A m)) (m : S.cochains X.carrier) :
    cochainMap (homOfCochainMap A hA hc) m = A m :=
  Subtype.ext ((isHomogeneousFor_operatorField (isParityRep_rep X) (isParityRep_rep Y) hA).2 m)

/-- Two maps of factorizations are homotopic when their operators differ by the commutator of the
totals with an operator of degree `-1`. -/
theorem homotopic_iff (f g : X ⟶ Y) : EquivariantFactorization.homotopic f g ↔
    ∃ h : S.cochains X.carrier →ₗ[ℂ] S.cochains Y.carrier,
      IsFormMap ⊤ (-1) X.rep X.sign Y.rep Y.sign h ∧
        ∀ m, cochainMap f m - cochainMap g m =
          cochainTotal Y (h m) + h (cochainTotal X m) := by
  constructor
  · rintro ⟨k, hk, e⟩
    refine ⟨actC X.sign Y.sign k hk.regular,
      isFormMap_actC (isParityRep_rep X) (isParityRep_rep Y) (isHomogeneousFor_top hk),
      fun m => Subtype.ext ((sub_act f.field g.field m.1).symm.trans (e m.1 m.2))⟩
  · rintro ⟨h, hh, e⟩
    obtain ⟨hk, ek⟩ := isHomogeneousFor_operatorField (isParityRep_rep X) (isParityRep_rep Y) hh
    refine ⟨operatorField h, isHomogeneous_of_for hk, fun m hm => (sub_act f.field g.field m).trans
      ((congrArg Subtype.val (e ⟨m, hm⟩)).trans ?_)⟩
    exact congrArg₂ (· + ·) (congrArg Y.total (ek ⟨m, hm⟩).symm)
      (ek (cochainTotal X ⟨m, hm⟩)).symm

section Object

variable {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {σ : W →ₗ[ℂ] W} (h : IsParityRep R₀ ρ σ) (D : Module.End ℂ (S.cochains W))
  (hD : IsFormMap ⊤ 1 ρ σ ρ σ (D - ceC h.rational))
  (hF : ∀ m, (D (D m)).1 = fun T z => F z • m.1 T z)
  (hΦ : ∃ (N : ℕ) (Φ : ℕ → Submodule ℂ W), Φ 0 = ⊤ ∧ Φ N = ⊥ ∧ Antitone Φ ∧
    (∀ k h, ∀ w ∈ Φ k, ρ h w ∈ Φ k) ∧ (∀ k, ∀ w ∈ Φ k, σ w ∈ Φ k) ∧
      ∀ T : Finset (Root n ℓ), T ≠ ∅ → ∀ z k, ∀ w ∈ Φ k,
        operatorField (D - ceC h.rational) T z w ∈ Φ (k + 1))
include hD

theorem totalOp_operatorField (m : S.cochains W) :
    S.totalOp ρ σ (operatorField (D - ceC h.rational)) m.1 = (D m).1 := by
  rw [totalOp, (isHomogeneousFor_operatorField h h hD).2 m, LinearMap.sub_apply,
    AddSubgroupClass.coe_sub, coe_ceC]
  abel

/-- The factorization with a given total operator. -/
@[reducible]
def ofTotal : MixedFactorization S F where
  carrier := W
  rep := ρ
  rational := h.rational
  sign := σ
  sign_sign := h.sign_sign
  sign_rep := h.sign_rep
  diff := operatorField (D - ceC h.rational)
  homogeneous := isHomogeneous_of_for (isHomogeneousFor_operatorField h h hD).1
  filtered := hΦ
  total_total m hm := (congrArg _ (totalOp_operatorField h D hD ⟨m, hm⟩)).trans
    ((totalOp_operatorField h D hD (D ⟨m, hm⟩)).trans (hF ⟨m, hm⟩))

theorem cochainTotal_ofTotal (m : S.cochains W) :
    cochainTotal (ofTotal h D hD hF hΦ) m = D m :=
  Subtype.ext (totalOp_operatorField h D hD m)

end Object

end FurtherTheory
