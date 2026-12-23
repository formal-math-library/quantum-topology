/-
The possible top components of the lattice of an irreducible representation.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Extremal
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Lowest
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.KostantSlice

/-!
# Top components on the lattice of an irreducible representation

Let `V` be the irreducible representation with highest weight `i`.  The linear forms on its lattice
over a Kostant slice have their weights in the orbits of the dominant weights up to `i`, and the
eigenforms for the character of `i` are the multiples of one form with a value one: the conjugate of
the extremal form of the lowest weight.

## Main results

* `FurtherTheory.GinzburgKazhdan.mem_weightForms_of_isSingular`: the weights of the forms.
* `FurtherTheory.GinzburgKazhdan.eq_smul_conjForm_extremalForm`: the eigenforms.
* `FurtherTheory.GinzburgKazhdan.exists_isTopForm`: the possible top components.
-/

noncomputable section

open CategoryTheory ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module SatakeCategory WithConv

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A linear form of weight `m` only depends on the component of weight `m`. -/
theorem apply_act_weightFunctional {k H X : Type*} [Field k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
    {M : FDComod k H} {m : X} {ψ : M →ₗ[k] k}
    (hψ : ∀ z v, ψ (M.lieAction (PointDerivation.map φ z) v) = characterDifferential m z * ψ v)
    (v : M) : ψ (FDComod.act (FDComod.weightFunctional φ m) M v) = ψ v := by
  classical
  have hv : v ∈ ⨆ χ, FDComod.weightSpace φ M χ := FDComod.iSup_weightSpace φ M ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem χ v hv =>
    rw [FDComod.act_weightFunctional_eq φ M hv]
    split_ifs with h
    · rfl
    · obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h
      have h1 := hψ (torusVector k X l) v
      rw [lieAction_map_of_mem M hv, map_smul, smul_eq_mul, characterDifferential_torusVector,
        characterDifferential_torusVector, ← sub_eq_zero, ← sub_mul] at h1
      rw [map_zero, (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hl)]
  | zero => simp only [map_zero]
  | add v w _ _ hv hw => simp only [map_add, hv, hw]

variable {G : ComplexAlgebraicGroup} [IsSemisimple ℂ G.LieAlg]
  [ConnectedSpace (PrimeSpectrum G.functions)] {X : Type} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X} {ι Y : Type*} [AddCommGroup Y]
  [Finite ι] {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation ℂ (AddMonoidAlgebra ℂ X)} {e f : G.LieAlg} (hF : IsPrincipalFrame F b y e)
  (hehf : IsPrincipalSl2Triple e (PointDerivation.map φ y) f)
  (hS : HasAbelianCentralisers (kostantSlice hehf)) {V : FDComod ℂ G.functions}

include hF in
/-- **Eigenforms for a weight of multiplicity one are proportional.** -/
theorem apply_mul_apply_eq {m : X} {x₀ : V}
    (hm : FDComod.weightSpace φ V m ≤ Submodule.span ℂ {x₀})
    {α β : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ}
    (hα : α ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)))
    (hβ : β ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)))
    (u v : Lattice hS V) : α u * β v = α v * β u := by
  refine sub_eq_zero.1 (CartanRing.eq_zero_of_forall_regular R fun x hx ↦ ?_)
  obtain ⟨g, hg⟩ := exists_adjoint_slicePoint_eq hF hehf hx
  let E (α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) : V →ₗ[ℂ] ℂ :=
    (CartanRing.eval x).toLinearMap ∘ₗ α.restrictScalars ℂ ∘ₗ Lattice.const hS V ∘ₗ
      pointAct V g⁻¹
  have hE (α : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) (c) :
      CartanRing.eval x (α c) = E α (pointAct V g (Lattice.value hS V (slicePoint hehf
        (PointDerivation.map φ x)) c)) := by
    have h : pointAct V g⁻¹ (pointAct V g (Lattice.value hS V (slicePoint hehf
        (PointDerivation.map φ x)) c)) = Lattice.value hS V (slicePoint hehf
          (PointDerivation.map φ x)) c := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [← eval_apply_const_value]
    exact congrArg (fun v ↦ CartanRing.eval x (α (Lattice.const hS V v))) h.symm
  have hline : ∀ v : V, ∃ a : ℂ, ∀ α ∈ eigenforms (Lattice hS V) (character hehf φ
      (weightVector F m)), E α v = a * E α x₀ := fun v ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hm (FDComod.act_weightFunctional_mem φ V m v))
    refine ⟨a, fun α hα ↦ ?_⟩
    rw [← apply_act_weightFunctional (φ := φ) (m := m)
      (eval_apply_const_pointAct_inv hehf F hS hg hα) v, ← ha, map_smul, smul_eq_mul]
  obtain ⟨a, ha⟩ := hline (pointAct V g (Lattice.value hS V (slicePoint hehf
    (PointDerivation.map φ x)) u))
  obtain ⟨a', ha'⟩ := hline (pointAct V g (Lattice.value hS V (slicePoint hehf
    (PointDerivation.map φ x)) v))
  rw [map_sub, map_mul, map_mul, hE, hE, hE, hE, ha α hα, ha β hβ, ha' α hα, ha' β hβ]
  ring

variable [Fintype (torusWeylGroup φ)] {c : X}
  {S : WeightSystem (SliceRing (kostantSlice hehf)) (CartanRing hehf φ)
    (CentraliserAlgebra (kostantSlice hehf)) (torusWeylGroup φ) (DominantCoset b c)}
  (hchar : ∀ i, S.char i = character hehf φ (weightVector F i.1)) {m : X} {x : V} {ψ : V →ₗ[ℂ] ℂ}
  (hψ : IsLowestForm φ y m x ψ) {i : DominantCoset b c} {w : torusWeylGroup φ}
  (hw : w • weightVector F m = weightVector F i.1)

include hψ in
omit [Fintype (torusWeylGroup φ)] in
/-- The extremal form is one at the constant function of the vector of lowest weight. -/
theorem conjForm_extremalForm_const : conjForm w (extremalForm hF hehf hS ψ)
    (Lattice.const hS V x) = 1 := by
  rw [conjForm_apply, extremalForm_const hF hehf hS hψ.lieAction_eq_zero, hψ.apply_eq_one, map_one,
    smul_one]

include hψ hw hchar in
/-- **The extremal form is a possible top component.** -/
theorem conjForm_extremalForm_mem : conjForm w (extremalForm hF hehf hS ψ) ∈
    eigenforms (Lattice hS V) (S.char i) := by
  rw [hchar, ← hw, ← conjChar_character]
  exact conjForm_mem_eigenforms (extremalForm_mem_eigenforms hF hehf hS
    hψ.apply_lieAction_eq_zero hψ.apply_lieAction_map)

include hψ hw hchar in
/-- **The eigenforms of highest weight are multiples of the extremal form.** -/
theorem eq_smul_conjForm_extremalForm
    {q : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ}
    (hq : q ∈ eigenforms (Lattice hS V) (S.char i)) :
    q = q (Lattice.const hS V x) • conjForm w (extremalForm hF hehf hS ψ) := by
  have hq' : conjForm w⁻¹ q ∈ eigenforms (Lattice hS V) (character hehf φ (weightVector F m)) := by
    have h := conjForm_mem_eigenforms (w := w⁻¹) hq
    rwa [hchar, conjChar_character, ← hw, inv_smul_smul] at h
  refine LinearMap.ext fun u ↦ ?_
  have h := congrArg (w • ·) (apply_mul_apply_eq hF hehf hS hψ.weightSpace_le hq'
    (extremalForm_mem_eigenforms hF hehf hS hψ.apply_lieAction_eq_zero hψ.apply_lieAction_map) u
      (Lattice.const hS V x))
  simp only [smul_mul', conjForm_apply, smul_inv_smul] at h
  rw [LinearMap.smul_apply, smul_eq_mul, conjForm_apply, ← h, ← conjForm_apply,
    conjForm_extremalForm_const hF hehf hS hψ, mul_one]

include hψ hw hchar in
/-- The extremal form is a possible top component. -/
theorem isTopForm_conjForm_extremalForm :
    S.IsTopForm i (conjForm w (extremalForm hF hehf hS ψ)) where
  mem_eigenforms := conjForm_extremalForm_mem hF hehf hS hchar hψ hw
  isStable u σ hσ := by
    have h := conjForm_mem_eigenforms (w := σ)
      (conjForm_extremalForm_mem hF hehf hS hchar hψ hw)
    rw [hσ] at h
    have h1 := eq_smul_conjForm_extremalForm hF hehf hS hchar hψ hw h
    rw [conjForm_apply, conjForm_extremalForm_const hF hehf hS hψ, smul_one, one_smul] at h1
    exact LinearMap.congr_fun h1 u

include hF hchar in
/-- **The possible top components of the lattice of an irreducible representation** at its highest
weight are the multiples of one form with a value one. -/
theorem exists_isTopForm [Simple V] {T : TriangularFrame φ b} {v : V}
    (hv : (T.weightRep V).IsSingular i.1 v) (hv0 : v ≠ 0) :
    ∃ (p : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) (u : Lattice hS V),
      S.IsTopForm i p ∧ p u = 1 ∧ ∀ q, S.IsTopForm i q → ∃ a : CartanRing hehf φ, q = a • p := by
  obtain ⟨σ, hσ, m, x, ψ, hm, hψ⟩ := exists_isLowestForm hF hv hv0
  obtain ⟨w, hw⟩ := exists_smul_weightVector_eq F b hσ
  have hw := (hw m).trans (congrArg (weightVector F) hm)
  exact ⟨_, _, isTopForm_conjForm_extremalForm hF hehf hS hchar hψ hw,
    conjForm_extremalForm_const hF hehf hS hψ, fun q hq ↦
      ⟨_, eq_smul_conjForm_extremalForm hF hehf hS hchar hψ hw hq.1⟩⟩

include hF hchar in
/-- **The weights of the forms on the lattice of an irreducible representation** lie in the orbits
up to its highest weight. -/
theorem mem_weightForms_of_isSingular [Simple V] {T : TriangularFrame φ b} {v : V}
    (hv : (T.weightRep V).IsSingular i.1 v) (hv0 : v ≠ 0)
    (z : Lattice hS V →ₗ[SliceRing (kostantSlice hehf)] CartanRing hehf φ) :
    z ∈ weightForms (Lattice hS V) (S.weights (Finset.Iic i)) := by
  obtain ⟨ξ, -, -, -, hξ, -⟩ := S.exists_wall i
  exact mem_weightForms_lattice hF hehf hS (hξ 0) (fun m hm ↦ character_mem_weights hehf F hchar
    (mem_lowerWeights_of_weightSpace_ne_bot hv hv0 hm)) z

end FurtherTheory.GinzburgKazhdan
