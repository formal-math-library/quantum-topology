/-
Classical limits of the representations, as data.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.FockRosly.ListTensor
import Canon.LinearAlgebraicGroup.Representation

/-!
# The data of classical limits

The reductions modulo `ħ` of the weight representations with their actions of the group, and what
the reduction of the graph algebra needs of them.

* `FockRoslyModel.ClassicalData`: the data.
* `ClassicalData.lift`: a lift of the action of an element of the group.
* `ClassicalData.exists_word`: on finitely many vectors the action of an element of the group is
  that of a polynomial in the generators of the quantum group, modulo `ħ`.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct

namespace FockRoslyModel

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- The generators of the quantum group: the Cartan subalgebra, the `E i` and the `F i`. -/
abbrev Letter (𝔥 ι : Type) : Type := 𝔥 ⊕ (ι ⊕ ι)

/-- The action of a generator. -/
def genOp (W : HadicWeightRep Λ B α) : Letter 𝔥 ι → Module.End ℂ⟦X⟧ W.M
  | .inl x => W.H x
  | .inr (.inl i) => W.E i
  | .inr (.inr i) => W.F i

/-- The action of a polynomial in the generators. -/
def wordOp (W : HadicWeightRep Λ B α) :
    FreeAlgebra ℂ⟦X⟧ (Letter 𝔥 ι) →ₐ[ℂ⟦X⟧] Module.End ℂ⟦X⟧ W.M :=
  FreeAlgebra.lift ℂ⟦X⟧ (genOp W)

/-- Morphisms commute with polynomials in the generators. -/
theorem hom_wordOp {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') (p : FreeAlgebra ℂ⟦X⟧ (Letter 𝔥 ι)) :
    f.hom ∘ₗ wordOp W p = wordOp W' p ∘ₗ f.hom := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
  | grade1 a =>
    rcases a with x | i | i <;> simp only [wordOp, FreeAlgebra.lift_ι_apply, genOp]
    · exact f.comm_H x
    · exact f.comm_E i
    · exact f.comm_F i
  | mul p q hp hq =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hp, LinearMap.comp_assoc, hq, LinearMap.comp_assoc]
  | add p q hp hq => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]

variable [BraidedCategory (HadicWeightRep Λ B α)]
  {n : Type} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))

variable (Λ B α) in
/-- The reductions modulo `ħ` of the representations, with their actions of `G`. -/
structure ClassicalData where
  /-- The reduction of a representation. -/
  V : HadicWeightRep Λ B α → Type
  /-- It is an abelian group. -/
  acg : ∀ W, AddCommGroup (V W)
  /-- It is a complex vector space. -/
  mod : ∀ W, Module ℂ (V W)
  /-- The action of the group on it. -/
  R : ∀ W, Representation ℂ G (V W)
  /-- The reduction map. -/
  π : ∀ W, W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V W
  π_surjective : ∀ W, Function.Surjective (π W)
  π_eq_zero : ∀ W (v : W.M), π W v = 0 ↔ ∃ w : W.M, v = (X : ℂ⟦X⟧) • w
  rational : ∀ W, LinearAlgebraicGroup.IsRational G (R W)
  hom_equivariant : ∀ {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') (g : G) (v v' : W.M),
    R W g (π W v) = π W v' → R W' g (π W' (f.hom v)) = π W' (f.hom v')
  tensor_equivariant : ∀ (W W' : HadicWeightRep Λ B α) (g : G) (v v' : W.M) (w w' : W'.M),
    R W g (π W v) = π W v' → R W' g (π W' w) = π W' w' →
      R (W ⊗ W') g (π (W ⊗ W') (v ⊗ₜ[ℂ⟦X⟧] w)) = π (W ⊗ W') (v' ⊗ₜ[ℂ⟦X⟧] w')
  unit_equivariant : ∀ (g : G) (v : (𝟙_ (HadicWeightRep Λ B α)).M),
    R _ g (π (𝟙_ (HadicWeightRep Λ B α)) v) = π (𝟙_ (HadicWeightRep Λ B α)) v
  braiding_flat : ∀ (W W' : HadicWeightRep Λ B α) (v : W.M) (w : W'.M),
    ∃ z : W'.M ⊗[ℂ⟦X⟧] W.M,
      (β_ W W').hom.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (w ⊗ₜ[ℂ⟦X⟧] v + (X : ℂ⟦X⟧) • z : W'.M ⊗[ℂ⟦X⟧] W.M)
  invariant : ∀ (W : HadicWeightRep Λ B α) (U : Submodule ℂ (V W)),
    (∀ a v, π W v ∈ U → π W (genOp W a v) ∈ U) → ∀ g, ∀ u ∈ U, R W g u ∈ U
  exists_projection : ∀ (W : HadicWeightRep Λ B α) (U : Submodule ℂ (V W)),
    (∀ g, ∀ u ∈ U, R W g u ∈ U) →
      ∃ f : W ⟶ W, (∀ v, π W (f.hom v) ∈ U) ∧ ∀ v, π W v ∈ U → π W (f.hom v) = π W v
  exists_sum : ∀ W W' : HadicWeightRep Λ B α,
    ∃ (W'' : HadicWeightRep Λ B α) (i : W ⟶ W'') (p : W'' ⟶ W) (i' : W' ⟶ W'') (p' : W'' ⟶ W'),
      (∀ v, π W (p.hom (i.hom v)) = π W v) ∧ (∀ v, π W' (p'.hom (i'.hom v)) = π W' v) ∧
        (∀ v, π W (p.hom (i'.hom v)) = 0) ∧ ∀ v, π W' (p'.hom (i.hom v)) = 0

namespace ClassicalData

variable {G} (D : ClassicalData Λ B α G)

instance (W : HadicWeightRep Λ B α) : AddCommGroup (D.V W) := D.acg W

instance (W : HadicWeightRep Λ B α) : Module ℂ (D.V W) := D.mod W

/-- Vectors with the same reduction differ by a multiple of `X`. -/
theorem exists_of_π_eq {W : HadicWeightRep Λ B α} {a b : W.M} (h : D.π W a = D.π W b) :
    ∃ w, a = b + (X : ℂ⟦X⟧) • w := by
  obtain ⟨w, hw⟩ := (D.π_eq_zero W (a - b)).1 (by rw [map_sub, h, sub_self])
  exact ⟨w, by rw [← hw, add_sub_cancel]⟩

theorem π_smul_X (W : HadicWeightRep Λ B α) (w : W.M) : D.π W ((X : ℂ⟦X⟧) • w) = 0 :=
  (D.π_eq_zero W _).2 ⟨w, rfl⟩

/-- Forms agree modulo `X` on vectors with the same reduction. -/
theorem dual_congr {W : HadicWeightRep Λ B α} (φ : Module.Dual ℂ⟦X⟧ W.M) {a b : W.M}
    (h : D.π W a = D.π W b) : constantCoeff (φ a) = constantCoeff (φ b) := by
  obtain ⟨w, rfl⟩ := D.exists_of_π_eq h
  simp

/-- Linear maps respect equality of reductions. -/
theorem map_congr {W W' : HadicWeightRep Λ B α} (f : W.M →ₗ[ℂ⟦X⟧] W'.M) {a b : W.M}
    (h : D.π W a = D.π W b) : D.π W' (f a) = D.π W' (f b) := by
  obtain ⟨w, rfl⟩ := D.exists_of_π_eq h
  rw [map_add, map_smul, map_add, D.π_smul_X, add_zero]

/-- The reduction of a form. -/
def formRed (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) : Module.Dual ℂ (D.V W) where
  toFun u := constantCoeff (φ (Function.surjInv (D.π_surjective W) u))
  map_add' a b := by
    rw [← map_add, ← map_add φ]
    refine D.dual_congr φ ?_
    rw [map_add, Function.surjInv_eq (D.π_surjective W), Function.surjInv_eq (D.π_surjective W),
      Function.surjInv_eq (D.π_surjective W)]
  map_smul' c a := by
    rw [D.dual_congr φ (a := Function.surjInv (D.π_surjective W) (c • a))
      (b := (C c : ℂ⟦X⟧) • Function.surjInv (D.π_surjective W) a)
      (by rw [map_smulₛₗ, constantCoeff_C, Function.surjInv_eq (D.π_surjective W),
        Function.surjInv_eq (D.π_surjective W)]), map_smul]
    simp

/-- The reduction of a form at the reduction of a vector. -/
theorem formRed_π (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) :
    D.formRed W φ (D.π W v) = constantCoeff (φ v) :=
  D.dual_congr φ (Function.surjInv_eq (D.π_surjective W) _)

/-- A lift of the action of an element of the group. -/
def lift (g : G) (W : HadicWeightRep Λ B α) : Module.End ℂ⟦X⟧ W.M :=
  (Module.Free.chooseBasis ℂ⟦X⟧ W.M).constr ℂ⟦X⟧ fun i =>
    Function.surjInv (D.π_surjective W) (D.R W g (D.π W (Module.Free.chooseBasis ℂ⟦X⟧ W.M i)))

/-- Semilinear maps to a reduction agree if they agree on a basis. -/
theorem ext_on_basis {W : HadicWeightRep Λ B α} {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℂ⟦X⟧ W.M) (F G' : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] D.V W)
    (h : ∀ i, F (b i) = G' (b i)) (v : W.M) : F v = G' v := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smulₛₗ, h]

/-- The lift reduces to the action. -/
theorem π_lift (g : G) (W : HadicWeightRep Λ B α) (v : W.M) :
    D.π W (D.lift g W v) = D.R W g (D.π W v) :=
  D.ext_on_basis (Module.Free.chooseBasis ℂ⟦X⟧ W.M) ((D.π W).comp (D.lift g W))
    ((D.R W g).comp (D.π W)) (fun i => by
      simp only [LinearMap.comp_apply, lift, Module.Basis.constr_basis]
      exact Function.surjInv_eq (D.π_surjective W) _) v

/-- The lift commutes with morphisms modulo `X`. -/
theorem π_hom_lift {W W' : HadicWeightRep Λ B α} (f : W ⟶ W') (g : G) (v : W.M) :
    D.π W' (f.hom (D.lift g W v)) = D.π W' (D.lift g W' (f.hom v)) := by
  rw [D.π_lift g W', D.hom_equivariant f g v (D.lift g W v) (D.π_lift g W v).symm]

/-- The lift respects tensor products modulo `X`. -/
theorem π_lift_tmul (g : G) (W W' : HadicWeightRep Λ B α) (v : W.M) (w : W'.M) :
    D.π (W ⊗ W') (D.lift g (W ⊗ W') (v ⊗ₜ[ℂ⟦X⟧] w)) =
      D.π (W ⊗ W') (D.lift g W v ⊗ₜ[ℂ⟦X⟧] D.lift g W' w) := by
  refine (D.π_lift g (W ⊗ W') _).trans ?_
  exact D.tensor_equivariant W W' g v _ w _ (D.π_lift g W v).symm (D.π_lift g W' w).symm

/-- Finitely many vectors are reductions of images of one vector. -/
theorem exists_family : ∀ L : List (Σ W : HadicWeightRep Λ B α, W.M),
    ∃ (W : HadicWeightRep Λ B α) (u : W.M),
      ∀ x ∈ L, ∃ q : W ⟶ x.1, D.π x.1 (q.hom u) = D.π x.1 x.2
  | [] => ⟨𝟙_ _, 0, fun _ h => absurd h (List.not_mem_nil)⟩
  | ⟨W₀, v⟩ :: L => by
    obtain ⟨W, u, h⟩ := exists_family L
    obtain ⟨W', i, p, i', p', h1, h2, h3, h4⟩ := D.exists_sum W₀ W
    refine ⟨W', i.hom v + i'.hom u, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨p, ?_⟩
      rw [map_add, map_add, h1, h3, add_zero]
    · obtain ⟨q, hq⟩ := h x hx
      refine ⟨p' ≫ q, ?_⟩
      have hu : D.π W (p'.hom (i.hom v + i'.hom u)) = D.π W u := by
        rw [map_add, map_add, h4, h2, zero_add]
      exact (D.map_congr q.hom hu).trans hq

/-- The reductions of the images of one vector under the polynomials in the generators. -/
def orbit (W : HadicWeightRep Λ B α) (u : W.M) : Submodule ℂ (D.V W) where
  carrier := {x | ∃ p, D.π W (wordOp W p u) = x}
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by rw [map_add, LinearMap.add_apply, map_add]⟩
  zero_mem' := ⟨0, by rw [map_zero, LinearMap.zero_apply, map_zero]⟩
  smul_mem' c := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(C c : ℂ⟦X⟧) • p, by
      rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, constantCoeff_C]⟩

/-- The orbit is stable under the generators. -/
theorem orbit_stable (W : HadicWeightRep Λ B α) (u : W.M) (a : Letter 𝔥 ι) (v : W.M)
    (hv : D.π W v ∈ D.orbit W u) : D.π W (genOp W a v) ∈ D.orbit W u := by
  obtain ⟨p, hp⟩ := hv
  refine ⟨FreeAlgebra.ι ℂ⟦X⟧ a * p, ?_⟩
  rw [map_mul, Module.End.mul_apply, wordOp, FreeAlgebra.lift_ι_apply]
  exact D.map_congr (genOp W a) hp

theorem π_mem_orbit (W : HadicWeightRep Λ B α) (u : W.M) : D.π W u ∈ D.orbit W u :=
  ⟨1, by rw [map_one, Module.End.one_apply]⟩

/-- On finitely many representations the action of an element of the group is that of a
polynomial in the generators, modulo `X`. -/
theorem exists_word (g : G) (L : List (HadicWeightRep Λ B α)) :
    ∃ p, ∀ W ∈ L, ∀ v, D.π W (wordOp W p v) = D.R W g (D.π W v) := by
  obtain ⟨W₁, u, hu⟩ := D.exists_family <| L.flatMap fun W =>
    (Finset.univ : Finset (Module.Free.ChooseBasisIndex ℂ⟦X⟧ W.M)).toList.map
      fun i => ⟨W, Module.Free.chooseBasis ℂ⟦X⟧ W.M i⟩
  obtain ⟨p, hp⟩ := D.invariant W₁ (D.orbit W₁ u) (D.orbit_stable W₁ u) g _ (D.π_mem_orbit W₁ u)
  refine ⟨p, fun W hW v => ?_⟩
  refine D.ext_on_basis (Module.Free.chooseBasis ℂ⟦X⟧ W.M) ((D.π W).comp (wordOp W p))
    ((D.R W g).comp (D.π W)) (fun i => ?_) v
  obtain ⟨q, hq⟩ := hu ⟨W, Module.Free.chooseBasis ℂ⟦X⟧ W.M i⟩
    (List.mem_flatMap.2 ⟨W, hW, List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩⟩)
  simp only [LinearMap.comp_apply]
  rw [← D.map_congr (wordOp W p) hq, ← hq, D.hom_equivariant q g u _ hp.symm]
  exact congrArg (D.π W) (LinearMap.congr_fun (hom_wordOp q p) u).symm

end ClassicalData

end FockRoslyModel
