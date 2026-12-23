/-
The algebra of a quiver as a braided tensor product of those of two sets of its arrows.
-/
import Canon.Lemmas.FurtherTheory.AGS.CoendCoproduct
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Descent
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian
import Canon.Lemmas.FurtherNotions.QuantumQuiver.StandardGrading
import Canon.Lemmas.FurtherNotions.QuiverTensor.ArrowMap
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixEntries

/-!
# The braided tensor product of the algebras of two sets of arrows

Let the arrows of a quiver be split into smaller and larger ones.  The exchange relations between
the two sets say that the two algebras of quantum differential operators exchange by the braiding,
so the algebra of the quiver is their braided tensor product.

## Main definitions

* `FurtherNotions.QuiverTensor.HasGenerators`: the generators are matrices over an algebra in `Rep_q`.

## Main results

* `FurtherNotions.QuiverTensor.exists_pullHom`: the map of the algebra of some of the arrows.
* `FurtherNotions.QuiverTensor.exists_iso_tensor_pullQuiver`: the braided tensor product.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorProduct QuantumGroup
open QuantumGroup.QuiverFrobenius SourceTargetQuiver

noncomputable section

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra QuantumQuiver

section Factors

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] (A B : C) [MonObj A]
  [MonObj B]

/-- The second factor of a braided tensor product of algebras is a subalgebra. -/
theorem isMonHom_inr : IsMonHom ((λ_ B).inv ≫ η[A] ▷ B : B ⟶ A ⊗ B) := by
  have : IsMonHom η[A] := (default : Mon.trivial C ⟶ Mon.mk A).isMonHom_hom
  infer_instance

/-- The second factor of a braided tensor product of algebras exchanges with the first. -/
theorem exchanges_inr_inl :
    Exchanges ((λ_ B).inv ≫ η[A] ▷ B : B ⟶ A ⊗ B) ((ρ_ A).inv ≫ A ◁ η[B] : A ⟶ A ⊗ B) := by
  have h1 : (((λ_ B).inv ≫ η[A] ▷ B) ⊗ₘ ((ρ_ A).inv ≫ A ◁ η[B])) =
      ((λ_ B).inv ⊗ₘ (ρ_ A).inv) ≫ ((η[A] ⊗ₘ 𝟙 B) ⊗ₘ (𝟙 A ⊗ₘ η[B])) := by
    simp
  have h2 : (η[A] ⊗ₘ 𝟙 A) ≫ μ = (λ_ A).hom := by simp
  have h3 : (𝟙 B ⊗ₘ η[B]) ≫ μ = (ρ_ B).hom := by simp
  rw [Exchanges, FurtherTheory.AGS.inl_inr_mul, tensorObj.mul_def, h1, Category.assoc,
    tensorμ_natural_assoc, tensorHom_comp_tensorHom, h2, h3, tensorμ]
  monoidal

end Factors

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {Q : SourceTargetQuiver.{0, 0}}
  [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {E : Q.I₀ → LocallyFiniteLusztigRep G ℂ q}
  {b : ∀ v, Module.Basis (Fin (d v)) ℂ (E v).obj.V}
  {X : LocallyFiniteLusztigRep G ℂ q} [MonObj X]

/-- The generators are matrices over an algebra in `Rep_q(G)`. -/
def HasGenerators (b : ∀ v, Module.Basis (Fin (d v)) ℂ (E v).obj.V)
    (e : QuantumQuiverAlgebra q Q d ≃ₐ[ℂ] Carrier X)
    (T : ∀ x, E (Q.doubledSource x) ⟶ X ⊗ E (Q.doubledTarget x)) : Prop :=
  ∀ x, HasEntryMatrix (b _) (b _) ((QuantumQuiverAlgebra.gen q Q d x).map e) (T x)

variable {e : QuantumQuiverAlgebra q Q d ≃ₐ[ℂ] Carrier X}
  {T : ∀ x, E (Q.doubledSource x) ⟶ X ⊗ E (Q.doubledTarget x)}
  (U : Q.I₀ → LocallyFiniteLusztigRep G ℂ q) [∀ v, ExactPairing (U v) (E v)]

/-- The entries of the generators generate. -/
theorem HasGenerators.generatesAlgebra (h : HasGenerators b e T) :
    GeneratesAlgebra fun x => matrixEntryMap (U (Q.doubledTarget x)) (T x) := by
  have h1 : (Algebra.adjoin ℂ (Set.range (entry (QuantumQuiverAlgebra.gen q Q d)))).map
      e.toAlgHom = ⊤ := by
    rw [adjoin_range_entry_gen, Algebra.map_top]
    exact AlgHom.range_eq_top _ |>.2 e.surjective
  rw [GeneratesAlgebra, ← top_le_iff, ← h1, AlgHom.map_adjoin]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨_, ⟨⟨x, i, j⟩, rfl⟩, rfl⟩
  exact ⟨x, (h x).exists_entry _ i j⟩

section Pull

variable {J : Type} [LinearOrder J] {f : J → Q.I₁} (hf : StrictMono f)
  {M : LocallyFiniteLusztigRep G ℂ q} [MonObj M]

/-- The matrices at the arrows `f j`. -/
def pullHoms (f : J → Q.I₁) (T : ∀ x, E (Q.doubledSource x) ⟶ M ⊗ E (Q.doubledTarget x)) :
    ∀ x, E ((pullQuiver Q f).doubledSource x) ⟶ M ⊗ E ((pullQuiver Q f).doubledTarget x)
  | .inl j => T (.inl (f j))
  | .inr j => T (.inr (f j))

variable {e : QuantumQuiverAlgebra q Q d ≃ₐ[ℂ] Carrier M}
  {T : ∀ x, E (Q.doubledSource x) ⟶ M ⊗ E (Q.doubledTarget x)} (h : HasGenerators b e T)

omit [LinearOrder J] in
include h in
/-- The matrices at the arrows `f j` are those of the generators there. -/
theorem HasGenerators.pullHoms (f : J → Q.I₁) (x) : HasEntryMatrix (b _) (b _)
    (pullFamily f (fun x => (QuantumQuiverAlgebra.gen q Q d x).map e) x) (pullHoms f T x) := by
  rcases x with j | j
  exacts [h (.inl (f j)), h (.inr (f j))]

variable {e₁ : QuantumQuiverAlgebra q (pullQuiver Q f) d ≃ₐ[ℂ] Carrier X}
  {T₁ : ∀ x, E ((pullQuiver Q f).doubledSource x) ⟶ X ⊗ E ((pullQuiver Q f).doubledTarget x)}
  (h₁ : HasGenerators (Q := pullQuiver Q f) b e₁ T₁)

include h h₁ in
/-- The algebra of some of the arrows maps to that of the quiver, by a morphism of `Rep_q(G)`. -/
theorem exists_pullHom : ∃ φ : X ⟶ M, IsMonHom φ ∧
    (∀ a, lin φ (e₁ a) = e (pullQuiverMap q d hf a)) ∧
    ∀ x, matrixEntryMap (U ((pullQuiver Q f).doubledTarget x)) (T₁ x) ≫ φ =
      matrixEntryMap (U ((pullQuiver Q f).doubledTarget x)) (pullHoms f T x) := by
  let ψ : Carrier X →ₐ[ℂ] Carrier M :=
    (e.toAlgHom.comp (pullQuiverMap q d hf)).comp e₁.symm.toAlgHom
  have hψ : ∀ a, ψ (e₁ a) = e (pullQuiverMap q d hf a) := fun a =>
    congrArg (fun b => e (pullQuiverMap q d hf b)) (e₁.symm_apply_apply a)
  have key : ∀ x v, ψ (lin (matrixEntryMap (U ((pullQuiver Q f).doubledTarget x)) (T₁ x)) v) =
      lin (matrixEntryMap (U ((pullQuiver Q f).doubledTarget x)) (pullHoms f T x)) v := by
    intro x v
    refine (h₁ x).map_entry ψ.toLinearMap ?_ _ v
    refine (congrArg (fun P => HasEntryMatrix _ _ P _) (Matrix.ext fun i j => ?_)).mp
      (h.pullHoms f x)
    refine Eq.trans ?_ (hψ _).symm
    rw [pullQuiverMap_gen]
    rcases x with x | x <;> rfl
  obtain ⟨φ, hφ, hφ'⟩ := (HasGenerators.generatesAlgebra (Q := pullQuiver Q f) U h₁).exists_hom ψ
    fun x => ⟨_, key x⟩
  exact ⟨φ, hφ, fun a => (hφ' _).trans (hψ a), fun x => lin_ext (LinearMap.ext fun v =>
    (hφ' _).trans (key x v))⟩

end Pull

section Two

variable [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)] (hb : IsVertexBraiding b)
  {J K : Type} [LinearOrder J] [LinearOrder K] {f : J → Q.I₁} {g : K → Q.I₁} (hf : StrictMono f)
  (hg : StrictMono g) (hfg : ∀ i j, f i < g j) (hs : ∀ a, (∃ i, f i = a) ∨ ∃ j, g j = a)
  {Y M : LocallyFiniteLusztigRep G ℂ q} [MonObj Y] [MonObj M]
  {e₁ : QuantumQuiverAlgebra q (pullQuiver Q f) d ≃ₐ[ℂ] Carrier X}
  {T₁ : ∀ x, E ((pullQuiver Q f).doubledSource x) ⟶ X ⊗ E ((pullQuiver Q f).doubledTarget x)}
  (h₁ : HasGenerators (Q := pullQuiver Q f) b e₁ T₁)
  {e₂ : QuantumQuiverAlgebra q (pullQuiver Q g) d ≃ₐ[ℂ] Carrier Y}
  {T₂ : ∀ x, E ((pullQuiver Q g).doubledSource x) ⟶ Y ⊗ E ((pullQuiver Q g).doubledTarget x)}
  (h₂ : HasGenerators (Q := pullQuiver Q g) b e₂ T₂)
  {e : QuantumQuiverAlgebra q Q d ≃ₐ[ℂ] Carrier M}
  {T : ∀ x, E (Q.doubledSource x) ⟶ M ⊗ E (Q.doubledTarget x)} (h : HasGenerators b e T)

include hb hfg h₁ h₂ h in
/-- The algebras of larger and of smaller arrows exchange. -/
theorem exchanges_of_lt {φ : X ⟶ M} {ψ : Y ⟶ M} [IsMonHom φ] [IsMonHom ψ]
    (hφ : ∀ x, matrixEntryMap (U ((pullQuiver Q f).doubledTarget x)) (T₁ x) ≫ φ =
      matrixEntryMap (U ((pullQuiver Q f).doubledTarget x)) (pullHoms f T x))
    (hψ : ∀ x, matrixEntryMap (U ((pullQuiver Q g).doubledTarget x)) (T₂ x) ≫ ψ =
      matrixEntryMap (U ((pullQuiver Q g).doubledTarget x)) (pullHoms g T x)) : Exchanges ψ φ := by
  refine (HasGenerators.generatesAlgebra (Q := pullQuiver Q f) U h₁).exchanges
    (HasGenerators.generatesAlgebra (Q := pullQuiver Q g) U h₂) fun x y => ?_
  rw [hφ, hψ]
  refine exchanges_matrixEntryMap _ _ ((hb.isBraidPair_iff (h.pullHoms f x) (h.pullHoms g y)).1 ?_)
  exact isBraidPair_pullFamily (isQuiverFamily_gen.map e.toAlgHom) hfg x y

include hb hf hg hfg hs h₁ h₂ in
/-- The matrices of the smaller and of the larger arrows satisfy the relations of the quiver in the
braided tensor product. -/
theorem exists_hom_tensor {ι : X ⟶ X ⊗ Y} {κ : Y ⟶ X ⊗ Y} [IsMonHom ι] [IsMonHom κ]
    (hικ : Exchanges κ ι) : ∃ ν : QuantumQuiverAlgebra q Q d →ₐ[ℂ] Carrier (X ⊗ Y),
      (∀ a, ν (pullQuiverMap q d hf a) = lin ι (e₁ a)) ∧
        ∀ a, ν (pullQuiverMap q d hg a) = lin κ (e₂ a) := by
  let φ := (carrierMap ι).comp e₁.toAlgHom
  let ψ := (carrierMap κ).comp e₂.toAlgHom
  obtain ⟨P, hP₁, hP₂⟩ := exists_pullFamily hs hf.injective hg.injective
    (fun i j => (hfg i j).ne)
    (fun x => (QuantumQuiverAlgebra.gen q (pullQuiver Q f) d x).map φ)
    (fun x => (QuantumQuiverAlgebra.gen q (pullQuiver Q g) d x).map ψ)
  have hP : IsQuiverFamily q P := by
    refine isQuiverFamily_of_pullFamily hs hf hg hfg ?_ ?_ fun x y => ?_
    · rw [hP₁]
      exact isQuiverFamily_gen.map φ
    · rw [hP₂]
      exact isQuiverFamily_gen.map ψ
    · rw [hP₁, hP₂]
      refine (hb.isBraidPair_iff ((h₁ x).map ι) ((h₂ y).map κ)).2 ?_
      exact successionMap_eq_of_exchanges hικ _ _
  refine ⟨quiverLift P hP, fun a => ?_, fun a => ?_⟩
  · refine DFunLike.congr_fun (f := (quiverLift P hP).comp (pullQuiverMap q d hf)) (g := φ)
      (FurtherTheorems.QuiverCentre.quiverAlgHom_ext fun x i j => ?_) a
    refine Eq.trans ?_ (congrFun (congrFun (congrFun hP₁ x) i) j)
    rw [AlgHom.comp_apply, pullQuiverMap_gen]
    rcases x with x | x
    exacts [quiverLift_gen P hP (.inl (f x)) i j, quiverLift_gen P hP (.inr (f x)) i j]
  · refine DFunLike.congr_fun (f := (quiverLift P hP).comp (pullQuiverMap q d hg)) (g := ψ)
      (FurtherTheorems.QuiverCentre.quiverAlgHom_ext fun x i j => ?_) a
    refine Eq.trans ?_ (congrFun (congrFun (congrFun hP₂ x) i) j)
    rw [AlgHom.comp_apply, pullQuiverMap_gen]
    rcases x with x | x
    exacts [quiverLift_gen P hP (.inl (g x)) i j, quiverLift_gen P hP (.inr (g x)) i j]

include hs in
omit [MonObj X] in
/-- The algebra of a quiver is generated by those of its smaller and of its larger arrows. -/
theorem quiverAlgHom_ext_of_pullQuiverMap {B : Type} [Ring B] [Algebra ℂ B]
    {α β : QuantumQuiverAlgebra q Q d →ₐ[ℂ] B}
    (h₁ : ∀ a, α (pullQuiverMap q d hf a) = β (pullQuiverMap q d hf a))
    (h₂ : ∀ a, α (pullQuiverMap q d hg a) = β (pullQuiverMap q d hg a)) : α = β := by
  refine FurtherTheorems.QuiverCentre.quiverAlgHom_ext fun x i j => ?_
  have e₁ := fun x i j => h₁ (QuantumQuiverAlgebra.gen q (pullQuiver Q f) d x i j)
  have e₂ := fun x i j => h₂ (QuantumQuiverAlgebra.gen q (pullQuiver Q g) d x i j)
  simp only [pullQuiverMap_gen] at e₁ e₂
  rcases x with a | a <;> obtain ⟨l, rfl⟩ | ⟨l, rfl⟩ := hs a
  exacts [e₁ (.inl l) i j, e₂ (.inl l) i j, e₁ (.inr l) i j, e₂ (.inr l) i j]

include U hb hfg hs h₁ h₂ h in
/-- **The algebra of a quiver is the braided tensor product** of those of its smaller and of its
larger arrows. -/
theorem exists_iso_tensor_pullQuiver : ∃ Φ : X ⊗ Y ≅ M, IsMonHom Φ.hom ∧ ∀ a a',
    lin Φ.hom (e₁ a ⊗ₜ[ℂ] e₂ a' : X.obj.V ⊗[ℂ] Y.obj.V) =
      e (pullQuiverMap q d hf a * pullQuiverMap q d hg a') := by
  obtain ⟨φ, hφ, hφe, hφT⟩ := exists_pullHom U hf h h₁
  obtain ⟨ψ, hψ, hψe, hψT⟩ := exists_pullHom U hg h h₂
  have hm := (exchanges_of_lt U hb hfg h₁ h₂ h hφT hψT).isMonHom
  have hι := FurtherTheory.AGS.isMonHom_inl X Y
  have hκ := isMonHom_inr X Y
  obtain ⟨ν, hν₁, hν₂⟩ := exists_hom_tensor hb hf hg hfg hs h₁ h₂ (exchanges_inr_inl X Y)
  let m : X ⊗ Y ⟶ M := (φ ⊗ₘ ψ) ≫ μ
  have hm' : ∀ a a', lin m (e₁ a ⊗ₜ[ℂ] e₂ a' : X.obj.V ⊗[ℂ] Y.obj.V) =
      e (pullQuiverMap q d hf a * pullQuiverMap q d hg a') := fun a a' =>
    (congrArg₂ (fun x y : Carrier M => x * y) (hφe a) (hψe a')).trans (map_mul e _ _).symm
  have hν : ∀ a a', ν (pullQuiverMap q d hf a * pullQuiverMap q d hg a') =
      (e₁ a ⊗ₜ[ℂ] e₂ a' : X.obj.V ⊗[ℂ] Y.obj.V) := fun a a' => by
    rw [map_mul, hν₁, hν₂]
    exact LinearMap.congr_fun (congrArg lin (FurtherTheory.AGS.inl_inr_mul X Y))
      (e₁ a ⊗ₜ[ℂ] e₂ a' : X.obj.V ⊗[ℂ] Y.obj.V)
  have hbij : Function.Bijective m.hom.1 := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun x => ν (e.symm x), fun t => ?_, fun x => ?_⟩
    · let N : Carrier M →ₗ[ℂ] X.obj.V ⊗[ℂ] Y.obj.V := ν.toLinearMap ∘ₗ e.symm.toLinearMap
      have hN : N ∘ₗ (lin m : X.obj.V ⊗[ℂ] Y.obj.V →ₗ[ℂ] Carrier M) = LinearMap.id :=
        TensorProduct.ext' fun x y => by
          obtain ⟨a, rfl⟩ := e₁.surjective x
          obtain ⟨a', rfl⟩ := e₂.surjective y
          refine (congrArg N (hm' a a')).trans ((congrArg ν (e.symm_apply_apply _)).trans (hν a a'))
      exact LinearMap.congr_fun hN t
    · have hM : (carrierMap m).comp ν = e.toAlgHom :=
        quiverAlgHom_ext_of_pullQuiverMap hf hg hs
          (fun a => by
            have h := (congrArg (lin m) (hν a 1)).trans (hm' a 1)
            rwa [map_one, _root_.mul_one] at h)
          fun a => by
            have h := (congrArg (lin m) (hν 1 a)).trans (hm' 1 a)
            rwa [map_one, _root_.one_mul] at h
      exact (DFunLike.congr_fun hM (e.symm x)).trans (e.apply_symm_apply x)
  have := isIso_of_bijective m hbij
  exact ⟨asIso m, hm, hm'⟩

end Two

end FurtherNotions.QuiverTensor
