/-
Dual families of vectors on four legs.
-/
import Canon.Lemmas.Semisimple.Completeness
import Canon.Lemmas.TensorCat.Shadow.Perfect
import Mathlib.LinearAlgebra.Trace

/-!
# Dual families on four legs

A vector on four legs is cut between the second and the third by the simple objects.  So the
vectors that two dual families on three legs give, joined along a leg that runs through the simple
objects and weighted by their dimensions, are a dual family on the four legs.

## Main definitions

* `FurtherTheory.TetrahedralSymbol.bendFirst`, `FurtherTheory.TetrahedralSymbol.closeFirst`.

## Main results

* `FurtherTheory.TetrahedralSymbol.isDualPair_mergeEdge`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork
  CategoryTheory.Semisimple

universe w v u

namespace FurtherTheory.TetrahedralSymbol

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The first leg of a vector bent down by a cap. -/
def bendFirst {M M' W : C} (c : M ⊗ M' ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ M' ⊗ W) : M ⟶ W :=
  𝟙 M ⊗≫ M ◁ g ⊗≫ c ▷ W ⊗≫ 𝟙 W

/-- The first two legs of a vector closed by caps from the left. -/
def closeFirst {D D' E E' M : C} (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C)
    (g : 𝟙_ C ⟶ E' ⊗ (D' ⊗ M)) : D ⊗ E ⟶ M :=
  𝟙 _ ⊗≫ (D ⊗ E) ◁ g ⊗≫ nestCap cD cE ▷ M ⊗≫ 𝟙 M

theorem mergeEdge_eq_comp {A B M M' P Q : C} (c : M ⊗ M' ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A ⊗ (B ⊗ M))
    (g : 𝟙_ C ⟶ M' ⊗ (P ⊗ Q)) : mergeEdge c f g = f ≫ A ◁ B ◁ bendFirst c g := by
  simp only [mergeEdge, bendFirst, tensorHom_def]
  monoidal

/-- Two vectors joined on the other side of four caps are closed one after the other. -/
theorem pairVectors_quadCap_mergeEdge {A A' B B' D D' E E' M M' : C} (cA : A ⊗ A' ⟶ 𝟙_ C)
    (cB : B ⊗ B' ⟶ 𝟙_ C) (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C) (cM : M ⊗ M' ⟶ 𝟙_ C)
    (x : 𝟙_ C ⟶ A ⊗ (B ⊗ (D ⊗ E))) (g : 𝟙_ C ⟶ E' ⊗ (D' ⊗ M)) (h : 𝟙_ C ⟶ M' ⊗ (B' ⊗ A')) :
    pairVectors (quadCap cA cB cD cE) x (mergeEdge cM g h) =
      pairVectors (tripleCap cA cB cM) (x ≫ A ◁ B ◁ closeFirst cD cE g) h := by
  calc
    _ = x ⊗≫ A ◁ B ◁ ((D ⊗ E) ◁ g) ⊗≫ A ◁ B ◁ (((D ⊗ E) ⊗ (E' ⊗ D')) ◁ bendFirst cM h ≫
          nestCap cD cE ▷ (B' ⊗ A')) ⊗≫ A ◁ cB ▷ A' ⊗≫ cA := by
      rw [mergeEdge_eq_comp]
      simp only [pairVectors, quadCap, nestCap, tensorHom_def]
      monoidal
    _ = x ⊗≫ A ◁ B ◁ closeFirst cD cE g ⊗≫ A ◁ B ◁ bendFirst cM h ⊗≫ A ◁ cB ▷ A' ⊗≫ cA := by
      rw [whisker_exchange]
      simp only [closeFirst]
      monoidal
    _ = _ := by
      simp only [pairVectors, tripleCap, nestCap, bendFirst, tensorHom_def]
      monoidal

/-- A vector on three legs against another closes the last two of its legs first. -/
theorem pairVectors_tripleCap_eq {D D' E E' M M' : C} (cM : M' ⊗ M ⟶ 𝟙_ C)
    (cD : D ⊗ D' ⟶ 𝟙_ C) (cE : E ⊗ E' ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ M' ⊗ (D ⊗ E))
    (g : 𝟙_ C ⟶ E' ⊗ (D' ⊗ M)) :
    pairVectors (tripleCap cM cD cE) f g = f ≫ M' ◁ closeFirst cD cE g ≫ cM := by
  simp only [pairVectors, tripleCap, nestCap, closeFirst, tensorHom_def]
  monoidal

section Zigzag

variable {M M' W : C} (p : ExactPairing M' M)

/-- A leg bent up and down again. -/
theorem bendFirst_coevaluation_comp (f : M ⟶ W) :
    bendFirst p.evaluation' (p.coevaluation' ≫ M' ◁ f) = f := by
  calc
    _ = 𝟙 M ⊗≫ M ◁ p.coevaluation' ⊗≫ ((M ⊗ M') ◁ f ≫ p.evaluation' ▷ W) ⊗≫ 𝟙 W := by
      simp only [bendFirst]
      monoidal
    _ = 𝟙 M ⊗≫ (M ◁ p.coevaluation' ≫ (α_ M M' M).inv ≫ p.evaluation' ▷ M) ⊗≫ f := by
      rw [whisker_exchange]
      monoidal
    _ = f := by
      rw [p.coevaluation_evaluation']
      monoidal

/-- A leg bent down and up again. -/
theorem coevaluation_comp_bendFirst (g : 𝟙_ C ⟶ M' ⊗ W) :
    p.coevaluation' ≫ M' ◁ bendFirst p.evaluation' g = g := by
  calc
    _ = 𝟙 _ ⊗≫ (p.coevaluation' ▷ 𝟙_ C ≫ (M' ⊗ M) ◁ g) ⊗≫ M' ◁ p.evaluation' ▷ W ⊗≫
          𝟙 (M' ⊗ W) := by
      simp only [bendFirst]
      monoidal
    _ = g ⊗≫ (p.coevaluation' ▷ M' ≫ (α_ M' M M').hom ≫ M' ◁ p.evaluation') ▷ W ⊗≫
          𝟙 (M' ⊗ W) := by
      rw [← whisker_exchange]
      monoidal
    _ = g := by
      rw [p.evaluation_coevaluation']
      monoidal

end Zigzag

section Pairings

variable {k X Y ι : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [Fintype ι] {p : X →ₗ[k] Y →ₗ[k] k} {b : ι → X} {b' : ι → Y}

/-- Families that expand the vectors on one side of a pairing expand those on the other. -/
theorem isDualPair_of_left (hp : Function.Injective p.flip) (h : ∀ x, ∑ i, p x (b' i) • b i = x) :
    IsDualPair p b b' := by
  refine ⟨h, fun y => hp (LinearMap.ext fun x => ?_)⟩
  conv_rhs => rw [LinearMap.flip_apply, ← h x]
  simp only [LinearMap.flip_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The pairings of the members of two dual families add up to the dimension. -/
theorem sum_apply_eq_finrank [Module.Finite k X] (h : IsDualPair p b b') :
    ∑ i, p (b i) (b' i) = Module.finrank k X := by
  have e : ∑ i, (p.flip (b' i)).smulRight (b i) = LinearMap.id := LinearMap.ext fun x => by
    simpa using h.1 x
  rw [← LinearMap.trace_id k X, ← e, map_sum]
  simp

/-- Dual families inserted into a linear form. -/
theorem sum_mul_apply (h : IsDualPair p b b') {L : X → k} (hL : IsLinearMap k L) (a : k) (x : X) :
    ∑ i, a * p x (b' i) * L (b i) = a * L x := by
  have e := map_sum (hL.mk' L) (fun i => p x (b' i) • b i) Finset.univ
  rw [h.1 x] at e
  simp only [IsLinearMap.mk'_apply, hL.map_smul, smul_eq_mul] at e
  rw [e, Finset.mul_sum]
  simp only [mul_assoc]

/-- Dual families spread over more indices. -/
theorem isDualPair_extend (h : IsDualPair p b b') {κ : Type*} [Fintype κ] {f : ι → κ}
    (hf : Function.Injective f) :
    IsDualPair p (Function.extend f b 0) (Function.extend f b' 0) := by
  constructor
  · intro x
    refine (Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun i => ?_).symm.trans (h.1 x)
    · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
      simp
    · rw [hf.extend_apply, hf.extend_apply]
  · intro y
    refine (Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun i => ?_).symm.trans (h.2 y)
    · rw [Function.extend_apply' _ _ _ (by simpa using hi)]
      simp
    · rw [hf.extend_apply, hf.extend_apply]

end Pairings

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- An endomorphism of a sum of members of a family that fixes all morphisms from them is the
identity. -/
theorem eq_id_of_comp_eq {I : Type*} {X : I → C} {Z : C} (D : Decomposition X Z) {φ : Z ⟶ Z}
    (h : ∀ i (f : X i ⟶ Z), f ≫ φ = f) : φ = 𝟙 Z := by
  rw [← D.total_comp φ, ← D.total]
  exact Finset.sum_congr rfl fun j _ => by rw [h]

/-- Bending a leg is linear. -/
theorem bendFirst_sum_smul {M M' W : C} (c : M ⊗ M' ⟶ 𝟙_ C) {κ : Type*} [Fintype κ] (a : κ → k)
    (g : κ → (𝟙_ C ⟶ M' ⊗ W)) :
    bendFirst c (∑ q, a q • g q) = ∑ q, a q • bendFirst c (g q) := by
  simp [bendFirst, monoidalComp, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp]

variable [IsFusion k C] {I : Type*} [Fintype I] {M M' : I → C}
  (p : ∀ i, ExactPairing (M' i) (M i)) {cM : ∀ i, M' i ⊗ M i ⟶ 𝟙_ C} {d : I → k}
  (hd : ∀ i, (p i).coevaluation' ≫ cM i = d i • 𝟙 (𝟙_ C)) (o : HomOrthogonal M)
  (hs : ∀ i (f : M i ⟶ M i), ∃ a : k, f = a • 𝟙 (M i))
  {D D' E E' : C} {cD : D ⊗ D' ⟶ 𝟙_ C} {cE : E ⊗ E' ⟶ 𝟙_ C}
  (hdec : Nonempty (Decomposition M (D ⊗ E))) {κ : I → Type*} [∀ i, Fintype (κ i)]
  {v : ∀ i, κ i → (𝟙_ C ⟶ M' i ⊗ (D ⊗ E))} {v' : ∀ i, κ i → (𝟙_ C ⟶ E' ⊗ (D' ⊗ M i))}
  (hv : ∀ i, IsDualPair (pairForm k (tripleCap (cM i) cD cE)) (v i) (v' i))

include hd o hs hdec hv

/-- **The cut of two strings**: the identity of two objects runs through the simple ones. -/
theorem sum_closeFirst_comp_bendFirst :
    ∑ i, ∑ q, d i • closeFirst cD cE (v' i q) ≫ bendFirst (p i).evaluation' (v i q) =
      𝟙 (D ⊗ E) := by
  obtain ⟨δ⟩ := hdec
  refine eq_id_of_comp_eq δ fun i f => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  rotate_left
  · intro j _ hj
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [Linear.comp_smul, ← Category.assoc, o.eq_zero hj.symm (f ≫ closeFirst cD cE (v' j q)),
      Limits.zero_comp, smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h
  choose a ha using fun q => hs i (f ≫ closeFirst cD cE (v' i q))
  have hu := id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C))
  have e : ∀ q, pairForm k (tripleCap (cM i) cD cE) ((p i).coevaluation' ≫ M' i ◁ f) (v' i q) =
      a q * d i := fun q => by
    rw [pairForm_apply, pairVectors_tripleCap_eq, Category.assoc, ← whiskerLeft_comp_assoc, ha,
      MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, whiskerLeft_id,
      Category.id_comp, hd, smul_smul, endScalar_smul_id k hu]
  have h := congrArg (bendFirst (p i).evaluation') ((hv i).1 ((p i).coevaluation' ≫ M' i ◁ f))
  rw [bendFirst_sum_smul, bendFirst_coevaluation_comp] at h
  conv_rhs => rw [← h]
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [e, Linear.comp_smul, ← Category.assoc, ha, Linear.smul_comp, Category.id_comp, smul_smul,
    mul_comm]

/-- **Dual families on four legs.** -/
theorem isDualPair_mergeEdge {A A' B B' : C} {cA : A ⊗ A' ⟶ 𝟙_ C} {cB : B ⊗ B' ⟶ 𝟙_ C}
    (hA : IsExactCap cA) (hB : IsExactCap cB) (hD : IsExactCap cD) (hE : IsExactCap cE)
    {μ : I → Type*} [∀ i, Fintype (μ i)]
    {u : ∀ i, μ i → (𝟙_ C ⟶ A ⊗ (B ⊗ M i))} {u' : ∀ i, μ i → (𝟙_ C ⟶ M' i ⊗ (B' ⊗ A'))}
    (hu : ∀ i, IsDualPair (pairForm k (tripleCap cA cB (p i).evaluation')) (u i) (u' i)) :
    IsDualPair (pairForm k (quadCap cA cB cD cE))
      (fun t : Σ i, μ i × κ i =>
        d t.1 • mergeEdge (p t.1).evaluation' (u t.1 t.2.1) (v t.1 t.2.2))
      fun t => mergeEdge (p t.1).evaluation' (v' t.1 t.2.2) (u' t.1 t.2.1) := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  refine isDualPair_of_left ?_ fun x => ?_
  · have := LinearMap.IsPerfPair.of_bijective _
      ((hA.quadCap hB hD hE).bijective_pairForm k)
    exact this.bijective_right.1
  have h : ∀ i q, ∑ m, pairForm k (quadCap cA cB cD cE) x
      (mergeEdge (p i).evaluation' (v' i q) (u' i m)) •
        d i • mergeEdge (p i).evaluation' (u i m) (v i q) =
      x ≫ A ◁ B ◁ (d i • closeFirst cD cE (v' i q) ≫ bendFirst (p i).evaluation' (v i q)) := by
    intro i q
    have e := congrArg (fun y => d i • y ≫ A ◁ B ◁ bendFirst (p i).evaluation' (v i q))
      ((hu i).1 (x ≫ A ◁ B ◁ closeFirst cD cE (v' i q)))
    simp only [pairForm_apply, pairVectors_quadCap_mergeEdge] at e ⊢
    simp only [mergeEdge_eq_comp]
    refine Eq.trans ?_ (e.trans ?_)
    · simp only [Preadditive.sum_comp, Finset.smul_sum, Linear.smul_comp]
      exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    · simp only [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, whiskerLeft_comp,
        Category.assoc]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type_right, h]
  simp only [← Preadditive.comp_sum, ← whiskerLeft_sum,
    sum_closeFirst_comp_bendFirst p hd o hs hdec hv]
  simp

end Linear

end FurtherTheory.TetrahedralSymbol

end
