/-
The adjoint action on a completed tensor power of a topological Hopf algebra, on generators.
-/
import Canon.Lemmas.Hadic.TensorCommute
import Canon.Other.Proofs.Lemmas.HopfAlgebra.ConvolutionPrimitive
import Canon.Published3.Hopf.AdInvariantTensor

/-!
# The adjoint action on completed tensor powers

The adjoint action of a topological Hopf algebra on its completed tensor powers is a convolution of
actions on the single factors.  So it is an action, and its value at a skew-primitive element is a
sum over the factors.

## Main results

* `Published3.Links.CompletedAdjoint.exists_algHom_listConv`: the convolution is an action.
* `Published3.Links.CompletedAdjoint.adjointPower_left`: the value at `y` with
  `Δ y = y ⊗ 1 + g ⊗ y`.
* `Published3.Links.CompletedAdjoint.adjointPower_right`: the value at `y` with
  `Δ y = y ⊗ g + 1 ⊗ y`.
* `Published3.Links.CompletedAdjoint.isAdInvariant_iff`: invariance on generators.
-/

open PowerSeries
open scoped TensorProduct

namespace Published3.Links.CompletedAdjoint

open TopologicalHopf

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

section Convolution

variable {E : Type*} [Ring E] [Algebra k⟦X⟧ E] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) E]

/-- The value of a convolution at an element with coproduct `a ⊗ b`. -/
theorem convolution_tmul (f g : A →ₗ[k⟦X⟧] E) {x a b : A} (hx : Δ x = Hadic.tmul k a b) :
    convolution k Δ f g x = f a * g b := by
  rw [convolution, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx]
  exact Hadic.completionLinearLift_toCompletion k _ _

/-- The value of a convolution at an element with coproduct `a ⊗ b + c ⊗ d`. -/
theorem convolution_add (f g : A →ₗ[k⟦X⟧] E) {x a b c d : A}
    (hx : Δ x = Hadic.tmul k a b + Hadic.tmul k c d) :
    convolution k Δ f g x = f a * g b + f c * g d := by
  rw [convolution, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx, map_add]
  exact congrArg₂ _ (Hadic.completionLinearLift_toCompletion k _ _)
    (Hadic.completionLinearLift_toCompletion k _ _)

/-- The convolution of algebra maps with commuting values is the algebra map they give. -/
theorem convolution_algHom (f g : A →ₐ[k⟦X⟧] E) (h : ∀ a b, Commute (f a) (g b)) :
    convolution k Δ f.toLinearMap g.toLinearMap =
      ((Hadic.completedTensorLift k f g h).comp Δ).toLinearMap := by
  have : Hadic.completionLinearLift k (LinearMap.mul' k⟦X⟧ E ∘ₗ
      TensorProduct.map f.toLinearMap g.toLinearMap) =
        (Hadic.completedTensorLift k f g h).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun a b =>
      (Hadic.completionLinearLift_toCompletion k _ _).trans
        (Hadic.completedTensorLift_tmul k f g h a b).symm
  rw [convolution, this]
  rfl

/-- The convolution of a list of maps. -/
noncomputable def listConv (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (ε : A →ₐ[k⟦X⟧] k⟦X⟧)
    (L : List (A →ₗ[k⟦X⟧] E)) : A →ₗ[k⟦X⟧] E :=
  L.foldr (convolution k Δ) (Algebra.linearMap k⟦X⟧ E ∘ₗ ε.toLinearMap)

/-- The convolution of one more map. -/
theorem listConv_cons (f : A →ₗ[k⟦X⟧] E) (L : List (A →ₗ[k⟦X⟧] E)) :
    listConv Δ ε (f :: L) = convolution k Δ f (listConv Δ ε L) := rfl

/-- The convolution of pairwise commuting algebra maps is an algebra map, and what commutes with
all of them commutes with it. -/
theorem exists_listConv_eq : ∀ {m : ℕ} (f : Fin m → A →ₐ[k⟦X⟧] E),
    (∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) →
      ∃ φ : A →ₐ[k⟦X⟧] E, listConv Δ ε (List.ofFn fun i => (f i).toLinearMap) = φ.toLinearMap ∧
        ∀ e, (∀ i a, Commute (f i a) e) → ∀ a, Commute (φ a) e
  | 0, _, _ => ⟨(Algebra.ofId k⟦X⟧ E).comp ε, rfl, fun e _ a => Algebra.commutes (ε a) e⟩
  | m + 1, f, hf => by
    obtain ⟨φ, hφ, hc⟩ := exists_listConv_eq (fun i => f i.succ) fun i j hij =>
      hf _ _ ((Fin.succ_injective _).ne hij)
    have h0 : ∀ a b, Commute (f 0 a) (φ b) := fun a b =>
      (hc _ (fun i c => hf _ _ i.succ_ne_zero c a) b).symm
    refine ⟨(Hadic.completedTensorLift k (f 0) φ h0).comp Δ, ?_, fun e he a =>
      Hadic.commute_completedTensorLift k (f 0) φ h0 e (he 0) (hc e fun i => he i.succ) (Δ a)⟩
    rw [List.ofFn_succ, listConv_cons, hφ, convolution_algHom _ _ h0]

/-- The value at a group-like element is the product of the values. -/
theorem listConv_groupLike {g : A} (hg : Δ g = Hadic.tmul k g g) (hε : ε g = 1) :
    ∀ L : List (A →ₗ[k⟦X⟧] E), listConv Δ ε L g = (L.map (· g)).prod
  | [] => by simp [listConv, hε]
  | f :: L => by
    rw [listConv_cons, convolution_tmul _ _ hg, listConv_groupLike hg hε L, List.map_cons,
      List.prod_cons]

/-- The value at an element `y` with `Δ y = y ⊗ 1 + g ⊗ y`. -/
theorem listConv_left {y g : A} (hy : Δ y = Hadic.tmul k y 1 + Hadic.tmul k g y) (hε : ε y = 0) :
    ∀ {m : ℕ} (f : Fin m → A →ₗ[k⟦X⟧] E), (∀ i, f i 1 = 1) →
      listConv Δ ε (List.ofFn f) y =
        ∑ j : Fin m, (((List.ofFn f).take j).map (· g)).prod * f j y
  | 0, _, _ => by simp [listConv, hε]
  | m + 1, f, hf => by
    have h1 : listConv Δ ε (List.ofFn fun i => f i.succ) 1 = 1 := by
      rw [listConv_groupLike (by rw [map_one, Hadic.tmul_one_one]) (map_one ε)]
      exact List.prod_eq_one fun x hx => by
        obtain ⟨-, ⟨i, rfl⟩, rfl⟩ := by simpa using hx
        exact hf _
    rw [List.ofFn_succ, listConv_cons, convolution_add _ _ hy, h1, mul_one,
      listConv_left hy hε _ fun i => hf i.succ, Fin.sum_univ_succ, Finset.mul_sum]
    simp [mul_assoc]

/-- The value at an element `y` with `Δ y = y ⊗ g + 1 ⊗ y`. -/
theorem listConv_right {y g : A} (hy : Δ y = Hadic.tmul k y g + Hadic.tmul k 1 y) (hε : ε y = 0)
    (hg : Δ g = Hadic.tmul k g g) (hεg : ε g = 1) :
    ∀ {m : ℕ} (f : Fin m → A →ₗ[k⟦X⟧] E), (∀ i, f i 1 = 1) →
      listConv Δ ε (List.ofFn f) y =
        ∑ j : Fin m, f j y * (((List.ofFn f).drop (j + 1)).map (· g)).prod
  | 0, _, _ => by simp [listConv, hε]
  | m + 1, f, hf => by
    rw [List.ofFn_succ, listConv_cons, convolution_add _ _ hy, hf, one_mul,
      listConv_groupLike hg hεg, listConv_right hy hε hg hεg _ fun i => hf i.succ,
      Fin.sum_univ_succ]
    simp

end Convolution

section Action

variable {n : ℕ} {P : Type*} [Ring P] [Algebra k⟦X⟧ P]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Module.End k⟦X⟧ P)] (l : Fin n → A →ₐ[k⟦X⟧] P)

/-- The adjoint action through a map of algebras. -/
noncomputable def act (Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A) (S : A →ₗ[k⟦X⟧] A)
    (f : A →ₐ[k⟦X⟧] P) : A →ₗ[k⟦X⟧] Module.End k⟦X⟧ P :=
  convolution k Δ (E := Module.End k⟦X⟧ P) (LinearMap.mul k⟦X⟧ P ∘ₗ f.toLinearMap)
    ((LinearMap.mul k⟦X⟧ P).flip ∘ₗ f.toLinearMap ∘ₗ S)

/-- The multiplication from the right by the antipodes. -/
noncomputable def mulAntipode (hS1 : S 1 = 1) (hS : ∀ x y, S (x * y) = S y * S x)
    (f : A →ₐ[k⟦X⟧] P) : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ P :=
  AlgHom.ofLinearMap ((LinearMap.mul k⟦X⟧ P).flip ∘ₗ f.toLinearMap ∘ₗ S)
    (LinearMap.ext fun z => by simp [hS1])
    fun x y => LinearMap.ext fun z => by simp [hS, mul_assoc]

/-- The actions through maps of algebras with commuting values give an action. -/
theorem exists_algHom_listConv (hS1 : S 1 = 1) (hS : ∀ x y, S (x * y) = S y * S x)
    (hl : ∀ i j, i ≠ j → ∀ a b, Commute (l i a) (l j b)) : ∃ φ : A →ₐ[k⟦X⟧] Module.End k⟦X⟧ P,
      listConv Δ ε (List.ofFn fun i => act Δ S (l i)) = φ.toLinearMap := by
  let L : Fin n → A →ₐ[k⟦X⟧] Module.End k⟦X⟧ P := fun i => (Algebra.lmul k⟦X⟧ P).comp (l i)
  let R : Fin n → A →ₐ[k⟦X⟧] Module.End k⟦X⟧ P := fun i => mulAntipode hS1 hS (l i)
  have hLR : ∀ i j a b, Commute (L i a) (R j b) := fun i j a b =>
    LinearMap.ext fun z => (mul_assoc (l i a) z (l j (S b))).symm
  have hL : ∀ i j, i ≠ j → ∀ a b, Commute (L i a) (L j b) := fun i j hij a b =>
    (hl i j hij a b).map (Algebra.lmul k⟦X⟧ P)
  have hR : ∀ i j, i ≠ j → ∀ a b, Commute (R i a) (R j b) := fun i j hij a b =>
    LinearMap.ext fun z => by
      change z * l j (S b) * l i (S a) = z * l i (S a) * l j (S b)
      rw [mul_assoc, mul_assoc, (hl i j hij _ _).eq]
  let φ : Fin n → A →ₐ[k⟦X⟧] Module.End k⟦X⟧ P := fun i =>
    (Hadic.completedTensorLift k (L i) (R i) (hLR i i)).comp Δ
  have hφ : ∀ i e, (∀ a, Commute (L i a) e) → (∀ a, Commute (R i a) e) → ∀ a, Commute (φ i a) e :=
    fun i e h1 h2 a => Hadic.commute_completedTensorLift k _ _ (hLR i i) e h1 h2 (Δ a)
  obtain ⟨ψ, hψ, -⟩ := exists_listConv_eq (Δ := Δ) (ε := ε) φ fun i j hij a b =>
    hφ i _ (fun c => (hφ j _ (fun d => hL j i hij.symm d c) (fun d => (hLR i j c d).symm) b).symm)
      (fun c => (hφ j _ (fun d => hLR j i d c) (fun d => hR j i hij.symm d c) b).symm) a
  exact ⟨ψ, Eq.trans (congrArg (fun f => listConv Δ ε (List.ofFn f)) (funext fun i =>
    convolution_algHom _ _ (hLR i i))) hψ⟩

/-- The action through one map at an element with coproduct `a ⊗ b`. -/
theorem act_tmul (f : A →ₐ[k⟦X⟧] P) {x a b : A} (hx : Δ x = Hadic.tmul k a b) (z : P) :
    act Δ S f x z = f a * z * f (S b) := by
  rw [act, convolution_tmul _ _ hx, mul_assoc]
  rfl

/-- The action through one map at an element with coproduct `a ⊗ b + c ⊗ d`. -/
theorem act_add (f : A →ₐ[k⟦X⟧] P) {x a b c d : A}
    (hx : Δ x = Hadic.tmul k a b + Hadic.tmul k c d) (z : P) :
    act Δ S f x z = f a * z * f (S b) + f c * z * f (S d) := by
  rw [act, convolution_add _ _ hx, mul_assoc, mul_assoc]
  rfl

/-- The action of a group-like element through some of the maps is a conjugation. -/
theorem prod_act_groupLike {g : A} (hg : Δ g = Hadic.tmul k g g)
    (hl : ∀ i j, Commute (l i (S g)) (l j (S g))) : ∀ (L : List (Fin n)) (z : P),
      ((L.map fun i => act Δ S (l i)).map (· g)).prod z =
        (L.map fun i => l i g).prod * z * (L.map fun i => l i (S g)).prod
  | [], z => by simp
  | i :: L, z => by
    have hc : Commute (l i (S g)) (L.map fun i => l i (S g)).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact hl i j
    rw [List.map_cons, List.map_cons, List.prod_cons, Module.End.mul_apply,
      prod_act_groupLike hg hl L z, act_tmul _ hg, List.map_cons, List.map_cons, List.prod_cons,
      List.prod_cons, hc.eq]
    simp only [mul_assoc]

/-- The action of `1` through one map. -/
theorem act_one (hS1 : S 1 = 1) (f : A →ₐ[k⟦X⟧] P) : act Δ S f 1 = 1 :=
  LinearMap.ext fun z => by
    rw [act_tmul f (by rw [map_one, Hadic.tmul_one_one]), hS1]
    simp

/-- The action of an element `y` with `Δ y = y ⊗ 1 + g ⊗ y`: it acts in one factor, and `g` acts in
those before it. -/
theorem listConv_act_left (hS1 : S 1 = 1) {y g : A}
    (hy : Δ y = Hadic.tmul k y 1 + Hadic.tmul k g y) (hε : ε y = 0) (hg : Δ g = Hadic.tmul k g g)
    (hl : ∀ i j, Commute (l i (S g)) (l j (S g))) (z : P) :
    listConv Δ ε (List.ofFn fun i => act Δ S (l i)) y z =
      ∑ j, (((List.finRange n).filter (· < j)).map fun i => l i g).prod *
        (l j y * z + l j g * z * l j (S y)) *
        (((List.finRange n).filter (· < j)).map fun i => l i (S g)).prod := by
  rw [listConv_left hy hε _ fun i => act_one hS1 (l i), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.ofFn_eq_map, ← List.map_take, ← Canon.filter_lt_finRange, Module.End.mul_apply,
    prod_act_groupLike l hg hl, act_add _ hy, hS1, map_one, mul_one]

/-- The action of an element `y` with `Δ y = y ⊗ g + 1 ⊗ y`: it acts in one factor, and `g` acts in
those after it. -/
theorem listConv_act_right (hS1 : S 1 = 1) {y g : A}
    (hy : Δ y = Hadic.tmul k y g + Hadic.tmul k 1 y) (hε : ε y = 0) (hg : Δ g = Hadic.tmul k g g)
    (hεg : ε g = 1) (hl : ∀ i j, Commute (l i (S g)) (l j (S g)))
    (hl' : ∀ i j, i ≠ j → ∀ a b, Commute (l i a) (l j b)) (z : P) :
    listConv Δ ε (List.ofFn fun i => act Δ S (l i)) y z =
      ∑ j, (((List.finRange n).filter (j < ·)).map fun i => l i g).prod *
        (l j y * z * l j (S g) + z * l j (S y)) *
        (((List.finRange n).filter (j < ·)).map fun i => l i (S g)).prod := by
  rw [listConv_right hy hε hg hεg _ fun i => act_one hS1 (l i), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ∀ u v : A, Commute (l j u)
      (((List.finRange n).filter (j < ·)).map fun i => l i v).prod := fun u v =>
    Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hl' j i (ne_of_lt (by simpa using (List.mem_filter.1 hi).2)) u v
  rw [List.ofFn_eq_map, ← List.map_drop, ← Canon.filter_gt_finRange, Module.End.mul_apply,
    prod_act_groupLike l hg hl, act_add _ hy, map_one, one_mul]
  simp only [mul_add, add_mul, mul_assoc, ← (hc _ _).eq]
  simp only [← mul_assoc, (hc _ _).eq]

/-- If the generators of the algebra send an element to zero, the algebra acts on it by the
counit. -/
theorem listConv_act_apply (hS1 : S 1 = 1) (hS : ∀ x y, S (x * y) = S y * S x)
    (hl : ∀ i j, i ≠ j → ∀ a b, Commute (l i a) (l j b)) {G : Set A} (hε : ∀ g ∈ G, ε g = 0)
    (hG : ∀ ψ : A →ₗ[k⟦X⟧] P, ψ 1 = 0 → (∀ g ∈ G, ∀ x, ψ x = 0 → ψ (g * x) = 0) → ψ = 0) {z : P}
    (hz : ∀ g ∈ G, listConv Δ ε (List.ofFn fun i => act Δ S (l i)) g z = 0) (x : A) :
    listConv Δ ε (List.ofFn fun i => act Δ S (l i)) x z = ε x • z := by
  obtain ⟨φ, hφ⟩ := exists_algHom_listConv (Δ := Δ) (ε := ε) l hS1 hS hl
  rw [hφ] at hz ⊢
  have h0 := hG (LinearMap.applyₗ z ∘ₗ φ.toLinearMap - ε.toLinearMap.smulRight z)
    (by simp) fun g hg x hx => by
      have hx' : φ x z = ε x • z := sub_eq_zero.1 hx
      have hg' : φ g z = 0 := hz g hg
      simp [hx', hg', hε g hg]
  exact sub_eq_zero.1 (LinearMap.congr_fun h0 x)

end Action

section Power

variable {n : ℕ}

/-- Elements in different factors of a completed tensor power commute. -/
theorem commute_leg (i j : Fin n) (hij : i ≠ j) (a b : A) : Commute (leg k i a) (leg k j b) :=
  (Commute.tprod (Pi.mulSingle_commute (f := fun _ : Fin n => A) hij a b)).map
    (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A))

/-- The adjoint action is the convolution of the actions on the factors. -/
theorem adjointPower_eq (x : A) (z : Hadic.completedPower k A n) :
    adjointPower k Δ ε S n x z =
      listConv (E := Module.End k⟦X⟧ (Hadic.completedPower k A n)) Δ ε
        (List.ofFn fun i => act (P := Hadic.completedPower k A n) Δ S (leg k i)) x z := rfl

/-- **Invariance can be checked on generators.** -/
theorem isAdInvariant_iff (hS1 : S 1 = 1) (hS : ∀ x y, S (x * y) = S y * S x) {G : Set A}
    (hε : ∀ g ∈ G, ε g = 0) {z : Hadic.completedPower k A n}
    (hG : ∀ ψ : A →ₗ[k⟦X⟧] Hadic.completedPower k A n, ψ 1 = 0 →
      (∀ g ∈ G, ∀ x, ψ x = 0 → ψ (g * x) = 0) → ψ = 0) :
    IsAdInvariant k Δ ε S z ↔ ∀ g ∈ G, adjointPower k Δ ε S n g z = 0 :=
  ⟨fun h g hg => by rw [h, hε g hg, zero_smul], fun h x =>
    (adjointPower_eq x z).trans (listConv_act_apply (P := Hadic.completedPower k A n) (leg k) hS1
      hS commute_leg hε hG (fun g hg => (adjointPower_eq g z).symm.trans (h g hg)) x)⟩

/-- The adjoint action of an element `y` with `Δ y = y ⊗ 1 + g ⊗ y`: it acts in one factor, and `g`
acts in those before it. -/
theorem adjointPower_left (hS1 : S 1 = 1) {y g : A}
    (hy : Δ y = Hadic.tmul k y 1 + Hadic.tmul k g y) (hε : ε y = 0) (hg : Δ g = Hadic.tmul k g g)
    (z : Hadic.completedPower k A n) : adjointPower k Δ ε S n y z =
      ∑ j, (((List.finRange n).filter (· < j)).map fun i => leg k i g).prod *
        (leg k j y * z + leg k j g * z * leg k j (S y)) *
        (((List.finRange n).filter (· < j)).map fun i => leg k i (S g)).prod :=
  (adjointPower_eq y z).trans (listConv_act_left (P := Hadic.completedPower k A n) (leg k) hS1 hy hε
    hg (fun i j => (eq_or_ne i j).elim (fun h => h ▸ Commute.refl _) fun h => commute_leg i j h _ _)
    z)

/-- The adjoint action of an element `y` with `Δ y = y ⊗ g + 1 ⊗ y`: it acts in one factor, and `g`
acts in those after it. -/
theorem adjointPower_right (hS1 : S 1 = 1) {y g : A}
    (hy : Δ y = Hadic.tmul k y g + Hadic.tmul k 1 y) (hε : ε y = 0) (hg : Δ g = Hadic.tmul k g g)
    (hεg : ε g = 1) (z : Hadic.completedPower k A n) : adjointPower k Δ ε S n y z =
      ∑ j, (((List.finRange n).filter (j < ·)).map fun i => leg k i g).prod *
        (leg k j y * z * leg k j (S g) + z * leg k j (S y)) *
        (((List.finRange n).filter (j < ·)).map fun i => leg k i (S g)).prod :=
  (adjointPower_eq y z).trans (listConv_act_right (P := Hadic.completedPower k A n) (leg k) hS1 hy
    hε hg hεg (fun i j => (eq_or_ne i j).elim (fun h => h ▸ Commute.refl _) fun h =>
      commute_leg i j h _ _) commute_leg z)

end Power

end Published3.Links.CompletedAdjoint
