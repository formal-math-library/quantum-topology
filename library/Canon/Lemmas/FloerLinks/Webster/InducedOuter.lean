/-
Modules induced from outer tensor products.
-/
import Canon.GradedModule.Restriction
import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.Lemmas.FloerLinks.Webster.QuotientGrading
import Canon.Lemmas.GradedModule.InduceFinite
import Canon.Lemmas.GradedModule.OuterProjective
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Modules induced from outer tensor products

Let `φ : A₁ ⊗ A₂ → B` be a map of graded algebras that need not keep the unit, and suppose that
`B (φ 1)` is a summand of a free right module over `A₁ ⊗ A₂`, by elements `u j` and coordinates.
Then `X, Y ↦ B (φ 1) ⊗ (X ⊠ Y)`, restricted along a map `π : A → B`, is exact in each variable.
It lowers degrees by at most the negative degrees of `B`, and on projective modules its values
have the projective dimension of `B` over `A`.

## Main definitions

* `FloerLinks.Webster.standardized`: the module `B (φ 1) ⊗ (X ⊠ Y)` over `A`.

## Main results

* `FloerLinks.Webster.exact_induce`, `FloerLinks.Webster.injective_induce`
* `FloerLinks.Webster.deg_standardized_eq_bot`
* `FloerLinks.Webster.hasProjectiveDimensionLT_standardized`
-/

universe u v

open CategoryTheory GradedModuleCatB MulOpposite

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

section Coordinates

variable {C B : Type u} [Ring C] [Ring B] {σ τ : Type*} [SetLike σ C] [AddSubgroupClass σ C]
  [SetLike τ B] [AddSubgroupClass τ B] {𝒞 : ℤ → σ} [GradedRing 𝒞] {ℬ : ℤ → τ} [GradedRing ℬ]
  (φ : C →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒞 n, φ a ∈ ℬ n)

/-- The coordinates `c` and elements `u` make `B (φ 1)` a summand of a free right module. -/
def IsRightSplit {ι : Type*} (u : ι → B) (c : B →+ ι →₀ C) : Prop :=
  (∀ y a j, c (y * φ a) j = c y j * a) ∧ ∀ y, ((c y).sum fun j a => u j * φ a) = y * φ 1

variable {φ} {ι : Type*} {u : ι → B} {c : B →+ ι →₀ C}

/-- The coordinates of an element of an induced module. -/
theorem exists_induceCoord (h : IsRightSplit φ u c) (M : GradedModuleCatB 𝒞) :
    ∃ F : (B ⊗[ℤ] M) ⧸ induceRel φ M →+ ι →₀ M,
      (∀ b m j, F (induceMk φ M b m) j = c b j • m) ∧
      ∀ x, ((F x).sum fun j m => induceMk φ M (u j) m) = x := by
  classical
  let β : B →+ M →+ ι →₀ M :=
    AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
        (fun m => (c b).mapRange (· • m) (zero_smul C m))
        fun m m' => Finsupp.ext fun j => by simp)
      fun b b' => AddMonoidHom.ext fun m => Finsupp.ext fun j => by simp [add_smul]
  let F₀ : B ⊗[ℤ] M →+ ι →₀ M := TensorProduct.liftAddHom β fun r b m => by
    rw [map_zsmul β r b, map_zsmul (β b) r m, AddMonoidHom.coe_smul, Pi.smul_apply]
  have hzero : ∀ t ∈ induceRel φ M, ∀ b : B, F₀ (b • t) = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨b', a, m, rfl⟩ := ht
      intro b
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', map_sub, sub_eq_zero]
      refine Finsupp.ext fun j => ?_
      show c (b * (b' * φ a)) j • m = c (b * b') j • a • m
      rw [← mul_assoc, h.1, mul_smul]
    | zero => intro b; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro b; rw [smul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => intro b; rw [smul_smul]; exact hx _
  let F : (B ⊗[ℤ] M) ⧸ induceRel φ M →+ ι →₀ M :=
    (((induceRel φ M).restrictScalars ℤ).liftQ F₀.toIntLinearMap fun t ht =>
      LinearMap.mem_ker.2 (by simpa using hzero t ht 1)).toAddMonoidHom.comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ (induceRel φ M)).symm.toAddMonoidHom
  have hF : ∀ b m j, F (induceMk φ M b m) j = c b j • m := fun b m j => rfl
  refine ⟨F, hF, fun x => ?_⟩
  have h0 : ∀ j, induceMk φ M (u j) (0 : M) = 0 := fun j => induceMk_zero_right φ M (u j)
  have hadd : ∀ j m m', induceMk φ M (u j) (m + m') =
      induceMk φ M (u j) m + induceMk φ M (u j) m' := fun j => induceMk_add_right φ M (u j)
  induction x using induce_induction φ M with
  | zero => simp
  | add y z hy hz => rw [map_add, Finsupp.sum_add_index' h0 hadd, hy, hz]
  | mk b m =>
    have key : F (induceMk φ M b m) = (c b).mapRange (· • m) (zero_smul C m) :=
      Finsupp.ext fun j => hF b m j
    rw [key, Finsupp.sum_mapRange_index h0]
    simp only [← induceMk_mul_map]
    rw [show induceMk φ M b m = induceMk φ M (b * φ 1) m by rw [induceMk_mul_map, one_smul],
      ← h.2 b]
    exact (map_sum (AddMonoidHom.mk' (fun z => induceMk φ M z m)
      fun z z' => induceMk_add_left φ M z z' m) _ _).symm

include hφ in
/-- Induction along a map with a right splitting keeps injective maps injective. -/
theorem injective_induce (h : IsRightSplit φ u c) {M M' : GradedModuleCatB 𝒞} (f : M ⟶ M')
    (hf : Function.Injective f.1) : Function.Injective ((induce φ hφ).map f).1 := by
  obtain ⟨F, hF, hsum⟩ := exists_induceCoord h M
  obtain ⟨F', hF', -⟩ := exists_induceCoord h M'
  refine (injective_iff_map_eq_zero ((induce φ hφ).map f).1).2
    fun (x : (B ⊗[ℤ] M) ⧸ induceRel φ M) hx => ?_
  have key : ∀ y : (B ⊗[ℤ] M) ⧸ induceRel φ M, ∀ j,
      F' (induceMap φ f.1 y) j = f.1 (F y j) := fun y j => by
    induction y using induce_induction φ M with
    | zero => simp
    | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
    | mk b m =>
      rw [hF, map_smul]
      exact hF' b (f.1 m) j
  have h0 : F x = 0 := Finsupp.ext fun j => hf (by
    rw [← key x j, show induceMap φ f.1 x = 0 from hx, map_zero, Finsupp.zero_apply,
      Finsupp.zero_apply, map_zero])
  rw [← hsum x, h0, Finsupp.sum_zero_index]
  rfl

include hφ in
/-- Induction along a map with a right splitting is exact. -/
theorem exact_induce (h : IsRightSplit φ u c) {M M' M'' : GradedModuleCatB 𝒞} (f : M ⟶ M')
    (g : M' ⟶ M'') (hfg : Function.Exact f.1 g.1) :
    Function.Exact ((induce φ hφ).map f).1 ((induce φ hφ).map g).1 := by
  obtain ⟨F', hF', hsum'⟩ := exists_induceCoord h M'
  obtain ⟨F'', hF'', -⟩ := exists_induceCoord h M''
  intro (x : (B ⊗[ℤ] M') ⧸ induceRel φ M')
  refine ⟨fun hx => ?_, ?_⟩
  · have key : ∀ y : (B ⊗[ℤ] M') ⧸ induceRel φ M', ∀ j,
        F'' (induceMap φ g.1 y) j = g.1 (F' y j) := fun y j => by
      induction y using induce_induction φ M' with
      | zero => simp
      | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
      | mk b m =>
        rw [hF', map_smul]
        exact hF'' b (g.1 m) j
    have hker : ∀ j, ∃ m, f.1 m = F' x j := fun j => (hfg _).1 (by
      rw [← key x j, show induceMap φ g.1 x = 0 from hx, map_zero, Finsupp.zero_apply])
    choose m hm using hker
    refine ⟨(F' x).sum fun j _ => induceMk φ M (u j) (m j), ?_⟩
    show induceMap φ f.1 ((F' x).sum fun j _ => induceMk φ M (u j) (m j)) = x
    conv_rhs => rw [← hsum' x]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm j]
    rfl
  · rintro ⟨y, rfl⟩
    revert y
    intro (y : (B ⊗[ℤ] M) ⧸ induceRel φ M)
    show induceMap φ g.1 (induceMap φ f.1 y) = 0
    induction y using induce_induction φ M with
    | zero => rw [map_zero, map_zero]
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | mk b m =>
      show induceMk φ M'' b (g.1 (f.1 m)) = 0
      rw [hfg.apply_apply_eq_zero, induceMk_zero_right]

end Coordinates

section Outer

variable {k : Type v} [Field k] {A A₁ A₂ B : Type u} [Ring A] [Ring A₁] [Ring A₂] [Ring B]
  [Algebra k A] [Algebra k A₁] [Algebra k A₂] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {𝒜₁ : ℤ → Submodule k A₁} {𝒜₂ : ℤ → Submodule k A₂}
  {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
  [GradedAlgebra ℬ] (φ : A₁ ⊗[k] A₂ →ₙ+* B)
  (hφ : ∀ n, ∀ a ∈ Submodule.tensorGrading 𝒜₁ 𝒜₂ n, φ a ∈ ℬ n)
  (π : A →ₙ+* B) (hπ : ∀ n, ∀ a ∈ 𝒜 n, π a ∈ ℬ n)

/-- The module `B (φ 1) ⊗ (X ⊠ Y)`, over `A`. -/
def standardized (X : GradedModuleCatB 𝒜₁) (Y : GradedModuleCatB 𝒜₂) : GradedModuleCatB 𝒜 :=
  (restrict π hπ).obj ((induce φ hφ).obj (outer X Y))

variable {X X' X'' : GradedModuleCatB 𝒜₁} {Y Y' Y'' : GradedModuleCatB 𝒜₂}

/-- The map of `B (φ 1) ⊗ (X ⊠ Y)` given by maps of the two factors. -/
def standardizedMap (f : X ⟶ X') (g : Y ⟶ Y') :
    standardized φ hφ π hπ X Y ⟶ standardized φ hφ π hπ X' Y' :=
  (restrict π hπ).map ((induce φ hφ).map (outerMap f g))

variable {ι : Type*} {u : ι → B} {c : B →+ ι →₀ A₁ ⊗[k] A₂}

include hφ hπ in
/-- Induction and restriction of a short exact sequence of outer products. -/
theorem shortExact_restrict_induce (h : IsRightSplit φ u c) (hπ1 : π 1 = 1)
    {M M' M'' : GradedModuleCatB (Submodule.tensorGrading 𝒜₁ 𝒜₂)} (f : M ⟶ M') (g : M' ⟶ M'')
    (hf : Function.Injective f.1) (hfg : Function.Exact f.1 g.1) (hg : Function.Surjective g.1) :
    Function.Injective ((restrict π hπ).map ((induce φ hφ).map f)).1 ∧
      Function.Exact ((restrict π hπ).map ((induce φ hφ).map f)).1
        ((restrict π hπ).map ((induce φ hφ).map g)).1 ∧
      Function.Surjective ((restrict π hπ).map ((induce φ hφ).map g)).1 := by
  have hmem : ∀ (N : GradedModuleCatB ℬ) (x : N), x ∈ restrictCarrier π N := fun N x => by
    show π 1 • x = x
    rw [hπ1, one_smul]
  have hsurj : ∀ y, ∃ x, ((induce φ hφ).map g).1 x = y := by
    intro (y : (B ⊗[ℤ] M'') ⧸ induceRel φ M'')
    induction y using induce_induction φ M'' with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)⟩
    | mk b m =>
      obtain ⟨m, rfl⟩ := hg m
      exact ⟨induceMk φ M' b m, rfl⟩
  refine ⟨fun x y hxy => Subtype.ext (injective_induce hφ h f hf (congrArg Subtype.val hxy)),
    fun x => ⟨fun hx => ?_, ?_⟩, fun y => ?_⟩
  · obtain ⟨y, hy⟩ := (exact_induce hφ h f g hfg x.1).1 (congrArg Subtype.val hx)
    exact ⟨⟨y, hmem _ y⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext ((exact_induce hφ h f g hfg _).2 ⟨y.1, rfl⟩)
  · obtain ⟨x, hx⟩ := hsurj y.1
    exact ⟨⟨x, hmem _ x⟩, Subtype.ext hx⟩

/-- The construction is exact in the first factor. -/
theorem shortExact_standardized_left (h : IsRightSplit φ u c) (hπ1 : π 1 = 1) (f : X ⟶ X')
    (g : X' ⟶ X'') (hf : Function.Injective f.1) (hfg : Function.Exact f.1 g.1)
    (hg : Function.Surjective g.1) (Y : GradedModuleCatB 𝒜₂) :
    Function.Injective (standardizedMap φ hφ π hπ f (𝟙 Y)).1 ∧
      Function.Exact (standardizedMap φ hφ π hπ f (𝟙 Y)).1
        (standardizedMap φ hφ π hπ g (𝟙 Y)).1 ∧
      Function.Surjective (standardizedMap φ hφ π hπ g (𝟙 Y)).1 :=
  shortExact_restrict_induce φ hφ π hπ h hπ1 (outerMap f (𝟙 Y)) (outerMap g (𝟙 Y))
    (Module.Flat.rTensor_preserves_injective_linearMap (M := Base Y) (Base.map f) hf)
    (rTensor_exact (Base Y) (f := Base.map f) (g := Base.map g) hfg hg)
    (LinearMap.rTensor_surjective (Base Y) (g := Base.map g) hg)

/-- The construction is exact in the second factor. -/
theorem shortExact_standardized_right (h : IsRightSplit φ u c) (hπ1 : π 1 = 1)
    (X : GradedModuleCatB 𝒜₁) (f : Y ⟶ Y')
    (g : Y' ⟶ Y'') (hf : Function.Injective f.1) (hfg : Function.Exact f.1 g.1)
    (hg : Function.Surjective g.1) :
    Function.Injective (standardizedMap φ hφ π hπ (𝟙 X) f).1 ∧
      Function.Exact (standardizedMap φ hφ π hπ (𝟙 X) f).1
        (standardizedMap φ hφ π hπ (𝟙 X) g).1 ∧
      Function.Surjective (standardizedMap φ hφ π hπ (𝟙 X) g).1 :=
  shortExact_restrict_induce φ hφ π hπ h hπ1 (outerMap (𝟙 X) f) (outerMap (𝟙 X) g)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Base X) (Base.map f) hf)
    (lTensor_exact (Base X) (f := Base.map f) (g := Base.map g) hfg hg)
    (LinearMap.lTensor_surjective (Base X) (g := Base.map g) hg)

/-- The construction lowers degrees by at most the negative degrees of `B`. -/
theorem deg_standardized_eq_bot {b m₁ m₂ : ℤ} (hb : ∀ i, i < -b → ℬ i = ⊥)
    (hX : ∀ j ≤ m₁, X.deg j = ⊥) (hY : ∀ j ≤ m₂, Y.deg j = ⊥) {n : ℤ} (hn : n ≤ m₁ + m₂ - b) :
    (standardized φ hφ π hπ X Y).deg n = ⊥ := by
  have hout : ∀ j, j ≤ m₁ + m₂ + 1 → ∀ t ∈ (outer X Y).deg j, t = 0 := fun j hj t ht =>
    outer_deg_induction (motive := fun t => t = 0) rfl (fun p q x y hpq hx hy => by
      rcases le_or_gt p m₁ with hp | hp
      · rw [hX p hp, AddSubgroup.mem_bot] at hx
        rw [hx, map_zero, AddMonoidHom.zero_apply]
      · rw [hY q (by omega), AddSubgroup.mem_bot] at hy
        rw [hy, map_zero]) (fun s t hs ht => by rw [hs, ht, add_zero]) ht
  have hind : ∀ y ∈ GradedModule.quotientTensorDeg ℬ (induceRel φ (outer X Y)) (outer X Y).deg n,
      y = 0 := fun y hy => by
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, j, r, t, hr, ht, hij, rfl⟩ := hy
      show induceMk φ (outer X Y) r t = 0
      rcases lt_or_ge i (-b) with hi | hi
      · rw [hb i hi, Submodule.mem_bot] at hr
        rw [hr, induceMk_eq_smul, zero_smul]
      · rw [hout j (by omega) t ht, induceMk_zero_right]
    | zero => rfl
    | add y z _ _ hy hz => rw [hy, hz, add_zero]
    | neg y _ hy => rw [hy, neg_zero]
  exact (AddSubgroup.eq_bot_iff_forall _).2 fun y hy => Subtype.ext (hind y.1 hy)

/-- The construction keeps finite dimension. -/
theorem isFiniteDimensional_standardized [Module.Finite k B]
    (hφk : ∀ (r : k) (a : A₁ ⊗[k] A₂), φ (r • a) = r • φ a)
    (hπk : ∀ (r : k) (a : A), π (r • a) = r • π a)
    [Module.Finite k (Base X)] [Module.Finite k (Base Y)] :
    isFiniteDimensional k 𝒜 (standardized φ hφ π hπ X Y) := by
  refine isFiniteDimensional_restrict π hπ hπk _ (isFiniteDimensional_induce φ hφ hφk _ ?_)
  let N := RestrictScalars k (A₁ ⊗[k] A₂) (outer X Y)
  let f : Base X ⊗[k] Base Y →ₗ[k] N :=
    { toFun := fun t => t
      map_add' := fun _ _ => rfl
      map_smul' := fun r t => by
        refine Eq.symm ?_
        show TensorProduct.outerAction k A₁ A₂ (Base X) (Base Y)
          (algebraMap k (A₁ ⊗[k] A₂) r) t = r • t
        rw [AlgHom.commutes]
        rfl }
  exact Module.Finite.of_surjective f fun t => ⟨t, rfl⟩

end Outer

section Projective

variable {k : Type v} [Field k] {A A₁ A₂ : Type u} [Ring A] [Ring A₁] [Ring A₂]
  [Algebra k A] [Algebra k A₁] [Algebra k A₂]
  {𝒜 : ℤ → Submodule k A} {𝒜₁ : ℤ → Submodule k A₁} {𝒜₂ : ℤ → Submodule k A₂}
  [GradedAlgebra 𝒜] [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂] {J : Ideal A} [J.IsTwoSided]
  [GradedAlgebra (quotientGrading 𝒜 J)] (φ : A₁ ⊗[k] A₂ →ₙ+* A ⧸ J)
  (hφ : ∀ n, ∀ a ∈ Submodule.tensorGrading 𝒜₁ 𝒜₂ n, φ a ∈ quotientGrading 𝒜 J n)

/-- The projection to the quotient, as a map that keeps the degrees. -/
abbrev quotientProjection : A →ₙ+* A ⧸ J := (Ideal.Quotient.mk J).toNonUnitalRingHom

/-- On projective factors the construction has at most the projective dimension of the
quotient. -/
theorem hasProjectiveDimensionLT_standardized {X : GradedModuleCatB 𝒜₁}
    {Y : GradedModuleCatB 𝒜₂} (hX : isFGProjective 𝒜₁ X) (hY : isFGProjective 𝒜₂ Y) {n : ℕ}
    (hJ : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ J)) n) :
    HasProjectiveDimensionLT (ModuleCat.of A
      (standardized φ hφ quotientProjection (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) X Y)) n := by
  let Z := (induce φ hφ).obj (outer X Y)
  have : Module.Projective (A ⧸ J) Z := (isFGProjective_induce φ hφ (isFGProjective_outer hX hY)).2
  let _ : Module A Z := Module.compHom Z (Ideal.Quotient.mk J)
  have : IsScalarTower A (A ⧸ J) Z := ⟨fun a b z => by
    show (Ideal.Quotient.mk J a * b) • z = Ideal.Quotient.mk J a • b • z
    rw [mul_smul]⟩
  exact hasProjectiveDimensionLT_of_retract
    (N := Z) ({ toFun := fun x => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      standardized φ hφ quotientProjection (fun _ _ ha => mk_mem_quotientGrading 𝒜 J ha) X Y →ₗ[A] Z)
    { toFun := fun z => ⟨z, show (1 : A ⧸ J) • z = z from one_smul _ z⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ => rfl) n (hasProjectiveDimensionLT_of_projective_quotient J n hJ Z)

end Projective

end FloerLinks.Webster

end
