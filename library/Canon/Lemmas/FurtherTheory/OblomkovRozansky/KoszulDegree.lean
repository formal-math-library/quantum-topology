import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationRow

/-!
# The degree in a push-forward

A push-forward from the zeros of an equation has one exterior generator more than the factorization.
A vector has degree less than `k` in these generators if all products of `k` contractions kill it.
The total operator of the push-forward raises the degree by the multiplication with the equation
only.

## Main definitions

* `FurtherTheory.degreeLT`: the vectors of degree less than `k`.
* `FurtherTheory.raiseField`: the multiplication with functions.

## Main results

* `FurtherTheory.degreeLT_succ_le`: the vectors of degree zero generate the others.
* `FurtherTheory.Equation.curvature_mem_valuedIn`: the error of an extended operator raises the
  degree by one at most.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

section Degree

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The vectors of degree less than `k`: all products of `k` contractions kill them. -/
def degreeLT (γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ V) : ℕ → Submodule ℂ V
  | 0 => ⊥
  | k + 1 => ⨅ y, (degreeLT γ k).comap (γ (0, y))

variable {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ V} {σ : Module.End ℂ V}

theorem mem_degreeLT_zero {v : V} : v ∈ degreeLT γ 0 ↔ v = 0 :=
  Submodule.mem_bot ℂ

theorem mem_degreeLT_succ {k : ℕ} {v : V} :
    v ∈ degreeLT γ (k + 1) ↔ ∀ y, γ (0, y) v ∈ degreeLT γ k := by
  simp [degreeLT]

theorem degreeLT_mono : Monotone (degreeLT γ) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k with
  | zero => exact bot_le
  | succ k ih => exact fun v hv => mem_degreeLT_succ.2 fun y => ih (mem_degreeLT_succ.1 hv y)

theorem sign_mem_degreeLT (h : ∀ u v, σ (γ u v) = -γ u (σ v)) {k : ℕ} {v : V}
    (hv : v ∈ degreeLT γ k) : σ v ∈ degreeLT γ k := by
  induction k generalizing v with
  | zero => exact mem_degreeLT_zero.2 (by rw [mem_degreeLT_zero.1 hv, map_zero])
  | succ k ih =>
    refine mem_degreeLT_succ.2 fun y => ?_
    rw [← neg_neg (γ (0, y) (σ v)), ← h]
    exact neg_mem (ih (mem_degreeLT_succ.1 hv y))

/-- A multiplication raises the degree by one. -/
theorem mul_mem_degreeLT [Fintype ι] (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
    (x : ι → ℂ) {k : ℕ} {v : V} (hv : v ∈ degreeLT γ k) : γ (x, 0) v ∈ degreeLT γ (k + 1) := by
  induction k generalizing v with
  | zero =>
    rw [mem_degreeLT_zero.1 hv, map_zero]
    exact zero_mem _
  | succ k ih =>
    refine mem_degreeLT_succ.2 fun y => ?_
    rw [pair_anticomm hγ]
    exact sub_mem (Submodule.smul_mem _ _ hv) (ih (mem_degreeLT_succ.1 hv y))

theorem mem_degreeLT_optionPair (hσ : ∀ v, σ (σ v) = v) (h : ∀ u v, σ (γ u v) = -γ u (σ v)) {k : ℕ}
    {v : V × V} : v ∈ degreeLT (optionPair γ σ) (k + 1) ↔
      v.1 ∈ degreeLT γ k ∧ v.2 ∈ degreeLT γ (k + 1) := by
  have e : ∀ y v, optionPair γ σ (0, y) v =
      (γ (0, y ∘ some) v.1, γ (0, y ∘ some) v.2 + y none • σ v.1) := fun y v =>
    (optionPair_apply γ σ _ _).trans (Prod.ext (by simp) rfl)
  induction k generalizing v with
  | zero =>
    simp only [mem_degreeLT_succ, mem_degreeLT_zero, e]
    refine ⟨fun H => ?_, fun H y => ?_⟩
    · have h₁ : v.1 = 0 := by
        have h0 : γ (0, fun _ => 0) = 0 := map_zero γ
        rw [← hσ v.1]
        simpa [Function.comp_def, h0] using congrArg σ (congrArg Prod.snd (H fun k => k.elim 1 0))
      exact ⟨h₁, fun y => by
        simpa [h₁, Function.comp_def] using congrArg Prod.snd (H fun k => k.elim 0 y)⟩
    · simp [H.1, H.2]
  | succ k ih =>
    rw [mem_degreeLT_succ]
    simp only [ih, e]
    refine ⟨fun H => ⟨mem_degreeLT_succ.2 fun y => ?_, mem_degreeLT_succ.2 fun y => ?_⟩,
      fun H y => ⟨mem_degreeLT_succ.1 H.1 _, add_mem (mem_degreeLT_succ.1 H.2 _)
        (Submodule.smul_mem _ _ (sign_mem_degreeLT h H.1))⟩⟩
    · exact (H fun k => k.elim 0 y).1
    · simpa [Function.comp_def] using (H fun k => k.elim 0 y).2

section Generation

variable [Fintype ι] (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
include hγ

open Classical in
/-- The operator that multiplies by the degree is `k` on the vectors of degree at most `k`, up to
vectors of lower degree. -/
theorem sum_mul_contract_sub_mem {k : ℕ} {v : V} (hv : v ∈ degreeLT γ (k + 1)) :
    (∑ i, γ (Pi.single i 1, 0) (γ (0, Pi.single i 1) v)) - (k : ℂ) • v ∈ degreeLT γ k := by
  induction k generalizing v with
  | zero =>
    rw [Finset.sum_eq_zero fun i _ => by
      rw [mem_degreeLT_zero.1 (mem_degreeLT_succ.1 hv _), map_zero]]
    simp
  | succ k ih =>
    refine mem_degreeLT_succ.2 fun y => ?_
    convert ih (mem_degreeLT_succ.1 hv y) using 1
    have e : ∀ i, γ (0, y) (γ (Pi.single i 1, 0) (γ (0, Pi.single i 1) v)) =
        y i • γ (0, Pi.single i 1) v + γ (Pi.single i 1, 0) (γ (0, Pi.single i 1) (γ (0, y) v)) :=
      fun i => by
        rw [single_anticomm hγ, killed_anticomm hγ, map_neg, sub_neg_eq_add]
    have e' : ∑ i, y i • γ (0, Pi.single i 1) v = γ (0, y) v := by
      have h : ((0 : ι → ℂ), y) = ∑ i, y i • ((0 : ι → ℂ), Pi.single i (1 : ℂ)) :=
        Prod.ext (by simp [Prod.fst_sum]) (by simpa [Prod.snd_sum] using pi_eq_sum_univ' y)
      conv_rhs => rw [h, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]
    rw [map_sub, map_sum, Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, e', map_smul]
    push_cast
    module

/-- The vectors of degree zero generate those of degree at most `k` by `k` multiplications. -/
theorem degreeLT_succ_le {U : ℕ → Submodule ℂ V} (h0 : degreeLT γ 1 ≤ U 0) (hU : Monotone U)
    (h : ∀ k x, ∀ v ∈ U k, γ (x, 0) v ∈ U (k + 1)) (k : ℕ) : degreeLT γ (k + 1) ≤ U k := by
  classical
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro v hv
    have h₁ : (∑ i, γ (Pi.single i 1, 0) (γ (0, Pi.single i 1) v)) ∈ U (k + 1) :=
      Submodule.sum_mem _ fun i _ => h k _ _ (ih (mem_degreeLT_succ.1 hv _))
    have h₂ := hU k.le_succ (ih (sum_mul_contract_sub_mem hγ hv))
    have h₃ := Submodule.smul_mem _ ((k + 1 : ℕ) : ℂ)⁻¹ (sub_mem h₁ h₂)
    rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero),
      one_smul] at h₃

end Generation

end Degree

section Values

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

theorem actC_mem_valuedIn {f : S.Field W W'}
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W') {U : Submodule ℂ W}
    {U' : Submodule ℂ W'} (hσ : ∀ w ∈ U, σ w ∈ U) (hσ' : ∀ w ∈ U', σ' w ∈ U')
    (h : ∀ T z, ∀ w ∈ U, f T z w ∈ U') {m : S.cochains W} (hm : m ∈ valuedIn U) :
    actC σ σ' f hf m ∈ valuedIn U' := fun T z => by
  have key : ∀ (j : ℕ) (L : W →ₗ[ℂ] W'), (∀ w ∈ U, L w ∈ U') → ∀ w ∈ U,
      (conjParity σ σ' ^ j) L w ∈ U' := by
    intro j
    induction j with
    | zero => exact fun L hL => hL
    | succ j ih =>
      intro L hL w hw
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (fun w hw => hσ' _ (hL _ (hσ w hw))) w hw
  exact Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (key _ _ (h A z) _ (hm _ z))

variable {ι : Type*} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ W}

/-- The differential of cochains preserves the degree if the contractions are invariant under the
root subgroups. -/
theorem ceC_mem_valuedIn (hρ : IsRationalRep R₀ ρ) (h : ∀ (a : Root n ℓ) t y w,
      γ (0, y) (ρ (rootSubgroup (G := G) a t) w) = ρ (rootSubgroup (G := G) a t) (γ (0, y) w))
    {k : ℕ} {m : S.cochains W} (hm : m ∈ valuedIn (degreeLT γ k)) :
    ceC hρ m ∈ valuedIn (degreeLT γ k) := by
  induction k generalizing m with
  | zero =>
    have h0 : m = 0 := Subtype.ext (funext fun T => funext fun z => mem_degreeLT_zero.1 (hm T z))
    rw [h0, map_zero]
    exact zero_mem _
  | succ k ih =>
    refine fun T z => mem_degreeLT_succ.2 fun y => ?_
    have e := ih (m := valueC (γ (0, y)) m) fun T z => mem_degreeLT_succ.1 (hm T z) y
    rw [ceC_valueC hρ hρ fun a t w => h a t y w] at e
    exact e T z

/-- Multiplication with functions, as a field of operators. -/
def raiseField (γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ W) (g : ι → S.Point → ℂ) :
    S.Field W W :=
  Forms.single ∅ fun z => γ (fun k => g k z, 0)

theorem raiseField_regular [Fintype ι] (γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ W)
    {g : ι → S.Point → ℂ} (hg : ∀ k, g k ∈ S.ring) (T : Finset (Root n ℓ)) (w : W) :
    (fun z => raiseField γ g T z w) ∈ regularMaps S.ring W := by
  by_cases h : T = ∅
  · subst h
    simp only [raiseField, Forms.single_apply_self]
    have hc : (fun z => (fun k => g k z, (0 : ι → ℂ))) ∈ regularMaps S.ring ((ι → ℂ) × (ι → ℂ)) :=
      mk_mem_regularMaps (regularMaps_pi fun k => regularMaps_complex.2 (hg k))
        (const_mem_regularMaps 0)
    exact linearMap_comp_mem_regularMaps (γ.flip w) hc
  · simp only [raiseField, Forms.single_apply_ne h]
    exact Submodule.zero_mem _

theorem raiseField_optionPair (γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ W) (σ : Module.End ℂ W)
    (e : S.Point → ℂ) (g : ι → S.Point → ℂ) (T : Finset (Root n ℓ)) (s : S.Point) (v : W × W) :
    raiseField (optionPair γ σ) (fun k : Option ι => k.elim e g) T s v =
      (raiseField γ g T s v.1 + Forms.single ∅ (fun s => e s • σ v.2) T s,
        raiseField γ g T s v.2) := by
  by_cases h : T = ∅
  · subst h
    simp only [raiseField, Forms.single_apply_self, optionPair_apply]
    exact Prod.ext rfl (by simp [Function.comp_def]; rfl)
  · simp only [raiseField, Forms.single_apply_ne h]
    exact Prod.ext (by simp) rfl

end Values

namespace Equation

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {Z S : BorelSpace G R₀ n ℓ}
  (E : Equation Z S) {F : S.Point → ℂ} (X : MixedFactorization Z fun z => F (E.toFun z))
  {ι : Type*} [Fintype ι] {γ : (ι → ℂ) × (ι → ℂ) →ₗ[ℂ] Module.End ℂ X.carrier}
  {g : ι → Z.Point → ℂ} (hg : ∀ k, g k ∈ Z.ring)

variable (hd : ∀ T z k, ∀ v ∈ degreeLT γ k, X.diff T z v - raiseField γ g T z v ∈ degreeLT γ k)
include hd

/-- The lifted differential raises the degree by the lifted functions only. -/
theorem liftDiff_sub_mem (T : Finset (Root n ℓ)) (s : S.Point) {k : ℕ} {v : X.carrier}
    (hv : v ∈ degreeLT γ k) : E.liftDiff X T s v -
      raiseField γ (fun k => (E.lift ⟨g k, hg k⟩).1) T s v ∈ degreeLT γ k := by
  have hr := (isHomogeneousFor_top X.homogeneous).regular T v
  have hγ := raiseField_regular (S := Z) γ hg T v
  have hf := sub_mem hr hγ
  have e₁ : E.liftMap (add_mem hf hγ) s = E.liftDiff X T s v :=
    E.map_liftMap (add_mem hf hγ) LinearMap.id hr (fun z => by simp) s
  have e₂ : E.liftMap hγ s = raiseField γ (fun k => (E.lift ⟨g k, hg k⟩).1) T s v := by
    by_cases h : T = ∅
    · subst h
      have hc : (fun z => (fun k => g k z, (0 : ι → ℂ))) ∈
          regularMaps Z.ring ((ι → ℂ) × (ι → ℂ)) :=
        mk_mem_regularMaps (regularMaps_pi fun k => regularMaps_complex.2 (hg k))
          (const_mem_regularMaps 0)
      refine (E.map_liftMap hc (γ.flip v) hγ (fun z => ?_) s).symm.trans ?_
      · simp [raiseField, Forms.single_apply_self]
      · simp only [raiseField, Forms.single_apply_self]
        refine congrArg (γ · v) (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
        · exact E.dual_liftMap hc (LinearMap.proj k ∘ₗ LinearMap.fst ℂ _ _) s
        · refine (E.dual_liftMap hc (LinearMap.proj k ∘ₗ LinearMap.snd ℂ _ _) s).trans ?_
          exact congrFun (congrArg Subtype.val (map_zero E.lift)) s
    · have h0 : ∀ z, raiseField γ g T z v = 0 := fun z => by
        simp [raiseField, Forms.single_apply_ne h]
      refine (E.liftMap_eq_zero hγ h0 s).trans ?_
      simp [raiseField, Forms.single_apply_ne h]
  rw [← e₁, ← e₂, E.liftMap_add hf hγ, add_sub_cancel_right]
  exact E.liftMap_mem_of_forall hf (fun z => hd T z k v hv) s

omit hd in
/-- The equation has no common factors with the values outside a subspace. -/
theorem mem_valuedIn_of_mulC_fn {W : Type*} [AddCommGroup W] [Module ℂ W] {U : Submodule ℂ W}
    {m : S.cochains W} (h : mulC E.fn m ∈ valuedIn U) : m ∈ valuedIn U := by
  have e : valueC U.mkQ m = 0 := E.mulC_fn_injective (by
    rw [← valueC_mulC, map_zero]
    exact Subtype.ext (funext fun T => funext fun z => (Submodule.Quotient.mk_eq_zero U).2 (h T z)))
  exact fun T z => (Submodule.Quotient.mk_eq_zero U).1
    (congrFun (congrFun (congrArg Subtype.val e) T) z)

variable (hγ : ∀ u v, γ u (γ u v) = (∑ k, u.1 k * u.2 k) • v)
  (hσ : ∀ u v, X.sign (γ u v) = -γ u (X.sign v))
  (hρ : ∀ (a : Root n ℓ) t y v, γ (0, y) (X.rep (rootSubgroup (G := G) a t) v) =
    X.rep (rootSubgroup (G := G) a t) (γ (0, y) v))
include hg hγ hσ hρ

/-- The square of the extended operator raises the degree by one at most, and so does the error. -/
theorem curvature_mem_valuedIn (hF : F ∈ S.ring) {k : ℕ} {v : X.carrier} (hv : v ∈ degreeLT γ k) :
    E.curvature X hF (constC v) ∈ valuedIn (degreeLT γ (k + 1)) := by
  let g' : ι → S.Point → ℂ := fun k => (E.lift ⟨g k, hg k⟩).1
  have hg' := raiseField_regular γ fun k => (E.lift ⟨g k, hg k⟩).2
  let R := actC X.sign X.sign (raiseField γ g') hg'
  have hs : ∀ k, ∀ w ∈ degreeLT γ k, X.sign w ∈ degreeLT γ k := fun k w => sign_mem_degreeLT hσ
  have hR : ∀ k, ∀ m ∈ valuedIn (degreeLT γ k), R m ∈ valuedIn (degreeLT γ (k + 1)) := fun k m =>
    actC_mem_valuedIn _ (hs k) (hs (k + 1)) fun T z w hw => by
      by_cases h : T = ∅
      · subst h
        simp only [raiseField, Forms.single_apply_self]
        exact mul_mem_degreeLT hγ _ hw
      · simp [raiseField, Forms.single_apply_ne h]
  have hA : ∀ k, ∀ m ∈ valuedIn (degreeLT γ k),
      E.liftTotal X m - R m ∈ valuedIn (degreeLT γ k) := by
    intro k m hm
    have e : E.liftTotal X m - R m = ceC X.rational m + actC X.sign X.sign
        (E.liftDiff X - raiseField γ g')
        (fun T w => sub_mem ((E.isHomogeneousFor_liftDiff X).regular T w) (hg' T w)) m := by
      refine (add_sub_assoc _ _ _).trans (congrArg (ceC X.rational m + ·) (Subtype.ext ?_))
      exact (sub_act _ _ m.1).symm
    rw [e]
    exact add_mem (ceC_mem_valuedIn X.rational hρ hm) (actC_mem_valuedIn _ (hs k) (hs k)
      (fun T z w hw => E.liftDiff_sub_mem X hg hd T z hw) hm)
  have hc : (constC v : S.cochains X.carrier) ∈ valuedIn (degreeLT γ k) := fun T z => by
    by_cases h : T = ∅
    · rw [coe_constC, h, Forms.single_apply_self]
      exact hv
    · rw [coe_constC, Forms.single_apply_ne h]
      exact zero_mem _
  have hle : valuedIn (S := S) (degreeLT γ k) ≤ valuedIn (degreeLT γ (k + 1)) := fun m hm T z =>
    degreeLT_mono k.le_succ (hm T z)
  have hRR : R (R (constC v)) = 0 := by
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    have e₁ : (R (constC v)).1 = fun T z => raiseField γ g' T z v := coe_actC_constC _ _ v
    have e₂ : (R (R (constC v))).1 T z = (conjParity X.sign X.sign ^ T.card)
        (γ (fun k => g' k z, 0)) ((R (constC v)).1 T z) :=
      congrFun (congrFun (Forms.single_empty_mul _ _ _ _) T) z
    rw [e₂, e₁]
    by_cases h : T = ∅
    · subst h
      simp [raiseField, Forms.single_apply_self, hγ]
    · simp [raiseField, Forms.single_apply_ne h]
  refine E.mem_valuedIn_of_mulC_fn ?_
  rw [mulC_curvature]
  refine sub_mem ?_ (hle (mulC_mem_valuedIn _ hc))
  have h₁ := hA k _ hc
  have h₂ := hA (k + 1) (E.liftTotal X (constC v)) (by
    simpa using add_mem (hle h₁) (hR k _ hc))
  have h₃ := hR k _ h₁
  rw [map_sub, hRR, sub_zero] at h₃
  simpa using add_mem h₂ h₃

section Diff

omit hg hd hγ hσ hρ

variable (hF : F ∈ S.ring)
  (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z)

theorem koszul_diff_fst (T : Finset (Root n ℓ)) (s : S.Point) (w : X.carrier × X.carrier) :
    ((E.koszul X hF hF').diff T s w : X.carrier × X.carrier).1 =
      E.liftDiff X T s w.1 + Forms.single ∅ (fun s => E.eqn s • X.sign w.2) T s := by
  have e := congrFun₂ (congrArg Subtype.val (E.fst_koszulTotal_sub X hF (constC w))) T s
  rw [valueC_constC, valueC_constC, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
    liftTotal_sub_constC, coe_mulC, coe_signC, Forms.totalSign, coe_constC] at e
  refine e.trans (congrArg (E.liftDiff X T s w.1 + ·) ?_)
  by_cases h : T = ∅
  · subst h
    simp [Forms.single_apply_self, fn]
  · simp [Forms.single_apply_ne h]

theorem koszul_diff_snd (T : Finset (Root n ℓ)) (s : S.Point) (w : X.carrier × X.carrier) :
    ((E.koszul X hF hF').diff T s w : X.carrier × X.carrier).2 =
      E.liftDiff X T s w.2 - (signC X.sign (E.curvature X hF (constC w.1))).1 T s := by
  have e := congrFun₂ (congrArg Subtype.val (E.snd_koszulTotal_sub X hF (constC w))) T s
  rw [valueC_constC, valueC_constC, AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply,
    liftTotal_sub_constC] at e
  exact e

end Diff

end Equation

end FurtherTheory
