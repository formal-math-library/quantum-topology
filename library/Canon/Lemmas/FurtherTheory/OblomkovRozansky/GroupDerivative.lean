import Canon.MatrixFactorization.Equivariant.Merge
import Canon.MatrixFactorization.Equivariant.RegularMapsRep

/-!
# Derivatives of cochains along the strong group

On a space with an action of `G × B² × T_sc` a cochain is differentiated along a regular curve in
`G`.  The derivative commutes with everything that commutes with `G`: the Chevalley–Eilenberg
differential, homogeneous fields of operators and products with generators.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

/-- A function that is additive on a subspace commutes with its finite sums. -/
theorem apply_sum_of_add {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    {U : Submodule ℂ V} {T : V → V'}
    (hT : ∀ x ∈ U, ∀ y ∈ U, T (x + y) = T x + T y) {α : Type*} (s : Finset α) (x : α → V)
    (hx : ∀ i ∈ s, x i ∈ U) : T (∑ i ∈ s, x i) = ∑ i ∈ s, T (x i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hT 0 U.zero_mem 0 U.zero_mem
  | insert i s hi ih =>
    have hs := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hT _ (hx i (Finset.mem_insert_self i s)) _
      (Submodule.sum_mem U hs), ih hs]

section Curve

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

theorem curve_apply_mem {c : ℂ → V →ₗ[ℂ] V'}
    (hc : ∀ v, (fun t => c t v) ∈ regularMaps polyRing V') {y : ℂ → V}
    (hy : y ∈ regularMaps polyRing V) : (fun t => c t (y t)) ∈ regularMaps polyRing V' := by
  refine regularMaps_induction (P := fun y : ℂ → V => (fun t => c t (y t)) ∈
    regularMaps polyRing V') hy (fun b hb v => ?_) (fun f g hf hg => ?_)
  · simp only [map_smul]
    exact smul_mem_regularMaps hb (hc v)
  · simp only [Pi.add_apply, map_add]
    exact add_mem hf hg

/-- The product rule for a curve of linear maps and a curve of vectors. -/
theorem curveDeriv_apply {c : ℂ → V →ₗ[ℂ] V'}
    (hc : ∀ v, (fun t => c t v) ∈ regularMaps polyRing V') {y : ℂ → V}
    (hy : y ∈ regularMaps polyRing V) :
    curveDeriv (fun t => c t (y t)) = curveDeriv (fun t => c t (y 0)) + c 0 (curveDeriv y) := by
  refine (regularMaps_induction (P := fun y : ℂ → V => y ∈ regularMaps polyRing V ∧
    curveDeriv (fun t => c t (y t)) = curveDeriv (fun t => c t (y 0)) + c 0 (curveDeriv y))
    hy (fun b hb v => ⟨smul_vec_mem_regularMaps hb v, ?_⟩)
    (fun f g hf hg => ⟨add_mem hf.1 hg.1, ?_⟩)).2
  · obtain ⟨b', hb'⟩ := exists_hasDerivAt_of_mem_polyRing hb 0
    have hbc : curveDeriv b = b' := by simpa using curveDeriv_smul_vec hb' (1 : ℂ)
    have e := curveDeriv_bilinear (LinearMap.lsmul ℂ V') (regularMaps_complex.2 hb) (hc v)
    have e₀ := curveDeriv_smul (b 0) (hc v)
    simp only [LinearMap.lsmul_apply] at e
    simp only [map_smul, curveDeriv_smul_vec hb', e, hbc]
    exact (add_comm _ _).trans (congrArg (· + _) e₀.symm)
  · have e := curveDeriv_add (curve_apply_mem hc hf.1) (curve_apply_mem hc hg.1)
    have e₀ := curveDeriv_add (hc (f 0)) (hc (g 0))
    simp only [Pi.add_apply, map_add, curveDeriv_add hf.1 hg.1]
    refine e.trans ?_
    rw [hf.2, hg.2, add_add_add_comm]
    exact congrArg (· + _) e₀.symm

end Curve

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n 2}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n 2) W} {ρ' : Representation ℂ (EquivGroup G n 2) W'}

/-- A property of cochains that is additive and stable under products with generators holds for all
of them if it holds for regular maps. -/
theorem cochains_ext_induction {P : (Finset (Root n 2) → S.Point → W) → Prop}
    {m : Finset (Root n 2) → S.Point → W} (hm : m ∈ S.cochains W)
    (add : ∀ x ∈ S.cochains W, ∀ y ∈ S.cochains W, P x → P y → P (x + y))
    (single : ∀ f ∈ regularMaps S.ring W, P (Forms.single ∅ f))
    (ext : ∀ a, ∀ x ∈ S.cochains W, P x → P (Forms.ext a x)) : P m := by
  have h₀ : P 0 := by
    have e : Forms.single ∅ (0 : S.Point → W) = (0 : Finset (Root n 2) → S.Point → W) :=
      funext fun T => by simp [Forms.single]
    exact e ▸ single 0 (Submodule.zero_mem _)
  have hs : ∀ (A : Finset (Root n 2)) (f : S.Point → W), f ∈ regularMaps S.ring W →
      P (Forms.single A f) := by
    intro A
    induction A using Finset.induction with
    | empty => exact single
    | insert a s ha ih =>
      intro f hf
      have e : Forms.single (insert a s) f =
          Forms.ext a (Forms.single s (Forms.shuffle {a} s • f)) := by
        rw [Forms.ext_single, if_neg ha, smul_smul, Forms.shuffle_mul_self, one_smul,
          ← Finset.insert_eq]
      have hf' := Submodule.smul_mem (regularMaps S.ring W) (Forms.shuffle {a} s) hf
      exact e ▸ ext a _ (single_mem_cochains _ hf') (ih _ hf')
  rw [← Forms.sum_single m]
  exact (Finset.sum_induction _ (fun x => x ∈ S.cochains W ∧ P x)
    (fun x y hx hy => ⟨add_mem hx.1 hy.1, add x hx.1 y hy.1 hx.2 hy.2⟩)
    ⟨Submodule.zero_mem _, h₀⟩ fun T _ => ⟨single_mem_cochains T (hm T), hs T _ (hm T)⟩).2

/-- A curve in `G` along which the regular functions are polynomials. -/
def IsRegularCurve (R₀ : Subalgebra ℂ (G → ℂ)) (n : ℕ) (c : ℂ → G) : Prop :=
  ∀ b ∈ equivGroupRing R₀ n 2, (fun t => b (groupIncl (c t))) ∈ polyRing

variable (S) in
/-- The derivative of a cochain along a curve in `G`. -/
def groupLie (ρ : Representation ℂ (EquivGroup G n 2) W) (c : ℂ → G)
    (M : Finset (Root n 2) → S.Point → W) : Finset (Root n 2) → S.Point → W :=
  curveDeriv fun t => S.formRep ρ (c t, 1, 1) M

variable {c : ℂ → G}

theorem mapRep_curve_mem (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    (fun t => S.mapRep ρ (groupIncl (c t)) f) ∈ regularMaps polyRing (S.Point → W) :=
  linearMap_comp_mem_regularMaps (regularMaps S.ring W).subtype
    (comp_mem_regularMaps (fun t => groupIncl (c t)) hc (isRationalRep_regularMapsRep S hρ ⟨f, hf⟩))

theorem formRep_curve_mem (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    (fun t => S.formRep ρ (c t, 1, 1) M) ∈
      regularMaps polyRing (Finset (Root n 2) → S.Point → W) := by
  have e : (fun t => S.formRep ρ (c t, 1, 1) M) = ∑ T : Finset (Root n 2),
      fun t => LinearMap.single ℂ (fun _ : Finset (Root n 2) => S.Point → W) T
        (S.mapRep ρ (groupIncl (c t)) (M T)) := by
    funext t T
    rw [formRep_groupIncl, Finset.sum_apply, Finset.sum_apply]
    simp [LinearMap.single_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun T _ =>
    linearMap_comp_mem_regularMaps _ (mapRep_curve_mem hρ hc (hM T))

theorem groupLie_apply (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) (T : Finset (Root n 2)) :
    groupLie S ρ c M T = curveDeriv fun t => S.mapRep ρ (groupIncl (c t)) (M T) := by
  have h := curveDeriv_linearMap
    (LinearMap.proj T : (Finset (Root n 2) → S.Point → W) →ₗ[ℂ] S.Point → W)
    (formRep_curve_mem hρ hc hM)
  rw [groupLie]
  refine h.symm.trans (congrArg curveDeriv (funext fun t => ?_))
  exact formRep_groupIncl ρ (c t) T M

theorem groupLie_mem_cochains (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    groupLie S ρ c M ∈ S.cochains W :=
  curveDeriv_mem (formRep_curve_mem hρ hc hM) fun _ => formRep_mem_cochains _ hM

/-- The derivative commutes with each linear map of cochains that commutes with `G`. -/
theorem groupLie_linear (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c)
    (L : S.cochains W →ₗ[ℂ] (Finset (Root n 2) → S.Point → W'))
    (hL : ∀ g (M : S.cochains W), L ⟨S.formRep ρ (g, 1, 1) M.1, formRep_mem_cochains _ M.2⟩ =
      S.formRep ρ' (g, 1, 1) (L M))
    (M : S.cochains W) :
    L ⟨groupLie S ρ c M.1, groupLie_mem_cochains hρ hc M.2⟩ = groupLie S ρ' c (L M) := by
  have h := codRestrict_mem_regularMaps (formRep_curve_mem hρ hc M.2)
    fun t => formRep_mem_cochains (c t, 1, 1) M.2
  have e : curveDeriv (fun t => (⟨S.formRep ρ (c t, 1, 1) M.1, formRep_mem_cochains _ M.2⟩ :
      S.cochains W)) = ⟨groupLie S ρ c M.1, groupLie_mem_cochains hρ hc M.2⟩ :=
    Subtype.ext (curveDeriv_linearMap (S.cochains W).subtype h).symm
  rw [← e, ← curveDeriv_linearMap L h, groupLie]
  exact congrArg curveDeriv (funext fun t => hL (c t) M)

theorem formRep_inl_ce (hρ : IsRationalRep R₀ ρ) (g : G) {M : Finset (Root n 2) → S.Point → W}
    (hM : M ∈ S.cochains W) :
    S.ce ρ (S.formRep ρ (g, 1, 1) M) = S.formRep ρ (g, 1, 1) (S.ce ρ M) := by
  simpa [ce] using ceOn_formRep (g, 1, 1) hρ Finset.univ hM

theorem groupLie_ce (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    S.ce ρ (groupLie S ρ c M) = groupLie S ρ c (S.ce ρ M) :=
  groupLie_linear hρ hc
    { toFun := fun M => S.ce ρ M.1
      map_add' := fun M M' => ceOn_add hρ M.2 M'.2
      map_smul' := fun r M => ceOn_smul hρ r M.2 }
    (fun g M => formRep_inl_ce hρ g M.2) ⟨M, hM⟩

theorem groupLie_act {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {p : ℤ} {f : S.Field W W'}
    (hσ : ∀ w, σ (σ w) = w) (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hρ : IsRationalRep R₀ ρ)
    (hc : IsRegularCurve R₀ n c) {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    S.act σ σ' f (groupLie S ρ c M) = groupLie S ρ' c (S.act σ σ' f M) :=
  groupLie_linear hρ hc
    { toFun := fun M => S.act σ σ' f M.1
      map_add' := fun M M' => act_add f M.1 M'.1
      map_smul' := fun r M => act_smul f r M.1 }
    (fun g M => by simpa using act_formRep (g, 1, 1) hσ hf M.1) ⟨M, hM⟩

theorem groupLie_ext (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c) (a : Root n 2)
    {M : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) :
    Forms.ext a (groupLie S ρ c M) = groupLie S ρ c (Forms.ext a M) :=
  groupLie_linear hρ hc
    { toFun := fun M => Forms.ext a M.1
      map_add' := fun M M' => Forms.ext_add a M.1 M'.1
      map_smul' := fun r M => Forms.ext_smul a r M.1 }
    (fun g M => by simpa [rootWeight] using (formRep_ext (ρ := ρ) (g, 1, 1) a M.1).symm) ⟨M, hM⟩

theorem groupLie_add (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c)
    {M M' : Finset (Root n 2) → S.Point → W} (hM : M ∈ S.cochains W) (hM' : M' ∈ S.cochains W) :
    groupLie S ρ c (M + M') = groupLie S ρ c M + groupLie S ρ c M' := by
  rw [groupLie, groupLie, groupLie, ← curveDeriv_add (formRep_curve_mem hρ hc hM)
    (formRep_curve_mem hρ hc hM')]
  exact congrArg curveDeriv (funext fun t => formRep_add _ M M')

/-- The derivative of a regular map, as a cochain. -/
theorem groupLie_single (hρ : IsRationalRep R₀ ρ) (hc : IsRegularCurve R₀ n c) {f : S.Point → W}
    (hf : f ∈ regularMaps S.ring W) :
    groupLie S ρ c (Forms.single ∅ f) =
      Forms.single ∅ (curveDeriv fun t => S.mapRep ρ (groupIncl (c t)) f) := by
  funext T
  rw [groupLie_apply hρ hc (single_mem_cochains _ hf)]
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self, Forms.single_apply_self]
  · rw [Forms.single_apply_ne hT, Forms.single_apply_ne hT]
    simp only [map_zero]
    exact curveDeriv_const 0

section Generator

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

/-- A field of parity `p` moves past a generator with the sign of `p`. -/
theorem act_ext {p : ℤ} {f : S.Field W W'} (hσ : ∀ w, σ (σ w) = w)
    (hpar : ∀ T z w, σ' (f T z w) = (-1 : ℂ) ^ (p + T.card) • f T z (σ w)) (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ' f (Forms.ext a m) = (-1 : ℂ) ^ p • Forms.ext a (S.act σ σ' f m) := by
  have e : Forms.parityTwist p (Forms.single ({a} : Finset (Root n ℓ)) fun _ : S.Point => (1 : ℂ)) =
      (-1 : ℂ) ^ p • Forms.single {a} fun _ => (1 : ℂ) := by
    funext T z
    by_cases hT : T = {a}
    · subst hT
      simp [Forms.parityTwist, Forms.single_apply_self]
    · simp [Forms.parityTwist, Forms.single_apply_ne hT]
  refine (act_scalarMul hσ hpar _ m).trans ?_
  rw [e]
  exact Forms.smul_const_mul _ _ _ _ _

end Generator

end FurtherTheory
