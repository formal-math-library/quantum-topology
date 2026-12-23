import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Steps

/-!
# Carrying between stages from carrying between identified classes

When the two sides of two nested stages map onto modules over an identical ring with the stages as
kernels, and maps of the exterior powers of these modules that are carried by wedging are the
images of maps at the stages, then the latter are carried from one stage to the other.

## Main results

* `LanglandsTheory.map_eq_of_semilinearMap_eq`
* `LanglandsTheory.semilinearMap_wedgeRight`
* `LanglandsTheory.carries_of_carriesWedge`
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

namespace LanglandsTheory

variable {R R' : Type u} [CommRing R] [CommRing R'] {σ : R →+* R'}

section Maps

variable {M M' M'' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']

/-- A semilinear map followed by a linear one is semilinear, on exterior powers too. -/
theorem map_semilinearMap [AddCommGroup M''] [Module R' M''] {n : ℕ} (g : M →ₛₗ[σ] M')
    (p : M →ₛₗ[σ] M'') (q : M' →ₗ[R'] M'') (h : ∀ v, p v = q (g v)) (x : ⋀[R]^n M) :
    exteriorPower.map n q (semilinearMap σ n g x) = semilinearMap σ n p x := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti, semilinearMap_ιMulti, map_apply_ιMulti]
    exact congrArg _ (funext fun i => (h (v i)).symm)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [map_smulₛₗ, hx]

/-- Semilinear maps commute with wedging. -/
theorem semilinearMap_wedgeRight {n m : ℕ} (g : M →ₛₗ[σ] M') (w : Fin m → M) (x : ⋀[R]^n M) :
    semilinearMap σ (n + m) g (wedgeRight n w x) =
      wedgeRight n (g ∘ w) (semilinearMap σ n g x) := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [wedgeRight_ιMulti, semilinearMap_ιMulti, semilinearMap_ιMulti, wedgeRight_ιMulti]
    exact congrArg _ (funext fun i => Fin.addCases (by simp) (by simp) i)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [map_smulₛₗ, hx]

/-- Exterior products that agree after a semilinear surjection over an identification of rings
agree modulo its kernel. -/
theorem map_eq_of_semilinearMap_eq [AddCommGroup M''] [Module R M''] (hσ : Function.Bijective σ)
    {n : ℕ} (g : M →ₛₗ[σ] M') (hg : Function.Surjective g) (π : M →ₗ[R] M'')
    (hker : ∀ z, g z = 0 → π z = 0) {y y' : ⋀[R]^n M}
    (h : semilinearMap σ n g y = semilinearMap σ n g y') :
    exteriorPower.map n π y = exteriorPower.map n π y' := by
  let e := RingEquiv.ofBijective σ hσ
  choose s hs using hg
  have hπ : ∀ z z', g z = g z' → π z = π z' := fun z z' hz =>
    sub_eq_zero.1 (by rw [← map_sub, hker _ (by rw [map_sub, hz, sub_self])])
  let r : M' →ₛₗ[(e.symm : R' →+* R)] M'' :=
    { toFun := fun v => π (s v)
      map_add' := fun v v' => by
        rw [← map_add]
        exact hπ _ _ (by rw [map_add, hs, hs, hs])
      map_smul' := fun c v => by
        rw [← map_smul π]
        refine hπ _ _ ?_
        rw [map_smulₛₗ, hs, hs]
        exact congrArg (· • v) (e.apply_symm_apply c).symm }
  have key : ∀ x : ⋀[R]^n M,
      semilinearMap (e.symm : R' →+* R) n r (semilinearMap σ n g x) = exteriorPower.map n π x := by
    intro x
    induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using
      Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [semilinearMap_ιMulti, semilinearMap_ιMulti, map_apply_ιMulti]
      exact congrArg _ (funext fun i => hπ _ _ (hs _))
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx =>
      rw [map_smulₛₗ, map_smulₛₗ, hx, map_smul]
      exact congrArg (· • _) (e.symm_apply_apply c)
  rw [← key, ← key, h]

end Maps

variable {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  {W₀ W₁ T₀ T₁ : Type u} [AddCommGroup W₀] [Module R' W₀] [AddCommGroup W₁] [Module R' W₁]
  [AddCommGroup T₀] [Module R' T₀] [AddCommGroup T₁] [Module R' T₁]

/-- The map of exterior powers at a stage is sent to the map `φ'` by semilinear maps of the two
sides. -/
def SendsTo {n : ℕ} {K : Submodule A (N₀ × N₁)} (p₀ : N₀ →ₛₗ[σ] T₀) (p₁ : N₁ →ₛₗ[σ] T₁)
    (φ : ⋀[R]^n (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^n (N₁ ⧸ K.map (LinearMap.snd A N₀ N₁)))
    (φ' : ⋀[R']^n T₀ →ₗ[R'] ⋀[R']^n T₁) : Prop :=
  ∀ (x : ⋀[R]^n N₀) (y : ⋀[R]^n N₁),
    φ (exteriorPower.map n ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x) =
        exteriorPower.map n ((K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R) y →
      φ' (semilinearMap σ n p₀ x) = semilinearMap σ n p₁ y

/-- **Carried maps of identified classes come from carried maps at the stages.** -/
theorem carries_of_carriesWedge (hσ : Function.Bijective σ) {s : Stage R J Γ} {m : ℕ}
    {K : Submodule A (N₀ × N₁)} (h : IsStage R J Γ K (s.1.2 + m))
    {g₀ : N₀ →ₛₗ[σ] W₀} {g₁ : N₁ →ₛₗ[σ] W₁} {p₀ : N₀ →ₛₗ[σ] T₀} {p₁ : N₁ →ₛₗ[σ] T₁}
    {q : W₀ →ₗ[R'] T₀} {q' : W₁ →ₗ[R'] T₁} (hg₁ : Function.Surjective g₁)
    (hp₀ : ∀ z, p₀ z = q (g₀ z)) (hp₁ : ∀ z, p₁ z = q' (g₁ z))
    (hker₁ : ∀ z, g₁ z = 0 → z ∈ K.map (LinearMap.snd A N₀ N₁))
    (hs₀ : ∀ p ∈ s.1.1, p₀ p.1 = 0) {ε : LinearMap.ker q ≃ₗ[R'] LinearMap.ker q'}
    (hε : ∀ p ∈ s.1.1, ∀ a : LinearMap.ker q, (a : W₀) = g₀ p.1 → (ε a : W₁) = g₁ p.2)
    {φ : ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))}
    {ψ : ⋀[R]^(s.1.2 + m) (N₀ ⧸ K.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^(s.1.2 + m) (N₁ ⧸ K.map (LinearMap.snd A N₀ N₁))}
    {φ' : ⋀[R']^s.1.2 T₀ →ₗ[R'] ⋀[R']^s.1.2 T₁}
    {ψ' : ⋀[R']^(s.1.2 + m) W₀ →ₗ[R'] ⋀[R']^(s.1.2 + m) W₁}
    (hφ : SendsTo p₀ p₁ φ φ') (hψ : SendsTo g₀ g₁ ψ ψ') (hc : CarriesWedge q q' ε φ' ψ') :
    Carries s ⟨(K, s.1.2 + m), h⟩ φ ψ := by
  intro k hk w hw x y X Y hX hY hxy
  obtain rfl : k = m := Nat.add_left_cancel hk
  obtain rfl := Subtype.ext hX
  obtain rfl := Subtype.ext hY
  let a : Fin k → LinearMap.ker q := fun i =>
    ⟨g₀ (w i).1, by rw [LinearMap.mem_ker, ← hp₀]; exact hs₀ _ (hw i)⟩
  have hc' : ψ' (semilinearMap σ (s.1.2 + k) g₀ (wedgeRight _ (fun i => (w i).1) x)) =
      semilinearMap σ (s.1.2 + k) g₁ (wedgeRight _ (fun i => (w i).2) y) := by
    rw [semilinearMap_wedgeRight, semilinearMap_wedgeRight,
      show g₁ ∘ (fun i => (w i).2) = fun i => (ε (a i) : W₁) from
        funext fun i => (hε _ (hw i) (a i) rfl).symm]
    refine hc (semilinearMap σ s.1.2 g₀ x) (semilinearMap σ s.1.2 g₁ y) a ?_
    rw [map_semilinearMap g₀ p₀ q hp₀, map_semilinearMap g₁ p₁ q' hp₁]
    exact hφ x y hxy
  obtain ⟨Y', hY'⟩ := exteriorPower.map_surjective
    (f := (K.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ψ (exteriorPower.map _
      ((K.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
      (wedgeRight _ (fun i => (w i).1) x)))
  refine hY'.symm.trans (map_eq_of_semilinearMap_eq hσ g₁ hg₁ _
    (fun z hz => (Submodule.Quotient.mk_eq_zero _).2 (hker₁ z hz)) ?_)
  exact ((hψ _ Y' hY'.symm).symm.trans hc')

end LanglandsTheory

end
