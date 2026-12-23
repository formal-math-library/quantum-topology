/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.SectionDerivatives

/-!
# Sections on words are vacua

A function of the words over smooth algebras that changes with the isomorphisms of bundles like the
power `ℓ` of a vacuum of level one is the value of a vacuum of level `ℓ`.

## Main results

* `HopfAlgebra.CellDatum.WordFunction.ChangesLike.exists_eq_formSection`: such functions are the
  values of linear forms on the vacuum module.
* `HopfAlgebra.CellDatum.exists_mem_vacua`: **they are the values of vacua.**
-/

noncomputable section

open LieAlgebra.AffineLaurent TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped Polynomial nonZeroDivisors

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ} {E : C.Disc}
  {R : Type} [CommRing R] [Algebra ℂ R]

namespace WordFunction

variable {θ : D.WordFunction hκ hκs E} {ℓ : ℕ} {N₁ : D.VacuumModule hκ hκs 1}
  {φ : Module.Dual ℂ N₁.V}

/-- A function that is not zero has a word at which finitely many translates are not zero. -/
theorem IsDominant.exists_forall_translate_ne_zero (hθ : θ.IsDominant)
    (γ : ι → List (ι × ℂ ⊗[ℂ] C.A)) :
    ∃ u, θ.toFun ℂ u ≠ 0 ∧ ∀ i, (θ.translate (γ i)).toFun ℂ u ≠ 0 := by
  have key (l : List ι) : ∃ θ' : D.WordFunction hκ hκs E, θ'.IsDominant ∧
      ∀ u, θ'.toFun ℂ u ≠ 0 → θ.toFun ℂ u ≠ 0 ∧ ∀ i ∈ l, (θ.translate (γ i)).toFun ℂ u ≠ 0 := by
    induction l with
    | nil => exact ⟨θ, hθ, fun u hu => ⟨hu, by simp⟩⟩
    | cons i l ih =>
      obtain ⟨θ', h, h'⟩ := ih
      refine ⟨θ'.mul (θ.translate (γ i)), h.mul (hθ.translate _), fun u hu => ?_⟩
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hu
      exact ⟨(h' u h1).1, List.forall_mem_cons.2 ⟨h2, (h' u h1).2⟩⟩
  obtain ⟨θ', h, h'⟩ := key (D.lneg ++ D.lpos)
  obtain ⟨u, hu⟩ := h []
  rw [List.append_nil] at hu
  refine ⟨u, (h' u hu).1, fun i => (h' u hu).2 i (List.mem_append.2 ?_)⟩
  rw [D.mem_lneg_iff]
  exact (em _).symm

section Action

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

/-- The derivatives of a function that vanishes near a word vanish there. -/
theorem app_prod_action_eq_zero {θ' : D.WordFunction hκ hκs E} {h : θ.sections ℓ}
    (h0 : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A))
      (hw : θ.toFun R w ∈ R⁰), θ'.toFun R w ∈ R⁰ → app h w hw = 0)
    (s : List (C.A ⊗[ℂ] PointDerivation ℂ H)) {w : List (ι × R ⊗[ℂ] C.A)}
    (hw : θ.toFun R w ∈ R⁰) (hw' : θ'.toFun R w ∈ R⁰) :
    app ((s.map (action θ ℓ hD)).prod h) w hw = 0 := by
  induction s generalizing R with
  | nil => exact h0 R w hw hw'
  | cons t s ih =>
    obtain ⟨q, hq⟩ := exists_isTangent (hκ := hκ) (hκs := hκs) (E := E) hD t
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, action_eq hD hq, app_derivative,
      ih (mem_poly hq hw) (mem_poly hq hw'), Polynomial.coeff_zero]

/-- The relations of the action. -/
theorem action_mul_sub_mul (a b : C.A) (x y : PointDerivation ℂ H) :
    action θ ℓ hD (a ⊗ₜ x) * action θ ℓ hD (b ⊗ₜ y) -
        action θ ℓ hD (b ⊗ₜ y) * action θ ℓ hD (a ⊗ₜ x) =
      action θ ℓ hD ((a * b) ⊗ₜ ⁅x, y⁆) +
        (ℓ * (LaurentSeries.residuePairing ℂ (E.exp a) (E.exp b) * κ x y)) • 1 :=
  derivative_mul_sub_mul (exists_isTangent hD _).choose_spec (exists_isTangent hD _).choose_spec
    (exists_isTangent hD _).choose_spec

include hD in
/-- **Functions that change like a linear form on the vacuum module of level one are the values of a
linear form on the vacuum module of their level**, at words with complex coefficients. -/
theorem ChangesLike.exists_app_eq (hθ : θ.IsDominant) (hφ : ∀ (R : Type) [CommRing R] [Algebra ℂ R]
      (w : List (ι × R ⊗[ℂ] C.A)), θ.toFun R w ∈ R⁰ → N₁.value E φ w ∈ R⁰)
    {h : θ.sections ℓ} (hh : ChangesLike N₁ φ h) (N : D.VacuumModule hκ hκs ℓ) :
    ∃ ψ : Module.Dual ℂ N.V, ∀ (w : List (ι × ℂ ⊗[ℂ] C.A)) (hw : θ.toFun ℂ w ∈ ℂ⁰),
      app h w hw = app (formSection θ N ψ N.v₀) w hw := by
  choose a γ k ha hk using fun i => hh.exists_pow_derivative_eq_zero hD hφ i
  obtain ⟨u, hu, hγ⟩ := hθ.exists_forall_translate_ne_zero γ
  replace hu := mem_nonZeroDivisors_of_ne_zero hu
  let Ψ (L : List (C.A ⊗[ℂ] PointDerivation ℂ H)) : ℂ := app ((L.map (action θ ℓ hD)).prod h) u hu
  obtain ⟨ψ', hψ'⟩ := N.exists_form E Ψ (fun s t => ⟨fun X X' => by simp [Ψ], fun c X => by
    simp [Ψ]⟩) (fun s t b c x y => by
      have h1 := LinearMap.congr_fun (action_mul_sub_mul (θ := θ) (ℓ := ℓ) hD b c x y)
        ((t.map (action θ ℓ hD)).prod h)
      have h2 := congrArg (fun h' => app ((s.map (action θ ℓ hD)).prod h') u hu) h1
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub, map_add,
        map_smul, app_sub, app_add, app_smul, Module.End.mul_apply, Module.End.one_apply,
        smul_eq_mul] at h2
      simpa [Ψ] using h2)
    (fun s b x => by
      obtain ⟨q, hq⟩ := exists_isTangent (hκ := hκ) (hκs := hκs) (E := E) hD (C.i₁ b ⊗ₜ[ℂ] x)
      simp only [Ψ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        Module.End.mul_apply]
      rw [action_eq hD hq, hh.derivative_eq_zero hφ hq, map_zero]
      rfl)
    (fun i => ⟨a i, ha i, k i, fun s => by
      simp only [Ψ, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
        Module.End.mul_apply]
      rw [action_eq hD (isTangent_singleton i (a i))]
      exact app_prod_action_eq_zero hD (hk i) s hu (mem_nonZeroDivisors_of_ne_zero (hγ i))⟩)
  let e := TensorProduct.lid ℂ N.V
  let ψ : Module.Dual ℂ N.V :=
    ψ' ∘ₗ e.toLinearMap ∘ₗ N.operator E (invWord u) ∘ₗ e.symm.toLinearMap
  have hψ (z : N.V) : evalForm ℂ ψ (N.operator E u (1 ⊗ₜ z)) = ψ' z := by
    have h1 : evalForm ℂ ψ = ψ ∘ₗ e.toLinearMap := TensorProduct.ext' fun c v => by
      simp [evalForm, e]
    have h2 := N.operator_append_invWord E (invWord u)
    rw [invWord_invWord, N.operator_append] at h2
    rw [h1]
    change ψ' (e (N.operator E (invWord u) (e.symm (e (N.operator E u (1 ⊗ₜ z)))))) = _
    rw [e.symm_apply_apply, ← Module.End.mul_apply, h2, Module.End.one_apply]
    exact congrArg ψ' (one_smul ℂ z)
  refine ⟨ψ, fun w hw => sub_eq_zero.1 ?_⟩
  have hw' : θ.toFun ℂ (u ++ (invWord u ++ w)) ∈ ℂ⁰ := by
    have h1 := θ.map (AlgHom.id ℂ ℂ) (v := u ++ (invWord u ++ w)) (w := w) (by
      rw [mapBase_id]
      exact isRelated_append_invWord u w)
    exact (congrArg (· ∈ ℂ⁰) h1).mpr hw
  have h1 := app_eq_zero hD (h - formSection θ N ψ N.v₀) hu (fun s => by
    rw [map_sub, app_sub, prod_action_formSection, app_formSection, hψ, sub_eq_zero]
    refine Eq.trans ?_ (hψ' s).symm
    simp only [Ψ, List.map_map]
    rfl) _ hw'
  rw [app_congr _ hw' hw (isRelated_append_invWord u w), one_pow, one_mul] at h1
  exact h1

include hD in
/-- **Functions that change like a linear form on the vacuum module of level one are the values of a
linear form on the vacuum module of their level.** -/
theorem ChangesLike.exists_eq_formSection (hθ : θ.IsDominant)
    (hφ : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A)),
      θ.toFun R w ∈ R⁰ → N₁.value E φ w ∈ R⁰)
    {h : θ.sections ℓ} (hh : ChangesLike N₁ φ h) (N : D.VacuumModule hκ hκs ℓ) :
    ∃ ψ : Module.Dual ℂ N.V, h = formSection θ N ψ N.v₀ := by
  obtain ⟨ψ, hψ⟩ := hh.exists_app_eq hD hθ hφ N
  refine ⟨ψ, sub_eq_zero.1 (ext_app fun x => ?_)⟩
  set h' := h - formSection θ N ψ N.v₀
  rcases subsingleton_or_nontrivial x.R with hR | hR
  · exact Subsingleton.elim _ _
  obtain ⟨n, p, v, hv⟩ := exists_mapBase_eq x.w
  have hp : θ.toFun _ v ∈ (MvPolynomial (Fin n) ℂ)⁰ := mem_of_mapBase_eq hv x.mem
  have h1 : app h' v hp * θ.toFun _ v = 0 := MvPolynomial.funext fun s => by
    let e : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval s
    change e _ = e 0
    rw [map_mul, map_zero, θ.map e (isRelated_refl _), mul_eq_zero]
    refine or_iff_not_imp_right.2 fun h0 => ?_
    rw [map_app h' hp (mem_nonZeroDivisors_of_ne_zero h0) (isRelated_refl _), one_pow, one_mul,
      app_sub, hψ, sub_self]
  have h2 := map_app h' hp x.mem (f := p) (c := 1) (by
    rw [hv]
    exact isRelated_refl _)
  rw [one_pow, one_mul, (mul_right_mem_nonZeroDivisors_eq_zero_iff hp).1 h1, map_zero] at h2
  exact h2.symm

end Action

/-- The values of a linear form at a word after a tangent word. -/
theorem value_substWord_append {k : ℕ} (N : D.VacuumModule hκ hκs k) (χ : Module.Dual ℂ N.V)
    {t : C.A ⊗[ℂ] PointDerivation ℂ H} {q : List (ι × ℂ[X] ⊗[ℂ] C.A)}
    (hq : D.IsTangent hκ hκs E q t) {s : R} (hs : s * s = 0) (w : List (ι × R ⊗[ℂ] C.A)) :
    N.value E χ (substWord s q ++ w) = N.value E χ w + s * N.value E (χ ∘ₗ N.act E t) w := by
  have h1 : evalForm R χ ∘ₗ (N.act E t).baseChange R = evalForm R (χ ∘ₗ N.act E t) :=
    TensorProduct.AlgebraTensorModule.ext fun r v => by simp [evalForm]
  rw [N.value_eq_operator, N.operator_append, (hq _ _ hs).2, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Module.End.one_apply,
    N.value_eq_operator, N.value_eq_operator, smul_eq_mul, ← h1, LinearMap.comp_apply]

/-- The values of vacua do not change under the functions on the first chart. -/
theorem value_substWord_append_of_mem {k : ℕ} (N : D.VacuumModule hκ hκs k)
    {χ : Module.Dual ℂ N.V} (hχ : χ ∈ N.vacua E) {a : C.A₀} {x : PointDerivation ℂ H}
    {q : List (ι × ℂ[X] ⊗[ℂ] C.A)} (hq : D.IsTangent hκ hκs E q (C.i₀ a ⊗ₜ x)) {s : R}
    (hs : s * s = 0) (w : List (ι × R ⊗[ℂ] C.A)) :
    N.value E χ (substWord s q ++ w) = N.value E χ w := by
  have h1 : χ ∘ₗ N.act E (C.i₀ a ⊗ₜ x) = 0 := LinearMap.ext fun v => hχ a x v
  have h2 : evalForm R (0 : Module.Dual ℂ N.V) = 0 :=
    TensorProduct.AlgebraTensorModule.ext fun r v => by simp [evalForm]
  rw [value_substWord_append N χ hq hs, h1, N.value_eq_operator E 0, h2, LinearMap.zero_apply,
    mul_zero, add_zero]

/-- If the values of a linear form change like a vacuum, then they do not change under the functions
on the first chart. -/
theorem ChangesLike.mul_value_eq_zero (hφ' : φ ∈ N₁.vacua E)
    {N : D.VacuumModule hκ hκs ℓ} {ψ : Module.Dual ℂ N.V}
    (hh : ChangesLike N₁ φ (formSection θ N ψ N.v₀)) {a : C.A₀} {x : PointDerivation ℂ H}
    {q : List (ι × ℂ[X] ⊗[ℂ] C.A)} (hq : D.IsTangent hκ hκs E q (C.i₀ a ⊗ₜ x)) {s : R}
    (hs : s * s = 0) {w : List (ι × R ⊗[ℂ] C.A)} (hφ : N₁.value E φ w ∈ R⁰)
    (hw : θ.toFun R w ∈ R⁰) (hw' : θ.toFun R (substWord s q ++ w) ∈ R⁰) :
    s * N.value E (ψ ∘ₗ N.act E (C.i₀ a ⊗ₜ x)) w = 0 := by
  obtain ⟨δ, hδ⟩ := hq.exists_pointsMap_eq (C.res₀_injective R) hs
  have h1 := hh R R R (AlgHom.id ℂ R) (AlgHom.id ℂ R) (substWord s q ++ w) w hw' hw ⟨δ, 1, by
    rw [mapBase_id, mapBase_id, map_one, mul_one, D.word_append, hδ]⟩
  rw [value_substWord_append_of_mem N₁ hφ' hq hs, app_formSection, app_formSection,
    ← N.value_eq_operator, ← N.value_eq_operator, AlgHom.id_apply, AlgHom.id_apply,
    value_substWord_append N ψ hq hs] at h1
  exact add_eq_left.1 ((mul_cancel_right_mem_nonZeroDivisors (pow_mem hφ ℓ)).1 h1)

end WordFunction

/-- **Functions of words that change like vacua are the values of vacua.** Let `φ` and `ψ₀` be
vacua, `φ` of level one, and let `F` be a function of the words over smooth algebras at which `φ`
and `ψ₀` are not zero divisors that changes with the isomorphisms of bundles like the power `ℓ` of
`φ`. Then `F` is the value of a vacuum of level `ℓ`. -/
theorem exists_mem_vacua [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (E : C.Disc) (N₁ : D.VacuumModule hκ hκs 1)
    {φ : Module.Dual ℂ N₁.V} (hφ : φ ∈ N₁.vacua E) (hφ₀ : φ ≠ 0) {m : ℕ}
    (N' : D.VacuumModule hκ hκs m) {ψ₀ : Module.Dual ℂ N'.V} (hψ₀ : ψ₀ ∈ N'.vacua E)
    (hψ₀' : ψ₀ ≠ 0) {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ)
    (F : ∀ (R : Type) [CommRing R] [Algebra ℂ R], List (ι × R ⊗[ℂ] C.A) → R)
    (hF : ∀ (R R' S : Type) [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] [CommRing S]
      [Algebra ℂ S] [Algebra.Smooth ℂ R] [Algebra.Smooth ℂ R'] (f : R →ₐ[ℂ] S) (f' : R' →ₐ[ℂ] S)
      (w : List (ι × R ⊗[ℂ] C.A)) (w' : List (ι × R' ⊗[ℂ] C.A)),
      N₁.value E φ w ∈ R⁰ → N'.value E ψ₀ w ∈ R⁰ → N₁.value E φ w' ∈ R'⁰ →
      N'.value E ψ₀ w' ∈ R'⁰ →
      C.GluesSame (pointsMap ℂ H (Algebra.TensorProduct.map f (AlgHom.id ℂ C.A)) (D.word w))
        (pointsMap ℂ H (Algebra.TensorProduct.map f' (AlgHom.id ℂ C.A)) (D.word w')) →
      f (F R w) * f' (N₁.value E φ w') ^ ℓ = f' (F R' w') * f (N₁.value E φ w) ^ ℓ) :
    ∃ ψ ∈ N.vacua E, ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
      (w : List (ι × R ⊗[ℂ] C.A)), N₁.value E φ w ∈ R⁰ → N'.value E ψ₀ w ∈ R⁰ →
        F R w = N.value E ψ w := by
  let θ := (WordFunction.ofForm E N₁ φ).mul (WordFunction.ofForm E N' ψ₀)
  have hθ : θ.IsDominant := (WordFunction.isDominant_ofForm hD N₁ hφ₀).mul
    (WordFunction.isDominant_ofForm hD N' hψ₀')
  have hreg (R : Type) [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A)) :
      θ.toFun R w ∈ R⁰ ↔ N₁.value E φ w ∈ R⁰ ∧ N'.value E ψ₀ w ∈ R⁰ := mul_mem_nonZeroDivisors
  obtain ⟨h, hh, hF'⟩ := WordFunction.exists_changesLike (θ := θ) N₁
    (fun R _ _ w hw => ((hreg R w).1 hw).1) F fun R R' S _ _ _ _ _ _ _ _ f f' w w' hw hw' hg =>
      hF R R' S f f' w w' ((hreg R w).1 hw).1 ((hreg R w).1 hw).2 ((hreg R' w').1 hw').1
        ((hreg R' w').1 hw').2 (by rwa [D.map_word, D.map_word])
  obtain ⟨ψ, rfl⟩ := hh.exists_eq_formSection hD hθ (fun R _ _ w hw => ((hreg R w).1 hw).1) N
  refine ⟨ψ, fun a x v => ?_, fun R _ _ _ w h1 h2 => ?_⟩
  · by_contra hv
    have hχ : ψ ∘ₗ N.act E (C.i₀ a ⊗ₜ x) ≠ 0 := fun h0 => hv (LinearMap.congr_fun h0 v)
    obtain ⟨w, hw⟩ := hθ.mul (WordFunction.isDominant_ofForm hD N hχ) []
    obtain ⟨hw, hχw⟩ := mul_ne_zero_iff.1 hw
    rw [List.append_nil] at hw hχw
    obtain ⟨q, hq⟩ := exists_isTangent (hκ := hκ) (hκs := hκs) (E := E) hD (C.i₀ a ⊗ₜ[ℂ] x)
    have hwS := WordFunction.mem_dual (mem_nonZeroDivisors_of_ne_zero hw)
    have h1 := hh.mul_value_eq_zero (R := DualNumber ℂ) hφ hq DualNumber.eps_mul_eps
      ((hreg _ _).1 hwS).1 hwS (by
        rw [hreg, WordFunction.value_substWord_append_of_mem N₁ hφ hq DualNumber.eps_mul_eps,
          WordFunction.value_substWord_append_of_mem N' hψ₀ hq DualNumber.eps_mul_eps, ← hreg]
        exact hwS)
    have h2 : N.value E (ψ ∘ₗ N.act E (C.i₀ a ⊗ₜ x)) (mapBase (inlAlgHom ℂ ℂ) w) =
      inlAlgHom ℂ ℂ (N.value E (ψ ∘ₗ N.act E (C.i₀ a ⊗ₜ x)) w) := N.value_map E _ _ w
    rw [h2] at h1
    have h3 : N.value E (ψ ∘ₗ N.act E (C.i₀ a ⊗ₜ x)) w = 0 := by
      simpa [inlAlgHom_apply] using congrArg TrivSqZeroExt.snd h1
    exact hχw h3
  · rw [← hF' R w ((hreg R w).2 ⟨h1, h2⟩), WordFunction.app_formSection, N.value_eq_operator]

end HopfAlgebra.CellDatum
