import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Braiding

/-!
# The braid isomorphisms of internal fusion

A quasi-Hamiltonian space `M` for `G × G × G'` with moment map `(Φ₁, Φ₂, Φ₃)` can be fused in two
orders. Moving a point by `Φ₁ x` in the second copy of `G`, or by the inverse of `Φ₂ x` in the
first copy, carries one fused space to the other.

## Main results

* `FurtherTheory.QuasiHamiltonian.exists_internalBraid`: the map `x ↦ (1, Φ₁ x, 1) • x`.
* `FurtherTheory.QuasiHamiltonian.exists_internalBraid'`: the map `x ↦ ((Φ₂ x)⁻¹, 1, 1) • x`.
-/

open Function LieGroup
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace FurtherTheory.QuasiHamiltonian

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {m : OrthogonalStructure I G}
  {E' H' G' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace G'] [ChartedSpace H' G']
  [Group G'] [LieGroup I' ∞ G'] {m' : OrthogonalStructure I' G'}
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction (G × G × G') M] {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
  {Φ₁ Φ₂ : M → G} {Φ₃ : M → G'}

/-- **The braid isomorphism** `x ↦ (1, Φ₁ x, 1) • x` of internal fusion: an equivariant
diffeomorphism that carries the form and the moment map of the fusion in the order `1, 2` to those
in the order `2, 1`. -/
theorem exists_internalBraid
    (h : IsQuasiHamiltonian J (m.prod (m.prod m')) σ fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) :
    ∃ R : M ≃ₘ⟮J, J⟯ M, (∀ x, R x = ((1 : G), Φ₁ x, (1 : G')) • x) ∧
      (∀ (g : G) (k : G') (x : M), R ((g, g, k) • x) = (g, g, k) • R x) ∧
      Manifold.pullback J J R (m.fusionForm J σ Φ₂ Φ₁) = m.fusionForm J σ Φ₁ Φ₂ ∧
      (∀ x, Φ₂ (R x) * Φ₁ (R x) = Φ₁ x * Φ₂ x) ∧ ∀ x, Φ₃ (R x) = Φ₃ x := by
  have := h.contMDiffSMul
  have h₁ : ContMDiff J I ∞ Φ₁ := contMDiff_fst.comp h.contMDiff_momentMap
  have h₂ : ContMDiff J I ∞ Φ₂ := contMDiff_fst.comp (contMDiff_snd.comp h.contMDiff_momentMap)
  have h₃ : ContMDiff J I' ∞ Φ₃ := contMDiff_snd.comp (contMDiff_snd.comp h.contMDiff_momentMap)
  have d₁ := h₁.mdifferentiable (by simp)
  have d₂ := h₂.mdifferentiable (by simp)
  have d₃ := h₃.mdifferentiable (by simp)
  have v₁ : ∀ (k : G × G × G') x, Φ₁ (k • x) = k.1 * Φ₁ x * k.1⁻¹ := fun k x =>
    congrArg Prod.fst (h.momentMap_smul k x)
  have v₂ : ∀ (k : G × G × G') x, Φ₂ (k • x) = k.2.1 * Φ₂ x * k.2.1⁻¹ := fun k x =>
    congrArg (fun z : G × G × G' => z.2.1) (h.momentMap_smul k x)
  have v₃ : ∀ (k : G × G × G') x, Φ₃ (k • x) = k.2.2 * Φ₃ x * k.2.2⁻¹ := fun k x =>
    congrArg (fun z : G × G × G' => z.2.2) (h.momentMap_smul k x)
  let g : M → G × G × G' := fun x => (1, Φ₁ x, 1)
  have hg : ContMDiff J (I.prod (I.prod I')) ∞ g :=
    contMDiff_const.prodMk (h₁.prodMk contMDiff_const)
  have hΦ₁ : ∀ x, Φ₁ (g x • x) = Φ₁ x := fun x => by simp [v₁, g]
  have hΦ₁' : ∀ x, Φ₁ ((g x)⁻¹ • x) = Φ₁ x := fun x => by simp [v₁, g]
  let R : M ≃ₘ⟮J, J⟯ M :=
    ⟨⟨fun x => g x • x, fun x => (g x)⁻¹ • x,
      fun x => by
        show (g (g x • x))⁻¹ • g x • x = x
        rw [show g (g x • x) = g x from congrArg (fun k : G => ((1 : G), k, (1 : G'))) (hΦ₁ x),
          inv_smul_smul],
      fun x => by
        show g ((g x)⁻¹ • x) • (g x)⁻¹ • x = x
        rw [show g ((g x)⁻¹ • x) = g x from congrArg (fun k : G => ((1 : G), k, (1 : G'))) (hΦ₁' x),
          smul_inv_smul]⟩,
      hg.smul (I := I.prod (I.prod I')) contMDiff_id,
      hg.inv.smul (I := I.prod (I.prod I')) contMDiff_id⟩
  refine ⟨R, fun x => rfl, fun k k' x => ?_, eq_of_toBilin_eq fun x u w => ?_, fun x => ?_,
    fun x => ?_⟩
  · show g ((k, k, k') • x) • (k, k, k') • x = (k, k, k') • g x • x
    rw [smul_smul, smul_smul]
    refine congrArg (· • x) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [g, v₁]
  · have hRd : MDifferentiableAt J J R x := R.contMDiff.mdifferentiable (by simp) x
    have ha₁ : ∀ t, momentDeriv I J Φ₁ (R x) (mfderiv J J R x t) = momentDeriv I J Φ₁ x t :=
      fun t => by
        rw [← momentDeriv_comp (d₁ _) hRd, show Φ₁ ∘ R = Φ₁ from funext hΦ₁]
    have ha₂ : ∀ t, momentDeriv I J Φ₂ (R x) (mfderiv J J R x t) =
        adjointEquiv I (Φ₁ x) ((adjointEquiv I (Φ₂ x)).symm (momentDeriv I J Φ₁ x t) -
          momentDeriv I J Φ₁ x t + momentDeriv I J Φ₂ x t) := fun t => by
      have h12 : MDifferentiableAt J I (fun q => Φ₁ q * Φ₂ q) x :=
        ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x ((d₁ x).prodMk (d₂ x))
      have hi : MDifferentiableAt J I (fun q => (Φ₁ q)⁻¹) x :=
        ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp x (d₁ x)
      have key : ∀ (k : G) (c c' e : E), (adjointEquiv I k⁻¹).symm (c + c') + -adjointEquiv I k e =
          adjointEquiv I k (c - e + c') := fun k c c' e => by
        rw [adjointEquiv_symm_apply, inv_inv, ← adjointEquiv_apply, map_add, map_add, map_sub]
        abel
      rw [← momentDeriv_comp (d₂ _) hRd, show Φ₂ ∘ R = fun q => Φ₁ q * Φ₂ q * (Φ₁ q)⁻¹ from
        funext fun q => v₂ (g q) q, momentDeriv_mul h12 hi, momentDeriv_mul (d₁ x) (d₂ x),
        momentDeriv_inv (d₁ x)]
      exact key _ _ _ _
    have hγ : ∀ t, momentDeriv (I.prod (I.prod I')) J g x t =
        ((0 : E), momentDeriv I J Φ₁ x t, (0 : E')) := fun t => by
      rw [momentDeriv_prodMk mdifferentiableAt_const ((d₁ x).prodMk mdifferentiableAt_const),
        momentDeriv_prodMk (d₁ x) mdifferentiableAt_const, momentDeriv_const, momentDeriv_const]
    have hα : ∀ t, momentDeriv (I.prod (I.prod I')) J
        ((fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) ∘ fun z : M => z) x t =
        (momentDeriv I J Φ₁ x t, momentDeriv I J Φ₂ x t, momentDeriv I' J Φ₃ x t) := fun t => by
      show momentDeriv (I.prod (I.prod I')) J (fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) x t = _
      rw [momentDeriv_prodMk (d₁ x) ((d₂ x).prodMk (d₃ x)), momentDeriv_prodMk (d₂ x) (d₃ x)]
    have hsymm : ∀ (k : G × G × G') (X : E × E × E'), (adjointEquiv (I.prod (I.prod I')) k).symm X =
        ((adjointEquiv I k.1).symm X.1, (adjointEquiv I k.2.1).symm X.2.1,
          (adjointEquiv I' k.2.2).symm X.2.2) := fun k X => by
      rw [LinearEquiv.symm_apply_eq, adjointEquiv_prod, adjointEquiv_prod]
      simp only [LinearEquiv.apply_symm_apply]
    have hs := h.toBilin_mfderiv_smul (g := g) (f := fun z => z) (hg.mdifferentiable (by simp) x)
      mdifferentiableAt_id u w
    rw [hγ, hγ, hα, hα, hsymm, show (fun z : M => z) = id from rfl, mfderiv_id] at hs
    simp only [adjointEquiv_prod, OrthogonalStructure.bilin_prod, Prod.mk_add_mk, map_zero,
      LinearMap.zero_apply, zero_add, add_zero] at hs
    rw [pullback_toBilin, fusionForm_toBilin, fusionForm_toBilin, ha₁, ha₁, ha₂, ha₂,
      show Φ₁ (R x) = Φ₁ x from hΦ₁ x, m.bilin_adjointEquiv, m.bilin_adjointEquiv]
    refine (congrArg (· + _) hs).trans ?_
    have hQ : ∀ a b, m.bilin ((adjointEquiv I (Φ₂ x)).symm a) b =
        m.bilin a (adjointEquiv I (Φ₂ x) b) := fun a b => by
      rw [← m.bilin_adjointEquiv (Φ₂ x) _ b, LinearEquiv.apply_symm_apply]
    set α := momentDeriv I J Φ₁ x u
    set α' := momentDeriv I J Φ₁ x w
    set β := momentDeriv I J Φ₂ x u
    set β' := momentDeriv I J Φ₂ x w
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [hQ, hQ, m.bilin_comm α ((adjointEquiv I (Φ₂ x)).symm α'), hQ, m.bilin_comm β α',
      m.bilin_comm β' α, m.bilin_comm α α']
    simp only [ContinuousLinearMap.id_apply]
    ring
  · show Φ₂ (g x • x) * Φ₁ (g x • x) = _
    rw [hΦ₁, v₂]
    simp [g]
  · show Φ₃ (g x • x) = _
    simp [v₃, g]

/-- **The other braid isomorphism** `x ↦ ((Φ₂ x)⁻¹, 1, 1) • x` of internal fusion, with the same
properties. -/
theorem exists_internalBraid'
    (h : IsQuasiHamiltonian J (m.prod (m.prod m')) σ fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) :
    ∃ R : M ≃ₘ⟮J, J⟯ M, (∀ x, R x = ((Φ₂ x)⁻¹, (1 : G), (1 : G')) • x) ∧
      (∀ (g : G) (k : G') (x : M), R ((g, g, k) • x) = (g, g, k) • R x) ∧
      Manifold.pullback J J R (m.fusionForm J σ Φ₂ Φ₁) = m.fusionForm J σ Φ₁ Φ₂ ∧
      (∀ x, Φ₂ (R x) * Φ₁ (R x) = Φ₁ x * Φ₂ x) ∧ ∀ x, Φ₃ (R x) = Φ₃ x := by
  have := h.contMDiffSMul
  have h₁ : ContMDiff J I ∞ Φ₁ := contMDiff_fst.comp h.contMDiff_momentMap
  have h₂ : ContMDiff J I ∞ Φ₂ := contMDiff_fst.comp (contMDiff_snd.comp h.contMDiff_momentMap)
  have h₃ : ContMDiff J I' ∞ Φ₃ := contMDiff_snd.comp (contMDiff_snd.comp h.contMDiff_momentMap)
  have d₁ := h₁.mdifferentiable (by simp)
  have d₂ := h₂.mdifferentiable (by simp)
  have d₃ := h₃.mdifferentiable (by simp)
  have v₁ : ∀ (k : G × G × G') x, Φ₁ (k • x) = k.1 * Φ₁ x * k.1⁻¹ := fun k x =>
    congrArg Prod.fst (h.momentMap_smul k x)
  have v₂ : ∀ (k : G × G × G') x, Φ₂ (k • x) = k.2.1 * Φ₂ x * k.2.1⁻¹ := fun k x =>
    congrArg (fun z : G × G × G' => z.2.1) (h.momentMap_smul k x)
  have v₃ : ∀ (k : G × G × G') x, Φ₃ (k • x) = k.2.2 * Φ₃ x * k.2.2⁻¹ := fun k x =>
    congrArg (fun z : G × G × G' => z.2.2) (h.momentMap_smul k x)
  let g : M → G × G × G' := fun x => ((Φ₂ x)⁻¹, 1, 1)
  have hg : ContMDiff J (I.prod (I.prod I')) ∞ g :=
    h₂.inv.prodMk (contMDiff_const.prodMk contMDiff_const)
  have hΦ₂ : ∀ x, Φ₂ (g x • x) = Φ₂ x := fun x => by simp [v₂, g]
  have hΦ₂' : ∀ x, Φ₂ ((g x)⁻¹ • x) = Φ₂ x := fun x => by simp [v₂, g]
  let R : M ≃ₘ⟮J, J⟯ M :=
    ⟨⟨fun x => g x • x, fun x => (g x)⁻¹ • x,
      fun x => by
        show (g (g x • x))⁻¹ • g x • x = x
        rw [show g (g x • x) = g x from congrArg (fun k : G => (k⁻¹, (1 : G), (1 : G'))) (hΦ₂ x),
          inv_smul_smul],
      fun x => by
        show g ((g x)⁻¹ • x) • (g x)⁻¹ • x = x
        rw [show g ((g x)⁻¹ • x) = g x from
          congrArg (fun k : G => (k⁻¹, (1 : G), (1 : G'))) (hΦ₂' x), smul_inv_smul]⟩,
      hg.smul (I := I.prod (I.prod I')) contMDiff_id,
      hg.inv.smul (I := I.prod (I.prod I')) contMDiff_id⟩
  refine ⟨R, fun x => rfl, fun k k' x => ?_, eq_of_toBilin_eq fun x u w => ?_, fun x => ?_,
    fun x => ?_⟩
  · show g ((k, k, k') • x) • (k, k, k') • x = (k, k, k') • g x • x
    rw [smul_smul, smul_smul]
    refine congrArg (· • x) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [g, v₂, mul_assoc]
  · have hRd : MDifferentiableAt J J R x := R.contMDiff.mdifferentiable (by simp) x
    have hi : MDifferentiableAt J I (fun q => (Φ₂ q)⁻¹) x :=
      ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp x (d₂ x)
    have ha₂ : ∀ t, momentDeriv I J Φ₂ (R x) (mfderiv J J R x t) = momentDeriv I J Φ₂ x t :=
      fun t => by
        rw [← momentDeriv_comp (d₂ _) hRd, show Φ₂ ∘ R = Φ₂ from funext hΦ₂]
    have hΦ₁ : ∀ q, Φ₁ (R q) = (Φ₂ q)⁻¹ * Φ₁ q * Φ₂ q := fun q =>
      (v₁ (g q) q).trans (congrArg (_ * ·) (inv_inv (Φ₂ q)))
    have ha₁ : ∀ t, momentDeriv I J Φ₁ (R x) (mfderiv J J R x t) =
        (adjointEquiv I (Φ₂ x)).symm ((adjointEquiv I (Φ₁ x)).symm
          (-adjointEquiv I (Φ₂ x) (momentDeriv I J Φ₂ x t)) + momentDeriv I J Φ₁ x t) +
            momentDeriv I J Φ₂ x t := fun t => by
      have h21 : MDifferentiableAt J I (fun q => (Φ₂ q)⁻¹ * Φ₁ q) x :=
        ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x (hi.prodMk (d₁ x))
      rw [← momentDeriv_comp (d₁ _) hRd, show Φ₁ ∘ R = fun q => (Φ₂ q)⁻¹ * Φ₁ q * Φ₂ q from
        funext hΦ₁, momentDeriv_mul h21 (d₂ x), momentDeriv_mul hi (d₁ x), momentDeriv_inv (d₂ x)]
    have hγ : ∀ t, momentDeriv (I.prod (I.prod I')) J g x t =
        (-adjointEquiv I (Φ₂ x) (momentDeriv I J Φ₂ x t), (0 : E), (0 : E')) := fun t => by
      rw [momentDeriv_prodMk hi (mdifferentiableAt_const.prodMk mdifferentiableAt_const),
        momentDeriv_prodMk mdifferentiableAt_const mdifferentiableAt_const, momentDeriv_const,
        momentDeriv_const, momentDeriv_inv (d₂ x)]
    have hα : ∀ t, momentDeriv (I.prod (I.prod I')) J
        ((fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) ∘ fun z : M => z) x t =
        (momentDeriv I J Φ₁ x t, momentDeriv I J Φ₂ x t, momentDeriv I' J Φ₃ x t) := fun t => by
      show momentDeriv (I.prod (I.prod I')) J (fun x => (Φ₁ x, Φ₂ x, Φ₃ x)) x t = _
      rw [momentDeriv_prodMk (d₁ x) ((d₂ x).prodMk (d₃ x)), momentDeriv_prodMk (d₂ x) (d₃ x)]
    have hsymm : ∀ (k : G × G × G') (X : E × E × E'), (adjointEquiv (I.prod (I.prod I')) k).symm X =
        ((adjointEquiv I k.1).symm X.1, (adjointEquiv I k.2.1).symm X.2.1,
          (adjointEquiv I' k.2.2).symm X.2.2) := fun k X => by
      rw [LinearEquiv.symm_apply_eq, adjointEquiv_prod, adjointEquiv_prod]
      simp only [LinearEquiv.apply_symm_apply]
    have hs := h.toBilin_mfderiv_smul (g := g) (f := fun z => z) (hg.mdifferentiable (by simp) x)
      mdifferentiableAt_id u w
    rw [hγ, hγ, hα, hα, hsymm, show (fun z : M => z) = id from rfl, mfderiv_id] at hs
    simp only [adjointEquiv_prod, OrthogonalStructure.bilin_prod, Prod.mk_add_mk, map_zero,
      LinearMap.zero_apply, add_zero] at hs
    have hA : ∀ e : E, adjointEquiv I (Φ₁ (R x)) e = (adjointEquiv I (Φ₂ x)).symm
        (adjointEquiv I (Φ₁ x) (adjointEquiv I (Φ₂ x) e)) := fun e => by
      rw [hΦ₁, adjointEquiv_symm_apply]
      exact (adjointRep_mul _ _ _).trans (adjointRep_mul _ _ _)
    rw [pullback_toBilin, fusionForm_toBilin, fusionForm_toBilin, ha₁, ha₁, ha₂, ha₂, hA, hA]
    refine (congrArg (· + _) hs).trans ?_
    have hP : ∀ a b, m.bilin a ((adjointEquiv I (Φ₂ x)).symm b) =
        m.bilin (adjointEquiv I (Φ₂ x) a) b := fun a b => by
      rw [← m.bilin_adjointEquiv (Φ₂ x) a, LinearEquiv.apply_symm_apply]
    have hQ : ∀ a b, m.bilin a ((adjointEquiv I (Φ₁ x)).symm b) =
        m.bilin b (adjointEquiv I (Φ₁ x) a) := fun a b => by
      rw [← m.bilin_adjointEquiv (Φ₁ x) a, LinearEquiv.apply_symm_apply, m.bilin_comm]
    set α := momentDeriv I J Φ₁ x u
    set α' := momentDeriv I J Φ₁ x w
    set β := momentDeriv I J Φ₂ x u
    set β' := momentDeriv I J Φ₂ x w
    simp only [map_add, map_neg, LinearMap.neg_apply, hP, hQ, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.id_apply]
    rw [m.bilin_comm α' (adjointEquiv I (Φ₂ x) β), m.bilin_comm α (adjointEquiv I (Φ₂ x) β')]
    linear_combination (-(2 : ℝ)⁻¹) *
      m.bilin_comm (adjointEquiv I (Φ₂ x) β) (adjointEquiv I (Φ₂ x) β')
  · show Φ₂ (g x • x) * Φ₁ (g x • x) = _
    rw [hΦ₂, v₁]
    simp [g, mul_assoc]
  · show Φ₃ (g x • x) = _
    simp [v₃, g]

end FurtherTheory.QuasiHamiltonian
