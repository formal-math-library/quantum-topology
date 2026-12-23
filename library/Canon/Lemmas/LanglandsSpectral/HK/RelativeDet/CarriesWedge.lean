import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.TopExact

/-!
# Maps of top exterior powers along two surjections with identified kernels

Given surjections `q₀ : M₀ → M₀''` and `q₁ : M₁ → M₁''` of finite projective modules of ranks
`n + m` and `n` and an identification of their kernels, a map of the `n`th exterior powers of the
targets corresponds to exactly one map of the top exterior powers of the sources, the two
commuting with wedging by vectors of the kernels, and conversely.

## Main results

* `LanglandsSpectral.existsUnique_carriesWedge_down`,
  `LanglandsSpectral.existsUnique_carriesWedge_up`.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M₀ M₁ M₀'' M₁'' : Type u} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀''] [Module R M₀''] [AddCommGroup M₁'']
  [Module R M₁''] {n m : ℕ}

/-- The map `ψ` carries the vectors `x` wedged with kernel vectors to what `φ` relates to `x`,
wedged with the identified kernel vectors. -/
def CarriesWedge (q₀ : M₀ →ₗ[R] M₀'') (q₁ : M₁ →ₗ[R] M₁'')
    (ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁) (φ : ⋀[R]^n M₀'' →ₗ[R] ⋀[R]^n M₁'')
    (ψ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁) : Prop :=
  ∀ (x : ⋀[R]^n M₀) (y : ⋀[R]^n M₁) (w : Fin m → LinearMap.ker q₀),
    φ (exteriorPower.map n q₀ x) = exteriorPower.map n q₁ y →
      ψ (wedgeRight n (fun i => (w i : M₀)) x) = wedgeRight n (fun i => (ε (w i) : M₁)) y

variable [Module.Finite R M₀] [Module.Projective R M₀] [Module.Finite R M₁] [Module.Projective R M₁]
  [Module.Finite R M₀''] [Module.Projective R M₀''] [Module.Finite R M₁'']
    [Module.Projective R M₁'']
  {q₀ : M₀ →ₗ[R] M₀''} {q₁ : M₁ →ₗ[R] M₁''} (hq₀ : Function.Surjective q₀)
  (hq₁ : Function.Surjective q₁) (ε : LinearMap.ker q₀ ≃ₗ[R] LinearMap.ker q₁)
  (h₀ : ∀ p, Module.rankAtStalk (R := R) M₀ p = n + m)
  (h₁ : ∀ p, Module.rankAtStalk (R := R) M₁ p = n + m)
  (h₀'' : ∀ p, Module.rankAtStalk (R := R) M₀'' p = n)
  (h₁'' : ∀ p, Module.rankAtStalk (R := R) M₁'' p = n)

include hq₀ hq₁ h₀ h₁ h₀'' h₁'' in
/-- A map of the exterior powers of the targets determines one of those of the sources. -/
theorem existsUnique_carriesWedge_down (φ : ⋀[R]^n M₀'' →ₗ[R] ⋀[R]^n M₁'') :
    ∃! ψ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁, CarriesWedge q₀ q₁ ε φ ψ := by
  obtain ⟨⟨_, _⟩, hP⟩ := kerRank hq₀ h₀ h₀''
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q₀ LinearMap.id hq₀
  obtain ⟨σ₁, hσ₁⟩ := Module.projective_lifting_property q₁ LinearMap.id hq₁
  have hσ₁' : ∀ z, exteriorPower.map n q₁ (exteriorPower.map n σ₁ z) = z := fun z => by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hσ₁, exteriorPower.map_id,
      LinearMap.id_apply]
  let r : M₀ →ₗ[R] LinearMap.ker q₀ := (LinearMap.id - σ ∘ₗ q₀).codRestrict _ fun x => by
    simp [show ∀ y, q₀ (σ y) = y from LinearMap.congr_fun hσ]
  have hr : ∀ y : LinearMap.ker q₀, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  obtain ⟨a, v, f, hvf⟩ := exists_topFrame h₀''
  obtain ⟨b, u, g, hug⟩ := exists_topFrame hP
  let ψ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁ := ∑ i : Fin a × Fin b,
    (pairingDual R M₀ (n + m) (ιMulti R (n + m)
      (Fin.append (fun j => f i.1 j ∘ₗ q₀) fun j => g i.2 j ∘ₗ r))).smulRight
        (wedgeRight n (fun k => (ε (u i.2 k) : M₁))
          (exteriorPower.map n σ₁ (φ (ιMulti R n (v i.1)))))
  have key : ∀ (x : ⋀[R]^n M₀) (w : Fin m → LinearMap.ker q₀),
      ψ (wedgeRight n (fun i => (w i : M₀)) x) = wedgeRight n (fun i => (ε (w i) : M₁))
        (exteriorPower.map n σ₁ (φ (exteriorPower.map n q₀ x))) := by
    intro x w
    have hwu : ∑ t, pairingDual R (LinearMap.ker q₀) m (ιMulti R m (g t)) (ιMulti R m w) •
        ιMulti R m (fun k => (ε (u t k) : M₁)) = ιMulti R m fun k => (ε (w k) : M₁) := by
      have := congrArg (exteriorPower.map m ((LinearMap.ker q₁).subtype ∘ₗ ε.toLinearMap))
        (sum_pairingDual_smul hP u g hug (ιMulti R m w))
      simpa only [map_sum, map_smul, map_apply_ιMulti] using! this
    let c : Fin b → R := fun t =>
      pairingDual R (LinearMap.ker q₀) m (ιMulti R m (g t)) (ιMulti R m w)
    let d : Fin a → R := fun s =>
      pairingDual R M₀'' n (ιMulti R n (f s)) (exteriorPower.map n q₀ x)
    let X : Fin a → ⋀[R]^n M₁ := fun s => exteriorPower.map n σ₁ (φ (ιMulti R n (v s)))
    have hψ : ψ (wedgeRight n (fun i => (w i : M₀)) x) =
        ∑ s, ∑ t, (d s * c t) • wedgeRight n (fun k => (ε (u t k) : M₁)) (X s) := by
      refine (LinearMap.sum_apply _ _ _).trans ((Fintype.sum_prod_type _).trans ?_)
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      refine (LinearMap.smulRight_apply _ _ _).trans (congrArg (· • _) ?_)
      refine (pairingDual_append_wedgeRight r (f s) (g t) x w).trans (congrArg (d s * ·) ?_)
      simp only [c, hr, pairingDual_ιMulti_ιMulti]
    have hX : ∑ s, d s • X s = exteriorPower.map n σ₁ (φ (exteriorPower.map n q₀ x)) := by
      conv_rhs => rw [← sum_pairingDual_smul h₀'' v f hvf (exteriorPower.map n q₀ x)]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [map_smul, map_smul]
    rw [hψ, ← hX, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Finset.sum_congr rfl fun t _ => mul_smul (d s) (c t) _, ← Finset.smul_sum,
      sum_smul_wedgeRight c _ _ hwu]
  refine ⟨ψ, fun x y w h => ?_, fun ψ' hψ' => ?_⟩
  · rw [key, h]
    exact wedgeRight_eq_of_map_eq hq₁ h₁ h₁'' (hσ₁' _) fun i => LinearMap.mem_ker.1 (ε (w i)).2
  · refine LinearMap.ext_on (span_wedgeRight hq₀ h₀ h₀'') ?_
    rintro _ ⟨⟨x, w⟩, rfl⟩
    exact (hψ' x _ w (hσ₁' _).symm).trans (key x w).symm

include hq₀ hq₁ h₀ h₁ h₀'' h₁'' in
/-- A map of the exterior powers of the sources comes from exactly one of those of the targets. -/
theorem existsUnique_carriesWedge_up (ψ : ⋀[R]^(n + m) M₀ →ₗ[R] ⋀[R]^(n + m) M₁) :
    ∃! φ : ⋀[R]^n M₀'' →ₗ[R] ⋀[R]^n M₁'', CarriesWedge q₀ q₁ ε φ ψ := by
  obtain ⟨⟨_, _⟩, hP₀⟩ := kerRank hq₀ h₀ h₀''
  obtain ⟨⟨_, _⟩, hP₁⟩ := kerRank hq₁ h₁ h₁''
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q₀ LinearMap.id hq₀
  obtain ⟨σ₁, hσ₁⟩ := Module.projective_lifting_property q₁ LinearMap.id hq₁
  have hσ' : ∀ z, exteriorPower.map n q₀ (exteriorPower.map n σ z) = z := fun z => by
    rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hσ, exteriorPower.map_id,
      LinearMap.id_apply]
  let r : M₁ →ₗ[R] LinearMap.ker q₁ := (LinearMap.id - σ₁ ∘ₗ q₁).codRestrict _ fun x => by
    simp [show ∀ y, q₁ (σ₁ y) = y from LinearMap.congr_fun hσ₁]
  have hr : ∀ y : LinearMap.ker q₁, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  obtain ⟨a, v, f, hvf⟩ := exists_topFrame h₁''
  obtain ⟨b, u, g, hug⟩ := exists_topFrame hP₀
  let g₁ : Fin b → Fin m → Module.Dual R (LinearMap.ker q₁) := fun t j =>
    g t j ∘ₗ ε.symm.toLinearMap
  let u₁ : Fin b → Fin m → LinearMap.ker q₁ := fun t => ε ∘ u t
  have hug₁ : ∑ t, pairingDual R (LinearMap.ker q₁) m (ιMulti R m (g₁ t))
    (ιMulti R m (u₁ t)) = 1 := by
    simpa [g₁, u₁, pairingDual_ιMulti_ιMulti] using hug
  let Φ : Fin a × Fin b → Module.Dual R (⋀[R]^(n + m) M₁) := fun i =>
    pairingDual R M₁ (n + m) (ιMulti R (n + m)
      (Fin.append (fun j => f i.1 j ∘ₗ q₁) fun j => g₁ i.2 j ∘ₗ r))
  let d : Fin b → Fin b → R := fun t' t =>
    pairingDual R (LinearMap.ker q₀) m (ιMulti R m (g t')) (ιMulti R m (u t))
  let φ : ⋀[R]^n M₀'' →ₗ[R] ⋀[R]^n M₁'' := ∑ i : Fin a × Fin b, ∑ t',
    (d t' i.2 • (Φ i ∘ₗ ψ ∘ₗ wedgeRight n (fun k => (u t' k : M₀)) ∘ₗ
      exteriorPower.map n σ)).smulRight (ιMulti R n (v i.1))
  have hdown : CarriesWedge q₀ q₁ ε φ ψ := by
    intro x y w h
    have hw : ∑ t', pairingDual R (LinearMap.ker q₀) m (ιMulti R m (g t')) (ιMulti R m w) •
        ιMulti R m (fun k => (u t' k : M₀)) = ιMulti R m fun k => (w k : M₀) := by
      have := congrArg (exteriorPower.map m (LinearMap.ker q₀).subtype)
        (sum_pairingDual_smul hP₀ u g hug (ιMulti R m w))
      simpa only [map_sum, map_smul, map_apply_ιMulti] using! this
    have hflip : ∀ (t' t : Fin b) (z : ⋀[R]^n M₁),
        pairingDual R (LinearMap.ker q₀) m (ιMulti R m (g t')) (ιMulti R m w) •
            wedgeRight n (fun k => (u₁ t k : M₁)) z =
          d t' t • wedgeRight n (fun k => (ε (w k) : M₁)) z := by
      intro t' t z
      have := congrArg (exteriorPower.map m ((LinearMap.ker q₁).subtype ∘ₗ ε.toLinearMap))
        (pairingDual_smul_eq hP₀ (g t') (ιMulti R m w) (ιMulti R m (u t)))
      simp only [map_smul, map_apply_ιMulti] at this
      exact Subtype.ext ((mul_smul_comm _ _ _).symm.trans
        ((congrArg ((z : ExteriorAlgebra R M₁) * ·) (congrArg Subtype.val this)).trans
          (mul_smul_comm _ _ _)))
    have hy : wedgeRight n (fun k => (ε (w k) : M₁))
        (exteriorPower.map n σ₁ (φ (exteriorPower.map n q₀ x))) =
          wedgeRight n (fun k => (ε (w k) : M₁)) y := by
      rw [h]
      refine wedgeRight_eq_of_map_eq hq₁ h₁ h₁'' ?_ fun i => LinearMap.mem_ker.1 (ε (w i)).2
      rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, hσ₁, exteriorPower.map_id,
        LinearMap.id_apply]
    rw [← sum_smul_wedgeRight _ _ _ hw x, map_sum, ← hy]
    simp only [map_smul, φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_sum, smul_eq_mul, mul_comm (d _ _), mul_smul, ← hflip]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    conv_lhs => rw [← sum_splitFrame_smul h₁ (LinearMap.congr_fun hσ₁) hr v f hvf u₁ g₁ hug₁
      (ψ (wedgeRight n (fun k => (u t' k : M₀)) x)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wedgeRight_eq_of_map_eq hq₀ h₀ h₀'' (hσ' (exteriorPower.map n q₀ x))
      fun k => LinearMap.mem_ker.1 (u t' k).2]
    exact smul_comm _ _ _
  refine ⟨φ, hdown, fun φ' hφ' => ?_⟩
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective hq₀ z
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective hq₁ (φ (exteriorPower.map n q₀ x))
  obtain ⟨y', hy'⟩ := exteriorPower.map_surjective hq₁ (φ' (exteriorPower.map n q₀ x))
  rw [← hy, ← hy', ← sub_eq_zero, ← map_sub]
  refine map_eq_zero_of_wedgeRight_eq_zero hq₁ h₁ h₁'' (Submodule.span_univ (R := R)) fun w _ => ?_
  have h := hdown x y (fun i => ε.symm (w i)) hy.symm
  have h' := hφ' x y' (fun i => ε.symm (w i)) hy'.symm
  simp only [LinearEquiv.apply_symm_apply] at h h'
  rw [map_sub, ← h, ← h', sub_self]

end LanglandsSpectral
