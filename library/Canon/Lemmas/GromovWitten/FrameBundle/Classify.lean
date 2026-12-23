/-
Maps of orbibundles to the tautological orbibundle.
-/
import Canon.Lemmas.GromovWitten.FrameBundle.Limit
import Canon.FurtherNotions.ChernClass
import Mathlib.Topology.LocalAtTarget

/-!
# Maps to the tautological orbibundle

Let `p : V → B` be a complex vector bundle over an orbifold, and let `L : V → W` be continuous and
linear on the fibres, both up to a finite group that acts on `W`.  Over the part of `B` where `L` is
injective on the fibres, it is a map to the tautological orbibundle of subspaces of `W`.

## Main definitions

* `GromovWitten.IsFormFamily`: maps that are continuous and linear up to the group.

## Main results

* `GromovWitten.IsFormFamily.exists_classifyingMap`.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

variable {V B W Γ : Type} [TopologicalSpace V] [TopologicalSpace B] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [Group Γ] (ρ : Γ →* (W ≃L[ℂ] W)) {p : C(V, B)} {r : ℕ} {ι : Type}
  {U : ι → Type} [∀ b, TopologicalSpace (U b)] {φ : ∀ b, C(U b, B)}
  (ψ : ∀ b, C(U b × (Fin r → ℂ), V))

/-- The map `L : V → W` is continuous up to a group, and linear on the fibres of the charts of a
complex vector bundle, up to the group. -/
structure IsFormFamily (L : V → W) : Prop where
  eventually : ∀ x, ∀ N ∈ 𝓝 (L x), ∀ᶠ x' in 𝓝 x, ∃ γ, ρ γ (L x') ∈ N
  linear : ∀ b u, ∃ F : (Fin r → ℂ) →L[ℂ] W, ∀ y, ∃ γ, ρ γ (L (ψ b (u, y))) = F y

/-- A linear map that is another one up to a finite group at each vector is so with one element of
the group. -/
theorem exists_forall_rho_eq [Finite Γ] {F F' : (Fin r → ℂ) →L[ℂ] W}
    (h : ∀ y, ∃ γ, ρ γ (F y) = F' y) : ∃ γ, ∀ y, ρ γ (F y) = F' y := by
  let S : Γ → Submodule ℂ (Fin r → ℂ) := fun γ =>
    LinearMap.ker ((ρ γ : W →L[ℂ] W).comp F - F').toLinearMap
  obtain ⟨γ, hγ⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := S)
    (eq_univ_of_forall fun y => mem_iUnion.2 ((h y).imp fun _ => sub_eq_zero.2))
  exact ⟨γ, fun y => sub_eq_zero.1 (hγ ▸ Submodule.mem_top : y ∈ S γ)⟩

namespace IsFormFamily

variable {ρ ψ} {L : V → W} (hL : IsFormFamily ρ ψ L)

/-- The linear map on a fibre of a chart. -/
def fibreMap (b : ι) (u : U b) : (Fin r → ℂ) →L[ℂ] W :=
  (hL.linear b u).choose

theorem exists_rho_eq (b : ι) (u : U b) (y : Fin r → ℂ) :
    ∃ γ, ρ γ (L (ψ b (u, y))) = hL.fibreMap b u y :=
  (hL.linear b u).choose_spec y

/-- The values of the linear map on a fibre are near each other up to the group. -/
theorem eventually_fibreMap {b : ι} {u : U b} {y : Fin r → ℂ} {N : Set W}
    (hN : N ∈ 𝓝 (hL.fibreMap b u y)) : ∀ᶠ u' in 𝓝 u, ∃ γ, ρ γ (hL.fibreMap b u' y) ∈ N := by
  obtain ⟨γ, hγ⟩ := hL.exists_rho_eq b u y
  rw [← hγ] at hN
  have h1 : ContinuousAt (fun u' => ψ b (u', y)) u := by fun_prop
  filter_upwards [h1.eventually (hL.eventually _ _ ((ρ γ).continuous.continuousAt.preimage_mem_nhds
    hN))] with u' ⟨γ', h⟩
  obtain ⟨δ, hδ⟩ := hL.exists_rho_eq b u' y
  refine ⟨γ * (γ' * δ⁻¹), mem_of_eq_of_mem (s := N) ?_ h⟩
  rw [← hδ, map_mul, map_mul, map_inv]
  exact congrArg (fun z => ρ γ (ρ γ' z)) ((ρ δ).symm_apply_apply _)

variable [Finite Γ]

/-- The linear maps on a fibre in two charts. -/
theorem exists_rho_fibreMap {b b' : ι} {u : U b} {u' : U b'}
    {A : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)} (hA : ∀ y, ψ b (u, y) = ψ b' (u', A y)) :
    ∃ γ, ∀ y, ρ γ (hL.fibreMap b u y) = hL.fibreMap b' u' (A y) := by
  refine exists_forall_rho_eq (F' := (hL.fibreMap b' u').comp A) ρ fun y => ?_
  obtain ⟨γ, hγ⟩ := hL.exists_rho_eq b u y
  obtain ⟨γ', hγ'⟩ := hL.exists_rho_eq b' u' (A y)
  refine ⟨γ' * γ⁻¹, ?_⟩
  rw [← hγ, map_mul, map_inv]
  refine (congrArg (ρ γ') ((ρ γ).symm_apply_apply _)).trans ?_
  rw [hA]
  exact hγ'

section Chart

variable [MulAction ℂ V]

/-- The action of the group of a chart on the coordinates, as linear equivalences. -/
theorem exists_equiv_rho {G : Type*} [Group G] (σ : G →* Module.End ℂ (Fin r → ℂ)) (g : G) :
    ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, A y = σ g y :=
  ⟨.ofLinearMap (σ g) (σ g⁻¹) ((map_mul σ _ _).symm.trans (by rw [mul_inv_cancel, map_one]; rfl))
    ((map_mul σ _ _).symm.trans (by rw [inv_mul_cancel, map_one]; rfl)), fun _ => rfl⟩

/-- Two charts at a vector differ by a linear map that respects the coordinates of the vector. -/
theorem exists_change (hψ : ∀ b, IsOrbibundleChart p (φ b) (ψ b))
    (hA : ∀ b b' u u', φ b u = φ b' u' → ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ),
      ∀ y, ψ b (u, y) = ψ b' (u', A y)) {b b' : ι} {u : U b} {u' : U b'} {y y' : Fin r → ℂ}
    (h : ψ b (u, y) = ψ b' (u', y')) : ∃ A : (Fin r → ℂ) ≃L[ℂ] (Fin r → ℂ),
      (∀ z, ψ b (u, z) = ψ b' (u', A z)) ∧ A y = y' := by
  obtain ⟨-, -, -, hp, -⟩ := hψ b
  obtain ⟨-, -, -, hp', -, G, _, _, _, _, σ, -, hV⟩ := hψ b'
  obtain ⟨A, hA⟩ := hA b b' u u' ((hp u y).symm.trans ((congrArg p h).trans (hp' u' y')))
  obtain ⟨g, hg, hy⟩ := (hV u' u' (A y) y').1 ((hA y).symm.trans h)
  obtain ⟨C, hC⟩ := exists_equiv_rho σ g
  exact ⟨(A.trans C).toContinuousLinearEquiv, fun z => (hA z).trans ((hV u' u' _ _).2
    ⟨g, hg, (hC _).symm⟩), (hC _).trans hy⟩

variable {O : Set B} (h0 : ∀ x, p x ∈ O → L x = 0 → (0 : ℂ) • x = x)

omit [Finite Γ] in
include h0 in
/-- The linear map on a fibre is injective. -/
theorem injective_fibreMap (hψ : ∀ b, IsOrbibundleChart p (φ b) (ψ b)) {b : ι} {u : U b}
    (h : φ b u ∈ O) : Function.Injective (hL.fibreMap b u) := by
  obtain ⟨-, -, -, hp, hs, G, _, _, _, _, σ, -, hV⟩ := hψ b
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨γ, hγ⟩ := hL.exists_rho_eq b u y
  have h1 := h0 _ ((hp u y).symm ▸ h) ((ρ γ).map_eq_zero_iff.1 (hγ.trans hy))
  rw [← hs, zero_smul] at h1
  obtain ⟨g, -, hg⟩ := (hV u u 0 y).1 h1
  rw [← hg, map_zero]

/-- **The map to the tautological orbibundle** over the part of the base where the forms have no
common zeros. -/
theorem exists_classifyingMap (hψ : ∀ b, IsOrbibundleChart p (φ b) (ψ b))
    (hA : ∀ b b' u u', φ b u = φ b' u' → ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ),
      ∀ y, ψ b (u, y) = ψ b' (u', A y)) (hc : ∀ x, p x ∈ O → ∃ b u y, ψ b (u, y) = x) :
    ∃ Φ : C(p ⁻¹' O, FrameSpace ρ r Unit), ∀ b u y (h : φ b u ∈ O) (h' : ψ b (u, y) ∈ p ⁻¹' O),
      Φ ⟨ψ b (u, y), h'⟩ =
        .mk ρ ⟨hL.fibreMap b u, hL.injective_fibreMap h0 hψ h⟩ fun _ => y := by
  choose b u y hx using hc
  have hφ : ∀ b u y, ψ b (u, y) ∈ p ⁻¹' O → φ b u ∈ O := fun b u y h =>
    mem_of_eq_of_mem (s := O) ((hψ b).2.2.2.1 u y).symm h
  let Φ : p ⁻¹' O → FrameSpace ρ r Unit := fun x => .mk ρ ⟨hL.fibreMap (b x.1 x.2) (u x.1 x.2),
    hL.injective_fibreMap h0 hψ (hφ _ _ (y x.1 x.2) ((hx x.1 x.2).symm ▸ x.2))⟩ fun _ => y x.1 x.2
  have hΦ : ∀ b u y (h : φ b u ∈ O) (h' : ψ b (u, y) ∈ p ⁻¹' O), Φ ⟨ψ b (u, y), h'⟩ =
      .mk ρ ⟨hL.fibreMap b u, hL.injective_fibreMap h0 hψ h⟩ fun _ => y := fun b u y h h' => by
    obtain ⟨A, hA', hy⟩ := exists_change hψ hA (hx _ h')
    obtain ⟨γ, hγ⟩ := hL.exists_rho_fibreMap (A := A) hA'
    exact FrameSpace.mk_eq_mk_iff.2 ⟨γ, A, hγ, fun _ => hy⟩
  refine ⟨⟨Φ, continuous_iff_continuousAt.2 fun x => ?_⟩, hΦ⟩
  obtain ⟨x, hxO⟩ := x
  obtain ⟨b, u, y, rfl⟩ : ∃ b u y, ψ b (u, y) = x := ⟨_, _, _, hx x hxO⟩
  let q : ψ b ⁻¹' (p ⁻¹' O) := ⟨(u, y), hxO⟩
  have ho : IsOpenMap (ψ b) := (hψ b).2.1
  refine Tendsto.mono_left (tendsto_map'_iff.2 ((tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_))
    ((ho.restrictPreimage (p ⁻¹' O)).nhds_le q)
  have hu : Tendsto (fun a : ψ b ⁻¹' (p ⁻¹' O) => a.1) g (𝓝 (u, y)) :=
    continuous_subtype_val.continuousAt.tendsto.mono_left hg
  obtain ⟨γ, hγ⟩ := exists_tendsto_comp ρ g (F := fun a => hL.fibreMap b a.1.1)
    (F₀ := hL.fibreMap b u) fun z N hN => hu.fst_nhds.eventually (hL.eventually_fibreMap hN)
  rw [hΦ b u y (hφ b u y hxO)]
  let F : ψ b ⁻¹' (p ⁻¹' O) → InjectiveMap W r := fun a =>
    ⟨(ρ γ : W →L[ℂ] W).comp (hL.fibreMap b a.1.1), (ρ γ).injective.comp
      (hL.injective_fibreMap h0 hψ (hφ b a.1.1 a.1.2 a.2))⟩
  have hF : Tendsto F g (𝓝 ⟨hL.fibreMap b u, hL.injective_fibreMap h0 hψ (hφ b u y hxO)⟩) :=
    tendsto_subtype_rng.2 hγ
  refine (((FrameSpace.isOpenQuotientMap_mk ρ r Unit).continuous.tendsto _).comp
    (hF.prodMk_nhds (tendsto_pi_nhds.2 fun _ => hu.snd_nhds))).congr fun a => ?_
  refine Eq.trans ?_ (hΦ b a.1.1 a.1.2 (hφ b a.1.1 a.1.2 a.2) a.2).symm
  refine FrameSpace.mk_eq_mk_iff.2 ⟨γ⁻¹, 1, fun z => ?_, fun _ => rfl⟩
  rw [map_inv]
  exact (ρ γ).symm_apply_apply _

end Chart

end IsFormFamily

end GromovWitten
