import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.UnitInterval

/-!
# Mapping classes act on framed local systems

Transport by homeomorphisms preserving the marked points is an action, and homeomorphisms that
are isotopic through maps preserving the marked points give isomorphic systems.

## Main statements

* `GarsideBaxter.pushforward_refl_eq`, `GarsideBaxter.pushforward_trans_eq`: the action.
* `GarsideBaxter.isIsomorphic_pushforward_of_homotopy`,
  `GarsideBaxter.isIsomorphic_pushforward_of_isotopy`: it only depends on the isotopy class.
-/

open Filter Topology CategoryTheory FockGoncharov
open scoped MatrixGroups unitInterval

noncomputable section

namespace GarsideBaxter

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- Transport along a composite path is the product of the transports. -/
theorem transport_trans_eq_mul {X G : Type*} [TopologicalSpace X] [Group G]
    (ρ : FundamentalGroupoid X ⥤ SingleObj G) {x y z : X} (γ : Path x y) (δ : Path y z) :
    transport ρ (γ.trans δ) = transport ρ δ * transport ρ γ :=
  ρ.map_comp (FundamentalGroupoid.fromPath ⟦γ⟧) (FundamentalGroupoid.fromPath ⟦δ⟧)

/-- Two framed local systems with the same local system and flags are equal. -/
theorem framedLocalSystem_ext {L L' : FramedLocalSystem K m P}
    (h : L.localSystem = L'.localSystem) (h' : ∀ p z, L.flag p z = L'.flag p z) : L = L' := by
  obtain ⟨ρ, Φ, _⟩ := L
  obtain ⟨ρ', Φ', _⟩ := L'
  obtain rfl : ρ = ρ' := h
  obtain rfl : Φ = Φ' := funext fun p => funext (h' p)
  rfl

/-- The identity transports every system to itself. -/
theorem pushforward_refl_eq (L : FramedLocalSystem K m P) :
    L.pushforward (Homeomorph.refl M) (fun _ => Iff.rfl) = L := by
  refine framedLocalSystem_ext ?_ fun p z => rfl
  show FundamentalGroupoid.map (ContinuousMap.id _) ⋙ L.localSystem = L.localSystem
  rw [FundamentalGroupoid.map_id]
  rfl

/-- Transport by `h` and then by `h'` is transport by `h' ∘ h`. -/
theorem pushforward_trans_eq (L : FramedLocalSystem K m P) (h h' : M ≃ₜ M)
    (hh : ∀ x, h x ∈ P ↔ x ∈ P) (hh' : ∀ x, h' x ∈ P ↔ x ∈ P) :
    (L.pushforward h hh).pushforward h' hh' =
      L.pushforward (h.trans h') (fun x => (hh' (h x)).trans (hh x)) := by
  refine framedLocalSystem_ext ?_ fun p z => rfl
  show _ ⋙ _ ⋙ L.localSystem = FundamentalGroupoid.map
    (ContinuousMap.comp
      ((FramedLocalSystem.restrictHomeomorph h hh).symm : C(↥((P : Set M)ᶜ), ↥((P : Set M)ᶜ)))
      ((FramedLocalSystem.restrictHomeomorph h' hh').symm :
        C(↥((P : Set M)ᶜ), ↥((P : Set M)ᶜ)))) ⋙ L.localSystem
  rw [FundamentalGroupoid.map_comp]
  rfl

/-- An isotopy preserving the marked points fixes each of them. -/
theorem isotopy_apply_eq [T1Space M] (H : C(I × M, M)) (hHP : ∀ t x, H (t, x) ∈ P ↔ x ∈ P)
    {x : M} (hx : x ∈ P) (s t : I) : H (s, x) = H (t, x) :=
  congrArg Subtype.val (PreconnectedSpace.constant (f := fun t => (⟨H (t, x), (hHP t x).2 hx⟩ : P))
    inferInstance (by fun_prop) (x := s) (y := t))

/-- **Homotopic homeomorphisms give isomorphic systems.** If `h₀` and `h₁` are the two ends of a
homotopy through maps that preserve the marked points and their complement, the transports of
`L` by them are isomorphic. -/
theorem isIsomorphic_pushforward_of_homotopy [T1Space M] (L : FramedLocalSystem K m P)
    (h₀ h₁ : M ≃ₜ M) (hh₀ : ∀ x, h₀ x ∈ P ↔ x ∈ P) (hh₁ : ∀ x, h₁ x ∈ P ↔ x ∈ P)
    (H : C(I × M, M)) (hHP : ∀ t x, H (t, x) ∈ P ↔ x ∈ P)
    (H0 : ∀ x, H (0, x) = h₀ x) (H1 : ∀ x, H (1, x) = h₁ x) :
    (L.pushforward h₁ hh₁).IsIsomorphic (L.pushforward h₀ hh₀) := by
  set r₀ := FramedLocalSystem.restrictHomeomorph h₀ hh₀
  set r₁ := FramedLocalSystem.restrictHomeomorph h₁ hh₁
  let G : C(I × M, M) := ⟨fun q => h₀.symm (H (q.1, h₁.symm q.2)), by fun_prop⟩
  have hG : ∀ t z, G (t, z) ∈ P ↔ z ∈ P := fun t z => by
    show h₀.symm _ ∈ P ↔ _
    rw [← hh₀ (h₀.symm _), h₀.apply_symm_apply, hHP, ← hh₁ (h₁.symm z), h₁.apply_symm_apply]
  let F : ContinuousMap.Homotopy (r₁.symm : C(↥((P : Set M)ᶜ), ↥((P : Set M)ᶜ)))
      (r₀.symm : C(↥((P : Set M)ᶜ), ↥((P : Set M)ᶜ))) :=
    { toFun := fun q => ⟨G (q.1, q.2), fun hq => q.2.2 ((hG _ _).1 hq)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext <| by
        show h₀.symm (H (0, h₁.symm z)) = h₁.symm z
        rw [H0, h₀.symm_apply_apply]
      map_one_left := fun z => Subtype.ext <| by
        show h₀.symm (H (1, h₁.symm z)) = h₀.symm z
        rw [H1, h₁.apply_symm_apply] }
  refine ⟨fun z => transport L.localSystem (F.evalAt z), fun x y γ => ?_, fun p => ?_⟩
  · refine eq_mul_inv_of_mul_eq ?_
    show transport L.localSystem (γ.map r₀.symm.continuous) * transport L.localSystem (F.evalAt x) =
      transport L.localSystem (F.evalAt y) * transport L.localSystem (γ.map r₁.symm.continuous)
    rw [← transport_trans_eq_mul, ← transport_trans_eq_mul]
    exact (congrArg L.localSystem.map
      (Quotient.sound (Path.Homotopic.map_trans_evalAt F γ))).symm
  · set q : P := ⟨h₁.symm p, (hh₁ _).1 (by simp)⟩
    have hq : ∀ t, G (t, (p : M)) = q := fun t => by
      show h₀.symm (H (t, (q : M))) = q
      rw [isotopy_apply_eq H hHP q.2 t 0, H0, h₀.symm_apply_apply]
    obtain ⟨U, hU, hflat⟩ := L.flag_flat q
    have hev : ∀ᶠ z in 𝓝 (p : M), ∀ t ∈ (Set.univ : Set I), G (t, z) ∈ U :=
      isCompact_univ.eventually_forall_of_forall_eventually fun t _ => by
        have hc : Continuous fun z : M × I => G (z.2, z.1) := by fun_prop
        exact hc.continuousAt.preimage_mem_nhds (by rw [hq t]; exact hU)
    refine (hev.comap Subtype.val).mono fun z hz => ?_
    show L.flag ⟨h₀.symm p, _⟩ (r₀.symm z) = _ • L.flag q (r₁.symm z)
    rw [show (⟨h₀.symm p, _⟩ : P) = q from Subtype.ext ((hq 1).symm.trans ?_).symm]
    · exact hflat _ _ (F.evalAt z) fun t => hz t trivial
    · show h₀.symm (H (1, h₁.symm p)) = h₀.symm p
      rw [H1, h₁.apply_symm_apply]

/-- **Isotopic homeomorphisms give isomorphic systems.** -/
theorem isIsomorphic_pushforward_of_isotopy [T1Space M] (F : I → M ≃ₜ M)
    (hF : Continuous fun x : I × M => F x.1 x.2) (hP : ∀ t x, F t x ∈ P ↔ x ∈ P)
    (L : FramedLocalSystem K m P) :
    (L.pushforward (F 0) (hP 0)).IsIsomorphic (L.pushforward (F 1) (hP 1)) :=
  isIsomorphic_pushforward_of_homotopy L (F 1) (F 0) (hP 1) (hP 0)
    ⟨fun x => F (unitInterval.symm x.1) x.2,
      hF.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    (fun t x => hP (unitInterval.symm t) x) (fun x => by simp) (fun x => by simp)

end GarsideBaxter

end
