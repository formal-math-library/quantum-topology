/-
The generic rank of a space of sections.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.Uniform

/-!
# The generic rank of a space of sections

Every space of sections of a flat unitary bundle has a frame in whose span all its values lie.  For
an irreducible bundle this bounds the dimension of the space and the number of the points where its
values span less.

## Main results

* `LaszloTheta.exists_frame`: the frame of a space of sections.
* `LaszloTheta.exists_rank`: the bounds for an irreducible bundle.
-/

noncomputable section

open Set Filter Function Module
open Matrix (unitaryGroup)
open scoped Matrix MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

variable {g n M : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}

/-- Sections that are independent somewhere form a frame. -/
theorem IsSectionFrame.of_linearIndependent {k : ℕ} {u : Fin (k + 1) → ℂ → Fin M → ℂ}
    (hu : ∀ a, u a ∈ polarSections h R n) {z : ℂ} (hz : LinearIndependent ℂ fun a => u a z) :
    IsSectionFrame h R n u := by
  have h1 : 0 < z.im ∧ z ∉ markedOrbit h := by
    by_contra hcon
    exact hz.ne_zero 0 ((hu 0).2.2.1 z (by rwa [not_and_or, not_lt, not_not] at hcon))
  exact ⟨hu, ⟨z, h1.1⟩, h1.2, hz⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}

/-- **The generic rank** of a space of sections. -/
theorem exists_frame (hP : IsUniformisation h P) {S : Submodule ℂ (ℂ → Fin M → ℂ)}
    (hS : S ≤ polarSections h R n) : ∃ k ≤ M, ∃ u : Fin k → ℂ → Fin M → ℂ, IsSectionFrame h R n u ∧
      (∀ a, u a ∈ S) ∧ S ≤ polarSections h R n ⊓ Submodule.pi univ (frameSpan u) ∧
      ∀ z, finrank ℂ (S.map (LinearMap.proj z)) ≤ k := by
  let Q : ℕ → Prop := fun k => ∃ u : Fin k → ℂ → Fin M → ℂ, IsSectionFrame h R n u ∧ ∀ a, u a ∈ S
  have hQM : ∀ {k}, Q k → k ≤ M := by
    rintro k ⟨u, ⟨-, z, -, hu⟩, -⟩
    simpa using hu.fintype_card_le_finrank
  have hQ0 : Q 0 := by
    obtain ⟨w, hw⟩ := (eventually_ne_notMem_markedOrbit hP UpperHalfPlane.I).exists
    exact ⟨fun a => a.elim0, ⟨fun a => a.elim0, ⟨w, hw.1⟩, hw.2, linearIndependent_empty_type⟩,
      fun a => a.elim0⟩
  obtain ⟨k, ⟨u, hu, huS⟩, hk⟩ : ∃ k, Q k ∧ ¬ Q (k + 1) := by
    by_contra! hall
    have hall' : ∀ k, Q k := fun k => Nat.rec hQ0 hall k
    exact absurd (hQM (hall' (M + 1))) ((Nat.lt_of_succ_le le_rfl).not_ge)
  refine ⟨k, hQM ⟨u, hu, huS⟩, u, hu, huS, fun f hf => ⟨hS hf, fun z _ => ?_⟩, fun z => ?_⟩
  · by_contra hne
    refine hk ⟨Matrix.vecCons f u, .of_linearIndependent (z := z)
      (Fin.cases (hS hf) fun a => hS (huS a)) (wedge_ne_zero_iff.1 fun h0 => hne ?_),
      Fin.cases hf huS⟩
    exact mem_frameSpan.2 ((wedge_succ _).symm.trans h0)
  · by_contra! hlt
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_finrank (Nat.succ_le_of_lt hlt)
    choose f hfS hfw using fun a => (w a).2
    refine hk ⟨f, .of_linearIndependent (z := z) (fun a => hS (hfS a)) ?_, hfS⟩
    convert! hw.map' _ (Submodule.ker_subtype _) using 1
    exact funext hfw

variable [CompactSpace X] [ConnectedSpace X]

/-- **Spaces of sections of irreducible bundles.** -/
theorem exists_rank (hP : IsUniformisation h P) (hc : h (SurfaceGroupExtension.centre g) = 1)
    (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    (hF : ∀ {k : ℕ} {u : Fin k → ℂ → Fin M → ℂ}, IsSectionFrame h R n u →
      finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) ≤ k * functionCount h n ∧
      (k * functionCount h n ≤
          finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) →
        ∃ W : Submodule ℂ (Fin M → ℂ), finrank ℂ W = k ∧ (∀ x, ∀ v ∈ W, R x *ᵥ v ∈ W) ∧
          ∀ f ∈ polarSections h R n ⊓ Submodule.pi univ (frameSpan u), ∀ z, f z ∈ W))
    (hirr : IsIrreducibleSystem R) {S : Submodule ℂ (ℂ → Fin M → ℂ)} (hS : S ≤ polarSections h R n)
    (hS0 : S ≠ ⊥) : ∃ k ≤ M, finrank ℂ S ≤ k * functionCount h n ∧
      (S ≠ polarSections h R n → finrank ℂ S < k * functionCount h n) ∧
      (∀ z, finrank ℂ (S.map (LinearMap.proj z)) ≤ k) ∧
      ∀ {q : ℕ} {x : Fin q → ℍ}, InDifferentOrbits h x →
        Nat.card {i | finrank ℂ (S.map (LinearMap.proj (x i : ℂ))) < k} ≤ k * n := by
  have hfin := finiteDimensional_polarSections (n := n) hP hc hR
  have hfin' := fun V : ℂ → Submodule ℂ (Fin M → ℂ) =>
    Submodule.finiteDimensional_inf_left (polarSections h R n) (Submodule.pi univ V)
  obtain ⟨k, hk, u, hu, huS, hSu, hSk⟩ := exists_frame hP hS
  obtain ⟨h1, h2⟩ := hF hu
  have h3 := Submodule.finrank_mono hSu
  refine ⟨k, hk, h3.trans h1, fun hne => ?_, hSk, fun {q x} hx => ?_⟩
  · by_contra! hle
    obtain ⟨W, hWk, hWR, hWf⟩ := h2 (hle.trans h3)
    refine hne (Submodule.eq_of_le_of_finrank_le hS ?_)
    rcases hirr W hWR with rfl | rfl
    · exact absurd ((Submodule.eq_bot_iff S).2 fun f hf => funext (hWf f (hSu hf))) hS0
    · obtain rfl : M = k := by simpa using hWk
      have h4 : polarSections h R n ≤ polarSections h R n ⊓ Submodule.pi univ (frameSpan u) :=
        le_inf le_rfl fun f _ z _ => mem_frameSpan_self u z (f z)
      exact ((Submodule.finrank_mono h4).trans h1).trans hle
  · refine le_trans ?_ (hu.card_le hP hc hR hx)
    refine Nat.card_mono (toFinite _) fun i (hi : finrank ℂ _ < k) hli => hi.not_ge ?_
    rw [← Fintype.card_fin k, ← finrank_span_eq_card hli]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    exact ⟨u a, huS a, rfl⟩

end LaszloTheta
