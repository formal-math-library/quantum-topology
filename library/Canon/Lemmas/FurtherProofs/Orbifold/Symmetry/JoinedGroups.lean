/-
The numbers of automorphisms over an orbifold which consists of two others whose ends are joined.
-/
import Canon.Lemmas.GroupTheory.RelIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.JoinedSigns
import Mathlib.GroupTheory.Index

/-!
# Numbers of automorphisms over joined orbifolds

Let a four-orbifold with a bundle consist of two others whose ends are joined.  The automorphisms of
the bundle are, up to gauge transformations, the pairs of automorphisms of the parts with the same
slices on the necks, and signs on the necks.  So their numbers are known if all slices occur.

## Main result

* `FurtherProofs.Orbifold.IsJoin.relIndex_mul_prod`: **numbers of automorphisms** modulo gauge
  transformations.
-/

open scoped Manifold Quaternion
open Set
open Subgroup (relIndex_eq_natCard)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {G : Type*} [Group G] {A D : Subgroup G}

/-- Classes in two groups which correspond. -/
private theorem relIndex_eq_relIndex {G' : Type*} [Group G'] {A' D' : Subgroup G'} (f : G →* G')
    (h₁ : ∀ x ∈ A, f x ∈ A') (h₂ : ∀ y ∈ A', ∃ x ∈ A, (f x)⁻¹ * y ∈ D')
    (h₃ : ∀ x ∈ A, x ∈ D ↔ f x ∈ D') : D.relIndex A = D'.relIndex A' := by
  refine relIndex_eq_natCard (Q := A' ⧸ D'.subgroupOf A')
    (fun x q => ∃ h : f x ∈ A', QuotientGroup.mk ⟨f x, h⟩ = q) (fun x hx => ⟨_, h₁ x hx, rfl⟩)
    (fun q => ?_) ?_
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx, hxy⟩ := h₂ y y.2
    exact ⟨x, hx, h₁ x hx, QuotientGroup.eq.2 hxy⟩
  · rintro x hx y hy _ _ ⟨hx', rfl⟩ ⟨hy', rfl⟩
    rw [QuotientGroup.eq, h₃ _ (mul_mem (inv_mem hx) hy), map_mul, map_inv]
    rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}
  {Q : ∀ k, Subgroup ((K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

omit [J.Boundaryless] in
private theorem inv_mul_mem {U V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : V ∈ F.automorphisms)
    (h : U / V ∈ F.innerAutomorphisms) : U⁻¹ * V ∈ F.innerAutomorphisms := by
  have h1 := QuaternionBundle.conj_mem_innerAutomorphisms (inv_mem hV) (inv_mem h)
  rwa [inv_div, div_eq_mul_inv, inv_mul_cancel_left, inv_inv] at h1

namespace IsJoin

variable (h : IsJoin F W' W'' a a' c)
include h

/-- **Numbers of automorphisms**: those of the whole orbifold and of the necks, and those of the two
parts. -/
theorem relIndex_mul_prod [Fintype η] [∀ k, ConnectedSpace (K k).Slice]
    (hJ : ∀ g : ∀ k, (K k).Slice → ℍ[ℝ], (∀ k, g k ∈ (K k).bundle.gaugeGroup) → W'.AreJumps W'' g)
    (hQ : ∀ k, (K k).bundle.innerAutomorphisms ≤ Q k)
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hG' : ∀ k, (N' k).bundle.innerAutomorphisms ≤ G' k)
    (hQL : ∀ u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, u k ∈ Q k) →
      ∃ U ∈ W'.symmetries (Sum.rec Q G), ∀ k, W'.HasSlice U (.inl k) (u k))
    {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (h𝒰 : ∀ U, U ∈ 𝒰 ↔ U ∈ F.automorphisms ∧
      (fun x => U (a x)) ∈ W'.symmetries (Sum.rec Q G) ∧
        (fun x => U (a' x)) ∈ W''.symmetries (Sum.rec Q G')) :
    F.innerAutomorphisms.relIndex 𝒰 * ∏ k, (K k).bundle.innerAutomorphisms.relIndex (Q k) =
      Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') *
        (F'.innerAutomorphisms.relIndex (W'.symmetries (Sum.rec Q G)) *
          F''.innerAutomorphisms.relIndex (W''.symmetries (Sum.rec Q G'))) := by
  set 𝒰' := W'.symmetries (Sum.rec Q G)
  set 𝒰'' := W''.symmetries (Sum.rec Q G')
  have hQG : ∀ k : η ⊕ κ, (Sum.elim K N k).bundle.innerAutomorphisms ≤
      (Sum.rec Q G : ∀ k, Subgroup ((Sum.elim K N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) k := by
    rintro (k | k)
    exacts [hQ k, hG k]
  have hQG' : ∀ k : η ⊕ κ', (Sum.elim K N' k).bundle.innerAutomorphisms ≤
      (Sum.rec Q G' : ∀ k, Subgroup ((Sum.elim K N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) k := by
    rintro (k | k)
    exacts [hQ k, hG' k]
  have hD' : F'.innerAutomorphisms ≤ 𝒰' := QuaternionBundle.Ends.innerAutomorphisms_le hQG
  have hD'' : F''.innerAutomorphisms ≤ 𝒰'' := QuaternionBundle.Ends.innerAutomorphisms_le hQG'
  -- the automorphisms which are gauge transformations of one part or of both parts
  let ρ' : (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) →* (L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    MonoidHom.pi fun x => Pi.evalMonoidHom _ (a x)
  let ρ'' : (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) →* (R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    MonoidHom.pi fun x => Pi.evalMonoidHom _ (a' x)
  set 𝒰₁ := 𝒰 ⊓ F''.innerAutomorphisms.comap ρ''
  set 𝒰₂ := 𝒰₁ ⊓ F'.innerAutomorphisms.comap ρ'
  set ℬ := W'.symmetries (Sum.rec (fun k => (K k).bundle.innerAutomorphisms) G)
  have hB : ∀ k : η ⊕ κ, (Sum.elim K N k).bundle.innerAutomorphisms ≤
      (Sum.rec (fun k => (K k).bundle.innerAutomorphisms) G :
        ∀ k, Subgroup ((Sum.elim K N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) k := by
    rintro (k | k)
    exacts [le_rfl, hG k]
  have hℬ : ℬ ≤ 𝒰' := fun U ⟨hU, r, hr⟩ => ⟨hU, r, by
    rintro (k | k) t ht
    exacts [hQ k (hr (.inl k) t ht), hr (.inr k) t ht]⟩
  -- pairs of automorphisms
  have hg {U' : L → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU' : U' ∈ 𝒰') {U'' : R → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
      (hU'' : U'' ∈ 𝒰'') {u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
      (h1 : ∀ k, W'.HasSlice U' (.inl k) (u k)) (h2 : ∀ k, W''.HasSlice U'' (.inl k) (u k)) :
      ∃ U ∈ 𝒰, ρ' U / U' ∈ F'.innerAutomorphisms ∧ ρ'' U / U'' ∈ F''.innerAutomorphisms := by
    obtain ⟨U, hU, h3, h4⟩ := h.exists_div_mem hJ hU'.1 hU''.1 h1 h2
    refine ⟨U, (h𝒰 U).2 ⟨hU, ?_, ?_⟩, h3, h4⟩
    · have h5 := mul_mem (hD' h3) hU'
      rwa [div_mul_cancel] at h5
    · have h5 := mul_mem (hD'' h4) hU''
      rwa [div_mul_cancel] at h5
  have h1 : 𝒰₁.relIndex 𝒰 = F''.innerAutomorphisms.relIndex 𝒰'' := by
    refine relIndex_eq_relIndex ρ'' (fun U hU => ((h𝒰 U).1 hU).2.2) (fun V hV => ?_)
      fun U hU => and_iff_right hU
    choose u hu huV using (QuaternionBundle.Ends.mem_symmetries_iff hQG' hV.1).1 hV
    obtain ⟨U', hU', hu'⟩ := hQL (fun k => u (.inl k)) fun k => hu (.inl k)
    obtain ⟨U, hU, -, h1⟩ := hg hU' hV hu' fun k => huV (.inl k)
    exact ⟨U, hU, inv_mul_mem hV.1 h1⟩
  have h2 : 𝒰₂.relIndex 𝒰₁ = F'.innerAutomorphisms.relIndex ℬ := by
    refine relIndex_eq_relIndex ρ' (fun U hU => ?_) (fun V hV => ?_) fun U hU => and_iff_right hU
    · obtain ⟨hU0, hU1, hU2⟩ := (h𝒰 U).1 hU.1
      refine (QuaternionBundle.Ends.mem_symmetries_iff hB hU1.1).2 ?_
      rintro (k | k)
      · obtain ⟨u, -, h3, h4, -⟩ := h.exists_hasSlice hU0 k
        have h5 : u / 1 ∈ (K k).bundle.innerAutomorphisms :=
          h4.div_mem (QuaternionBundle.Ends.hasSlice_one hU.2 _)
        rw [div_one] at h5
        exact ⟨u, h5, h3⟩
      · exact (QuaternionBundle.Ends.mem_symmetries_iff hQG hU1.1).1 hU1 (.inr k)
    · have h3 (k : η) : W'.HasSlice V (.inl k) (1 : (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
        let ⟨u, hu, h3⟩ := (QuaternionBundle.Ends.mem_symmetries_iff hB hV.1).1 hV (.inl k)
        h3.trans ((div_one u).symm ▸ hu)
      obtain ⟨U, hU, h4, h5⟩ := hg (hℬ hV) (one_mem _) h3 fun k =>
        QuaternionBundle.Ends.hasSlice_one (one_mem _) _
      exact ⟨U, ⟨hU, by rwa [div_one] at h5⟩, inv_mul_mem hV.1 h4⟩
  have h3 : ℬ.relIndex 𝒰' = ∏ k, (K k).bundle.innerAutomorphisms.relIndex (Q k) := by
    refine (relIndex_eq_natCard (fun U (q : ∀ k, Q k ⧸ (K k).bundle.innerAutomorphisms.subgroupOf
      (Q k)) => ∀ k, ∃ u : Q k, QuotientGroup.mk u = q k ∧ W'.HasSlice U (.inl k) u.1)
      (fun U hU => ?_) (fun q => ?_) fun U hU V hV q r hq hr => ?_).trans Nat.card_pi
    · choose u hu huU using (QuaternionBundle.Ends.mem_symmetries_iff hQG hU.1).1 hU
      exact ⟨fun k => QuotientGroup.mk ⟨u (.inl k), hu (.inl k)⟩, fun k => ⟨_, rfl, huU _⟩⟩
    · choose u hu using fun k => QuotientGroup.mk_surjective (q k)
      obtain ⟨U, hU, h3⟩ := hQL (fun k => u k) fun k => (u k).2
      exact ⟨U, hU, fun k => ⟨u k, hu k, h3 k⟩⟩
    · choose u hu huU using hq
      choose v hv hvV using hr
      have h3 (k : η) : W'.HasSlice (U⁻¹ * V) (.inl k) ((u k).1⁻¹ * (v k).1) :=
        (huU k).inv_mul (hvV k) hU.1
      rw [funext_iff]
      refine ⟨fun h4 k => ?_, fun h4 => ?_⟩
      · rw [← hu, ← hv]
        exact QuotientGroup.eq.2 ((h3 k).mem le_rfl h4)
      · refine (QuaternionBundle.Ends.mem_symmetries_iff hB (mul_mem (inv_mem hU.1) hV.1)).2 ?_
        rintro (k | k)
        · have h5 := h4 k
          rw [← hu, ← hv, QuotientGroup.eq] at h5
          exact ⟨_, h5, h3 k⟩
        · exact (QuaternionBundle.Ends.mem_symmetries_iff hQG (mul_mem (inv_mem hU.1) hV.1)).1
            (mul_mem (inv_mem hU) hV) (.inr k)
  have h4 : F.innerAutomorphisms.relIndex 𝒰₂ = Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') := by
    refine relIndex_eq_natCard (fun U q => ∃ ζ, QuotientGroup.mk ζ = q ∧
      HasNeckSigns F' F'' a a' c U ζ) (fun U hU => ?_) (fun q => ?_) ?_
    · obtain ⟨ζ, hζ⟩ := h.exists_hasNeckSigns ((h𝒰 U).1 hU.1.1).1 hU.2 hU.1.2
      exact ⟨_, ζ, rfl, hζ⟩
    · obtain ⟨ζ, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨U, hU, hζ⟩ := h.exists_hasNeckSigns_eq (ζ := ζ) (hJ _ fun k => by
        rcases Int.units_eq_one_or (ζ k) with h5 | h5 <;> rw [h5]
        · rw [one_smul]
          exact one_mem _
        · rw [Units.neg_smul, one_smul]
          exact QuaternionBundle.neg_mem_gaugeGroup (one_mem _))
      have ⟨g, hg, g', hg', h5, h6, _⟩ := hζ
      have h5 : ρ' U ∈ F'.innerAutomorphisms := ⟨g, hg, h5⟩
      have h6 : ρ'' U ∈ F''.innerAutomorphisms := ⟨g', hg', h6⟩
      exact ⟨U, ⟨⟨(h𝒰 U).2 ⟨hU, hD' h5, hD'' h6⟩, h6⟩, h5⟩, ζ, rfl, hζ⟩
    · rintro U hU V hV _ _ ⟨ζ, rfl, hζ⟩ ⟨ξ, rfl, hξ⟩
      rw [h.mem_innerAutomorphisms_iff (hζ.inv_mul hξ), QuotientGroup.eq]
  have h7 : F.innerAutomorphisms ≤ 𝒰₂ := by
    rintro U ⟨v, hv, hU⟩
    have h5 : ρ' U ∈ F'.innerAutomorphisms := ⟨v ∘ a, ⟨MetricBundle.isSmooth_iff.2 fun x =>
      (h.agreesAlong_left.isCovered.isSmoothAt_comp_iff (h.source_left ▸ mem_univ x)).2
        (hv.1.isSmoothAt _), fun x => hv.2 _⟩, fun x => hU _⟩
    have h6 : ρ'' U ∈ F''.innerAutomorphisms := ⟨v ∘ a', ⟨MetricBundle.isSmooth_iff.2 fun x =>
      (h.agreesAlong_right.isCovered.isSmoothAt_comp_iff (h.source_right ▸ mem_univ x)).2
        (hv.1.isSmoothAt _), fun x => hv.2 _⟩, fun x => hU _⟩
    exact ⟨⟨(h𝒰 U).2 ⟨F.innerAutomorphisms_le ⟨v, hv, hU⟩, hD' h5, hD'' h6⟩, h6⟩, h5⟩
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ h7 (inf_le_left.trans inf_le_left),
    ← Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_left : 𝒰₂ ≤ 𝒰₁) inf_le_left, h1, h2, h4,
    ← Subgroup.relIndex_mul_relIndex _ _ _ (QuaternionBundle.Ends.innerAutomorphisms_le hB) hℬ, h3]
  ring

end IsJoin

end FurtherProofs.Orbifold
