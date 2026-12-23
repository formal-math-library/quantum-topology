/-
Moving finitely many orbits of a free action of a finite group into a given open set.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EquivariantMove

/-!
# Moving orbits

On a connected manifold of dimension at least two with a free action of a finite group, finitely
many orbits are moved into the translates of a given open set by a diffeomorphism with compact
support which commutes with the group.

## Main definitions

* `FurtherProofs.PropertyP.IsOrbitMotion I G Ψ`: diffeomorphisms with compact support which
  commute with the group.

## Main results

* `FurtherProofs.PropertyP.IsTwist.exists_isOrbitMotion_apply_eq`: a point is moved to another one
  past finitely many orbits.
* `FurtherProofs.PropertyP.IsTwist.exists_isOrbitMotion_forall_mem_of_subset`,
  `FurtherProofs.PropertyP.IsTwist.exists_isOrbitMotion_forall_mem`: finitely many orbits.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

variable (G) in
/-- The diffeomorphism `Ψ` commutes with the group and has compact support. -/
structure IsOrbitMotion (Ψ : M ≃ₘ⟮I, I⟯ M) : Prop where
  apply_smul (g : G) (x : M) : Ψ (g • x) = g • Ψ x
  exists_isCompact : ∃ L, IsCompact L ∧ ∀ x ∉ L, Ψ x = x

namespace IsOrbitMotion

variable {Ψ Φ : M ≃ₘ⟮I, I⟯ M}

theorem refl : IsOrbitMotion G (Diffeomorph.refl I M ∞) :=
  ⟨fun _ _ => rfl, ∅, isCompact_empty, fun _ _ => rfl⟩

theorem trans (h : IsOrbitMotion G Ψ) (h' : IsOrbitMotion G Φ) : IsOrbitMotion G (Ψ.trans Φ) where
  apply_smul g x := by
    show Φ (Ψ (g • x)) = g • Φ (Ψ x)
    rw [h.apply_smul, h'.apply_smul]
  exists_isCompact := by
    obtain ⟨L, hL, h1⟩ := h.exists_isCompact
    obtain ⟨L', hL', h2⟩ := h'.exists_isCompact
    refine ⟨L ∪ L', hL.union hL', fun x hx => ?_⟩
    show Φ (Ψ x) = x
    rw [h1 x fun h3 => hx (Or.inl h3), h2 x fun h3 => hx (Or.inr h3)]

theorem symm (h : IsOrbitMotion G Ψ) : IsOrbitMotion G Ψ.symm where
  apply_smul g x := by
    conv_lhs => rw [← Ψ.apply_symm_apply x, ← h.apply_smul]
    exact Ψ.symm_apply_apply _
  exists_isCompact := by
    obtain ⟨L, hL, h1⟩ := h.exists_isCompact
    exact ⟨L, hL, fun x hx => by
      conv_lhs => rw [← h1 x hx]
      exact Ψ.symm_apply_apply _⟩

end IsOrbitMotion

include I in
/-- A non-empty open set of a manifold of positive dimension is infinite. -/
theorem infinite_of_isOpen [I.Boundaryless] [Nontrivial E] {O : Set M} (hO : IsOpen O)
    (hne : O.Nonempty) : O.Infinite := by
  obtain ⟨p, hp⟩ := hne
  have h : (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O ∈ 𝓝 (extChartAt I p p) :=
    inter_mem (extChartAt_target_mem_nhds p) (extChartAt_preimage_mem_nhds (hO.mem_nhds hp))
  have := Module.punctured_nhds_neBot ℝ E (extChartAt I p p)
  refine ((infinite_of_mem_nhds _ h).image
    ((extChartAt I p).symm.injOn.mono inter_subset_left)).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hy.2

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [Finite G]

/-- **A point is moved to another one past finitely many orbits**, within a connected open set. -/
theorem IsTwist.exists_isOrbitMotion_apply_eq (h : IsTwist e q) (hE : 1 < finrank ℝ E) {U F : Set M}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hF : F.Finite) (hFG : ∀ (g : G), ∀ x ∈ F, g • x ∈ F)
    {s t : M} (hs : s ∈ U \ F) (ht : t ∈ U \ F) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsOrbitMotion G Ψ ∧ (∀ x ∈ F, Ψ x = x) ∧
      (∀ x, (∀ g : G, g • x ∉ U) → Ψ x = x) ∧ Ψ s = t := by
  have hFc : IsPreconnected (U \ F) := isPreconnected_diff_finite (I := I) (M := M) (by
    rw [← finrank_eq_rank]
    exact_mod_cast hE) hU hUc (fun x _ => BoundarylessManifold.isInteriorPoint) hF
  refine hFc.induction₂ (fun a b => ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsOrbitMotion G Ψ ∧ (∀ x ∈ F, Ψ x = x) ∧
    (∀ x, (∀ g : G, g • x ∉ U) → Ψ x = x) ∧ Ψ a = b) (fun a ha => ?_)
    (fun a b c _ _ _ h1 h2 => ?_) (fun a b _ _ h1 => ?_) hs ht
  · have : LocallyCompactSpace H := I.locallyCompactSpace
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨L, hLa, hLF, hL⟩ := local_compact_nhds ((hU.sdiff hF.isClosed).mem_nhds ha)
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [eventually_exists_equivariant_apply_eq_of_mem h hLa] with b ⟨Ψ, h1, h2, h3⟩
    refine ⟨Ψ, ⟨h1, ⋃ g : G, (fun x => g • x) '' L, ?_, fun x hx => h3 x fun g hg => hx ?_⟩,
      fun x hx => h3 x fun g hg => (hLF hg).2 (hFG g x hx), fun x hx => h3 x fun g hg =>
        hx g (hLF hg).1, h2⟩
    · exact isCompact_iUnion fun g => hL.image (h.contMDiff_smul g).continuous
    · exact mem_iUnion.2 ⟨g⁻¹, g • x, hg, inv_smul_smul g x⟩
  · obtain ⟨Ψ, h1, h3, h5, rfl⟩ := h1
    obtain ⟨Φ, h2, h4, h6, rfl⟩ := h2
    exact ⟨Ψ.trans Φ, h1.trans h2, fun x hx => (congrArg Φ (h3 x hx)).trans (h4 x hx),
      fun x hx => (congrArg Φ (h5 x hx)).trans (h6 x hx), rfl⟩
  · obtain ⟨Ψ, h1, h3, h5, rfl⟩ := h1
    have h6 : ∀ x, Ψ x = x → Ψ.symm x = x := fun x hx => by
      conv_lhs => rw [← hx]
      exact Ψ.symm_apply_apply _
    exact ⟨Ψ.symm, h1.symm, fun x hx => h6 x (h3 x hx), fun x hx => h6 x (h5 x hx),
      Ψ.symm_apply_apply _⟩

/-- **Finitely many orbits are moved into the translates of an open set** `O`, within an invariant
set `W` in which they can be joined to points of `O`. -/
theorem IsTwist.exists_isOrbitMotion_forall_mem_of_subset (h : IsTwist e q) (hE : 1 < finrank ℝ E)
    {O W : Set M} (hO : IsOpen O) (hWG : ∀ (g : G), ∀ x, g • x ∈ W → x ∈ W) {S : Set M}
    (hS : S.Finite) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) (hSW : ∀ x ∈ S, ∃ U ⊆ W, IsOpen U ∧
      IsPreconnected U ∧ x ∈ U ∧ ∃ y ∈ U, ∃ g : G, g • y ∈ O) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsOrbitMotion G Ψ ∧ (∀ x ∉ W, Ψ x = x) ∧
      ∀ x ∈ S, ∃ g : G, g • Ψ x ∈ O := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  induction hn : {x ∈ S | ∀ g : G, g • x ∉ O}.ncard using Nat.strong_induction_on
    generalizing S with
  | _ n ih =>
  by_cases hall : ∀ x ∈ S, ∃ g : G, g • x ∈ O
  · exact ⟨Diffeomorph.refl I M ∞, .refl, fun _ _ => rfl, hall⟩
  push Not at hall
  obtain ⟨s, hsS, hs⟩ := hall
  obtain ⟨U, hUW, hU, hUc, hsU, y, hyU, k, hky⟩ := hSW s hsS
  -- the other orbits stay fixed
  let F : Set M := {x ∈ S | ∀ g : G, g • s ≠ x}
  have hFS : F ⊆ S := fun x hx => hx.1
  have hFG : ∀ (g : G), ∀ x ∈ F, g • x ∈ F := fun g x hx => ⟨hSG g x hx.1, fun g' hg' =>
    hx.2 (g⁻¹ * g') (by rw [mul_smul, hg', inv_smul_smul])⟩
  have hsF : s ∉ F := fun h1 => h1.2 1 (one_smul G s)
  obtain ⟨t, ⟨htU, htO⟩, htF⟩ := (infinite_of_isOpen (I := I) (hU.inter (hO.preimage
    (h.contMDiff_smul k).continuous)) ⟨y, hyU, hky⟩).exists_notMem_finite (hS.subset hFS)
  obtain ⟨Ψ, hΨ, hΨF, hΨU, rfl⟩ := h.exists_isOrbitMotion_apply_eq hE hU hUc (hS.subset hFS) hFG
    ⟨hsU, hsF⟩ ⟨htU, htF⟩
  have hcases : ∀ x ∈ S, x ∈ F ∨ ∃ g : G, g • s = x := fun x hx => by
    by_cases h1 : ∃ g : G, g • s = x
    · exact Or.inr h1
    · exact Or.inl ⟨hx, fun g hg => h1 ⟨g, hg⟩⟩
  have hlt : {x | x ∈ Ψ '' S ∧ ∀ g : G, g • x ∉ O}.ncard < n := by
    rw [← hn]
    refine ncard_lt_ncard ⟨?_, fun h1 => ?_⟩ (hS.subset fun x hx => hx.1)
    · rintro _ ⟨⟨y, hy, rfl⟩, hyO⟩
      rcases hcases y hy with h1 | ⟨g, rfl⟩
      · rw [hΨF y h1] at hyO ⊢
        exact ⟨hy, hyO⟩
      · refine (hyO (k * g⁻¹) ?_).elim
        rwa [hΨ.apply_smul, mul_smul, inv_smul_smul]
    · obtain ⟨⟨y, hy, hys⟩, -⟩ := h1 ⟨hsS, hs⟩
      rcases hcases y hy with h1 | ⟨g, rfl⟩
      · rw [hΨF y h1] at hys
        exact hsF (hys ▸ h1)
      · refine hs (k * g⁻¹) ?_
        rw [← hys, hΨ.apply_smul, mul_smul, inv_smul_smul]
        exact htO
  obtain ⟨Φ, hΦ, hΦW, hΦS⟩ := ih _ hlt (hS.image Ψ) (fun g x hx => by
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨g • y, hSG g y hy, hΨ.apply_smul g y⟩) (by
      rintro _ ⟨x, hx, rfl⟩
      rcases hcases x hx with h1 | ⟨g, rfl⟩
      · rw [hΨF x h1]
        exact hSW x hx
      · refine ⟨(fun x => g⁻¹ • x) ⁻¹' U, fun x hx => hWG g⁻¹ x (hUW hx),
          hU.preimage (h.contMDiff_smul g⁻¹).continuous, ?_, ?_, Ψ (g • s), ?_, k * g⁻¹, ?_⟩
        · rw [preimage_smul, inv_inv]
          exact hUc.image _ (h.contMDiff_smul g).continuous.continuousOn
        · show g⁻¹ • Ψ (g • s) ∈ U
          rwa [hΨ.apply_smul, inv_smul_smul]
        · show g⁻¹ • Ψ (g • s) ∈ U
          rwa [hΨ.apply_smul, inv_smul_smul]
        · rw [hΨ.apply_smul, mul_smul, inv_smul_smul]
          exact htO) rfl
  exact ⟨Ψ.trans Φ, hΨ.trans hΦ, fun x hx => (congrArg Φ (hΨU x fun g hg => hx
    (hWG g x (hUW hg)))).trans (hΦW x hx), fun x hx => hΦS _ (mem_image_of_mem Ψ hx)⟩

/-- **Finitely many orbits are moved into the translates of an open set.** -/
theorem IsTwist.exists_isOrbitMotion_forall_mem [PreconnectedSpace M] (h : IsTwist e q)
    (hE : 1 < finrank ℝ E) {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) {S : Set M}
    (hS : S.Finite) (hSG : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, IsOrbitMotion G Ψ ∧ ∀ x ∈ S, ∃ g : G, g • Ψ x ∈ O := by
  obtain ⟨Ψ, h1, -, h2⟩ := h.exists_isOrbitMotion_forall_mem_of_subset hE hO (W := univ)
    (fun _ _ _ => mem_univ _) hS hSG fun x _ => ⟨univ, subset_univ _, isOpen_univ,
      isPreconnected_univ, mem_univ x, hne.some, mem_univ _, 1, by simpa using hne.some_mem⟩
  exact ⟨Ψ, h1, h2⟩

end FurtherProofs.PropertyP
