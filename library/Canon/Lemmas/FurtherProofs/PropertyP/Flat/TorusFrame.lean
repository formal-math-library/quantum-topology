/-
Frames of flat connections along maps from sets with torus covers.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TwistedFrame

/-!
# Frames of flat connections near odd tori

Let a simply connected space cover an invariant set, so that the points with one image are the
translates by two commuting homeomorphisms.  If these lie over elements of the group with
anticommuting quaternions, then flat connections have twisted frames along every equivariant map on
the set.  Examples are the products of a torus and a simply connected space on which the two circles
lead to anticommuting quaternions.

## Main result

* `FurtherProofs.PropertyP.HasTorusCover.exists_isTwistedFrame`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Type*} [TopologicalSpace P] [LocallyPathConnectedSpace P] [MulAction G P] {O : Set P}
  {Ψ : P → M}

/-- **Flat connections near odd tori have twisted frames**: along every map on a set covered by a
simply connected space with two commuting translations which lead to anticommuting quaternions. -/
theorem IsTorusCover.exists_isTwistedFrame {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] {F : X → P} {T : Fin 2 → X ≃ₜ X} {g : Fin 2 → G}
    (hF : IsTorusCover F O T g)
    (hg : Subgroup.closure (range g) = ⊤) (hq : q (g 0) * q (g 1) = -(q (g 1) * q (g 0)))
    (hΨ : ContinuousOn Ψ O) (hΨG : ∀ (k : G), ∀ y ∈ O, Ψ (k • y) = k • Ψ y)
    (ht : IsTwist e q) (hA : IsConnection I q A)
    (hflat : ∀ y ∈ O, ∀ᶠ x in 𝓝 (Ψ y), ∀ i j, curvature he A i j x = 0) :
    ∃ u, IsTwistedFrame I e q A Ψ O u := by
  classical
  have hO : IsOpen O := hF.range_eq ▸ hF.isLocalHomeomorph.isOpenMap.isOpen_range
  have hmem : ∀ x, F x ∈ O := fun x => hF.range_eq ▸ mem_range_self x
  have hc : Continuous (Ψ ∘ F) := hΨ.comp_continuous hF.isLocalHomeomorph.continuous hmem
  have hflat' : ∀ x, ∀ᶠ y in 𝓝 (Ψ (F x)), ∀ i j, curvature he A i j y = 0 := fun x =>
    hflat _ (hmem x)
  obtain ⟨τ, hτ⟩ := exists_pathTransport (he := he) hc (fun i => (hA i).1) (fun i => (hA i).2.1)
    hflat'
  let Q : G → unitary ℍ[ℝ] := fun g => ⟨q g, mem_unitary_of_norm (ht.norm_eq_one g)⟩
  -- the potential on the simply connected space
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let w : X → unitary ℍ[ℝ] := fun x => τ.toFun (PathConnectedSpace.somePath x₀ x)
  have hw : ∀ {x y : X} (γ : Path x y), w y = w x * τ.toFun γ := fun γ => by
    rw [← τ.map_trans]
    exact τ.map_homotopic (SimplyConnectedSpace.paths_homotopic _ _)
  obtain ⟨c, hcw⟩ : ∃ c : Fin 2 → unitary ℍ[ℝ], ∀ k x, w (T k x) * Q (g k) = c k * w x :=
    ⟨fun k => w (T k x₀) * Q (g k) * (w x₀)⁻¹, fun k x => by
      have γ := PathConnectedSpace.somePath x₀ x
      rw [hw γ, hw (γ.map (T k).continuous), transport_map_eq hc ht hA hflat' hτ (T k).continuous
        (fun x => (congrArg Ψ (hF.map_apply k x)).trans (hΨG _ _ (hmem x))) (Q := Q (g k)) rfl]
      group⟩
  have hQ01 : Q (g 0) * Q (g 1) = -(Q (g 1) * Q (g 0)) := Subtype.ext hq
  have hc01 : c 0 * c 1 = -(c 1 * c 0) := by
    have h1 : ∀ j k, c j * c k * w x₀ = w ((T j * T k) x₀) * (Q (g j) * Q (g k)) := fun j k => by
      rw [mul_assoc, ← hcw, ← mul_assoc, ← hcw, mul_assoc]
      rfl
    refine mul_right_cancel (b := w x₀) ?_
    rw [neg_mul, h1, h1, hQ01, hF.commute.eq, mul_neg]
  obtain ⟨p, hp1, hp⟩ := (isUnitPair_coe (e := fun k => Q (g k)) hQ01).exists_conj_eq
    (isUnitPair_coe hc01)
  let p₀ : unitary ℍ[ℝ] := ⟨p, mem_unitary_of_norm hp1⟩
  have hp₀ : ∀ k, Q (g k) * p₀ = p₀ * c k := fun k => Subtype.ext (hp k)
  -- the translations over the elements of the group
  let κ : G →* MulAut (unitary ℍ[ℝ]) := MonoidHom.mk' (fun g => MulAut.conj (Q g)) fun g h => by
    rcases ht.mul g h with h1 | h1
    · rw [← map_mul]
      exact congrArg MulAut.conj (Subtype.ext h1)
    · rw [← map_mul, show Q (g * h) = -(Q g * Q h) from Subtype.ext h1]
      ext v : 1
      simp [MulAut.conj_apply, mul_assoc]
  let S : Subgroup ((X ≃ₜ X) × G) :=
    { carrier := {s | ∀ x, F (s.1 x) = s.2 • F x ∧ p₀ * w (s.1 x) = κ s.2 (p₀ * w x)}
      one_mem' := fun x => by simp
      mul_mem' := fun {s t} hs ht x => by
        simp only [Prod.fst_mul, Prod.snd_mul, Homeomorph.mul_apply, map_mul κ, mul_smul,
          MulAut.mul_apply]
        rw [(hs _).1, (ht _).1, (hs _).2, (ht _).2]
        exact ⟨rfl, rfl⟩
      inv_mem' := fun {s} hs x => by
        have h1 := hs (s.1.symm x)
        rw [s.1.apply_symm_apply] at h1
        simp only [Prod.fst_inv, Prod.snd_inv, Homeomorph.inv_apply, map_inv κ]
        rw [h1.1, h1.2, inv_smul_smul, MulAut.inv_apply_self]
        exact ⟨rfl, rfl⟩ }
  have hS : ∀ k, (T k, g k) ∈ S := fun k x => ⟨hF.map_apply k x, by
    show p₀ * w (T k x) = Q (g k) * (p₀ * w x) * (Q (g k))⁻¹
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, hcw, ← mul_assoc, ← mul_assoc, hp₀]⟩
  have hfib : ∀ x y, F x = F y → w x = w y := fun x y hxy => by
    obtain ⟨σ, hσ, rfl⟩ := hF.exists_eq x y hxy
    obtain ⟨⟨σ, k⟩, hs, rfl⟩ := (Subgroup.closure_le (S.map (MonoidHom.fst _ _))).2
      (range_subset_iff.2 fun k => Subgroup.mem_map_of_mem (MonoidHom.fst _ _) (hS k)) hσ
    have h1 := hs x
    have h2 : k = 1 := ht.eq_one_of_smul_eq k (Ψ (F x)) (by
      rw [← hΨG k _ (hmem x), ← h1.1]
      exact congrArg Ψ hxy.symm)
    rw [h2, map_one] at h1
    exact (mul_left_cancel h1.2).symm
  let u : P → unitary ℍ[ℝ] := fun y => if hy : ∃ x, F x = y then p₀ * w hy.choose else 1
  have hu : ∀ x, u (F x) = p₀ * w x := fun x => by
    have hx : ∃ x', F x' = F x := ⟨x, rfl⟩
    simp only [u, dif_pos hx]
    rw [hfib _ _ hx.choose_spec]
  refine ⟨u, fun y hy => ?_, fun k y hy => ?_⟩
  · obtain ⟨x, rfl⟩ : y ∈ range F := hF.range_eq.symm ▸ hy
    obtain ⟨ψ, hxψ, hψ⟩ := hF.isLocalHomeomorph x
    have hr : ∀ z ∈ ψ.target, F (ψ.symm z) = z := fun z hz => by rw [hψ, ψ.right_inv hz]
    obtain ⟨V, h, -, hV, hxV, -, hh⟩ := PropertyP.exists_isPureGauge (fun i => (hA i).1)
      (fun i => (hA i).2.1) (hflat _ hy) fun y hy => hy
    refine ⟨V, _, hV, hxV, hh.const_mul hV (p₀ * w x * (h (Ψ (F x)))⁻¹), ?_⟩
    obtain ⟨W, ⟨hW, hWc⟩, hWs⟩ := (path_connected_basis (F x)).mem_iff.1 (Filter.inter_mem
      (ψ.open_target.mem_nhds (x := F x) (by rw [hψ]; exact ψ.map_source hxψ))
      ((hΨ.isOpen_inter_preimage hO hV).mem_nhds ⟨hy, hxV⟩))
    filter_upwards [hW] with z hz
    obtain ⟨δ, hδ⟩ := hWc.joinedIn _ (mem_of_mem_nhds hW) z hz
    let γ : Path x (ψ.symm z) :=
      { toFun := fun t => ψ.symm (δ t)
        continuous_toFun := ψ.continuousOn_symm.comp_continuous δ.continuous fun t => (hWs (hδ t)).1
        source' := by rw [δ.source, hψ, ψ.left_inv hxψ]
        target' := by rw [δ.target] }
    have h1 := hτ V h hV hh γ fun t => by
      show Ψ (F (ψ.symm (δ t))) ∈ V
      rw [hr _ (hWs (hδ t)).1]
      exact (hWs (hδ t)).2.2
    have h2 := hr z (hWs hz).1
    rw [← h2, hu, hw γ, h1, Function.comp_apply, Function.comp_apply, Function.comp_apply,
      Function.comp_apply, h2]
    group
  · obtain ⟨x, rfl⟩ : y ∈ range F := hF.range_eq.symm ▸ hy
    obtain ⟨⟨σ, k⟩, hs, rfl⟩ := (Subgroup.closure_le (S.map (MonoidHom.snd _ _))).2
      (range_subset_iff.2 fun k => Subgroup.mem_map_of_mem (MonoidHom.snd _ _) (hS k))
      (hg ▸ Subgroup.mem_top k)
    have h1 := hs x
    show (u (k • F x) : ℍ[ℝ]) * Q k = Q k * u (F x)
    rw [← h1.1, hu, hu, h1.2]
    refine congrArg Subtype.val (?_ : κ k (p₀ * w x) * Q k = Q k * (p₀ * w x))
    exact inv_mul_cancel_right _ _

/-- **Flat connections near odd tori have twisted frames** along every map. -/
theorem HasTorusCover.exists_isTwistedFrame (h : HasTorusCover q O) (hΨ : ContinuousOn Ψ O)
    (hΨG : ∀ (k : G), ∀ y ∈ O, Ψ (k • y) = k • Ψ y) (ht : IsTwist e q) (hA : IsConnection I q A)
    (hflat : ∀ y ∈ O, ∀ᶠ x in 𝓝 (Ψ y), ∀ i j, curvature he A i j x = 0) :
    ∃ u, IsTwistedFrame I e q A Ψ O u := by
  obtain ⟨Y, _, _, F, T, g, hF, hg, hq⟩ := h
  exact hF.exists_isTwistedFrame hg hq hΨ hΨG ht hA hflat

end FurtherProofs.PropertyP
