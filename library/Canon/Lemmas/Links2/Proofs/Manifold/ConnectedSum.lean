import Canon.Bridge.Proofs.Manifold.ConnectedSum
import Canon.Bridge.Proofs.Manifold.ConnectedSumConverse
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Mathlib.Topology.Separation.Connected

/-!
# Oriented connected sums of smooth manifolds

Both `Canon.IsOrientedConnectedSum` and the official `Manifold3.IsConnectedSum` say that an oriented
smooth manifold is covered by two punctured summands that overlap in a punctured ball.  The first
matches the two balls by reversing the radius, the second by inversion in the unit sphere.  In every
positive dimension they agree for connected Hausdorff manifolds, with or without boundary.  In
dimension zero both give the empty manifold for two points.

## Main results

* `Published2.Links.ConnectedSum.isOrientedConnectedSum_iff`: the two notions agree.
* `Published2.Links.ConnectedSum.isEmpty_of_isConnectedSum`,
  `Published2.Links.ConnectedSum.isOrientedConnectedSum_of_isEmpty`: dimension zero.
-/

noncomputable section

open Set Metric Function Filter Topology Module
open EuclideanGeometry (inversion)
open Manifold.Orientation (preservesAt_iff_other)
open scoped Manifold ContDiff

namespace Published2.Links.ConnectedSum

open Canon Canon.PuncturedSum

variable {m : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (V m) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- Moving the points of a chart away from its centre preserves orientation: on the ray from the
centre through a point the map is the identity far out. -/
theorem preservesOrientationAt_pushDisc [T2Space M] {i : V m → M} (hi : Injective i)
    (hl : IsLocalDiffeomorph (𝓡 (m + 1)) I ∞ i) (o : ManifoldOrientation I M) {a : M}
    (ha : a ≠ i 0) : PreservesOrientationAt o o (pushDisc i) a := by
  by_cases hr : a ∈ range i
  · obtain ⟨x, rfl⟩ := hr
    have hx : x ≠ 0 := fun e => ha (congrArg i e)
    have hx' := norm_pos_iff.2 hx
    have hne : ∀ y ∈ (fun t : ℝ => i (t • x)) '' Ici 1, y ≠ i 0 := by
      rintro _ ⟨t, ht, rfl⟩ e
      exact smul_ne_zero (zero_lt_one.trans_le ht).ne' hx (hi e)
    have hd := fun y hy => isLocalDiffeomorphAt_pushDisc hi hl (hne y hy)
    have hs : IsPreconnected ((fun t : ℝ => i (t • x)) '' Ici 1) :=
      isPreconnected_Ici.image _ (hl.contMDiff.continuous.comp (by fun_prop)).continuousOn
    have hfar : 16 < ‖(1 + 17 / ‖x‖) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ hx'.ne']
      linarith
    refine PreservesOrientationAt.of_isPreconnected (x := i ((1 + 17 / ‖x‖) • x)) hs
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hd y hy) (by simp))
      ⟨_, mem_Ici.2 (le_add_of_nonneg_right (by positivity)), rfl⟩
      ((preservesOrientationAt_id _).congr ?_) ⟨1, self_mem_Ici, congrArg i (one_smul ℝ x)⟩
    filter_upwards [(hl.isOpenMap _ (isOpen_lt continuous_const continuous_norm)).mem_nhds
      (mem_image_of_mem i hfar)]
    rintro _ ⟨w, hw, rfl⟩
    refine pushDisc_of_forall hi fun v e => ?_
    have hw' : (16 : ℝ) < ‖w‖ := hw
    rw [← hi e, norm_smul, Real.norm_of_nonneg (by norm_num)] at hw'
    linarith
  · exact (preservesOrientationAt_id a).congr
      (pushDisc_eventuallyEq hi hl.contMDiff.continuous hr)

/-- Inversion keeps the non-zero vectors. -/
theorem inversion_ne_zero {x : V m} (hx : x ≠ 0) : inversion 0 1 x ≠ 0 :=
  (EuclideanGeometry.inversion_eq_center one_ne_zero).not.2 hx

section Overlap

variable {M N P : Type*} {i₁ : V m → M} {i₂ : V m → N} {j₁ : M → P} {j₂ : N → P}
  (hi₁ : Injective i₁) (hi₂ : Injective i₂)
  (hg : ∀ x : V m, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (inversion 0 1 x)))
include hi₁ hi₂ hg

/-- Two punctured summands glued by inversion have a point in common exactly when it has inverse
parameters in the two balls. -/
theorem eq_iff_exists_inversion (hj₁ : InjOn j₁ {i₁ 0}ᶜ) (hj₂ : InjOn j₂ {i₂ 0}ᶜ)
    (hn : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)) {a : M} (ha : a ≠ i₁ 0) {b : N}
    (hb : b ≠ i₂ 0) : j₁ a = j₂ b ↔ ∃ x, x ≠ 0 ∧ a = i₁ x ∧ b = i₂ (inversion 0 1 x) := by
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxa⟩ := hn.subset ⟨⟨a, ha, rfl⟩, b, hb, e.symm⟩
    obtain rfl : i₁ x = a := hj₁ (fun h => hx (hi₁ h)) ha hxa
    exact ⟨x, hx, rfl, hj₂ hb (fun h => inversion_ne_zero hx (hi₂ h)) (e.symm.trans (hg x hx))⟩
  · rintro ⟨x, hx, rfl, rfl⟩
    exact hg x hx

/-- Every point of the first punctured summand is still covered after the points of both summands
are moved away from the centres. -/
theorem exists_pushDisc_or {a : M} (ha : a ≠ i₁ 0) :
    (∃ a', a' ≠ i₁ 0 ∧ j₁ (pushDisc i₁ a') = j₁ a) ∨
      ∃ b, b ≠ i₂ 0 ∧ j₂ (pushDisc i₂ b) = j₁ a := by
  by_cases h : ∀ x, a = i₁ x → 1 / 2 < ‖x‖
  · obtain ⟨a', ha', rfl⟩ := exists_pushDisc_eq hi₁ h
    exact .inl ⟨a', ha', rfl⟩
  · push Not at h
    obtain ⟨x, rfl, hx⟩ := h
    have hx0 : x ≠ 0 := fun e => ha (congrArg i₁ e)
    obtain ⟨b, hb, e⟩ := exists_pushDisc_eq hi₂ (b := i₂ (inversion 0 1 x))
      fun y e => hi₂ e ▸ half_lt_norm_inversion hx0 hx
    exact .inr ⟨b, hb, by rw [e, hg x hx0]⟩

end Overlap

/-- A map of a punctured summand, after the points of the summand are moved away from the puncture,
is still an embedding onto an open subset that preserves orientation. -/
theorem isLocalDiffeomorph_comp_pushDisc [T2Space M] {i : V m → M} (hi : Injective i)
    (hl : IsLocalDiffeomorph (𝓡 (m + 1)) I ∞ i) {j : M → P}
    (hj : IsLocalDiffeomorphOn I I ∞ j {i 0}ᶜ) (hji : InjOn j {i 0}ᶜ)
    {oM : ManifoldOrientation I M} {oP : ManifoldOrientation I P}
    (ho : ∀ x, x ≠ i 0 → PreservesOrientationAt oM oP j x) {c : M} (hc : c = i 0) :
    IsLocalDiffeomorph I I ∞ (fun p : puncturedAt I c => j (pushDisc i p)) ∧
      Injective (fun p : puncturedAt I c => j (pushDisc i p)) ∧
      IsOrientationPreserving (oM.restrict (puncturedAt I c)) oP
        fun p : puncturedAt I c => j (pushDisc i p) := by
  subst hc
  have hp := fun p : puncturedAt I (i 0) => isLocalDiffeomorphAt_pushDisc hi hl p.2
  have hq := fun p : puncturedAt I (i 0) => hj ⟨_, pushDisc_ne hi p.2⟩
  have hv := (puncturedAt I (i 0)).isLocalDiffeomorph_val (I := I) (n := ∞)
  have hpq := fun p => (hp p).comp (K := I) (P := P) (hq p)
  refine ⟨fun p => (hv p).comp (K := I) (P := P) (hpq p), fun p q e => Subtype.ext
    (injOn_pushDisc hi p.2 q.2 (hji (pushDisc_ne hi p.2) (pushDisc_ne hi q.2) e)), fun p => ?_⟩
  exact ((ho _ (pushDisc_ne hi p.2)).comp (preservesOrientationAt_pushDisc hi hl oM p.2)
    ((hq p).mdifferentiableAt (by simp)) ((hp p).mdifferentiableAt (by simp))).comp
      (oM.isOrientationPreserving_restrict _ p) ((hpq p).mdifferentiableAt (by simp))
      ((hv p).mdifferentiableAt (by simp))

/-- A smooth chart that preserves a constant orientation, taken after a diffeomorphism that carries
the standard orientation to the constant one, is an oriented disc. -/
theorem isOrientedDisc_comp {i : V m → M} (hi : Injective i)
    (hl : IsLocalDiffeomorph (𝓡 (m + 1)) I ∞ i)
    {oE : _root_.Orientation ℝ (V m) (Fin (finrank ℝ (V m)))} {o : ManifoldOrientation I M}
    (ho : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace oE) o i)
    (D : V m ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ V m)
    (hD : IsOrientationPreserving (standardOrientation (m + 1))
      (ManifoldOrientation.ofVectorSpace oE) D) : IsOrientedDisc o (i ∘ D) :=
  .of_isOrientationPreserving (.of_continuous_injective_isOpenMap
    (hl.contMDiff.continuous.comp D.continuous) (hi.comp D.injective)
    (hl.isOpenMap.comp D.toHomeomorph.isOpenMap))
    (fun v => (D.isLocalDiffeomorph v).comp (K := I) (P := M) (hl _)) fun v =>
      PreservesOrientationAt.comp (ho (D v)) (hD v) ((hl _).mdifferentiableAt (by simp))
        ((D.isLocalDiffeomorph v).mdifferentiableAt (by simp))

/-- In positive dimension a connected sum glued by inversion of connected Hausdorff manifolds is one
glued by reversing the radius. -/
theorem isOrientedConnectedSum_of_isConnectedSum [T2Space M] [T2Space N] [ConnectedSpace M]
    [ConnectedSpace N] {oM : ManifoldOrientation I M} {oN : ManifoldOrientation I N}
    {oP : ManifoldOrientation I P}
    (h : Manifold3.IsConnectedSum (Manifold.Orientation.ofOther oM)
      (Manifold.Orientation.ofOther oN) (Manifold.Orientation.ofOther oP)) :
    IsOrientedConnectedSum oM oN oP := by
  obtain ⟨i₁, i₂, j₁, j₂, hl₁, hi₁, hl₂, hi₂, ⟨oE, ho₁, ho₂⟩, hj₁, hji₁, hj₂, hji₂, hp₁, hp₂,
    hc, hn, hg⟩ := Manifold3.isConnectedSum_iff_mapsInto.1 h
  rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_ofModel] at ho₁
  rw [← Manifold.Orientation.reverses_toOther_iff, Manifold.Orientation.toOther_ofModel] at ho₂
  obtain ⟨L, hL⟩ := exists_isometry_isOrientationPreserving oE
  -- the discs are the two charts, shrunk eight times and turned into standard position
  let D : V m ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ V m :=
    (eightfold m).trans L.toContinuousLinearEquiv.toDiffeomorph
  have hD : ∀ v, D v = (8 : ℝ) • L v := fun v => L.map_smul 8 v
  have hD0 : D 0 = 0 := by rw [hD, map_zero, smul_zero]
  have hDo : IsOrientationPreserving (standardOrientation (m + 1))
      (ManifoldOrientation.ofVectorSpace oE) D := fun v =>
    PreservesOrientationAt.comp (g := L) (hL _) (isOrientationPreserving_eightfold v)
      ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _).mdifferentiableAt (by simp))
      (((eightfold m).isLocalDiffeomorph v).mdifferentiableAt (by simp))
  obtain ⟨hψ₁, hψi₁, hψo₁⟩ := isLocalDiffeomorph_comp_pushDisc hi₁ hl₁ hj₁ hji₁
    (fun x hx => (preservesAt_iff_other _ _ j₁ x).1 (hp₁ x hx)) (congrArg i₁ hD0)
  obtain ⟨hψ₂, hψi₂, hψo₂⟩ := isLocalDiffeomorph_comp_pushDisc hi₂ hl₂ hj₂ hji₂
    (fun x hx => (preservesAt_iff_other _ _ j₂ x).1 (hp₂ x hx)) (congrArg i₂ hD0)
  refine ⟨inferInstance, inferInstance, i₁ ∘ D, i₂ ∘ D, _, _,
    { disc₁ := isOrientedDisc_comp hi₁ hl₁ ho₁ D hDo
      disc₂ := isOrientedDisc_comp hi₂ hl₂ ho₂ D hDo
      isLocalDiffeomorph₁ := hψ₁
      isLocalDiffeomorph₂ := hψ₂
      injective₁ := hψi₁
      injective₂ := hψi₂
      orientation₁ := hψo₁
      orientation₂ := hψo₂
      cover := ?_
      eq_iff := ?_ }⟩
  · refine eq_univ_of_forall fun z => ?_
    rcases hc.symm ▸ mem_univ z with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rcases exists_pushDisc_or hi₁ hi₂ hg ha with ⟨a', ha', e⟩ | ⟨b, hb, e⟩
      · exact .inl ⟨⟨a', fun h => ha' (h.trans (congrArg i₁ hD0))⟩, e⟩
      · exact .inr ⟨⟨b, fun h => hb (h.trans (congrArg i₂ hD0))⟩, e⟩
    · have hg' : ∀ x : V m, x ≠ 0 → j₂ (i₂ x) = j₁ (i₁ (inversion 0 1 x)) := fun x hx => by
        rw [hg _ (inversion_ne_zero hx), EuclideanGeometry.inversion_inversion _ one_ne_zero]
      rcases exists_pushDisc_or hi₂ hi₁ hg' hb with ⟨b', hb', e⟩ | ⟨a, ha, e⟩
      · exact .inr ⟨⟨b', fun h => hb' (h.trans (congrArg i₂ hD0))⟩, e⟩
      · exact .inl ⟨⟨a, fun h => ha (h.trans (congrArg i₁ hD0))⟩, e⟩
  · intro p q
    have hp : (p : M) ≠ i₁ 0 := fun h => p.2 (h.trans (congrArg i₁ hD0.symm))
    have hq : (q : N) ≠ i₂ 0 := fun h => q.2 (h.trans (congrArg i₂ hD0.symm))
    refine (eq_iff_exists_inversion hi₁ hi₂ hg hji₁ hji₂ hn (pushDisc_ne hi₁ hp)
      (pushDisc_ne hi₂ hq)).trans ⟨?_, ?_⟩
    · rintro ⟨x, hx, e₁, e₂⟩
      obtain ⟨v, hv, hpv, rfl⟩ := exists_of_pushDisc_eq hi₁ hp e₁
      obtain ⟨w, hw, hqw, hwv⟩ := exists_of_pushDisc_eq hi₂ hq e₂
      obtain ⟨u, hu, t, ht, rfl, rfl⟩ := (radialPush_eq_inversion_iff hv hw).1 hwv
      refine ⟨L.symm u, by simpa using hu, t, ht, ?_, ?_⟩
      · simpa [hD] using hpv
      · simpa [hD] using hqw
    · rintro ⟨u, hu, t, ht, e₁, e₂⟩
      have hu' : L u ∈ sphere (0 : V m) 1 := by simpa using hu
      have hu0 : L u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨L u, hu'⟩
      have hv : t • L u ≠ 0 := smul_ne_zero ht.1.ne' hu0
      have hw : (1 - t) • L u ≠ 0 := smul_ne_zero (sub_pos.2 ht.2).ne' hu0
      simp only [comp_apply, hD, map_smul] at e₁ e₂
      refine ⟨radialPush (t • L u), radialPush_ne_zero hv, ?_, ?_⟩
      · rw [e₁, pushDisc_apply hi₁]
      · rw [e₂, pushDisc_apply hi₂, (radialPush_eq_inversion_iff hv hw).2 ⟨_, hu', t, ht, rfl, rfl⟩]

end Published2.Links.ConnectedSum

namespace Published2.Links.ConnectedSum

open Canon

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

/-- **Oriented connected sums agree** in every positive dimension: for Hausdorff manifolds over one
model with corners, `P` is a connected sum of `M` and `N` in the sense of the proofs exactly when
`M` and `N` are connected and `P` is their connected sum in the official sense. -/
theorem isOrientedConnectedSum_iff [T2Space M] [T2Space N] (hn : n ≠ 0)
    (oM : ManifoldOrientation I M) (oN : ManifoldOrientation I N) (oP : ManifoldOrientation I P) :
    IsOrientedConnectedSum oM oN oP ↔ ConnectedSpace M ∧ ConnectedSpace N ∧
      Manifold3.IsConnectedSum (Manifold.Orientation.ofOther oM) (Manifold.Orientation.ofOther oN)
        (Manifold.Orientation.ofOther oP) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ⟨fun h => ⟨h.1, h.2.1, h.isConnectedSum⟩,
    fun ⟨_, _, h⟩ => isOrientedConnectedSum_of_isConnectedSum h⟩

/-- In dimension zero connected manifolds are points, and the official notion gives them the empty
manifold as their connected sum. -/
theorem isEmpty_of_isConnectedSum {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 0)) H}
    [IsManifold I ∞ M] [IsManifold I ∞ N] [IsManifold I ∞ P] [ConnectedSpace M] [ConnectedSpace N]
    {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
    {oP : Manifold.Orientation I P} (h : Manifold3.IsConnectedSum oM oN oP) : IsEmpty P := by
  obtain ⟨i₁, i₂, U₁, U₂, k₁, k₂, -, -, -, -, -, -, -, hk₁, -, -, hk₂, -, -, hc, -⟩ := h
  have : Subsingleton H := I.injective.subsingleton
  have : DiscreteTopology M := ChartedSpace.discreteTopology H M
  have : DiscreteTopology N := ChartedSpace.discreteTopology H N
  have : Subsingleton M := PreconnectedSpace.trivial_of_discrete
  have : Subsingleton N := PreconnectedSpace.trivial_of_discrete
  refine ⟨fun p => ?_⟩
  rcases hc.symm ▸ mem_univ p with hp | hp
  · exact hk₁.mapsTo hp (Subsingleton.elim _ _)
  · exact hk₂.mapsTo hp (Subsingleton.elim _ _)

/-- In dimension zero two points of opposite signs have the empty manifold as a connected sum in the
sense of the proofs. -/
theorem isOrientedConnectedSum_of_isEmpty {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) ∞ P] [IsEmpty P]
    (o : ManifoldOrientation (𝓡 0) P) :
    IsOrientedConnectedSum (standardOrientation 0) (-standardOrientation 0) o := by
  have : IsEmpty (puncturedAt (𝓡 0) (id (0 : EuclideanSpace ℝ (Fin 0)))) :=
    ⟨fun p => p.2 (Subsingleton.elim _ _)⟩
  have hd : IsOrientedDisc (standardOrientation 0) (id : EuclideanSpace ℝ (Fin 0) → _) :=
    .of_isOrientationPreserving .id (Diffeomorph.refl (𝓡 0) _ ∞).isLocalDiffeomorph
      (isOrientationPreserving_id _)
  exact ⟨inferInstance, inferInstance, id, id, isEmptyElim, isEmptyElim,
    { disc₁ := hd
      disc₂ := by rwa [neg_neg]
      isLocalDiffeomorph₁ := isEmptyElim
      isLocalDiffeomorph₂ := isEmptyElim
      injective₁ := isEmptyElim
      injective₂ := isEmptyElim
      orientation₁ := isEmptyElim
      orientation₂ := isEmptyElim
      cover := Subsingleton.elim _ _
      eq_iff := isEmptyElim }⟩

end Published2.Links.ConnectedSum

end
