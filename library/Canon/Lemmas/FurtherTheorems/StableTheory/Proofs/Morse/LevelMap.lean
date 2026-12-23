/-
Maps between regular levels which extend to local diffeomorphisms.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Level

/-!
# Maps between regular levels

A map to a regular level which extends to a collar is a local diffeomorphism, and it preserves
orientation if the extension does so and goes to the upper side.

## Main results

* `FurtherTheorems.StableTheory.IsLevel.isLocalDiffeomorphAt_of_collar`: maps from a collared manifold.
* `FurtherTheorems.StableTheory.IsLevel.isLocalDiffeomorphAt_map`: maps between levels.
* `FurtherTheorems.StableTheory.IsLevel.exists_diffeomorph`: a diffeomorphism of the ambient manifolds
  which carries level to level gives a diffeomorphism of the levels.
-/

open scoped Manifold ContDiff Topology
open Set Function Module BordismB Filter

noncomputable section

namespace FurtherTheorems.StableTheory

/-- A triangular map with positive first entry carries a product orientation as its second
component does. -/
theorem carriesOrientation_triangular {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {A : E →L[ℝ] E'}
    (h : Manifold.CarriesOrientation w w' A) (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (b : E') {c : ℝ} (hc : 0 < c) {D : ℝ × E →L[ℝ] ℝ × E'}
    (hD : ∀ s v, D (s, v) = (c * s, s • b + A v)) :
    Manifold.CarriesOrientation (E := ℝ × E) (E' := ℝ × E') (_root_.Orientation.prod w₁ w)
      (_root_.Orientation.prod w₁ w') D := by
  obtain ⟨A', hA', -⟩ := _root_.id h
  have hA : Bijective A := by
    rw [show ⇑A = ⇑A' from funext fun v => (hA' v).symm]
    exact A'.bijective
  let T : ℝ × ℝ → ℝ × E →L[ℝ] ℝ × E' := fun p =>
    (p.1 • ContinuousLinearMap.fst ℝ ℝ E).prod
      (p.2 • (ContinuousLinearMap.fst ℝ ℝ E).smulRight b + A.comp (ContinuousLinearMap.snd ℝ ℝ E))
  have hTa : ∀ p s v, T p (s, v) = (p.1 * s, p.2 • s • b + A v) := fun p s v => rfl
  have hbij : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), Bijective (T p) := fun p hp => by
    refine ⟨fun v v' hv => ?_, fun u => ?_⟩
    · obtain ⟨s, v⟩ := v
      obtain ⟨s', v'⟩ := v'
      rw [hTa, hTa, Prod.mk.injEq, mul_right_inj' (mem_Ioi.1 hp.1).ne'] at hv
      obtain ⟨rfl, h2⟩ := hv
      rw [add_right_inj] at h2
      rw [hA.1 h2]
    · obtain ⟨v, hv⟩ := hA.2 (u.2 - p.2 • (u.1 / p.1) • b)
      refine ⟨(u.1 / p.1, v), ?_⟩
      rw [hTa, hv, mul_div_cancel₀ _ (mem_Ioi.1 hp.1).ne', add_sub_cancel]
  have hT0 : T (1, 0) = (ContinuousLinearMap.id ℝ ℝ).prodMap A := by
    ext v <;> simp [T]
  have hTc : ContinuousOn T (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
    ((ContinuousLinearMap.prodL ℝ).continuous.comp ((continuous_fst.smul continuous_const).prodMk
      ((continuous_snd.smul continuous_const).add continuous_const))).continuousOn
  have := Manifold.CarriesOrientation.of_isPreconnected (w := _root_.Orientation.prod w₁ w)
    (w' := _root_.Orientation.prod w₁ w')
    (isPreconnected_Ioi.prod isPreconnected_univ) hTc hbij (x₀ := ((1 : ℝ), (0 : ℝ)))
    (mk_mem_prod (mem_Ioi.2 one_pos) (mem_univ _))
    (hT0 ▸ (Manifold.CarriesOrientation.id w₁).prodMap h)
    (x := (c, (1 : ℝ))) (mk_mem_prod (mem_Ioi.2 hc) (mem_univ _))
  rwa [show T (c, 1) = D from ContinuousLinearMap.ext fun p => by
    rw [show p = (p.1, p.2) from rfl, hTa, hD, one_smul]] at this

variable {m : ℕ} {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (m + 1)) Y]
  [IsManifold (𝓡∂ (m + 1)) ∞ Y] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {o' : Manifold.Orientation (𝓡∂ (m + 1)) Y} {g : X → ℝ} {g' : Y → ℝ}
  {L L' : ClosedOrientedManifold m} {β : ℝ × L.carrier → X} {β' : ℝ × L'.carrier → Y} {η η' : ℝ}

namespace IsLevel

/-- The inclusion of the level is continuous. -/
theorem continuous_incl (h : IsLevel o g L β η) : Continuous fun y => β (0, y) :=
  continuous_iff_continuousAt.2 fun y =>
    ((h.isLocalDiffeomorphAt (0, y) (by simpa using h.pos)).contMDiffAt.continuousAt).comp
      (Continuous.continuousAt (by fun_prop))

/-- The inclusion of the level. -/
def incl (h : IsLevel o g L β η) : C(L.carrier, X) :=
  ⟨fun y => β (0, y), h.continuous_incl⟩

/-- The inclusion of the level is injective. -/
theorem injective_incl (h : IsLevel o g L β η) : Injective fun y => β (0, y) := fun y y' e =>
  (Prod.mk.inj (h.injOn (show |(0 : ℝ)| < η by simpa using h.pos)
    (show |(0 : ℝ)| < η by simpa using h.pos) e)).2

/-- The points of the level are the zeros of the function. -/
theorem range_incl (h : IsLevel o g L β η) : range (fun y => β (0, y)) = {x | g x = 0} := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    exact h.apply_eq (0, y) (by simpa using h.pos)
  · obtain ⟨p, hp, rfl⟩ := h.exists_eq x (by rw [show g x = 0 from hx, abs_zero]; exact h.pos)
    refine ⟨p.2, ?_⟩
    have h0 : p.1 = 0 := (h.apply_eq p hp).symm.trans hx
    show β (0, p.2) = β p
    rw [← h0]

section Collar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S]
  [ChartedSpace G S] [IsManifold J ∞ S] [BoundarylessManifold J S]

/-- A map to a level is a local diffeomorphism if it extends to a collar,
and it preserves orientation if the extension does so and goes up. -/
theorem isLocalDiffeomorphAt_of_collar [T2Space Y] (h' : IsLevel o' g' L' β' η')
    {B : ℝ × S → Y} {u : S → L'.carrier} {z : S}
    (hB : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓡∂ (m + 1)) ∞ B (0, z))
    (hu : ∀ᶠ y in 𝓝 z, β' (0, u y) = B (0, y)) :
    IsLocalDiffeomorphAt J (𝓡 m) ∞ u z ∧ ∀ (_ : IsManifold J 1 S) (oS : Manifold.Orientation J S),
      (Manifold.lineOrientation.prod oS).PreservesAt o' B (0, z) →
        (∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ g' (B (s, z))) → oS.PreservesAt L'.orientation u z := by
  have h0' : ∀ y : L'.carrier, |((0 : ℝ), y).1| < η' := fun y => by simpa using h'.pos
  let i : S → ℝ × S := fun y => (0, y)
  have hi : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ i := contMDiff_const.prodMk contMDiff_id
  -- the map is continuous
  have hemb : Topology.IsClosedEmbedding fun y => β' (0, y) :=
    h'.continuous_incl.isClosedEmbedding h'.injective_incl
  have hcu : ContinuousAt u z := by
    refine hemb.isInducing.continuousAt_iff.2 (ContinuousAt.congr ?_ (hu.mono fun y hy => hy.symm))
    exact hB.contMDiffAt.continuousAt.comp (f := i) hi.continuous.continuousAt
  -- read in the bicollar
  have a := h'.isLocalDiffeomorphAt (0, u z) (h0' _)
  have hz : B (0, z) = β' (0, u z) := hu.self_of_nhds.symm
  set Ψ : ℝ × S → ℝ × L'.carrier := a.localInverse ∘ B
  have hΨ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ Ψ (0, z) :=
    IsLocalDiffeomorphAt.comp _ _ hB (by
      rw [hz]
      exact a.localInverse_isLocalDiffeomorphAt)
  have hΨu : ∀ᶠ y in 𝓝 z, Ψ (0, y) = (0, u y) := by
    have hc : Tendsto (fun y => ((0 : ℝ), u y)) (𝓝 z) (𝓝 (0, u z)) :=
      (continuousAt_const.prodMk hcu)
    filter_upwards [hu, hc.eventually a.localInverse_eventuallyEq_left] with y hy hy'
    show a.localInverse (B (0, y)) = _
    rw [← hy]
    exact hy'
  have hus : ∀ᶠ y in 𝓝 z, ContMDiffAt J (𝓡 m) ∞ u y := by
    obtain ⟨Φ, hzΦ, hΦ⟩ := hΨ
    filter_upwards [hΨu.eventually_nhds,
      hi.continuous.continuousAt.eventually (Φ.open_source.mem_nhds hzΦ)] with y hy hyΦ
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞ Ψ (i y) :=
      ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hyΦ))).congr_of_eventuallyEq
        (eventually_of_mem (Φ.open_source.mem_nhds hyΦ) fun q hq => hΦ hq)
    exact (contMDiff_snd.contMDiffAt.comp y (h1.comp y (hi y))).congr_of_eventuallyEq
      (hy.mono fun q hq => (congrArg Prod.snd hq).symm)
  -- the differential is triangular
  let D : ℝ × F →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓡 m)) Ψ (0, z)
  let A : F →L[ℝ] EuclideanSpace ℝ (Fin m) := mfderiv J (𝓡 m) u z
  have hDb : Bijective D := (hΨ.mfderivToContinuousLinearEquiv (n := ∞) (by simp)).bijective
  have hud : MDifferentiableAt J (𝓡 m) u z := hus.self_of_nhds.mdifferentiableAt (by simp)
  have hΨd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod (𝓡 m)) Ψ (0, z) :=
    hΨ.contMDiffAt.mdifferentiableAt (by simp)
  have hDA : ∀ v, D (0, v) = (0, A v) := fun v => by
    have h1 := hΨd.hasMFDerivAt.comp z
      ((hasMFDerivAt_const (I := J) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) z).prodMk (hasMFDerivAt_id z))
    have h2 := (hasMFDerivAt_const (I := J) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) z).prodMk hud.hasMFDerivAt
    have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq (hΨu.mono fun y hy => hy.symm)) h2
    exact congrArg (fun T : F →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) => T v) h3
  let c : ℝ := (D (1, 0)).1
  have hDc : ∀ s v, D (s, v) = (c * s, s • (D (1, 0)).2 + A v) := fun s v => by
    have h1 : (s, v) = s • ((1 : ℝ), (0 : F)) + (0, v) := by
      ext <;> simp
    rw [h1, map_add, map_smul, hDA]
    ext <;> simp [c, mul_comm]
  have hc0 : c ≠ 0 := fun h0 => by
    obtain ⟨⟨s, v⟩, hv⟩ := hDb.2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))
    rw [hDc, h0, zero_mul] at hv
    exact zero_ne_one (congrArg Prod.fst hv)
  have hA : Bijective A := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
    · exact congrArg Prod.snd (hDb.1 ((hDA v).trans (by rw [hv]; exact (map_zero D).symm)))
    · obtain ⟨⟨s, w⟩, hw⟩ := hDb.2 (0, v)
      have hs : s = 0 := by
        rw [hDc] at hw
        exact (mul_eq_zero.1 (congrArg Prod.fst hw)).resolve_left hc0
      rw [hs, hDA] at hw
      exact ⟨w, congrArg Prod.snd hw⟩
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hus hA, fun _ oS ho hs => ?_⟩
  have hΨz : Ψ (0, z) = (0, u z) := hΨu.self_of_nhds
  have hback : β' ∘ Ψ =ᶠ[𝓝 (0, z)] B := by
    have h1 := a.localInverse_eventuallyEq_right
    rw [← hz] at h1
    exact hB.contMDiffAt.continuousAt.eventually h1
  have hΨo : (Manifold.lineOrientation.prod oS).PreservesAt
      (Manifold.lineOrientation.prod L'.orientation) Ψ (0, z) := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := β') (o'' := o')
      (by rw [hΨz]; exact h'.preservesAt _ (h0' _)) ?_
      (by rw [hΨz]; exact a.contMDiffAt.mdifferentiableAt (by simp)) hΨd
    exact ho.congr_of_eventuallyEq hback.symm
  let w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := Manifold.lineOrientation.toFun 0
  let w : _root_.Orientation ℝ F (Fin (finrank ℝ F)) := oS.toFun z
  let w' : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin m))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) := L'.orientation.toFun (u z)
  have hDo : Manifold.CarriesOrientation (E := ℝ × F) (E' := ℝ × EuclideanSpace ℝ (Fin m))
      (_root_.Orientation.prod w₁ w) (_root_.Orientation.prod w₁ w') D := by
    have e : (show _root_.Orientation ℝ (ℝ × EuclideanSpace ℝ (Fin m)) (Fin (finrank ℝ
        (ℝ × EuclideanSpace ℝ (Fin m)))) from
          (Manifold.lineOrientation.prod L'.orientation).toFun (Ψ (0, z))) =
        _root_.Orientation.prod w₁ w' := by
      rw [hΨz]
      rfl
    rw [← e]
    exact hΨo
  -- the first entry is positive
  have hc : 0 ≤ c := by
    have hcurve : Tendsto (fun s : ℝ => (s, z)) (𝓝 0) (𝓝 ((0 : ℝ), z)) :=
      (continuous_id.prodMk continuous_const).tendsto _
    have hder : HasDerivAt (fun s : ℝ => (Ψ (s, z)).1) c 0 := by
      have h1 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 m) (Ψ (0, z))).comp (0 : ℝ)
        (hΨd.hasMFDerivAt.comp (0 : ℝ) ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ)).prodMk
          (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := J) z (0 : ℝ))))
      have h2 : HasFDerivAt (fun s : ℝ => (Ψ (s, z)).1)
          ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m))).comp
            (D.comp ((ContinuousLinearMap.id ℝ ℝ).prod 0))) 0 := h1.hasFDerivAt
      exact h2.hasDerivAt
    have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ (Ψ (s, z)).1 := by
      have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), z), |(Ψ p).1| < η' := by
        refine ((continuous_fst.abs.continuousAt.comp
          hΨ.contMDiffAt.continuousAt).eventually_lt continuousAt_const ?_)
        show |(Ψ (0, z)).1| < η'
        rw [hΨz]
        exact h0' _
      filter_upwards [hs, nhdsWithin_le_nhds (hcurve.eventually h1),
        nhdsWithin_le_nhds (hcurve.eventually hback)] with s hs0 hs1 hs2
      rwa [show B (s, z) = β' (Ψ (s, z)) from hs2.symm, h'.apply_eq _ hs1] at hs0
    refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi |>.1
      hder.hasDerivWithinAt) ?_
    filter_upwards [hpos, self_mem_nhdsWithin] with s h1 h2
    rw [slope_def_field, hΨz, sub_zero, sub_zero]
    exact div_nonneg h1 (le_of_lt h2)
  rcases Manifold.carriesOrientation_or_neg w w' hA with h1 | h1
  · exact h1
  · have h2 := carriesOrientation_triangular h1 w₁ (D (1, 0)).2 (hc.lt_of_ne' hc0) hDc
    rw [_root_.Orientation.prod_neg_right] at h2
    exact absurd h2 hDo.not_neg

end Collar

/-- A map of levels which is the restriction of a local diffeomorphism is a
local diffeomorphism, and preserves orientation if the local diffeomorphism preserves orientation
and the upper side. -/
theorem isLocalDiffeomorphAt_map [T2Space Y] (h : IsLevel o g L β η) (h' : IsLevel o' g' L' β' η')
    {Θ : X → Y} {u : L.carrier → L'.carrier} {z : L.carrier}
    (hΘ : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ Θ (β (0, z)))
    (hu : ∀ᶠ y in 𝓝 z, β' (0, u y) = Θ (β (0, y))) :
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ u z ∧
    (o.PreservesAt o' Θ (β (0, z)) → (∀ᶠ x in 𝓝 (β (0, z)), 0 < g x → 0 ≤ g' (Θ x)) →
      L.orientation.PreservesAt L'.orientation u z) := by
  have h0 : |((0 : ℝ), z).1| < η := by simpa using h.pos
  have hβ := h.isLocalDiffeomorphAt _ h0
  have h1 := h'.isLocalDiffeomorphAt_of_collar (B := Θ ∘ β) (IsLocalDiffeomorphAt.comp _ _ hβ hΘ) hu
  refine ⟨h1.1, fun ho hs => h1.2 inferInstance L.orientation (ho.comp (h.preservesAt _ h0)
    (hΘ.contMDiffAt.mdifferentiableAt (by simp)) (hβ.contMDiffAt.mdifferentiableAt (by simp))) ?_⟩
  have hcurve : Tendsto (fun s : ℝ => (s, z)) (𝓝 0) (𝓝 ((0 : ℝ), z)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcurve.eventually
    (hβ.contMDiffAt.continuousAt.eventually hs)), nhdsWithin_le_nhds (hcurve.eventually
      (continuous_fst.abs.continuousAt.eventually_lt continuousAt_const h0))] with s hs0 hs1 hs2
  exact hs1 (by rw [h.apply_eq _ hs2]; exact hs0)

/-- The level of the negative function in the reversed orientation. -/
theorem neg (h : IsLevel o g L β η) :
    IsLevel (-o) (fun x => -g x) L (fun p => β (-p.1, p.2)) η := by
  let e : (ℝ × L.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × L.carrier) :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have he : ∀ p : ℝ × L.carrier, |p.1| < η → |(e p).1| < η := fun p hp => by
    show |(-p.1)| < η
    rwa [abs_neg]
  have hd : ∀ p, |p.1| < η →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β (e p) := fun p hp =>
    h.isLocalDiffeomorphAt _ (he p hp)
  refine ⟨h.pos, fun p hp => (e.isLocalDiffeomorph p).comp _ _ (hd p hp),
    fun p hp q hq hpq => e.injective (h.injOn (he p hp) (he q hq) hpq), fun p hp => ?_,
    fun p hp => ?_, fun x hx => ?_⟩
  · have hs : (Manifold.lineOrientation.prod L.orientation).PreservesAt
        (-(Manifold.lineOrientation.prod L.orientation)) (Prod.map (fun t : ℝ => -t) id) p := by
      rw [← Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg p.1)
          (by norm_num) _) (Manifold.Orientation.preservesAt_id L.orientation p.2)
        (differentiable_neg p.1).mdifferentiableAt mdifferentiableAt_id
    have hg : (-(Manifold.lineOrientation.prod L.orientation)).PreservesAt (-o) β (e p) := by
      rw [Manifold.Orientation.preservesAt_neg_left_iff, Manifold.Orientation.neg_neg]
      exact h.preservesAt _ (he p hp)
    exact hg.comp (f := e) hs ((hd p hp).mdifferentiableAt (by simp))
      ((e.mdifferentiable (by simp)) p)
  · show -g (β (-p.1, p.2)) = p.1
    rw [h.apply_eq (-p.1, p.2) (he p hp), neg_neg]
  · rw [abs_neg] at hx
    obtain ⟨p, hp, rfl⟩ := h.exists_eq x hx
    exact ⟨e p, he p hp, congrArg β (show (- -p.1, p.2) = p by rw [neg_neg])⟩

/-- **Diffeomorphisms of levels.**  An orientation-preserving diffeomorphism which carries the level
to the level and keeps the sides restricts to an orientation-preserving diffeomorphism of the
levels. -/
theorem exists_diffeomorph [T2Space X] [T2Space Y] (h : IsLevel o g L β η)
    (h' : IsLevel o' g' L' β' η') (Θ : X ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Y) (hΘ : o.Preserves o' Θ)
    (h0 : ∀ x, g' (Θ x) = 0 ↔ g x = 0) (hs : ∀ x, 0 ≤ g' (Θ x) ↔ 0 ≤ g x) :
    ∃ u : L.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ L'.carrier, L.orientation.Preserves L'.orientation u ∧
      ∀ y, β' (0, u y) = Θ (β (0, y)) := by
  have h1 : ∀ y, ∃ y', β' (0, y') = Θ (β (0, y)) := fun y => by
    have : g (β (0, y)) = 0 := h.range_incl.subset ⟨y, rfl⟩
    exact h'.range_incl.superset ((h0 _).2 this)
  choose u hu using h1
  have hb : Bijective u := by
    refine ⟨fun y y' e => h.injective_incl (Θ.injective ?_), fun y' => ?_⟩
    · show Θ (β (0, y)) = Θ (β (0, y'))
      rw [← hu, ← hu, e]
    · obtain ⟨x, hx : Θ x = _⟩ := Θ.surjective (β' (0, y'))
      have h2 : g' (β' (0, y')) = 0 := h'.range_incl.subset ⟨y', rfl⟩
      obtain ⟨y, rfl⟩ := h.range_incl.superset (show g x = 0 from (h0 x).1 (by rw [hx, h2]))
      exact ⟨y, h'.injective_incl ((hu y).trans hx)⟩
  have hd := fun z => h.isLocalDiffeomorphAt_map h' (Θ.isLocalDiffeomorph (β (0, z)))
    (Eventually.of_forall hu)
  have hl : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ u := fun z => (hd z).1
  refine ⟨hl.diffeomorphOfBijective hb, fun z => (hd z).2 (hΘ _)
    (Eventually.of_forall fun x hx => (hs x).2 hx.le), hu⟩

end IsLevel

end FurtherTheorems.StableTheory
