/-
Local cocycles off the basepoint of a surface, under isotopies and surgery.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CutEnds
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CircleSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Tower
import Canon.Lemmas.Sutured.Slides.PotentialExtension

/-!
# Local cocycles and surgery

A local cocycle off the basepoint has a potential on a set if and only if it has one on the image
under an isotopy that fixes the basepoint. It is a cocycle after surgery on one circle of a system,
with a potential on each of the other circles, if and only if it has a potential on every circle of
the system.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.IsCocycle.killed_image_iff`;
* `FurtherProofs.FloerNaturality.Cut.exists_cocycle_iff`.
-/

noncomputable section

open Set Filter Function Canon FloerAnalysis Topology
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

/-- On a set in a subspace a function of two points has a potential if and only if it has one in the
subspace. -/
theorem killed_preimage_val_iff {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}
    {U S : Set X} (hS : S ⊆ U) :
    Killed (fun x y : U => φ x y) (Subtype.val ⁻¹' S) ↔ Killed φ S := by
  have h : Subtype.val '' (Subtype.val ⁻¹' S : Set U) = S := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hS]
  refine ⟨fun hk => ?_, fun hk => .comap continuous_subtype_val (by rwa [h])⟩
  obtain ⟨u, hu⟩ := hk.exists_follows continuous_subtype_val Subtype.prop
  have h1 := killed_range (φ := φ) (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) hu
  rwa [range_comp, Subtype.range_coe, h] at h1

variable {F : BasedSurface} {G : Type*} [Group G] {φ : F → F → G}

open BasedSurface

/-- The two conditions on a local cocycle, near the points off the basepoint. -/
theorem BasedSurface.isCocycle_iff : F.IsCocycle φ ↔ (∀ x ≠ F.point, φ x x = 1) ∧
    ∀ x ≠ F.point, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z := by
  have hn : ∀ x : ({F.point}ᶜ : Set F), map Subtype.val (𝓝 x) = 𝓝 (x : F) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.map_nhds_eq
  have h : ∀ x : ({F.point}ᶜ : Set F), (∀ᶠ y : ({F.point}ᶜ : Set F) in 𝓝 x,
      ∀ᶠ z : ({F.point}ᶜ : Set F) in 𝓝 y, φ x z = φ x y * φ y z) ↔
        ∀ᶠ y in 𝓝 (x : F), ∀ᶠ z in 𝓝 y, φ x z = φ x y * φ y z := fun x => by
    simp_rw [← hn x, eventually_map, ← hn, eventually_map]
  exact ⟨fun hφ => ⟨fun x hx => hφ.self ⟨x, hx⟩, fun x hx => (h ⟨x, hx⟩).1 (hφ.trans ⟨x, hx⟩)⟩,
    fun hφ => ⟨fun x => hφ.1 x x.2, fun x => (h x).2 (hφ.2 x x.2)⟩⟩

/-- Homotopies off the basepoint carry potentials along. -/
theorem BasedSurface.IsCocycle.killed_of_homotopy (hφ : F.IsCocycle φ) {Z : Type*}
    [TopologicalSpace Z] {K : I × Z → F} (hK : Continuous K) (hw : ∀ q, K q ≠ F.point)
    (h1 : IsEmbedding fun z => K (1, z)) (h : Killed φ (range fun z => K (0, z))) :
    Killed φ (range fun z => K (1, z)) := by
  have hr : ∀ t, (range fun z => K (t, z)) ⊆ {F.point}ᶜ := fun t => range_subset_iff.2 fun z => hw _
  have hp : ∀ t, (Subtype.val ⁻¹' (range fun z => K (t, z)) : Set ({F.point}ᶜ : Set F)) =
      range fun z => (⟨K (t, z), hw _⟩ : ({F.point}ᶜ : Set F)) := fun t => by
    ext x
    simp [Subtype.ext_iff]
  rw [← killed_preimage_val_iff (hr 0), hp] at h
  rw [← killed_preimage_val_iff (hr 1), hp]
  exact h.of_homotopy hφ (K := fun q => ⟨K q, hw q⟩) (hK.subtype_mk hw)
    (h1.codRestrict {F.point}ᶜ fun z => hw _)

/-- **A trivial diffeomorphism keeps the sets on which a local cocycle has a potential.** -/
theorem BasedSurface.IsCocycle.killed_image_iff (hφ : F.IsCocycle φ) {g : Diffeo F F}
    (hg : g.IsTrivial) {S : Set F} (hw : F.point ∉ S) : Killed φ (g '' S) ↔ Killed φ S := by
  obtain ⟨Φ, Ψ, hΦ, -, hΨ, -, hΦw, h0, h1⟩ := hg
  have hc : Continuous Φ := hΦ.continuous
  have hne : ∀ t, ∀ x : S, Φ (t, x) ≠ F.point := fun t x h => hw <| by
    rw [← hΨ t F.point, hΦw t _ rfl, ← h, hΨ]
    exact x.2
  have hg1 : range (fun x : S => Φ (1, x)) = g '' S := by
    rw [image_eq_range]
    exact congrArg range (funext fun x => h1 x)
  have hg0 : range (fun x : S => Φ (0, x)) = S := by
    rw [show (fun x : S => Φ (0, x)) = Subtype.val from funext fun x => h0 x, Subtype.range_coe]
  have he : IsEmbedding fun x : S => g x :=
    g.toDiffeomorph.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 := hφ.killed_of_homotopy (K := fun q : I × S => Φ (1 - q.1, q.2)) (by fun_prop)
      (fun q => hne _ _)
      (by simpa only [Icc.coe_one, sub_self, h0] using IsEmbedding.subtypeVal)
      (by simpa only [Icc.coe_zero, sub_zero, hg1] using h)
    simpa only [Icc.coe_one, sub_self, hg0] using h2
  · have h2 := hφ.killed_of_homotopy (K := fun q : I × S => Φ (q.1, q.2)) (by fun_prop)
      (fun q => hne _ _) (by simpa only [Icc.coe_one, h1] using he)
      (by simpa only [Icc.coe_zero, hg0] using h)
    simpa only [Icc.coe_one, hg1] using h2

/-- A local cocycle has a potential at each point off the basepoint. -/
theorem BasedSurface.IsCocycle.killed_singleton (hφ : F.IsCocycle φ) {x : F} (hx : x ≠ F.point) :
    Killed φ {x} := by
  refine ⟨1, ?_⟩
  rintro _ rfl
  rw [nhdsWithin_singleton, eventually_pure, (isCocycle_iff.1 hφ).1 _ hx]
  exact (mul_one _).symm

/-- A potential on a compact set off the basepoint gives one near the set. -/
theorem BasedSurface.IsCocycle.exists_isOpen (hφ : F.IsCocycle φ) {S : Set F} (hS : IsCompact S)
    (hw : F.point ∉ S) (h : Killed φ S) :
    ∃ N, IsOpen N ∧ S ⊆ N ∧ ∃ u : F → G, ∀ x ∈ N, ∀ᶠ y in 𝓝 x, u x = φ x y * u y := by
  have ho : IsOpenEmbedding (Subtype.val : ({F.point}ᶜ : Set F) → F) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal
  have hSw : S ⊆ {F.point}ᶜ := fun x hx h => hw (mem_singleton_iff.1 h ▸ hx)
  obtain ⟨N, hN, hSN, u, hu⟩ := ((killed_preimage_val_iff hSw).2 h).exists_isOpen hφ
    (ho.isInducing.isCompact_preimage' hS (by rwa [Subtype.range_coe]))
  refine ⟨_, ho.isOpenMap N hN, fun x hx => ⟨⟨x, hSw hx⟩, hSN hx, rfl⟩,
    extend Subtype.val u 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← ho.map_nhds_eq, eventually_map]
  exact (hu x hx).mono fun y hy => by
    rwa [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]

open SimpleClosedCurve.CutAndCap

/-- Near a new point the capped surface is near the circle. -/
theorem Cut.eventually_invFun_mem (K : Cut F) {N : Set F} (hN : IsOpen N)
    (hK : K.curve.range ⊆ N) {z : K.base} (hz : z ∈ K.cap.centres) :
    ∀ᶠ y in 𝓝 z, y ∉ K.cap.centres → K.cap.invFun y ∈ N := by
  have hC : IsClosed (K.cap.toFun '' Nᶜ) := (hN.isClosed_compl.isCompact.image_of_continuousOn
    (K.cap.contMDiffOn_toFun.continuousOn.mono (compl_subset_compl.2 hK))).isClosed
  have hzC : z ∉ K.cap.toFun '' Nᶜ := by
    rintro ⟨x, hx, rfl⟩
    exact K.cap.mapsTo_toFun (fun h => hx (hK h)) hz
  filter_upwards [hC.isOpen_compl.mem_nhds hzC] with y hy hyc
  exact by_contra fun h => hy ⟨_, h, K.cap.rightInvOn hyc⟩

variable {K : Cut F}

open Classical in
/-- **A local cocycle with a potential on the circle** gives one of the capped surface. -/
theorem BasedSurface.IsCocycle.exists_after (hφ : F.IsCocycle φ) (h : Killed φ K.curve.range) :
    ∃ (ψ : K.base → K.base → G) (u : F → G), K.base.IsCocycle ψ ∧ ∀ x ∉ K.curve.range,
      ∀ y ∉ K.curve.range, φ x y = u x * ψ (K.cap.toFun x) (K.cap.toFun y) * (u y)⁻¹ := by
  obtain ⟨N, hN, hKN, u, hu⟩ := hφ.exists_isOpen K.curve.isCompact_range K.notMem h
  let ψ : K.base → K.base → G := fun a b => if a ∈ K.cap.centres ∨ b ∈ K.cap.centres then 1 else
    (u (K.cap.invFun a))⁻¹ * φ (K.cap.invFun a) (K.cap.invFun b) * u (K.cap.invFun b)
  have h1 : ∀ a ∈ K.cap.centres, ∀ b, ψ a b = 1 := fun a ha b => if_pos (.inl ha)
  have h2 : ∀ a ∉ K.cap.centres, ∀ b ∉ K.cap.centres, ψ a b =
      (u (K.cap.invFun a))⁻¹ * φ (K.cap.invFun a) (K.cap.invFun b) * u (K.cap.invFun b) :=
    fun a ha b hb => if_neg (not_or.2 ⟨ha, hb⟩)
  have hct : ∀ a ∉ K.cap.centres, Tendsto K.cap.invFun (𝓝 a) (𝓝 (K.cap.invFun a)) := fun a ha =>
    (contMDiffAt_invFun ha).continuousAt
  have hO : IsOpen K.cap.centresᶜ := isOpen_compl_centres
  obtain ⟨hφ1, hφ2⟩ := isCocycle_iff.1 hφ
  have hinv : ∀ a ∉ K.cap.centres, a ≠ K.base.point → K.cap.invFun a ≠ F.point :=
    fun a ha hw h => hw ((K.cap.rightInvOn ha).symm.trans (congrArg K.cap.toFun h))
  refine ⟨ψ, u, isCocycle_iff.2 ⟨fun a ha => ?_, fun a ha => ?_⟩, fun x hx y hy => ?_⟩
  · by_cases hac : a ∈ K.cap.centres
    · exact h1 a hac a
    · rw [h2 a hac a hac, hφ1 _ (hinv a hac ha)]
      group
  · by_cases hac : a ∈ K.cap.centres
    · filter_upwards [K.eventually_invFun_mem hN hKN hac] with b hb
      by_cases hbc : b ∈ K.cap.centres
      · exact .of_forall fun d => by rw [h1 a hac, h1 a hac, h1 b hbc, one_mul]
      · filter_upwards [(hct b hbc).eventually (hu _ (hb hbc)), hO.mem_nhds hbc] with d hd hdc
        rw [h1 a hac, h1 a hac, h2 b hbc d hdc, hd]
        group
    · filter_upwards [(hct a hac).eventually (hφ2 _ (hinv a hac ha)), hO.mem_nhds hac] with b hb hbc
      filter_upwards [(hct b hbc).eventually hb, hO.mem_nhds hbc] with d hd hdc
      rw [h2 a hac d hdc, h2 a hac b hbc, h2 b hbc d hdc, hd]
      group
  · rw [h2 _ (K.cap.mapsTo_toFun hx) _ (K.cap.mapsTo_toFun hy), K.cap.leftInvOn hx,
      K.cap.leftInvOn hy]
    group

/-- The circle of a cut is pushed off the basepoint to a parallel circle near a new point. -/
theorem Cut.exists_parallel (K : Cut F) {N : Set K.base} (hN : IsOpen N)
    (hz : K.cap.disc₁ 0 ∈ N) :
    ∃ b : I × Circle → F, Continuous b ∧ (∀ q, b q ≠ F.point) ∧
      (∀ z, b (0, z) ∉ K.curve.range ∧ K.cap.toFun (b (0, z)) ∈ N) ∧
      IsEmbedding (fun z => b (1, z)) ∧ range (fun z => b (1, z)) = K.curve.range := by
  obtain ⟨b, hb, hbe⟩ := K.cap.isAnnularBand_band.exists_isOpenEmbedding_circle
  have hw : K.cap.disc₁ 0 ≠ K.base.point := fun h => K.cap.mapsTo_toFun K.notMem (.inl h.symm)
  have hd : K.cap.disc₁ ⁻¹' (N ∩ {K.base.point}ᶜ) ∈ 𝓝 0 :=
    K.cap.isLocalDiffeomorph_disc₁.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((hN.inter isOpen_compl_singleton).mem_nhds ⟨hz, hw⟩)
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hd
  have hexp : ∀ z : Circle, ∃ x, Circle.exp (2 * Real.pi * x) = z := fun z =>
    ⟨Complex.arg z / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hbr : ∀ z : Circle, ∀ s ∈ Ioo 0 r, b (z, s) ∉ K.curve.range ∧
      K.cap.toFun (b (z, s)) ∈ N ∧ b (z, s) ≠ F.point := fun z s hs => by
    obtain ⟨x, rfl⟩ := hexp z
    have h1 : K.cap.toFun (K.cap.band (x, s)) ∈ N ∩ {K.base.point}ᶜ := by
      rw [K.cap.toFun_band_pos _ hs.1]
      exact hrN (by simpa [norm_turnPolar, abs_of_pos hs.1] using hs.2)
    rw [hbe]
    exact ⟨K.cap.isAnnularBand_band.image_prod_subset_compl K.cap.band_core (S := {0}ᶜ)
      (fun h => h rfl) ⟨(x, s), ⟨mem_univ _, hs.1.ne'⟩, rfl⟩, h1.1,
        fun h => h1.2 (congrArg K.cap.toFun h)⟩
  have hb0 : range (fun z => b (z, 0)) = K.curve.range := by
    refine Subset.antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun x => ?_)
    · obtain ⟨x, rfl⟩ := hexp z
      exact ⟨x, (K.cap.band_core x).symm.trans (hbe x 0).symm⟩
    · exact ⟨_, (hbe x 0).trans (K.cap.band_core x)⟩
  have hr2 : r / 2 ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  refine ⟨fun q => b (q.2, (1 - q.1) * (r / 2)), hb.continuous.comp (by fun_prop), fun q => ?_,
    fun z => ?_, hb.isEmbedding.comp (isEmbedding_prodMkLeft ((1 - ((1 : I) : ℝ)) * (r / 2))),
    by simpa using hb0⟩
  · rcases (sub_nonneg.2 q.1.2.2).eq_or_lt with h | h
    · simp_rw [← h, zero_mul]
      exact fun h => K.notMem (hb0.subset ⟨q.2, h⟩)
    · exact (hbr _ _ ⟨mul_pos h hr2.1, (mul_le_of_le_one_left hr2.1.le
        (sub_le_self _ q.1.2.1)).trans_lt hr2.2⟩).2.2
  · have h := hbr z _ hr2
    simpa using ⟨h.1, h.2.1⟩

/-- **Cocycles after surgery on a circle of a system.** A local cocycle is one after surgery, with a
potential on each of the other circles, if and only if it has a potential on all circles. -/
theorem Cut.exists_cocycle_iff {c : Set (Set F)} (hc : F.IsCircleSystem c)
    (hK : K.curve.range ∈ c) (hφ : F.IsCocycle φ) :
    (∃ (φ' : K.base → K.base → G) (u : F → G), K.base.IsCocycle φ' ∧
      (∀ x ∉ K.curve.range, x ≠ F.point →
        ∀ᶠ y in 𝓝 x, φ x y = u x * φ' (K.cap.toFun x) (K.cap.toFun y) * (u y)⁻¹) ∧
      ∀ S ∈ K.after c, Killed φ' S) ↔ ∀ S ∈ c, Killed φ S := by
  have hO : IsOpen K.curve.rangeᶜ := K.curve.isCompact_range.isClosed.isOpen_compl
  refine ⟨fun ⟨φ', u, hφ', hu, hS⟩ S hSc => ?_, fun hS => ?_⟩
  · -- off the circle potentials after surgery are potentials before
    have hpot : ∀ {A : Set F}, A ⊆ K.curve.rangeᶜ → F.point ∉ A → Killed φ' (K.cap.toFun '' A) →
        Killed φ A := by
      rintro A hA hw ⟨v, hv⟩
      refine ⟨fun x => u x * v (K.cap.toFun x), fun x hx => ?_⟩
      have ht : Tendsto K.cap.toFun (𝓝[A] x) (𝓝[K.cap.toFun '' A] (K.cap.toFun x)) :=
        (contMDiffAt_toFun (hA hx)).continuousAt.continuousWithinAt.tendsto_nhdsWithin_image
      filter_upwards [ht.eventually (hv _ (mem_image_of_mem _ hx)),
        nhdsWithin_le_nhds (hu x (hA hx) fun h => hw (h ▸ hx))] with y hy hy'
      rw [hy', hy]
      group
    by_cases hSK : S = K.curve.range
    · have hz : K.base.point ≠ K.cap.disc₁ 0 := fun h => K.cap.mapsTo_toFun K.notMem (.inl h)
      obtain ⟨N, hN, hzN, v, hv⟩ := hφ'.exists_isOpen (S := {K.cap.disc₁ 0}) isCompact_singleton hz
        (hφ'.killed_singleton hz.symm)
      obtain ⟨b, hb, hbw, hbN, hb1, hbr⟩ := K.exists_parallel hN (hzN rfl)
      rw [hSK, ← hbr]
      refine hφ.killed_of_homotopy hb hbw hb1 (hpot (range_subset_iff.2 fun z => (hbN z).1)
        (fun ⟨z, h⟩ => hbw _ h) ⟨v, ?_⟩)
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact nhdsWithin_le_nhds (hv _ (hbN z).2)
    · exact hpot (hc.subset_compl hK ⟨hSc, hSK⟩) (hc.notMem S hSc) (hS _ ⟨S, ⟨hSc, hSK⟩, rfl⟩)
  · obtain ⟨ψ, u, hψ, hu⟩ := hφ.exists_after (hS _ hK)
    refine ⟨ψ, u, hψ, fun x hx _ => ?_, ?_⟩
    · filter_upwards [hO.mem_nhds hx] with y hy
      exact hu x hx y hy
    · rintro _ ⟨S, hSc, rfl⟩
      obtain ⟨v, hv⟩ := hS S hSc.1
      have hSK := hc.subset_compl hK hSc
      have hi : ∀ x ∈ S, K.cap.invFun (K.cap.toFun x) = x := fun x hx => K.cap.leftInvOn (hSK hx)
      refine ⟨fun a => (u (K.cap.invFun a))⁻¹ * v (K.cap.invFun a), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have ht : Tendsto K.cap.invFun (𝓝[K.cap.toFun '' S] (K.cap.toFun x)) (𝓝[S] x) := by
        have h := (contMDiffAt_invFun (K.cap.mapsTo_toFun (hSK hx))).continuousAt
          |>.continuousWithinAt.tendsto_nhdsWithin_image (s := K.cap.toFun '' S)
        rwa [hi x hx, image_image, image_congr hi, image_id'] at h
      filter_upwards [ht.eventually (hv x hx), self_mem_nhdsWithin] with _ hy hyS
      obtain ⟨y, hyS, rfl⟩ := hyS
      replace hy : v x = φ x (K.cap.invFun (K.cap.toFun y)) * v (K.cap.invFun (K.cap.toFun y)) := hy
      rw [hi y hyS] at hy
      rw [hi x hx, hi y hyS, hy, hu x (hSK hx) y (hSK hyS)]
      group

end FurtherProofs.FloerNaturality

end
