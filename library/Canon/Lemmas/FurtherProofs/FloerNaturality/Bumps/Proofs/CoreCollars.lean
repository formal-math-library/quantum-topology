/-
Local cocycles that tell the loops of the collar of a core apart.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Collar
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.OpenLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.RetractLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# The collar of a core of a side

Let `{a ≤ 0}` be a core of the side `U` that touches the boundary of `U` in the basepoint only. The
rest of `U` is a collar of the boundary. On the collar there is a local cocycle that tells its loops
apart, with two components: one comes from the boundary of `U`, the other one from `{0 ≤ a}`.

## Main definitions

* `FurtherProofs.FloerNaturality.SideReading.IsCoreCollar`: the collar and the two components.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.exists_isCoreCollar`: existence.
-/

noncomputable section

open CategoryTheory Set Filter Function Metric Canon FloerAnalysis IsLocalCocycle
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Product

variable {X G H : Type*} [TopologicalSpace X] [Group G] [Group H] {φ : X → X → G} {ψ : X → X → H}

/-- Two cocycles as one with values in a product. -/
theorem isLocalCocycle_prodMk (hφ : IsLocalCocycle φ) (hψ : IsLocalCocycle ψ) :
    IsLocalCocycle fun x y => (φ x y, ψ x y) :=
  ⟨fun x => Prod.ext (hφ.self x) (hψ.self x), fun x => by
    filter_upwards [hφ.trans x, hψ.trans x] with y h1 h2
    filter_upwards [h1, h2] with z h3 h4 using Prod.ext h3 h4⟩

/-- The holonomy of a cocycle with values in a product. -/
theorem holonomy_prodMk (hφ : IsLocalCocycle φ) (hψ : IsLocalCocycle ψ)
    (h : IsLocalCocycle fun x y => (φ x y, ψ x y)) (x : X) :
    h.holonomy x = (hφ.holonomy x).prod (hψ.holonomy x) :=
  MonoidHom.ext fun l => Prod.ext
    (DFunLike.congr_fun (holonomy_map_hom h (MonoidHom.fst G H) x) l).symm
    (DFunLike.congr_fun (holonomy_map_hom h (MonoidHom.snd G H) x) l).symm

end Product

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {U : BasedSide X}

namespace SideReading

/-- The core `{a ≤ 0}` of the side `U` with its collar, which goes to the boundary of `U` by `s`,
along the flow `Φ` from the level of `a`. The local cocycles `χ` of the boundary and `θ` of
`{0 ≤ a}` together tell the loops of the collar apart, and `θ` is trivial on those that die outside
`U`. -/
structure IsCoreCollar (R : SideReading S T) (U : BasedSide X) (a : X.carrier → ℝ)
    (Φ : ℝ → X.carrier → X.carrier) {G H : Type} [Group G] [Group H]
    (s : X.carrier → R.surface U) (χ : R.surface U → R.surface U → G)
    (θ : X.carrier → X.carrier → H) : Prop where
  frontier_inter : frontier U.carrier ∩ {x | a x ≤ 0} = {X.basepoint}
  extendsOff {K : Type} [Group K] (φ : R.surface U → R.surface U → K)
    (hφ : (R.surface U).IsCocycle φ) : R.ExtendsOff {x | a x ≤ 0} U φ
  continuousOn : ContinuousOn s (closure U.carrier ∩ {x | 0 ≤ a x})
  apply_eq (x : X.carrier) (hx : a x = 0) (t : ℝ) (y : R.surface U) (h : Φ t x = R.incl U y) :
    s x = y
  isCocycleOn : IsCocycleOn θ {x | 0 ≤ a x}
  isLocalCocycle : IsLocalCocycle χ
  isLocalCocycle_incl : IsLocalCocycle fun x y => θ (R.incl U x) (R.incl U y)
  injective : Injective (isLocalCocycle.holonomy (R.surface U).point)
  upper_eq : T.upper (R.pair U) = (isLocalCocycle_incl.holonomy (R.surface U).point).ker
  holonomy_eq (φ : X.carrier → X.carrier → G × H)
    (hφ : IsCollarCocycle (fun x y => (χ (s x) (s y), θ x y)) (MonoidHom.snd G H) {x | 0 ≤ a x}
      {x | a x = 0} X.basepoint (closure U.carrier) φ)
    (h : IsLocalCocycle fun x y => φ (R.incl U x) (R.incl U y)) :
    h.holonomy (R.surface U).point = (isLocalCocycle.holonomy (R.surface U).point).prod
      (isLocalCocycle_incl.holonomy (R.surface U).point)

namespace IsCoreCollar

variable {R : SideReading S T} {a : X.carrier → ℝ} {Φ : ℝ → X.carrier → X.carrier} {G H : Type}
  [Group G] [Group H] {s : X.carrier → R.surface U} {χ : R.surface U → R.surface U → G}
  {θ : X.carrier → X.carrier → H} (h : R.IsCoreCollar U a Φ s χ θ)
include h

/-- The homomorphism that tells the loops of the boundary apart. -/
def holonomy : FundamentalGroup (R.surface U) (R.surface U).point →* G × H :=
  (h.isLocalCocycle.holonomy (R.surface U).point).prod
    (h.isLocalCocycle_incl.holonomy (R.surface U).point)

theorem injective_holonomy : Injective h.holonomy :=
  fun _ _ e => h.injective (congrArg Prod.fst e)

/-- The two components give a cocycle of every side with a map to the boundary that is `s` on the
level of `a`. -/
theorem isCollarCocycle {W : BasedSide X} {c : X.carrier → R.surface U}
    (hc : ContinuousOn c (closure W.carrier ∩ {x | 0 ≤ a x})) (hcs : ∀ x, a x = 0 → s x = c x) :
    IsCollarCocycle (fun x y => (χ (s x) (s y), θ x y)) (MonoidHom.snd G H) {x | 0 ≤ a x}
      {x | a x = 0} X.basepoint (closure W.carrier) fun x y => (χ (c x) (c y), θ x y) :=
  ⟨isLocalCocycle_prodMk (isLocalCocycle_comap h.isLocalCocycle
      (continuousOn_iff_continuous_domRestrict.1 hc)) (h.isCocycleOn.mono inter_subset_right),
    ⟨fun _ => 1, rfl, fun x hx => eventually_mem_nhdsWithin.mono fun y hy => by
      simp [hcs x hx, hcs y hy]⟩,
    θ, fun _ => 1, h.isCocycleOn, fun x _ => .of_forall fun y => by simp⟩

end IsCoreCollar

/-- **Cores have collars** with cocycles that tell the loops apart. -/
theorem exists_isCoreCollar (R : SideReading S T) {f a k : X.carrier → ℝ} {Z : X.carrier → E3}
    {Φ : ℝ → X.carrier → X.carrier} (hf : IsMorseFunction (𝓡 3) f) (hΦ : IsFlowOf Φ Z)
    (ha : IsSplitting f Z a) (hk : IsSplitting f Z k) (haw : a X.basepoint = 0)
    (hkw : k X.basepoint = 0) (hle : ∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0)
    (hU : U.carrier = {x | k x < 0}) : ∃ (G H : Type) (_ : Group G) (_ : Group H)
      (s : X.carrier → R.surface U) (χ : R.surface U → R.surface U → G)
      (θ : X.carrier → X.carrier → H), R.IsCoreCollar U a Φ s χ θ := by
  obtain ⟨r, M, ⟨O, hO, hAO, hrO, hrk⟩, hr1, hr0, hrΦ, hrw, hMc, hM⟩ :=
    exists_coreCollar hf hΦ ha hk haw
  set N := {x | a x ≤ 0}
  set A := {x | 0 ≤ a x}
  set L := {x | a x = 0}
  have hcl : closure U.carrier = {x | k x ≤ 0} := by
    have h := compl_closure_of_isSplitting hk
    rw [hU, ← compl_compl (closure _), h]
    ext x
    simp
  have hfr : frontier U.carrier = {x | k x = 0} := by
    rw [(hU ▸ isOpen_lt hk.cut.contMDiff.continuous continuous_const :
      IsOpen U.carrier).frontier_eq, hcl, hU]
    ext x
    simp [le_antisymm_iff]
  have hN : frontier U.carrier ∩ N = {X.basepoint} := by
    rw [hfr]
    refine Subset.antisymm (fun x hx => by_contra fun h => (hle x h hx.2).ne hx.1) ?_
    rintro _ rfl
    exact ⟨hkw, haw.le⟩
  have hkA : ∀ x, 0 ≤ k x → x ∈ A := fun x hx => not_lt.1 fun h =>
    (hle x (by rintro rfl; exact h.ne haw) h.le).not_ge hx
  have hNA : Nᶜ ⊆ A := fun x hx => (not_le.1 (show ¬a x ≤ 0 from hx)).le
  -- the way from the collar to the surface
  have he := (R.isSmoothEmbedding U).isEmbedding
  have : Nonempty (R.surface U) := ⟨(R.surface U).point⟩
  set s : X.carrier → R.surface U := fun x => invFun (R.incl U) (r x)
  have hs : ∀ x ∈ closure U.carrier ∩ A, R.incl U (s x) = r x := fun x hx =>
    invFun_eq ((R.range_incl U).symm.subset (hfr.symm.subset (hr0 x hx.2 (hcl.subset hx.1))))
  have hk0 : ∀ x, k (R.incl U x) = 0 := fun x =>
    hfr.subset ((R.range_incl U).subset (mem_range_self x))
  have hri : ∀ x, r (R.incl U x) = R.incl U x := fun x => hr1 _ (hk0 x).ge
  have hsr : ∀ x y, r x = R.incl U y → s x = y := fun x y hx => by
    simp only [s, hx]
    exact leftInverse_invFun he.injective y
  have hsi : ∀ x, s (R.incl U x) = x := fun x => hsr _ _ (hri x)
  have hsc : ContinuousOn s (closure U.carrier ∩ A) :=
    he.isInducing.continuousOn_iff.2 ((hrO.mono fun x hx => hAO hx.2).congr hs)
  -- cocycles off the basepoint extend over the collar
  have hext : ∀ {G : Type} [Group G] (φ : R.surface U → R.surface U → G),
      (R.surface U).IsCocycle φ → R.ExtendsOff N U φ := fun {G} _ φ hφ => by
    have hsub : closure U.carrier \ N ⊆ closure U.carrier ∩ A := fun x hx => ⟨hx.1, hNA hx.2⟩
    refine ⟨fun x y => φ (s x) (s y), fun _ => 1, IsCocycleOn.comap (φ := φ)
      (A := {(R.surface U).point}ᶜ) hφ (hsc.mono hsub) fun x hx e => ?_, fun x _ =>
        .of_forall fun y => by simp [hsi]⟩
    have h1 := hs x (hsub hx)
    rw [mem_singleton_iff.1 e, R.incl_point] at h1
    refine hx.2 ?_
    rw [hrw x (hsub hx).2 h1.symm]
    exact haw.le
  -- the cocycle of the collar
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (R.surface U)
  have : PathConnectedSpace (R.surface U) := .of_locallyPathConnectedSpace
  obtain ⟨G, _, χ, hχ, hb⟩ := exists_bijective_holonomy
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) (R.surface U))
    (R.surface U).point
  have hUc : ∀ x, R.incl U x ∈ U.carrierᶜ := fun x => by
    rw [hU]
    exact (hk0 x).not_lt
  have hUO : U.carrierᶜ ⊆ O := fun x hx => hAO (hkA x (not_lt.1 fun h => hx (hU ▸ h)))
  obtain ⟨H, _, θ, hθ, hθi⟩ := exists_injective_cocycle hO (hUO (hUc (R.surface U).point))
  have hrA : MapsTo r A O := fun x hx => hAO (hkA _ (hrk x (hAO hx)))
  have hθr : IsCocycleOn (fun x y => θ (r x) (r y)) A := hθ.comap (hrO.mono hAO) hrA
  have hθU := hθr.isLocalCocycle_comp (R.incl U).continuous fun x => hkA _ (hk0 x).ge
  refine ⟨G, H, inferInstance, inferInstance, s, χ, fun x y => θ (r x) (r y), hN, hext, hsc,
    fun x hx t y h => hsr x y ((hrΦ x (not_lt.1 fun h1 => ?_) t (by rw [h, hk0])).trans h), hθr, hχ,
    hθU, hb.injective, ?_, fun φ hφ h => ?_⟩
  · rcases eq_or_ne x X.basepoint with rfl | hne
    · exact h1.ne' hkw
    · exact h1.not_gt (hle x hne (le_of_eq hx))
  · rw [R.upper_pair U hUc, dyingLoops_eq_ker hUc hUO hθ hθi hrO
      (fun x hx => by rw [hU]; exact (hrk x hx).not_gt) hri
      (hθ.isLocalCocycle_comp (R.incl U).continuous fun x => hUO (hUc x))]
    congr 1
    exact holonomy_eq_of_gauge _ _ (u := fun _ => 1) rfl fun x => .of_forall fun y => by simp [hri]
  · have hχU : IsLocalCocycle fun x y => (χ x y, θ (r (R.incl U x)) (r (R.incl U y))) :=
      isLocalCocycle_prodMk hχ hθU
    rw [← holonomy_prodMk hχ hθU hχU]
    obtain ⟨u, hu, hu'⟩ := hφ.exists_gauge
    have hkU : ∀ x, 0 ≤ a (R.incl U x) ∧ k (R.incl U x) ≤ 0 := fun x =>
      ⟨hkA _ (hk0 x).ge, (hk0 x).le⟩
    have hMx := fun x => hM _ (hkU x).1 (hkU x).2
    have hMi : ContinuousOn (fun q : ℝ × R.surface U => M q.1 (R.incl U q.2)) (Icc 0 1 ×ˢ univ) :=
      hMc.comp (continuous_fst.prodMk ((R.incl U).continuous.comp continuous_snd)).continuousOn
        fun q _ => ⟨mem_univ _, hkU q.2⟩
    obtain ⟨v, hv, hv'⟩ := hφ.isCocycleOn.exists_gauge_of_homotopy hMi fun q hq => by
      have h1 := (hMx q.2).2.2.2 q.1 hq.1
      exact ⟨hcl.symm.subset h1.2.1, h1.1⟩
    have hw := R.incl_point U
    refine holonomy_eq_of_gauge h hχU (u := fun x => (v x)⁻¹ * u (M 1 (R.incl U x))) ?_ fun x => ?_
    · have h1 := (hMx (R.surface U).point).2.2.1 (by rw [hw]; exact haw)
      rw [hv _ (mem_univ _) fun t _ => by simp only [h1], h1, hw, hu, inv_one, one_mul]
    · have hr1' : ∀ x, r (M 1 (R.incl U x)) = r (R.incl U x) := fun x =>
        ((hMx x).2.2.2 1 ⟨zero_le_one, le_rfl⟩).2.2
      have hs1 : ∀ x, s (M 1 (R.incl U x)) = x := fun x => hsr _ _ ((hr1' x).trans (hri x))
      have hM1 : Tendsto (fun y => M 1 (R.incl U y)) (𝓝 x) (𝓝[L] M 1 (R.incl U x)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hMi.comp_continuous (f := fun y => ((1 : ℝ), y))
          (Continuous.prodMk_right 1) fun y => ⟨⟨zero_le_one, le_rfl⟩, mem_univ y⟩).tendsto x,
          .of_forall fun y => (hMx y).2.1⟩
      have h1 := hv' x (mem_univ x)
      rw [nhdsWithin_univ] at h1
      filter_upwards [h1, hM1.eventually (hu' _ (hMx x).2.1)] with y h2 h3
      simp only [(hMx _).1] at h2
      rw [h3] at h2
      simp only [hs1, hr1'] at h2
      rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc _ (u _), mul_assoc _ (_ * _), h2]
      group

end SideReading

end FurtherProofs.FloerNaturality

end
