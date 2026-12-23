/-
Lifts of isomorphisms of bifold bundles to determinant one are moved along homotopies.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.LocalCocycle
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftedFrames

/-!
# Lifts of isomorphisms are moved along homotopies

An isomorphism of bifold bundles which lifts to determinant one over a set lifts over every open set
which can be moved into it: near each point there are two lifts, so the lifts are the sections of a
double cover.

## Main definition

* `IsLiftedIso L L' τ V u`: the lifts `u` of the isomorphism `τ` over the set `V`.

## Main results

* `exists_potential_of_homotopy`: functions given up to locally constant ones.
* `IsFrameOver.exists_isLiftedIso_nhds`, `exists_isLiftedIso_nhds`: near each point an isomorphism
  has a lift.
* `IsLiftedIso.exists_sign`, `IsLiftedIso.eventually_eq`: two lifts differ by a locally constant
  sign.
* `isCompatible_of_forall_nhds`, `isCompatible_of_homotopy`: lifts are moved along homotopies.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis.Marking (paritySign paritySign_add)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- **Functions up to locally constant ones** on the sets of an open cover are moved along
homotopies. -/
theorem exists_potential_of_homotopy {X G ι : Type*} [TopologicalSpace X] [AddCommGroup G]
    {V : ι → Set X} (hV : ∀ i, IsOpen (V i)) (hcov : ∀ x, ∃ i, x ∈ V i) {a : ι → X → G}
    (ha : ∀ i j, ∀ x ∈ V i ∩ V j, ∀ᶠ y in 𝓝 x, a j y - a i y = a j x - a i x)
    (H : C(unitInterval × X, X)) {b : X → G} (h0 : ∀ i x, H (0, x) ∈ V i →
      ∀ᶠ y in 𝓝 x, a i (H (0, y)) - b (H (0, y)) = a i (H (0, x)) - b (H (0, x)))
    (h1 : ∀ x, H (1, x) = x) :
    ∃ c : X → G, ∀ i, ∀ x ∈ V i, ∀ᶠ y in 𝓝 x, a i y - c y = a i x - c x := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose ρ hρ using hcov
  set Z := GaugeAnalysis.cocycleCore hV ρ hρ (g := fun i j x => a j x - a i x)
    (fun i j => (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      continuousAt_subtype_val.eventually (ha i j x x.2)) (fun i j k x _ => by simp) with hZ
  have cov : IsCoveringMap Z.proj :=
    IsFiberBundle.isCoveringMap fun x => ⟨Z.localTrivAt x, Z.mem_localTrivAt_baseSet x⟩
  have hT (i : ι) (z : Z.TotalSpace) : (Z.localTriv i z).2 =
      (show G from z.2) + (a i z.1 - a (ρ z.1) z.1) := rfl
  have hH (t : unitInterval) : Continuous fun y => H (t, y) := H.continuous.comp (.prodMk_right t)
  have hf : Continuous fun x => (⟨H (0, x), a (ρ (H (0, x))) (H (0, x)) - b (H (0, x))⟩ :
      Z.TotalSpace) := by
    refine continuous_iff_continuousAt.2 fun x =>
      (Z.localTriv (ρ (H (0, x)))).continuousAt_of_comp_left (hH 0).continuousAt (hρ _)
        (((hH 0).continuousAt.prodMk (continuousAt_const
          (y := a (ρ (H (0, x))) (H (0, x)) - b (H (0, x))))).congr ?_)
    filter_upwards [h0 _ x (hρ _)] with y hy
    exact Prod.ext rfl (hy.symm.trans (sub_add_sub_cancel' _ _ _).symm)
  set Γ := cov.liftHomotopy H ⟨_, hf⟩ fun _ => rfl
  have hΓ (x : X) : (Γ (1, x)).1 = x :=
    (congrFun (cov.liftHomotopy_lifts H ⟨_, hf⟩ fun _ => rfl) (1, x)).trans (h1 x)
  refine ⟨fun x => a (ρ x) x - (show G from (Γ (1, x)).2), fun i x hx => ?_⟩
  have h2 : ContinuousAt (fun y => (Z.localTriv i (Γ (1, y))).2) x :=
    continuous_snd.continuousAt.comp (((Z.localTriv i).continuousAt
      ((Z.mem_localTriv_source i _).2 ((hΓ x).symm ▸ hx))).comp
        (Γ.continuous.comp (.prodMk_right 1)).continuousAt)
  filter_upwards [h2.eventually_mem (mem_nhds_discrete.2 (mem_singleton _))] with y hy
  have h3 := mem_singleton_iff.1 hy
  rw [hT, hT, hΓ, hΓ] at h3
  rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm (a i y), add_comm (a i x), add_sub_assoc,
    add_sub_assoc]
  exact h3

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} {A : BifoldAtlas n I M K} {P Q : BifoldBundle A} {R R' : Set M}

/-- **A bundle has a frame** near each regular point. -/
theorem exists_isFrameOver_nhds (P : BifoldBundle A) {m : M} (hm : m ∉ K) :
    ∃ N G, IsOpen N ∧ m ∈ N ∧ IsFrameOver P N G := by
  obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A hm
  obtain ⟨k, rfl, hxk, -⟩ := BifoldPart.exists_piece (O := ⊤) hx trivial univ_mem
  let σ : M → Coord n := Function.invFunOn (A.chart k.index) k.domain
  have hσ {r} (hr : r ∈ k.domain) : σ (A.chart k.index r) = r := k.injOn_chart.leftInvOn_invFunOn hr
  refine ⟨A.chart k.index '' k.domain, fun i y => P.transition k.index i (σ (A.chart i y)) y,
    A.isOpen_image _ _ k.isOpen_domain fun r hr => (k.isRegularPoint hr).1, ⟨x, hxk, rfl⟩,
    fun {i y} hy hm => ?_, fun {i j y z} hy hz e hm => ?_, fun i y hy => ?_⟩
  · obtain ⟨r, hr, e⟩ := hm
    rw [← e, hσ hr]
    exact P.isRotation _ _ _ _ (k.isRegularPoint hr) hy e
  · obtain ⟨r, hr, e'⟩ := hm
    rw [← e, ← e', hσ hr]
    exact P.transition_comp _ _ _ _ _ _ (k.isRegularPoint hr) hy hz e' e
  · obtain ⟨hy, r, hr, e⟩ := hy
    obtain ⟨U, ψ, hU, hyU, hUd, hψy, hψm, hψ, hψc⟩ :=
      A.exists_lift i k.index y hy.1 r (k.isRegularPoint hr).1 e.symm
    obtain ⟨h, hh, hh'⟩ := P.exists_extension i k.index U ψ ⟨hU, hUd, hψm, hψ, hψc⟩
    have h1 : ContinuousAt ψ y := hψ.continuousOn.continuousAt (hU.mem_nhds hyU)
    have h2 : ∀ᶠ t in 𝓝 y, ψ t ∈ k.domain := h1.eventually (k.isOpen_domain.mem_nhds (hψy ▸ hr))
    refine (((starL' ℝ : End3 ≃L[ℝ] End3).continuous.continuousAt.comp
      (hh.continuousOn.continuousAt (hU.mem_nhds hyU))).congr ?_).continuousWithinAt
    filter_upwards [hU.mem_nhds hyU, h2, (isOpen_isRegularPoint A i).mem_nhds hy] with t h3 h4 h5
    have h6 := k.isRegularPoint h4
    rw [Function.comp_apply, hh' t h3 h5.2, ← hψc t h3, hσ h4]
    exact left_inv_eq_right_inv (P.isRotation _ _ _ _ h5 h6 (hψc t h3).symm).1 (by
      rw [P.transition_comp _ _ _ _ _ _ h6 h5 h6 (hψc t h3) (hψc t h3).symm,
        P.transition_self _ _ h6])

/-- The quaternions `u` extend the isomorphism `τ` of bundles to the lifts over `V`. -/
structure IsLiftedIso (L : SpinLift P R) (L' : SpinLift Q R') (τ : FrameZeroForm A) (V : Set M)
    (u : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]) : Prop where
  liftsRotation {p q x y} : p ∈ L.pieces → q ∈ L'.pieces → x ∈ p.2 → y ∈ q.2 →
    A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ V →
      LiftsRotation (u p q x y) (Q.transition p.1 q.1 x y * τ p.1 x)
  mul_eq {p p' q q' x x' y y'} : p ∈ L.pieces → p' ∈ L.pieces → q ∈ L'.pieces → q' ∈ L'.pieces →
    x ∈ p.2 → x' ∈ p'.2 → y ∈ q.2 → y' ∈ q'.2 → A.chart p.1 x = A.chart p'.1 x' →
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x = A.chart q'.1 y' → A.chart p.1 x ∈ V →
        u p' q' x' y' * L.lift p p' x x' = L'.lift q q' y y' * u p q x y
  continuousOn {p q U ψ} : p ∈ L.pieces → q ∈ L'.pieces → A.IsLift p.1 q.1 U ψ →
    ContinuousOn (fun r => u p q r (ψ r)) {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ V}

variable {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A} {V V' : Set M}
  {G : FrameZeroForm A} {s s' : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}
  {u u' : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}

/-- A lift of an isomorphism restricts to smaller sets. -/
theorem IsLiftedIso.mono (h : IsLiftedIso L L' τ V u) (hV : V' ⊆ V) : IsLiftedIso L L' τ V' u where
  liftsRotation hp hq hx hy e hm := h.liftsRotation hp hq hx hy e (hV hm)
  mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' hm :=
    h.mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' (hV hm)
  continuousOn hp hq hψ := (h.continuousOn hp hq hψ).mono fun _ hr => ⟨hr.1, hr.2.1, hV hr.2.2⟩

/-- Isomorphisms lift over a set if there are such quaternions. -/
theorem isCompatible_iff : L.IsCompatible L' V τ ↔ ∃ u, IsLiftedIso L L' τ V u :=
  ⟨fun ⟨u, h1, h2, h3⟩ => ⟨u, fun hp hq hx hy => h1 _ hp _ hq _ hx _ hy,
    fun hp hp' hq hq' hx hx' hy hy' => h2 _ hp _ hp' _ hq _ hq' _ hx _ hx' _ hy _ hy',
    fun hp hq hψ => h3 _ hp _ hq _ _ hψ⟩, fun ⟨u, h⟩ => ⟨u,
      fun _ hp _ hq _ hx _ hy => h.liftsRotation hp hq hx hy,
      fun _ hp _ hp' _ hq _ hq' _ hx _ hx' _ hy _ hy' => h.mul_eq hp hp' hq hq' hx hx' hy hy',
      fun _ hp _ hq _ _ hψ => h.continuousOn hp hq hψ⟩⟩

/-- **Lifts of frames** give a lift of an isomorphism. -/
theorem IsLiftedFrame.isLiftedIso (h : IsLiftedFrame L V G s)
    (h' : IsLiftedFrame L' V (fun i x => τ i x * G i x) s')
    (hG : IsFrameOver Q V fun i x => τ i x * G i x) :
    IsLiftedIso L L' τ V fun p q x y => s' q y * star (s p x) where
  liftsRotation {p q x y} hp hq hx hy e hm := by
    have h1 := lifts_star (h.liftsRotation hp hx hm)
    have h2 := hG.mul_eq ((L.isOpen_piece p hp).2 x hx).1 ((L'.isOpen_piece q hq).2 y hy).1 e hm
    have h3 := lifts_mul (h'.liftsRotation hq hy (e ▸ hm)) h1.1
    rwa [← h2, mul_assoc, mul_assoc, h1.2, mul_one] at h3
  mul_eq {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm := by
    have h1 := h.mul_eq hp hp' hx hx' e hm
    have h2 := h'.mul_eq hq hq' hy hy' (e'.symm.trans e'') (e' ▸ hm)
    have h3 := (L.liftsRotation p hp p' hp' x hx x' hx' e).1
    rw [← h1, ← h2, star_mul, mul_assoc, mul_assoc (star (s p x)), (unit_mul_star h3).2, mul_one,
      mul_assoc]
  continuousOn {p q U ψ} hp hq hψ := by
    refine ((h'.continuousOn hq).comp (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1)
      fun r hr => ⟨hr.2.1, ?_⟩).mul ((h.continuousOn hp).mono fun r hr => ⟨hr.1.2, hr.2.2⟩).star
    rw [hψ.2.2.2.2 r hr.1.1]
    exact hr.2.2

/-- Near each point an isomorphism which carries a frame to a frame has a lift. -/
theorem IsFrameOver.exists_isLiftedIso_nhds (hG : IsFrameOver P V G)
    (hG' : IsFrameOver Q V fun i x => τ i x * G i x) (hV : IsOpen V) (L : SpinLift P R)
    (L' : SpinLift Q R') {m : M} (hmV : m ∈ V) (hm : m ∈ R) (hm' : m ∈ R') :
    ∃ N u, IsOpen N ∧ m ∈ N ∧ IsLiftedIso L L' τ N u := by
  obtain ⟨N₁, s, hN₁, hm₁, -, hs⟩ := exists_isLiftedFrame_nhds L hV hG hmV hm
  obtain ⟨N₂, s', hN₂, hm₂, hN₂V, hs'⟩ := exists_isLiftedFrame_nhds L' hV hG' hmV hm'
  exact ⟨N₁ ∩ N₂, _, hN₁.inter hN₂, ⟨hm₁, hm₂⟩, (hs.mono inter_subset_left).isLiftedIso
    (hs'.mono inter_subset_right) (hG'.mono (inter_subset_right.trans hN₂V))⟩

/-- Near each point an isomorphism has a lift. -/
theorem exists_isLiftedIso_nhds (hτ : P.IsBundleIso Q τ) (L : SpinLift P R) (L' : SpinLift Q R')
    {m : M} (hm : m ∈ R) (hm' : m ∈ R') : ∃ N u, IsOpen N ∧ m ∈ N ∧ IsLiftedIso L L' τ N u := by
  have hmK : m ∉ K := by
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
    have hr := ((L.isOpen_piece p hp).2 x hx).1
    exact (isRegularPoint_iff hr.1).1 hr
  obtain ⟨N, G, hN, hmN, hG⟩ := exists_isFrameOver_nhds P hmK
  exact hG.exists_isLiftedIso_nhds ⟨fun hx hm => isRotation_mul (hτ.2.1 _ _ hx.1)
    (hG.isRotation hx hm), fun hx hy e hm => by
      rw [← mul_assoc, hτ.2.2 _ _ _ _ hx hy e, mul_assoc, hG.mul_eq hx hy e hm], fun i =>
        ((hτ.1 i).continuousOn.mono fun x hx => hx.1.1).mul (hG.continuousOn i)⟩ hN L L' hmN hm hm'

/-- Two lifts of an isomorphism which differ by signs do so by locally constant ones. -/
theorem IsLiftedIso.eventually_eq (h : IsLiftedIso L L' τ V u) (h' : IsLiftedIso L L' τ V' u')
    {a : M → ZMod 2} (ha : ∀ ⦃p⦄, p ∈ L.pieces → ∀ ⦃q⦄, q ∈ L'.pieces → ∀ ⦃x⦄, x ∈ p.2 → ∀ ⦃y⦄,
      y ∈ q.2 → A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ V ∩ V' →
        u' p q x y = paritySign (a (A.chart p.1 x)) • u p q x y) {m : M} (hm : m ∈ V ∩ V')
    (hR : m ∈ R) (hR' : m ∈ R') : ∀ᶠ z in 𝓝[V ∩ V'] m, a z = a m := by
  have hs (b c : ZMod 2) (h : b ≠ c) : paritySign b = -paritySign c := by
    have h1 : ∀ b c : ZMod 2, b ≠ c → (b = 0 ↔ c ≠ 0) := by decide
    by_cases hc : c = 0 <;> simp [paritySign, h1 b c h, hc]
  obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hR
  obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ hR'
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hψm, hψ, hψc⟩ := A.exists_lift p.1 q.1 x
    ((L.isOpen_piece p hp).2 x hx).1.1 y ((L'.isOpen_piece q hq).2 y hy).1.1 e.symm
  have hψ' : A.IsLift p.1 q.1 U ψ := ⟨hU, hUd, hψm, hψ, hψc⟩
  set S : Set (Coord n) := {r ∈ U ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ V ∩ V'}
  have hxS : x ∈ S := ⟨⟨hxU, hx⟩, hψx ▸ hy, hm⟩
  have hS {r} (hr : r ∈ S) : u' p q r (ψ r) = paritySign (a (A.chart p.1 r)) • u p q r (ψ r) :=
    ha hp hq hr.1.2 hr.2.1 (hψc r hr.1.1).symm hr.2.2
  have h1 : ContinuousWithinAt (fun r => u p q r (ψ r)) S x :=
    ((h.continuousOn hp hq hψ').mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) x hxS
  have h1' : ContinuousWithinAt (fun r => u' p q r (ψ r)) S x :=
    ((h'.continuousOn hp hq hψ').mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.2⟩) x hxS
  have h2 : ContinuousWithinAt (fun r => ‖u' p q r (ψ r) -
      paritySign (a (A.chart p.1 x)) • u p q r (ψ r)‖) S x :=
    (h1'.sub (h1.const_smul (paritySign (a (A.chart p.1 x))))).norm
  have h0 : ‖u' p q x (ψ x) - paritySign (a (A.chart p.1 x)) • u p q x (ψ x)‖ < 2 := by
    rw [hS hxS, sub_self, norm_zero]
    exact two_pos
  obtain ⟨O, hO, hxO, hOS⟩ := mem_nhdsWithin.1 (h2.eventually_lt_const h0)
  have h3 : IsOpen (O ∩ (p.2 ∩ (U ∩ ψ ⁻¹' q.2))) := hO.inter ((L.isOpen_piece p hp).1.inter
    (hψ.continuousOn.isOpen_inter_preimage hU (L'.isOpen_piece q hq).1))
  refine mem_nhdsWithin.2 ⟨_, A.isOpen_image p.1 _ h3 fun r hr => hUd hr.2.2.1,
    ⟨x, ⟨hxO, hx, hxU, hxS.2.1⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, hm'⟩
  have hr' : r ∈ S := ⟨⟨hr.2.2.1, hr.2.1⟩, hr.2.2.2, hm'⟩
  by_contra h4
  have h5 : ‖u' p q r (ψ r) - paritySign (a (A.chart p.1 x)) • u p q r (ψ r)‖ < 2 :=
    hOS ⟨hr.1, hr'⟩
  have h6 := (h.liftsRotation hp hq hr.2.1 hr.2.2.2 (hψc r hr.2.2.1).symm hm'.1).1
  rw [hS hr', hs _ _ h4, neg_smul, ← neg_add', norm_neg, ← two_smul ℝ, norm_smul, norm_smul,
    h6] at h5
  unfold paritySign at h5
  split_ifs at h5 <;> norm_num at h5

/-- Two lifts of an isomorphism differ by a sign at each point. -/
theorem IsLiftedIso.exists_sign (h : IsLiftedIso L L' τ V u) (h' : IsLiftedIso L L' τ V' u') :
    ∃ a : M → ZMod 2, ∀ ⦃p⦄, p ∈ L.pieces → ∀ ⦃q⦄, q ∈ L'.pieces → ∀ ⦃x⦄, x ∈ p.2 → ∀ ⦃y⦄,
      y ∈ q.2 → A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ V ∩ V' →
        u' p q x y = paritySign (a (A.chart p.1 x)) • u p q x y := by
  classical
  refine ⟨fun m => if ∃ p ∈ L.pieces, ∃ q ∈ L'.pieces, ∃ x ∈ p.2, ∃ y ∈ q.2,
    A.chart p.1 x = m ∧ A.chart q.1 y = m ∧ u' p q x y = u p q x y then 0 else 1,
      fun p hp q hq x hx y hy e hm => ?_⟩
  beta_reduce
  split_ifs with h1
  · obtain ⟨p', hp', q', hq', x', hx', y', hy', e1, e2, h1⟩ := h1
    have h2 := h.mul_eq hp' hp hq' hq hx' hx hy' hy e1 (e1.trans e2.symm) (e1.trans e)
      (e1.symm ▸ hm.1)
    have h3 := h'.mul_eq hp' hp hq' hq hx' hx hy' hy e1 (e1.trans e2.symm) (e1.trans e)
      (e1.symm ▸ hm.2)
    have h4 := norm_ne_zero_iff.1 ((L.liftsRotation p' hp' p hp x' hx' x hx e1).1 ▸ one_ne_zero)
    rw [h1, ← h2] at h3
    simpa [paritySign] using mul_right_cancel₀ h4 h3
  · have h2 := (CircleModel.eq_or_neg_of_lifts (h'.liftsRotation hp hq hx hy e hm.2)
      (h.liftsRotation hp hq hx hy e hm.1)).resolve_left fun h2 =>
        h1 ⟨p, hp, q, hq, x, hx, y, hy, rfl, e.symm, h2⟩
    simpa [paritySign] using h2

/-- **Isomorphisms which lift to determinant one** near each point of an open set and over a set
into which it can be moved lift over the open set. -/
theorem isCompatible_of_forall_nhds {T T₀ : Set M} (hT : IsOpen T) (hTR : T ⊆ R ∩ R')
    (hτ : ∀ m ∈ T, ∃ N u, IsOpen N ∧ m ∈ N ∧ IsLiftedIso L L' τ N u)
    (h₀ : L.IsCompatible L' T₀ τ) {h : ℝ × M → M} (hh : ContinuousOn h (Icc 0 1 ×ˢ T))
    (hhT : MapsTo h (Icc 0 1 ×ˢ T) T) (h0 : ∀ m ∈ T, h (0, m) = m)
    (h1 : ∀ m ∈ T, h (1, m) ∈ T₀) : L.IsCompatible L' T τ := by
  classical
  obtain ⟨u₀, hu₀⟩ := isCompatible_iff.1 h₀
  have hex (m : M) (hm : m ∈ T) : ∃ N u, IsOpen N ∧ m ∈ N ∧ N ⊆ T ∧ IsLiftedIso L L' τ N u := by
    obtain ⟨N, u, hN, hmN, hu⟩ := hτ m hm
    exact ⟨N ∩ T, u, hN.inter hT, ⟨hmN, hm⟩, inter_subset_right, hu.mono inter_subset_left⟩
  choose! N u hN hmN hNT hu using hex
  choose! a ha using fun i (hi : i ∈ T) j (hj : j ∈ T) => (hu i hi).exists_sign (hu j hj)
  choose! b hb using fun i (hi : i ∈ T) => (hu i hi).exists_sign hu₀
  have hs (c d : ZMod 2) : paritySign (c - d) * paritySign d = paritySign c := by
    rw [← paritySign_add, sub_add_cancel]
  -- the signs between two local lifts, and between a local lift and the given one
  have h2 {i j m : M} (hi : i ∈ T) (hj : j ∈ T) (hm : m ∈ N i ∩ N j) :
      ∀ᶠ z in 𝓝 m, a z j z - a z i z = a m j m - a m i m := by
    have hmT := hTR (hNT i hi hm.1)
    rw [← ((hN i hi).inter (hN j hj)).nhdsWithin_eq hm]
    refine (hu i hi).eventually_eq (hu j hj) (a := fun z => a z j z - a z i z)
      (fun p hp q hq x hx y hy e hz => ?_) hm hmT.1 hmT.2
    have hzT := hNT i hi hz.1
    rw [ha _ hzT i hi hp hq hx hy e ⟨hmN _ hzT, hz.1⟩, ha _ hzT j hj hp hq hx hy e
      ⟨hmN _ hzT, hz.2⟩, smul_smul, hs]
  have h3 {i m : M} (hi : i ∈ T) (hm : m ∈ T₀ ∩ N i) :
      ∀ᶠ z in 𝓝[T₀ ∩ N i] m, a z i z - b z z = a m i m - b m m := by
    have hmT := hTR (hNT i hi hm.2)
    refine hu₀.eventually_eq (hu i hi) (a := fun z => a z i z - b z z)
      (fun p hp q hq x hx y hy e hz => ?_) hm hmT.1 hmT.2
    have hzT := hNT i hi hz.2
    rw [ha _ hzT i hi hp hq hx hy e ⟨hmN _ hzT, hz.2⟩, hb _ hzT hp hq hx hy e ⟨hmN _ hzT, hz.1⟩,
      smul_smul, hs]
  have hH (t : unitInterval) (m : T) : ((1 - t : ℝ), (m : M)) ∈ Icc (0 : ℝ) 1 ×ˢ T :=
    ⟨⟨sub_nonneg.2 t.2.2, sub_le_self _ t.2.1⟩, m.2⟩
  let H : C(unitInterval × T, T) := ⟨fun z => ⟨h (1 - z.1, z.2), hhT (hH z.1 z.2)⟩,
    (hh.comp_continuous (f := fun z : unitInterval × T => ((1 - z.1 : ℝ), (z.2 : M))) (by fun_prop)
      fun z => hH z.1 z.2).subtype_mk _⟩
  have h4 (i m : T) (hm : (H (0, m) : M) ∈ N i) : ∀ᶠ z in 𝓝 m,
      a (H (0, z)) i (H (0, z)) - b (H (0, z)) (H (0, z)) =
        a (H (0, m)) i (H (0, m)) - b (H (0, m)) (H (0, m)) := by
    have h5 (z : T) : (H (0, z) : M) ∈ T₀ := by simpa [H] using h1 z z.2
    have h6 : Tendsto (fun z : T => (H (0, z) : M)) (𝓝 m) (𝓝 (H (0, m) : M)) :=
      (continuous_subtype_val.comp (H.continuous.comp (.prodMk_right 0))).continuousAt
    have h7 : ∀ᶠ z in 𝓝 m, (H (0, z) : M) ∈ T₀ ∩ N i :=
      (h6.eventually ((hN i i.2).mem_nhds hm)).mono fun z hz => ⟨h5 z, hz⟩
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h6 h7).eventually
      (h3 i.2 ⟨h5 m, hm⟩)
  obtain ⟨c, hc⟩ := exists_potential_of_homotopy (V := fun i : T => ((↑) : T → M) ⁻¹' N i)
    (a := fun i m => a m i m) (b := fun m => b m m)
    (fun i => (hN i i.2).preimage continuous_subtype_val) (fun m => ⟨m, hmN m m.2⟩)
    (fun i j m hm => continuousAt_subtype_val.eventually (h2 i.2 j.2 hm)) H h4
    fun m => Subtype.ext (by simpa [H] using h0 m m.2)
  -- the lift
  let c' (m : M) : ZMod 2 := if h : m ∈ T then c ⟨m, h⟩ else 0
  let v (p q : A.Index × Set (Coord n)) (x y : Coord n) : ℍ[ℝ] :=
    paritySign (c' (A.chart p.1 x)) • u (A.chart p.1 x) p q x y
  have hv {i : M} (hi : i ∈ T) {p} (hp : p ∈ L.pieces) {q} (hq : q ∈ L'.pieces) {x} (hx : x ∈ p.2)
      {y} (hy : y ∈ q.2) (e : A.chart p.1 x = A.chart q.1 y) (hm : A.chart p.1 x ∈ N i) :
      v p q x y = paritySign (c' (A.chart p.1 x) - a (A.chart p.1 x) i (A.chart p.1 x)) •
        u i p q x y := by
    have hmT := hNT i hi hm
    rw [ha _ hmT i hi hp hq hx hy e ⟨hmN _ hmT, hm⟩, smul_smul, hs]
  have hc' {m : M} (hm : m ∈ T) : ∀ᶠ z in 𝓝 m, c' z - a z m z = c' m - a m m m := by
    have h5 := hc ⟨m, hm⟩ ⟨m, hm⟩ (hmN m hm)
    rw [← hT.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨m, hm⟩, eventually_map]
    filter_upwards [h5] with z hz
    rw [show c' z = c z from dif_pos z.2, show c' m = c ⟨m, hm⟩ from dif_pos hm, ← neg_sub, hz,
      neg_sub]
  refine isCompatible_iff.2 ⟨v, fun {p q x y} hp hq hx hy e hm => ?_,
    fun {p p' q q' x x' y y'} hp hp' hq hq' hx hx' hy hy' e e' e'' hm => ?_,
      fun {p q U ψ} hp hq hψ r hr => ?_⟩
  · have h5 := (hu _ hm).liftsRotation hp hq hx hy e (hmN _ hm)
    simp only [v, paritySign]
    split_ifs
    · rwa [one_smul]
    · simpa using lifts_mul FlatModel.liftsRotation_neg_one h5
  · have h5 := (hu _ hm).mul_eq hp hp' hq hq' hx hx' hy hy' e e' e'' (hmN _ hm)
    simp only [v]
    rw [← e, smul_mul_assoc, mul_smul_comm, h5]
  · set m := A.chart p.1 r
    have hm : m ∈ T := hr.2.2
    have h5 := ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
      (hψ.2.1 hr.1.1))).eventually (((hN m hm).eventually_mem (hmN m hm)).and (hc' hm))
    have h6 := ((hu m hm).continuousOn hp hq hψ r ⟨hr.1, hr.2.1, hmN m hm⟩).const_smul
      (paritySign (c' m - a m m m))
    refine (h6.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with t ht h
      exact ⟨ht.1, ht.2.1, h.1⟩
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with t ht h
      rw [hv hm hp hq ht.1.2 ht.2.1 (hψ.2.2.2.2 t ht.1.1).symm h.1, h.2]
      rfl
    · exact hv hm hp hq hr.1.2 hr.2.1 (hψ.2.2.2.2 r hr.1.1).symm (hmN m hm)

/-- **Isomorphisms which lift to determinant one** over a set lift over every open set which can be
moved into it. -/
theorem isCompatible_of_homotopy (hτ : P.IsBundleIso Q τ) {T T₀ : Set M} (hT : IsOpen T)
    (hTR : T ⊆ R ∩ R') (h₀ : L.IsCompatible L' T₀ τ) {h : ℝ × M → M}
    (hh : ContinuousOn h (Icc 0 1 ×ˢ T)) (hhT : MapsTo h (Icc 0 1 ×ˢ T) T)
    (h0 : ∀ m ∈ T, h (0, m) = m) (h1 : ∀ m ∈ T, h (1, m) ∈ T₀) : L.IsCompatible L' T τ :=
  isCompatible_of_forall_nhds hT hTR (fun _ hm =>
    exists_isLiftedIso_nhds hτ L L' (hTR hm).1 (hTR hm).2) h₀ hh hhT h0 h1

end FurtherProofs.Orbifold.Official
