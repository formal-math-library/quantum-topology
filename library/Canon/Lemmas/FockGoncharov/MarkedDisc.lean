/-
Framed local systems on the closed disc with marked points on its boundary.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.FockGoncharov.DiscGraph
import Canon.Lemmas.GarsideBaxter.GroupImage.Isotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# The closed disc with marked points on its boundary

A framed local system on the closed disc with marked points `P` on its boundary circle is the same
as a family of flags indexed by `P`, up to a common projective transformation: the disc less the
points is convex, so the flag near each marked point can be carried to the centre along segments.

## Main definitions and results

* `FurtherNotions.MarkedDisc.centreFlag L p`: the flag at `p`, carried to the centre.
* `FurtherNotions.MarkedDisc.isIsomorphic_iff`: isomorphic systems are those whose flags at the centre
  differ by one projective transformation.
-/

open CategoryTheory Filter Topology FockGoncharov
open scoped MatrixGroups unitInterval

noncomputable section

namespace FurtherNotions.MarkedDisc

universe v

variable {K : Type v} [Field K] {m : ℕ} {P : Finset Disc}

/-- The disc less marked points on its boundary, as a set of complex numbers. -/
def complement (P : Finset Disc) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ ∀ p ∈ P, z ≠ p}

/-- A point of the disc is no marked point when it belongs to the complement. -/
theorem coe_mem_complement (x : ↥((P : Set Disc)ᶜ)) : (x : ℂ) ∈ complement P :=
  ⟨Disc.norm_le_one x.1, fun p hp e => x.2 (by rwa [Subtype.ext e])⟩

variable [hP : Fact (∀ p ∈ P, ‖(p : ℂ)‖ = 1)]

/-- The disc less marked points on its boundary is convex. -/
theorem convex_complement : Convex ℝ (complement P) := by
  intro x hx y hy a b ha hb hab
  refine ⟨mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) 1 (mem_closedBall_zero_iff.2 hx.1)
    (mem_closedBall_zero_iff.2 hy.1) ha hb hab), fun p hp e => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    rw [← add_smul, hab, one_smul] at e
    exact hx.2 p hp e
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    exact hy.2 p hp (by simpa using e)
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    exact hx.2 p hp (by simpa using e)
  have h := combo_mem_ball_of_ne (mem_closedBall_zero_iff.2 hx.1) (mem_closedBall_zero_iff.2 hy.1)
    hxy ha' hb' hab
  rw [e, mem_ball_zero_iff, hP.out p hp] at h
  exact lt_irrefl _ h

/-- A point of the convex set as one of the marked disc. -/
def ofComplement (z : ℂ) (hz : z ∈ complement P) : ↥((P : Set Disc)ᶜ) :=
  ⟨Disc.mk z hz.1, fun h => hz.2 _ h rfl⟩

omit hP in
@[simp]
theorem coe_ofComplement (z : ℂ) (hz : z ∈ complement P) : (ofComplement z hz : ℂ) = z :=
  rfl

variable (P) in
/-- The centre of the disc. -/
def centre : ↥((P : Set Disc)ᶜ) :=
  ofComplement 0 ⟨by simp, fun p hp e => by simpa [← e] using hP.out p hp⟩

/-- The segment between two points of the disc less the marked points. -/
def segment (x y : ↥((P : Set Disc)ᶜ)) : Path x y where
  toFun t := ofComplement ((1 - (t : ℝ)) • (x : ℂ) + (t : ℝ) • (y : ℂ))
    (convex_complement (coe_mem_complement x) (coe_mem_complement y) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel 1 _))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  source' := Subtype.ext (Subtype.ext (by simp))
  target' := Subtype.ext (Subtype.ext (by simp))

/-- The disc less marked points on its boundary is simply connected. -/
instance : SimplyConnectedSpace ↥((P : Set Disc)ᶜ) := by
  have : ContractibleSpace (complement P) :=
    convex_complement.contractibleSpace ⟨_, coe_mem_complement (centre P)⟩
  let e : ↥((P : Set Disc)ᶜ) ≃ₜ complement P :=
    { toFun z := ⟨z, coe_mem_complement z⟩
      invFun z := ofComplement z.1 z.2
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- Paths with the same ends have the same transport. -/
theorem transport_eq {G : Type*} [Group G]
    (ρ : FundamentalGroupoid ↥((P : Set Disc)ᶜ) ⥤ SingleObj G) {x y : ↥((P : Set Disc)ᶜ)}
    (γ δ : Path x y) : transport ρ γ = transport ρ δ := by
  rw [transport, transport, Quotient.sound (SimplyConnectedSpace.paths_homotopic γ δ)]

/-- Round a marked point there are discs which the segments do not leave. -/
theorem exists_nhds_segment {p : Disc} {U : Set Disc} (hU : U ∈ 𝓝 p) :
    ∃ V ∈ 𝓝 p, V ⊆ U ∧ ∀ x y : ↥((P : Set Disc)ᶜ), (x : Disc) ∈ V → (y : Disc) ∈ V →
      ∀ t, (segment x y t : Disc) ∈ V := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨_, Metric.ball_mem_nhds p hr, hrU, fun x y hx hy t => ?_⟩
  exact convex_ball (p : ℂ) r (show (x : ℂ) ∈ Metric.ball (p : ℂ) r from hx)
    (show (y : ℂ) ∈ Metric.ball (p : ℂ) r from hy) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)

/-- The marked points are limits of points of the complement. -/
instance neBot_comap (p : P) :
    NeBot (comap (Subtype.val : ↥((P : Set Disc)ᶜ) → Disc) (𝓝 (p : Disc))) := by
  refine mem_closure_iff_comap_neBot.1 ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have h0 : 0 < δ := by positivity
  have h1 : δ ≤ 1 / 2 := min_le_right _ _
  have h2 : δ ≤ ε / 2 := min_le_left _ _
  have hp := hP.out p p.2
  have hn : ‖(1 - δ) • ((p : Disc) : ℂ)‖ = 1 - δ := by
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨_, (ofComplement ((1 - δ) • ((p : Disc) : ℂ)) ⟨by linarith, fun q hq e => ?_⟩).2, ?_⟩
  · have := hP.out q hq
    rw [← e, hn] at this
    linarith
  · show dist ((p : Disc) : ℂ) ((1 - δ) • ((p : Disc) : ℂ)) < ε
    rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel, norm_smul, hp, mul_one,
      Real.norm_eq_abs, abs_of_pos h0]
    linarith

/-- Where the framing is flat the flags, carried to the centre, are one flag. -/
theorem transport_smul_flag_eq (L : FramedLocalSystem K m P) (p : P) {V : Set Disc}
    (hV : ∀ x y : ↥((P : Set Disc)ᶜ), (x : Disc) ∈ V → (y : Disc) ∈ V →
      ∀ t, (segment x y t : Disc) ∈ V)
    (hflat : ∀ (x y : ↥((P : Set Disc)ᶜ)) (γ : Path x y), (∀ t, (γ t : Disc) ∈ V) →
      L.flag p y = transport L.localSystem γ • L.flag p x)
    {x y : ↥((P : Set Disc)ᶜ)} (hx : (x : Disc) ∈ V) (hy : (y : Disc) ∈ V)
    (γ : Path x (centre P)) (δ : Path y (centre P)) :
    transport L.localSystem γ • L.flag p x = transport L.localSystem δ • L.flag p y := by
  rw [hflat x y (segment x y) (hV x y hx hy), ← mul_smul, ← GarsideBaxter.transport_trans_eq_mul,
    transport_eq L.localSystem γ]

/-- The flag of a framed local system at a marked point can be carried to the centre. -/
theorem exists_centreFlag (L : FramedLocalSystem K m P) (p : P) :
    ∃ G : Flag K m, ∀ᶠ z in comap Subtype.val (𝓝 (p : Disc)), ∀ γ : Path z (centre P),
      transport L.localSystem γ • L.flag p z = G := by
  obtain ⟨U, hU, hflat⟩ := L.flag_flat p
  obtain ⟨V, hV, hVU, hseg⟩ := exists_nhds_segment (P := P) hU
  obtain ⟨x, hx⟩ := (neBot_comap p).nonempty_of_mem (preimage_mem_comap hV)
  exact ⟨_, eventually_of_mem (preimage_mem_comap hV) fun z hz γ => transport_smul_flag_eq L p hseg
    (fun x y γ hγ => hflat x y γ fun t => hVU (hγ t)) hz hx γ (segment x (centre P))⟩

/-- The flag of a framed local system at a marked point, carried to the centre. -/
def centreFlag (L : FramedLocalSystem K m P) (p : P) : Flag K m :=
  (exists_centreFlag L p).choose

/-- Near a marked point the flags are carried to the one at the centre. -/
theorem eventually_centreFlag (L : FramedLocalSystem K m P) (p : P) :
    ∀ᶠ z in comap Subtype.val (𝓝 (p : Disc)), ∀ γ : Path z (centre P),
      centreFlag L p = transport L.localSystem γ • L.flag p z :=
  (exists_centreFlag L p).choose_spec.mono fun _ h γ => (h γ).symm

/-- The flag at the centre is that of any point where the framing is flat. -/
theorem centreFlag_eq (L : FramedLocalSystem K m P) (p : P) {V : Set Disc} (hV : V ∈ 𝓝 (p : Disc))
    (hseg : ∀ x y : ↥((P : Set Disc)ᶜ), (x : Disc) ∈ V → (y : Disc) ∈ V →
      ∀ t, (segment x y t : Disc) ∈ V)
    (hflat : ∀ (x y : ↥((P : Set Disc)ᶜ)) (γ : Path x y), (∀ t, (γ t : Disc) ∈ V) →
      L.flag p y = transport L.localSystem γ • L.flag p x)
    {x : ↥((P : Set Disc)ᶜ)} (hx : (x : Disc) ∈ V) (γ : Path x (centre P)) :
    centreFlag L p = transport L.localSystem γ • L.flag p x := by
  obtain ⟨z, hz, hzV⟩ := ((eventually_centreFlag L p).and (preimage_mem_comap hV)).exists
  rw [hz (segment z (centre P))]
  exact transport_smul_flag_eq L p hseg hflat hzV hx _ γ

/-- Flags carried from the centre along segments are carried to one another. -/
theorem transport_segment_smul (ρ : FundamentalGroupoid ↥((P : Set Disc)ᶜ) ⥤ SingleObj PGL(m, K))
    (G : Flag K m) {x y : ↥((P : Set Disc)ᶜ)} (γ : Path x y) :
    transport ρ (segment (centre P) y) • G =
      transport ρ γ • transport ρ (segment (centre P) x) • G := by
  rw [← mul_smul, ← GarsideBaxter.transport_trans_eq_mul]
  exact congrArg (· • G) (transport_eq ρ _ _)

/-- The framed local system with the transport `ρ` and the flags `Φ`, seen from the centre. -/
def ofFlags (ρ : FundamentalGroupoid ↥((P : Set Disc)ᶜ) ⥤ SingleObj PGL(m, K))
    (Φ : P → Flag K m) : FramedLocalSystem K m P where
  localSystem := ρ
  flag p z := transport ρ (segment (centre P) z) • Φ p
  flag_flat p := ⟨Set.univ, univ_mem, fun _ _ γ _ => transport_segment_smul ρ (Φ p) γ⟩

/-- A segment and its reverse have inverse transports. -/
theorem transport_segment_mul {G : Type*} [Group G]
    (ρ : FundamentalGroupoid ↥((P : Set Disc)ᶜ) ⥤ SingleObj G) (x y : ↥((P : Set Disc)ᶜ)) :
    transport ρ (segment y x) * transport ρ (segment x y) = 1 := by
  rw [← GarsideBaxter.transport_trans_eq_mul, transport_eq ρ _ (Path.refl x)]
  exact ρ.map_id ⟨x⟩

/-- The system built from flags seen from the centre has these flags there. -/
@[simp]
theorem centreFlag_ofFlags (ρ : FundamentalGroupoid ↥((P : Set Disc)ᶜ) ⥤ SingleObj PGL(m, K))
    (Φ : P → Flag K m) (p : P) : centreFlag (ofFlags ρ Φ) p = Φ p := by
  obtain ⟨z, hz⟩ := (eventually_centreFlag (ofFlags ρ Φ) p).exists
  rw [hz (segment z (centre P))]
  show transport ρ _ • transport ρ _ • Φ p = Φ p
  rw [← mul_smul, transport_segment_mul, one_smul]

/-- With trivial transport the flags at the centre are the given ones. -/
@[simp]
theorem centreFlag_constantSystem (Φ : P → Flag K m) (p : P) :
    centreFlag (constantSystem Φ) p = Φ p := by
  obtain ⟨z, hz⟩ := (eventually_centreFlag (constantSystem Φ) p).exists
  rw [hz (segment z (centre P)), transport_constantSystem, one_smul]
  rfl

/-- An isomorphism moves the flags at the centre by its value there. -/
theorem centreFlag_of_isIsomorphism {L L' : FramedLocalSystem K m P}
    {η : ↥((P : Set Disc)ᶜ) → PGL(m, K)} (h : L.IsIsomorphism L' η) (p : P) :
    centreFlag L' p = η (centre P) • centreFlag L p := by
  obtain ⟨z, ⟨hz, hz'⟩, hη⟩ :=
    (((eventually_centreFlag L p).and (eventually_centreFlag L' p)).and (h.2 p)).exists
  rw [hz (segment z (centre P)), hz' (segment z (centre P)), h.1, hη]
  simp only [mul_smul, inv_smul_smul]

/-- **Framed local systems on the disc with marked points are configurations of flags**: two of
them are isomorphic when one projective transformation carries the flags of the first, seen from
the centre, to those of the second. -/
theorem isIsomorphic_iff {L L' : FramedLocalSystem K m P} :
    L.IsIsomorphic L' ↔ ∃ a : PGL(m, K), ∀ p, centreFlag L' p = a • centreFlag L p := by
  refine ⟨fun ⟨η, h⟩ => ⟨_, centreFlag_of_isIsomorphism h⟩, fun ⟨a, ha⟩ =>
    ⟨fun z => transport L'.localSystem (segment (centre P) z) * a *
      transport L.localSystem (segment z (centre P)), fun x y γ => ?_, fun p => ?_⟩⟩
  · rw [eq_mul_inv_iff_mul_eq, mul_assoc _ _ (transport L.localSystem γ),
      ← GarsideBaxter.transport_trans_eq_mul, ← mul_assoc, ← mul_assoc,
      ← GarsideBaxter.transport_trans_eq_mul,
      transport_eq L.localSystem (γ.trans _) (segment x (centre P)),
      transport_eq L'.localSystem (Path.trans _ γ) (segment (centre P) y)]
  · filter_upwards [eventually_centreFlag L p, eventually_centreFlag L' p] with z hz hz'
    rw [mul_smul, ← hz, mul_smul, ← ha, hz' (segment z (centre P)), ← mul_smul,
      transport_segment_mul, one_smul]

/-- An automorphism is trivial when its value at the centre is. -/
theorem eq_one_of_isIsomorphism {L : FramedLocalSystem K m P} {η : ↥((P : Set Disc)ᶜ) → PGL(m, K)}
    (h : L.IsIsomorphism L η) (h1 : η (centre P) = 1) : η = 1 := by
  funext z
  have e := h.1 (centre P) z (segment (centre P) z)
  rw [h1, inv_one, mul_one] at e
  exact mul_eq_right.1 e.symm

/-- If matrices give a system, and their images under a homomorphism of fields another, then the
flags of the two at the centre have frames of which one is the image of the other. -/
theorem exists_frame_centreFlag {K' : Type*} [Field K'] (φ : K →+* K') {L : FramedLocalSystem K m P}
    {L' : FramedLocalSystem K' m P}
    {A : ∀ ⦃a b : ↥((P : Set Disc)ᶜ)⦄, Path a b → Matrix (Fin m) (Fin m) K}
    {B : P → ↥((P : Set Disc)ᶜ) → Matrix (Fin m) (Fin m) K} (hL : L.IsGivenByMatrices A B)
    (hL' : L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) fun p z => (B p z).map φ) (p : P) :
    ∃ u : GL (Fin m) K, centreFlag L p = (u : Flag K m) ∧
      centreFlag L' p = (Matrix.GeneralLinearGroup.map φ u : Flag K' m) := by
  obtain ⟨z, hz, hz'⟩ := ((eventually_centreFlag L p).and (eventually_centreFlag L' p)).exists
  have γ := segment z (centre P)
  obtain ⟨u, hu, e⟩ := hL.2 p z
  obtain ⟨u', hu', e'⟩ := hL'.2 p z
  obtain ⟨v, hv, t⟩ := hL.1 γ
  obtain ⟨v', hv', t'⟩ := hL'.1 γ
  refine ⟨v * u, by rw [hz γ, e, t]; rfl, ?_⟩
  rw [hz' γ, e', t', show u' = Matrix.GeneralLinearGroup.map φ u from
      Units.ext (hu'.trans (congrArg (fun N => Matrix.map N φ) hu.symm)),
    show v' = Matrix.GeneralLinearGroup.map φ v from
      Units.ext (hv'.trans (congrArg (fun N => Matrix.map N φ) hv.symm)), map_mul]
  rfl

end FurtherNotions.MarkedDisc
