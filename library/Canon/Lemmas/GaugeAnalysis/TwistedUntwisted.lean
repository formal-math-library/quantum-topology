/-
Trajectories of twisted data are met once, and the trivial group gives the untwisted differential.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedHomologyValues
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking

/-!
# The twisted differential and the differential of the marked bifold

The twisted differential takes the trajectories that leave one representative of a critical point.
As the enlarged gauge group acts freely, two of them that an automorphism of the representative
carries into each other are one orbit under translation.  For the trivial group the orbits
therefore inject into the trajectories of the marked bifold up to isomorphism and translation, and
the reduction modulo two of the chains takes the signed differential to the differential of the
marked bifold, when the signs are coherent and every trajectory has a signed representative.

## Main results

* `GaugeAnalysis.orbit_eq_of_carries`: trajectories are met once, by freeness.
* `GaugeAnalysis.orbit_eq_of_unparametrised_eq`: the orbits inject for the trivial group.
* `GaugeAnalysis.reduction_differential`: the reduction commutes with the differentials.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FarTopology.Excision
open FarTopology.Excision.TwistedFloerData
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)

/-- An isomorphism of determinant one lies in the gauge group enlarged by every group of
classes. -/
theorem isTwistedIso_of_isIso {Y : Type*} [TopologicalSpace Y] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [ChartedSpace H Y] {K w : Set Y}
    {A : BifoldAtlas 3 I Y K} (φ : AddSubgroup (signClasses Y))
    {c c' : MarkedConnection A univ w} {τ : FrameZeroForm A} (h : c.IsIso c' τ) :
    IsTwistedIso φ c c' τ :=
  ⟨h.1, h.2.1, 0, zero_mem _, fun _ _ hN =>
    ⟨fun _ _ _ _ => rfl, fun _ => BifoldConnection.isCompatible_mono hN h.2.2⟩⟩

section Webs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {a : InstantonWeb.FloerData I S U w}

/-- Trajectories of one class differ by one isomorphism and one translation. -/
theorem exists_shift_of_eq {x y : a.CriticalClass} {T T' : a.Trajectory x y}
    (h : (Quot.mk _ T : a.UnparametrisedTrajectory x y) = Quot.mk _ T') :
    ∃ (τ : FrameZeroForm a.atlas) (s : ℝ), T.1.1.bundle.IsBundleIso T'.1.1.bundle τ ∧
      T.1.1.spin.IsCompatible T'.1.1.spin (U \ (S ∪ w)) τ ∧
        ∀ t, Carries τ (T.1.2 (t + s)) (T'.1.2 t) := by
  have hh := Quot.eqvGen_exact h
  clear h
  induction hh with
  | rel u v huv => exact huv
  | refl u =>
    refine ⟨fun _ _ => 1, 0, BifoldConnection.isBundleIso_refl _,
      BifoldConnection.isCompatible_refl _, fun t => ?_⟩
    rw [add_zero]
    exact BifoldConnection.carries_refl _
  | symm u v _ ih =>
    obtain ⟨τ, s, h1, h2, h3⟩ := ih
    refine ⟨_, -s, isBundleIso_star h1,
      BifoldConnection.isCompatible_symm h1 h2, fun t => ?_⟩
    have := BifoldConnection.carries_symm h1.1 h1.2.1 (h3 (t + -s))
    rwa [neg_add_cancel_right] at this
  | trans u v z _ _ ih ih' =>
    obtain ⟨τ, s, h1, h2, h3⟩ := ih
    obtain ⟨τ', s', h1', h2', h3'⟩ := ih'
    refine ⟨_, s' + s, BifoldConnection.isBundleIso_trans h1 h1',
      BifoldConnection.isCompatible_trans h1' subset_rfl h2 h2', fun t => ?_⟩
    have := BifoldConnection.carries_trans h1.1 h1'.1 (h3 (t + s')) (h3' t)
    rwa [add_assoc] at this

end Webs

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}

/-- If an automorphism of the bundle whose obstruction lies in the group carries one trajectory
from a critical connection to a translate of another, the two are one orbit under translation:
in the limit it fixes the connection, so freeness makes it the identity. -/
theorem orbit_eq_of_carries (a : TwistedFloerData X φ) (p : a.CriticalPoint)
    {β β' : FrameOneForm a.atlas} {B B' : ℝ → FrameOneForm a.atlas}
    (h : IsFlowLine a.metric a.perturbation p.1.spin p.1.form β B)
    (h' : IsFlowLine a.metric a.perturbation p.1.spin p.1.form β' B')
    {τ : FrameZeroForm a.atlas} {s : ℝ} (hb : p.1.bundle.IsBundleIso p.1.bundle τ)
    (hobs : ∃ u ∈ φ, HasObstruction p.1.spin p.1.spin τ u)
    (hc : ∀ t, Carries τ (B (t + s)) (B' t)) :
    range (fun c : ℝ => fun t => B' (t + c)) = range fun c : ℝ => fun t => B (t + c) := by
  have hlim : Carries τ p.1.form p.1.form := by
    intro i x hx μ
    have hstart : ∀ {γ : FrameOneForm a.atlas} {C : ℝ → FrameOneForm a.atlas},
        IsFlowLine a.metric a.perturbation p.1.spin p.1.form γ C →
          Tendsto (fun t => C t i x μ) atBot (𝓝 (p.1.form i x μ)) := fun {γ C} hC => by
      have := (tendsto_of_isExpSmall hC.2.2.2.1 (Iic_mem_atBot 0)
        tendsto_abs_atBot_atTop hx μ).add_const (p.1.form i x μ)
      simpa using this
    refine tendsto_nhds_unique ((hstart h').mul tendsto_const_nhds) (Tendsto.congr
      (fun t => (hc t i x hx μ).symm) ?_)
    exact (tendsto_const_nhds.mul
      ((hstart h).comp (tendsto_atBot_add_const_right _ s tendsto_id))).sub tendsto_const_nhds
  have hone : ∀ i, ∀ x ∈ a.atlas.domain i, τ i x = 1 :=
    a.actsFreely p.1 τ p.2 ⟨hb, hlim, hobs⟩
  have heq : B' = fun t => B (t + s) := by
    funext t i x μ
    by_cases hx : x ∈ a.atlas.domain i
    · have h1 := hc t i x hx μ
      have e : τ i =ᶠ[𝓝 x] fun _ => 1 :=
        eventually_of_mem ((a.atlas.isOpen_domain i).mem_nhds hx) (hone i)
      simpa [hone i x hx, pderiv, e.fderiv_eq] using h1
    · rw [(h'.1 t).2.1 i x hx, (h.1 (t + s)).2.1 i x hx]
  subst heq
  ext f
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c + s, funext fun t => by simp [add_assoc]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c - s, funext fun t => by simp [add_assoc]⟩

/-- The data of a marked bifold underlying data for the trivial group. -/
abbrev untwistedData (a : TwistedFloerData X ⊥) :
    InstantonWeb.FloerData (𝓡 3) X.link univ X.curve :=
  ⟨a.atlas, a.bifold.isOriented, a.isConvex, a.metric, a.perturbation, a.isGood⟩

/-- For the trivial group, trajectories on one marked connection that are one unparametrised
trajectory of the marked bifold are one orbit. -/
theorem orbit_eq_of_unparametrised_eq (a : TwistedFloerData X ⊥)
    {x y : (untwistedData a).CriticalClass} {T T' : (untwistedData a).Trajectory x y}
    (hc : T.1.1 = T'.1.1)
    (h : (Quot.mk _ T : (untwistedData a).UnparametrisedTrajectory x y) = Quot.mk _ T') :
    range (fun c : ℝ => fun t => T'.1.2 (t + c)) =
      range fun c : ℝ => fun t => T.1.2 (t + c) := by
  obtain ⟨τ, s, h1, h2, h3⟩ := exists_shift_of_eq h
  obtain ⟨hx, β, hy, hB, -⟩ := T.2
  obtain ⟨hx', β', hy', hB', -⟩ := T'.2
  rw [← hc] at h1 h2 hB'
  exact orbit_eq_of_carries a ⟨T.1.1, hx⟩ hB hB' h1
    ⟨0, zero_mem _, fun N _ hN =>
      ⟨fun _ _ _ _ => rfl, fun _ => BifoldConnection.isCompatible_mono hN h2⟩⟩ h3

/-- For the trivial group the reduction of the chains modulo two carries the signed differential
to that of the marked bifold, if finitely many orbits leave each point, each with one sign, and
every trajectory of the marked bifold has such a representative. -/
theorem reduction_differential (a : TwistedFloerData X ⊥)
    (hrel : ∀ p q ε, SamePoint (a := a) p q ε → IsUnit ε →
      countValue (SamePoint (a := a)) IsIncidence p = ε • countValue _ IsIncidence q)
    (hsign : ∀ p O q σ, IsIncidence (a := a) p O q σ → IsUnit σ ∧ ∀ q' σ',
      IsIncidence p O q' σ' →
        σ' • SignedQuotient.point (SamePoint (a := a)) q' = σ • SignedQuotient.point _ q)
    (hfin : ∀ p : a.OrientedPoint, {O | ∃ q σ, IsIncidence p O q σ}.Finite)
    (hall : ∀ (p : a.OrientedPoint) (y : (untwistedData a).CriticalClass)
      (T : (untwistedData a).Trajectory (Quot.mk _ p.point) y),
      ∃ (T' : (untwistedData a).Trajectory (Quot.mk _ p.point) y) (q : a.OrientedPoint) (σ : ℤ),
        T'.1.1 = p.connection ∧
          IsIncidence p (range fun c : ℝ => fun t => T'.1.2 (t + c)) q σ ∧
          (Quot.mk _ T' : (untwistedData a).UnparametrisedTrajectory _ _) = Quot.mk _ T)
    (r : a.Chain →+ (untwistedData a).Chain)
    (hr : ∀ p : a.OrientedPoint,
      r (SignedQuotient.point _ p) = Finsupp.single (Quot.mk _ p.point) 1)
    (z : a.Chain) : r (a.differential z) = (untwistedData a).differential (r z) := by
  classical
  suffices h : ∀ p, r (a.differential (SignedQuotient.point _ p)) =
      (untwistedData a).differential (r (SignedQuotient.point _ p)) from
    sub_eq_zero.1 (AddMonoidHom.mem_ker.1 (mem_of_forall_point_mem
      (S := (r.comp a.differential - (untwistedData a).differential.toAddMonoidHom.comp r).ker)
      (fun p => AddMonoidHom.mem_ker.2 (sub_eq_zero.2 (h p))) z))
  intro p
  let b := untwistedData a
  let x : b.CriticalClass := Quot.mk _ p.point
  let Z := Σ y, b.UnparametrisedTrajectory x y
  let O : Type _ := {O // ∃ q σ, IsIncidence p O q σ}
  have : Fintype O := (hfin p).fintype
  choose q σ hO using fun o : O => o.2
  have hinc := hO
  choose B hβ hconn horb hflow hind _ using hO
  have hy : ∀ o, (q o).connection.form ∈
      criticalForms a.metric a.perturbation p.connection.spin := fun o =>
    (congrArg (fun c : MarkedConnection a.atlas univ X.curve =>
      c.form ∈ criticalForms a.metric a.perturbation c.spin) (hconn o)).mp (q o).point.2
  let T : ∀ o, b.Trajectory x (Quot.mk _ (q o).point) := fun o =>
    ⟨(p.connection, B o), p.point.2, (q o).connection.form, hy o, hflow o, hind o, rfl,
      congrArg (Quot.mk _) (Subtype.ext (hconn o).symm)⟩
  let Φ : O → Z := fun o => ⟨Quot.mk _ (q o).point, Quot.mk _ (T o)⟩
  have hsig : ∀ {y y' : b.CriticalClass} (V : b.Trajectory x y) (V' : b.Trajectory x y'), y = y' →
      (∃ (τ : FrameZeroForm b.atlas) (s : ℝ), V.1.1.bundle.IsBundleIso V'.1.1.bundle τ ∧
        V.1.1.spin.IsCompatible V'.1.1.spin (univ \ (X.link ∪ X.curve)) τ ∧
          ∀ t, Carries τ (V.1.2 (t + s)) (V'.1.2 t)) →
      (⟨y, Quot.mk _ V⟩ : Z) = ⟨y', Quot.mk _ V'⟩ := by
    rintro y y' V V' rfl h
    exact Sigma.ext rfl (heq_of_eq (Quot.sound h))
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro o o' e
      have horbit : ∀ y (U : b.Trajectory x y) y' (U' : b.Trajectory x y'), U.1.1 = U'.1.1 →
          (⟨y, Quot.mk _ U⟩ : Z) = ⟨y', Quot.mk _ U'⟩ →
          range (fun c : ℝ => fun t => U'.1.2 (t + c)) =
            range fun c : ℝ => fun t => U.1.2 (t + c) := by
        intro y U y' U' hU eU
        obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 eU
        exact orbit_eq_of_unparametrised_eq a hU (eq_of_heq hq)
      exact Subtype.ext ((horb o).trans ((horbit _ (T o) _ (T o') rfl e).symm.trans (horb o').symm))
    · rintro ⟨y, u⟩
      induction u using Quot.ind with
      | _ U => ?_
      obtain ⟨U', q', σ', hc, hI, hU⟩ := hall p y U
      let o : O := ⟨_, q', σ', hI⟩
      refine ⟨o, ?_⟩
      rw [← hU]
      obtain ⟨B', hβ', hconn', horb', hflow', -, -⟩ := hI
      obtain ⟨⟨c, C⟩, hx, β, hy', hC, hCi, hcx, hcy⟩ := U'
      obtain rfl : c = p.connection := hc
      obtain ⟨s, hs⟩ : ∃ s : ℝ, (fun t => B o (t + s)) = C := by
        have : C ∈ range fun c : ℝ => fun t => B o (t + c) := by
          rw [← horb o]
          exact ⟨0, funext fun t => by simp⟩
        exact this
      have hends : β = (q o).connection.form :=
        (ends_unique_of_isFlowLine hx.1 hy'.1 p.point.1.isConnection (hy o).1 hC
          (hs ▸ isFlowLine_comp_add p.point.1.isConnection (hy o).1 (hflow o) s)).2
      have hy0 : y = Quot.mk _ (q o).point :=
        hcy.symm.trans (congrArg (Quot.mk _) (Subtype.ext
          (Eq.trans (by simp only [hends]) (hconn o).symm)))
      refine hsig (T o) _ hy0.symm ⟨fun _ _ => 1, s,
        BifoldConnection.isBundleIso_refl _, BifoldConnection.isCompatible_refl _, fun t => ?_⟩
      show Carries _ (B o (t + s)) (C t)
      rw [← hs]
      exact BifoldConnection.carries_refl _
  have hval : a.differential (SignedQuotient.point _ p) =
      ∑ o : O, σ o • SignedQuotient.point (SamePoint (a := a)) (q o) := by
    rw [TwistedFloerData.differential, countHom_point hrel, countValue]
    rw [finsum_eq_sum_of_support_subset _ (s := (Finset.univ : Finset O).map
      ⟨Subtype.val, Subtype.val_injective⟩) ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun o _ => ?_
      obtain ⟨hu, huniq⟩ := hsign p o.1 _ _ (hinc o)
      have hex : ∃! v, ∃ q' σ', IsIncidence p o.1 q' σ' ∧ IsUnit σ' ∧
          v = σ' • SignedQuotient.point (SamePoint (a := a)) q' :=
        ⟨_, ⟨q o, σ o, hinc o, hu, rfl⟩,
          fun v ⟨q', σ', h, _, hv⟩ => hv.trans (huniq q' σ' h)⟩
      simp only [Function.Embedding.coeFn_mk, dif_pos hex]
      obtain ⟨q', σ', h, _, hv⟩ := hex.choose_spec.1
      exact hv.trans (huniq q' σ' h)
    · intro o ho
      rw [Function.mem_support] at ho
      simp only [Finset.coe_map, Finset.coe_univ, image_univ, Function.Embedding.coeFn_mk,
        Subtype.range_coe_subtype, mem_ofPred_eq]
      by_contra hne
      exact ho (dif_neg fun hv => let ⟨_, ⟨q', σ', h, _⟩, _⟩ := hv; hne ⟨q', σ', h⟩)
  have hunit : ∀ o (v : b.Chain), σ o • v = v := fun o v => by
    obtain ⟨hu, -⟩ := hsign p o.1 _ _ (hinc o)
    rcases Int.isUnit_iff.1 hu with e | e
    · rw [e, one_zsmul]
    · rw [e, neg_one_zsmul]
      ext y
      exact CharTwo.neg_eq _
  let e : O ≃ Z := Equiv.ofBijective Φ hΦ
  have : Fintype Z := Fintype.ofEquiv O e
  have hsum : r (∑ o : O, σ o • SignedQuotient.point (SamePoint (a := a)) (q o)) =
      ∑ o : O, Finsupp.single (Quot.mk _ (q o).point : b.CriticalClass) (1 : ZMod 2) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun o _ => by
      rw [map_zsmul, hr]
      exact hunit o _
  rw [hval, hr]
  refine hsum.trans ?_
  show _ = b.differential (Finsupp.single x 1)
  rw [show b.differential (Finsupp.single x 1) =
      ∑ᶠ y, Finsupp.single y ((Nat.card (b.UnparametrisedTrajectory x y) : ℕ) : ZMod 2) by
    simp [InstantonWeb.FloerData.differential, Finsupp.linearCombination_single]]
  refine (e.sum_comp fun u : Z => Finsupp.single u.1 (1 : ZMod 2)).trans ?_
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (Sigma.fst : Z → _)) ?_,
    ← Finset.sum_fiberwise_of_maps_to (g := (Sigma.fst : Z → _))
      (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2],
      Finset.sum_const, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    congr 2
    rw [← Nat.card_congr (Equiv.sigmaSubtype y), Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro y hy'
    rw [Function.mem_support] at hy'
    by_contra hne
    have : IsEmpty (b.UnparametrisedTrajectory x y) :=
      ⟨fun u => hne (Finset.mem_image.2 ⟨⟨y, u⟩, Finset.mem_univ _, rfl⟩)⟩
    simp at hy'

end GaugeAnalysis

end
