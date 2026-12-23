/-
The differential of twisted singular instanton homology over an orbifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane
import Canon.Lemmas.FurtherProofs.Excision.ReadComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowSigns

/-!
# The differential of twisted singular instanton homology over an orbifold

The trajectories of data of twisted singular instanton homology are trajectories over the orbifold,
and these run over the slices.  So the differential is that of the tensor product of the complexes
of the slices.

## Main result

* `FarTopology.Excision.TwistedFloerData.IsReadBy.isCountedBy`: **the differential over the
  orbifold.**
-/

open scoped Manifold Quaternion Topology
open Filter Function Set InstantonWeb
open GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking GaugeAnalysis.TwistedOrientation
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FurtherProofs.InstantonKnot (corner lineSign pathForm sign_self)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

variable {N : SliceDatum (𝓡 3)}

/-- The signs of trajectories without a weight. -/
private theorem AreContinuedSigns.apply_velocityOperator {v : N.UnitForm} {σ : LabelSigns v}
    {ε₀ : ℝ} {ς} (h : AreContinuedSigns σ ε₀ ς) {B C : {B // N.term.IsCritical B}}
    {u : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : N.term.IsTrajectory B.1 C.1 u) {K R}
    (hR : N.IsVelocityOperator u K R) :
    ς 0 (.inl C) (.inl B) R = σ (.inl C) (.inl B) R := by
  have h1 (B : {B // N.term.IsCritical B}) : endTerm v 0 (.inl B) = N.term.limitTerm B.2.1 :=
    (congrArg (N.term.limitTerm B.2.1 - ·) (zero_smul ℝ _)).trans (sub_zero _)
  have h2 : corner R ∈ endLines v 0 (.inl C) (.inl B) :=
    hR.corner_eq ▸ (congrArg₂ (N.lines (-1)) (h1 C) (h1 B)).superset
      (operator_mem_lines finrank_euclideanSpace_fin hu)
  rw [h.isMultiple C B R h2 hR.isInvertible, one_mul]

/-- The signs of trajectories are one or minus one. -/
private theorem NormalSigns.isUnit_signs (D : N.NormalSigns) {B C : {B // N.term.IsCritical B}}
    {u : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : N.term.IsTrajectory B.1 C.1 u) {K R}
    (hR : N.IsVelocityOperator u K R) : IsUnit (D.signs (.inl C) (.inl B) R) := by
  have h1 : corner R ∈ N.lines (-1) (Label.term (v := D.unitForm) (.inl C))
      (Label.term (v := D.unitForm) (.inl B)) :=
    hR.corner_eq ▸ operator_mem_lines finrank_euclideanSpace_fin hu
  exact .of_mul_eq_one _ ((((D.areNormalSigns.isNormalLine (by norm_num)).orients (.inl C)
    (.inl B)).mul_eq_sign h1 h1 hR.isInvertible hR.isInvertible).trans (sign_self R))

end FurtherProofs.Orbifold.SliceDatum

namespace FarTopology.Excision.TwistedFloerData

variable {X X' : TwistedLink} {E : TorusExcision X X'} [Nonempty X.Y]
  {a : TwistedFloerData X (dualClasses E.tori)} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas univ X.curve} {S : SliceTerm (a.bundleSlice hA c).quaternions}
  {ι : Type} {D : BifoldSlice.Division a.field S (E.toriᶜ : Set X.Y) ι} {hS : IsTerm S}
  {B C : {B // S.IsCritical B}} {p q : a.OrientedPoint} {s s' τ : ℤ}

/-- The signs of framed critical points are one or minus one. -/
private theorem IsFramed.isUnit (h : IsFramed D hS p B s) : IsUnit s :=
  have ⟨_, hr, h1⟩ := exists_isUnit_isFramed D h.1
  h1.unique h ▸ hr

/-- Trajectories between critical connections over the orbifold. -/
private theorem isTrajectory_read {b : ℝ → FrameOneForm a.atlas}
    (hb : IsFlowLine a.metric a.perturbation c.spin (ofCritical (a := a.webData) hS B).1.form
      (ofCritical (a := a.webData) hS C).1.form b) :
    S.IsTrajectory B.1 C.1 fun t => BifoldSlice.read (N := a.bundleSlice hA c) (b t) := by
  have h1 := BifoldSlice.isTrajectory_read (N := a.bundleSlice hA c) hS
    (ofCritical (a := a.webData) hS B).1.isConnection
    (ofCritical (a := a.webData) hS C).1.isConnection hb
  have h2 (B : {B // S.IsCritical B}) : BifoldSlice.read (N := a.bundleSlice hA c)
      (ofCritical (a := a.webData) hS B).1.form = B.1 := BifoldSlice.read_form_add_ofForm B.2.1
  rwa [h2, h2] at h1

/-- **The signs of trajectories** over the orbifold. -/
private theorem isTrajectorySign_iff (hr : S.IsRegular) (hp : IsFramed D hS p B s)
    (hq : IsFramed D hS q C s') {b : ℝ → FrameOneForm a.atlas}
    (hb : IsFlowLine a.metric a.perturbation c.spin (ofCritical (a := a.webData) hS B).1.form
      (ofCritical (a := a.webData) hS C).1.form b)
    {u : ℝ → (a.bundleSlice hA c).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hu : u = fun t => BifoldSlice.read (N := a.bundleSlice hA c) (b t)) {K R}
    (hR : ((a.bundleSlice hA c).datum S).IsVelocityOperator u K R) :
    IsTrajectorySign p q b τ ↔ τ = s * s' * D.signs.signs (.inl C) (.inl B) R := by
  subst hu
  have hBc := (ofCritical (a := a.webData) hS B).1.isConnection
  have hCc := (ofCritical (a := a.webData) hS C).1.isConnection
  obtain ⟨w, hw, hw'⟩ := BifoldSlice.exists_velocity (N := a.bundleSlice hA c) a.field hS hBc hCc hb
  have ht := isTrajectory_read hb
  have h1 : IsTrajectorySign p q b τ ↔ (BifoldSlice.slowOperators a.field hS).IsTrajectorySign
      (fun t => BifoldSlice.read (N := a.bundleSlice hA c) (b t)) w p.framing q.framing τ := by
    rw [hw]
    refine .trans ?_ <|
      (BifoldSlice.isTrajectorySign_iff (N := a.bundleSlice hA c) a.field hS hb.1).symm
    obtain ⟨x, f, hf⟩ := p
    obtain rfl : x = _ := hp.1
    rfl
  rw [h1, SlowOperators.isTrajectorySign_iff (Ultrafilter.of_le (𝓝[>] (0 : ℝ)))
    D.areContinuedSigns.pos D.areEndSigns hr ht
    (D.unitForm_eq ▸ D.areContinuedSigns.orientsMoving C B) hR hw'
    (OrientedPoint.isFraming_endOperator hp.1) (OrientedPoint.isFraming_endOperator hq.1) hp.2 hq.2,
    D.areContinuedSigns.apply_velocityOperator ht hR]

/-- **Trajectories** of the complex as trajectories over the orbifold. -/
private theorem exists_isIsolated (hr : S.IsRegular) (hp : IsFramed D hS p B s)
    {O : Set (ℝ → FrameOneForm a.atlas)} (h : IsIncidence p O q τ) : ∃ C s' u,
      IsFramed D hS q C s' ∧ ((a.bundleSlice hA c).datum S).IsIsolated B C u ∧
        O = range (fun r t => c.form + ofForm a.metric hA c.bundle (u (t + r))) ∧
        ∀ K R, ((a.bundleSlice hA c).datum S).IsVelocityOperator u K R →
          τ = s * s' * D.signs.signs (.inl C) (.inl B) R := by
  obtain ⟨x, f, hx⟩ := p
  obtain rfl : x = _ := hp.1
  obtain ⟨b, hβ, hq, rfl, hf, hi, hτ⟩ := h
  have h0 {B : FrameOneForm a.atlas} (hB : c.bundle.IsConnection B) :=
    BifoldSlice.form_add_ofForm_read (N := a.bundleSlice hA c) hB
  obtain ⟨C, hC, -⟩ := exists_eq_ofCritical hS hβ hq
  obtain ⟨s', -, hs'⟩ := exists_isUnit_isFramed D hC
  replace hf : IsFlowLine a.metric a.perturbation c.spin (ofCritical (a := a.webData) hS B).1.form
    (ofCritical (a := a.webData) hS C).1.form b := hC ▸ hf
  have ht := isTrajectory_read hf
  refine ⟨C, s', fun t => BifoldSlice.read (N := a.bundleSlice hA c) (b t), hs', ⟨ht, ?_⟩, ?_,
    fun K R hR => (isTrajectorySign_iff hr hp hs' hf rfl hR).1 hτ⟩
  · have h2 := hasIndex_of_isTrajectory (N := a.bundleSlice hA c) hS hr ht
    simp only [h0 (hf.1 _)] at h2
    exact GaugeAnalysis.hasIndex_unique_of_isConnection _ _ _ hf.1 h2 hi
  · exact congrArg range (funext fun r => funext fun t => (h0 (hf.1 (t + r))).symm)

omit [Nonempty X.Y] in
/-- Two connections on one marked bundle. -/
private theorem exists_eq_mk {x y : MarkedConnection a.atlas univ X.curve}
    {F F' : FrameOneForm a.atlas} {hF hF'} (hx : x = ⟨c.bundle, F, hF, c.spin, c.isMarking⟩)
    (hy : y = ⟨c.bundle, F', hF', c.spin, c.isMarking⟩) :
    ∃ h : x.bundle.IsConnection y.form, y = ⟨x.bundle, y.form, h, x.spin, x.isMarking⟩ := by
  subst hx hy
  exact ⟨hF', rfl⟩

private theorem ofCritical_val (hS : IsTerm S) (B : {B // S.IsCritical B}) :
    (ofCritical (a := a.webData) hS B).1 = ⟨c.bundle, c.form + ofForm a.metric hA c.bundle B.1,
      (ofCritical (a := a.webData) hS B).1.isConnection, c.spin, c.isMarking⟩ :=
  rfl

/-- **Trajectories over the orbifold** are trajectories of the complex. -/
private theorem exists_isIncidence (hr : S.IsRegular) (hp : IsFramed D hS p B s)
    {u : ℝ → (a.bundleSlice hA c).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hu : ((a.bundleSlice hA c).datum S).IsIsolated B C u) {K R}
    (hR : ((a.bundleSlice hA c).datum S).IsVelocityOperator u K R) : ∃ q τ, IsUnit τ ∧
      IsIncidence p (range fun r t => c.form + ofForm a.metric hA c.bundle (u (t + r))) q τ := by
  obtain ⟨q, s', hq⟩ := exists_isFramed D hS C
  obtain ⟨hu, hi⟩ := hu
  have hf : IsFlowLine a.metric a.perturbation c.spin (ofCritical (a := a.webData) hS B).1.form
      (ofCritical (a := a.webData) hS C).1.form
      fun t => c.form + ofForm a.metric hA c.bundle (u t) :=
    isFlowLine_of_isTrajectory (a.bundleSlice hA c).metric (a.bundleSlice hA c).isOriented
      (a.bundleSlice hA c).convex_domain (a.bundleSlice hA c).isConnection hS hu
  have h1 := hasIndex_of_isTrajectory (N := a.bundleSlice hA c) hS hr hu
  rw [hi] at h1
  have h2 : (fun t => BifoldSlice.read (N := a.bundleSlice hA c)
      (c.form + ofForm a.metric hA c.bundle (u t))) = u :=
    funext fun t => BifoldSlice.read_form_add_ofForm (hu.isFlowLine.isConnectionPath.isConnection t)
  have h3 := (isTrajectorySign_iff hr hp hq hf h2.symm hR).2 rfl
  refine ⟨q, _, (hp.isUnit.mul hq.isUnit).mul (D.signs.isUnit_signs hu hR), ?_⟩
  obtain ⟨x, f, hx⟩ := p
  obtain rfl : x = _ := hp.1
  obtain ⟨y, g, hy⟩ := q
  obtain rfl : y = _ := hq.1
  obtain ⟨h4, h5⟩ := exists_eq_mk (ofCritical_val hS B) (ofCritical_val hS C)
  exact ⟨_, h4, h5, rfl, hf, h1, h3⟩

variable [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
  {cls : a.OrientedPoint → ∀ i, (D.symmetry i).Orbit} {σ : a.OrientedPoint → ℤ}

/-- The orbits and the signs do not change when framed critical points are carried. -/
private theorem IsReadBy.eq_of_isCarried (h : IsReadBy D r cls σ) {τ : FrameZeroForm a.atlas}
    (hq : p.IsCarried q τ) (hs : IsFramed D hS q B s) : cls p = cls q ∧ σ p = σ q := by
  have h1 : q.IsCarried q fun _ _ => 1 :=
    ⟨isTwistedIso_one q.connection, (transport_conjugateBy_one q.framing).symm⟩
  obtain ⟨h2, h3⟩ := (h.isSignedBy.iff isUnit_one).1 <|
    (samePoint_iff_of_isCarried isTwistedIso_tori_div hq h1).2
      (hs.samePoint_iff hs |>.2 ⟨rfl, (Int.isUnit_mul_self hs.isUnit).symm⟩)
  refine ⟨h2, ?_⟩
  rw [← mul_one (σ p), ← Int.isUnit_mul_self (h.isSignedBy.isUnit q), ← mul_assoc, ← h3, one_mul]

private theorem mul_signs (x y : ℤˣ) (s s' d : ℤ) :
    s * s' * d = x * s * (x * y * d) * (y * s') := by
  linear_combination (-(s * s' * d * (y * y : ℤ))) * Int.units_coe_mul_self x -
    s * s' * d * Int.units_coe_mul_self y

omit [Nonempty X.Y] in
/-- Isomorphisms carry connections back. -/
private theorem carriedForm_star {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} {P Q : BifoldBundle A}
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) {α : FrameOneForm A} (hα : P.IsConnection α) :
    carriedForm (fun i x => star (τ i x)) (carriedForm τ α) = α :=
  (eq_carriedForm_of_carries (isBundleIso_star hτ).2.1 hα.2.1
    (carries_symm hτ.1 hτ.2.1 (carries_carriedForm hτ))).symm

open Classical in
/-- **The differential** of twisted singular instanton homology is that of the tensor product of the
complexes of the slices. -/
theorem IsReadBy.isCountedBy (h : IsReadBy D r cls σ) (hr : Injective r) : ∃ target ε,
    IsCountedBy cls σ cls σ IsIncidence target ε fun s t => -lineSign *
      OrbitEntries.differentialRight (S := D.symmetry) (S' := D.symmetry) r
        (fun s t => if s = t then 1 else 0) s t := by
  rcases isEmpty_or_nonempty a.OrientedPoint with h0 | h0
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, fun {p} => isEmptyElim p, isEmptyElim⟩
  obtain ⟨hS, e, he, hcls⟩ := h.exists_arePartSigns h0
  have hr' := D.isRegular
  choose p τ B hp h1 using exists_isCarried_ofCritical (c := c) hS
  choose s hs h2 using fun q => exists_isUnit_isFramed D (h1 q)
  choose ε target hfin hiso hsum using fun B => he.exists_finsum_eq hr B
  -- paths of connections as paths over the orbifold
  let Φ (q : a.OrientedPoint) (b : ℝ → FrameOneForm a.atlas) (t : ℝ) :=
    BifoldSlice.read (N := a.bundleSlice hA c) (carriedForm (τ q) (b t))
  let Ψ (q : a.OrientedPoint) (u : ℝ → (a.bundleSlice hA c).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (t : ℝ) := carriedForm (fun i x => star (τ q i x)) (c.form + ofForm a.metric hA c.bundle (u t))
  have hτ (q : a.OrientedPoint) : q.connection.bundle.IsBundleIso c.bundle (τ q) :=
    (congrArg (fun x : a.CriticalPoint => q.connection.bundle.IsBundleIso x.1.bundle (τ q))
      (h1 q)).mp (hp q).isTwistedIso.1
  have hΨ {q : a.OrientedPoint} {b} (hb : ∀ t, q.connection.bundle.IsConnection (b t)) :
      Ψ q (Φ q b) = b := funext fun t => by
    have h3 := BifoldSlice.form_add_ofForm_read (N := a.bundleSlice hA c)
      (isConnection_carriedForm (hτ q) (hb t))
    exact (congrArg (carriedForm _) h3).trans (carriedForm_star (hτ q) (hb t))
  have hΦ {q : a.OrientedPoint} {u}
      (hu : ∀ t, (a.bundleSlice hA c).quaternions.IsConnection (u t)) : Φ q (Ψ q u) = u :=
      funext fun t => by
    have h3 := carriedForm_star (isBundleIso_star (hτ q)) (isConnection_add_ofForm
      (a.bundleSlice hA c).metric (a.bundleSlice hA c).isOriented (a.bundleSlice hA c).convex_domain
        (a.bundleSlice hA c).isConnection (hu t))
    simp only [star_star] at h3
    exact (congrArg BifoldSlice.read h3).trans (BifoldSlice.read_form_add_ofForm (hu t))
  have key {q O q' δ} (hO : IsIncidence q O q' δ) : ∃ C s',
      ∃ u : ℝ → (a.bundleSlice hA c).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      ((a.bundleSlice hA c).datum S).IsIsolated (B q) C u ∧
        Φ q '' O = range (fun r t => u (t + r)) ∧ Ψ q '' (Φ q '' O) = O ∧ cls q' = D.orbit C ∧
          σ q' = e ⟦C⟧ * s' ∧ ∀ K R, ((a.bundleSlice hA c).datum S).IsVelocityOperator u K R →
            δ = s q * s' * D.signs.signs (.inl C) (.inl (B q)) R := by
    have hO' : ∀ b ∈ O, ∀ t, q.connection.bundle.IsConnection (b t) := by
      obtain ⟨b, -, -, rfl, hb, -⟩ := hO
      rintro _ ⟨r, rfl⟩ t
      exact hb.1 (t + r)
    obtain ⟨q'', hq'', h3⟩ := hO.exists_isCarried (hp q)
    obtain ⟨C, s', u, hC, hu, h4, h5⟩ := exists_isIsolated hr' (h2 q) h3
    have h6 := h.eq_of_isCarried hq'' hC
    obtain ⟨h7, h8⟩ := hcls _ _ _ hC
    have h9 (t : ℝ) : (a.bundleSlice hA c).quaternions.IsConnection (u t) :=
      hu.1.isFlowLine.isConnectionPath.isConnection t
    refine ⟨C, s', u, hu, ?_, ?_, h6.1.trans h7, h6.2.trans h8, h5⟩
    · have h10 := congrArg (image fun (b : ℝ → FrameOneForm a.atlas) t =>
        BifoldSlice.read (N := a.bundleSlice hA c) (b t)) h4
      rw [image_image, ← range_comp] at h10
      exact h10.trans (congrArg range (funext fun r => funext fun t =>
        BifoldSlice.read_form_add_ofForm (h9 (t + r))))
    · rw [image_image]
      exact (image_congr fun b hb => hΨ (hO' b hb)).trans (image_id' O)
  have hinj (q : a.OrientedPoint) :
      InjOn (image (Φ q)) {O | ∃ q' δ, IsUnit δ ∧ IsIncidence q O q' δ} := by
    rintro O ⟨q', δ, -, hO⟩ O' ⟨q'', δ', -, hO'⟩ h3
    obtain ⟨-, -, -, -, -, h4, -⟩ := key hO
    obtain ⟨-, -, -, -, -, h5, -⟩ := key hO'
    exact h4.symm.trans ((congrArg (image (Ψ q)) h3).trans h5)
  have key' {q C} {u : ℝ → (a.bundleSlice hA c).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (hu : ((a.bundleSlice hA c).datum S).IsIsolated (B q) C u) :
      (∃ q' δ, IsUnit δ ∧ IsIncidence q (Ψ q '' range fun r t => u (t + r)) q' δ) ∧
        Φ q '' (Ψ q '' range fun r t => u (t + r)) = range fun r t => u (t + r) := by
    obtain ⟨⟨K, R, hR⟩, -⟩ := hiso (B q) C u hu
    obtain ⟨q₁, δ, hδ, h3⟩ := exists_isIncidence hr' (h2 q) hu hR
    obtain ⟨q', -, h4⟩ := h3.exists_isCarried ((hp q).symm isTwistedIso_tori_div)
    refine ⟨⟨q', δ, hδ, ?_⟩, ?_⟩
    · rw [← range_comp] at h4 ⊢
      exact h4
    · rw [image_image]
      refine (image_congr ?_).trans (image_id' _)
      rintro _ ⟨r, rfl⟩
      exact hΦ fun t => hu.1.isFlowLine.isConnectionPath.isConnection (t + r)
  refine ⟨fun q O => target (B q) (Φ q '' O), fun q O => ε (B q) (Φ q '' O), fun q => ?_,
    fun {q O q' δ} hO hδ => ?_, fun q t => ?_⟩
  · refine Finite.of_injOn (f := image (Φ q)) ?_ (hinj q) (hfin (B q))
    rintro O ⟨q', δ, -, hO⟩
    obtain ⟨C, s', u, hu, h3, -⟩ := key hO
    exact ⟨C, u, hu, h3⟩
  · obtain ⟨C, s', u, hu, h3, -, h4, h5, h6⟩ := key hO
    obtain ⟨⟨K, R, hR⟩, h7, h8⟩ := hiso (B q) C u hu
    refine ⟨h4.trans (h7.symm.trans (congrArg (target (B q)) h3.symm)), ?_⟩
    have h9 : σ q = e ⟦B q⟧ * s q := (h.eq_of_isCarried (hp q) (h2 q)).2.trans (hcls _ _ _ (h2 q)).2
    exact (h6 K R hR).trans ((mul_signs (e ⟦B q⟧) (e ⟦C⟧) _ _ _).trans (congrArg₂ (· * ·)
      (congrArg₂ (· * ·) h9.symm ((congrArg (ε (B q)) h3).trans (h8 K R hR)).symm) h5.symm))
  · have h3 : cls q = D.orbit (B q) :=
      (h.eq_of_isCarried (hp q) (h2 q)).1.trans (hcls _ _ _ (h2 q)).1
    rw [h3]
    refine (hsum (B q) t).trans
      (finsum_mem_eq_of_bijOn (image (Φ q)) ⟨?_, ?_, ?_⟩ fun _ _ => rfl).symm
    · rintro O ⟨⟨q', δ, -, hO⟩, ht⟩
      obtain ⟨C, s', u, hu, h4, -⟩ := key hO
      exact ⟨⟨C, u, hu, h4⟩, ht⟩
    · exact (hinj q).mono fun O hO => hO.1
    · rintro _ ⟨⟨C, u, hu, rfl⟩, ht⟩
      obtain ⟨h4, h5⟩ := key' hu
      exact ⟨_, ⟨h4, (congrArg (target (B q)) h5).trans ht⟩, h5⟩

end FarTopology.Excision.TwistedFloerData
