/-
Critical points of class `L²_k` of the perturbed Chern-Simons functional over a closed bifold.
-/
import Canon.Lemmas.InstantonFloer.Webs.GaugedIsomorphisms
import Canon.Lemmas.FurtherProofs.Excision.SmoothGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SobolevCritical

/-!
# Critical points in a Sobolev space of connections

The critical points of the perturbed Chern-Simons functional on the marked connections of class
`L²_k` over a closed bifold, for a `k ≥ 3`, are the smooth ones, up to isomorphisms.

## Main results

* `InstantonWeb.SobolevConnection.isIso_of_contDiffOn`: isomorphisms of class `C¹`.
* `InstantonWeb.exists_equiv_sobolevCriticalSet`: **the critical points.**
* `InstantonWeb.FloerData.exists_equiv_sobolevCriticalSet`: the generators of the Floer complex.
-/

open scoped ContDiff Quaternion
open GaugeAnalysis GaugeAnalysis.BifoldConnection
open FarTopology.Excision
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (conjTurn eq_of_lifts liftsRotation_conjTurn)
open FurtherProofs.InstantonKnot.Official (contDiff_conjTurn isRotation_of_lifts)
open FurtherProofs.Orbifold.Official (exists_isGaugeTransformation_mem_criticalForms
  tendsto_vectorField_of_mem_criticalForms)

noncomputable section

namespace InstantonWeb

section Isomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {k : ℕ}

/-- **Isomorphisms of class `C¹`** between connections of class `L²_k` are of class `L²_{k+1}`. -/
theorem SobolevConnection.isIso_of_contDiffOn (hk : 3 ≤ k) {c c' : SobolevConnection A U w k}
    {τ : FrameZeroForm A} (hτ : ∀ i, ContDiffOn ℝ 1 (τ i) (A.domain i))
    (hr : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    (ht : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      c'.bundle.transition i j x y * τ i x = τ j y * c.bundle.transition i j x y)
    (h : Carries τ c.form c'.form) (hc : c.spin.IsCompatible c'.spin (U \ (S ∪ w)) τ) :
    c.IsIso c' τ where
  contDiffOn := hτ
  exists_isLocalLimit i :=
    have ⟨_, hβ⟩ := c.exists_isConnectionLimit
    have ⟨_, hβ'⟩ := c'.exists_isConnectionLimit
    exists_isLocalLimit_fderiv hk (A.isOpen_domain i) (hτ i)
      (fun x hx => norm_le_one_of_isRotation (hr i x hx)) (hβ.isLocalLimit i) (hβ'.isLocalLimit i)
        (h i)
  isRotation hx := hr _ _ hx
  transition_mul hx hy e := ht _ _ _ _ hx hy e
  carries := h
  isCompatible := hc

/-- Isomorphisms of class `L²_{k+1}` between smooth connections are smooth. -/
theorem MarkedConnection.isIso_of_toSobolev {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}
    (h : (c.toSobolev k).IsIso (c'.toSobolev k) τ) : c.IsIso c' τ :=
  ⟨⟨fun i => contDiffOn_of_pderiv_eq (A.isOpen_domain i) (h.contDiffOn i).differentiableOn_one
    (c.isConnection.1 i) (c'.isConnection.1 i) (h.carries i), fun _ _ hx => h.isRotation hx,
      fun _ _ _ _ hx hy e => h.transition_mul hx hy e⟩, h.carries, h.isCompatible⟩

/-- Smooth isomorphisms are of class `L²_{k+1}`. -/
theorem MarkedConnection.IsIso.toSobolev (hk : 3 ≤ k) {c c' : MarkedConnection A U w}
    {τ : FrameZeroForm A} (h : c.IsIso c' τ) : (c.toSobolev k).IsIso (c'.toSobolev k) τ :=
  SobolevConnection.isIso_of_contDiffOn hk (fun i => (h.1.1 i).of_le (by simp)) h.1.2.1 h.1.2.2
    h.2.1 h.2.2

/-- Isomorphisms after gauge transformations. -/
private theorem SobolevConnection.IsIso.gauge (hk : 3 ≤ k) {c c' : SobolevConnection A U w k}
    {τ : FrameZeroForm A} (h : c.IsIso c' τ) {q q' : A.Index → Coord 3 → ℍ[ℝ]}
    (hq : IsGaugeTransformation c.bundle q) (hq' : IsGaugeTransformation c'.bundle q')
    {B B' : FrameOneForm A} (hB : ∃ β, c.bundle.IsConnectionLimit k β B)
    (hB' : ∃ β, c'.bundle.IsConnectionLimit k β B')
    (h1 : Carries (fun i x => conjTurn (q i x)) c.form B)
    (h2 : Carries (fun i x => conjTurn (q' i x)) c'.form B') :
    ({ c with form := B, exists_isConnectionLimit := hB } : SobolevConnection A U w k).IsIso
      { c' with form := B', exists_isConnectionLimit := hB' }
        fun i x => conjTurn (q' i x) * τ i x * star (conjTurn (q i x)) := by
  have hs {P : BifoldBundle A} {q : A.Index → Coord 3 → ℍ[ℝ]} (hq : IsGaugeTransformation P q)
      (i : A.Index) : ContDiffOn ℝ 1 (fun x => conjTurn (q i x)) (A.domain i) :=
    (contDiff_conjTurn.of_le (by simp)).comp_contDiffOn (hq.contDiffOn i)
  have hr {P : BifoldBundle A} {q : A.Index → Coord 3 → ℍ[ℝ]} (hq : IsGaugeTransformation P q)
      (i : A.Index) (x : Coord 3) (hx : x ∈ A.domain i) : IsRotation (conjTurn (q i x)) :=
    isRotation_of_lifts (liftsRotation_conjTurn (hq.norm_eq hx))
  refine isIso_of_contDiffOn hk (fun i => ?_) (fun i x hx => ?_) (fun i j x y hx hy e => ?_)
    (carries_conj h.contDiffOn (hs hq) (hs hq') (hr hq) h.carries h1 h2)
      (hq.isCompatible hq' h.isCompatible)
  · exact ((hs hq' i).mul (h.contDiffOn i)).mul
      ((contDiff_star.of_le (by simp)).comp_contDiffOn (hs hq i))
  · exact isRotation_mul (isRotation_mul (hr hq' i x hx) (h.isRotation hx))
      (isRotation_star (hr hq i x hx))
  · have h3 := hq.transition_mul hx hy e
    have h4 : c.bundle.transition i j x y * star (conjTurn (q i x)) =
        star (conjTurn (q j y)) * c.bundle.transition i j x y := by
      rw [← one_mul (c.bundle.transition i j x y * _), ← (hr hq j y hy.1).1, mul_assoc,
        ← mul_assoc (conjTurn (q j y)), ← h3, mul_assoc (c.bundle.transition i j x y),
          mul_star_of_isRotation (hr hq i x hx.1), mul_one]
    show c'.bundle.transition i j x y * _ = _ * c.bundle.transition i j x y
    rw [← mul_assoc, ← mul_assoc, hq'.transition_mul hx hy e, mul_assoc (conjTurn (q' j y)),
      h.transition_mul hx hy e, mul_assoc, mul_assoc (τ j y), h4]
    simp only [mul_assoc]

end Isomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {S U w : Set M} {A : BifoldAtlas 3 I M S} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (π : Perturbation A U w) {k : ℕ}
  (hk : 3 ≤ k)
include ho hA hk

/-- **The critical points of class `L²_k` are the smooth ones**: for `k ≥ 3` each critical point of
the perturbed Chern-Simons functional on the marked connections of class `L²_k` over a closed bifold
is isomorphic to a smooth one, and smooth ones which are isomorphic by an isomorphism of class
`L²_{k+1}` are so by a smooth one. -/
theorem exists_equiv_sobolevCriticalSet : ∃ e : criticalSet g π ≃ sobolevCriticalSet g π k,
    ∀ c, ∃ h, e (Quot.mk _ c) = Quot.mk _ ⟨c.1.toSobolev k, h⟩ := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hs (c : {c : MarkedConnection A U w // c.form ∈ criticalForms g π c.spin}) :
      (c.1.toSobolev k).IsCritical g π := fun _ hβ i _ hC hCi =>
    tendsto_vectorField_of_mem_criticalForms g ho hA π c.1.spin hk hβ c.2 i hC hCi
  have h1 (c : {c : SobolevConnection A U w k // c.IsCritical g π}) :=
    have ⟨β, hβ⟩ := c.1.exists_isConnectionLimit
    exists_isGaugeTransformation_mem_criticalForms g ho hA π c.1.spin hk hβ (c.2 β hβ)
  choose C hC q hq hqC using h1
  let G (c : {c : SobolevConnection A U w k // c.IsCritical g π}) :
      {c : MarkedConnection A U w // c.form ∈ criticalForms g π c.spin} :=
    ⟨⟨c.1.bundle, C c, (hC c).1, c.1.spin, c.1.isMarking⟩, hC c⟩
  have hG (c : {c : SobolevConnection A U w k // c.IsCritical g π}) :
      ∃ τ, c.1.IsIso ((G c).1.toSobolev k) τ := by
    have h1 : c.1.IsIso c.1 fun _ _ => 1 := SobolevConnection.isIso_of_contDiffOn hk
      (fun _ => contDiffOn_const) (fun _ _ _ => FlatModel.isRotation_one)
        (fun _ _ _ _ _ _ _ => (mul_one _).trans (one_mul _).symm) (carries_refl _)
          (isCompatible_refl _)
    refine ⟨_, h1.gauge hk (isGaugeTransformation_one _) (hq c) c.1.exists_isConnectionLimit
      ((G c).1.toSobolev k).exists_isConnectionLimit ?_ (hqC c)⟩
    simp only [eq_of_lifts (liftsRotation_conjTurn norm_one) FlatModel.liftsRotation_one]
    exact carries_refl _
  refine ⟨⟨Quot.map (fun c => ⟨c.1.toSobolev k, hs c⟩) fun c c' ⟨τ, h⟩ => ⟨τ, h.toSobolev hk⟩,
    Quot.map G fun c c' ⟨τ, h⟩ => ⟨_, MarkedConnection.isIso_of_toSobolev (k := k)
      (h.gauge hk (hq c) (hq c') _ _ (hqC c) (hqC c'))⟩, ?_, ?_⟩, fun c => ⟨hs c, rfl⟩⟩
  · rintro ⟨c⟩
    obtain ⟨τ, h⟩ := hG ⟨_, hs c⟩
    exact (Quot.sound ⟨τ, MarkedConnection.isIso_of_toSobolev h⟩).symm
  · rintro ⟨c⟩
    exact (Quot.sound (hG c)).symm

omit ho hA in
/-- **The generators of the Floer complex** are the critical points of class `L²_k`. -/
theorem FloerData.exists_equiv_sobolevCriticalSet (a : FloerData I S U w) :
    ∃ e : a.CriticalClass ≃ sobolevCriticalSet a.metric a.perturbation k,
      ∀ c : a.CriticalPoint, ∃ h, e (Quot.mk _ c) = Quot.mk _ ⟨c.1.toSobolev k, h⟩ :=
  InstantonWeb.exists_equiv_sobolevCriticalSet a.metric a.isOriented a.convex_domain a.perturbation
    hk

end InstantonWeb
