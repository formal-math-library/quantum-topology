/-
Regular solutions over an orbifold with ends if the equation changes a little.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SmallestDimension
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegularMember
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearbyClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldLabels
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OtherCoordinates
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SameLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Solutions of regular data persist

If the equations of a family are regular for one parameter, their solutions of dimension zero
correspond to those for near parameters: these have the same limits, and they are carried to each
other by automorphisms of the bundle as before.

## Main result

* `FurtherProofs.Orbifold.Family.IsRegularBelow.eventually_corresponds`
-/

open scoped Quaternion Topology
open Set Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {Λ : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {ν : ℕ} {l₀ : Λ}

omit [T2Space M] in
/-- Gauge transformations keep the distances of connections. -/
private theorem sectionDist_gaugeTransform {A B : M → FormSpace} {g : M → ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hg : g ∈ F.gaugeGroup) :
    T.sectionDist (F.gaugeTransform g A) (F.gaugeTransform g B) = T.sectionDist A B := by
  rw [MetricFrame.sectionDist_eq ((hA.gaugeTransform hg).1.stronglyMeasurable.sub
      (hB.gaugeTransform hg).1.stronglyMeasurable).aestronglyMeasurable,
    MetricFrame.sectionDist_eq
      (hA.1.stronglyMeasurable.sub hB.1.stronglyMeasurable).aestronglyMeasurable]
  have h (p : ENNReal) : eLpNorm (fun x => F.gaugeTransform g A x - F.gaugeTransform g B x) p
      T.volume = eLpNorm (fun x => A x - B x) p T.volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => norm_gaugeTransform_sub_gaugeTransform (hg.2 x) A B)
  rw [h, h]

section Nearby

variable {P : Family F (Unit × Λ)}

variable (P W) in
/-- The regular solutions for the parameter `l` with the limits `x`. -/
private def Family.regular (l : Λ) (x : ∀ k, (N k).CriticalClass) : Set (M → FormSpace) :=
  {A | ((), A) ∈ ((P.member ((), l)).problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} ∧
    ((P.member ((), l)).problem fun _ _ => ()).IsRegular ((), A)}

variable (hL : P.HasInnerLimits W {((), l₀)} ν) (hν : finrank ℝ Λ < ν) (hP : P.IsCylindrical W)
  (hN : ∀ k, (N k).IsMorse)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hr : ∀ x, ((P.member ((), l₀)).problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 0)
include hL hν hP hN hW hr

/-- **Solutions for near parameters** with given limits. -/
private theorem exists_pos_regular (x : ∀ k, (N k).CriticalClass) : ∃ δ₀ > 0,
    (∀ l, edist l l₀ < δ₀ → ∀ A ∈ P.regular W l₀ x, ∀ B ∈ P.regular W l x, ∀ B' ∈ P.regular W l x,
      T.sectionDist B A < δ₀ → T.sectionDist B' A < δ₀ → F.IsGaugeEquivalent B B') ∧
    ∀ δ > 0, ∀ᶠ l in 𝓝 l₀,
      (∀ B ∈ P.regular W l x, ∃ A ∈ P.regular W l₀ x, T.sectionDist B A < δ) ∧
        ∀ A ∈ P.regular W l₀ x, ∃ B ∈ P.regular W l x, T.sectionDist B A < δ := by
  let Q := P.problem fun _ _ => ()
  let K : Set ((Unit × Λ) × (M → FormSpace)) :=
    {z | z ∈ W.ofDimension Q x (finrank ℝ Λ) ∧ z.1 ∈ univ}
  have hC : F.theory.IsCondition fun (_ : Unit × Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  have := W.isInvariant_ofDimension (P := P) x hC (finrank ℝ Λ) univ
  have hs := P.hasSlices hC hW (x := x) (fun k B _ _ hφ h0 =>
    (hN k).isRegular.eq_zero_of_covForm B.2 ⟨hφ, .of_compactSpace _, h0⟩) isOpen_univ (finrank ℝ Λ)
  have hG (z) (hz : z ∈ Q.solutions K) (z') (hz' : z' ∈ Q.solutions K) :=
    Family.isRegularAt_of_isGaugeEquivalent (P := P) hz.1.isField hz'.1.isField
  -- the dimensions for one parameter
  have hdim {l A d} (h : Q.IsSolution (((), l), A)) (hA : A ∈ W.withLimits x) :
      ((P.member ((), l)).problem fun _ _ => ()).HasDimension ((), A) d ↔
        Q.HasDimension (((), l), A) (d + finrank ℝ Λ) := by
    refine (hP.hasDimension_comp_iff hN (f := fun _ : Unit => ((), l)) contDiff_const (z := ((), A))
      ⟨h.isField, h.equation_eq_zero, rfl⟩ hA).trans ?_
    rw [finrank_prod, finrank_zero_of_subsingleton (M := Unit)]
    simp [Q]
  have h₀ : P.HasDimensionsFrom W {((), l₀)} (finrank ℝ Λ) := by
    refine Family.hasDimensionsFrom_of_single hN (hP.comp contDiff_const) fun x d z hz _ => ?_
    rw [finrank_prod, finrank_zero_of_subsingleton (M := Unit), zero_add, sub_self]
    by_contra hd
    exact hd ((hr x).nonneg ⟨hz.1, hz.2.1⟩ hz.2.2 (by omega))
  have h0 (z : Q.SolutionSpace K) (hz : z.parameter.2 = l₀) :
      Q.IsRegularAt (z.parameter, z.field) := by
    obtain ⟨⟨⟨⟨⟩, l⟩, A⟩, hA⟩ := z
    obtain rfl : l = l₀ := hz
    exact (hr x).isRegular (z := ((), A)) ⟨⟨hA.1.isField, hA.1.equation_eq_zero, rfl⟩, hA.2.1.1⟩
      ((hdim hA.1 hA.2.1.1).2 (by rw [zero_add]; exact hA.2.1.2)) le_rfl
  obtain ⟨δ₀, hδ₀, h1, h2⟩ := exists_pos_of_persists (G := F.boundedGaugeGroup)
    (π := fun y : Q.SolutionSpace K => y.parameter.2) (w₀ := l₀)
    (continuous_snd.comp Problem.SolutionSpace.continuous_parameter) (fun g y => rfl)
    (fun y hy => by
      obtain ⟨z, φ, g, -, h⟩ := hL.exists_tendsto_smul hP hN (by exact_mod_cast hν) h₀ (mem_univ _)
        (y := y) (tendsto_const_nhds.prodMk_nhds hy)
      exact ⟨z, φ, g, h⟩)
    (fun z hz => hs.persists (h0 z hz)) (p := fun y => Q.IsRegularAt (y.parameter, y.field))
    (fun g y => hG _ (g • y).2 _ y.2 rfl (F.theory.equivalence.symm
      (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨g, rfl⟩).2))
    fun z hz => hs.eventually_isRegularAt hG (h0 z hz)
  have hS {l A} (hA : A ∈ P.regular W l x) : (((), l), A) ∈ Q.solutions K := by
    have h3 : Q.IsSolution (((), l), A) := ⟨hA.1.1.isField, hA.1.1.equation_eq_zero, rfl⟩
    have h4 := (hdim h3 hA.1.2).1 hA.2.hasDimension
    exact ⟨h3, ⟨hA.1.2, by rwa [zero_add] at h4⟩, trivial⟩
  have hS' {l A} (hA : (((), l), A) ∈ Q.solutions K) (h : Q.IsRegularAt (((), l), A)) :
      A ∈ P.regular W l x := ⟨⟨⟨hA.1.isField, hA.1.equation_eq_zero, rfl⟩, hA.2.1.1⟩, h⟩
  refine ⟨δ₀, hδ₀, fun l hl A hA B hB B' hB' h h' => ?_, fun δ hδ => ?_⟩
  · obtain ⟨g, hg⟩ := h1 ⟨_, hS hA⟩ rfl ⟨_, hS hB⟩ ⟨_, hS hB'⟩ (max_lt (max_lt (by simpa) hl) h)
      (max_lt (max_lt (by simpa) hl) h') rfl
    exact (Problem.SolutionSpace.exists_smul_eq_iff.1 ⟨g, hg⟩).2
  · filter_upwards [h2 δ hδ] with l ⟨h3, h4⟩
    refine ⟨fun B hB => ?_, fun A hA => ?_⟩
    · obtain ⟨-, ⟨⟨⟨⟨⟩, l'⟩, A⟩, hA⟩, rfl, h⟩ := h3 ⟨_, hS hB⟩ rfl
      exact ⟨A, hS' hA (h0 ⟨_, hA⟩ rfl), (max_lt_iff.1 h).2⟩
    · obtain ⟨⟨⟨⟨⟨⟩, l'⟩, B⟩, hB⟩, rfl, h⟩ := h4 ⟨_, hS hA⟩ rfl
      exact ⟨B, hS' hB (h3 ⟨_, hB⟩ rfl).1, (max_lt_iff.1 h).2⟩

/-- **Solutions for near parameters** correspond to those for one parameter. -/
private theorem eventually_corresponds (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hPG : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G)) :
    ∀ᶠ l in 𝓝 l₀, ∃ r, (P.member ((), l₀)).Corresponds (P.member ((), l)) W G r := by
  classical
  have hN' (k : κ) := (hN k).isRegular
  have (k : κ) := (hN k).connectedSpace
  have (k : κ) := (N k).term.finite_criticalClass (hN' k)
  have := Fintype.ofFinite (∀ k, (N k).CriticalClass)
  have h𝒰 := innerAutomorphisms_le_symmetries (W := W) hG
  have heq : Equivalence (F.AreSymmetric (W.symmetries G)) := equivalence_areSymmetric
  -- one distance for all limits
  choose δ₀ hδ₀ h1 h2 using exists_pos_regular hL hν hP hN hW hr
  obtain ⟨δ, hδ, hδδ⟩ : ∃ δ > 0, ∀ x, δ + δ ≤ δ₀ x := ⟨Finset.univ.inf δ₀ / 2, ENNReal.half_pos
    ((Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun x _ => hδ₀ x).ne', fun x =>
      (ENNReal.add_halves _).trans_le (Finset.inf_le (Finset.mem_univ x))⟩
  obtain ⟨R, hR⟩ := hP.isAdapted.exists_forall_isSolutionAfter fun (_ : Unit × Λ) _ => ()
  have hs {l x A} (hA : A ∈ P.regular W l x) (k) : (W.toEnd k).IsSolutionAfter A R :=
    hR (((), l), A) hA.1.1.isField.1 hA.1.1.equation_eq_zero k
  filter_upwards [eventually_all.2 fun x => h2 x δ hδ,
    eventually_all.2 fun x => Metric.eball_mem_nhds l₀ (hδ₀ x)] with l h3 hl
  -- near solutions tend to each other after a gauge transformation
  have hg {l l' x A B} (hA : A ∈ P.regular W l x) (hB : B ∈ P.regular W l' x)
      (h : T.sectionDist B A < ⊤) : ∃ B' ∈ P.regular W l' x, F.IsAsymptotic W.time A B' ∧
        F.IsGaugeEquivalent B' B := by
    have hBf := hB.1.1.isField
    obtain ⟨g, hg⟩ := Ends.exists_isAsymptotic_of_isNear hN' hA.1.1.isField hA.1.2
      (fun k => ⟨R, hs hA k⟩) hBf (fun k => ⟨R, hs hB k⟩) (isNear_of_sectionDist_lt
        (A := ⟨B, hBf⟩) (B := ⟨A, hA.1.1.isField⟩) h)
    obtain ⟨A₀, R, hA₀, h1, hR⟩ := hB.1.2
    have h2 := areSymmetric_of_isGaugeEquivalent h𝒰 hBf (isField_gaugeTransform g hBf)
      ⟨_, g.1.2, rfl⟩
    obtain ⟨h3, h4⟩ := h2.isSolution (P := P.member ((), l')) (c := fun _ => ()) (fun _ => hPG _)
      hB.1.1
    exact ⟨_, ⟨⟨h3, A₀, R, hA₀, h1.of_isGaugeEquivalent ⟨_, g.1.2, rfl⟩, hR⟩, h4.2 hB.2⟩, hg,
      .symm ⟨_, g.1.2, rfl⟩⟩
  -- automorphisms carry solutions to solutions with the limits of near ones
  have hU {l l' x y A A' B} (h : F.AreSymmetric (W.symmetries G) A A') (hA : A ∈ P.regular W l x)
      (hB : B ∈ P.regular W l' y) (hAB : T.sectionDist A' B < ⊤) : A' ∈ P.regular W l y := by
    obtain ⟨h1, h2⟩ := h.isSolution (P := P.member ((), l)) (c := fun _ => ()) (fun _ => hPG _)
      hA.1.1
    obtain ⟨A₀, R, hA₀, h3, hR⟩ := hB.1.2
    exact ⟨⟨h1, A₀, R, hA₀, (InClass.of_isNear (isNear_of_sectionDist_lt (A := ⟨_, h1.isField⟩)
      (B := ⟨B, hB.1.1.isField⟩) hAB)).trans h3, hR⟩, h2.2 hA.2⟩
  -- automorphisms carry near solutions to near ones
  have key {x y A A' B B' U b} (hA : A ∈ P.regular W l₀ x) (hA' : A' ∈ P.regular W l x)
      (hAA : T.sectionDist A' A < δ) (hB : B ∈ P.regular W l₀ y) (hB' : B' ∈ P.regular W l y)
      (hBB : T.sectionDist B' B < δ) (hU' : U ∈ W.symmetries G) (h : F.IsTurn F U b) :
      F.IsGaugeEquivalent (h.carry A) B ↔ F.IsGaugeEquivalent (h.carry A') B' := by
    have hAf := h.isField_carry.2 hA.1.1.isField
    have hAf' := h.isField_carry.2 hA'.1.1.isField
    have h4 (g : F.boundedGaugeGroup) : T.sectionDist (F.gaugeTransform g.1.1 (h.carry A'))
        (F.gaugeTransform g.1.1 (h.carry A)) < δ := by
      rw [sectionDist_gaugeTransform hAf'.1 hAf.1 g.1.2, h.sectionDist_carry]
      exact hAA
    have h5 {C} (hC : F.theory.IsField (h.carry C)) (g : F.boundedGaugeGroup) :
        F.AreSymmetric (W.symmetries G) C (F.gaugeTransform g.1.1 (h.carry C)) :=
      heq.trans ⟨U, hU', b, h, rfl⟩ (areSymmetric_of_isGaugeEquivalent h𝒰 hC
        (isField_gaugeTransform g hC) ⟨_, g.1.2, rfl⟩)
    constructor
    · intro hAB
      obtain ⟨g, rfl⟩ := exists_boundedGaugeGroup hAf hB.1.1.isField hAB
      exact .trans ⟨_, g.1.2, rfl⟩ (h1 y l (hl y) _ hB _ (hU (h5 hAf' g) hA' hB (h4 g).lt_top) _ hB'
        ((h4 g).trans_le (le_self_add.trans (hδδ y))) (hBB.trans_le (le_self_add.trans (hδδ y))))
    · intro hAB
      obtain ⟨g, rfl⟩ := exists_boundedGaugeGroup hAf' hB'.1.1.isField hAB
      have h6 : T.sectionDist (F.gaugeTransform g.1.1 (h.carry A)) B < δ + δ :=
        (T.sectionDist_triangle _ (F.gaugeTransform g.1.1 (h.carry A')) _).trans_lt
          (ENNReal.add_lt_add ((T.sectionDist_comm _ _).trans_lt (h4 g)) hBB)
      exact .trans ⟨_, g.1.2, rfl⟩ (h1 y l₀ ((edist_self l₀).trans_lt (hδ₀ y)) _ hB _
        (hU (h5 hAf g) hA hB h6.lt_top) _ hB (h6.trans_le (hδδ y))
          ((T.sectionDist_self B).trans_lt (hδ₀ y)))
  let r (A A' : M → FormSpace) : Prop := F.IsAsymptotic W.time A A' ∧
    (∃ x, A ∈ W.withLimits x ∧ A' ∈ W.withLimits x) ∧ (F.theory.IsField A ∧ F.theory.IsField A') ∧
      ∃ x, ∃ B ∈ P.regular W l₀ x, ∃ B' ∈ P.regular W l x,
        F.IsGaugeEquivalent A B ∧ F.IsGaugeEquivalent A' B' ∧ T.sectionDist B' B < δ
  have h4 {A A' B B' U b} (hA : r A A') (hB : r B B') (hU' : U ∈ W.symmetries G)
      (h : F.IsTurn F U b) :
      F.IsGaugeEquivalent (h.carry A) B ↔ F.IsGaugeEquivalent (h.carry A') B' := by
    obtain ⟨-, -, -, x, A₁, hA₁, A₁', hA₁', hA, hA', hAA⟩ := hA
    obtain ⟨-, -, -, y, B₁, hB₁, B₁', hB₁', hB, hB', hBB⟩ := hB
    have h5 := key hA₁ hA₁' hAA hB₁ hB₁' hBB hU' h
    exact ⟨fun h6 => (h.isGaugeEquivalent_carry.2 hA').trans ((h5.1
      ((h.isGaugeEquivalent_carry.2 hA).symm.trans (h6.trans hB))).trans hB'.symm),
      fun h6 => (h.isGaugeEquivalent_carry.2 hA).trans ((h5.2
        ((h.isGaugeEquivalent_carry.2 hA').symm.trans (h6.trans hB'))).trans hB.symm)⟩
  refine ⟨r, ?_, ?_, ?_, fun h => h4 h h, ?_, ?_⟩
  · rintro A A' ⟨-, ⟨x, hA, hA'⟩, -⟩ y
    exact ⟨fun h => Ends.eq_of_mem_withLimits hA h ▸ hA', fun h =>
      Ends.eq_of_mem_withLimits hA' h ▸ hA⟩
  · exact fun h a => Ends.isAsymptotic_iff h.1
  · intro A A' B B' hA hB
    constructor
    · rintro ⟨U, hU', b, h, rfl⟩
      exact heq.trans ⟨U, hU', b, h, rfl⟩ (areSymmetric_of_isGaugeEquivalent h𝒰
        (h.isField_carry.2 hA.2.2.1.2) hB.2.2.1.2 ((h4 hA hB hU' h).1 (.refl _)))
    · rintro ⟨U, hU', b, h, rfl⟩
      exact heq.trans ⟨U, hU', b, h, rfl⟩ (areSymmetric_of_isGaugeEquivalent h𝒰
        (h.isField_carry.2 hA.2.2.1.1) hB.2.2.1.1 ((h4 hA hB hU' h).2 (.refl _)))
  · intro A x hA hr
    obtain ⟨B, hB, hd⟩ := (h3 x).2 A ⟨hA, hr⟩
    obtain ⟨A', h4, h5, h6⟩ := hg ⟨hA, hr⟩ hB hd.lt_top
    exact ⟨A', h4.1.1, h4.2, h5, ⟨x, hA.2, h4.1.2⟩, ⟨hA.1.isField, h4.1.1.isField⟩, x, A,
      ⟨hA, hr⟩, B, hB, .refl A, h6, hd⟩
  · intro A' x hA' hr
    obtain ⟨B, hB, hd⟩ := (h3 x).1 A' ⟨hA', hr⟩
    obtain ⟨A, h4, h5, h6⟩ := hg ⟨hA', hr⟩ hB ((T.sectionDist_comm _ _).trans_lt hd.lt_top)
    exact ⟨A, h4.1.1, h4.2, h5.symm, ⟨x, h4.1.2, hA'.2⟩, ⟨h4.1.1.isField, hA'.1.isField⟩, x, B,
      hB, A', ⟨hA', hr⟩, h6, .refl A', hd⟩

end Nearby

/-- **The solutions of regular data** correspond to those of near data. -/
theorem Family.IsRegularBelow.eventually_corresponds [SigmaCompactSpace M] {P : Family F Λ}
    {C : Set M} (hν : HasIndexStep ν I M) (hM : OrbifoldSpace.IsSharp I M)
    (hM' : ∀ x : M, HasSignChart 4 I x) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).IsMorse) (hP : P.IsCylindrical W) (hPC : P.IsWithin C)
    (hr : (P.member l₀).IsRegularBelow W C univ 0) (hν' : 0 < ν)
    (hG : ∀ k, (N k).bundle.innerAutomorphisms ≤ G k)
    (hPG : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G)) :
    ∀ᶠ l in 𝓝 l₀, ∃ r, (P.member l₀).Corresponds (P.member l) W G r := by
  let P' := P.comp (f := Prod.snd) (contDiff_snd (E := Unit))
  have hP' : P'.IsCylindrical W := hP.comp contDiff_snd
  have hL : P'.HasInnerLimits W {((), l₀)} (ν + finrank ℝ (Unit × Λ)) :=
    Family.IsRegularBelow.hasInnerLimits (P := P') (l₀ := ((), l₀)) hr hN hP'
      ⟨hPC.fixedTerm, hPC.localTerm⟩ hν hM hM' hI hW hWC
  refine Orbifold.eventually_corresponds hL ?_ hP' hN hW (fun x =>
    (hr.isRegularTo_self x).mono fun _ hz => ⟨hz, trivial⟩) hG fun l => hPG l.2
  rw [finrank_prod]
  omega

end FurtherProofs.Orbifold
