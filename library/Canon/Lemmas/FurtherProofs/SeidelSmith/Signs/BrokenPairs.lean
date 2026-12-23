/-
The signs of the broken discs of index two add up to zero.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitCoordinates
import Canon.Lemmas.FloerApplications.Signs.OrbitEndSign
import Canon.Lemmas.FloerApplications.Signs.OrbitEnds
import Canon.Lemmas.FloerApplications.Signs.OrbitEvalDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Gluable
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OrbitSetting

/-!
# The signs of broken discs

The orbits of the discs of a class of index two are the interior of a compact one-manifold whose
boundary points are the pairs of consecutive rigid discs with that juxtaposed class.  A coherent
system of orientations orients it, and at a pair the product of the signs of the discs is the sign
of the boundary point.  So these products add up to zero.

## Main results

* `SeidelSmith.familySign_evalBorder_eq_one_or`: the sign of a piece.
* `SeidelSmith.IsStraightPair.finsum_diskSign_mul_eq_zero_of_pairs`: the sum over one class.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

/-- The value at an interior point that normalises a piece has the sign `1` or `-1`. -/
theorem familySign_evalBorder_eq_one_or {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    [T2Space X] {Tα Tβ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hI : Orientation.complexPath d X ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {S : ℝ}
    (hL : Continuation.IsStraightJoining Tα Tβ (fun _ => J) S) {a b : ↥(Tα ∩ Tβ)}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r Kj : ℝ}
    (hc : TR.IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R)
    {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj} {P : GLUA.Piece hW}
    (hco : Continuation.IsFamilyCoefficients P.coeff Φ (fun _ => J) r)
    (hf : Continuation.IsDecayingSection ρ (CR.rep P.sol)) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ (a : X) b u)
    (hmap : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep P.sol q)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ HeegaardFloer.strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {g : (Fin P.rank → ℝ) → ℝ}
    (hg : Function.Bijective g) (hgℓ : ∀ w, g (P.functional w) = ℓ (CR.rep w p₀)) :
    Orientation.familySign o (Quot.mk _ ⟨u, hu⟩)
        (Continuation.memberRep Φ (fun _ => J) (CR.rep P.sol)) (fun _ => J)
        (Continuation.evalBorder p₀ ℓ) = 1 ∨
      Orientation.familySign o (Quot.mk _ ⟨u, hu⟩)
        (Continuation.memberRep Φ (fun _ => J) (CR.rep P.sol)) (fun _ => J)
        (Continuation.evalBorder p₀ ℓ) = -1 := by
  obtain ⟨δ, hδ, m, -, M, hb⟩ := P.exists_isControlledBall_sol
  exact Orientation.familySign_eq_one_or hI hF hL.toIsTamedJoining (hL.isOver hc hf hu hmap)
    (isFraming_eval_of_mem_ball hF hL hp hp' hc hco hb hp₀ hg hgℓ (mem_ball_self hδ) hf)

/-- **The direction at a pair.**  Let two consecutive discs be regular of index one, and let the
positive coordinates orient the orbits of the juxtaposed class.  The signs of the discs are `1` or
`-1`, and a half line of orbits that breaks into the pair runs in the direction of minus their
product. -/
theorem IsStraightPair.eventually_isDirectedAt {d : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hT : IsStraightPair (d := d) Tα Tβ) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hJ : IsTamedPath Tα Tβ J) {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y z : ↥(Tα ∩ Tβ)} {u v : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u)
    (hv : IsDiscBetween Tα Tβ J y z v) (hnu : ∃ a b, u a ≠ u b) (hnv : ∃ a b, v a ≠ v b)
    (hru : IsRegularOfIndex p Tα Tβ J x y u 1) (hrv : IsRegularOfIndex p Tα Tβ J y z v 1)
    {φ : WhitneyClass Tα Tβ (x : X) z}
    (hφ : φ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
    (hC : GLUB.IsOrientingFamily {c | IsPositiveCoordinate (x := x) (y := z) o J φ c}) {s : ℤ}
    (hs : s = o.diskSign (x := x) (y := y) J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
        {w | IsTranslate u w} *
      o.diskSign (x := y) (y := z) J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) {w | IsTranslate v w}) :
    (s = 1 ∨ s = -1) ∧
      ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ,
        ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ w, UnparametrizedModuliSpace.mk _ J Tα Tβ (x : X) z φ w = γ t ∧
          GLUB.IsNearBroken (GLUB.stripCurve id u) (GLUB.stripCurve id v) ε
            (GLUB.stripCurve id w.1)) →
        ∀ᶠ t in atTop, GLUB.IsDirectedAt {c | IsPositiveCoordinate (x := x) (y := z) o J φ c} γ
          (-s) t := by
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 φ
  have hsc : ∀ c ∈ Icc (0 : ℝ) 1, Scaling.scaledPath (fun _ _ => c) J ∈ 𝒥 := fun c hc =>
    h𝒥 _ (hJ.scaled hc)
  have hI : Orientation.complexPath d X ∈ 𝒥 :=
    Orientation.scaledPath_zero (d := d) (X := X) J ▸ hsc 0 (left_mem_Icc.2 zero_le_one)
  have hmem := fun {a b : ↥(Tα ∩ Tβ)} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J a b u) => (mem_moduliSpace_iff hJ.1 a.2 b.2).2
      (⟨hu, rfl⟩ : ∃ h : IsDiscBetween Tα Tβ J a b u, (Quot.mk _ ⟨u, h.isWhitneyDisk⟩ :
        WhitneyClass Tα Tβ (a : X) b) = Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, hb₁⟩, ξ₂, hξ₂, hb₂⟩ :=
    hT.exists_joinedChart hJ p hu hv
  have hρ := hj.fst.radius_pos
  obtain ⟨Kj, hW⟩ := GLUA.exists_isJetSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (CR.realSubspace d) (CR.realSubspace d)
  obtain ⟨hsm₁, hends₁⟩ := hT.smooth_of_isDiscBetween hJ hu
  obtain ⟨hsm₂, hends₂⟩ := hT.smooth_of_isDiscBetween hJ hv
  obtain ⟨P₁, P₂, p₁, p₂, ℓ₁, ℓ₂, hP, hsg₁, hsg₂, ⟨k₁, hk₁, hv₁⟩, k₂, hk₂, hv₂⟩ :=
    exists_isEvalPair_of_joinedChart (o := o) (a := x) (b := y) (c := z) (hW := hW) hI hF hp hp'
      hS.straight (h𝒥 J hJ) hsc (hmem hu) (hmem hv) hsm₁ hsm₂ hends₁ hends₂ hnu hnv
      ⟨_, hmem hu, rfl⟩ ⟨_, hmem hv, rfl⟩ (IsTranslate.refl _) (IsTranslate.refl _) hj hξ₁ hξ₂ hb₁
      hb₂ (hT.surjective_and_finrank_ker_deriv hJ hp hp' hru hj.fst hW (half_lt_self hρ)
        fun q hq => ⟨(hξ₁.eq_inverse hj.fst hq).1,
          (hξ₁.eq_inverse hj.fst hq).2.symm ▸ (hb₁ q).trans (by linarith)⟩)
      (hT.surjective_and_finrank_ker_deriv hJ hp hp' hrv hj.snd hW (half_lt_self hρ)
        fun q hq => ⟨(hξ₂.eq_inverse hj.snd hq).1,
          (hξ₂.eq_inverse hj.snd hq).2.symm ▸ (hb₂ q).trans (by linarith)⟩)
  obtain ⟨g₁, hg₁, hl₁⟩ := hP.functional₁
  obtain ⟨g₂, hg₂, hl₂⟩ := hP.functional₂
  have hs₁ := familySign_evalBorder_eq_one_or (a := x) (b := y) hI o hF hp hp' hS.straight hj.fst
    hP.coeff₁ hP.decay₁ hu.isWhitneyDisk hP.map₁ ⟨Ioo_subset_Icc_self hP.point₁.1, mem_univ _⟩ hg₁
    fun w => (hl₁ w).1
  have hs₂ := familySign_evalBorder_eq_one_or (a := y) (b := z) hI o hF hp hp' hS.straight hj.snd
    hP.coeff₂ hP.decay₂ hv.isWhitneyDisk hP.map₂ ⟨Ioo_subset_Icc_self hP.point₂.1, mem_univ _⟩ hg₂
    fun w => (hl₂ w).1
  rw [hsg₁] at hs₁
  rw [hsg₂] at hs₂
  refine ⟨Int.isUnit_iff.1 (hs ▸ (Int.isUnit_iff.2 hs₁).mul (Int.isUnit_iff.2 hs₂)),
    fun γ hc hi hnear => ?_⟩
  rw [hs]
  exact hP.eventually_isDirectedAt (a := x) (a' := y) (a'' := z) (F := F) hI (h𝒥 J hJ) hsc hS rfl
    rfl hφ.symm hsg₁ hsg₂ hs₁ hs₂ hk₁ hv₁ hk₂ hv₂ hC
    (hT.isGluable hJ Topology.IsEmbedding.id hp hp' hu hv hru hrv hnu hnv hφ) hc hi hnear

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [SecondCountableTopology X]
  {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {x z : ↥(Tα ∩ Tβ)}

/-- **The signs of the pairs over one class add up to zero.**  Let the discs of the class `φ`
between different points be regular of index two, and let finitely many pairs of non-constant
discs, regular of index one and no two of them translates, juxtapose to `φ`.  If every sequence of
discs of the class subconverges or breaks along one of the pairs, the products of the signs of the
pairs add up to zero. -/
theorem IsStraightPair.finsum_diskSign_mul_eq_zero_of_pairs (hT : IsStraightPair (d := d) Tα Tβ)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hJ : IsTamedPath Tα Tβ J)
    {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (o : CoherentOrientation 𝒥 Tα Tβ) {W : Type*}
    [MetricSpace W] {e : X → W} (he : Topology.IsEmbedding e) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hxz : (x : X) ≠ z) {φ : WhitneyClass Tα Tβ (x : X) z}
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ,
      IsRegularOfIndex p Tα Tβ J x z u 2)
    {ι : Type} [Finite ι] {y : ι → ↥(Tα ∩ Tβ)} {w₁ w₂ : ι → C(closedBall (0 : ℂ) 1, X)}
    (h₁ : ∀ i, IsDiscBetween Tα Tβ J x (y i) (w₁ i))
    (h₂ : ∀ i, IsDiscBetween Tα Tβ J (y i) z (w₂ i))
    (hne₁ : ∀ i, ∃ a b, w₁ i a ≠ w₁ i b) (hne₂ : ∀ i, ∃ a b, w₂ i a ≠ w₂ i b)
    (hr₁ : ∀ i, IsRegularOfIndex p Tα Tβ J x (y i) (w₁ i) 1)
    (hr₂ : ∀ i, IsRegularOfIndex p Tα Tβ J (y i) z (w₂ i) 1)
    (hφ : ∀ i, φ = juxtapose (Quot.mk _ ⟨w₁ i, (h₁ i).isWhitneyDisk⟩)
      (Quot.mk _ ⟨w₂ i, (h₂ i).isWhitneyDisk⟩))
    (hdiff : Pairwise fun i j => ¬(IsTranslate (w₁ i) (w₁ j) ∧ IsTranslate (w₂ i) (w₂ j)))
    (hbreak : ∀ w : ℕ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ,
      (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n =>
        UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ (w (k n))) atTop (𝓝 q)) ∨
      ∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        GLUB.IsNearBroken (GLUB.stripCurve e (w₁ i)) (GLUB.stripCurve e (w₂ i)) ε
          (GLUB.stripCurve e (w (k n)).1)) :
    ∑ᶠ i, o.diskSign (x := x) (y := y i) J (Quot.mk _ ⟨w₁ i, (h₁ i).isWhitneyDisk⟩)
        {v | IsTranslate (w₁ i) v} *
      o.diskSign (x := y i) (y := z) J (Quot.mk _ ⟨w₂ i, (h₂ i).isWhitneyDisk⟩)
        {v | IsTranslate (w₂ i) v} = 0 := by
  have : T2Space X := he.t2Space
  have hdisc := fun {u : C(closedBall (0 : ℂ) 1, X)} =>
    (mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)).1
  have hne : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z φ, ∃ a b, u a ≠ u b :=
    fun u hu => (hdisc hu).1.exists_ne hxz
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 φ
  let := he.comapMetricSpace e
  obtain ⟨hC, hM⟩ := hS.isOrientingFamily_positiveCoordinates (o := o) (x := x) (y := z) (h𝒥 J hJ)
    hne fun v => hT.exists_small_regular_chart hJ hp hp' (hdisc v.2).1 (hreg v.1 v.2)
  have hpair := fun i => hT.eventually_isDirectedAt hα hβ hJ hF h𝒥 o hp hp' (h₁ i) (h₂ i) (hne₁ i)
    (hne₂ i) (hr₁ i) (hr₂ i) (hφ i) hC rfl
  have hsum := finsum_sign_eq_zero_of_gluable_pairs he hne hM (fun i => (h₁ i).isWhitneyDisk)
    (fun i => (h₂ i).isWhitneyDisk) hne₁ hne₂ hdiff
    (fun i => hT.isGluable hJ he hp hp' (h₁ i) (h₂ i) (hr₁ i) (hr₂ i) (hne₁ i) (hne₂ i) (hφ i))
    hbreak hC (fun i => Int.isUnit_iff.1 (Int.isUnit_iff.2 (hpair i).1).neg)
    fun i γ hc hi hnear => (hpair i).2 γ hc hi fun ε hε => (hnear ε hε).mono
      fun t ⟨u, hu, s, s', δ, hδ, hs, hdist⟩ => ⟨u, hu, s, s', δ, hδ, hs, fun σ τ =>
        (congrArg (dist _) (apply_ite e _ _ _)).trans_le (hdist σ τ)⟩
  rwa [finsum_neg_distrib, neg_eq_zero] at hsum

end SeidelSmith
