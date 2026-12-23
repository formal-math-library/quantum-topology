/-
Top generators near a long neck.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TopExists
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.TopStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.DiscInputs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ModelDegrees

/-!
# Top generators near a long neck

The complex of torsion generators near a long neck is an extension of that of the triple by itself,
with the degree lowered by one, or this complex itself when the circles of the torus cross once.  So
the top generator of the triple with the upper crossing is the top generator of the model.

## Main results

* `FurtherProofs.FloerNaturality.HasCountsAbove.isTopGenerator`: the top generator.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower FloerTheory.AbsoluteGrading
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open FurtherTheory.FloerNaturality.Associativity (discs)
open scoped NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Degrees

variable {E : PointedDiagram} (hk : E.k = 1) (m : Fin E.k)

include hk

/-- Generators are in one structure when they have a relative degree. -/
theorem areInOneSpinClass_iff_exists {x y : E.Generator} :
    AreInOneSpinClass (range ∘ E.lower) (range ∘ E.upper) (E.w m) x y ↔
      ∃ d, E.HasDegreeDifference x y d :=
  ⟨fun ⟨φ, _, _, hμ, hn⟩ => ⟨_, hasDegreeDifference_of_class hk m φ hμ hn⟩,
    fun ⟨_, φ, μ, n, hμ, hn, _⟩ => ⟨φ, μ, n m, hμ, hn m⟩⟩

/-- The degrees of torsion generators give the relative degrees. -/
theorem isTorsionDegree_iff {M : E.Generator → ℤ} :
    IsTorsionDegree (range ∘ E.lower) (range ∘ E.upper) (E.w m) M ↔
      ∀ x y, IsTorsionAt E x → IsTorsionAt E y → ∀ d, E.HasDegreeDifference x y d →
        M x - M y = d := by
  constructor
  · rintro h x y hx hy _ ⟨φ, μ, n, hμ, hn, rfl⟩
    rw [maslovDifference_of_eq_one hk μ n m]
    exact h x y ((isTorsionAt_iff_isTorsionGenerator hk m x).1 hx)
      ((isTorsionAt_iff_isTorsionGenerator hk m y).1 hy) φ μ _ hμ (hn m)
  · exact fun h x y hx hy φ μ n hμ hn => h x y ((isTorsionAt_iff_isTorsionGenerator hk m x).2 hx)
      ((isTorsionAt_iff_isTorsionGenerator hk m y).2 hy) _
      (hasDegreeDifference_of_class hk m φ hμ hn)

end Degrees

/-- **The square of the differential** of a regular path is zero on each interval of levels. -/
theorem IsDiscSetting.levelDifferential_sq {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
    [Fact (1 ≤ (3 : ℝ≥0∞))] {a b : Fin N} {hab : a ≠ b} {f : Flavour} {S : Set (D.Generator a b)}
    {P : D.PathOn} (h : IsDiscSetting (D.pair a b hab) f S) (hk : D.k = 1) (m : Fin D.k)
    (hP : Δ.IsRegularPath 3 a b hab P) {L : Set ℤ} [L.OrdConnected]
    (hs : IsSummable (restrictCoeff (discs m P) S S) L) (v : S × L →₀ ZMod 2) :
    levelDifferential (restrictCoeff (discs m P) S S) L
      (levelDifferential (restrictCoeff (discs m P) S S) L v) = 0 := by
  have := (D.pair a b hab).finite_generator
  have h0 : convolve (restrictCoeff (discs m P) S S) (restrictCoeff (discs m P) S S) = 0 :=
    funext₃ fun x y n => (h.inputs hk hP).convolve_eq_zero (D.isCurveFamily_curve a)
      (D.isCurveFamily_curve b) (D.transverse a b hab) x y n
  have hneg : ∀ (x y : S) n, n < 0 → restrictCoeff (discs m P) S S x y n = 0 := fun x y n hn =>
    DiscLevels.count_of_neg x.1 y.1 hn
  have := LinearMap.congr_fun (levelMap_comp hneg hneg hs hs
    (isSummable_of_finite (fun x y => by simp [h0]) L)) v
  rw [h0] at this
  refine this.trans (LinearMap.congr_fun (Finsupp.lhom_ext fun _ _ => ?_ : levelMap 0 L = 0) v)
  simp [levelMap]

section Model

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {i j : Fin 3} {T : MarkedCircles}
  {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1) (hij : i < j) {τ : AngleTorus → ℤ}
  (hτ : T.IsCrossingDegree i j τ) {m : Fin D.k}

include hold hk hij hτ

/-- **The torsion generators of the model** are those over torsion generators. -/
theorem areAbove_torsionGenerators : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m i j)
    (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j) := fun x _ hp =>
  (isTorsionAt_iff_isTorsionGenerator
    (E := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne) hk m _).symm.trans
    ((isTorsionAt_overGenerator_iff hc hdis hold hk hij hp hτ).trans
      (isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij.ne) hk m x))

/-- The torsion generators of the model are in one structure when those of the pair are. -/
theorem areInOneSpinClass_overGenerator (hspin : ∀ x y : D.Generator i j,
      IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x →
      IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) y →
      AreInOneSpinClass (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) x y)
    (x y : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)
    (hx : x ∈ torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j)
    (hy : y ∈ torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j) :
    AreInOneSpinClass (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) x y := by
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hold hk hij hτ
  obtain ⟨x, q, hq, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x
  obtain ⟨y, r, hr, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y
  obtain ⟨d, hd⟩ := (areInOneSpinClass_iff_exists (E := D.pair i j hij.ne) hk m).1
    (hspin x y ((hS x q hq).1 hx) ((hS y r hr).1 hy))
  refine (areInOneSpinClass_iff_exists (E := (modelMultiDiagram D c hc hdis
    T.isTorusSystem).pair i j hij.ne) hk m).2 ⟨d + (τ q - τ r),
      (hasDegreeDifference_overGenerator_iff hc hdis hold hk hij hq hr hτ).2 ?_⟩
  rwa [add_sub_cancel_right]

/-- **The relative degree of the model** is that of the pair and that of the crossings. -/
theorem exists_isTorsionDegree_overGenerator {N : D.Generator i j → ℤ}
    (hN : IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) N) (p : AngleTorus) :
    ∃ N' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j → ℤ,
      IsTorsionDegree (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) N' ∧
      ∀ x q (hq : q ∈ range (T.circle i) ∩ range (T.circle j)),
        N' (overGenerator hc hdis T.isTorusSystem x hq) = N x + τ q - τ p := by
  choose part cross hcross hpart using exists_eq_overGenerator hc hdis T.isTorusSystem (i := i)
    (j := j)
  have hN' : ∀ x q (hq : q ∈ range (T.circle i) ∩ range (T.circle j)),
      N (part (overGenerator hc hdis T.isTorusSystem x hq)) +
        τ (cross (overGenerator hc hdis T.isTorusSystem x hq)) - τ p = N x + τ q - τ p :=
    fun x q hq => by
      obtain ⟨h₁, h₂⟩ := overGenerator_inj hc hdis T.isTorusSystem (x := x) (hp := hq)
        (hq := hcross _) (hpart (overGenerator hc hdis T.isTorusSystem x hq))
      rw [← h₁, ← h₂]
  refine ⟨fun x' => N (part x') + τ (cross x') - τ p, (isTorsionDegree_iff (E := (modelMultiDiagram
    D c hc hdis T.isTorusSystem).pair i j hij.ne) hk m).2 fun x' y' hx hy d hd => ?_, hN'⟩
  obtain ⟨x, q, hq, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
  obtain ⟨y, r, hr, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y'
  rw [isTorsionAt_overGenerator_iff hc hdis hold hk hij _ hτ] at hx hy
  have := (isTorsionDegree_iff (E := D.pair i j hij.ne) hk m).1 hN x y hx hy _
    ((hasDegreeDifference_overGenerator_iff hc hdis hold hk hij hq hr hτ).1 hd)
  rw [hN' x q hq, hN' y r hr]
  omega

/-- **The top generator near a long neck**: that of the triple with the upper one of at most two
crossings. -/
theorem HasCountsAbove.isTopGenerator [Fact (1 ≤ (3 : ℝ≥0∞))] {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T m (torsionGenerators D m i j) J P)
    {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne) .minus
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j))
    (hP : Δ'.IsRegularPath 3 i j hij.ne P) {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hlow : ∀ q ∈ range (T.circle i) ∩ range (T.circle j), q ≠ p → τ q = τ p - 1 ∧
      ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p ∨ r = q)
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) J θ) :
    IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) P
      (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp) θ) := by
  let M := modelMultiDiagram D c hc hdis T.isTorusSystem
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hold hk hij hτ
  obtain ⟨hspin, N, e, u, hN, hu, rfl⟩ := (isTopGenerator_iff (respectsBlock_discs hij.ne
    (isClassClosed_torsionGenerators m hij.ne) m J)).1 hθ
  obtain ⟨N', htor, hN'⟩ := exists_isTorsionDegree_overGenerator (hc := hc) (hdis := hdis) hold hk
    hij hτ hN p
  refine (isTopGenerator_iff (respectsBlock_discs (D := M) hij.ne
    (isClassClosed_torsionGenerators (D := M) m hij.ne) m P)).2
      ⟨areInOneSpinClass_overGenerator hold hk hij hτ hspin, N', e,
        chainsOn (ZMod 2) (Iic 0) (hS.lift hp) u, htor, ?_, ?_⟩
  · have HG : IsGradedBy (restrictCoeff (discs (D := M) m P) (torsionGenerators M m i j)
        (torsionGenerators M m i j)) fun x => N' x.1 :=
      isGradedBy_setCount (D := M.pair i j hij.ne) hk m fun x y d hd =>
        (isTorsionDegree_iff (E := M.pair i j hij.ne) hk m).1 htor x.1 y.1
          ((isTorsionAt_iff_isTorsionGenerator (E := M.pair i j hij.ne) hk m x.1).2 x.2)
          ((isTorsionAt_iff_isTorsionGenerator (E := M.pair i j hij.ne) hk m y.1).2 y.2) d hd
    have : Finite (M.Generator i j) := (M.pair i j hij.ne).finite_generator
    have hsq := hset.levelDifferential_sq hk m hP (isSummable_of_finite HG.finite (Iic 0))
    have h0 : (fun x => N' x.1) ∘ hS.lift hp = fun x => N x.1 := funext fun x =>
      (hN' x.1 p hp).trans (add_sub_cancel_right _ _)
    have hpp : 0 ≤ T.discIndex i j p p := by rw [hτ.discIndex_eq, sub_self]
    by_cases hex : ∃ q ∈ range (T.circle i) ∩ range (T.circle j), q ≠ p
    · obtain ⟨q, hq, hne⟩ := hex
      obtain ⟨hq1, hall⟩ := hlow q hq hne
      refine (H.isExtensionCount hS hp hq hne.symm hall hpp ?_ ?_).isTopCycle HG hsq (h0 ▸ hu)
        fun k hk' v hv hv0 => hu.mem_range_of_lt (k + 1) (by omega) v ?_ hv0
      · rw [hτ.discIndex_eq, sub_self]
      · rw [hτ.discIndex_eq]
        omega
      · refine (Finsupp.mem_supported' _ _).2 fun r hr => (Finsupp.mem_supported' _ _).1 hv r ?_
        have h1 : N' (hS.lift hq r.1).1 = N r.1.1 - 1 := (hN' r.1.1 q hq).trans (by omega)
        exact fun (h : N' (hS.lift hq r.1).1 + 2 * (r.2 : ℤ) = k) => hr
          (show N r.1.1 + 2 * (r.2 : ℤ) = k + 1 by omega)
    · push Not at hex
      refine (H.isExtensionCount_of_subsingleton hS hp hex hpp).isTopCycle HG hsq (h0 ▸ hu)
        fun k _ v _ _ => ⟨0, ?_⟩
      rw [map_zero]
      exact Finsupp.ext fun r => r.1.elim
  · show Finsupp.mapDomain _ (Finsupp.mapDomain _ u) = Finsupp.mapDomain _ (Finsupp.mapDomain _ u)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

end Model

end FurtherProofs.FloerNaturality

end
