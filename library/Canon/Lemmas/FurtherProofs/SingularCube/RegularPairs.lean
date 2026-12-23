/-
Regular moduli spaces over the families of a pair of vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.FamilyTerms
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilySolutions
import Canon.Lemmas.FurtherProofs.SingularCobordism.FormsOverOrbifold
import Canon.Lemmas.FurtherProofs.SingularCube.PairMember
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilyVariation

/-!
# Regular moduli spaces over the families of a cube

Between two vertices of a cube of resolutions the pieces of the cobordism are moved in time.  The
solutions over this family of cobordisms correspond to the solutions of a family of equations over a
part of the orbifold of all changes.  If these are regular, then the moduli spaces over the family
of cobordisms are regular.

## Main results

* `FurtherProofs.SingularCube.PairMember.exists_isSolution`: the solutions correspond.
* `FurtherProofs.SingularCube.isRegularModuli_pair`: **regular moduli spaces.**
-/

open Set SingularInstanton TranslationFamily Manifold MeasureTheory
open scoped Quaternion Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Isomorphism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [OrbifoldSpace I' M'] [MeasurableSpace M'] [BorelSpace M'] {T' : MetricFrame I' M' 4}
  {V' D' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [NormedAddCommGroup D']
  [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D'] {𝒯' : Theory T' V' D'} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- **Solutions which correspond to regular ones** have linearised problems which are onto. -/
theorem Problem.Isomorphism.exists_surjective {P : Problem 𝒯 Λ Φ} {P' : Problem 𝒯' Λ Φ}
    (e : P.Isomorphism P') {K : Set (Λ × (M' → V'))} {k d : ℤ} (h : P'.IsRegularTo K k)
    {z : Λ × (M → V)} (hz : P.IsSolution z) (hK : e.pairs z ∈ K) (hd : P.HasDimension z d)
    (hk : d ≤ k) : ∃ L, P.IsLinearization z L ∧ Function.Surjective L := by
  obtain ⟨L', hL', hF, hd'⟩ := (e.hasDimension_iff hz).2 hd
  obtain ⟨L, rfl⟩ := (e.operators z.1).surjective L'
  refine ⟨L, (e.isLinearization_pairs_iff hz).1 hL', fun y => ?_⟩
  obtain ⟨⟨l, J'⟩, hl⟩ := h _ ⟨(e.isSolution_iff _ _).2 hz, hK⟩ _ hL' hF (hd'.trans_le hk)
    (e.values z.1 y.1, y.2)
  obtain ⟨J, rfl⟩ := e.jets.surjective J'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((e.operators_apply _ _ _ _).symm.trans hl)
  exact ⟨(l, J), Prod.ext ((e.values z.1).injective h1) h2⟩

end Isomorphism

namespace Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ} {A : M → FormSpace}

/-- **Solutions for the metric of the orbifold** solve the problem of a family. -/
theorem isSolution_problem_of_metric_eq_one (hl : ∀ x, (P.metric l).toFun x = 1)
    (hA : F.theory.IsField A) (h : F.IsSolution (P.term l) A) :
    (P.problem fun _ _ => ()).IsSolution (l, A) := by
  refine ⟨hA, funext fun x => PiLp.ext fun i => ?_, rfl⟩
  have h1 : (P.problem fun _ _ => ()).equation (l, A) x =
      F.theory.equation (P.metric l) A x + P.term l A x := rfl
  rw [h1, QuaternionBundle.equation_of_eq_one hl (hA.1.1.isSmoothAt x)]
  refine Fin.cases ?_ (fun i => h.selfDualCurvature_add i x) i
  refine (zero_add _).trans ?_
  simp [term, Perturbation.apply_zero _ x h.isConnection]

end Family

end FurtherProofs.Orbifold

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {v u : P.Crossing → Fin 2} {K₁ K₀ : FloerSlice} {S₁ : VertexSlice X K₁ v}
  {S₀ : VertexSlice X K₀ u} {h : u < v} {f : (P.Crossing → ℝ) → ℝ → Form → ℝ}
  {χ ψ : P.Crossing → ℍ[ℝ] → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (slice (fun _ : Unit => K₁) fun _ : Unit => K₀) (endSign Unit Unit)}
  {Q : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  {τ : parameterSpace (differing v u)}

/-- The critical points of the singular connections are non-degenerate. -/
theorem VertexSlice.isRegular {K : FloerSlice} {s : P.Crossing → Fin 2} (S : VertexSlice X K s) :
    S.term.IsRegular :=
  S.isTurn.isBundleMap.isRegular (fun _ A' _ hA' hAA' => (congrArg K.datum.term.function
    (funext fun x => (hAA' x).trans (S.isTurn.carry_apply A' x).symm)).trans
      (S.isCarriedFrom.function_eq A' hA')) K.isRegular

/-- The surface of the cobordism for each translation of the pieces is that of the cobordism of the
two vertices with moved pieces. -/
theorem isSingularCobordism_of_isFamilyBetween
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u))
    (τ : parameterSpace (differing v u)) :
    ∃ P', IsSingularCobordism (pairSlices X h τ) (pairMetrics X h τ) P' (movedModel X h ψ τ)
      (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (lower (differing v u) (differing_nonempty h) τ)
      (upper (differing v u) (differing_nonempty h) τ) (X.aux v) (X.aux u) := by
  set c := X.cobordism v u h.le
  have hG : IsOrbifoldMetricAlong (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (pairMetrics X h τ) :=
    isOrbifoldMetricAlong_movedGram c.isOrbifoldMetricAlong c.isSurface.1
      (isStaticOff_pairSurface X h)
      (fun t t' x hx hb hS => metric_static X h.le hx ((notMem_crossingBalls_iff X).2 hb) hS)
      (fun i _ => isClosed_crossingBall X i) (pairwiseDisjoint_pieceBall X _)
  obtain ⟨B, S, -, -, -, hf, -⟩ := hf
  obtain ⟨P', hS, -⟩ := hf τ
  obtain ⟨-, -, -, -, ⟨hSS, -, -, hSG⟩, -⟩ := id hS
  exact ⟨P', (hSG.subset hG hSS.1).antisymm (hG.subset hSG fun p hp =>
    c.isSurface.1 (movedTime (pieceBall X) (differing v u) τ p.1 p.2, p.2) hp) ▸ hS⟩

namespace PairMember

attribute [local instance] measurableSpace borelSpace

variable (m : PairMember S₁ S₀ h f χ ψ W Q τ) {β₁ β₀ : Form} {A : PairPath}

/-- **The official solutions** for a translation of the pieces solve the equation of the family. -/
theorem exists_isSolution
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u))
    (hβ₁ : β₁ ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation)
    (hβ₀ : β₀ ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
      (X.aux u).perturbation)
    (hA : IsSolution (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ β₁ β₀ A) :
    ∃ a, (m.family.problem fun _ _ => ()).IsSolution (pieceTimes h.le τ, a) ∧
      (∀ x : ConeManifold m.cone, toQuaternion x.2 ∈ pairSlices X h τ x.1 →
        a x = readPath m.matrix (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2))
          (A - movedModel X h ψ τ) x) ∧
      ∃ (X₁ : {B // S₁.term.IsCritical B}) (X₀ : {B // S₀.term.IsCritical B}),
        X₁.1 = toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.bundle
          (β₁ - X.model v) ∧
        X₀.1 = toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.bundle
          (β₀ - X.model u) ∧
        a ∈ QuaternionBundle.Ends.near m.ends (fun | .inl _ => X₁ | .inr _ => X₀) := by
  have := S₁.compactSpace
  have := S₀.compactSpace
  have hX (w : PairPath) := m.isStructureOf.isOrbifoldForm_iff (u := w) (fun t x hx => hx.2.1)
    m.isCobordism (.refl _) isLocalDiffeomorphAt_id fun _ => rfl
  have h₁ := S₁.isCarriedFrom
  have h₀ := S₀.isCarriedFrom
  obtain ⟨P', hS⟩ := isSingularCobordism_of_isFamilyBetween hf τ
  obtain ⟨a, ha, har, hsol, hx⟩ := hA.exists_isSolution m.isCobordism hS hX h₁.isSphere h₀.isSphere
    m.isReadAt₁ m.isReadAt₀
    (Finset.le_inf' _ _ fun i hi => neg_le.1 (le_lastTime (τ := -(τ : P.Crossing → ℝ)) hi))
    (add_le_add_left (Finset.sup'_le _ _ fun i hi => le_lastTime hi) 1) h₁.isTermOf h₀.isTermOf
    hβ₁ hβ₀
  exact ⟨a, Family.isSolution_problem_of_metric_eq_one m.isFamilyReading.metric_eq_one ha
    (hsol _ (m.isFamilyReading.isPathTermOf m.isCobordism) (Family.isSmooth_term ha.1)), har, hx⟩

/-- Connections near given limits have these limits. -/
theorem mem_between {X₁ : {B // S₁.term.IsCritical B}} {X₀ : {B // S₀.term.IsCritical B}}
    {a : ConeManifold m.cone → FormSpace}
    (ha : a ∈ QuaternionBundle.Ends.near m.ends (fun | .inl _ => X₁ | .inr _ => X₀)) :
    a ∈ m.ends.between (fun _ => ⟦X₁⟧) fun _ => ⟦X₀⟧ := by
  refine (congrArg (QuaternionBundle.Ends.withLimits m.ends) (funext fun k => ?_)).subset
    (QuaternionBundle.Ends.near_subset m.ends _ ha)
  rcases k with k | k <;> rfl

end PairMember

attribute [local instance] PairMember.measurableSpace PairMember.borelSpace

/-- **The moduli spaces over the families of a cube are regular** up to the dimension one, if the
families between the walls are. -/
theorem isRegularModuli_pair
    (hm : ∀ τ : parameterSpace (differing v u), Nonempty (PairMember S₁ S₀ h f χ ψ W Q τ))
    (hQ : ∀ x, (Q.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1)
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u)) :
    IsRegularModuli (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.aux u) 1 := by
  refine ⟨hf, fun γ₁ γ₀ τ A hC hA d hd hAd => ?_⟩
  obtain ⟨-, -, ⟨hγ₁, -⟩, -, ⟨hγ₀, -⟩, -⟩ := hC
  obtain ⟨m⟩ := hm τ
  have := S₁.compactSpace
  have := S₀.compactSpace
  obtain ⟨a, ha, har, X₁, X₀, -, -, hX⟩ := m.exists_isSolution hf hγ₁ hγ₀ hA
  have hx := m.mem_between hX
  have hc := m.isCobordism.isClock m.isReadAt₁ m.isReadAt₀
  have hP := m.isFamilyReading.isPathTermOf m.isCobordism
  have hN (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).term.IsRegular := by
    rcases k with k | k
    exacts [S₁.isRegular, S₀.isRegular]
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have : ConnectedSpace (ConeManifold m.cone) :=
    inferInstanceAs (ConnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).Slice := by
    rcases k with k | k
    exacts [K₁.connectedSpace, K₀.connectedSpace]
  obtain ⟨𝒮⟩ := m.isCobordism.nonempty_bordismSpaces
  obtain ⟨hd', hm', hv⟩ :=
    m.isFamilyReading.exists_variation m.isCobordism m.isCylindrical hc hN ha hx har 𝒮
  refine (m.isFamilyReading.isRegular_iff m.isCobordism hc hP har m.isCylindrical hN hx ha hd' hm'
    (fun v => (hv v).2) hf hγ₁ hγ₀ hA).2 ?_
  exact m.iso.exists_surjective (hQ _) ha ((m.field_mem_iff a _ _).2 hx)
    ((m.isFamilyReading.hasDimension_iff m.isCobordism hc hP har m.isCylindrical hN hx
      ha.isField).1 hAd) (WithTop.coe_le_one.1 hd)

end FurtherProofs.SingularCube
