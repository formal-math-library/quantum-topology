/-
The solutions over the cobordisms between two vertices of a cube, and their signs.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.FamilyJoined
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SliceEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SolutionDegrees
import Canon.Lemmas.FurtherProofs.SingularCube.MemberSigns
import Canon.Lemmas.FurtherProofs.SingularCube.RegularPairs
import Canon.Lemmas.FurtherProofs.SingularSigns.FamilySigns

/-!
# Solutions over the cobordisms between two vertices

Between two vertices of a cube of resolutions the pieces of the cobordism are moved in time.  For
each translation of the pieces the solutions over the cobordism are those of a family of equations
over an orbifold, up to gauge transformations.  The isolated ones are the regular ones, and their
signs are those of the linearised equations.

## Main results

* `FurtherProofs.SingularCube.PairMember.exists_isGaugeEquivalent`: solutions of the equation of
  the family are official ones.
* `FurtherProofs.SingularCube.PairMember.isIsolated_iff`: **isolated solutions** are the regular
  ones.
* `FurtherProofs.SingularCube.PairMember.IsOrientedBy.hasTransportSign_iff`: **the sign** of an
  isolated solution for framings of its limits.
* `FurtherProofs.SingularCube.PairMember.IsOrientedBy.existsUnique_hasSign`: an isolated solution
  has **exactly one official sign**.
* `FurtherProofs.SingularCube.PairMember.IsOrientedBy.hasSign_iff`: for the almost complex
  structure it compares the orientations of the two limits.
* `FurtherProofs.SingularCube.PairMember.IsOrientedBy.degree_add_degree`: the degrees of the
  limits of an isolated solution.
-/

open Set SingularInstanton TranslationFamily Manifold MeasureTheory Filter
open scoped Quaternion Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (readPath frameSign)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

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

/-- The critical points at both ends are non-degenerate. -/
private theorem isRegular_term (S₁ : VertexSlice X K₁ v) (S₀ : VertexSlice X K₀ u)
    (k : Fin 1 ⊕ Fin 1) :
    (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).term.IsRegular := by
  rcases k with k | k
  exacts [S₁.isRegular, S₀.isRegular]

private theorem connectedSpace_slice (S₁ : VertexSlice X K₁ v) (S₀ : VertexSlice X K₀ u)
    (k : Fin 1 ⊕ Fin 1) : ConnectedSpace
      (Sum.elim (fun _ : Fin 1 => S₁.datum) (fun _ : Fin 1 => S₀.datum) k).Slice := by
  rcases k with k | k
  exacts [K₁.connectedSpace, K₀.connectedSpace]

/-- The number of translations up to a common one. -/
private theorem card_erase_min' (h : u < v) {d : ℕ} (hd : d + 1 = (differing v u).card) :
    ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card = d := by
  rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]
  omega

namespace PairMember

attribute [local instance] measurableSpace borelSpace

variable (m : PairMember S₁ S₀ h f χ ψ W Q τ)

private theorem connectedSpace : ConnectedSpace (ConeManifold m.cone) :=
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  inferInstanceAs (ConnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- **Solutions of the equation of the family** are official ones, after a gauge transformation. -/
theorem exists_isGaugeEquivalent (hψ : IsPartition (pieceBall X) (differing v u) ψ)
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u))
    {a : ConeManifold m.cone → FormSpace}
    (ha : (m.family.problem fun _ _ => ()).IsSolution (pieceTimes h.le τ, a))
    {x₁ : S₁.datum.CriticalClass} {x₀ : S₀.datum.CriticalClass}
    (hx : a ∈ m.ends.between (fun _ => x₁) fun _ => x₀) :
    ∃ β₁ ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
        (X.aux v).perturbation,
      ∃ β₀ ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
        (X.aux u).perturbation,
      ∃ A b, m.bundle.IsGaugeEquivalent a b ∧
        IsSolution (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
          (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ β₁ β₀ A ∧
        (m.family.problem fun _ _ => ()).IsSolution (pieceTimes h.le τ, b) ∧
        (∀ x : ConeManifold m.cone, toQuaternion x.2 ∈ pairSlices X h τ x.1 →
          b x = readPath m.matrix (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2))
            (A - movedModel X h ψ τ) x) ∧
        ∃ (X₁ : {B // S₁.term.IsCritical B}) (X₀ : {B // S₀.term.IsCritical B}),
          X₁.1 = toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.bundle
            (β₁ - X.model v) ∧
          X₀.1 = toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.bundle
            (β₀ - X.model u) ∧ ⟦X₁⟧ = x₁ ∧ ⟦X₀⟧ = x₀ ∧
          b ∈ QuaternionBundle.Ends.near m.ends (fun | .inl _ => X₁ | .inr _ => X₀) := by
  have := S₁.compactSpace
  have := S₀.compactSpace
  have := K₁.connectedSpace
  have := K₀.connectedSpace
  have hX (w : PairPath) := m.isStructureOf.isOrbifoldForm_iff (u := w) (fun t x hx => hx.2.1)
    m.isCobordism (.refl _) isLocalDiffeomorphAt_id fun _ => rfl
  have h₁ := S₁.isCarriedFrom
  have h₀ := S₀.isCarriedFrom
  obtain ⟨R, -, hR, -⟩ := m.family.exists_perturbation (pieceTimes h.le τ)
  have ha' := Family.isSolution_of_metric_eq_one m.isFamilyReading.metric_eq_one hR ha
  obtain ⟨P', hS⟩ := isSingularCobordism_of_isFamilyBetween hf τ
  obtain ⟨g, hg, β₁, hβ₁, β₀, hβ₀, hc₁, hc₀, e₁, e₀, hA⟩ := m.isCobordism.exists_isSolution hS hX
    h₁.isSphere h₀.isSphere m.isReadAt₁ m.isReadAt₀
    (Finset.le_inf' _ _ fun i hi => neg_le.1 (le_lastTime (τ := -(τ : P.Crossing → ℝ)) hi))
    (add_le_add_left (Finset.sup'_le _ _ fun i hi => le_lastTime hi) 1) h₁.isTermOf h₀.isTermOf
    S₁.isRegular S₀.isRegular (Q := R) (hR ▸ m.isFamilyReading.isPathTermOf m.isCobordism)
    (QuaternionBundle.Ends.preservesDecay fun k => by
      obtain ⟨s, h2, h3⟩ := (m.isCylindrical.eventually.and (eventually_ge_atTop 0)).exists
      exact ⟨s, fun A hA t y ht => hR ▸ h2.term_map hA h3 ht y⟩)
    (fun β₁ hβ₁ β₀ hβ₀ => isOrbifoldForm_reference_pair X h hψ τ hβ₁ hβ₀) ha' hx
  obtain ⟨b, hb, hbr, X₁, X₀, hX₁, hX₀, hbX⟩ := m.exists_isSolution hf hβ₁ hβ₀ hA
  refine ⟨β₁, hβ₁, β₀, hβ₀, _, b, ⟨g, hg, ?_⟩, hA, hb, hbr, X₁, X₀, hX₁, hX₀, ?_, ?_, hbX⟩
  · exact m.isCobordism.form_eq_of_eqOn (ha.1.1.gaugeTransform hg).1 hb.1.1.1 fun x hx =>
      (m.isCobordism.eq_readPath_ofPath _ x hx).trans (hbr x hx).symm
  · exact (congrArg _ (Subtype.ext hX₁)).trans e₁.symm
  · exact (congrArg _ (Subtype.ext hX₀)).trans e₀.symm

/-- **The isolated solutions** for a translation of the pieces are the regular solutions of the
equation of the family. -/
theorem isIsolated_iff {β₁ β₀ : Form} {A : PairPath} {a : ConeManifold m.cone → FormSpace}
    {x₁ : S₁.datum.CriticalClass} {x₀ : S₀.datum.CriticalClass}
    (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
      (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u))
    (hβ₁ : β₁ ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation)
    (hβ₀ : β₀ ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
      (X.aux u).perturbation)
    (hA : IsSolution (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ β₁ β₀ A)
    (ha : (m.family.problem fun _ _ => ()).IsSolution (pieceTimes h.le τ, a))
    (hx : a ∈ m.ends.between (fun _ => x₁) fun _ => x₀)
    (har : ∀ x : ConeManifold m.cone, toQuaternion x.2 ∈ pairSlices X h τ x.1 →
      a x = readPath m.matrix (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2))
        (A - movedModel X h ψ τ) x) :
    IsIsolated (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.aux u) τ β₁ β₀ A ↔
      (m.family.problem fun _ _ => ()).IsRegular (pieceTimes h.le τ, a) := by
  have := connectedSpace_slice S₁ S₀
  have := m.connectedSpace
  exact m.isFamilyReading.isIsolated_iff_isRegular m.isCobordism m.isCylindrical
    (m.isCobordism.isClock m.isReadAt₁ m.isReadAt₀) (isRegular_term S₁ S₀) ha hx har hf hβ₁ hβ₀ hA

/-- **The sign of an isolated solution** for a translation of the pieces, for framings of its limits,
is that of the linearised equation of the family. -/
theorem IsOrientedBy.hasTransportSign_iff {m : PairMember S₁ S₀ h f χ ψ W Q τ}
    {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns} {σ : ∀ x, Q.Signs (W.withLimits x)}
    (hm : m.IsOrientedBy D₁ D₀ σ) {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}
    (hσ₁ : IsFramedBy S₁.datum (X.ball v).arcLink.complement (X.aux v).metric S₁.matrix (X.model v)
      S₁.point (X.aux v).perturbation (unitField (X.aux v).metric (X.field v).toFun) D₁ σ₁)
    (hσ₀ : IsFramedBy S₀.datum (X.ball u).arcLink.complement (X.aux u).metric S₀.matrix (X.model u)
      S₀.point (X.aux u).perturbation (unitField (X.aux u).metric (X.field u).toFun) D₀ σ₀)
    {β₁ β₀ : Form} {A : PairPath} {a : ConeManifold m.cone → FormSpace}
    {X₁ : {B // S₁.term.IsCritical B}} {X₀ : {B // S₀.term.IsCritical B}}
    (hβ₁ : β₁ ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation)
    (hβ₀ : β₀ ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
      (X.aux u).perturbation)
    (hX₁ : X₁.1 = toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.bundle
      (β₁ - X.model v))
    (hX₀ : X₀.1 = toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.bundle
      (β₀ - X.model u))
    (ha : (m.family.problem fun _ _ => ()).IsSolution (pieceTimes h.le τ, a))
    (hx : a ∈ QuaternionBundle.Ends.near m.ends (fun | .inl _ => X₁ | .inr _ => X₀))
    (har : ∀ x : ConeManifold m.cone, toQuaternion x.2 ∈ pairSlices X h τ x.1 →
      a x = readPath m.matrix (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2))
        (A - movedModel X h ψ τ) x)
    (hr : (m.family.problem fun _ _ => ()).IsRegular (pieceTimes h.le τ, a))
    {b₁ b₀ : Border PairPath PairPath} {δ : ℤ}
    (hb₁ : (cylinderData (X.ball v).arcLink.complement (X.aux v).metric).IsFraming
      (endOperator (X.ball v).arcLink.complement (X.aux v).metric (X.aux v).perturbation
        (unitField (X.aux v).metric (X.field v).toFun) β₁) b₁)
    (hb₀ : (cylinderData (X.ball u).arcLink.complement (X.aux u).metric).IsFraming
      (endOperator (X.ball u).arcLink.complement (X.aux u).metric (X.aux u).perturbation
        (unitField (X.aux u).metric (X.field u).toFun) β₀) b₀) :
    HasTransportSign (pairSlices X h τ) (pairMetrics X h τ) (pairTerms X v u f τ)
        (movedComplex X h τ) (fun T =>
          (border (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
            (pairTerms X v u f) χ τ A).append (b₁.transport (shift (-T)) (shift T))) b₀ A δ ↔
      δ = (border (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
          (pairTerms X v u f) χ τ A).productSign b₁ * (σ₁ β₁ b₁ * σ₀ β₀ b₀ *
        (frameSign (timesBasis h) *
          (σ (limits (fun _ => S₁.classes ⟦X₁⟧) fun _ => S₀.classes ⟦X₀⟧)).sgn
            (pieceTimes h.le τ, m.iso.field a) ((Q.problem fun _ _ => ()).linearization
              (pieceTimes h.le τ, m.iso.field a)))) := by
  obtain ⟨w, σ', hw, hwe, ho, ht⟩ := hm
  obtain ⟨-, ε₁, ς₁, 𝒮₁, hς₁, h𝒮₁, hσ₁⟩ := hσ₁
  obtain ⟨-, ε₀, ς₀, 𝒮₀, hς₀, h𝒮₀, hσ₀⟩ := hσ₀
  obtain ⟨𝒮⟩ := m.isCobordism.nonempty_bordismSpaces
  have := connectedSpace_slice S₁ S₀
  have := m.connectedSpace
  have hc := m.isCobordism.isClock m.isReadAt₁ m.isReadAt₀
  have hx' := QuaternionBundle.Ends.near_subset m.ends _ hx
  have h1 := m.isFamilyReading.exists_variation m.isCobordism m.isCylindrical hc
    (isRegular_term S₁ S₀) ha hx' har 𝒮
  have h2 := m.isFamilyReading.hasTransportSign_iff m.isCobordism ho m.isCylindrical hc
    S₁.isCarriedFrom.isSphere S₀.isCarriedFrom.isSphere m.isReadAt₁ m.isReadAt₀ S₁.isRegular
    S₀.isRegular hw hwe hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁ hσ₀ (m.isFamilyReading.isPathTermOf m.isCobordism)
    hβ₁ hβ₀ hX₁ hX₀ hx ha.isField har hr h1.2.2 (B := timesBasis h) (fun j => by
      rw [timesBasis, Module.Basis.map_apply, directionBasis, Module.Basis.mk_apply]
      rfl) hb₁ hb₀ (δ := δ)
  have h3 {x} (hx : ∀ k, x k = _) : a ∈ QuaternionBundle.Ends.withLimits m.ends x :=
    (funext hx : x = _) ▸ hx'
  have h4 := ((ht ⟦X₁⟧ ⟦X₀⟧).sgn_eq ha hr (h3 fun k => by rcases k with k | k <;> rfl)
    ((m.field_mem_iff a _ _).2 (h3 fun k => by rcases k with k | k <;> rfl))).trans (one_mul _)
  exact h2.trans (Eq.congr_right (congrArg (_ * ·) (congrArg (_ * ·) (congrArg (_ * ·) h4.symm))))

section Sign

variable {m : PairMember S₁ S₀ h f χ ψ W Q τ} {D₁ : S₁.datum.NormalSigns}
  {D₀ : S₀.datum.NormalSigns} {σ : ∀ x, Q.Signs (W.withLimits x)} (hm : m.IsOrientedBy D₁ D₀ σ)
  (hψ : IsPartition (pieceBall X) (differing v u) ψ)
  (hf : IsFamilyBetween (differing v u) (differing_nonempty h) (pairSlices X h)
    (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u))
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}
  (hσ₁ : IsFramedBy S₁.datum (X.ball v).arcLink.complement (X.aux v).metric S₁.matrix (X.model v)
    S₁.point (X.aux v).perturbation (unitField (X.aux v).metric (X.field v).toFun) D₁ σ₁)
  (hσ₀ : IsFramedBy S₀.datum (X.ball u).arcLink.complement (X.aux u).metric S₀.matrix (X.model u)
    S₀.point (X.aux u).perturbation (unitField (X.aux u).metric (X.field u).toFun) D₀ σ₀)
  {β₁ β₀ : Form} {A : PairPath}
  {o₁ o₀ : Set (Border PairPath PairPath) × Set (Border PairPath PairPath)}
  (hA : IsIsolated (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
    (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.aux u) τ β₁ β₀ A)
  (ho₁ : o₁ ∈ endOrientations (X.aux v) (X.field v) (X.aux v).basepoint ×ˢ
    endOrientations (X.aux v) (X.field v) β₁)
  (ho₀ : o₀ ∈ endOrientations (X.aux u) (X.field u) (X.aux u).basepoint ×ˢ
    endOrientations (X.aux u) (X.field u) β₀)
include hm hψ hf hσ₁ hσ₀ hA ho₁ ho₀

/-- The signs of an isolated solution for all I-orientations, and for the one that the almost
complex structure gives. -/
private theorem IsOrientedBy.hasSign :
    (∀ μ ∈ orientations (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ,
      ∃! δ, HasSign (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.field v) (X.aux u) (X.field u) μ β₁ β₀
        o₁ o₀ τ A δ) ∧
    ∀ {τ₁ τ₀ : Border PairPath PairPath} {δ : ℤ}, τ₁ ∈ o₁.1 → τ₀ ∈ o₀.1 →
      (HasSign (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.field v) (X.aux u) (X.field u)
        (complexOrientation (differing v u) (differing_nonempty h) (pairSlices X h)
          (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (movedComplex X h) (X.aux v)
          (X.field v) (X.aux u) (X.field u) τ₁ τ₀ τ) β₁ β₀ o₁ o₀ τ A δ ↔
      HasProductSign (pairSlices X h τ) (pairMetrics X h τ) (pairTerms X v u f τ)
        (orthogonalStructure (movedComplex X h τ) (pairMetrics X h τ)
          (lower (differing v u) (differing_nonempty h) τ)
          (upper (differing v u) (differing_nonempty h) τ) (X.field v).toFun (X.field u).toFun) A
        {border (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
          (pairTerms X v u f) χ τ A} o₁.2 o₀.2
        (pointWeight ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card *
          δ)) := by
  obtain ⟨w, σ', hw, hwe, -, -⟩ := hm
  obtain ⟨hv₁, -, -, 𝒮₁, -, h𝒮₁, -⟩ := hσ₁
  obtain ⟨hv₀, -, -, 𝒮₀, -, h𝒮₀, -⟩ := hσ₀
  obtain ⟨𝒮⟩ := m.isCobordism.nonempty_bordismSpaces
  have := connectedSpace_slice S₁ S₀
  have := m.connectedSpace
  have := S₁.compactSpace
  have := S₀.compactSpace
  have h₁ : (X.aux v).IsReadOver (X.field v) S₁.datum S₁.matrix S₁.point D₁.unitForm 𝒮₁ :=
    ⟨S₁.isCarriedFrom.isSphere, S₁.isCarriedFrom.isTermOf, hv₁, h𝒮₁⟩
  have h₀ : (X.aux u).IsReadOver (X.field u) S₀.datum S₀.matrix S₀.point D₀.unitForm 𝒮₀ :=
    ⟨S₀.isCarriedFrom.isSphere, S₀.isCarriedFrom.isTermOf, hv₀, h𝒮₀⟩
  have hc : -lastTime (differing v u) (-τ) ≤ lastTime (differing v u) τ + 1 := by
    obtain ⟨i, hi⟩ := differing_nonempty h
    have h1 := le_lastTime (τ := (τ : P.Crossing → ℝ)) hi
    have h2 := le_lastTime (τ := (-τ : P.Crossing → ℝ)) hi
    rw [Pi.neg_apply] at h2
    linarith
  obtain ⟨-, -, ⟨hβ₁, -⟩, -, ⟨hβ₀, -⟩, -⟩ := hA.1.1
  obtain ⟨a, ha, har, X₁, X₀, hX₁, hX₀, hx⟩ := m.exists_isSolution hf hβ₁ hβ₀ hA.1.2.1
  have hr := (m.isIsolated_iff hf hβ₁ hβ₀ hA.1.2.1 ha (m.mem_between hx) har).1 hA
  have hk := m.isCobordism.isClock m.isReadAt₁ m.isReadAt₀
  have h1 := m.isFamilyReading.exists_variation m.isCobordism m.isCylindrical hk
    (isRegular_term S₁ S₀) ha (QuaternionBundle.Ends.near_subset m.ends _ hx) har 𝒮
  obtain ⟨hb, L, hL, i, -⟩ := IsFamilyReading.exists_isExtension hx ha.isField hr h1.2.2
    (B := timesBasis h) (fun j => by
      rw [timesBasis, Module.Basis.map_apply, directionBasis, Module.Basis.mk_apply]
      rfl) σ'
  have hX (w : PairPath) := m.isStructureOf.isOrbifoldForm_iff (u := w) (fun t x hx => hx.2.1)
    m.isCobordism (.refl _) isLocalDiffeomorphAt_id fun _ => rfl
  have hl : QuaternionBundle.Ends.HasLimits m.ends (QuaternionBundle.Cobordism.bothForms
      (toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.datum.bundle (β₁ - X.model v))
      (toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.datum.bundle (β₀ - X.model u)))
      a := hX₁ ▸ hX₀ ▸ (congrArg (fun B => QuaternionBundle.Ends.HasLimits m.ends B a)
    (funext fun k => by rcases k with k | k <;> rfl)).mp hx
  have hR := isOrbifoldForm_reference_pair X h hψ τ (X.aux v).isAdmissible.2.2.2.2.2.2
    (X.aux u).isAdmissible.2.2.2.2.2.2
  have hP := m.isFamilyReading.isPathTermOf m.isCobordism
  have hS := isSingularCobordism_pair X h hψ τ
  exact ⟨fun μ hμ => m.isFamilyReading.existsUnique_hasSign m.isCobordism hS hX hP m.isCylindrical
    hk hc h₁ h₀ m.isReadAt₁ m.isReadAt₀ hR hA ha.isField har hl S₁.isRegular S₀.isRegular hb hL i
      ho₁ ho₀ hμ, fun hτ₁ hτ₀ => m.isFamilyReading.hasSign_iff m.isCobordism hS hX hP
        m.isCylindrical hk hc h₁ h₀ m.isReadAt₁ m.isReadAt₀ hR hA ha.isField har hl S₁.isRegular
          S₀.isRegular hb hL i ho₁ ho₀ (isOrientation_pair X h τ)
            (fun t x hx hx' => X.complex_isOrthogonal v u h.le _ x hx hx') hw hwe hτ₁ hτ₀⟩

/-- **An isolated solution has exactly one official sign** for a translation of the pieces, for an
I-orientation of the cobordism and orientations of the two limits. -/
theorem IsOrientedBy.existsUnique_hasSign {μ : Set (Border PairPath PairPath)}
    (hμ : μ ∈ orientations (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) (X.aux v) (X.aux u) τ) :
    ∃! δ, HasSign (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
      (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.field v) (X.aux u) (X.field u) μ β₁ β₀
      o₁ o₀ τ A δ :=
  (hm.hasSign hψ hf hσ₁ hσ₀ hA ho₁ ho₀).1 μ hμ

/-- **The official sign of an isolated solution** for a translation of the pieces, for the
orientation that the almost complex structure gives, compares the orientations of the two limits. -/
theorem IsOrientedBy.hasSign_iff {τ₁ τ₀ : Border PairPath PairPath} {δ : ℤ} (hτ₁ : τ₁ ∈ o₁.1)
    (hτ₀ : τ₀ ∈ o₀.1) :
    HasSign (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
        (pairTerms X v u f) (movedModel X h ψ) χ (X.aux v) (X.field v) (X.aux u) (X.field u)
        (complexOrientation (differing v u) (differing_nonempty h) (pairSlices X h)
          (pairMetrics X h) (pairTerms X v u f) (movedModel X h ψ) (movedComplex X h) (X.aux v)
          (X.field v) (X.aux u) (X.field u) τ₁ τ₀ τ) β₁ β₀ o₁ o₀ τ A δ ↔
      HasProductSign (pairSlices X h τ) (pairMetrics X h τ) (pairTerms X v u f τ)
        (orthogonalStructure (movedComplex X h τ) (pairMetrics X h τ)
          (lower (differing v u) (differing_nonempty h) τ)
          (upper (differing v u) (differing_nonempty h) τ) (X.field v).toFun (X.field u).toFun) A
        {border (differing v u) (differing_nonempty h) (pairSlices X h) (pairMetrics X h)
          (pairTerms X v u f) χ τ A} o₁.2 o₀.2
        (pointWeight ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card *
          δ) :=
  (hm.hasSign hψ hf hσ₁ hσ₀ hA ho₁ ho₀).2 hτ₁ hτ₀

end Sign

/-- **The degrees of the limits** of a regular solution add up to the number of translations. -/
theorem IsOrientedBy.degree_add_degree {m : PairMember S₁ S₀ h f χ ψ W Q τ}
    {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns} {σ : ∀ x, Q.Signs (W.withLimits x)}
    (hm : m.IsOrientedBy D₁ D₀ σ) (hD₁ : D₁.Gives (fun s => K₁.degree (S₁.classes s)) S₁.signs)
    (hD₀ : D₀.Gives (fun s => K₀.degree (S₀.classes s)) S₀.signs)
    {a : ConeManifold m.cone → FormSpace} {X₁ : {B // S₁.term.IsCritical B}}
    {X₀ : {B // S₀.term.IsCritical B}}
    (ha : (m.family.problem fun _ _ => ()).IsSolution (pieceTimes h.le τ, a))
    (hx : a ∈ QuaternionBundle.Ends.near m.ends (fun | .inl _ => X₁ | .inr _ => X₀))
    (hr : (m.family.problem fun _ _ => ()).IsRegular (pieceTimes h.le τ, a)) {d : ℕ}
    (hd : d + 1 = (differing v u).card) :
    K₁.degree (S₁.classes ⟦X₁⟧) + K₀.degree (S₀.classes ⟦X₀⟧) = d := by
  obtain ⟨w, σ', -, -, ho, -⟩ := hm
  have h1 := QuaternionBundle.Ends.IsOrientedBy.sum_degree_eq ho m.isCylindrical ha.isField hx hr
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h1
  have h2 := (Module.finrank_eq_card_basis (timesBasis h)).trans (Fintype.card_fin _)
  exact (congrArg₂ (· + ·) (hD₁.degree_inl X₁) (hD₀.degree_inl X₀)).symm.trans (h1.trans
    (congrArg Nat.cast (h2.trans (card_erase_min' h hd))))

end PairMember

end FurtherProofs.SingularCube
