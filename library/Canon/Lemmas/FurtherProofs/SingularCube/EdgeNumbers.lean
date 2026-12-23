/-
The numbers of isolated solutions over the cobordisms of the edges of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CorrespondingSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.UnitSigns
import Canon.Lemmas.FurtherProofs.SingularCube.EdgeRegular
import Canon.Lemmas.FurtherProofs.SingularCube.PairSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.LinearisedSigns

/-!
# Solutions over the cobordisms of the edges of a cube

Along an edge of a cube of resolutions one crossing changes.  The isolated solutions over the
cobordism of the edge have official signs.  They are the regular solutions of an equation over
another orbifold, and their sum is the number of these, counted with the signs of the linearised
equations.

## Main result

* `FurtherProofs.SingularCube.exists_hasSolutionSigns_pair`: **the numbers**.
-/

open Set SingularInstanton TranslationFamily Manifold MeasureTheory Filter
open scoped Quaternion Manifold
open Metric (sphere)
open FurtherProofs.InstantonKnot (readPath lineSign frameSign)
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
  {D₁ : S₁.datum.NormalSigns} {D₀ : S₀.datum.NormalSigns}
  {σ : ∀ x, Q.Signs (W.withLimits x)} {cls₁ : Form → K₁.Generator} {cls₀ : Form → K₀.Generator}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ}

attribute [local instance] PairMember.measurableSpace PairMember.borelSpace

/-- The almost complex structure of pieces which do not move. -/
private theorem movedComplex_zero : movedComplex X h 0 = (X.complex v u h.le).toFun := by
  funext t x
  simp [movedGram, movedTime]

/-- The pieces between neighbouring vertices have no translations up to a common one. -/
private theorem isEmpty_fin (h : u < v) (hvu : (differing v u).card = 1) :
    IsEmpty (Fin ((differing v u).erase ((differing v u).min' (differing_nonempty h))).card) := by
  rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hvu]
  exact Fin.isEmpty

private theorem subsingleton_times (h : u < v) (hvu : (differing v u).card = 1) :
    Subsingleton (Times (changes (embed (raise _ v)) (embed (raise _ u)))) :=
  have := isEmpty_fin h hvu
  (timesBasis h).repr.injective.subsingleton

/-- Signs of limits whose degrees add up to zero cancel. -/
private theorem lineSign_pow_mul {x y : ZMod 2} (hxy : x + y = 0) (a b c : ℤ) :
    (-lineSign) ^ x.val * a * ((-lineSign) ^ y.val * b) * c = a * b * c := by
  obtain rfl : x = y := CharTwo.add_eq_zero.1 hxy
  have h1 : (-lineSign) ^ x.val * (-lineSign) ^ x.val = 1 := by
    rw [← mul_pow, neg_mul_neg]
    obtain h1 | h1 := InstantonKnot.lineSign_eq_one_or <;> simp [h1]
  linear_combination a * b * c * h1

namespace PairMember

variable (m : PairMember S₁ S₀ h f χ ψ W Q 0)

/-- The perturbation of the cobordism of an edge is that of the family. -/
private theorem isPathTermOf_edge (hvu : (differing v u).card = 1)
    (hf : ∀ t, ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement)
      (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u f 0 t B = (X.cobordism v u h.le).perturbation t B) :
    IsPathTermOf m.bundle (X.cobordism v u h.le).complement m.matrix (X.cobordism v u h.le).model
      (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2)) (X.cobordism v u h.le).perturbation
      (m.family.term (pieceTimes h.le 0)) := by
  have hP := m.isFamilyReading.isPathTermOf m.isCobordism
  rw [ZeroMemClass.coe_zero, pairSlices_zero, movedModel_zero] at hP
  obtain ⟨S, -, hS, -⟩ := m.family.exists_perturbation (pieceTimes h.le 0)
  rw [← hS] at hP ⊢
  exact isPathTermOf_perturbation h m.isCobordism_zero (m.isReadAt₁_zero hvu)
    (m.isReadAt₀_zero hvu) hf hP

/-- The sign of an isolated solution over the cobordism of an edge. -/
private theorem IsOrientedBy.hasTransportSign_edge_iff {m : PairMember S₁ S₀ h f χ ψ W Q 0}
    (hm : m.IsOrientedBy D₁ D₀ σ) (hvu : (differing v u).card = 1)
    (hf : ∀ t, ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement)
      (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u f 0 t B = (X.cobordism v u h.le).perturbation t B)
    (hD₁ : D₁.Gives (fun s => K₁.degree (S₁.classes s)) S₁.signs)
    (hD₀ : D₀.Gives (fun s => K₀.degree (S₀.classes s)) S₀.signs)
    (hσ₁ : IsFramedBy S₁.datum (X.ball v).arcLink.complement (X.aux v).metric S₁.matrix (X.model v)
      S₁.point (X.aux v).perturbation (unitField (X.aux v).metric (X.field v).toFun) D₁ σ₁)
    (hσ₀ : IsFramedBy S₀.datum (X.ball u).arcLink.complement (X.aux u).metric S₀.matrix (X.model u)
      S₀.point (X.aux u).perturbation (unitField (X.aux u).metric (X.field u).toFun) D₀ σ₀)
    {β₁ β₀ : Form} {A : PairPath} {a : ConeManifold m.cone → FormSpace}
    {X₁ : {B // S₁.term.IsCritical B}} {X₀ : {B // S₀.term.IsCritical B}} {s : K₁.Generator}
    {t : K₀.Generator} {l : Times (changes (embed (raise _ v)) (embed (raise _ u)))}
    (hs : s = S₁.classes ⟦X₁⟧) (ht : t = S₀.classes ⟦X₀⟧) (hl : l = pieceTimes h.le 0)
    (hβ₁ : β₁ ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation)
    (hβ₀ : β₀ ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
      (X.aux u).perturbation)
    (hX₁ : X₁.1 = toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.bundle
      (β₁ - X.model v))
    (hX₀ : X₀.1 = toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.bundle
      (β₀ - X.model u))
    (ha : (m.family.problem fun _ _ => ()).IsSolution (l, a))
    (hx : a ∈ QuaternionBundle.Ends.near m.ends (fun | .inl _ => X₁ | .inr _ => X₀))
    (har : ∀ q : ConeManifold m.cone, toQuaternion q.2 ∈ (X.cobordism v u h.le).complement q.1 →
      a q = readPath m.matrix (fun q : ConeManifold m.cone => (q.1, toQuaternion q.2))
        (A - (X.cobordism v u h.le).model) q)
    (hr : (m.family.problem fun _ _ => ()).IsRegular (l, a))
    {b₁ b₀ : Border PairPath PairPath} {δ : ℤ}
    (hb₁ : (cylinderData (X.ball v).arcLink.complement (X.aux v).metric).IsFraming
      (endOperator (X.ball v).arcLink.complement (X.aux v).metric (X.aux v).perturbation
        (unitField (X.aux v).metric (X.field v).toFun) β₁) b₁)
    (hb₀ : (cylinderData (X.ball u).arcLink.complement (X.aux u).metric).IsFraming
      (endOperator (X.ball u).arcLink.complement (X.aux u).metric (X.aux u).perturbation
        (unitField (X.aux u).metric (X.field u).toFun) β₀) b₀) :
    HasTransportSign (X.cobordism v u h.le).complement (X.cobordism v u h.le).metric
        (X.cobordism v u h.le).perturbation (X.complex v u h.le).toFun
        (fun T => b₁.transport (shift (-T)) (shift T)) b₀ A δ ↔
      δ = (-lineSign) ^ (K₁.degree s).val * σ₁ β₁ b₁ *
        ((-lineSign) ^ (K₀.degree t).val * σ₀ β₀ b₀) * (σ (limits (fun _ => s) fun _ => t)).sgn
          (l, m.iso.field a) ((Q.problem fun _ _ => ()).linearization (l, m.iso.field a)) := by
  subst hs ht hl
  have := S₁.compactSpace
  have := S₀.compactSpace
  have := K₁.connectedSpace
  have := K₀.connectedSpace
  have := subsingleton_times h hvu
  have hC := m.isCobordism_zero
  have hk₁ := m.isReadAt₁_zero hvu
  have hk₀ := m.isReadAt₀_zero hvu
  rw [lineSign_pow_mul ((hm.degree_add_degree hD₁ hD₀ ha hx hr (d := 0) hvu.symm).trans
    Nat.cast_zero)]
  obtain ⟨w, σ', hw, hwe, ho, ht⟩ := hm
  obtain ⟨-, ε₁, ς₁, 𝒮₁, hς₁, h𝒮₁, hσ₁⟩ := hσ₁
  obtain ⟨-, ε₀, ς₀, 𝒮₀, hς₀, h𝒮₀, hσ₀⟩ := hσ₀
  rw [ZeroMemClass.coe_zero, pairSlices_zero, pairMetrics_zero, movedComplex_zero] at hw
  have h1 := QuaternionBundle.Ends.IsOrientedBy.hasTransportSign_iff_sgn ho m.isCylindrical
    m.isFamilyReading.metric_eq (hC.isClock hk₁ hk₀) hC S₁.isCarriedFrom.isSphere
    S₀.isCarriedFrom.isSphere hk₁ hk₀ S₁.isRegular S₀.isRegular hw hwe hς₁ hς₀ h𝒮₁ h𝒮₀ hσ₁ hσ₀
    (m.isPathTermOf_edge hvu hf) (m.isFamilyReading.term_congr m.isCobordism) hβ₁ hβ₀ hX₁ hX₀ hx
    ha.isField har hr hb₁ hb₀ (τ := δ)
  have hx' := QuaternionBundle.Ends.near_subset m.ends _ hx
  have h3 {x} (hx : ∀ k, x k = _) : a ∈ QuaternionBundle.Ends.withLimits m.ends x :=
    (funext hx : x = _) ▸ hx'
  have h4 := ((ht ⟦X₁⟧ ⟦X₀⟧).sgn_eq ha hr (h3 fun k => by rcases k with k | k <;> rfl)
    ((m.field_mem_iff a _ _).2 (h3 fun k => by rcases k with k | k <;> rfl))).trans (one_mul _)
  exact h1.trans (Eq.congr_right (congrArg (_ * ·) h4.symm))

end PairMember

omit [T2Space M] in
/-- Solutions of a family in other coordinates of the parameters. -/
private theorem isSolution_comp_iff {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (Q : Family F Λ) (e : Λ' ≃L[ℝ] Λ)
    (z : Λ' × (M → FormSpace)) : ((Q.comp e.contDiff).problem fun _ _ => ()).IsSolution z ↔
      (Q.problem fun _ _ => ()).IsSolution (e z.1, z.2) :=
  Problem.isSolution_change_iff (P := Q.problem fun _ _ => ()) e (.refl ℝ Unit)

omit [T2Space M] in
private theorem isRegular_comp_iff {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (Q : Family F Λ) (e : Λ' ≃L[ℝ] Λ)
    (z : Λ' × (M → FormSpace)) : ((Q.comp e.contDiff).problem fun _ _ => ()).IsRegular z ↔
      (Q.problem fun _ _ => ()).IsRegular (e z.1, z.2) :=
  Problem.isRegular_change_iff (P := Q.problem fun _ _ => ()) e (.refl ℝ Unit)

/-- The solutions over the cobordism are counted like those of the family. -/
private theorem isCounted_comp (m : PairMember S₁ S₀ h f χ ψ W Q 0)
    (e : Unit ≃L[ℝ] Times (changes (embed (raise _ v)) (embed (raise _ u))))
    (s : S₁.datum.CriticalClass) (t : S₀.datum.CriticalClass)
    (hQ : (Q.problem fun _ _ => ()).IsCounted
      {z | z.2 ∈ W.withLimits (limits (fun _ => S₁.classes s) fun _ => S₀.classes t)} fun z =>
        (σ (limits (fun _ => S₁.classes s) fun _ => S₀.classes t)).sgn z
          ((Q.problem fun _ _ => ()).linearization z)) :
    ((m.family.comp e.contDiff).problem fun _ _ => ()).IsCounted
        {z | z.2 ∈ m.ends.between (fun _ => s) fun _ => t} (fun z =>
          (σ (limits (fun _ => S₁.classes s) fun _ => S₀.classes t)).sgn (e z.1, m.iso.field z.2)
            ((Q.problem fun _ _ => ()).linearization (e z.1, m.iso.field z.2))) ∧
      ((m.family.comp e.contDiff).problem fun _ _ => ()).count
        {z | z.2 ∈ m.ends.between (fun _ => s) fun _ => t} (fun z =>
          (σ (limits (fun _ => S₁.classes s) fun _ => S₀.classes t)).sgn (e z.1, m.iso.field z.2)
            ((Q.problem fun _ _ => ()).linearization (e z.1, m.iso.field z.2))) =
        (Q.problem fun _ _ => ()).number
          {z | z.2 ∈ W.withLimits (limits (fun _ => S₁.classes s) fun _ => S₀.classes t)}
            (σ (limits (fun _ => S₁.classes s) fun _ => S₀.classes t)).sgn :=
  hQ.of_equiv e.toEquiv m.iso.field
    (fun z => and_congr ((m.iso.isSolution_iff _ _).trans (isSolution_comp_iff _ e z).symm)
      (m.field_mem_iff _ _ _))
    (fun z hz => (m.iso.isRegular_iff ((isSolution_comp_iff _ e z).1 hz.1)).trans
      (isRegular_comp_iff _ e z).symm) m.iso.isGaugeEquivalent_iff

/-- **The signs of the isolated solutions** over the cobordism of an edge. -/
theorem exists_hasSolutionSigns_pair (hvu : (differing v u).card = 1)
    {m : PairMember S₁ S₀ h f χ ψ W Q 0} (hm : m.IsOrientedBy D₁ D₀ σ)
    (hf : ∀ t, ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement)
      (fun s => (X.aux s).metric) X.model v u 0 t,
        pairTerms X v u f 0 t B = (X.cobordism v u h.le).perturbation t B)
    (hQ : ∀ x, (Q.problem fun _ _ => ()).IsCounted {z | z.2 ∈ W.withLimits x}
      fun z => (σ x).sgn z ((Q.problem fun _ _ => ()).linearization z))
    (hD₁ : D₁.Gives (fun s => K₁.degree (S₁.classes s)) S₁.signs)
    (hD₀ : D₀.Gives (fun s => K₀.degree (S₀.classes s)) S₀.signs)
    (hcls₁ : ∀ β ∈ criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation, ∀ Y : {B // S₁.term.IsCritical B},
        Y.1 = toForm (X.ball v).arcLink.complement S₁.matrix S₁.point S₁.bundle (β - X.model v) →
          cls₁ β = S₁.classes ⟦Y⟧)
    (hcls₀ : ∀ β ∈ criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
      (X.aux u).perturbation, ∀ Y : {B // S₀.term.IsCritical B},
        Y.1 = toForm (X.ball u).arcLink.complement S₀.matrix S₀.point S₀.bundle (β - X.model u) →
          cls₀ β = S₀.classes ⟦Y⟧)
    (hσ₁ : IsFramedBy S₁.datum (X.ball v).arcLink.complement (X.aux v).metric S₁.matrix (X.model v)
      S₁.point (X.aux v).perturbation (unitField (X.aux v).metric (X.field v).toFun) D₁ σ₁)
    (hσ₀ : IsFramedBy S₀.datum (X.ball u).arcLink.complement (X.aux u).metric S₀.matrix (X.model u)
      S₀.point (X.aux u).perturbation (unitField (X.aux u).metric (X.field u).toFun) D₀ σ₀) :
    ∃ ε, HasSolutionSigns (X.cobordism v u h.le) (X.complex v u h.le) cls₁ cls₀
      (fun β b => (-lineSign) ^ (K₁.degree (cls₁ β)).val * σ₁ β b)
      (fun β b => (-lineSign) ^ (K₀.degree (cls₀ β)).val * σ₀ β b) ε fun s t =>
        frameSign (timesBasis h) *
          (Q.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits (limits (fun _ => s) fun _ => t)}
            (σ (limits (fun _ => s) fun _ => t)).sgn := by
  have := S₁.compactSpace
  have := S₀.compactSpace
  have := K₁.connectedSpace
  have := K₀.connectedSpace
  have := isEmpty_fin h hvu
  have := subsingleton_times h hvu
  have hF := m.isFamilyReading
  have hD := m.isStructureOf
  have h₁ := S₁.isCarriedFrom
  have h₀ := S₀.isCarriedFrom
  rw [ZeroMemClass.coe_zero, movedSurface_zero, pairMetrics_zero] at hD
  obtain ⟨T₁, -, hT₁⟩ := h₁.isSphere.exists_sliceTerm_of_isTame S₁.mem_regular
    (X.cobordism_isTame v u h.le).1
  obtain ⟨T₀, -, hT₀⟩ := h₀.isSphere.exists_sliceTerm_of_isTame S₀.mem_regular
    (X.cobordism_isTame v u h.le).2
  let e : Unit ≃L[ℝ] Times (changes (embed (raise _ v)) (embed (raise _ u))) :=
    (0 : Unit ≃ₗ[ℝ] Times (changes (embed (raise _ v)) (embed (raise _ u)))).toContinuousLinearEquiv
  have he : e () = pieceTimes h.le 0 := Subsingleton.elim _ _
  have h2 (s t) := isCounted_comp m e s t (hQ _)
  have h1 := CobordismData.exists_hasFieldSigns (c := X.cobordism v u h.le)
    (j := X.complex v u h.le) m.isCobordism_zero h₁.isSphere h₀.isSphere (m.isReadAt₁_zero hvu)
    (m.isReadAt₀_zero hvu) h₁.isTermOf h₀.isTermOf (Q := m.family.comp e.contDiff)
    ((congrArg m.family.metric he).trans hF.metric_eq) (m.isCylindrical.comp e.contDiff)
    (by
      have h3 := m.isPathTermOf_edge hvu hf
      rwa [← he] at h3)
    (fun A A' hA hA' z hz => by
      have h3 := hF.term_congr m.isCobordism hA hA' hz
      rwa [← he] at h3) hD
    (cls₁ := fun β => S₁.classes.symm (cls₁ β)) (cls₀ := fun β => S₀.classes.symm (cls₀ β))
    (fun β hβ Y hY => S₁.classes.symm_apply_eq.2 (hcls₁ β hβ Y hY))
    (fun β hβ Y hY => S₀.classes.symm_apply_eq.2 (hcls₀ β hβ Y hY)) (h₁.isSphere.isTermOf hT₁)
    (h₀.isSphere.isTermOf hT₀)
    (σ₁ := fun β b => (-lineSign) ^ (K₁.degree (cls₁ β)).val * σ₁ β b)
    (σ₀ := fun β b => (-lineSign) ^ (K₀.degree (cls₀ β)).val * σ₀ β b)
    (fun s t => (h2 s t).1)
    (fun s t z hz hz' => by
      have h3 := (isSolution_comp_iff _ e z).1 hz.1
      exact Int.isUnit_iff_abs_eq.2 (Family.Signs.abs_sgn_eq_one _ ((m.field_mem_iff _ _ _).2 hz.2)
        ((m.iso.isSolution_iff _ _).2 h3).isField
          ((m.iso.isRegular_iff h3).2 ((isRegular_comp_iff _ e z).1 hz'))))
    fun {β₁ β₀ A a b₁ b₀ τ X₁ X₀} hβ₁ hβ₀ hX₁ hX₀ hA ha hz hz' hb₁ hb₀ => by
      exact (X.complex_isOrthogonal v u h.le).isOrthogonalPart.hasTransportSign_iff.trans
        ((hm.hasTransportSign_edge_iff hvu hf hD₁ hD₀ hσ₁ hσ₀ (hcls₁ β₁ hβ₁ X₁ hX₁)
          (hcls₀ β₀ hβ₀ X₀ hX₀) he hβ₁ hβ₀ hX₁ hX₀ ((isSolution_comp_iff _ e _).1 hz.1) ha hA
          ((isRegular_comp_iff _ e _).1 hz') hb₁ hb₀).trans (Eq.congr_right (congrArg₂ (fun s t =>
            _ * (σ (limits (fun _ => s) fun _ => t)).sgn _ _) (S₁.classes.apply_symm_apply _).symm
              (S₀.classes.apply_symm_apply _).symm)))
  obtain ⟨ε, hε⟩ := h1
  refine ⟨ε, fun s t => ?_, hε.isUnit, hε.hasTransportSign_iff, fun s t => ?_⟩ <;>
    obtain ⟨s, rfl⟩ := S₁.classes.surjective s <;> obtain ⟨t, rfl⟩ := S₀.classes.surjective t
  · simpa only [Equiv.symm_apply_eq] using hε.finite s t
  · rw [frameSign_of_isEmpty, one_mul]
    refine (h2 s t).2.symm.trans ((hε.eq_sum s t).trans ?_)
    simp only [Equiv.symm_apply_eq]

end FurtherProofs.SingularCube
