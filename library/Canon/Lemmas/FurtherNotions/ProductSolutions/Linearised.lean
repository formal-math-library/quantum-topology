/-
The linearised equation of anti-self-duality over the product cobordism.
-/
import Canon.Lemmas.FurtherNotions.HopfInstanton.UnperturbedData
import Canon.Lemmas.FurtherNotions.ProductSolutions.Solutions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.SingularCobordism.Deformation

/-!
# The product cobordism is regular

Over the product cobordism of a link with an arc the linearised equation of anti-self-duality is the
closure of its restriction to the smooth sections away from the link and the arc.  If the curvature
term of the cylinder is not negative, then it is onto at all solutions.  This is the case for the
Hopf link with its round metric.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isClosure_cobordismOperator`: the linearised equation.
* `FurtherNotions.HopfInstanton.isTransverse_productCobordism`: unperturbed auxiliary data.
* `FurtherNotions.HopfInstanton.isTransverse_roundData`: **the Hopf link**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton Manifold MeasureTheory
open SingularInstanton.SobolevData (IsClosure)
open FurtherProofs.InstantonKnot (IsSmoothOver component consForm readPair readPath
  readPath_productGram readValue)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

/-- Operators between Banach spaces which are onto. -/
theorem SingularInstanton.SobolevData.IsClosure.surjOn {S : SobolevData} {ε : ℝ} {E Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace E] {A : S.SquareSpace S.norm ε Y}
    {B : S.SquareSpace S.valueNorm ε Z} {i : E →L[ℝ] Y} {D : PairPath → PairPath} {L : E →L[ℝ] Z}
    (h : IsClosure A B i D L) (hL : Function.Surjective L) :
    SurjOn (S.extend D ε) (S.domain D ε) (S.values ε) := fun w hw => by
  obtain ⟨x, hx⟩ := hL (B.equiv ⟨w, B.mem_space_iff.2 hw⟩)
  rw [h.domain_eq]
  refine ⟨A.equiv.symm (i x), SobolevData.mem_unknowns_iff.2 ⟨x, A.is_symm _⟩, ?_⟩
  have h1 := h.extend_eq (A.is_symm (i x))
  rw [hx] at h1
  exact h1.symm.trans (B.is_equiv _)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- **The linearised equation** is elliptic. -/
theorem QuaternionBundle.exists_norm_le_deformationOperator [T2Space X] [MeasurableSpace X]
    [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {A : X → FormSpace} {K : ℝ}
    (hK : F.imaginaryForms.IsCurvatureBound K) (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) : ∃ C : ℝ, ∀ J,
      ‖J‖ ≤ C * (‖F.imaginaryForms.jetValue J‖ + ‖F.deformationOperator hA hb J‖) := by
  obtain ⟨L, hL⟩ : ∃ L, F.deformationOperator hA hb =
      F.imaginaryForms.diracOperator InstantonKnot.imaginarySymbol L := ⟨_, rfl⟩
  refine ⟨1 + (1 + 4 ^ 2 * K + ‖L‖), fun J => ?_⟩
  have h1 := isParallelSymbol_imaginarySymbol.norm_le_diracOperator
    InstantonKnot.isDiracSymbol_imaginarySymbol hK L J
  have h2 : 0 ≤ 1 + 4 ^ 2 * K + ‖L‖ := by
    have := hK.nonneg
    positivity
  rw [hL]
  push_cast at h1
  nlinarith [norm_nonneg (F.imaginaryForms.jetValue J), mul_nonneg h2
    (norm_nonneg (F.imaginaryForms.diracOperator InstantonKnot.imaginarySymbol L J))]

variable {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {r : X → ℍ[ℝ]} {B : ℝ × X → FormSpace} {A u : PairPath} {p : ℝ × X}

/-- **The linearised equation** over the product cobordism without perturbation. -/
theorem IsSphere.deformation_readPath (h : IsSphere V G A₀ R F r)
    (hA : ∀ p : ℝ × X, r p.2 ∈ V → B p = readPath (fun _ x => productGram (R x)) (Prod.map id r)
      (A - fun _ => (0, A₀)) p)
    {P : ℝ → Form → Form} (hP : ∀ t C k x, P t C k x = 0)
    (hu : ∀ ν, IsSmoothOver (fun _ => V) (component u ν)) (hp : r p.2 ∈ V) :
    F.cylinder.deformation B (readPath (fun _ x => productGram (R x)) (Prod.map id r) u) p =
      consForm 3 ℍ[ℝ] (readPair R r
        (cobordismOperator (fun _ => V) (fun _ x => productGram (G x)) P A u p.1) p.2) := by
  have h1 := h.isCobordismReading_cylinder.deformation_readPath (y := lift p) hu
    (A - fun _ => (0, A₀)) (by rwa [Function.comp_apply, proj_lift])
  have h4 : readPath (fun _ x => productGram (R x)) (Prod.map id r ∘ proj) (A - fun _ => (0, A₀))
      (lift (I := 𝓘(ℝ, ℝ).prod I) p) = B p :=
    (congrArg (readPath (fun _ x => productGram (R x)) (Prod.map id r) (A - fun _ => (0, A₀)))
      (proj_lift p)).trans (hA p hp).symm
  have h2 : readPath (fun _ x => productGram (R x)) (Prod.map id r ∘ proj) u
      (lift (I := 𝓘(ℝ, ℝ).prod I) p) =
        readPath (fun _ x => productGram (R x)) (Prod.map id r) u p :=
    congrArg (readPath (fun _ x => productGram (R x)) (Prod.map id r) u) (proj_lift p)
  have h3 (w : PairPath) : readValue (fun _ x => productGram (R x)) (Prod.map id r ∘ proj) w
      (lift (I := 𝓘(ℝ, ℝ).prod I) p) = consForm 3 ℍ[ℝ] (readPair R r (w p.1) p.2) :=
    (congrArg (readValue (fun _ x => productGram (R x)) (Prod.map id r) w) (proj_lift p)).trans
      (PiLp.ext (Fin.cases rfl fun _ => one_smul ℝ _))
  rw [InstantonKnot.QuaternionBundle.deformation_eq, h4, h2, add_sub_cancel, h3] at h1
  rw [QuaternionBundle.deformation_eq]
  refine h1.trans (congrArg (consForm 3 ℍ[ℝ]) ?_)
  simp only [readPair, InstantonKnot.readForm, cobordismOperator, SingularInstanton.restrict,
    indicator_of_mem hp, hP, deriv_const, add_zero]

end Operator

/-- **The linearised equation** at an instanton is onto if the curvature term is not negative. -/
theorem SliceTerm.IsInstanton.surjective_deformationOperator {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type}
    [TopologicalSpace N] [OrbifoldSpace I N] [IsNearlyDouble I N] [T2Space N] [CompactSpace N]
    [SecondCountableTopology N] [ConnectedSpace N] [MeasurableSpace N] [BorelSpace N]
    {T : MetricFrame I N 3} {F : QuaternionBundle T} {c : ℝ}
    (hT : T.cylinder.cover.HasPositiveTerm c) (hc : 0 ≤ c) (hS : (0 : SliceTerm F).IsRegular)
    {B : ℝ × N → FormSpace} (hB : (0 : SliceTerm F).IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K) :
    Function.Surjective (F.cylinder.deformationOperator hB.isConnection hb) := by
  obtain ⟨D, hD⟩ := T.exists_isSobolevPiece_cylinder
  have hC := F.cylinder.imaginaryForms.isEmbedded hD
  have h1 := hB.surjective_sliceDeriv hS hb hC fun ψ hψ _ =>
    hB.toIsSolutionOn.eq_zero_of_isObstruction hT hc hψ
  refine Eq.mp (congrArg (fun L => Function.Surjective (DFunLike.coe L)) ?_) h1
  refine MetricBundle.jets_ext fun J u hJ => Lp.ext ?_
  filter_upwards [Perturbation.toForm_sliceDeriv (P := (0 : SliceTerm F).line) hB.isConnection hb hC
    hJ, QuaternionBundle.toForm_deformationOperator hB.isConnection hb hJ] with x h2 h3
  refine InstantonKnot.toForm.injective (h2.trans (Eq.trans ?_ h3.symm))
  rw [line_deriv, add_eq_left]
  exact map_zero (InstantonKnot.headForm 3 ℍ[ℝ])

namespace IsSphere

open InstantonKnot (ImaginaryForm imaginaryPair)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {B : ℝ × N.Slice → FormSpace} {A : PairPath} {P : ℝ → Form → Form}

/-- The linearised equation on the smooth sections with compact support. -/
private theorem ae_deformationOperator (h : IsSphere V G A₀ R N.bundle r)
    (hB : N.bundle.cylinder.IsConnection B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hA : ∀ p : ℝ × N.Slice, r p.2 ∈ V → B p = readPath (fun _ x => productGram (R x))
      (Prod.map id r) (A - fun _ => (0, A₀)) p)
    (hP : ∀ t C k x, P t C k x = 0) {φ : PairPath}
    (hφ : φ ∈ (cylinderData V G).testSections) {J : N.bundle.cylinder.imaginaryForms.jets}
    {u : ℝ × N.Slice → ImaginaryForm 4} (hJ : N.bundle.cylinder.imaginaryForms.IsJet J.1 u)
    (hu : ∀ p, (imaginaryPair (u p)).1 = readPair R r (φ p.1) p.2) :
    ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (N.bundle.cylinder.deformationOperator hB hb J p)).1 =
        readPair R r (cobordismOperator (fun _ => V) (fun _ x => productGram (G x)) P A φ p.1)
          p.2 := by
  have h1 : (fun p => InstantonKnot.toForm (u p)) =
      readPath (fun _ x => productGram (R x)) (Prod.map id r) φ :=
    funext fun p => ((LinearIsometryEquiv.symm_apply_eq _).1 (hu p)).trans
      (readPath_productGram R r φ p).symm
  have h2 := h.contDiffOn_of_mem_testSections hφ
  filter_upwards [QuaternionBundle.toForm_deformationOperator hB hb hJ, h.ae_mem] with p hp hpV
  rw [h1, h.deformation_readPath hA hP (Fin.cases h2.1 h2.2) hpV] at hp
  exact (LinearIsometryEquiv.symm_apply_eq _).2 hp

/-- **The linearised equation** over the product cobordism is the closure of its restriction to the
smooth sections with compact support away from the link and the arc. -/
theorem isClosure_cobordismOperator (h : IsSphere V G A₀ R N.bundle r)
    {S : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) 0
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hS : ∀ u ∈ S.space, ∀ y, S.Is u y ↔ ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (0 * p.1) • readPair R r (ofClass u p.1) p.2)
    (hB : N.bundle.cylinder.IsConnection B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hA : ∀ p : ℝ × N.Slice, r p.2 ∈ V → B p = readPath (fun _ x => productGram (R x))
      (Prod.map id r) (A - fun _ => (0, A₀)) p)
    (hP : ∀ t C k x, P t C k x = 0) :
    IsClosure S S N.bundle.cylinder.imaginaryForms.jetValue
      (cobordismOperator (fun _ => V) (fun _ x => productGram (G x)) P A)
      (N.bundle.cylinder.deformationOperator hB hb) where
  injective := N.bundle.cylinder.imaginaryForms.injective_jetValue
  exists_norm_le := by
    obtain ⟨K, hK⟩ : ∃ K, N.bundle.cylinder.imaginaryForms.IsCurvatureBound K :=
      MetricBundle.exists_isCurvatureBound_of_translate fun c =>
        (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _
    exact QuaternionBundle.exists_norm_le_deformationOperator hK hB hb
  exists_test {φ} hφ := by
    refine (h.exists_isSmooth_readPair hφ).elim fun u hu => ?_
    have hw : N.bundle.cylinder.imaginaryForms.IsSmooth fun p => imaginaryPair.symm (u p) :=
      (IsParallel.symm N.bundle.isParallel_imaginaryPair).isSmooth hu.1
    refine (hw.exists_isJet (hu.2.1.comp_left (map_zero _))).elim fun J hJ => ?_
    have h1 (t : ℝ) (x) (hx : x ∉ V) : (φ t).1 x = 0 ∧ ∀ a, (φ t).2 a x = 0 := by
      obtain ⟨-, -, -, K, -, hKV, hK⟩ := hφ
      exact hK t x fun h1 => hx (hKV _ h1)
    have h2 : ∀ᵐ p ∂N.frame.cylinder.volume,
        (imaginaryPair (N.bundle.cylinder.imaginaryForms.jetValue J p)).1 =
          Real.exp (0 * p.1) • readPair R r (φ p.1) p.2 := by
      have h2 : N.bundle.cylinder.imaginaryForms.jetValue J =ᵐ[N.frame.cylinder.volume]
          fun p => imaginaryPair.symm (u p) := hJ.fst_ae_eq
      filter_upwards [h2] with p hp
      rw [hp, imaginaryPair.apply_symm_apply, zero_mul, Real.exp_zero, one_smul]
      exact hu.2.2 p
    have h3 : ∀ᵐ p ∂N.frame.cylinder.volume,
        (imaginaryPair (N.bundle.cylinder.deformationOperator hB hb J p)).1 =
          Real.exp (0 * p.1) • readPair R r (cobordismOperator (fun _ => V)
            (fun _ x => productGram (G x)) P A φ p.1) p.2 := by
      filter_upwards [h.ae_deformationOperator hB hb hA hP hφ hJ fun p =>
        (congrArg Subtype.val (imaginaryPair.apply_symm_apply (u p))).trans (hu.2.2 p)] with p hp
      rw [hp, zero_mul, Real.exp_zero, one_smul]
    exact ⟨J, h.is_toClass hS h1 h2, h.is_toClass hS (fun t x hx =>
      ⟨indicator_of_notMem hx _, fun a => indicator_of_notMem hx _⟩) h3⟩
  dense := h.dense_jets hS

/-- **The linearised equation** at an instanton over the product cobordism is onto. -/
theorem surjOn_cobordismOperator [ConnectedSpace N.Slice] {c : ℝ}
    (h : IsSphere V G A₀ R N.bundle r) (hG : ∀ x ∈ V, (G x).PosDef)
    (hT : N.frame.cylinder.cover.HasPositiveTerm c) (hc : 0 ≤ c)
    (hS : (0 : SliceTerm N.bundle).IsRegular) (hB : (0 : SliceTerm N.bundle).IsInstanton B)
    (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (hA : ∀ p : ℝ × N.Slice, r p.2 ∈ V → B p = readPath (fun _ x => productGram (R x))
      (Prod.map id r) (A - fun _ => (0, A₀)) p)
    (hP : ∀ t C k x, P t C k x = 0) :
    let S := cobordismSpaces (fun _ => V) fun _ x => productGram (G x)
    let D := cobordismOperator (fun _ => V) (fun _ x => productGram (G x)) P A
    SurjOn (S.extend D 0) (S.domain D 0) (S.values 0) := by
  intro S D
  have he : S.IsEquivalent (cylinderData V G) :=
    EndFraming.isEquivalent_cobordismSpaces (G := fun x => productGram (G x)) hG fun _ _ => rfl
  have h0 : ∀ φ ∈ S.testSections, ∀ p, toQuaternion p.2 ∉ S.slice p.1 → valueAt (D φ) p = 0 :=
    fun _ _ _ => EndFraming.valueAt_cobordismOperator
  rw [he.extend_eq (fun _ _ => rfl) h0, he.domain_eq (fun _ _ => rfl) h0, he.values_eq]
  obtain ⟨Q, hQ⟩ := h.exists_squareSpace 0
  exact (h.isClosure_cobordismOperator hQ hB.isConnection hb hA hP).surjOn
    (hB.surjective_deformationOperator hT hc hS hb)

end IsSphere

end FurtherProofs.Orbifold

namespace FurtherNotions.HopfInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}
  {R : Gram} {ζ : SimpleFunction} {T : FurtherProofs.Orbifold.MetricFrame (𝓡 3) (ConeSphere ζ) 3}
  {F : FurtherProofs.Orbifold.QuaternionBundle T} {c : ℝ}

/-- **The product cobordism** of unperturbed auxiliary data is regular if the curvature term of the
cylinder is not negative. -/
theorem isTransverse_productCobordism (a : AuxData Γ M) (h0 : a.perturbation = fun _ => 0)
    (hζ : IsDefiningFunction Γ ζ.toFun) {g : ConeMetric ζ} (hg : g.gram = a.metric)
    (h : IsSphere Γ.complement a.metric M R F fun x : ConeSphere ζ => x.1)
    (hT : T.cylinder.cover.HasPositiveTerm c) (hc : 0 ≤ c) : a.productCobordism.IsTransverse := by
  intro β₁ h₁ β₀ h₀ A hA
  let _ : MeasurableSpace (ConeSphere ζ) := borel _
  have _ : BorelSpace (ConeSphere ζ) := ⟨rfl⟩
  obtain ⟨hB, hb⟩ := isInstanton_toPath a h0 hζ hg h h₁.1 h₀.1 hA
  let N : SliceDatum (𝓡 3) := { Slice := ConeSphere ζ, frame := T, bundle := F, term := 0 }
  have hN : IsSphere Γ.complement a.metric M R N.bundle fun x : N.Slice => x.1 := h
  have hS : (0 : SliceTerm F).IsRegular := h.isRegular (f := fun _ => 0)
    (h.isTermOf fun B _ => rfl) fun β hβ => h0 ▸ (a.isAdmissible.1 β (h0 ▸ hβ)).1
  rw [a.complement_productCobordism]
  refine hN.surjOn_cobordismOperator
    (fun _ => GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric a.isAdmissible.2.2.1) hT hc hS hB
      hb (fun p hp => toPath_apply _ hp) fun t C k x => ?_
  obtain ⟨s, hs⟩ := exists_endPerturbation_eq Γ a.metric a.perturbation t
  refine (hs C k x).trans ?_
  rw [h0, variation_const Γ.isClosed_singularSet.isOpen_compl Γ.complement_eq_inter 0 C]
  simp [starTwo]

/-- **The product cobordism of the Hopf link** with its arc is regular. -/
theorem isTransverse_roundData : roundData.productCobordism.IsTransverse := by
  obtain ⟨ζ, hζ, g, hg⟩ := isOrbifoldMetric_roundGram.exists_coneMetric
  obtain ⟨T, F, h⟩ := DoubleCover.exists_isSphere g (hg ▸ isOrbifoldMetric_roundGram)
    isSingularModel_hopfModel
  rw [hg] at h
  exact isTransverse_productCobordism roundData rfl hζ hg h (hasPositiveTerm_of_isSphere h)
    (by norm_num)

end FurtherNotions.HopfInstanton
