/-
Locally constant central gauge transformations of a trivial surface bundle act trivially on the
Chern–Simons lines.
-/
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.Geometry.Manifold.ChainLocallyConstant

/-!
# Locally constant central gauge transformations on trivial bundles

A locally constant central gauge transformation fixes every connection. On a bundle with a
section it acts trivially on the line of every connection: for the connection of the section two
classifying maps over constant maps of bases are joined by a path whose map of bases factors
through the values of the constant, so its phase is one, and along the segment to any other
connection the phases at the two ends agree.

## Main results

* `ChernSimons.SurfaceBundle.IsLocallyConstantCentral.isPullback`
* `ChernSimons.actsTrivially_of_section`
-/

open Bundle MulOpposite Manifold Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B] [IsManifold IB ∞ B]

omit [IsManifold IQ ∞ Q.E] in
/-- The map `q ↦ e · τ q` into a bundle with connection classifies the connection of a group
coordinate `τ`. -/
theorem orbit_mem_connectionMaps {hP : P.IsSmooth IB I IP}
    {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hΘ : P.IsConnection I IP hP Θ)
    {τ : Q.E → G} (hτ : ContMDiff IQ I ∞ τ) (hτg : ∀ (g : G) q, τ (op g • q) = τ q * g) (e : P.E) :
    (fun q => op (τ q) • e) ∈ connectionMaps Θ (trivializationForm I IQ τ) := by
  refine ⟨hP.contMDiff_smul.comp (contMDiff_const.prodMk hτ), fun g q => ?_, fun q => ?_⟩
  · show op (τ (op g • q)) • e = op g • op (τ q) • e
    rw [hτg, op_mul, mul_smul]
  · refine ContinuousLinearMap.ext fun v => ?_
    refine Eq.trans ?_ (trivializationForm_apply hτ q v).symm
    refine Eq.trans ?_ (hΘ.apply_mfderiv_orbit e (τ q) (mfderiv IQ I τ q v))
    exact congrArg (Θ _) (mfderiv_comp_apply_of_eq (g := fun z : G => op z • e) (f := τ) q
      ((hP.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp)) rfl v)

omit [IsManifold IP ∞ P.E] [IsManifold IQ ∞ Q.E] in
/-- A map of bundles compatible with two group coordinates pulls the connection of one back to
that of the other. -/
theorem mem_connectionMaps_trivializationForm {τ : Q.E → G} {σ : P.E → G}
    (hσ : ContMDiff IP I ∞ σ) {ψ : Q.E → P.E} (hψ : ContMDiff IQ IP ∞ ψ)
    (hψg : ∀ (g : G) q, ψ (op g • q) = op g • ψ q) (hστ : ∀ q, σ (ψ q) = τ q) :
    ψ ∈ connectionMaps (trivializationForm I IP σ) (trivializationForm I IQ τ) := by
  refine ⟨hψ, hψg, fun q => ContinuousLinearMap.ext fun v => ?_⟩
  have hF : MDifferentiable IP I (fun y => (σ (ψ q))⁻¹ * σ y) :=
    (contMDiff_const.mul hσ).mdifferentiable (by simp)
  have h := mfderiv_comp_apply_of_eq (g := fun y => (σ (ψ q))⁻¹ * σ y) (f := ψ) q (hF _)
    (hψ.mdifferentiableAt (by simp)) rfl v
  have e : ((fun y => (σ (ψ q))⁻¹ * σ y) ∘ ψ) = fun y => (τ q)⁻¹ * τ y := by
    funext y
    simp only [Function.comp_apply, hστ]
  rw [e] at h
  exact h.symm

end PrincipalBundle

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {P : SurfaceBundle I G} {φ : P.Gauge}

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] in
/-- Conjugation by a central element is the identity on the Lie algebra. -/
theorem adjoint_inv_apply_of_mem_center {c : G} (hc : c ∈ Subgroup.center G)
    (v : GroupLieAlgebra I G) : LieGroup.adjoint I G c⁻¹ v = v := by
  have h : (fun h : G => c⁻¹ * h * c⁻¹⁻¹) = id := funext fun h => by
    rw [Subgroup.mem_center_iff.1 (inv_mem hc) h |>.symm, mul_assoc, inv_inv, inv_mul_cancel,
      mul_one, id_eq]
  show mfderiv I I (fun h : G => c⁻¹ * h * c⁻¹⁻¹) 1 v = v
  rw [h, mfderiv_id]
  rfl

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] in
/-- A locally constant central gauge transformation pulls every connection back to itself. -/
theorem SurfaceBundle.IsLocallyConstantCentral.mem_connectionMaps
    (hφ : P.IsLocallyConstantCentral φ) (A : P.Connection) :
    (φ.toDiffeomorph : P.bundle.E → P.bundle.E) ∈ PrincipalBundle.connectionMaps A.1 A.1 := by
  obtain ⟨c, hc, hφc⟩ := hφ
  refine ⟨φ.toDiffeomorph.contMDiff, φ.map_smul, fun q => ContinuousLinearMap.ext fun v => ?_⟩
  have he : (φ.toDiffeomorph : P.bundle.E → P.bundle.E) =ᶠ[𝓝 q]
      fun p => op (c (P.bundle.proj q)) • p := by
    filter_upwards [(P.bundle.continuous_proj.tendsto q).eventually
      (c.isLocallyConstant.eventually_eq (P.bundle.proj q))] with p hp
    rw [hφc]
    exact congrArg (fun g => op g • p) hp
  rw [ContinuousLinearMap.comp_apply, he.mfderiv_eq]
  refine (PrincipalBundle.form_apply_congr A.1 (hφc q) _).trans ?_
  exact (A.2.equivariant (c (P.bundle.proj q)) q v).trans
    (adjoint_inv_apply_of_mem_center (hc _) _)

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] in
/-- A locally constant central gauge transformation fixes every connection. -/
theorem SurfaceBundle.IsLocallyConstantCentral.isPullback (hφ : P.IsLocallyConstantCentral φ)
    (A : P.Connection) : P.IsPullback φ A A :=
  funext fun q => ((hφ.mem_connectionMaps A).2.2 q).symm

variable {D}

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- A gauge transformation that keeps the values of the sections at one classifying map keeps
them at every classifying map. -/
theorem apply_comp_eq_self {A : P.Connection}
    (hφ : (φ.toDiffeomorph : P.bundle.E → P.bundle.E) ∈
      PrincipalBundle.connectionMaps A.1 A.1)
    {y : SmoothFundamentalCycle P.surface.orientation 2}
    (F₀ : PrincipalBundle.connectionMaps D.connection A.1)
    (h : ∀ s : D.line (P.field A).surface.orientation (P.field A).connection, s.1 ⟨F₀.1 ∘
        φ.toDiffeomorph,
      PrincipalBundle.comp_mem_connectionMaps F₀.2 hφ⟩ y = s.1 F₀ y)
    (s : D.line (P.field A).surface.orientation (P.field A).connection) (F :
        PrincipalBundle.connectionMaps D.connection A.1) :
    s.1 ⟨F.1 ∘ φ.toDiffeomorph, PrincipalBundle.comp_mem_connectionMaps F.2 hφ⟩ y = s.1 F y := by
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ := D.exists_path (hQ := P.isSmooth) A.2 F₀ F
  have hK' := PrincipalBundle.PullsBackToProd.comp_bundleMap hK hφ.1 hφ.2.1 hφ.2.2
  have e : s.1 F y = D.cylinderPhase hk y.chain * s.1 F₀ y :=
    s.2.1 y F₀ F K hK h0 h1 k hk hkK
  have e' : s.1 ⟨F.1 ∘ φ.toDiffeomorph, PrincipalBundle.comp_mem_connectionMaps F.2 hφ⟩ y =
      D.cylinderPhase hk y.chain *
        s.1 ⟨F₀.1 ∘ φ.toDiffeomorph, PrincipalBundle.comp_mem_connectionMaps F₀.2 hφ⟩ y :=
    s.2.1 y ⟨F₀.1 ∘ φ.toDiffeomorph, _⟩ ⟨F.1 ∘ φ.toDiffeomorph, _⟩ _ hK' (fun q => h0 _)
      (fun q => h1 _) k hk fun t q => by rw [← hkK t (φ.toDiffeomorph q), φ.proj_apply]
  rw [e', e, h s]

attribute [local instance] PrincipalBundle.trivialChartedSpace

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
variable (D) in
/-- Two points of the universal bundle are the ends of a family of classifying maps over a point
read on the trivial bundle over the line. -/
theorem exists_orbit_family (e e' : D.bundle.E) :
    have := PrincipalBundle.isManifold_trivial 𝓘(ℝ, ℝ) I ℝ G
    ∃ M : ℝ × (PrincipalBundle.trivial ℝ G).E → D.bundle.E,
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection
        (PrincipalBundle.trivializationForm I (𝓘(ℝ, ℝ).prod I)
          (Prod.snd : (PrincipalBundle.trivial ℝ G).E → G)) M ∧
      (∀ x : ℝ × G, M (0, x) = op x.2 • e) ∧ ∀ x : ℝ × G, M (1, x) = op x.2 • e' := by
  have := PrincipalBundle.isManifold_trivial 𝓘(ℝ, ℝ) I ℝ G
  have hQ := PrincipalBundle.isSmooth_trivial 𝓘(ℝ, ℝ) I ℝ G
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : (PrincipalBundle.trivial ℝ G).E → G) :=
    contMDiff_snd (M := ℝ) (N := G)
  exact D.exists_homotopy 𝓘(ℝ, ℝ) (show Module.finrank ℝ ℝ ≤ 3 by simp) (𝓘(ℝ, ℝ).prod I)
    (PrincipalBundle.trivial ℝ G) hQ _
    (PrincipalBundle.isConnection_trivializationForm hQ hτ fun _ _ => rfl) _
    (PrincipalBundle.orbit_mem_connectionMaps D.isConnection hτ (fun _ _ => rfl) e) _
    (PrincipalBundle.orbit_mem_connectionMaps D.isConnection hτ (fun _ _ => rfl) e')

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- For the connection of a group coordinate the classifying map over a constant map and its
composite with the gauge transformation have the same values. -/
theorem apply_orbit_comp_eq (hφ : P.IsLocallyConstantCentral φ) {τ : P.bundle.E → G}
    (hτ : ContMDiff P.IQ I ∞ τ) (hτg : ∀ (g : G) q, τ (op g • q) = τ q * g) (e : D.bundle.E)
    (B : P.Connection) (hB : B.1 = PrincipalBundle.trivializationForm I P.IQ τ)
    (F F' : PrincipalBundle.connectionMaps D.connection B.1) (hF : ∀ q, F.1 q = op (τ q) • e)
    (hF' : ∀ q, F'.1 q = F.1 (φ.toDiffeomorph q))
    (y : SmoothFundamentalCycle P.surface.orientation 2) (s : D.line (P.field B).surface.orientation
        (P.field B).connection) :
    s.1 F' y = s.1 F y := by
  obtain ⟨c, hc, hφc⟩ := hφ
  have := PrincipalBundle.isManifold_trivial 𝓘(ℝ, ℝ) I ℝ G
  choose M hM hM0 hM1 using fun g : G => exists_orbit_family D e (op g • e)
  let ψ : P.bundle.E → (PrincipalBundle.trivial ℝ G).E := fun q => ((0 : ℝ), τ q)
  have hψ : ψ ∈ PrincipalBundle.connectionMaps (PrincipalBundle.trivializationForm I
      (𝓘(ℝ, ℝ).prod I) (Prod.snd : (PrincipalBundle.trivial ℝ G).E → G)) B.1 := by
    rw [hB]
    refine PrincipalBundle.mem_connectionMaps_trivializationForm (contMDiff_snd (M := ℝ) (N := G))
      (contMDiff_const.prodMk hτ) (fun g q => ?_) fun q => rfl
    exact Prod.ext rfl (hτg g q)
  let L : G → ℝ × P.bundle.E → D.bundle.E := fun g z => M g (z.1, ψ z.2)
  have hL := fun g =>
    PrincipalBundle.PullsBackToProd.comp_bundleMap (hM g) hψ.1 hψ.2.1 hψ.2.2
  let K : ℝ × P.bundle.E → D.bundle.E := fun z => L (c (P.bundle.proj z.2)) z
  have hloc : ∀ z : ℝ × P.bundle.E, K =ᶠ[𝓝 z] L (c (P.bundle.proj z.2)) := fun z => by
    filter_upwards [((P.bundle.continuous_proj.comp continuous_snd).tendsto z).eventually
      (c.isLocallyConstant.eventually_eq (P.bundle.proj z.2))] with w hw
    exact congrArg (fun g => L g w) hw
  have hK : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection B.1 K := by
    refine ⟨fun z => ((hL _).1 z).congr_of_eventuallyEq (hloc z), fun g t q => ?_, fun z => ?_⟩
    · show L (c (P.bundle.proj (op g • q))) (t, op g • q) = _
      rw [P.bundle.proj_smul]
      exact (hL _).2.1 g t q
    · rw [(hloc z).mfderiv_eq]
      exact (hL (c (P.bundle.proj z.2))).2.2 z
  obtain ⟨k, hk, hkK⟩ := P.isSmooth.exists_baseMap_prod D.isSmooth hK.1 hK.2.1
  -- the map of bases factors through the values of `c`
  have hkc : ∀ t q, k (t, P.bundle.proj q) =
      D.bundle.proj (M (c (P.bundle.proj q)) (t, ((0 : ℝ), (1 : G)))) := fun t q => by
    rw [hkK]
    show D.bundle.proj (M (c (P.bundle.proj q)) (t, ψ q)) = _
    rw [show ψ q = op (τ q) • (show (PrincipalBundle.trivial ℝ G).E from ((0 : ℝ), (1 : G))) from
      Prod.ext rfl (one_mul _).symm, (hM _).2.1, D.bundle.proj_smul]
  let r : P.surface.carrier → P.surface.carrier := fun x =>
    haveI : Nonempty P.surface.carrier := ⟨x⟩
    Function.invFun c (c x)
  have hr : ∀ x, c (r x) = c x := fun x => by
    have : Nonempty P.surface.carrier := ⟨x⟩
    exact Function.invFun_eq ⟨x, rfl⟩
  have hrc : IsLocallyConstant r := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_
    filter_upwards [c.isLocallyConstant.eventually_eq x] with x' hx'
    have : Nonempty P.surface.carrier := ⟨x⟩
    exact congrArg (Function.invFun (⇑c)) hx'
  have hrs : ContMDiff (𝓡 2) (𝓡 2) ∞ r := fun x =>
    contMDiffAt_const.congr_of_eventuallyEq (hrc.eventually_eq x)
  have hkr : ∀ z : ℝ × P.surface.carrier, k z = k (z.1, r z.2) := fun ⟨t, x⟩ => by
    obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
    obtain ⟨q', hq'⟩ := P.bundle.surjective_proj (r (P.bundle.proj q))
    show k (t, P.bundle.proj q) = k (t, r (P.bundle.proj q))
    rw [← hq', hkc, hkc, hq', hr]
  have hphase : D.cylinderPhase hk y.chain = 1 := by
    rw [UniversalData.cylinderPhase, UniversalData.productPhase,
      pushChain_congr hk (hk.comp (contMDiff_id.prodMap hrs)) hkr,
      ← pushChain_crossOne_pushChain hk hrs,
      pushChain_two_eq_zero_of_isLocallyConstant hrs hrc y.chainBoundary_eq_zero, map_zero,
      map_zero, D.cochainPhase_zero]
  have e1 : s.1 F' y = D.cylinderPhase hk y.chain * s.1 F y := by
    refine s.2.1 y F F' K hK (fun q => ?_) (fun q => ?_) k hk hkK
    · show M (c (P.bundle.proj q)) (0, ψ q) = F.1 q
      rw [hM0, hF]
    · show M (c (P.bundle.proj q)) (1, ψ q) = F'.1 q
      rw [hM1, hF', hF, hφc, hτg, smul_smul, ← op_mul]
      refine congrArg (fun g => op g • e) ?_
      exact (Subgroup.mem_center_iff.1 (hc _) (τ q)).symm
  rw [e1, hphase, one_mul]

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- Along the segment of two connections the classifying maps at the ends have the same phases
under the gauge transformation. -/
theorem apply_comp_eq_of_segment (hφ : P.IsLocallyConstantCentral φ) (B A : P.Connection)
    (y : SmoothFundamentalCycle P.surface.orientation 2)
    (hB : ∀ (s : D.line (P.field B).surface.orientation (P.field B).connection) (F :
        PrincipalBundle.connectionMaps D.connection B.1),
      s.1 ⟨F.1 ∘ φ.toDiffeomorph,
        PrincipalBundle.comp_mem_connectionMaps F.2 (hφ.mem_connectionMaps B)⟩ y = s.1 F y)
    (s : D.line (P.field A).surface.orientation (P.field A).connection) (F :
        PrincipalBundle.connectionMaps D.connection A.1) :
    s.1 ⟨F.1 ∘ φ.toDiffeomorph,
      PrincipalBundle.comp_mem_connectionMaps F.2 (hφ.mem_connectionMaps A)⟩ y = s.1 F y := by
  have : SecondCountableTopology P.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) P.surface.carrier
  let _ := P.bundle.prodTotalChartedSpace (H' := P.HQ) (HX := ℝ) ℝ
  have := P.bundle.isManifold_prodTotal P.IQ 𝓘(ℝ, ℝ) ℝ
  let Q := P.bundle.prod ℝ (Homeomorph.refl (ℝ × P.surface.carrier))
  have hQ := P.isSmooth.prod 𝓘(ℝ, ℝ) ℝ
  let C : ∀ q : Q.E, TangentSpace (𝓘(ℝ, ℝ).prod P.IQ) q →L[ℝ] GroupLieAlgebra I G := fun q =>
    LieGroup.universalConnectionSegment (𝒜 := ⊤) (J := P.IQ) ⟨B.1, AffineSubspace.mem_top _ _ _⟩
      ⟨A.1, AffineSubspace.mem_top _ _ _⟩ (show ℝ × P.bundle.E from q)
  have hC : Q.IsConnection I (𝓘(ℝ, ℝ).prod P.IQ) hQ C :=
    PrincipalBundle.isConnection_universalConnectionSegment B.2 A.2
  have hCv : ∀ (q : ℝ × P.bundle.E) (v : ℝ × P.EQ),
      C q v = (1 - q.1) • B.1 q.2 v.2 + q.1 • A.1 q.2 v.2 := fun q v => by
    show (AffineMap.lineMap B.1 A.1 q.1 :
      ∀ p : P.bundle.E, TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G) q.2 v.2 = _
    rw [AffineMap.lineMap_apply_module]
    rfl
  -- the slices and the gauge transformation pull the segment back
  have hslice : ∀ (b : ℝ) (D' : P.Connection),
      (∀ p v, (1 - b) • B.1 p v + b • A.1 p v = D'.1 p v) →
        (fun p => ((b, p) : ℝ × P.bundle.E) : P.bundle.E → Q.E) ∈
          PrincipalBundle.connectionMaps C D'.1 := fun b D' hb => by
    refine ⟨contMDiff_const.prodMk contMDiff_id, fun g p => rfl,
      fun p => ContinuousLinearMap.ext fun v => ?_⟩
    have hd : mfderiv P.IQ (𝓘(ℝ, ℝ).prod P.IQ) (fun p : P.bundle.E => ((b, p) : ℝ × P.bundle.E))
        p v = ((0, v) : ℝ × P.EQ) := by
      rw [mfderiv_prod_right]
      rfl
    exact (congrArg (C _) hd).trans ((hCv (b, p) _).trans (hb p v))
  let Φ : Q.E → Q.E := fun q =>
    ((show ℝ × P.bundle.E from q).1, φ.toDiffeomorph (show ℝ × P.bundle.E from q).2)
  have hΦ : Φ ∈ PrincipalBundle.connectionMaps C C := by
    refine ⟨contMDiff_fst.prodMk (φ.toDiffeomorph.contMDiff.comp contMDiff_snd), fun g q =>
      Prod.ext rfl (φ.map_smul g _), fun q => ContinuousLinearMap.ext fun v => ?_⟩
    have hd : ∀ (x : ℝ × P.bundle.E) (w : ℝ × P.EQ),
        mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
          (fun x : ℝ × P.bundle.E => (x.1, φ.toDiffeomorph x.2)) x w =
        ((w.1, mfderiv P.IQ P.IQ φ.toDiffeomorph x.2 w.2) : ℝ × P.EQ) := fun x w => by
      show mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
        (fun x : ℝ × P.bundle.E => (x.1, (φ.toDiffeomorph ∘ Prod.snd) x)) x w = _
      rw [mfderiv_prodMk (contMDiff_fst.mdifferentiableAt (n := ∞) (by simp))
        ((φ.toDiffeomorph.contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)), mfderiv_fst,
        mfderiv_comp x (φ.toDiffeomorph.mdifferentiable (by simp) _)
          (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd]
      rfl
    refine (congrArg (C (Φ q)) (hd q v)).trans ((hCv (Φ q) _).trans ?_)
    refine Eq.trans ?_ (hCv q v).symm
    refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_)
    · exact ContinuousLinearMap.ext_iff.1 ((hφ.mem_connectionMaps B).2.2 _) v.2
    · exact ContinuousLinearMap.ext_iff.1 ((hφ.mem_connectionMaps A).2.2 _) v.2
  obtain ⟨K, hK⟩ := D.exists_connectionMap (𝓘(ℝ, ℝ).prod (𝓡 2))
    (show Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) ≤ 4 by simp) _ Q hQ C hC
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) ≤ 3 := by simp
  obtain ⟨M, hM, hM0, hM1⟩ := D.exists_homotopy (𝓘(ℝ, ℝ).prod (𝓡 2)) hdim _ Q hQ C hC K hK _
    (PrincipalBundle.comp_mem_connectionMaps hK hΦ)
  obtain ⟨m, hm, hmM⟩ := hQ.exists_baseMap_prod D.isSmooth hM.1 hM.2.1
  have hz : pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB m D.chernWeilForm = 0 :=
    PrincipalBundle.pullback_chernWeil_baseMap_eq_zero (p := 2) (by simp) D.isSmooth hQ
      D.isConnection D.pullback_chernWeilForm hK.1 hK.2.1 hK.2.2 hM.1 hM.2.2 hm hmM
  have hends : ∀ z, m (1, z) = m (0, z) := fun z => by
    obtain ⟨q, rfl⟩ := Q.surjective_proj z
    obtain ⟨q', hq'⟩ : ∃ q', q' = Φ q ∧ Q.proj q' = Q.proj q :=
      ⟨_, rfl, Prod.ext rfl (φ.proj_apply _)⟩
    rw [hmM, hM1, ← hq'.2, hmM, hM0, hq'.1]
    rfl
  -- the phases of the paths at the two ends
  have hmb : ∀ b : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞
      fun z : ℝ × P.surface.carrier => m (z.1, (b, z.2)) := fun b =>
    hm.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have hphase : D.cylinderPhase (hmb 1) y.chain = D.cylinderPhase (hmb 0) y.chain := by
    set x := crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) y.chain
    have hx : chainBoundary 2 x =
        pushChain (J := 𝓘(ℝ, ℝ).prod (𝓡 2))
            (f := fun p : P.surface.carrier => ((1 : ℝ), p))
            (contMDiff_const.prodMk contMDiff_id) 2 y.chain -
          pushChain (J := 𝓘(ℝ, ℝ).prod (𝓡 2))
            (f := fun p : P.surface.carrier => ((0 : ℝ), p))
            (contMDiff_const.prodMk contMDiff_id) 2 y.chain := by
      have h := chainBoundary_crossOne_two (J := 𝓡 2) SmoothSimplex.unitPath y.chain
      rw [y.chainBoundary_eq_zero, map_zero, add_zero] at h
      rw [h, SmoothSimplex.unitPath_vertex_zero, SmoothSimplex.unitPath_vertex_one]
    have h := chainBoundary_pushChain_crossOne_three hm x
    rw [pushChain_congr (hm.comp (contMDiff_const.prodMk contMDiff_id))
        (hm.comp (contMDiff_const.prodMk contMDiff_id)) hends, sub_self, hx, map_sub, map_sub,
      pushChain_crossOne_pushChain hm, pushChain_crossOne_pushChain hm] at h
    have h4 := D.cochain_mod_boundary (pushChain hm 4
      (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1) x))
    rw [chainIntegral_pushChain hm, hz, chainIntegral_zero, AddCircle.coe_zero,
      eq_neg_of_add_eq_zero_left h, map_neg, neg_eq_zero, map_sub, sub_eq_zero] at h4
    exact congrArg (fun a => ((AddCircle.toCircle a : Circle) : ℂ)) h4
  have hpath : ∀ (b : ℝ) (D' : P.Connection),
      (∀ p v, (1 - b) • B.1 p v + b • A.1 p v = D'.1 p v) →
      ∀ (F : PrincipalBundle.connectionMaps D.connection D'.1),
        (∀ q, F.1 q = K (b, q)) → ∀ s : D.line (P.field D').surface.orientation (P.field
            D').connection,
          s.1 ⟨F.1 ∘ φ.toDiffeomorph,
            PrincipalBundle.comp_mem_connectionMaps F.2 (hφ.mem_connectionMaps D')⟩ y =
          D.cylinderPhase (hmb b) y.chain * s.1 F y := fun b D' hb F hF s => by
    have hι := hslice b D' hb
    exact s.2.1 y F ⟨F.1 ∘ φ.toDiffeomorph,
        PrincipalBundle.comp_mem_connectionMaps F.2 (hφ.mem_connectionMaps D')⟩ _
      (PrincipalBundle.PullsBackToProd.comp_bundleMap hM hι.1 hι.2.1 hι.2.2)
      (fun q => (hM0 _).trans (hF q).symm) (fun q => (hM1 _).trans (hF (φ.toDiffeomorph q)).symm)
      _ (hmb b)
      fun t q => hmM t (show Q.E from (b, q))
  have h0 : ∀ p v, (1 - (0 : ℝ)) • B.1 p v + (0 : ℝ) • A.1 p v = B.1 p v := fun p v => by
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have h1 : ∀ p v, (1 - (1 : ℝ)) • B.1 p v + (1 : ℝ) • A.1 p v = A.1 p v := fun p v => by
    rw [sub_self, one_smul, zero_smul, zero_add]
  let F₀ : PrincipalBundle.connectionMaps D.connection B.1 :=
    ⟨_, PrincipalBundle.comp_mem_connectionMaps hK (hslice 0 B h0)⟩
  let F₁ : PrincipalBundle.connectionMaps D.connection A.1 :=
    ⟨_, PrincipalBundle.comp_mem_connectionMaps hK (hslice 1 A h1)⟩
  obtain ⟨u, hu, hnorm, -⟩ := D.exists_line_generator (hQ := P.isSmooth) B.2 P.surface.orientation
  have hone : D.cylinderPhase (hmb 0) y.chain = 1 := by
    have e := (hpath 0 B h0 F₀ (fun q => rfl) ⟨u, hu⟩).symm.trans (hB ⟨u, hu⟩ F₀)
    exact mul_eq_right₀ (norm_ne_zero_iff.1 (by rw [hnorm]; exact one_ne_zero)) |>.1 e
  exact apply_comp_eq_self (hφ.mem_connectionMaps A) F₁
    (fun t => by rw [hpath 1 A h1 F₁ (fun q => rfl) t, hphase, hone, one_mul]) s F

variable (D)

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- A gauge transformation that fixes a connection acts trivially on its line exactly when the
sections take the same values at `F ∘ φ` and at `F`. -/
theorem actsTrivially_iff_apply_comp_eq {A : P.Connection} (hφA : P.IsPullback φ A A) :
    ActsTrivially D P φ A ↔ ∀ (σ : D.line (P.field A).surface.orientation (P.field A).connection)
      (F : PrincipalBundle.connectionMaps D.connection A.1)
      (y : SmoothFundamentalCycle P.surface.orientation 2),
      σ.1 ⟨F.1 ∘ φ.toDiffeomorph,
        PrincipalBundle.comp_mem_connectionMaps F.2 hφA.mem_connectionMaps⟩ y = σ.1 F y := by
  refine ⟨fun h σ F y => h.2.2.2.2 σ _ F y y
    (funext fun q => (congrArg F.1 (φ.toDiffeomorph.apply_symm_apply q)).symm)
    (pushChain_eq_self _ (fun _ => rfl) 2 _).symm, fun h => ⟨hφA, hφA.symm.mem_connectionMaps,
      fun q => (SurfaceBundle.gaugeSymm φ).proj_apply q, Orientation.Preserves.id _, ?_⟩⟩
  intro σ F F' y y' hF' hy
  obtain rfl : y = y' := SmoothFundamentalCycle.chain_injective
    (hy.trans (pushChain_eq_self _ (fun _ => rfl) 2 _))
  refine Eq.trans ?_ (h σ F' y)
  refine congrArg (fun G => σ.1 G y) (Subtype.ext (funext fun q => ?_))
  show F.1 q = F'.1 (φ.toDiffeomorph q)
  rw [hF']
  exact congrArg F.1 (φ.toDiffeomorph.symm_apply_apply q).symm

omit [T2Space G] [SecondCountableTopology G] [CompactSpace G] in
/-- **Trivial bundles.** On a bundle with a section every locally constant central gauge
transformation acts trivially on the Chern–Simons line of every connection. -/
theorem actsTrivially_of_section {s : P.surface.carrier → P.bundle.E}
    (hs : ContMDiff (𝓡 2) P.IQ ∞ s) (hsec : ∀ x, P.bundle.proj (s x) = x)
    (hφ : P.IsLocallyConstantCentral φ) (A : P.Connection) : ActsTrivially D P φ A := by
  refine (actsTrivially_iff_apply_comp_eq D (hφ.isPullback A)).2 fun σ F y => ?_
  rcases isEmpty_or_nonempty P.bundle.E with h | ⟨⟨q⟩⟩
  · exact congrArg (fun F => σ.1 F y) (Subtype.ext (Subsingleton.elim _ F.1))
  obtain ⟨τ, hτ, hτg, -⟩ := P.isSmooth.exists_sectionCoordinate hs hsec
  let B : P.Connection := ⟨PrincipalBundle.trivializationForm I P.IQ τ,
    PrincipalBundle.isConnection_trivializationForm P.isSmooth hτ hτg⟩
  let F₀ : PrincipalBundle.connectionMaps D.connection B.1 :=
    ⟨_, PrincipalBundle.orbit_mem_connectionMaps D.isConnection hτ hτg (F.1 q)⟩
  exact (apply_comp_eq_of_segment hφ B A y (apply_comp_eq_self (hφ.mem_connectionMaps B) F₀
    fun t => apply_orbit_comp_eq hφ hτ hτg (F.1 q) B rfl F₀ _ (fun _ => rfl) (fun _ => rfl) y t)
      σ F)

end ChernSimons

end
