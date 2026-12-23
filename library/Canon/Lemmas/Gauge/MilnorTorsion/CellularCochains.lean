/-
The cellular cochain complex of a flat connection and its de Rham isomorphism.
-/
import Canon.Lemmas.EulerStructure.FundamentalFamilyLift
import Canon.Lemmas.Gauge.MilnorTorsion.CellIntegral
import Canon.Lemmas.Gauge.MilnorTorsion.CoverPaths
import Canon.Lemmas.Gauge.MilnorTorsion.DeRhamHomology
import Canon.Lemmas.Gauge.MilnorTorsion.Orientations

/-!
# The cellular cochain complex of a flat connection

Let `A` be a flat connection of a compact group `G` of unitary matrices on a closed manifold `M`,
with holonomy `ρ`, and `K` a smooth triangulation of `M`.  The cellular cochain complex `C*(K; g_A)`
has coefficients in the flat bundle with fibre the Lie algebra of `G` that `ρ` determines through
the adjoint representation.  Integration over the lifted simplices, with the parallel transport of
`A`, gives isomorphisms from `H^q(M, d_A)` onto its cohomology.

## Main definitions

* `Gauge.adjointCochains K hp e₀ ρ`: the cochain complex `C*(K; g_A)`.
* `Gauge.IsDeRhamIsomorphism A K hp e₀ ρ Φ`: the maps `Φ` are the de Rham isomorphisms.

## Main results

* `Gauge.existsUnique_isDeRhamIsomorphism`: there is exactly one family of de Rham isomorphisms.
* `Gauge.exists_isFrameSystem_iff_isMilnorTorsion`: Milnor's torsion of `C*(K; g_A)` is the torsion
  of a system of frames on `K`.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set AlgebraicTopology Topology.CWComplex Topology.RelCWComplex EquivariantCochains
  Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M X : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace X] [SimplyConnectedSpace X] {p : X → M} {Γ : Type} [Group Γ] [MulAction Γ X]

/-- The **cellular cochain complex** `C*(K; g_A)` of a triangulation `K` with coefficients in the
flat bundle with fibre the Lie algebra `g` of `G` that the holonomy `ρ` determines through the
adjoint representation.  A cochain of degree `q` is an additive map `f` from the cellular chains of
degree `q` of the universal covering to `g` with `f (γ c) = ρ(γ) f(c) ρ(γ)⁻¹`, and its coboundary is
`f ∘ ∂`. -/
abbrev adjointCochains (K : TriangulationB M) (hp : IsQuotientCoveringMap p Γ) {x₀ : M}
    (e₀ : p ⁻¹' {x₀}) (ρ : FundamentalGroup M x₀ →* G) : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  letI := K.cwComplex
  complex (conjRepresentation (ρ.comp (hp.deckEquiv e₀).symm.toMonoidHom))
    (coveringCellularChainComplex hp)

/-- The linear isomorphisms `Φ` from `H^q(M, d_A)` onto the cohomology of `C*(K; g_A)` are the
**de Rham isomorphisms**: the class of a closed form `η` goes to the class of the cocycle with the
value `∫ P η P⁻¹` at every lift of a simplex of `K` to the universal covering, where `P` is the
parallel transport of `A` from the point `e₀`: the value `P b` is the holonomy of `A` along the
image in `M` of every path from `e₀` to `b` with smooth image. -/
def IsDeRhamIsomorphism (A : Connection I M G) (K : TriangulationB M)
    (hp : IsQuotientCoveringMap p Γ) {x₀ : M} (e₀ : p ⁻¹' {x₀}) (ρ : FundamentalGroup M x₀ →* G)
    (Φ : ∀ q, A.twistedCohomology q ≃ₗ[ℝ] (adjointCochains K hp e₀ ρ).homology q) : Prop :=
  letI := K.cwComplex
  ∃ P : X → Matrix (Fin n) (Fin n) ℂ,
    (∀ (b : X) (c : Path e₀.1 b),
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (c.map hp.continuous).extend (Icc 0 1) →
        A.HasHolonomyAlong (c.map hp.continuous).extend (P b)) ∧
    ∀ q (η : LinearMap.ker (A.covariantExtDerivLinear q)),
      ∃ z : (adjointCochains K hp e₀ ρ).cycles q,
        Φ q (Submodule.Quotient.mk η) = (adjointCochains K hp e₀ ρ).homologyπ q z ∧
        ∀ (f : FundamentalFamily p) (s : K.Simplex q),
          (((adjointCochains K hp e₀ ρ).iCycles q z : cochains _ _).1
            (f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩) : Matrix (Fin n) (Fin n) ℂ) =
            coverIntegral I p P η.1.1 (liftSimplex f q s)

section Proof

variable {A : Connection I M G} {K : TriangulationB M} (hK : K.IsOfClass I 1)
  (hA : HasLocalFrames A B r)
  {e : Finset (Fin K.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
  {g : Finset (Fin K.numVertices) → Finset (Fin K.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  (hFS : IsFrameSystem A B K e g) (hB : IsInvariantInnerProduct G B)
  (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
  {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
  (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
  {P : X → G.units} {f : @FundamentalFamily X M _ _ K.cwComplex p}
  (he : ∀ q (s : K.Simplex q) (x : stdSimplex ℝ (Fin (q + 1))), (∀ i, x i ≠ 0) → ∀ j,
    e s.1 j (s.toSingular x) =
      (P (liftSimplex f q s x)).1⁻¹.1 * v j * (P (liftSimplex f q s x)).1.1)
  {hp : IsQuotientCoveringMap p Γ} {x₀ : M} {e₀ : p ⁻¹' {x₀}} {ρ : FundamentalGroup M x₀ →* G}
  {Φ : ∀ q, A.twistedCohomology q ≃ₗ[ℝ] (adjointCochains K hp e₀ ρ).homology q}
  (hΦ : ∀ q (η : LinearMap.ker (A.covariantExtDerivLinear q))
    (z : (adjointCochains K hp e₀ ρ).cycles q),
    Φ q (Submodule.Quotient.mk η) = (adjointCochains K hp e₀ ρ).homologyπ q z ↔
      IsDeRhamCocycle A K e q 0 (fun _ => η.1.1) (cochainExt (faces K) q
        ((faceBasis hp _ v f q).equivFun ((adjointCochains K hp e₀ ρ).iCycles q z))))

include hK hA hFS hB hG hv he hΦ in
/-- The comparison by forms on the open stars is integration up to a sign. -/
theorem eq_smul_of_coverIntegral {q : ℕ} (η : LinearMap.ker (A.covariantExtDerivLinear q))
    (z : (adjointCochains K hp e₀ ρ).cycles q)
    (hz : letI := K.cwComplex
      ∀ s : K.Simplex q, (((adjointCochains K hp e₀ ρ).iCycles q z : cochains _ _).1
        (f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩) : Matrix (Fin n) (Fin n) ℂ) =
          coverIntegral I p (fun x => (P x).1.1) η.1.1 (liftSimplex f q s)) :
    Φ q (Submodule.Quotient.mk η) =
      (-1 : ℝ) ^ (q * (q + 1) / 2) • (adjointCochains K hp e₀ ρ).homologyπ q z := by
  have : CompactSpace M := K.toHomeomorph.compactSpace (X := K.complex.stdRealization)
  have h1 := (faceBasis_equivFun_of_coverIntegral hK hA hFS hB hG hv he η.1.2 hp _).1 hz
  rw [← map_smul]
  refine (hΦ q η _).2 ((isDeRhamCocycle_integralCochain hK hA hFS η).congr (fun _ _ _ _ => rfl)
    fun s hs hsc => funext fun j => ?_)
  have hs' : s ∈ faces K ∧ s.card = q + 1 := ⟨hs, by omega⟩
  rw [cochainExt_of_mem _ hs', map_smul, map_smul]
  exact congrArg ((-1 : ℝ) ^ (q * (q + 1) / 2) * ·) (h1 ⟨s, hs'⟩ j).symm

omit Φ hΦ in
include hK hA hFS hB hG hv he in
/-- The integrals of a closed form over the lifted simplices are a cocycle. -/
theorem exists_cycle_coverIntegral
    (hc : ∀ q φ, (faceBasis hp (conjRepresentation (ρ.comp (hp.deckEquiv e₀).symm.toMonoidHom)) v f
        (q + 1)).equivFun ((adjointCochains K hp e₀ ρ).d q (q + 1) φ) =
      coboundary (faces K) g (q + 1) q *ᵥ (faceBasis hp _ v f q).equivFun φ) {q : ℕ}
    (η : LinearMap.ker (A.covariantExtDerivLinear q)) :
    letI := K.cwComplex
    ∃ z : (adjointCochains K hp e₀ ρ).cycles q, ∀ s : K.Simplex q,
      (((adjointCochains K hp e₀ ρ).iCycles q z : cochains _ _).1
        (f.cellularBasis hp (fun _ _ => 1) q ⟨s⟩) : Matrix (Fin n) (Fin n) ℂ) =
          coverIntegral I p (fun x => (P x).1.1) η.1.1 (liftSimplex f q s) := by
  have : CompactSpace M := K.toHomeomorph.compactSpace (X := K.complex.stdRealization)
  let w : Face (faces K) q × Fin r → ℝ := fun a => integralCochain I B e η.1.1 a.1.1 a.2
  have h1 : (coboundary (faces K) g (q + 1) q).mulVec ((-1 : ℝ) ^ (q * (q + 1) / 2) • w) = 0 := by
    refine coboundary_mulVec_of_closed (η := η) hFS
      ((isDeRhamCocycle_integralCochain hK hA hFS η).congr (fun _ _ _ _ => rfl)
        fun s hs hsc => funext fun j => ?_)
    rw [cochainExt_of_mem _ ⟨hs, by omega⟩]
    rfl
  have h2 : (coboundary (faces K) g (q + 1) q).mulVec w = 0 := by
    rw [Matrix.mulVec_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by simp))
  let c := faceBasis hp (conjRepresentation (ρ.comp (hp.deckEquiv e₀).symm.toMonoidHom)) v f
  obtain ⟨z, hz⟩ := Torsion.exists_cocycle_of_d_eq_zero (adjointCochains K hp e₀ ρ)
    (x := (c q).equivFun.symm w) ((c (q + 1)).equivFun.injective (by
      refine (hc q _).trans ?_
      rw [LinearEquiv.apply_symm_apply, h2, map_zero]))
  refine ⟨z, (faceBasis_equivFun_of_coverIntegral hK hA hFS hB hG hv he η.1.2 hp _).2 fun s j => ?_⟩
  exact (congrFun (congrArg (c q).equivFun hz) (s, j)).trans
    (congrFun ((c q).equivFun.apply_symm_apply w) (s, j))

end Proof

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- There is at most one family of de Rham isomorphisms. -/
theorem IsDeRhamIsomorphism.unique {A : Connection I M G} {K : TriangulationB M}
    {hp : IsQuotientCoveringMap p Γ} {x₀ : M} {e₀ : p ⁻¹' {x₀}} {ρ : FundamentalGroup M x₀ →* G}
    {Φ Φ' : ∀ q, A.twistedCohomology q ≃ₗ[ℝ] (adjointCochains K hp e₀ ρ).homology q}
    (hΦ : IsDeRhamIsomorphism A K hp e₀ ρ Φ) (hΦ' : IsDeRhamIsomorphism A K hp e₀ ρ Φ') :
    Φ = Φ' := by
  let _ := K.cwComplex
  obtain ⟨P, hP, h⟩ := hΦ
  obtain ⟨P', hP', h'⟩ := hΦ'
  obtain rfl := eq_of_hasHolonomyAlong_map hp.isCoveringMap hP hP'
  obtain ⟨f⟩ := (FundamentalFamily.nonempty_iff (p := p)).2 ⟨hp.isCoveringMap, hp.surjective⟩
  refine funext fun q => LinearEquiv.ext fun x => ?_
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, hz, hzf⟩ := h q η
  obtain ⟨z', hz', hzf'⟩ := h' q η
  refine hz.trans (Eq.trans (congrArg _ ?_) hz'.symm)
  refine (ModuleCat.mono_iff_injective ((adjointCochains K hp e₀ ρ).iCycles q)).1 inferInstance
    ((valuesEquiv _ ((f.cellularBasis hp (fun _ _ => 1) q).reindex
      (Equiv.ulift : _ ≃ K.Simplex q))).injective (funext fun s => Subtype.ext ?_))
  have hs := Module.Basis.reindex_apply (f.cellularBasis hp (fun _ _ => 1) q)
    (Equiv.ulift : _ ≃ K.Simplex q) s
  refine (congrArg (fun y => (((adjointCochains K hp e₀ ρ).iCycles q z : cochains _ _).1 y :
    Matrix (Fin n) (Fin n) ℂ)) hs).trans (((hzf f s).trans (hzf' f s).symm).trans ?_)
  exact (congrArg (fun y => (((adjointCochains K hp e₀ ρ).iCycles q z' : cochains _ _).1 y :
    Matrix (Fin n) (Fin n) ℂ)) hs).symm

/-- **The de Rham isomorphisms exist and are unique.** -/
theorem existsUnique_isDeRhamIsomorphism {A : Connection I M G}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hA : A.IsFlat) {K : TriangulationB M} (hK : K.IsOfClass I 1) (hp : IsQuotientCoveringMap p Γ)
    {x₀ : M} (e₀ : p ⁻¹' {x₀}) {ρ : FundamentalGroup M x₀ →* G} (hρ : A.HasHolonomy x₀ ρ) :
    ∃! Φ, IsDeRhamIsomorphism A K hp e₀ ρ Φ := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h h' => h.unique h'
  let _ := K.cwComplex
  have : CompactSpace M := K.toHomeomorph.compactSpace (X := K.complex.stdRealization)
  obtain ⟨r, v, hv⟩ := hB.exists_basis
  have hA' := hasLocalFrames_of_isFlat hG hc hB hv hA
  obtain ⟨τ, P, hτ, h1, hPτ, hPA⟩ := exists_coverTransport hG hc hA hp.continuous e₀.1
  have hPρ := coe_holonomy_eq_coverTransport hG hc hA hτ hp e₀ h1 hPτ hρ
  obtain ⟨f⟩ := (FundamentalFamily.nonempty_iff (p := p)).2 ⟨hp.isCoveringMap, hp.surjective⟩
  obtain ⟨e, g, hFS, he, hcob⟩ := exists_isFrameSystem_faceBasis hG hc hB hA hp hτ h1 hPτ
    (ρ := ρ.comp (hp.deckEquiv e₀).symm.toMonoidHom) hPρ K hv f
  choose Φ hΦ using exists_deRham_equiv_homology hA' hFS hcob
  have hs : ∀ q : ℕ, ((-1 : ℝ) ^ (q * (q + 1) / 2)) ≠ 0 := fun q => pow_ne_zero _ (by simp)
  refine ⟨fun q => (Φ q).trans (LinearEquiv.smulOfNeZero ℝ _ _ (hs q)), fun x => (P x).1.1,
    fun b c hc => ?_, fun q η => ?_⟩
  · have h2 := hPA c hc
    rwa [h1, inv_one, one_mul] at h2
  obtain ⟨z, hz⟩ := exists_cycle_coverIntegral hK hA' hFS hB hG hv he hcob η
  refine ⟨z, ?_, eq_coverIntegral_of_lifts hG hp (PathTransport.coverPotential_smul hp hPτ h1) hPρ
    η.1.1 hz⟩
  refine (congrArg ((-1 : ℝ) ^ (q * (q + 1) / 2) • ·)
    (eq_smul_of_coverIntegral hK hA' hFS hB hG hv he hΦ η z hz)).trans ((smul_smul _ _ _).trans ?_)
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- The torsion of one triangulation, in frames given by lifts of the simplices, is Milnor's torsion
of the cellular cochain complex. -/
theorem exists_isFrameSystem_iff_isMilnorTorsion {A : Connection I M G}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hB : IsInvariantInnerProduct G B) (hA : A.IsFlat) {K : TriangulationB M} (hK : K.IsOfClass I 1)
    {hp : IsQuotientCoveringMap p Γ} {x₀ : M} {e₀ : p ⁻¹' {x₀}} {ρ : FundamentalGroup M x₀ →* G}
    (hρ : A.HasHolonomy x₀ ρ)
    {Φ : ∀ q, A.twistedCohomology q ≃ₗ[ℝ] (adjointCochains K hp e₀ ρ).homology q}
    (hΦ : IsDeRhamIsomorphism A K hp e₀ ρ Φ)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    (f : @FundamentalFamily X M _ _ K.cwComplex p) :
    letI := K.cwComplex
    ∀ o : ∀ q, cell (univ : Set M) q → ℤˣ,
    ∃ (e : Finset (Fin K.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin K.numVertices) → Finset (Fin K.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B K e g ∧ ∀ {k : ℕ → ℕ}
        (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ),
        (∃ Z : ∀ q, Matrix (Face (faces K) q × Fin r) (Fin (k q)) ℝ,
          IsHarmonicBasis A K e g h Z ∧
            (∀ q, (laplacian (faces K) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
            t = value (faces K) g Z) ↔
          Torsion.IsMilnorTorsion (adjointCochains K hp e₀ ρ)
            (fun q => basis _ ((f.cellularBasis hp o q).reindex Equiv.ulift) v)
            (fun q => (h q).map (Φ q)) t := by
  let _ := K.cwComplex
  intro o
  have : CompactSpace M := K.toHomeomorph.compactSpace (X := K.complex.stdRealization)
  have hA' := hasLocalFrames_of_isFlat hG hc hB hv hA
  obtain ⟨τ, P, hτ, h1, hPτ, hPA⟩ := exists_coverTransport hG hc hA hp.continuous e₀.1
  have hPρ := coe_holonomy_eq_coverTransport hG hc hA hτ hp e₀ h1 hPτ hρ
  obtain ⟨e, g, hFS, he, hcob⟩ := exists_isFrameSystem_faceBasis hG hc hB hA hp hτ h1 hPτ
    (ρ := ρ.comp (hp.deckEquiv e₀).symm.toMonoidHom) hPρ K hv f
  choose Φ' hΦ' using exists_deRham_equiv_homology hA' hFS hcob
  obtain ⟨P', hP', hΦ⟩ := hΦ
  obtain rfl : P' = fun x => (P x).1.1 := eq_of_hasHolonomyAlong_map hp.isCoveringMap hP'
    fun b c hc => by
      have h2 := hPA c hc
      rwa [h1, inv_one, one_mul] at h2
  -- the two isomorphisms differ by a sign
  have key : ∀ q x, Φ' q x = (-1 : ℝ) ^ (q * (q + 1) / 2) • Φ q x := fun q x => by
    obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨z, hz, hzf⟩ := hΦ q η
    refine (eq_smul_of_coverIntegral hK hA' hFS hB hG hv he hΦ' η z (hzf f)).trans ?_
    exact congrArg _ hz.symm
  refine ⟨e, g, hFS, fun {k} h t =>
    (exists_isHarmonicBasis_iff_isMilnorTorsion hcob hΦ' t).trans ?_⟩
  refine Iff.trans ?_ (isMilnorTorsion_faceBasis_iff hp _ v f o _ t)
  have hsign : ∀ q : ℕ, |(-1 : ℝ) ^ (q * (q + 1) / 2)| = 1 := fun q => abs_neg_one_pow _
  refine ⟨fun ht => ht.of_abs_eq_one (fun q _ => (-1 : ℝ) ^ (q * (q + 1) / 2)) (fun q _ => hsign q)
    fun q j => ?_, fun ht => ht.of_abs_eq_one (fun q _ => (-1 : ℝ) ^ (q * (q + 1) / 2))
      (fun q _ => hsign q) fun q j => ?_⟩
  · rw [Module.Basis.map_apply, Module.Basis.map_apply]
    refine Eq.trans ?_ (congrArg ((-1 : ℝ) ^ (q * (q + 1) / 2) • ·) (key q (h q j)).symm)
    refine Eq.trans ?_ (smul_smul _ _ _).symm
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  · rw [Module.Basis.map_apply, Module.Basis.map_apply]
    exact key q (h q j)

end Gauge
