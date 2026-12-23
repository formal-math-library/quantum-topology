/-
A Fuchsian group that uniformises a closed curve and its conjugate.
-/
import Canon.Hyperbolic.SimultaneousUniformisation
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.Hyperbolic.FuchsianSurfaceExample
import Canon.Lemmas.Kleinian.Uniformisation.DeckLifts
import Canon.Lemmas.Kleinian.Uniformisation.HolomorphicStructure
import Canon.Lemmas.Kleinian.Uniformisation.LimitSetCurve
import Canon.Lemmas.Kleinian.Uniformisation.Uniformises
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Marking
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Lemmas.Teichmuller.Fuchsian
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The Fuchsian case of simultaneous uniformisation

A cocompact Fuchsian group without torsion makes a closed surface a complex curve `X`, covered by
the upper half-plane.  The lower half-plane covers it through complex conjugation,
antiholomorphically for `X`.  The deck group, read in `PSL(2, ℂ)`, therefore uniformises `X` and
its conjugate.

## Main results

* `Kleinian.Uniformisation.exists_orbitCurve`: the closed curve.
* `Kleinian.Uniformisation.exists_fuchsian_uniformisesPair`: the representation.
-/

open Set Function Filter Topology Hyperbolic Complex
open UpperHalfPlane (ofComplex ofComplex_apply_of_im_pos)
open scoped Manifold ContDiff MatrixGroups ComplexConjugate unitInterval UpperHalfPlane

noncomputable section

attribute [local instance] Complex.finrank_real_complex_fact

namespace Kleinian.Uniformisation

/-- A closed complex curve covered by the upper half-plane, with a discrete cocompact group of
Möbius transformations as deck group. -/
theorem exists_orbitCurve :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsManifold 𝓘(ℂ) ω S) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ S) (Γ : Subgroup PSL(2, ℝ))
      (q : ℍ → S), CompactSpace S ∧ T2Space S ∧ DiscreteTopology Γ ∧ IsCoveringMap q ∧
        Surjective q ∧
        (∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w) ∧
        ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω q ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q ∧
        ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K := by
  obtain ⟨ρ, hinj, hdisc, C, hC, hcov⟩ := FuchsianSurface.exists_cocompact_rep (le_refl 2)
  let Γ : Subgroup PSL(2, ℝ) := ρ.range
  let Δ : Subgroup SL(2, ℝ) := Γ.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have : DiscreteTopology Δ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk Γ
  let _ : MulAction Γ ℍ :=
    MulAction.compHom ℍ (Matrix.ProjectiveSpecialLinearGroup.toPGL.comp Γ.subtype)
  have hsmul : ∀ (a : Γ) (M : SL(2, ℝ)) (w : ℍ), (M : PSL(2, ℝ)) = a → a • w = M • w := by
    intro a M w hM
    show Matrix.ProjectiveSpecialLinearGroup.toPGL (a : PSL(2, ℝ)) • w = _
    rw [← hM]
    exact UpperHalfPlane.pglMk_smul _ w
  choose L hL using fun a : Γ => QuotientGroup.mk_surjective (a : PSL(2, ℝ))
  have : ContinuousConstSMul Γ ℍ := ⟨fun a => by
    simpa only [hsmul a (L a) _ (hL a)] using continuous_const_smul (L a)⟩
  have : ProperlyDiscontinuousSMul Γ ℍ := ⟨fun {K K'} hK hK' => by
    let l : Γ → Δ := fun a => ⟨L a, show (L a : PSL(2, ℝ)) ∈ Γ from (hL a).symm ▸ a.2⟩
    refine Finite.of_finite_image (f := l)
      ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Δ) hK hK').subset ?_)
      fun a _ b _ hab => Subtype.ext ((hL a).symm.trans
        ((congrArg (fun m : Δ => (m.1 : PSL(2, ℝ))) hab).trans (hL b)))
    rintro _ ⟨a, ⟨w, ⟨v, hv, rfl⟩, hw⟩, rfl⟩
    exact ⟨a • v, ⟨v, hv, (hsmul a (L a) v (hL a)).symm⟩, hw⟩⟩
  have hfree : ∀ (M : SL(2, ℝ)) (z : ℍ), (M : PSL(2, ℝ)) ∈ Γ → M • z = z →
      (M : PSL(2, ℝ)) = 1 := by
    rintro M z ⟨γ, hγ⟩ hz
    obtain ⟨n, hn, hpow⟩ := Teichmuller.exists_pow_eq_one_of_fix Δ M ⟨γ, hγ⟩ z hz
    have hγ1 : γ = 1 := Surface.eq_one_of_pow_eq_one_surfaceRelator le_rfl hn (hinj (by
      rw [map_pow, hγ, map_one]
      change (M : PSL(2, ℝ)) ^ n = 1
      rw [← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]))
    rw [← hγ, hγ1, map_one]
  have : IsCancelSMul Γ ℍ := isCancelSMul_iff_eq_one_of_smul_eq.2 fun a z haz =>
    Subtype.ext ((hL a).symm.trans (hfree (L a) z ((hL a).symm ▸ a.2)
      ((hsmul a (L a) z (hL a)).symm.trans haz)))
  let q : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
  have hm : IsQuotientCoveringMap q Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  have horb : ∀ z w, q z = q w ↔ ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z = w := by
    intro z w
    rw [eq_comm, hm.apply_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    exact ⟨fun ⟨a, ha⟩ => ⟨L a, (hL a).symm ▸ a.2, (hsmul a (L a) z (hL a)).symm.trans ha⟩,
      fun ⟨M, hM, h⟩ => ⟨⟨_, hM⟩, (hsmul _ M z rfl).trans h⟩⟩
  have hsm : ∀ a : Γ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℍ => a • w) := fun a => by
    refine (UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.toGL (L a))
      (by simp)).congr fun w => ?_
    exact hsmul a (L a) w (hL a)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ ℍ := UpperHalfPlane.isOpenEmbedding_coe.isManifold_singleton
  have hsmR : ∀ a : Γ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℍ => a • w) := fun a x => by
    have h := contMDiffAt_iff.1 (hsm a x)
    exact contMDiffAt_iff.2 ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  obtain ⟨K, hK, hKall⟩ : ∃ K : Set ℍ, IsCompact K ∧
      ∀ z : ℍ, ∃ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ ∧ M • z ∈ K := by
    refine ⟨(fun e : SL(2, ℝ) => e • UpperHalfPlane.I) '' C,
      hC.image UpperHalfPlane.isProperMap_smul_I.continuous, fun z => ?_⟩
    obtain ⟨e, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
    obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov e
    exact ⟨M⁻¹, ⟨γ⁻¹, by rw [map_inv, QuotientGroup.mk_inv, hM]⟩,
      ⟨c, hc, by rw [mul_smul, inv_smul_smul]⟩⟩
  have hcompact : CompactSpace (MulAction.orbitRel.Quotient Γ ℍ) := by
    refine ⟨?_⟩
    convert hK.image hm.continuous
    refine (eq_univ_of_forall fun y => ?_).symm
    obtain ⟨z, rfl⟩ := hm.surjective y
    obtain ⟨M, hM, hz⟩ := hKall z
    exact ⟨_, hz, ((horb z _).2 ⟨M, hM, rfl⟩).symm⟩
  exact ⟨MulAction.orbitRel.Quotient Γ ℍ, inferInstance, inferInstance,
    MulAction.isManifold_orbitRelQuotient hsm, MulAction.isManifold_orbitRelQuotient hsmR, Γ, q,
    hcompact, inferInstance, hdisc, hm.isCoveringMap, hm.surjective, horb,
    (MulAction.isLocalDiffeomorph_quotientMk hsm).contMDiff,
    (MulAction.isLocalDiffeomorph_quotientMk hsmR).contMDiff, K, hK, hKall⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A map holomorphic on the half-plane, read through a Möbius coordinate, is holomorphic and
smooth. -/
theorem contMDiffAt_comp_moebius {q : ℍ → S} (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω q)
    (hqR : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ q) (g : SL(2, ℂ)) (z : ℂ)
    (hden : g 1 0 * z + g 1 1 ≠ 0) (hpos : 0 < ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)).im) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w => q (ofComplex ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)))) z ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun w => q (ofComplex ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)))) z := by
  set m : ℂ → ℂ := fun w => (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)
  have hm : ContDiffAt ℂ ω m z := by fun_prop (disch := exact hden)
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w => ofComplex (m w)) z :=
    (UpperHalfPlane.contMDiffAt_ofComplex hpos).comp z hm.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => ofComplex (m w)) z := by
    have h := contMDiffAt_iff.1 h1
    exact contMDiffAt_iff.2 ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
  exact ⟨((hq _).comp z h1).mdifferentiableAt (by simp), (hqR _).comp z h2⟩

/-- **The Fuchsian example.**  Some closed complex curve has a representation of its fundamental
group that uniformises its structure `i` and the conjugate structure `-i`. -/
theorem exists_fuchsian_uniformisesPair :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
      (_ : IsManifold 𝓘(ℝ, ℂ) ∞ S) (s₀ : S) (X Y : Surface.ComplexStructure ℂ S)
      (ρ : FundamentalGroup S s₀ →* PSL(2, ℂ)),
      CompactSpace S ∧ (∀ (s : S) (v : ℂ), @Eq ℂ (X.J s v) (Complex.I * v)) ∧
        (∀ s, Y.J s = -X.J s) ∧ UniformisesPair X Y ρ := by
  obtain ⟨S, _, _, hω, hR, Γ, q, hcompact, -, -, hqc, hqs, hΓ, hq, hqR, K, hK, hcov⟩ :=
    exists_orbitCurve
  obtain ⟨X, hX⟩ := exists_mul_I_structure S
  let Y : Surface.ComplexStructure ℂ S :=
    ⟨fun p => -X.J p, X.contMDiff_J.neg_section, fun p => by
      rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg, X.J_comp_J]⟩
  have hdeck : ∀ M : SL(2, ℝ), (M : PSL(2, ℝ)) ∈ Γ → ∀ u, q (M • u) = q u := fun M hM u =>
    ((hΓ u (M • u)).2 ⟨M, hM, rfl⟩).symm
  -- the deck group as a representation
  set z₀ : ℍ := UpperHalfPlane.I
  have : SimplyConnectedSpace ℍ := by
    have := (convex_halfSpace_im_gt 0).contractibleSpace ⟨Complex.I, by simp⟩
    have := UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr UpperHalfPlane.range_coe) |>.contractibleSpace
    exact SimplyConnectedSpace.ofContractible _
  have : LocallyPathConnectedSpace ℍ := ChartedSpace.locallyPathConnectedSpace ℂ ℍ
  obtain ⟨δ, -, hδq, hδfree, hδtrans, -, hδmon⟩ :=
    hqc.exists_deckAction (x := q z₀) ⟨z₀, rfl⟩
  have hα' : ∀ γ, ∃ M : SL(2, ℝ), ∀ u, δ γ u = M • u := fun γ => by
    obtain ⟨M, hM, hMz⟩ := (hΓ z₀ (δ γ z₀)).1 (hδq γ z₀).symm
    refine ⟨M, fun u => congrFun (hqc.eq_of_comp_eq (δ γ).continuous (continuous_const_smul M)
      (funext fun v => ?_) z₀ hMz.symm) u⟩
    simp only [Function.comp_apply, hδq, hdeck M hM]
  choose α hα using hα'
  let A : FundamentalGroup S (q z₀) → SL(2, ℂ) := fun γ => complexMatrix (α γ)
  have hAu : ∀ γ (u : ℍ), moebiusAtInfinity (A γ) ((u : ℂ) : OnePoint ℂ) =
      (((δ γ u : ℍ) : ℂ) : OnePoint ℂ) := fun γ u => by
    rw [hα]; exact moebiusAtInfinity_complexMatrix (α γ) u
  let ρ : FundamentalGroup S (q z₀) →* PSL(2, ℂ) :=
    MonoidHom.mk' (fun γ => (A γ : PSL(2, ℂ))) fun a b => by
      rw [← QuotientGroup.mk_mul, ← map_mul]
      refine mk_eq_mk_of_moebiusAtInfinity_eq fun x =>
        moebiusAtInfinity_complexMatrix_congr (fun u => ?_) x
      rw [mul_smul, ← hα, ← hα, ← hα, map_mul]
      rfl
  have hρ : ∀ γ (g : SL(2, ℂ)), (g : PSL(2, ℂ)) = ρ γ → ∀ x,
      moebiusAtInfinity g x = moebiusAtInfinity (A γ) x := fun γ g hg x =>
    moebiusAtInfinity_eq_of_coe_eq (show (g : PSL(2, ℂ)) = A γ from hg) x
  have hinj : Function.Injective ρ := (injective_iff_map_eq_one ρ).2 fun γ hγ => by
    refine hδfree γ z₀ (UpperHalfPlane.ext (OnePoint.coe_injective ?_))
    rw [← hAu, ← hρ γ 1 ((QuotientGroup.mk_one _).trans hγ.symm), moebiusAtInfinity_one]
  have hdisc : DiscreteTopology ρ.range := by
    obtain ⟨e, hze, hqe⟩ := hqc.isLocalHomeomorph z₀
    refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2
      ⟨(QuotientGroup.mk : SL(2, ℂ) → _) '' {g | moebiusAtInfinity g ((z₀ : ℂ) : OnePoint ℂ) ∈
        (((↑) : ℂ → OnePoint ℂ) '' (UpperHalfPlane.coe '' e.source))}, ?_, ?_⟩)
    · exact QuotientGroup.isOpenMap_coe _ ((OnePoint.isOpen_image_coe.2
        (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ e.open_source)).preimage
          (OnePoint.continuous_sl_smul_left _))
    · ext ⟨y, γ, rfl⟩
      simp only [mem_preimage, mem_image, mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one]
      constructor
      · rintro ⟨g, hg, he⟩
        obtain ⟨_, ⟨u, hu, rfl⟩, hH⟩ := hg
        rw [hρ γ g he, hAu] at hH
        have hu' : u = δ γ z₀ := UpperHalfPlane.ext (OnePoint.coe_injective hH)
        have heq : e u = e z₀ := by rw [← hqe, hu', hδq]
        rw [hδfree γ z₀ (hu'.symm.trans (e.injOn hu hze heq)), map_one]
      · intro he
        refine ⟨1, ?_, (QuotientGroup.mk_one _).trans he.symm⟩
        exact ⟨_, ⟨z₀, hze, rfl⟩, (moebiusAtInfinity_one _).symm⟩
  -- the halves of the sphere
  have hlower : conjSphere '' upperSphere = lowerSphere :=
    Subset.antisymm mapsTo_conjSphere_upper.image_subset fun p hp =>
      ⟨conjSphere p, mapsTo_conjSphere_lower hp, conjSphere_conjSphere p⟩
  have hinv : ∀ g : SL(2, ℂ), (g : PSL(2, ℂ)) ∈ ρ.range →
      moebiusAtInfinity g '' upperSphere = upperSphere ∧
        moebiusAtInfinity g '' lowerSphere = lowerSphere := by
    rintro g ⟨γ, hγ⟩
    rw [funext (hρ γ g hγ.symm)]
    exact image_complexMatrix_half (α γ)
  have hmem : ∀ g : SL(2, ℂ), (g : PSL(2, ℂ)) ∈ ρ.range → ∀ {V : Set (OnePoint ℂ)},
      moebiusAtInfinity g '' V = V → ∀ x, moebiusAtInfinity g x ∈ V ↔ x ∈ V := by
    intro g _ V hV x
    conv_lhs => rw [← hV]
    exact (moebiusHomeomorph g).injective.mem_set_image
  obtain ⟨hlim, hlimc⟩ := pslLimitSet_eq_image_realCircle hdisc (Homeomorph.refl _)
    (fun g hg => by simpa using hmem g hg (hinv g hg).1)
    (fun g hg => by simpa using hmem g hg (hinv g hg).2)
    (K := ((↑) : ℂ → OnePoint ℂ) '' (UpperHalfPlane.coe '' K))
    ((hK.image UpperHalfPlane.continuous_coe).image OnePoint.continuous_coe)
    (by rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩; exact ⟨_, ⟨_, u.im_pos, rfl⟩, rfl⟩)
    (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨N, hN, hNK⟩ := hcov ⟨z, hz⟩
      obtain ⟨γ, hγ⟩ := hδtrans (N • ⟨z, hz⟩) ⟨z, hz⟩ (hdeck N hN _)
      exact ⟨A γ, ⟨γ, rfl⟩, _, mem_image_of_mem _ (mem_image_of_mem _ hNK), by rw [hAu, hγ]; rfl⟩)
  -- the coverings
  let e₁ : ℍ ≃ₜ upperSphere :=
    (OnePoint.isOpenEmbedding_coe.comp UpperHalfPlane.isOpenEmbedding_coe).isEmbedding.toHomeomorph
      |>.trans (Homeomorph.setCongr (by rw [range_comp, UpperHalfPlane.range_coe]; rfl))
  have he₁ : ∀ u : ℍ, (e₁ u : OnePoint ℂ) = (u : ℂ) := fun u => rfl
  let e₂ : ℍ ≃ₜ lowerSphere :=
    e₁.trans ((conjSphere.image upperSphere).trans (Homeomorph.setCongr hlower))
  have he₂ : ∀ u : ℍ, (e₂ u : OnePoint ℂ) = ((conj (u : ℂ) : ℂ) : OnePoint ℂ) := fun u => rfl
  let P : Fin 2 → OnePoint ℂ → S := ![fun y => Option.elim y (q z₀) fun z => q (ofComplex z),
    fun y => Option.elim y (q z₀) fun z => q (ofComplex (conj z))]
  have hP₁ : ∀ z : ℂ, P 0 z = q (ofComplex z) := fun z => rfl
  have hP₂ : ∀ z : ℂ, P 1 z = q (ofComplex (conj z)) := fun z => rfl
  have hconj : ∀ γ (y z : ℂ), moebiusAtInfinity (A γ) ((conj y : ℂ) : OnePoint ℂ) =
      ((conj z : ℂ) : OnePoint ℂ) ↔ moebiusAtInfinity (A γ) (y : OnePoint ℂ) = z := fun γ y z => by
    rw [← conjSphere_coe, ← conjSphere_coe, ← conjSphere_moebiusAtInfinity (conj_complexMatrix _),
      conjSphere.injective.eq_iff]
  have hfib : ∀ u v : ℍ, q u = q v ↔
      ∃ g : SL(2, ℂ), (g : PSL(2, ℂ)) ∈ ρ.range ∧
        moebiusAtInfinity g ((u : ℂ) : OnePoint ℂ) = ((v : ℂ) : OnePoint ℂ) := fun u v => by
    constructor
    · intro h
      obtain ⟨γ, hγ⟩ := hδtrans u v h
      exact ⟨A γ, ⟨γ, rfl⟩, by rw [hAu, hγ]⟩
    · rintro ⟨g, ⟨γ, hγ⟩, he⟩
      rw [hρ γ g hγ.symm, hAu] at he
      rw [← UpperHalfPlane.ext (OnePoint.coe_injective he), hδq]
  have hmark : ∀ γ, ∃ (lp : Path (q z₀) (q z₀)) (Λ : I → ℍ), Continuous Λ ∧
      (∀ t, q (Λ t) = lp t) ∧ Λ 1 = z₀ ∧ δ γ z₀ = Λ 0 ∧
        FundamentalGroup.fromPath ⟦lp⟧ = γ := by
    intro γ
    obtain ⟨lp, hlp⟩ := Quotient.exists_rep (FundamentalGroup.toPath γ)
    obtain rfl : FundamentalGroup.fromPath ⟦lp⟧ = γ := by rw [hlp]
    set Λ : I → ℍ := fun t =>
      hqc.liftPath lp.symm.toContinuousMap z₀ (by simp) (unitInterval.symm t)
    have hΛc : Continuous Λ := (ContinuousMap.continuous _).comp unitInterval.continuous_symm
    have hΛ : ∀ t, q (Λ t) = lp t := fun t =>
      (congrFun (hqc.liftPath_lifts _ _ _) _).trans (by simp)
    have hΛ1 : Λ 1 = z₀ := by simp [Λ, hqc.liftPath_zero]
    refine ⟨lp, Λ, hΛc, hΛ, hΛ1, (hδmon _).trans ?_, rfl⟩
    have h := hqc.monodromy_mk_eq_of_lift lp.symm ⟨z₀, rfl⟩ (Γ := Λ ∘ unitInterval.symm)
      (hΛc.comp unitInterval.continuous_symm) (fun t => by simp [hΛ]) (by simpa using hΛ1)
    exact Eq.trans rfl (h.trans (by simp))
  refine ⟨S, inferInstance, inferInstance, hR, q z₀, X, Y, ρ, hcompact, hX, fun _ => rfl, hinj,
    hdisc, hlim ▸ isSimpleClosedCurve_image_realCircle _, ![upperSphere, lowerSphere],
    disjoint_upperSphere_lowerSphere, by simpa using hlimc.symm, fun i => ?_⟩
  have φ : upperSphere ≃ₜ Metric.ball (0 : ℂ) 1 :=
    ((sphereMoebius cayley).image upperSphere).trans ((Homeomorph.setCongr image_cayley_upper).trans
      (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (Metric.ball 0 1)).symm)
  fin_cases i
  · refine ⟨⟨φ⟩, P 0, OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_const continuous_im),
      fibre_eq_orbit_of_image_eq (fun g hg => (hinv g hg).1) ?_, ?_, ?_, fun g z hz => ?_, ?_⟩
    · intro y hy z hz
      obtain ⟨u, hu⟩ := e₁.surjective ⟨y, hy⟩
      obtain ⟨v, hv⟩ := e₁.surjective ⟨z, hz⟩
      obtain rfl : ((u : ℂ) : OnePoint ℂ) = y := congrArg Subtype.val hu
      obtain rfl : ((v : ℂ) : OnePoint ℂ) = z := congrArg Subtype.val hv
      rw [hP₁, hP₁, UpperHalfPlane.ofComplex_apply, UpperHalfPlane.ofComplex_apply]
      exact hfib u v
    · show IsCoveringMap (upperSphere.domRestrict (P 0))
      convert hqc.comp_homeomorph e₁.symm using 1
      funext a
      obtain ⟨u, rfl⟩ := e₁.surjective a
      simp [hP₁, he₁]
    · intro s _
      obtain ⟨u, rfl⟩ := hqs s
      exact ⟨_, (e₁ u).2, by rw [he₁, hP₁, UpperHalfPlane.ofComplex_apply]⟩
    · obtain ⟨w, hw, hgz⟩ := hz
      have hden : g 1 0 * z + g 1 1 ≠ 0 := fun e =>
        OnePoint.coe_ne_infty w (hgz.trans (moebiusAtInfinity_coe_pole e))
      rw [moebiusAtInfinity_coe_div hden, OnePoint.coe_eq_coe] at hgz
      obtain ⟨hc, hr⟩ := contMDiffAt_comp_moebius hq hqR g z hden (hgz ▸ hw)
      have hev : (fun w : ℂ => P 0 (moebiusAtInfinity g w)) =ᶠ[𝓝 z]
          fun w => q (ofComplex ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1))) := by
        filter_upwards [(isOpen_ne.preimage (by fun_prop :
          Continuous fun w : ℂ => g 1 0 * w + g 1 1)).mem_nhds hden] with w hw
        rw [moebiusAtInfinity_coe_div hw, hP₁]
      exact ⟨hr.congr_of_eventuallyEq hev, fun v =>
        (mfderiv_real_mul_I (hc.congr_of_eventuallyEq hev) v).trans (hX _ _).symm⟩
    · refine ⟨_, (e₁ z₀).2, by rw [he₁, hP₁, UpperHalfPlane.ofComplex_apply], fun γ g hg => ?_⟩
      obtain ⟨lp, Λ, hΛc, hΛ, hΛ1, hΛ0, hlp⟩ := hmark γ
      exact ⟨{ toFun := fun t => (e₁ (Λ t) : OnePoint ℂ)
               continuous_toFun := continuous_subtype_val.comp (e₁.continuous.comp hΛc)
               source' := by rw [hρ γ g hg, he₁, he₁, hAu, hΛ0]
               target' := by rw [hΛ1] },
        lp, fun t => (e₁ (Λ t)).2,
        fun t => by
          show P 0 (e₁ (Λ t) : OnePoint ℂ) = lp t
          rw [he₁, hP₁, UpperHalfPlane.ofComplex_apply, hΛ],
        hlp⟩
  · refine ⟨⟨((Homeomorph.setCongr hlower).symm.trans (conjSphere.image upperSphere).symm).trans φ⟩,
      P 1, OnePoint.isOpen_image_coe.2 (isOpen_lt continuous_im continuous_const),
      fibre_eq_orbit_of_image_eq (fun g hg => (hinv g hg).2) ?_, ?_, ?_, fun g z hz => ?_, ?_⟩
    · intro y hy z hz
      obtain ⟨u, hu⟩ := e₂.surjective ⟨y, hy⟩
      obtain ⟨v, hv⟩ := e₂.surjective ⟨z, hz⟩
      obtain rfl : ((conj (u : ℂ) : ℂ) : OnePoint ℂ) = y := congrArg Subtype.val hu
      obtain rfl : ((conj (v : ℂ) : ℂ) : OnePoint ℂ) = z := congrArg Subtype.val hv
      rw [hP₂, hP₂, conj_conj, conj_conj, UpperHalfPlane.ofComplex_apply,
        UpperHalfPlane.ofComplex_apply, hfib u v]
      refine exists_congr fun g => and_congr_right fun hg => ?_
      obtain ⟨γ, hγ⟩ := hg
      rw [hρ γ g hγ.symm, hρ γ g hγ.symm, hconj]
    · show IsCoveringMap (lowerSphere.domRestrict (P 1))
      convert hqc.comp_homeomorph e₂.symm using 1
      funext a
      obtain ⟨u, rfl⟩ := e₂.surjective a
      simp [hP₂, he₂]
    · intro s _
      obtain ⟨u, rfl⟩ := hqs s
      exact ⟨_, (e₂ u).2, by rw [he₂, hP₂, conj_conj, UpperHalfPlane.ofComplex_apply]⟩
    · obtain ⟨w, hw, hgz⟩ := hz
      have hden : g 1 0 * z + g 1 1 ≠ 0 := fun e =>
        OnePoint.coe_ne_infty w (hgz.trans (moebiusAtInfinity_coe_pole e))
      rw [moebiusAtInfinity_coe_div hden, OnePoint.coe_eq_coe] at hgz
      set g' : SL(2, ℂ) := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g
      have hg' : ∀ i j, g' i j = conj (g i j) := fun i j => rfl
      have hval : ∀ w : ℂ, conj ((g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)) =
          (g' 0 0 * conj w + g' 0 1) / (g' 1 0 * conj w + g' 1 1) := fun w => by
        simp [hg', map_div₀]
      have hden' : g' 1 0 * conj z + g' 1 1 ≠ 0 := by
        simp only [hg', ← map_mul, ← map_add]
        exact fun e => hden ((map_eq_zero _).1 e)
      obtain ⟨hc, hr⟩ := contMDiffAt_comp_moebius hq hqR g' (conj z) hden'
        (by rw [← hval, ← hgz, conj_im]; exact neg_pos.2 hw)
      set G : ℂ → S :=
        fun w => q (ofComplex ((g' 0 0 * w + g' 0 1) / (g' 1 0 * w + g' 1 1)))
      have hev : (fun w : ℂ => P 1 (moebiusAtInfinity g w)) =ᶠ[𝓝 z] fun w => G (conj w) := by
        filter_upwards [(isOpen_ne.preimage (by fun_prop :
          Continuous fun w : ℂ => g 1 0 * w + g 1 1)).mem_nhds hden] with w hw
        rw [moebiusAtInfinity_coe_div hw, hP₂, hval]
      refine ⟨(hr.comp z conjCLE.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq hev,
        fun v => ?_⟩
      have hd : ∀ v : ℂ,
          @Eq ℂ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => P 1 (moebiusAtInfinity g w)) z v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (conj z) (starRingEnd ℂ v)) := fun v => by
        rw [hev.mfderiv_eq]
        have h := mfderiv_comp_apply z (hr.mdifferentiableAt (by simp))
          (conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.mdifferentiableAt v
        rw [mfderiv_eq_fderiv] at h
        have h2 : fderiv ℝ (conjCLE : ℂ →L[ℝ] ℂ) z v = conj v :=
          DFunLike.congr_fun (conjCLE : ℂ →L[ℝ] ℂ).fderiv v
        exact h.trans (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (conj z)) h2)
      have hI := mfderiv_real_mul_I hc (conj v)
      have key : ∀ (x : S) (u : ℂ), @Eq ℂ (Y.J x u) (-(Complex.I * u)) := fun x u =>
        (show @Eq ℂ (Y.J x u) (-@id ℂ (X.J x u)) from rfl).trans (congrArg Neg.neg (hX x u))
      refine (hd _).trans (Eq.trans ?_ (key _ _).symm)
      let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G (conj z)
      have h3 : L (starRingEnd ℂ (Complex.I * v)) = -(Complex.I * L (starRingEnd ℂ v)) := by
        rw [map_mul, conj_I, neg_mul, map_neg]
        exact congrArg Neg.neg hI
      exact h3.trans (congrArg (fun u : ℂ => -(Complex.I * u)) (hd v).symm)
    · refine ⟨_, (e₂ z₀).2, by rw [he₂, hP₂, conj_conj, UpperHalfPlane.ofComplex_apply],
        fun γ g hg => ?_⟩
      obtain ⟨lp, Λ, hΛc, hΛ, hΛ1, hΛ0, hlp⟩ := hmark γ
      exact ⟨{ toFun := fun t => (e₂ (Λ t) : OnePoint ℂ)
               continuous_toFun := continuous_subtype_val.comp (e₂.continuous.comp hΛc)
               source' := by rw [hρ γ g hg, he₂, he₂, eq_comm, hconj, hAu, hΛ0]
               target' := by rw [hΛ1] },
        lp, fun t => (e₂ (Λ t)).2,
        fun t => by
          show P 1 (e₂ (Λ t) : OnePoint ℂ) = lp t
          rw [he₂, hP₂, conj_conj, UpperHalfPlane.ofComplex_apply, hΛ],
        hlp⟩

end Kleinian.Uniformisation

end
