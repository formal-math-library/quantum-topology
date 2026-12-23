/-
The determinants of the Szegő kernel as holomorphic functions on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.DisjointSupport
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.HiggsValue
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.NearDeterminant
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Curves
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Holomorphic

/-!
# Determinants of the Szegő kernel on the moduli space

The determinants of the Szegő kernel are functions on the moduli space, off the classes with
spinors, and the trace-free parts of its compositions are their differentials.  So the conjugates of
the determinants are holomorphic.

## Main results

* `FurtherTheory.Faithful.isHiggsField_szegoHiggs`: the compositions as twisted holomorphic forms.
* `FurtherTheory.Faithful.dComplex_szegoDet`: the differentials of the determinants.
* `FurtherTheory.Faithful.isHolomorphicFunctionAt_szegoDet`: the conjugates of the determinants are
  holomorphic.
* `FurtherTheory.Faithful.IsHiggsForm.eq_add_log`: fields that differ by a multiple of the
  compositions.
-/

open Complex FlatConnection Function MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

/-- The compositions for conjugate representations are conjugate. -/
theorem IsSzegoKernel.szegoHiggs_conj {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {z w x : ℂ} (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S') (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (k : Matrix.specialUnitaryGroup (Fin 2) ℂ) (hk : ∀ γ, ρ' γ = k * ρ γ * k⁻¹)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (ι γ) w ≠ z)
    (hx : x ∈ upperHalfPlaneSet) :
    szegoHiggs S' z w x = k.1 * szegoHiggs S z w x * star k.1 := by
  have h1 : k.1 * star k.1 = 1 := Matrix.mem_unitaryGroup_iff.1 k.2.1
  have h2 : star k.1 * k.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 k.2.1
  have h3 := fun {z w : ℂ} => hS'.eq (z := z) (w := w)
    (hS.conjugate h1 fun γ => congrArg Subtype.val (hk γ)) h hfree
  obtain ⟨f, hf, hfg⟩ := hS.exists_analyticAt_traceFreePart h hfree hz hw hn hx
  rw [szegoHiggs, szegoHiggs, regularise_eq hfg hf.continuousAt]
  refine regularise_eq (g := fun x => k.1 * f x * star k.1) ?_
    ((continuousAt_const.mul hf.continuousAt).mul continuousAt_const)
  filter_upwards [hfg, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with y hy hyU
  rw [← hy, ← traceFreePart_conj h1, h3 hyU hw, h3 hw hz, h3 hz hyU]
  simp only [mul_assoc, ← mul_assoc (star k.1) k.1, h2, one_mul]

section Pairing

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ} {n : ℕ}
  {b b' p : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The pairing depends only on the form on the half-plane. -/
theorem higgsPairing_congr (hχ : IsCutoff ι χ) (h : ∀ x ∈ upperHalfPlaneSet, b x = b' x) :
    higgsPairing χ b p = higgsPairing χ b' p := by
  rw [higgsPairing, higgsPairing]
  congr 2
  refine funext fun x => ?_
  by_cases hx : x ∈ upperHalfPlaneSet
  · rw [h x hx]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hχ.tsupport_subset h), zero_smul, zero_smul]

/-- The pairing is linear in the form. -/
theorem higgsPairing_add_smul (hχ : IsCutoff ι χ) (hb : ContinuousOn b upperHalfPlaneSet)
    (hb' : ContinuousOn b' upperHalfPlaneSet) (hp : ContDiffOn ℝ ∞ p upperHalfPlaneSet) (c : ℂ) :
    higgsPairing χ (fun x => b x + c • b' x) p = higgsPairing χ b p + c * higgsPairing χ b' p := by
  have h1 : ∀ {b : ℂ → Matrix (Fin n) (Fin n) ℂ}, ContinuousOn b upperHalfPlaneSet →
      Integrable fun x => χ x • (b x * dzbar p x).trace := fun hb => integrable_cutoff hχ
    (continuous_id.matrix_trace.comp_continuousOn (hb.mul
      (continuousOn_dz isOpen_upperHalfPlaneSet (hp.of_le (by simp))).2))
  have h2 : (fun x => χ x • ((b x + c • b' x) * dzbar p x).trace) = fun x =>
      χ x • (b x * dzbar p x).trace + c * χ x • (b' x * dzbar p x).trace := funext fun x => by
    rw [add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul, smul_add, smul_eq_mul,
      mul_smul_comm]
  rw [higgsPairing, higgsPairing, higgsPairing, h2, integral_add (h1 hb) ((h1 hb').const_mul c),
    integral_const_mul]
  ring

end Pairing

/-- Every tangent vector of the moduli space is the velocity of a curve of representations, with a
smooth matrix function that is equivariant for it. -/
theorem exists_curve_isAffineSection {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) (ρ : IrreducibleRep g n d)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) : letI := Q.charted
    ∃ (γ : ℝ → IrreducibleRep g n d) (p : ℂ → Matrix (Fin n) (Fin n) ℂ), IsSmoothRepCurve γ ∧
      γ 0 = ρ ∧ IsAffineSection h ρ (fun x => velocity γ (FreeGroup.of x)) p ∧
        (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin (moduliDim g n))) = v := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le
    Q.two_le_genus) ρ
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨γ, hγ, rfl, hγc⟩ := exists_curve ρ c
  obtain ⟨p, -, hp, -⟩ := exists_isAffineSection_disjoint Q.two_le_genus hh c c
  rw [← hγc] at hp
  exact ⟨γ, p, hγ, rfl, hp, (hL.mfderiv_eq γ hγ rfl).trans (congrArg L (Subtype.ext hγc))⟩

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {z w : ℂ}

/-- The values at the generators. -/
theorem surfaceHom_of_eq_holonomy (ρ : IrreducibleRep g 2 0) (x : Fin g × Fin 2) :
    (surfaceHom ρ.1 (PresentedGroup.of x)).1 = ρ.holonomy (FreeGroup.of x) := by
  rw [surfaceHom_of, IrreducibleRep.holonomy, FreeGroup.lift_apply_of]

/-- The classes without spinors form an open set. -/
theorem isClosed_spinorLocus (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) :
    IsClosed (spinorLocus h) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun m hm => ?_)
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective m
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have h1 := (isSpinorFamily_surfaceHom hg (h := fun _ : ℝ => h) (fun _ => hh) (z := 0)
    (fun _ _ _ => contDiffAt_const) (leftInverse_invFun injective_entries)
      ρ).eventually_hasNoSpinor (by
        rw [leftInverse_invFun injective_entries ρ]
        exact mk_notMem_spinorLocus.1 hm)
  have h2 : Tendsto (fun ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0) =>
      ((0 : ℝ), entries ρ)) (𝓝 ρ) (𝓝[univ ×ˢ varietyEntries g 2 0] (0, entries ρ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.prodMk continuous_entries).tendsto ρ)
      (Eventually.of_forall fun _ => ⟨mem_univ _, mem_range_self _⟩)
  have h3 := isOpenQuotientMap_mk.isOpenMap.image_mem_nhds (h2.eventually h1)
  refine mem_of_superset h3 ?_
  rintro _ ⟨ρ', hρ', rfl⟩
  have h4 : HasNoSpinor (markingHom h) (surfaceHom (invFun entries (entries ρ'))) := hρ'
  rw [leftInverse_invFun injective_entries ρ'] at h4
  exact mk_notMem_spinorLocus.2 h4

/-- **The compositions of the Szegő kernel** form a field of twisted holomorphic forms. -/
theorem isHiggsField_szegoHiggs (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hn : ∀ γ, moebius (markingHom h γ) w ≠ z) : IsHiggsField h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      fun ρ => szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ.1)) z w := by
  have hpc := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  have hS : ∀ ρ : IrreducibleRep g 2 0, ρ.toModuli ∈ Subtype.val ⁻¹' (spinorLocus h)ᶜ →
      IsSzegoKernel (markingHom h) (surfaceHom ρ.1) (szegoKernel (markingHom h) (surfaceHom ρ.1)) :=
    fun ρ hρ => (mk_notMem_spinorLocus.1 hρ).isSzegoKernel hpc hfree
  refine ⟨fun ρ hρ => ?_, fun ρ ρ' k hρ hk x hx => ?_⟩
  · refine isAdjointDifferential_of_moebius (fun x hx => ((hS ρ hρ).analyticAt_szegoHiggs hpc hfree
      hz hw hn hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hS ρ hρ).trace_szegoHiggs hpc hfree hz hw hn hx) fun y x hx => ?_
    rw [← markingHom_of hg hh, (hS ρ hρ).szegoHiggs_moebius hpc hfree hz hw hn _ hx,
      ← surfaceHom_of_eq_holonomy, deriv_moebius_eq _ hx,
      inv_smul_smul₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hx))]
  · obtain rfl : conjugate k ρ = ρ' :=
      irreducibleRep_ext fun x => by rw [holonomy_conjugate, hk]
    exact (hS ρ hρ).szegoHiggs_conj (hS _ (toModuli_conjugate k ρ ▸ hρ)) hpc hfree k
      (surfaceHom_smul ρ.1 _) hz hw hn hx

/-- The determinant along a curve of representations. -/
theorem hasDerivAt_szegoDet {γ : ℝ → IrreducibleRep g 2 0} {χ : ℂ → ℝ}
    {p : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hz : z ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hn : ∀ γ, moebius (markingHom h γ) w ≠ z) (hχ : IsCutoff (markingHom h) χ)
    (hγ : IsSmoothRepCurve γ)
    (hp : IsAffineSection h (γ 0) (fun x => velocity γ (FreeGroup.of x)) p)
    (h0 : Quotient.mk'' (γ 0).1 ∉ spinorLocus h) :
    HasDerivAt (fun t => szegoDet h z w (Quotient.mk'' (γ t).1)) (higgsPairing χ
      (szegoHiggs (szegoKernel (markingHom h) (surfaceHom (γ 0).1)) z w) p) 0 := by
  have hpc := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  have h1 : ∀ᶠ t in 𝓝 0, Quotient.mk'' (γ t).1 ∉ spinorLocus h := by
    have h2 : ContinuousAt (fun t => (Quotient.mk'' (γ t).1 : SpecialUnitaryModuli g 2 0)) 0 :=
      isOpenQuotientMap_mk.continuous.continuousAt.comp
        (continuous_subtype_val.continuousAt.comp (isSmoothRepCurve_iff.1 hγ 0).continuousAt)
    exact h2.eventually ((isClosed_spinorLocus hg hh).isOpen_compl.mem_nhds h0)
  have hS := h1.mono fun t ht => (mk_notMem_spinorLocus.1 ht).isSzegoKernel hpc hfree
  refine (hasDerivAt_det_szegoKernel (markingHom_of hg hh) hpc hfree hχ hγ
    (fun t => surfaceHom_of_eq_holonomy (γ t)) hS hp hz hw hn).congr_of_eventuallyEq ?_
  filter_upwards [hS] with t ht using szegoDet_mk hg hh ht hz hw

/-- The determinants are smooth in the marking and the matrix entries of the representation. -/
theorem isEntrySmoothAt_szegoDet {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {t : T}
    {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g) (hh : ∀ t, IsTeichmullerPoint (h t))
    (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun t => (markedGenerator (h t) x).1 i j) t)
    {ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)}
    (hρ : Quotient.mk'' ρ ∉ spinorLocus (h t)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (markingHom (h t) γ) w ≠ z) :
    IsEntrySmoothAt (fun t ρ => szegoDet (h t) z w (Quotient.mk'' ρ)) t ρ := by
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have hr : LeftInverse (invFun entries) (entries : centralHolonomyVariety g _
    (specialUnitaryCentre 2 0) → _) := leftInverse_invFun injective_entries
  have hF := isSpinorFamily_surfaceHom hg hh hs hr ρ
  have h0 : HasNoSpinor (markingHom (h t)) (surfaceHom (invFun entries (entries ρ))) := by
    rw [hr ρ]
    exact mk_notMem_spinorLocus.1 hρ
  have hS := (hF.eventually_hasNoSpinor h0).mono fun y hy => hy.isSzegoKernel
    (isProperCocompact_markingHom hg (hh y.1)) (eq_one_of_moebius_markingHom hg (hh y.1))
  obtain ⟨Φ, hΦ, hΦS⟩ := isEntrySmoothAt_of_isSmoothWithin (isSmoothWithin_det fun i k =>
    (hF.isSmoothWithin_szegoKernel (eq_one_of_moebius_markingHom hg (hh t)) h0 hS hz hw hn i k).comp
      (φ := fun y => (y, z, w)) (t := univ ×ˢ varietyEntries g 2 0) (by fun_prop)
        (eventually_mem_nhdsWithin.mono fun y hy => ⟨hy, mem_univ _⟩))
  refine ⟨Φ, hΦ, ?_⟩
  have h1 : Tendsto (fun y : T × centralHolonomyVariety g _ (specialUnitaryCentre 2 0) =>
      (y.1, entries y.2)) (𝓝 (t, ρ)) (𝓝[univ ×ˢ varietyEntries g 2 0] (t, entries ρ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_fst.prodMk (continuous_entries.comp continuous_snd)).tendsto (t, ρ))
      (Eventually.of_forall fun _ => ⟨mem_univ _, mem_range_self _⟩)
  filter_upwards [hΦS, h1.eventually hS] with y hy hyS
  rw [← hy]
  rw [hr y.2] at hyS ⊢
  exact szegoDet_mk hg (hh y.1) hyS hz hw

section Moduli

variable (Q : QuantumModuli g 2 0) (hh : IsTeichmullerPoint h) (hz : z ∈ upperHalfPlaneSet)
  (hw : w ∈ upperHalfPlaneSet) (hn : ∀ γ, moebius (markingHom h γ) w ≠ z)
include hh hz hw hn

/-- The determinants are smooth functions on the moduli space. -/
theorem contMDiffAt_szegoDet {m : irreducibleModuli g 2 0} (hm : m.1 ∉ spinorLocus h) :
    letI := Q.charted
    ContMDiffAt (𝓡 (moduliDim g 2)) 𝓘(ℝ, ℂ) ∞
      (fun m : irreducibleModuli g 2 0 => szegoDet h z w m.1) m := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  have h1 := (isEntrySmoothAt_szegoDet (T := ℝ) (h := fun _ => h) (t := 0) Q.two_le_genus
    (fun _ => hh) (fun _ _ _ => contDiffAt_const) hm hz hw hn).contMDiffAt Q.smooth_iff
      (two_pos.trans_le Q.two_le_genus)
  exact h1.comp ρ.toModuli (contMDiffAt_const.prodMk contMDiffAt_id)

/-- **The differential of the conjugate of the determinant** is the one-form of the compositions of
the Szegő kernel. -/
theorem dComplex_szegoDet
    {β : irreducibleModuli g 2 0 → EuclideanSpace ℝ (Fin (moduliDim g 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ.1)) z w) β)
    {m : irreducibleModuli g 2 0} (hm : m.1 ∉ spinorLocus h) : letI := Q.charted
    dComplex (𝓡 (moduliDim g 2)) (fun m : irreducibleModuli g 2 0 => conj (szegoDet h z w m.1)) m =
      β m := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨χ, hχ⟩ := exists_isCutoff (isProperCocompact_markingHom hg hh)
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨γ, p, hγ, rfl, hp, rfl⟩ := exists_curve_isAffineSection Q hh ρ v
  have h1 := conjCLE.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_szegoDet hg hh hz hw hn hχ hγ hp hm)
  have h2 := conjCLE.contDiff.contMDiff.contMDiffAt.comp _
    (contMDiffAt_szegoDet Q hh hz hw hn hm)
  have h3 := mfderiv_comp (0 : ℝ) (h2.mdifferentiableAt (by simp))
    ((IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le hg)
      (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
  rw [hβ γ χ p _ hγ hm (markingHom_of hg hh) hχ hp]
  refine (congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) (h3.symm.trans
    h1.hasFDerivAt.hasMFDerivAt.mfderiv)).trans ?_
  simp

/-- **The conjugate of the determinant** of the Szegő kernel at two points is a holomorphic function
on the moduli space. -/
theorem isHolomorphicFunctionAt_szegoDet {m : irreducibleModuli g 2 0} (hm : m.1 ∉ spinorLocus h) :
    letI := Q.charted
    IsHolomorphicFunctionAt (𝓡 (moduliDim g 2)) (Q.complexStructure h hh)
      (fun m : irreducibleModuli g 2 0 => conj (szegoDet h z w m.1)) m := by
  let := Q.charted
  obtain ⟨β, hβJ, hβ⟩ :=
    exists_higgsForm Q h hh (isHiggsField_szegoHiggs Q.two_le_genus hh hz hw hn)
  refine ⟨conjCLE.contDiff.contMDiff.contMDiffAt.comp _ (contMDiffAt_szegoDet Q hh hz hw hn hm),
    fun v => ?_⟩
  rw [dComplex_szegoDet Q hh hz hw hn hβ hm, hβJ m hm]

/-- The differential of the conjugate of the determinant as a one-form. -/
theorem isHiggsForm_szegoDet : letI := Q.charted
    IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ.1)) z w)
      fun m => dComplex (𝓡 (moduliDim g 2))
        (fun m : irreducibleModuli g 2 0 => conj (szegoDet h z w m.1)) m := by
  let := Q.charted
  obtain ⟨β, -, hβ⟩ :=
    exists_higgsForm Q h hh (isHiggsField_szegoHiggs Q.two_le_genus hh hz hw hn)
  exact fun γ χ p ι hγ hm hι hχ hp => (DFunLike.congr_fun
    (dComplex_szegoDet Q hh hz hw hn hβ hm) _).trans (hβ γ χ p ι hγ hm hι hχ hp)

/-- **Adding a multiple of the compositions** to a field changes its one-form by the logarithmic
derivative of the determinant. -/
theorem IsHiggsForm.eq_add_log {O : Set (irreducibleModuli g 2 0)}
    (hO : O ⊆ Subtype.val ⁻¹' (spinorLocus h)ᶜ)
    {b b' : IrreducibleRep g 2 0 → ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {β β' : irreducibleModuli g 2 0 → EuclideanSpace ℝ (Fin (moduliDim g 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h O b β) (hβ' : IsHiggsForm Q h O b' β')
    (hb : ∀ ρ : IrreducibleRep g 2 0, ρ.toModuli ∈ O → ContinuousOn (b ρ) upperHalfPlaneSet)
    (hbb' : ∀ ρ : IrreducibleRep g 2 0, ρ.toModuli ∈ O → ∀ x ∈ upperHalfPlaneSet, b' ρ x = b ρ x +
      (szegoDet h z w ρ.toModuli.1)⁻¹ •
        szegoHiggs (szegoKernel (markingHom h) (surfaceHom ρ.1)) z w x)
    {m : irreducibleModuli g 2 0} (hm : m ∈ O) (v : EuclideanSpace ℝ (Fin (moduliDim g 2))) :
    letI := Q.charted
    β' m v = β m v + (conj (szegoDet h z w m.1))⁻¹ * dComplex (𝓡 (moduliDim g 2))
      (fun m : irreducibleModuli g 2 0 => conj (szegoDet h z w m.1)) m v := by
  let := Q.charted
  have hg := Q.two_le_genus
  have hpc := isProperCocompact_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  obtain ⟨γ, p, hγ, rfl, hp, rfl⟩ := exists_curve_isAffineSection Q hh ρ v
  have hι := markingHom_of hg hh
  rw [hβ γ χ p _ hγ hm hι hχ hp, hβ' γ χ p _ hγ hm hι hχ hp,
    isHiggsForm_szegoDet Q hh hz hw hn γ χ p _ hγ (hO hm) hι hχ hp, ← map_inv₀, ← map_mul,
    ← map_add, ← higgsPairing_add_smul hχ (hb _ hm) ?_ hp.contDiffOn]
  · exact congrArg conj (higgsPairing_congr hχ (hbb' _ hm))
  · exact fun x hx => ((mk_notMem_spinorLocus.1 (hO hm)).isSzegoKernel hpc
      (eq_one_of_moebius_markingHom hg hh)).analyticAt_szegoHiggs hpc
        (eq_one_of_moebius_markingHom hg hh) hz hw hn hx |>.continuousAt.continuousWithinAt

end Moduli

end FurtherTheory.Faithful
