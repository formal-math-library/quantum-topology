/-
Local sections of the prequantum line bundle from Szegő kernels.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LogCurvature
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.FormField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ThetaCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TripleFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedConjugate
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedFormula

/-!
# Local sections of the prequantum line bundle from Szegő kernels

In genus two there are, near every marking and every class, sections of the prequantum line bundle
whose ratios are the coordinates of the moduli space from the Szegő kernel.  Near a class with
spinors the kernel with a second pole gives the connection form.

## Main results

* `FurtherTheory.Faithful.exists_isFormField`: the constant terms of the kernels with a second pole.
* `FurtherTheory.Faithful.exists_isFrameAt_szegoCoordinates`: the sections.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- **The twisted constant terms** form a field over the classes near a given one. -/
theorem exists_isFormField {g : ℕ} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : ∀ z, IsTeichmullerPoint (h z))
    (hs : ∀ z x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z) {p q : ℂ}
    {U : Set T} {O : Set (SpecialUnitaryModuli g 2 0)}
    (hpq : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O →
      IsSeparatingPair (markingHom (h z)) (surfaceHom ρ) p q) :
    IsFormField h U O fun z ρ => twistedDiagonal (markingHom (h z)) (surfaceHom ρ) p q := by
  have hpc := fun z => isProperCocompact_markingHom hg (hh z)
  have hfree := fun z => eq_one_of_moebius_markingHom hg (hh z)
  refine ⟨fun z hz ρ hρ => isVarietyForm_of_moebius hg (hh z)
    (fun x hx => ((hpq z hz ρ hρ).analyticAt_twistedDiagonal (hpc z) (hfree z)
      hx).differentiableAt.differentiableWithinAt) fun γ x hx =>
      (hpq z hz ρ hρ).twistedDiagonal_moebius (hpc z) (hfree z) hx γ,
    fun z hz ρ hρ x hx => (hpq z hz ρ hρ).trace_twistedDiagonal (hpc z) (hfree z) hx,
    fun z hz ρ hρ k x hx => twistedDiagonal_conjugate (hpq z hz ρ hρ) (hpc z) (hfree z) hx
      ((hpq z hz ρ hρ).analyticAt_twistedDiagonal (hpc z) (hfree z) hx).continuousAt
      (Matrix.mem_unitaryGroup_iff.1 k.2.1)
        fun γ => congrArg Subtype.val (surfaceHom_smul ρ (ConjAct.toConjAct k) γ),
    fun z hz ρ hρ x hx => ?_⟩
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have hr := leftInverse_invFun (injective_entries (g := g) (n := 2) (d := 0))
  obtain ⟨F, hF, hFS⟩ := (isSpinorFamily_surfaceHom hg hh (hs z) hr
    ρ).isSmoothWithin_twistedDiagonal (hfree z) (by rw [hr ρ]; exact hpq z hz ρ hρ) hx
  refine ⟨fun y => F ((y.1.1, y.2), y.1.2), ContDiffAt.comp (g := F)
    (f := fun y : (T × ℂ) × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => ((y.1.1, y.2), y.1.2)) _ hF
      (by fun_prop), ?_⟩
  have h1 : Tendsto (fun y : (T × ℂ) × centralHolonomyVariety g _ (specialUnitaryCentre 2 0) =>
      ((y.1.1, entries y.2), y.1.2)) (𝓝 ((z, x), ρ))
      (𝓝[(univ ×ˢ varietyEntries g 2 0) ×ˢ univ] ((z, entries ρ), x)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (Continuous.tendsto
      (((continuous_fst.comp continuous_fst).prodMk (continuous_entries.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst)) ((z, x), ρ))
      (Eventually.of_forall fun _ => ⟨⟨mem_univ _, mem_range_self _⟩, mem_univ _⟩)
  refine (h1.eventually hFS).mono fun y hy => ?_
  beta_reduce at hy
  rwa [hr y.2] at hy

/-- Points that are not in one orbit are not in one orbit for nearby actions. -/
theorem eventually_forall_moebius_ne_of_continuousAt {X : Type*} [TopologicalSpace X] {Γ : Type*}
    [Group Γ] {ι : X → Γ →* SL(2, ℝ)} {z₀ : X} (h : IsProperCocompact (ι z₀))
    (hι : ∀ γ i j, ContinuousAt (fun z => ι z γ i j) z₀) {x p : ℂ} (hx : x ∈ upperHalfPlaneSet)
    (hp : p ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι z₀ γ) x ≠ p) :
    ∀ᶠ z in 𝓝 z₀, ∀ γ, moebius (ι z γ) x ≠ p := by
  obtain ⟨S, hS⟩ := exists_finset_moebius h hι isCompact_singleton (singleton_subset_iff.2 hx)
    isCompact_singleton (singleton_subset_iff.2 hp)
  filter_upwards [hS, (Filter.eventually_all_finset S).2 fun γ _ =>
    (Szego.tendsto_moebius hι γ hx).2.eventually_ne (hne γ)] with z h1 h2 γ h3
  exact h2 γ (h1 x rfl γ h3) h3

/-- The differential of the inverse of a function. -/
theorem dComplex_inv {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℂ} {m : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f m) (h0 : f m ≠ 0) (v : E) :
    dComplex I (fun x => (f x)⁻¹) m v = -((f m)⁻¹ * (f m)⁻¹ * dComplex I f m v) := by
  have h1 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => (f x)⁻¹) m :=
    (contDiffAt_inv ℝ h0).contMDiffAt.comp m hf
  have h2 := dComplex_mul hf h1 v
  rw [dComplex_congr ((hf.continuousAt.eventually_ne h0).mono fun x hx => mul_inv_cancel₀ hx),
    dComplex_const, _root_.zero_apply] at h2
  linear_combination -(f m)⁻¹ * h2 - dComplex I (fun x => (f x)⁻¹) m v * inv_mul_cancel₀ h0

/-- The one-form of a field is its one-form over smaller sets. -/
theorem IsHiggsForm.mono {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} {O O' : Set (irreducibleModuli g n d)}
    {b : IrreducibleRep g n d → ℂ → Matrix (Fin n) (Fin n) ℂ}
    {β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h O b β) (hO : O' ⊆ O) : IsHiggsForm Q h O' b β :=
  fun γ χ p ι h1 h2 => hβ γ χ p ι h1 (hO h2)

section Form

variable {g : ℕ} (Q : QuantumModuli g 2 0) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  (hh : IsTeichmullerPoint h) {O : Set (SpecialUnitaryModuli g 2 0)} {p q : ℂ}
  (hpq : ∀ ρ, Quotient.mk'' ρ ∈ O → IsSeparatingPair (markingHom h) (surfaceHom ρ) p q)
  {β β' : irreducibleModuli g 2 0 → EuclideanSpace ℝ (Fin (moduliDim g 2)) →L[ℝ] ℂ}
  (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
    (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β)
  (hβ' : IsHiggsForm Q h (Subtype.val ⁻¹' O)
    (fun ρ => twistedDiagonal (markingHom h) (surfaceHom ρ.1) p q) β')
include hh hpq hβ hβ'

/-- The one-forms of the constant terms of the two kernels differ by a logarithmic derivative. -/
theorem higgsForm_twistedDiagonal_eq {m : irreducibleModuli g 2 0}
    (hm : m.1 ∈ O \ spinorLocus h) (X : EuclideanSpace ℝ (Fin (moduliDim g 2))) :
    letI := Q.charted
    β' m X = β m X + (conj (szegoDet h p q m.1))⁻¹ * dComplex (𝓡 (moduliDim g 2))
      (fun m : irreducibleModuli g 2 0 => conj (szegoDet h p q m.1)) m X := by
  have hg := Q.two_le_genus
  have hpc := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  have hpq₀ := hpq ρ₀.1 hm.1
  have hS : ∀ ρ : IrreducibleRep g 2 0, ρ.toModuli.1 ∉ spinorLocus h →
      IsSzegoKernel (markingHom h) (surfaceHom ρ.1) (szegoKernel (markingHom h) (surfaceHom ρ.1)) :=
    fun ρ hρ => (mk_notMem_spinorLocus.1 hρ).isSzegoKernel hpc hfree
  refine IsHiggsForm.eq_add_log Q hh hpq₀.left_mem hpq₀.right_mem hpq₀.moebius_ne
    (O := Subtype.val ⁻¹' (O \ spinorLocus h)) (fun m hm => hm.2) (hβ.mono fun m hm => hm.2)
    (hβ'.mono fun m hm => hm.1) (fun ρ hρ x hx =>
      ((hS ρ hρ.2).differentiableAt_szegoDiagonal hx).continuousAt.continuousWithinAt)
    (fun ρ hρ x hx => ?_) hm X
  rw [(hS ρ hρ.2).twistedDiagonal_eq (hpq ρ.1 hρ.1) hpc hfree hx,
    ← szegoDet_mk hg hh (hS ρ hρ.2) hpq₀.left_mem hpq₀.right_mem]
  rfl

/-- With the one-form of the Szegő kernel that of the kernel with a second pole has the curvature
of the line bundle. -/
theorem HasBundleCurvature.twistedDiagonal (hO : IsOpen O) {m : irreducibleModuli g 2 0}
    (hm : m.1 ∈ O \ spinorLocus h) (hc : HasBundleCurvature Q β m) :
    HasBundleCurvature Q β' m := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hD := isClosed_spinorLocus hg hh
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
  have hpq₀ := hpq ρ₀.1 hm.1
  refine hc.of_log Q (f := fun m => conj (szegoDet h p q m.1)) (fun F x hF hx => ?_) ?_
    ((map_ne_zero _).2 (szegoDet_ne_zero hg hh hpq₀ hm.2)) ?_
  · refine IsHiggsForm.differentiableAt_formAlong hh hD.isOpen_compl
      (b := fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ)))
        (fun ρ hρ x hx => ?_) hβ hF (hx ▸ hm.2)
    obtain ⟨F, hF, hFS⟩ := isEntrySmoothAt_szegoDiagonal (T := ℝ) (h := fun _ => h) (z := 0) hg
      (fun _ => hh) (fun _ _ _ => contDiffAt_const) hρ hx
    exact ⟨fun y => F ((0, y.1), y.2), ContDiffAt.comp (g := F)
      (f := fun y : ℂ × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) => (((0 : ℝ), y.1), y.2)) _ hF
        (by fun_prop), ((((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk
          continuous_snd).tendsto (x, ρ)).eventually hFS⟩
  · exact conjCLE.contDiff.contMDiff.contMDiffAt.comp _
      (contMDiffAt_szegoDet Q hh hpq₀.left_mem hpq₀.right_mem hpq₀.moebius_ne hm.2)
  · filter_upwards [((hO.sdiff hD).preimage continuous_subtype_val).mem_nhds hm] with m hm X
    exact higgsForm_twistedDiagonal_eq Q hh hpq hβ hβ' hm X

end Form

/-- **Local sections** whose ratios are the coordinates from the Szegő kernel. -/
theorem exists_isFrameAt_szegoCoordinates [FiniteDimensional ℝ T] (Q : QuantumModuli 2 2 0)
    {h : T → SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : ∀ z, IsTeichmullerPoint (h z))
    (hs : ∀ z x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)
    {β : T → irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : ∀ z, IsHiggsForm Q (h z) (Subtype.val ⁻¹' (spinorLocus (h z))ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom (h z)) (surfaceHom ρ.1))) (β z))
    (hc : ∀ z, ∀ m : irreducibleModuli 2 2 0, m.1 ∉ spinorLocus (h z) →
      HasBundleCurvature Q (β z) m) {z₀ : T} {x : Fin 3 → ℂ}
    (hx : ∀ᶠ z in 𝓝 z₀, ∃ m, Szego.IsTriple (markingHom (h z)) x m)
    (y₀ : SpecialUnitaryModuli 2 2 0) :
    ∃ U ∈ 𝓝 z₀, ∃ F, ∀ᶠ y in 𝓝 y₀, IsFrameAt Q 0 (fun z => spinorLocus (h z))
      (fun z => szegoCoordinates (h z) x) (fun z m => β z m) U F y := by
  let := Q.charted
  have := Q.isManifold
  have hpc := fun z => isProperCocompact_markingHom le_rfl (hh z)
  have hfree := fun z => eq_one_of_moebius_markingHom le_rfl (hh z)
  have hι := fun γ i j => (contDiffAt_markingHom le_rfl hh (hs z₀) γ i j).continuousAt
  obtain ⟨ρ₀, rfl⟩ := isOpenQuotientMap_mk.surjective y₀
  obtain ⟨m₀, hm₀⟩ := hx.self_of_nhds
  obtain ⟨p, q, hpq, hpqx⟩ := exists_isSeparatingPair_off (hpc z₀) (hfree z₀)
    (finrank_differentials (hpc z₀)) (surfaceHom ρ₀) hm₀.mem
  have hoff : ∀ᶠ z in 𝓝 z₀, ∀ i, (∀ γ, moebius (markingHom (h z) γ) (x i) ≠ p) ∧
      ∀ γ, moebius (markingHom (h z) γ) (x i) ≠ q := eventually_all.2 fun i =>
    (eventually_forall_moebius_ne_of_continuousAt (ι := fun z => markingHom (h z)) (hpc z₀) hι
      (hm₀.mem i) hpq.left_mem fun γ => (hpqx i γ).1).and
        (eventually_forall_moebius_ne_of_continuousAt (ι := fun z => markingHom (h z)) (hpc z₀) hι
          (hm₀.mem i) hpq.right_mem fun γ => (hpqx i γ).2)
  have h1 := eventually_isSeparatingPair le_rfl hh (hs z₀) hpq
  rw [nhds_prod_eq] at h1
  obtain ⟨P, hP, P', hP', hPP⟩ := eventually_prod_iff.1 h1
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (hP.and (hoff.and hx))
  obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 hP'
  have hpq' : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O →
      IsSeparatingPair (markingHom (h z)) (surfaceHom ρ) p q := fun z hz ρ hρ =>
    hPP (hU z hz).1 (hO _ hρ) ρ rfl
  have hB := exists_isFormField le_rfl hh hs hpq'
  have h2 : ∀ z, ∃ β', z ∈ U → IsHiggsForm Q (h z) (Subtype.val ⁻¹' O)
      (fun ρ => twistedDiagonal (markingHom (h z)) (surfaceHom ρ.1) p q) β' := fun z => by
    by_cases hz : z ∈ U
    · obtain ⟨β', -, hβ'⟩ := exists_higgsForm Q (h z) (hh z) (hB.isHiggsField hz)
      exact ⟨β', fun _ => hβ'⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose β' hβ' using h2
  obtain ⟨O', hO', hyO', s, hs', hsc, hs''⟩ := hB.exists_isFrameFamily Q hUo hOo (fun z _ => hh z)
    (fun z _ => hs z) hβ' (D := fun z => spinorLocus (h z))
    (fun z _ => dense_compl_spinorLocus Q (hh z)) (fun z hz m hm =>
      (hc z m hm.2).twistedDiagonal Q (hh z) (hpq' z hz) (hβ z) (hβ' z hz) hOo hm) hyO
  have hoff' : ∀ z ∈ U, ∀ i, (∀ γ, moebius (markingHom (h z) γ) (x i) ≠ p) ∧
      ∀ γ, moebius (markingHom (h z) γ) (x i) ≠ q := fun z hz => (hU z hz).2.1
  have h3 : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O → thetaCoordinates (h z) x p q (Quotient.mk'' ρ) 0 =
      (conj (szegoDet (h z) p q (Quotient.mk'' ρ)))⁻¹ := fun z hz ρ hρ => by
    obtain ⟨m, hm⟩ := (hU z hz).2.2
    exact thetaCoordinates_zero Q hh (hs z) (hpq' z hz ρ hρ) hm (fun i => (hoff' z hz i).1)
      fun i => (hoff' z hz i).2
  refine ⟨U, hUo.mem_nhds hzU, _, eventually_of_mem ((hO'.inter hOo).mem_nhds ⟨hyO', hyO⟩)
    fun y hy => (hs'.mono (O' := O' ∩ O) fun y hy => hy.1).isFrameAt hUo (hO'.inter hOo)
      (hsc.mono (prod_mono le_rfl (preimage_mono fun y hy => hy.1)))
      (hs''.mono (prod_mono le_rfl (preimage_mono fun y hy => hy.1))) (b := 0)
        (G := fun z => thetaCoordinates (h z) x p q) (fun z hz ρ hρ => ?_) (fun z hz y hy => ?_)
          (fun z hz y hy => ?_) (fun z hz y hy => ?_) (fun z hz m hm X => ?_) hy⟩
  · obtain ⟨m, hm⟩ := (hU z hz).2.2
    exact isEntrySmoothAt_thetaCoordinates Q hh (hs z) (hpq' z hz ρ hρ.2) hm
      (fun i => (hoff' z hz i).1) fun i => (hoff' z hz i).2
  · obtain ⟨m, hm⟩ := (hU z hz).2.2
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective y
    exact thetaCoordinates_ne_zero Q hh (hs z) (hpq' z hz ρ hy.2) hm
      (fun i => (hoff' z hz i).1) fun i => (hoff' z hz i).2
  · obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective y
    rw [h3 z hz ρ hy.1.2, szegoDet_eq_zero le_rfl (hh z) hy.2, map_zero, inv_zero]
  · obtain ⟨m, hm⟩ := (hU z hz).2.2
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective y
    rw [h3 z hz ρ hy.1.2]
    exact thetaCoordinates_eq Q hh (hs z) (hpq' z hz ρ hy.1.2) hm (fun i => (hoff' z hz i).1)
      (fun i => (hoff' z hz i).2) hy.2
  · obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective m
    have hpq₀ := hpq' z hz ρ.1 hm.1.2
    have h4 := szegoDet_ne_zero le_rfl (hh z) hpq₀ hm.2
    have h5 : (fun y : irreducibleModuli 2 2 0 => thetaCoordinates (h z) x p q y.1 0) =ᶠ[
        𝓝 ρ.toModuli] fun y => (conj (szegoDet (h z) p q y.1))⁻¹ := by
      filter_upwards [(hOo.preimage continuous_subtype_val).mem_nhds hm.1.2] with y hy
      obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective y
      exact h3 z hz ρ.1 hy
    have h6 : thetaCoordinates (h z) x p q ρ.toModuli.1 0 = _ := h5.self_of_nhds
    rw [dComplex_congr h5, h6, dComplex_inv (f := fun y : irreducibleModuli 2 2 0 =>
      conj (szegoDet (h z) p q y.1)) (conjCLE.contDiff.contMDiff.contMDiffAt.comp _
        (contMDiffAt_szegoDet Q (hh z) hpq₀.left_mem hpq₀.right_mem hpq₀.moebius_ne hm.2))
          ((map_ne_zero _).2 h4), higgsForm_twistedDiagonal_eq Q (hh z) (hpq' z hz) (hβ z)
            (hβ' z hz) ⟨hm.1.2, hm.2⟩]
    ring

end FurtherTheory.Faithful

end
