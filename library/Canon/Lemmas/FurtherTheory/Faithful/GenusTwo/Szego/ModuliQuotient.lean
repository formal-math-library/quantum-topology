/-
Determinants of the Szegő kernel near the classes with spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryExtension
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Separation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ThetaQuotient
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.TwistedKernel
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Twisted.SeparatingPair
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Tip

/-!
# The determinants of the Szegő kernel near the classes with spinors

Near a class with spinors the inverse of a suitable determinant of the Szegő kernel is a smooth
function on the moduli space with zeros at the classes with spinors.  So these classes are nowhere
dense.

## Main results

* `FurtherTheory.Faithful.isEntrySmoothAt_inv_szegoDet`
* `FurtherTheory.Faithful.dense_compl_spinorLocus`
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ} {p q : ℂ}

/-- The determinant at the class of a representation. -/
theorem szegoDet_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0))
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) :
    szegoDet h p q (Quotient.mk'' ρ) = (szegoKernel (markingHom h) (surfaceHom ρ) p q).det := by
  have hpc := isProperCocompact_markingHom hg hh
  have hfree := eq_one_of_moebius_markingHom hg hh
  by_cases h0 : HasNoSpinor (markingHom h) (surfaceHom ρ)
  · exact szegoDet_mk hg hh (h0.isSzegoKernel hpc hfree) hp hq
  · rw [szegoDet_eq_zero hg hh (not_not.1 (mt mk_notMem_spinorLocus.1 h0)),
      szegoKernel_eq_zero h0 hpc hfree]
    exact Matrix.det_zero.symm

/-- The determinant at a separating pair has no zeros. -/
theorem szegoDet_ne_zero {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)}
    (hpq : IsSeparatingPair (markingHom h) (surfaceHom ρ) p q)
    (hρ : Quotient.mk'' ρ ∉ spinorLocus h) : szegoDet h p q (Quotient.mk'' ρ) ≠ 0 := by
  have hpc := isProperCocompact_markingHom hg hh
  have hS := (mk_notMem_spinorLocus.1 hρ).isSzegoKernel hpc (eq_one_of_moebius_markingHom hg hh)
  rw [szegoDet_mk hg hh hS hpq.left_mem hpq.right_mem]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (hS.isUnit_of_isSeparatingPair hpq hpc)).ne_zero

section Family

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {z : T}
  {ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)} {a b : ℂ} (hg : 2 ≤ g)
  (hh : ∀ z, IsTeichmullerPoint (h z))
  (hs : ∀ x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z)

omit [NormedSpace ℝ T] in
/-- Parameters and representations near given ones as points of the family of all flat bundles. -/
theorem tendsto_entries (z : T) (ρ : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) :
    Tendsto (fun y : T × centralHolonomyVariety g _ (specialUnitaryCentre 2 0) =>
      (y.1, entries y.2)) (𝓝 (z, ρ)) (𝓝[univ ×ˢ varietyEntries g 2 0] (z, entries ρ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_fst.prodMk (continuous_entries.comp continuous_snd)).tendsto (z, ρ))
    (Eventually.of_forall fun _ => ⟨mem_univ _, mem_range_self _⟩)

include hg hh hs

/-- The flat bundles with classes near a given one have the same separating pairs. -/
theorem eventually_isSeparatingPair
    (hpq : IsSeparatingPair (markingHom (h z)) (surfaceHom ρ) p q) :
    ∀ᶠ y : T × SpecialUnitaryModuli g 2 0 in 𝓝 (z, Quotient.mk'' ρ),
      ∀ ρ', Quotient.mk'' ρ' = y.2 → IsSeparatingPair (markingHom (h y.1)) (surfaceHom ρ') p q := by
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have hr := leftInverse_invFun (injective_entries (g := g) (n := 2) (d := 0))
  have h1 := (isSpinorFamily_surfaceHom hg hh hs hr ρ).eventually_isSeparatingPair
    (eq_one_of_moebius_markingHom hg (hh z)) (by rwa [hr ρ])
  have h2 := (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_mk (g := g) (n := 2)
    (d := 0))).map_nhds_eq (z, ρ)
  change ∀ᶠ y in 𝓝 (Prod.map id Quotient.mk'' (z, ρ)), _
  rw [← h2, eventually_map]
  refine ((tendsto_entries z ρ).eventually h1).mono fun y hy ρ' hρ' => ?_
  obtain ⟨k, hk, hk'⟩ := exists_surfaceHom_eq_conj hρ'.symm
  rw [hr y.2] at hy
  exact hy.conjugate hk hk'

/-- **The inverse of the determinant** at a separating pair is smooth. -/
theorem isEntrySmoothAt_inv_szegoDet
    (hpq : IsSeparatingPair (markingHom (h z)) (surfaceHom ρ) p q) :
    IsEntrySmoothAt (fun z ρ => (szegoDet (h z) p q (Quotient.mk'' ρ))⁻¹) z ρ := by
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have hr := leftInverse_invFun (injective_entries (g := g) (n := 2) (d := 0))
  obtain ⟨F, hF, hFS⟩ := isEntrySmoothAt_of_isSmoothWithin
    ((isSpinorFamily_surfaceHom hg hh hs hr ρ).isSmoothWithin_inv_det
      (eq_one_of_moebius_markingHom hg (hh z)) (by rwa [hr ρ])
        (S := fun y => szegoKernel (markingHom (h y.1)) (surfaceHom (invFun entries y.2)))
          (eventually_mem_nhdsWithin.mono fun y hy => hy.2.isSzegoKernel
            (isProperCocompact_markingHom hg (hh _)) (eq_one_of_moebius_markingHom hg (hh _)))
              (Eventually.of_forall fun y hy => szegoKernel_eq_zero hy
                (isProperCocompact_markingHom hg (hh _)) (eq_one_of_moebius_markingHom hg (hh _))))
  refine ⟨F, hF, hFS.mono fun y hy => ?_⟩
  beta_reduce at hy ⊢
  rw [szegoDet_eq hg (hh _) _ hpq.left_mem hpq.right_mem, ← hy, hr y.2]

/-- The quotients of the other determinants by the one at a separating pair are smooth. -/
theorem exists_contDiffAt_szegoDet_div
    (hpq : IsSeparatingPair (markingHom (h z)) (surfaceHom ρ) p q) (ha : a ∈ upperHalfPlaneSet)
    (hb : b ∈ upperHalfPlaneSet) (hqa : ∀ γ, moebius (markingHom (h z) γ) q ≠ a)
    (hqb : ∀ γ, moebius (markingHom (h z) γ) q ≠ b) (hbp : ∀ γ, moebius (markingHom (h z) γ) b ≠ p)
    (hba : ∀ γ, moebius (markingHom (h z) γ) b ≠ a) :
    ∃ Φ : T × (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → ℂ, ContDiffAt ℝ ∞ Φ (z, entries ρ) ∧
      ∀ᶠ y : T × centralHolonomyVariety g _ (specialUnitaryCentre 2 0) in 𝓝 (z, ρ),
        Quotient.mk'' y.2 ∉ spinorLocus (h y.1) → szegoDet (h y.1) a b (Quotient.mk'' y.2) /
          szegoDet (h y.1) p q (Quotient.mk'' y.2) = Φ (y.1, entries y.2) := by
  have : Nonempty (centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) := ⟨ρ⟩
  have hr := leftInverse_invFun (injective_entries (g := g) (n := 2) (d := 0))
  obtain ⟨F, hF, hFS⟩ := (isSpinorFamily_surfaceHom hg hh hs hr ρ).isSmoothWithin_det_div_det
    (eq_one_of_moebius_markingHom hg (hh z)) (by rwa [hr ρ])
      (S := fun y => szegoKernel (markingHom (h y.1)) (surfaceHom (invFun entries y.2)))
        (eventually_mem_nhdsWithin.mono fun y hy => hy.2.isSzegoKernel
          (isProperCocompact_markingHom hg (hh _)) (eq_one_of_moebius_markingHom hg (hh _)))
            ha hb hqa hqb hbp hba
  refine ⟨F, hF, ?_⟩
  have h1 := (tendsto_entries z ρ).mono_right nhdsWithin_le_nhds |>.eventually
    (eventually_nhdsWithin_iff.1 hFS)
  refine h1.mono fun y hy hyD => ?_
  rw [szegoDet_eq hg (hh _) _ hpq.left_mem hpq.right_mem, szegoDet_eq hg (hh _) _ ha hb]
  have h2 := hy ⟨⟨mem_univ _, mem_range_self _⟩, by
    beta_reduce
    rw [hr y.2]
    exact mk_notMem_spinorLocus.1 hyD⟩
  beta_reduce at h2
  rwa [hr y.2] at h2

end Family

/-- **The classes with spinors are nowhere dense.** -/
theorem dense_compl_spinorLocus (Q : QuantumModuli 2 2 0) {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : Dense (spinorLocus h)ᶜ := by
  let := Q.charted
  have := Q.isManifold
  have := Tip.preconnectedSpace_irreducibleModuli
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  have hs : ∀ x i j, ContDiffAt ℝ ∞ (fun _ : ℝ => (markedGenerator h x).1 i j) 0 :=
    fun _ _ _ => contDiffAt_const
  refine dense_compl_of_zeros (Q := Q) (hh := hh) Tip.dense_irreducibleModuli
    (nonempty_compl_spinorLocus hh) fun x => ?_
  obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective x
  obtain ⟨p, q, hpq, -⟩ := exists_isSeparatingPair_off hpc hfree (finrank_differentials hpc)
    (surfaceHom ρ) (x := Empty.elim) fun i => i.elim
  have h1 : ∀ᶠ y in 𝓝 (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0), ∀ ρ', Quotient.mk'' ρ' = y →
      IsSeparatingPair (markingHom h) (surfaceHom ρ') p q :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
      (eventually_isSeparatingPair (h := fun _ => h) le_rfl (fun _ => hh) hs hpq)
  have h2 : ∀ ρ', IsSeparatingPair (markingHom h) (surfaceHom ρ') p q → IsEntrySmoothAt
      (fun (_ : ℝ) ρ => conj (szegoDet h p q (Quotient.mk'' ρ))⁻¹) 0 ρ' := fun ρ' hρ' => by
    obtain ⟨F, hF, hFS⟩ := isEntrySmoothAt_inv_szegoDet (h := fun _ : ℝ => h) le_rfl (fun _ => hh)
      hs hρ'
    exact ⟨fun y => conj (F y), conjCLE.contDiff.contDiffAt.comp _ hF,
      hFS.mono fun y hy => congrArg conj hy⟩
  refine ⟨fun y => conj (szegoDet h p q y)⁻¹, (h2 ρ hpq).continuousAt
    (G := fun _ y => conj (szegoDet h p q y)⁻¹), ?_, fun m hm => ?_⟩
  · filter_upwards [h1] with y hy
    obtain ⟨ρ', rfl⟩ := isOpenQuotientMap_mk.surjective y
    rw [map_eq_zero, inv_eq_zero]
    exact ⟨fun h0 => by_contra fun hD => szegoDet_ne_zero le_rfl hh (hy ρ' rfl) hD h0,
      fun hD => szegoDet_eq_zero le_rfl hh hD p q⟩
  · have h4 : ∀ᶠ y : irreducibleModuli 2 2 0 in 𝓝 m, ∀ ρ', Quotient.mk'' ρ' = y.1 →
        IsSeparatingPair (markingHom h) (surfaceHom ρ') p q :=
      continuous_subtype_val.continuousAt.eventually (by rwa [hm])
    refine ⟨h4.mono fun y hy => ?_, h4.mono fun y hy hyD => ?_⟩
    · obtain ⟨ρ', rfl⟩ := isOpenQuotientMap_toModuli.surjective y
      exact ((h2 ρ'.1 (hy _ rfl)).contMDiffAt (G := fun _ y => conj (szegoDet h p q y)⁻¹)
        Q.smooth_iff two_pos).comp ρ'.toModuli (contMDiffAt_const.prodMk contMDiffAt_id)
    · obtain ⟨ρ', rfl⟩ := isOpenQuotientMap_toModuli.surjective y
      simp only [map_inv₀]
      exact (isHolomorphicFunctionAt_szegoDet Q hh hpq.left_mem hpq.right_mem hpq.moebius_ne
        hyD).inv ((map_ne_zero _).2 (szegoDet_ne_zero le_rfl hh (hy _ rfl) hyD))

end FurtherTheory.Faithful

end
