/-
The moduli space of flat SU(N)-connections as the space of classes of representations.
-/
import Canon.Lemmas.Gauge.SpecialUnitaryConnected
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Links.Proofs.Gauge.SpecialUnitary
import Canon.Lemmas.FurtherProofs.CompactFactors.CompactClasses
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic
import Canon.Lemmas.WittenVolume.CentralLocus
import Canon.Lemmas.WittenVolume.WittenZetaSum
import Canon.QuantumRep.SUn.Prequantum.LineBundle

/-!
# The moduli space of flat connections as a space of classes

The values at the generators identify the classes of representations of the surface group in `SU(N)`
with the points of the moduli space of flat connections.  The irreducible representations are those
whose centraliser is the centre, and smooth local sections show that the smooth structure of the
irreducible locus is the quotient structure.

## Main results

* `UnitaryBundles.exists_isSmoothQuotient_irreducibleModuli`
-/

noncomputable section

open CharacterVariety FlatConnection LowDimensionalTopology.TwistedHodge Goldman QuantumRep.SUn ThetaMetric
open FurtherTheory.Faithful LaszloRoute Matrix Set Topology TopologicalSpace
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace UnitaryBundles

variable {g N : ℕ} {e : RelatorGroup g ≃* SurfaceGroup g}
  (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)

include he in
/-- The values of the representation at the generators. -/
theorem rep_some (φ : RelatorGroup g →* specialUnitaryGroup (Fin N) ℂ) (x : Fin g × Fin 2) :
    (rep (MonoidHom.id _) e φ).1 (some x) = φ (PresentedGroup.of x) :=
  congrArg φ (by rw [← he, e.symm_apply_apply])

include he in
/-- The representations of the surface group are those of its extension with trivial central
holonomy. -/
theorem bijective_rep :
    Function.Bijective
      (rep (MonoidHom.id _) e : (RelatorGroup g →* specialUnitaryGroup (Fin N) ℂ) → Rep g N) := by
  refine ⟨fun φ φ' h => PresentedGroup.ext fun x => ?_, fun ρ => ?_⟩
  · rw [← rep_some he, ← rep_some he, h]
  · have h0 : (specialUnitaryCentre N 0).1 = 1 := Subtype.ext (by simp [specialUnitaryCentre])
    have h1 : (FreeGroup.lift ρ.1).comp (FreeGroup.map some) =
        FreeGroup.lift fun x => ρ.1 (some x) := FreeGroup.ext_hom _ _ fun x => by simp
    have h : FreeGroup.lift (fun x => ρ.1 (some x)) (FreeGroup.mk (surfaceWord g)) = 1 := by
      have h := ρ.2.1 _ (mem_insert _ _)
      rwa [map_mul, map_inv, FreeGroup.lift_apply_of, ← MonoidHom.comp_apply, h1, mul_inv_eq_one,
        ρ.2.2, h0] at h
    refine ⟨PresentedGroup.toGroup (f := fun x => ρ.1 (some x)) (by rintro _ rfl; exact h),
      Subtype.ext (funext fun o => ?_)⟩
    cases o with
    | none => exact (ρ.2.2.trans h0).symm
    | some x => exact (rep_some he _ x).trans (PresentedGroup.toGroup.of _)

/-- The representation of a conjugate. -/
theorem rep_conj (φ : RelatorGroup g →* specialUnitaryGroup (Fin N) ℂ)
    (k : specialUnitaryGroup (Fin N) ℂ) :
    rep (MonoidHom.id _) e ((MulAut.conj k).toMonoidHom.comp φ) =
      ConjAct.toConjAct k • rep (MonoidHom.id _) e φ :=
  Subtype.ext (funext fun o => by
    cases o with
    | none => exact (mul_inv_eq_one.2 (mul_one k)).symm
    | some x => rfl)

/-- The representations vary continuously. -/
theorem continuous_rep : @Continuous _ _
    (Goldman.homTopology (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)) _
    (rep (MonoidHom.id _) e : (RelatorGroup g →* specialUnitaryGroup (Fin N) ℂ) → Rep g N) := by
  let _ := Goldman.homTopology (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)
  refine continuous_induced_rng.2 (continuous_pi fun o => ?_)
  cases o with
  | none => exact continuous_const
  | some x => exact (continuous_apply (e.symm (pairGenerator g x))).comp continuous_induced_dom

include he in
/-- Conjugate representations have conjugate values. -/
theorem isHomConj_iff {φ φ' : RelatorGroup g →* specialUnitaryGroup (Fin N) ℂ} :
    IsHomConj _ _ φ φ' ↔ (Quotient.mk'' (rep (MonoidHom.id _) e φ) : SpecialUnitaryModuli g N 0) =
      Quotient.mk'' (rep (MonoidHom.id _) e φ') := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨k, rfl⟩
    exact (Quotient.sound (s := MulAction.orbitRel _ _)
      ⟨ConjAct.toConjAct k, (rep_conj φ k).symm⟩).symm
  · obtain ⟨k, hk⟩ := Quotient.exact h
    exact IsHomConj.symm ⟨ConjAct.ofConjAct k, ((bijective_rep he).1
      ((rep_conj φ' (ConjAct.ofConjAct k)).trans hk)).symm⟩

include he in
/-- The irreducible representations are those with central centraliser. -/
theorem mem_centralLocus_iff [NeZero N] {φ : RelatorGroup g →* specialUnitaryGroup (Fin N) ℂ} :
    φ ∈ centralLocus (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ) ↔
      IsIrreducible (rep (MonoidHom.id _) e φ).1 := by
  refine ⟨fun h => ⟨Nat.pos_of_neZero N, eq_bot_or_eq_top_of_centraliser (Nat.pos_of_neZero N) _
    fun k hk => h k (PresentedGroup.ext fun x => ?_)⟩, fun h k hk => ?_⟩
  · exact mul_inv_eq_iff_eq_mul.2 ((rep_some he φ x).subst (motive := fun a => k * a = a * k)
      (hk (some x)))
  · obtain ⟨μ, hμ⟩ := exists_eq_smul_one h (Y := k.1) fun o => by
      have h1 (γ : RelatorGroup g) : φ γ * k = k * φ γ :=
        (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun hk γ)).symm
      cases o with
      | none => exact (one_mul _).trans (mul_one _).symm
      | some x => exact congrArg Subtype.val (h1 _)
    exact Subgroup.mem_center_iff.2 fun a => Subtype.ext (by simp [hμ])

/-- A map from an open set to a manifold with a smooth local section through `x` is a submersion
at `x`. -/
theorem surjective_mfderiv_of_section {n d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {V : Opens (EuclideanSpace ℝ (Fin n))} {f : V → M} {x : V}
    (hf : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 d) ∞ f x)
    {τ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hτ : DifferentiableAt ℝ τ (extChartAt (𝓡 d) (f x) (f x)))
    (hx : τ (extChartAt (𝓡 d) (f x) (f x)) = x)
    (h : ∀ᶠ q in 𝓝 (extChartAt (𝓡 d) (f x) (f x)), ∃ hq : τ q ∈ V,
      f ⟨τ q, hq⟩ = (extChartAt (𝓡 d) (f x)).symm q) :
    Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 d) f x) := by
  let F : EuclideanSpace ℝ (Fin n) → M := Function.extend Subtype.val f fun _ => f x
  have hF (y : V) : F y = f y := Subtype.val_injective.extend_apply f _ y
  have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 d) F x :=
    (contMDiffAt_subtype_iff.1 (hf.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hF))).mdifferentiableAt (by simp)
  let κ := extChartAt (𝓡 d) (f x)
  have hκ : MDifferentiableAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) κ (F x) := by
    rw [hF]
    exact (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
  have hid : (κ ∘ F) ∘ τ =ᶠ[𝓝 (κ (f x))] id := by
    filter_upwards [h, extChartAt_target_mem_nhds (I := 𝓡 d) (f x)] with q ⟨hq, hfq⟩ hqt
    exact (congrArg κ ((hF ⟨τ q, hq⟩).trans hfq)).trans (κ.right_inv hqt)
  have h1 := (mdifferentiableAt_iff_differentiableAt.1
    (hκ.comp (x : EuclideanSpace ℝ (Fin n)) hd)).hasFDerivAt
  rw [← hx] at h1
  have h2 := ((h1.comp _ hτ.hasFDerivAt).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
  rw [hx, ← mfderiv_eq_fderiv, mfderiv_comp _ hκ hd] at h2
  have h3 := mfderiv_comp x hd ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_opens_val, show F ∘ Subtype.val = f from funext hF] at h3
  have h4 : Function.Injective (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) κ (F x)) :=
    (isInvertible_mfderiv_extChartAt (by rw [hF]; exact mem_extChartAt_source _)).injective
  intro v
  exact ⟨fderiv ℝ τ (κ (f x)) (mfderiv (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) κ (F x) v),
    (DFunLike.congr_fun h3 _).trans (h4 (DFunLike.congr_fun h2 _))⟩

attribute [local instance] Published.Links.SpecialUnitary.chartedSpace
  Published.Links.SpecialUnitary.lieGroup t2Space_moduli

/-- The moduli space of flat `SU(N)`-connections on a closed surface is the space of classes of
representations, and its irreducible locus is the smooth quotient of the representations with
central centraliser. -/
theorem exists_isSmoothQuotient_irreducibleModuli [NeZero N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N 0)]
    [IsManifold (𝓡 (moduliDim g N)) ∞ (irreducibleModuli g N 0)] (hA : IsModuliAtlas g N 0)
    (hg : 2 ≤ g) (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x) :
    letI := homConjTopology (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)
    ∃ (T : HomConj (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ) ≃ₜ SpecialUnitaryModuli g N 0)
      (p : centralLocus (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ) → irreducibleModuli g N 0),
      (∀ φ, T (HomConj.mk φ) = Quotient.mk'' (rep (MonoidHom.id _) e φ)) ∧
        (∀ φ, (p φ).1 = Quotient.mk'' (rep (MonoidHom.id _) e φ.1)) ∧
          IsSmoothQuotient 𝓘(ℝ, suAlgebra N) (𝓡 (moduliDim g N))
            (centralLocus (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)) p := by
  let _ := Published.Links.SpecialUnitary.chartedSpace N
  let _ := homConjTopology (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)
  have h0 := two_pos.trans_le hg
  have := compactSpace_su (n := N)
  have := isTopologicalGroup_su (n := N)
  have := compactSpace_homConj (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup N
  have := WittenVolume.finite_center (E := suAlgebra N) (G := specialUnitaryGroup (Fin N) ℂ)
  let E : HomConj (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ) ≃ SpecialUnitaryModuli g N 0 :=
    Quotient.congr (Equiv.ofBijective _ (bijective_rep he)) fun φ φ' =>
      (isHomConj_iff he).trans Quotient.eq
  have hE : Continuous E := by
    let _ := Goldman.homTopology (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)
    exact continuous_coinduced_dom.2 (isOpenQuotientMap_mk.continuous.comp continuous_rep)
  let F (φ : centralLocus (RelatorGroup g) (specialUnitaryGroup (Fin N) ℂ)) :
    IrreducibleRep g N 0 := ⟨rep (MonoidHom.id _) e φ.1, (mem_centralLocus_iff he).1 φ.2⟩
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef (suAlgebra N)
    (specialUnitaryGroup (Fin N) ℂ)
  obtain ⟨⟨_, _, _, _, _, _, hq⟩, -⟩ := exists_isSmoothQuotient_centralLocus e B hB hsym
    (fun a ha => hpos a (ha a)) rfl
  refine ⟨hE.homeoOfEquivCompactToT2, fun φ => (F φ).toModuli, fun φ => rfl, fun φ => rfl,
    hq.isOpen, hq.conj_mem, hq.isSmoothPoint, ?_, fun φ φ' => ?_, fun n V ψ hψ => ?_⟩
  · rintro ⟨_, ρ, hρ, rfl⟩
    obtain ⟨φ, rfl⟩ := (bijective_rep he).2 ρ
    exact ⟨⟨φ, (mem_centralLocus_iff he).2 hρ⟩, rfl⟩
  · exact Subtype.ext_iff.trans ((isHomConj_iff he).symm.trans (exists_congr fun k => eq_comm))
  have hF (x : V) : IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun y => F (ψ y)) x :=
    isSmoothFamilyAt_of_values fun y => (Published.Links.SpecialUnitary.contMDiff_coe.comp
      (hψ.contMDiff (e.symm (pairGenerator g y)))) x
  have hp (x : V) := hA.contMDiffAt_toModuli h0 (hF x)
  refine ⟨hp, fun x => ?_⟩
  obtain ⟨U, σ, hU, hxU, hσx, hσ⟩ := hA.exists_section h0 (F (ψ x))
  let R := Equiv.ofBijective _ (bijective_rep (N := N) he)
  let κ := extChartAt (𝓡 (moduliDim g N)) (F (ψ x)).toModuli
  have hκ : κ.symm (κ (F (ψ x)).toModuli) = (F (ψ x)).toModuli := extChartAt_to_inv _
  have hx : R.symm (σ (κ.symm (κ (F (ψ x)).toModuli))).1 = (ψ x).1 :=
    R.symm_apply_eq.2 (by rw [hκ, hσx]; rfl)
  have hρ (γ : RelatorGroup g) : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g N)))
      𝓘(ℝ, suAlgebra N) ∞ (fun q => R.symm (σ (κ.symm q)).1 γ) (κ (F (ψ x)).toModuli) := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    induction w using FreeGroup.induction_on with
    | C1 => simpa only [map_one] using contMDiffAt_const
    | of y =>
      have h1 (ρ : Rep g N) : R.symm ρ (PresentedGroup.of y) = ρ.1 (some y) :=
        (rep_some he _ y).symm.trans (congrArg (fun ρ : Rep g N => ρ.1 (some y))
          (R.apply_symm_apply ρ))
      refine (Manifold.contMDiffAt_slice_of_comp_val (Published.Links.SpecialUnitary.slice N)
        ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => h1 _)
      have h2 := contMDiffAt_pi_space.1 (hσ _ hxU).2.contMDiffAt_values y
      rw [← hκ] at h2
      exact h2.comp _ ((contMDiffOn_extChartAt_symm _).contMDiffAt (extChartAt_target_mem_nhds _))
    | inv_of y hy =>
      simp only [map_inv]
      exact hy.inv
    | mul v w hv hw =>
      simp only [map_mul]
      exact hv.mul hw
  obtain ⟨τ, hτ, hτx, hev⟩ := hψ.exists_contDiffAt_factor e hρ x hx
  refine surjective_mfderiv_of_section (hp x) (hτ.differentiableAt (by simp)) hτx ?_
  have hκc : ContinuousAt κ.symm (κ (F (ψ x)).toModuli) := continuousAt_extChartAt_symm _
  filter_upwards [hev, hκc.preimage_mem_nhds (hU.mem_nhds (by rwa [hκ]))] with q hq hqU
  refine ⟨hq.1, Eq.trans (congrArg IrreducibleRep.toModuli (Subtype.ext ?_)) (hσ _ hqU).1⟩
  exact (congrArg R ((extendParam_coe _ ⟨τ q, hq.1⟩).symm.trans hq.2)).trans
    (R.apply_symm_apply _)

end UnitaryBundles
