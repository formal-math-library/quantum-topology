/-
Local sections of the prequantum line bundle from a frame and functions on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.EntryFunction
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.PotentialFrame
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coefficient

/-!
# Local sections from a frame and functions on the moduli space

The products of a frame of the prequantum line bundle with functions on the moduli space that are
smooth in the matrix entries are sections as in `IsFrameAt`.

## Main result

* `FurtherTheory.Faithful.IsFrameFamily.isFrameAt`
-/

open FlatConnection QuantumRep.SUn Disproofs Filter Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {g n : ℕ} {d : ZMod n}
  {Q : QuantumModuli g n d} {m : ℕ}

/-- **Local sections** with given ratios and connection form from a frame `s` and functions `G` with
these ratios. -/
theorem IsFrameFamily.isFrameAt {U : Set T} (hU : IsOpen U) {O : Set (SpecialUnitaryModuli g n d)}
    (hO : IsOpen O)
    {β β' : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    {s : T → Q.Total → ℂ} (hs : IsFrameFamily Q U O β' s)
    (hsc : ContinuousOn (fun y : T × Q.Total => s y.1 y.2) (U ×ˢ (Q.proj ⁻¹' O)))
    (hs' : ContinuousOn (fun y : T × Q.Total => fderiv ℝ (fun z => s z y.2) y.1)
      (U ×ˢ (Q.proj ⁻¹' O)))
    {b : Fin m} {D : T → Set (SpecialUnitaryModuli g n d)}
    {c G : T → SpecialUnitaryModuli g n d → Fin m → ℂ}
    (hG : ∀ z ∈ U, ∀ ρ, Quotient.mk'' ρ ∈ O →
      IsEntrySmoothAt (fun z ρ => G z (Quotient.mk'' ρ)) z ρ)
    (hG0 : ∀ z ∈ U, ∀ x ∈ O, G z x ≠ 0) (hGb : ∀ z ∈ U, ∀ x ∈ O ∩ D z, G z x b = 0)
    (hGc : ∀ z ∈ U, ∀ x ∈ O \ D z, G z x = G z x b • c z x)
    (hβ : letI := Q.charted
      ∀ z ∈ U, ∀ x : irreducibleModuli g n d, x.1 ∈ O \ D z → ∀ X,
        β z x X * G z x.1 b = β' z x X * G z x.1 b +
          dComplex (𝓡 (moduliDim g n)) (fun y : irreducibleModuli g n d => G z y.1 b) x X)
    {x : SpecialUnitaryModuli g n d} (hx : x ∈ O) :
    IsFrameAt Q b D c β U (fun z p => s z p • G z (Q.proj p)) x := by
  let := Q.charted
  have := Q.isManifold
  have hπ : Continuous Q.proj := Q.isQuotientMap_proj.continuous
  have hπO : IsOpen (Q.proj ⁻¹' O) := hO.preimage hπ
  have hg := two_pos.trans_le Q.two_le_genus
  have hGx : ∀ z ∈ U, ∀ x ∈ O, ContinuousAt (G z) x := fun z hz x hx => by
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_mk.surjective x
    exact (hG z hz ρ hx).continuousAt
  have hGi : ∀ z ∈ U, ∀ x : irreducibleModuli g n d, x.1 ∈ O →
      ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, Fin m → ℂ) ∞
        (fun y : T × irreducibleModuli g n d => G y.1 y.2.1) (z, x) := fun z hz x hx => by
    obtain ⟨ρ, rfl⟩ := isOpenQuotientMap_toModuli.surjective x
    exact (hG z hz ρ.1 hx).contMDiffAt Q.smooth_iff hg
  refine ⟨fun z hz => ⟨fun p hp => ?_, fun u p hp => ?_, fun p hp => ?_, fun p hp hxD => ?_,
    fun p hp hxD => ?_, fun p hp hxD v => ?_⟩, fun z hz p hp => ?_, fun z hz p hp => ?_,
      fun z hz v p hp => ?_⟩
  · subst hp
    exact (((hs.isPotentialFrame z hz).continuousOn.continuousAt (hπO.mem_nhds hx))).smul
      ((hGx z hz _ hx).comp hπ.continuousAt)
  · subst hp
    have h1 : Q.proj (u • p) = Q.proj p := ((Q.proj_eq_iff _ _).2 ⟨u, rfl⟩).symm
    rw [h1, smul_smul, mul_comm, (hs.isPotentialFrame z hz).smul_mul u p hx]
  · subst hp
    exact smul_ne_zero ((hs.isPotentialFrame z hz).ne_zero p hx) (hG0 z hz _ hx)
  · subst hp
    rw [Pi.smul_apply, hGb z hz _ ⟨hx, hxD⟩, smul_zero]
  · subst hp
    rw [Pi.smul_apply, smul_assoc, ← hGc z hz _ ⟨hx, hxD⟩]
  · subst hp
    have h2 : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞
        (fun y : irreducibleModuli g n d => G z y.1 b) (Q.projIrr p) :=
      ContMDiffAt.comp (g := fun f : Fin m → ℂ => f b)
        (f := fun y : irreducibleModuli g n d => G z y.1) _
          (contDiff_apply ℝ ℂ b).contMDiff.contMDiffAt
            ((hGi z hz _ hx).comp (Q.projIrr p) (contMDiffAt_const.prodMk contMDiffAt_id))
    have h3 := covDeriv_mul_base Q.θ 1 (Q.contMDiff_proj.mdifferentiable (by simp) p)
      (h2.mdifferentiableAt (by simp))
        (((hs.isPotentialFrame z hz).contMDiffAt p hx).mdifferentiableAt (by simp)) v
    have h4 : covDeriv (𝓡 (moduliDim g n + 1)) Q.θ 1 (fun q : IrrTotal Q => s z q.1) p v = _ :=
      (hs.isPotentialFrame z hz).cov_eq p hx v
    have h5 := hβ z hz (Q.projIrr p) ⟨hx, hxD⟩ (Q.dproj p v)
    have e : (fun q : IrrTotal Q => (s z q.1 • G z (Q.proj q.1)) b) =
        fun q => G z (Q.projIrr q).1 b * s z q.1 := funext fun q => mul_comm _ _
    rw [e]
    refine h3.trans ?_
    rw [h4]
    change dComplex (𝓡 (moduliDim g n)) (fun y : irreducibleModuli g n d => G z y.1 b)
        (Q.projIrr p) (Q.dproj p v) * s z p.1 +
          G z (Q.projIrr p).1 b * (β' z (Q.projIrr p) (Q.dproj p v) * s z p.1) =
      β z (Q.projIrr p) (Q.dproj p v) * (s z p.1 * G z (Q.projIrr p).1 b)
    linear_combination -s z p.1 * h5
  · subst hp
    obtain ⟨ρ, hρ⟩ := isOpenQuotientMap_mk.surjective (Q.proj p)
    refine (hsc.continuousAt (x := (z, p)) ((hU.prod hπO).mem_nhds ⟨hz, hx⟩)).smul ?_
    refine ContinuousAt.comp (g := fun y : T × SpecialUnitaryModuli g n d => G y.1 y.2)
      (f := fun y : T × Q.Total => (y.1, Q.proj y.2)) ?_
        (continuous_fst.prodMk (hπ.comp continuous_snd)).continuousAt
    rw [← hρ]
    exact (hG z hz ρ (hρ ▸ hx)).continuousAt_uncurry
  · subst hp
    have h1 := (hGi z hz (Q.projIrr p) hx).comp (z, p) (contMDiffAt_fst.prodMk
      (Q.contMDiff_proj.contMDiffAt.comp (z, p) contMDiffAt_snd))
    exact (contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := Fin m → ℂ)).contDiffAt.contMDiffAt.comp (z, p)
      ((hs.contMDiffAt z hz p hx).prodMk_space h1)
  · subst hp
    obtain ⟨ρ, hρ⟩ := isOpenQuotientMap_mk.surjective (Q.proj p)
    have h1 : Tendsto (fun q : IrrTotal Q => fderiv ℝ (fun z' => G z' (Q.proj q.1)) z v)
        (comap Subtype.val (𝓝 p)) (𝓝 (fderiv ℝ (fun z' => G z' (Q.proj p)) z v)) := by
      have h2 := (hG z hz ρ (hρ ▸ hx)).continuousAt_fderiv v
      rw [hρ] at h2
      exact (h2.comp hπ.continuousAt).tendsto.comp tendsto_comap
    have h2 : Tendsto (fun q : IrrTotal Q => G z (Q.proj q.1)) (comap Subtype.val (𝓝 p))
        (𝓝 (G z (Q.proj p))) :=
      ((hGx z hz _ hx).comp hπ.continuousAt).tendsto.comp tendsto_comap
    have h3 : Tendsto (fun q : IrrTotal Q => s z q.1) (comap Subtype.val (𝓝 p)) (𝓝 (s z p)) :=
      ((hs.isPotentialFrame z hz).continuousOn.continuousAt (hπO.mem_nhds hx)).tendsto.comp
        tendsto_comap
    have h4 : Tendsto (fun q : IrrTotal Q => fderiv ℝ (fun z' => s z' q.1) z v)
        (comap Subtype.val (𝓝 p)) (𝓝 (fderiv ℝ (fun z' => s z' p) z v)) := by
      have h5 := (hs'.continuousAt (x := (z, p)) ((hU.prod hπO).mem_nhds ⟨hz, hx⟩)).comp
        (Continuous.prodMk_right z).continuousAt
      exact ((h5.clm_apply continuousAt_const).tendsto).comp tendsto_comap
    refine ⟨_, ((h3.smul h1).add (h4.smul h2)).congr' ?_⟩
    filter_upwards [tendsto_comap.eventually (hπO.mem_nhds hx)] with q hq
    obtain ⟨ρ', hρ'⟩ := isOpenQuotientMap_mk.surjective (Q.proj q.1)
    have h5 := (hG z hz ρ' (hρ' ▸ hq)).contDiffAt
    rw [hρ'] at h5
    have h6 : ContDiffAt ℝ ∞ (fun z' => s z' q.1) z :=
      ((hs.contMDiffAt z hz q hq).comp z (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
    rw [fderiv_fun_smul (h6.differentiableAt (by simp)) (h5.differentiableAt (by simp))]
    rfl

end FurtherTheory.Faithful

end
