/-
Legendrian isotopies of tori in the unit cotangent bundle of three-space extend to homogeneous
Hamiltonian isotopies.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.Manifold.TrackFunction
import Canon.Lemmas.MicrolocalSheaf.Geometry.ConicIsotopy
import Canon.Lemmas.MicrolocalSheaf.Geometry.ConicJet

/-!
# Extension of Legendrian isotopies

A smooth family of Legendrian embeddings of the two-torus in the unit cotangent bundle of `ℝ³` is
carried along by a homogeneous Hamiltonian isotopy of `Ṫ*ℝ³`.

## Main result

* `KnotContact.exists_isHomogeneousHamiltonianIsotopy`: the isotopy.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace KnotContact

/-- The covector `v ↦ ⟪p, v⟫` of `T*ℝ³` at `q`. -/
def covector (x : Phase) : Manifold.CotangentBundle (𝓡 3) Space :=
  ⟨x.1, innerSL ℝ x.2⟩

/-- The direction of a non-zero complex number, as a point of the circle, depends smoothly on it. -/
theorem contMDiffAt_circleExp_arg {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w : ℂ => Circle.exp w.arg) w := by
  refine Manifold.contMDiffAt_of_immersion_comp Manifold.contMDiff_circle_coe
    Topology.IsInducing.subtypeVal (HigherBord.injective_mfderiv_circle_coe _)
    (ContDiffAt.contMDiffAt ?_)
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)⁻¹ * w) w :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_norm ℝ hw)).inv
      (by simpa using hw)).mul contDiffAt_id
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  rw [eq_inv_mul_iff_mul_eq₀ (by simpa using hv)]
  exact Complex.norm_mul_exp_arg_mul_I v

/-- **The parameter near the track.**  A family of embeddings of the torus, read at a parameter that
depends smoothly on a point near its track: it annihilates `p dq` in the directions of the point. -/
theorem exists_legendrianFamily {φ : ℝ → Circle × Circle → Phase}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞
      fun p : ℝ × (Circle × Circle) => φ p.1 p.2) (hinj : ∀ t, Function.Injective (φ t))
    (himm : ∀ t u, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (φ t) u))
    (hleg : ∀ t u v, ⟪(φ t u).2,
      (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (φ t) u v).1⟫ = 0) :
    ∃ (U : Set (ℝ × Phase)) (K : ℝ × ℝ × Phase → Phase), IsOpen U ∧
      ContDiffOn ℝ ∞ K (univ ×ˢ U) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, (t, φ t u) ∈ U ∧ ∀ τ, K (τ, t, φ t u) = φ τ u) ∧
      ∀ τ, ∀ z ∈ U, ∀ v, ⟪(K (τ, z)).2, (fderiv ℝ K (τ, z) (0, v)).1⟫ = 0 := by
  obtain ⟨g, hg, hgφ⟩ := Manifold.exists_contDiff_eq_on_track
    (F := fun p : ℝ × (Circle × Circle) => φ p.1 p.2) hφ (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (fun t _ => hinj t) (fun t _ => himm t)
    (h := fun u : Circle × Circle => ((u.1 : ℂ), (u.2 : ℂ)))
    ((Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space
      (Manifold.contMDiff_circle_coe.comp contMDiff_snd))
  let ρ : ℝ × Phase → Circle × Circle := fun z =>
    (Circle.exp (g z).1.arg, Circle.exp (g z).2.arg)
  have hρ : ∀ z, (g z).1 ≠ 0 → (g z).2 ≠ 0 →
      ContMDiffAt 𝓘(ℝ, ℝ × Phase) ((𝓡 1).prod (𝓡 1)) ∞ ρ z := fun z h1 h2 =>
    ((contMDiffAt_circleExp_arg h1).comp z hg.fst.contMDiff.contMDiffAt).prodMk
      ((contMDiffAt_circleExp_arg h2).comp z hg.snd.contMDiff.contMDiffAt)
  have hρφ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, ρ (t, φ t u) = u := fun t ht u => by
    simp only [ρ, hgφ t ht u, Circle.exp_arg, Prod.mk.eta]
  have hK : ∀ τ z, (g z).1 ≠ 0 → (g z).2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × Phase => φ p.1 (ρ p.2)) (τ, z) := fun τ z h1 h2 =>
    (ContMDiffAt.comp (τ, z) (g := fun p : ℝ × (Circle × Circle) => φ p.1 p.2)
      (f := fun p : ℝ × ℝ × Phase => (p.1, ρ p.2)) (hφ _)
      (contDiff_fst.contMDiff.contMDiffAt.prodMk (ContMDiffAt.comp (τ, z) (g := ρ) (f := Prod.snd)
        (hρ z h1 h2) contDiff_snd.contMDiff.contMDiffAt))).contDiffAt
  refine ⟨{z | (g z).1 ≠ 0 ∧ (g z).2 ≠ 0}, fun p => φ p.1 (ρ p.2),
    (isOpen_ne_fun hg.fst.continuous continuous_const).inter
      (isOpen_ne_fun hg.snd.continuous continuous_const),
    fun p hp => (hK p.1 p.2 hp.2.1 hp.2.2).contDiffWithinAt, fun t ht u => ⟨?_, fun τ => ?_⟩,
    fun τ z hz v => ?_⟩
  · show (g (t, φ t u)).1 ≠ 0 ∧ (g (t, φ t u)).2 ≠ 0
    rw [hgφ t ht u]
    exact ⟨u.1.coe_ne_zero, u.2.coe_ne_zero⟩
  · simp only [hρφ t ht u]
  · have h1 : HasFDerivAt (fun y => φ τ (ρ y)) _ z :=
      ((hK τ z hz.1 hz.2).differentiableAt (by simp)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right τ z)
    have h2 : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (φ τ) (ρ z) :=
      ((hφ (τ, ρ z)).comp (ρ z) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
        (by simp)
    have h3 := hasMFDerivAt_unique h1.hasMFDerivAt (h2.hasMFDerivAt.comp z
      ((hρ z hz.1 hz.2).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h4 := hleg τ (ρ z) (mfderiv 𝓘(ℝ, ℝ × Phase) ((𝓡 1).prod (𝓡 1)) ρ z v)
    exact (congrArg (fun w : Phase => ⟪(φ τ (ρ z)).2, w.1⟫) (DFunLike.congr_fun h3 v)).trans h4

/-- **Extension of Legendrian isotopies.**  A smooth family of Legendrian embeddings of the torus in
the unit covectors of `ℝ³` is carried along, with the cones over it, by a homogeneous Hamiltonian
isotopy. -/
theorem exists_isHomogeneousHamiltonianIsotopy {φ : ℝ → Circle × Circle → Phase}
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞
      fun p : ℝ × (Circle × Circle) => φ p.1 p.2)
    (h1 : ∀ t u, ‖(φ t u).2‖ = 1) (hinj : ∀ t, Function.Injective (φ t))
    (himm : ∀ t u, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (φ t) u))
    (hleg : ∀ t u v, ⟪(φ t u).2,
      (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) (φ t) u v).1⟫ = 0) :
    ∃ Φ, MicrolocalSheaf.IsHomogeneousHamiltonianIsotopy (𝓡 3) univ Φ ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u, ∀ c : ℝ, 0 < c → Φ t (covector ((φ 0 u).1, c • (φ 0 u).2)) =
        covector ((φ t u).1, c • (φ t u).2) := by
  obtain ⟨U, K, hU, hK, hKφ, hKl⟩ := exists_legendrianFamily hφ hinj himm hleg
  set T : Set (ℝ × Phase) :=
    (fun p : ℝ × (Circle × Circle) => (p.1, φ p.1 p.2)) '' (Icc (0 : ℝ) 1 ×ˢ univ)
  have hT : IsCompact T :=
    (isCompact_Icc.prod isCompact_univ).image (continuous_fst.prodMk hφ.continuous)
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := SeidelSmith.exists_cutoff hU hT (by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKφ p.1 hp.1 p.2).1)
  -- the Hamiltonian
  let w : ℝ × Phase → ℝ := fun z => χ z • MicrolocalSheaf.legendrianJet K z
  have hw : ContDiff ℝ ∞ w := SeidelSmith.contDiff_smul_of_tsupport_subset hU hχ hχs
    (MicrolocalSheaf.contDiffOn_legendrianJet hU hK)
  have hH := MicrolocalSheaf.isConicHamiltonian_conicExtension hw hχc.smul_right
  obtain ⟨Φ, hΦ, hs⟩ := hH.exists_isHomogeneousHamiltonianIsotopy
  refine ⟨Φ, hΦ, fun t ht u c hc => hs (fun s => ((φ s u).1, c • (φ s u).2)) (fun s hs => ?_) t ht⟩
  have hn : (φ s u).2 ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  refine ⟨smul_ne_zero hc.ne' hn, ?_⟩
  have hz := hKφ s hs u
  have hKs : ContDiffAt ℝ ∞ K (s, s, φ s u) :=
    hK.contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨trivial, hz.1⟩)
  set V : Phase := fderiv ℝ K (s, s, φ s u) (1, 0)
  -- the velocity of the family
  have hV : HasDerivAt (fun τ => φ τ u) V s := by
    have h2 := (hKs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s (s, φ s u)))
    exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => (hz.2 τ).symm)
  have hwJ : w =ᶠ[nhds (s, φ s u)] MicrolocalSheaf.legendrianJet K := by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) _ ⟨(s, u), ⟨hs, trivial⟩, rfl⟩] with z hz
    simp only [w, hz, one_smul]
  obtain ⟨hf, hb⟩ := MicrolocalSheaf.grad_conicExtension hw (t := s) (x := (φ s u).1)
    (n := (φ s u).2) (q' := V.1) (p' := V.2) (h1 s u)
    (hwJ.eq_of_nhds.trans (by simp [MicrolocalSheaf.legendrianJet, hz.2, V])) fun a b => by
      rw [show (s, (φ s u).1, (φ s u).2) = (s, φ s u) from rfl, hwJ.fderiv_eq]
      exact MicrolocalSheaf.fderiv_legendrianJet (z := (s, φ s u)) hKs (hz.2 s) a b
        (Filter.Eventually.of_forall fun τ => hKl τ _ hz.1 (0, a, b))
  rw [hH.gradFib_smul hn hc, hH.gradBase_smul hn hc, hf, hb, smul_neg, neg_neg]
  exact (HasDerivAt.prodMk hV.hasFDerivAt.fst.hasDerivAt
    (hV.hasFDerivAt.snd.hasDerivAt.const_smul c)).hasDerivWithinAt.congr_deriv (by simp)

end KnotContact
