/-
Sections that separate the classes of representations separate tangent vectors somewhere.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum
import Canon.Lemmas.FurtherProofs.LaszloVacuum.InjectiveDerivative

/-!
# Sections that separate tangent vectors

Let finitely many smooth sections of a power of the prequantum line bundle have no common zero and
separate the classes of irreducible representations.  In every open set there is then a class at
which they separate tangent vectors: a curve of representations along which the values of the
sections are proportional to first order does not move the class to first order.

## Main result

* `LaszloVacuum.exists_forall_mfderiv_eq_zero`
-/

open Filter FurtherTheory.Faithful FlatConnection Function QuantumRep.SUn Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloVacuum

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **Sections that separate classes separate tangent vectors** at some class of every non-empty
open set. -/
theorem exists_forall_mfderiv_eq_zero {k : ℕ+} {ι : Type*} [Fintype ι] {s : ι → IrrTotal Q → ℂ}
    (hs : ∀ i, s i ∈ Q.smoothSections k) (h0 : ∀ p, ∃ i, s i p ≠ 0)
    (hsep : ∀ p q, (∀ i j, s i p * s j q = s j p * s i q) → Q.projIrr p = Q.projIrr q)
    {O : Set (irreducibleModuli g n d)} (hO : IsOpen O) (hne : O.Nonempty) :
    letI := Q.charted
    ∃ m ∈ O, ∀ γ : ℝ → IrreducibleRep g n d, IsSmoothFamilyAt 𝓘(ℝ) γ 0 → (γ 0).toModuli = m →
      ∀ (f : ι → ℝ → ℂ) (a : ℂ), (∀ᶠ t in 𝓝 0, ∀ p, Q.projIrr p = (γ t).toModuli →
        ∃ c : ℂ, ∀ i, s i p = c * f i t) → (∀ i, HasDerivAt (f i) (a * f i 0) 0) →
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g n)) (fun t => (γ t).toModuli) 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (moduliDim g n))) = 0 := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  obtain ⟨m₀, hm₀⟩ := hne
  obtain ⟨p₀, rfl⟩ := surjective_projIrr Q m₀
  obtain ⟨i₀, hi₀⟩ := h0 p₀
  have hne : ∀ᶠ p in (𝓝 (Q.projIrr p₀)).comap Q.projIrr, s i₀ p ≠ 0 := by
    have hU : IsOpen {p : IrrTotal Q | s i₀ p ≠ 0} :=
      isOpen_ne_fun (hs i₀).1.continuous continuous_const
    filter_upwards [preimage_mem_comap (exists_projIrr_eq_mem_nhds Q hU (p := p₀) hi₀)]
      with p ⟨q, hq, hqp⟩ h0
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff q.1 p.1).1 (congrArg Subtype.val hqp)
    exact hq (by rw [← (hs i₀).2 c q p hc, h0, zero_mul])
  have hse : ∀ i (p q : IrrTotal Q), Q.projIrr p = Q.projIrr q →
      s i p * s i₀ q = s i q * s i₀ p := fun i p q hpq => by
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
    rw [← (hs i).2 c p q hc, ← (hs i₀).2 c p q hc]
    ring
  choose φ hφ hφs using fun i => exists_coefficient hπ Q.surjective_mfderiv_proj
    (surjective_projIrr Q) (hs i).1 (hs i₀).1 (hse i) hne
  obtain ⟨W, hW, hWo, hmW⟩ := mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds hm₀)
    (eventually_comap.1 (hne.and (eventually_all.2 hφs))))
  let e := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
  let F : EuclideanSpace ℝ (Fin (moduliDim g n)) → ι → ℂ := fun y i => φ i (e.symm y)
  have hF : ∀ y ∈ e.target, ContDiffAt ℝ 1 F y := fun y hy => contDiffAt_pi.2 fun i => by
    have h1 : ContMDiffAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ e.symm y :=
      (contMDiffOn_chart_symm (I := 𝓡 (moduliDim g n))).contMDiffAt (e.open_target.mem_nhds hy)
    exact (((hφ i).contMDiffAt.comp y h1).contDiffAt).of_le (by simp)
  obtain ⟨y, hy, hinj⟩ := exists_injective_fderiv (f := F) (e.isOpen_inter_preimage_symm hWo)
    ⟨e (Q.projIrr p₀), e.map_source (mem_chart_source _ _), by
      rwa [mem_preimage, e.left_inv (mem_chart_source _ _)]⟩
    (fun y hy => (hF y hy.1).contDiffWithinAt) (fun y hy y' hy' hyy' => by
      obtain ⟨p, hp⟩ := surjective_projIrr Q (e.symm y)
      obtain ⟨q, hq⟩ := surjective_projIrr Q (e.symm y')
      refine e.symm.injOn hy.1 hy'.1 ?_
      rw [← hp, ← hq]
      refine hsep p q fun i j => ?_
      have h1 := ((hW hy.2).2 p hp).2
      have h2 := ((hW hy'.2).2 q hq).2
      have h3 : ∀ i, φ i (Q.projIrr p) = φ i (Q.projIrr q) := fun i => by
        rw [hp, hq]
        exact congrFun hyy' i
      rw [h1 i, h1 j, h2 i, h2 j, h3 i, h3 j]
      ring)
  refine ⟨e.symm y, (hW hy.2).1, fun γ hγ hγy f a hf hfa => ?_⟩
  have hA : IsModuliAtlas g n d := Q.smooth_iff
  have hg : 0 < g := two_pos.trans_le Q.two_le_genus
  have hc : ContMDiffAt 𝓘(ℝ) (𝓡 (moduliDim g n)) ∞ (fun t => (γ t).toModuli) 0 :=
    hA.contMDiffAt_toModuli hg hγ
  have hmem : (γ 0).toModuli ∈ W ∩ e.source := by
    rw [hγy]
    exact ⟨hy.2, e.map_target hy.1⟩
  have hye : e (γ 0).toModuli = y := by rw [hγy, e.right_inv hy.1]
  have he : ContMDiffAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ e (γ 0).toModuli :=
    (contMDiffOn_chart (I := 𝓡 (moduliDim g n))).contMDiffAt (e.open_source.mem_nhds hmem.2)
  have hs' : ContMDiffAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ e.symm (e (γ 0).toModuli) :=
    (contMDiffOn_chart_symm (I := 𝓡 (moduliDim g n))).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hmem.2))
  have hu := (((he.comp 0 hc).contDiffAt).differentiableAt (by simp)).hasDerivAt
  have hW' : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).toModuli ∈ W ∩ e.source :=
    hc.continuousAt.eventually ((hWo.inter e.open_source).mem_nhds hmem)
  -- the ratios of the sections along the curve
  have hφf : ∀ᶠ t in 𝓝 (0 : ℝ), f i₀ t ≠ 0 ∧ ∀ i, φ i (γ t).toModuli = f i t / f i₀ t := by
    filter_upwards [hW', hf] with t h1 h2
    obtain ⟨p, hp⟩ := surjective_projIrr Q (γ t).toModuli
    obtain ⟨c, hc⟩ := h2 p hp
    obtain ⟨h3, h4⟩ := (hW h1.1).2 p hp
    rw [hc i₀] at h3
    have h5 := right_ne_zero_of_mul h3
    refine ⟨h5, fun i => ?_⟩
    have h6 := h4 i
    rw [hc i, hc i₀, hp] at h6
    rw [eq_div_iff h5]
    exact mul_left_cancel₀ (left_ne_zero_of_mul h3) (by linear_combination -h6)
  have hd : HasDerivAt (fun t => F (e (γ t).toModuli)) 0 0 := hasDerivAt_pi.2 fun i => by
    have h1 := ((hfa i).div (hfa i₀) hφf.self_of_nhds.1).congr_deriv
      (show _ = (0 : ℂ) by ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hφf, hW'] with t h2 h3
    show φ i (e.symm (e (γ t).toModuli)) = f i t / f i₀ t
    rw [e.left_inv h3.2, h2.2 i]
  have hu0 := hinj ((((hF y hy.1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hu hye.symm).unique hd |>.trans (map_zero _).symm)
  rw [hu0] at hu
  have h1 : (fun t => (γ t).toModuli) =ᶠ[𝓝 0] e.symm ∘ (e ∘ fun t => (γ t).toModuli) :=
    hW'.mono fun t ht => (e.left_inv ht.2).symm
  have h2 := (((hs'.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    hu.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h1).mfderiv
  refine (congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => B 1) h2).trans ?_
  exact (congrArg (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) e.symm (e (γ 0).toModuli))
    (one_smul ℝ _)).trans (map_zero _)

end LaszloVacuum
