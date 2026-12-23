/-
Discs over planes stay in boxes, for all structures that cover multiplication by `i` far out.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFamily

/-!
# Discs over planes

In the product of a manifold with planes let the coordinates of the planes be holomorphic where they
are large.  Then the discs between the lines and the shifted axes stay in a box in the planes,
whatever they do in the manifold.  If the structures are multiplication by `i` off a ball of the
manifold, the discs in it also stay in a ball.

## Main results

* `SymplecticKhovanov.norm_plane_le`: the coordinates of the planes are bounded.
* `SymplecticKhovanov.isConfinedMotion_of_coversPlanes`: the pair of the lines and a submanifold
  over the shifted axes is confined.
-/

open EmbeddedKahler Function HeegaardFloer Metric SeidelSmith Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {T W W' : Set M}

/-- Two subsets that confine discs do so together. -/
theorem IsConfining.inter (h : IsConfining J T W) (h' : IsConfining J T W') :
    IsConfining J T (W ∩ W') := fun v hv hJ hb ⟨z₀, hz₀⟩ z =>
  ⟨h v hv (fun z hz hzW => hJ z hz fun h => hzW h.1) hb ⟨z₀, hz₀.1⟩ z,
    h' v hv (fun z hz hzW => hJ z hz fun h => hzW h.2) hb ⟨z₀, hz₀.2⟩ z⟩

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {𝒜 : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {T : Set (M × (Fin N → ℂ))}
  {ρ : ℝ}

/-- A map to the product has a holomorphic coordinate in the planes where its derivative is complex
linear in this coordinate. -/
theorem differentiableAt_plane_of_mfderiv {v : ℂ → M × (Fin N → ℂ)} {z : ℂ} {k : Fin N}
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) v z)
    (h : ((joinEquiv d N).symm (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) v z Complex.I)).2 k =
      Complex.I * ((joinEquiv d N).symm
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + N) → ℂ) v z (1 : ℂ))).2 k) :
    DifferentiableAt ℂ (fun z => (v z).2 k) z := by
  have h0 (ξ : ℂ) := congrArg (fun w : (Fin d → ℂ) × (Fin N → ℂ) => w.2 k) (mfderiv_joined hv ξ)
  have h1 := (hasMFDerivAt_joinSnd (v z)).mdifferentiableAt.comp z hv
  let D : ℂ →L[ℝ] (Fin N → ℂ) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin N → ℂ) (fun z => (v z).2) z
  have h2 : D Complex.I k = Complex.I * D 1 k :=
    (h0 Complex.I).symm.trans (h.trans (congrArg (Complex.I * ·) (h0 1)))
  have h3 : HasFDerivAt (fun z => (v z).2) D z := hasMFDerivAt_iff_hasFDerivAt.1 h1.hasMFDerivAt
  exact ((hasFDerivAt_pi'.1 h3 k).complexOfReal_hasFDerivAt h2).differentiableAt

omit [ChartedSpace (Fin d → ℂ) M] in
/-- **The coordinates of the planes are bounded** along a disc with boundary values on the lines and
the shifted axes, if they are holomorphic where they are large. -/
theorem norm_plane_le {v : C(closedBall (0 : ℂ) 1, M × (Fin N → ℂ))} {k : Fin N}
    (hv : ∀ z ∈ ball (0 : ℂ) 1, ρ < ‖(diskExtension v z).2 k‖ →
      DifferentiableAt ℂ (fun z => (diskExtension v z).2 k) z) (hρ : 5 ≤ ρ)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ((v z).2 k).re + ((v z).2 k).im = 0 ∨
      ∃ r ∈ Icc (0 : ℝ) 1, (v z).2 k ∈ diagonalShift r '' cross)
    (h₀ : ∃ z, ‖(v z).2 k‖ ≤ ρ) (z : closedBall (0 : ℂ) 1) : ‖(v z).2 k‖ ≤ ρ := by
  obtain ⟨z₀, hz₀⟩ := h₀
  have he (z : closedBall (0 : ℂ) 1) : diskExtension v z = v z := dif_pos z.2
  rw [← he]
  refine norm_le_of_cross (f := fun z => (diskExtension v z).2 k) ?_ hρ hv (fun z hz => ?_)
    ⟨z₀, z₀.2, (he z₀).symm ▸ hz₀⟩ z.2
  · refine continuousOn_iff_continuous_domRestrict.2 (((continuous_apply k).comp
      (continuous_snd.comp v.continuous)).congr fun z => ?_)
    exact congrArg (fun p : M × (Fin N → ℂ) => p.2 k) (he z).symm
  · have h1 := hb ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)
    rwa [← he] at h1

/-- The discs between the lines and the shifted axes are confined by boxes in the planes. -/
theorem isConfining_planes (h𝒜 : ∀ r, CoversPlanes {z | ρ < ‖z‖} (𝒜 r)) (hρ : 5 ≤ ρ)
    (hT : ∀ p ∈ T, ∀ k, (p.2 k).re + (p.2 k).im = 0 ∨
      ∃ r ∈ Icc (0 : ℝ) 1, p.2 k ∈ diagonalShift r '' cross) :
    IsConfining 𝒜 T {p | ∀ k, ‖p.2 k‖ ≤ ρ} := by
  intro v hv hol hb ⟨z₀, hz₀⟩ z k
  refine norm_plane_le (fun z hz hz' => ?_) hρ (fun z hz => hT _ (hb z hz) k) ⟨z₀, hz₀ k⟩ z
  obtain ⟨r, -, s, hs, h⟩ := hol z hz fun h => hz'.not_ge (h k)
  refine differentiableAt_plane_of_mfderiv ((hv.contMDiffAt
    (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)) ?_
  rw [h]
  exact h𝒜 r s hs _ k hz' _

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {s R : ℝ} {K L₀ : Set M}

/-- Balls confine the discs in the manifold, if the structures are the complex one outside. -/
theorem isConfining_ball (hι : IsKahlerEmbedding (d := d) ι)
    (h𝒜 : IsTamedFamily (planesEmbedding s N ι) (K ×ˢ univ) 𝒜) (hK : ∀ m ∈ K, ‖ι m‖ ≤ R)
    (hT : ∀ p ∈ T, ‖ι p.1‖ ≤ R) : IsConfining 𝒜 T {p | ‖ι p.1‖ ≤ R} := by
  intro v hv hol hb _ z
  have hd (z) (hz : z ∈ ball (0 : ℂ) 1) := (hv.contMDiffAt
    (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  let w : C(closedBall (0 : ℂ) 1, M) := ContinuousMap.comp ⟨Prod.fst, continuous_fst⟩ v
  have hw : diskExtension w = fun z => (diskExtension v z).1 :=
    funext fun z => MaslovTransport.diskExtension_comp _ v z
  refine FurtherTheory.SymplecticKhovanov.norm_disc_le (u := w)
    (fun p => (hι.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt) hι.2.2 ?_
    (fun z hz hz' => ?_) (fun z hz => hT _ (hb z hz)) z
  · rw [hw]
    exact fun z hz => (contMDiffAt_joined (hv.contMDiffAt
      (isOpen_ball.mem_nhds hz))).1.contMDiffWithinAt
  · rw [hw] at hz' ⊢
    obtain ⟨r, -, s, hs, h⟩ := hol z hz hz'.not_ge
    rw [(h𝒜.isTamedStructure r).eq_complexStructure s hs _ fun h => hz'.not_ge (hK _ h.1)] at h
    have h1 := mfderiv_joined (hd z hz) Complex.I
    rw [h] at h1
    exact (congrArg Prod.fst h1).symm.trans (congrArg
      (fun w : (Fin d → ℂ) × (Fin N → ℂ) => Complex.I • w.1) (mfderiv_joined (hd z hz) (1 : ℂ)))

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
variable (N) (ι) in
/-- The product of a ball of the manifold and a box in the planes. -/
def planeBox (R ρ : ℝ) : Set (M × (Fin N → ℂ)) := {p | ‖ι p.1‖ ≤ R ∧ ∀ k, ‖p.2 k‖ ≤ ρ}

omit [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Boxes are compact. -/
theorem isCompact_planeBox [FiniteDimensional ℂ E] (hι : IsClosedEmbedding ι) :
    IsCompact (planeBox N ι R ρ) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  have h1 : planeBox N ι R ρ = (ι ⁻¹' closedBall 0 R) ×ˢ univ.pi fun _ => closedBall (0 : ℂ) ρ := by
    ext p
    simp [planeBox]
  rw [h1]
  exact (hι.isCompact_preimage (isCompact_closedBall 0 _)).prod
    (isCompact_univ_pi fun _ => isCompact_closedBall 0 _)

/-- **The lines and a submanifold over the shifted axes are a confined pair** for all families of
structures that are the complex one off a ball of the manifold and cover multiplication by `i` far
out in the planes. -/
theorem isConfinedMotion_of_coversPlanes [FiniteDimensional ℂ E] {V : Set (M × (Fin N → ℂ))}
    (hι : IsKahlerEmbedding (d := d) ι) (h𝒜 : IsTamedFamily (planesEmbedding s N ι) (K ×ˢ univ) 𝒜)
    (h𝒜' : ∀ r, CoversPlanes {z | ρ < ‖z‖} (𝒜 r)) (hρ : 5 ≤ ρ) (hL₀ : IsCompact L₀)
    (hV : IsClosed V) (hVk : ∀ p ∈ V, ∀ k, p.2 k ∈ diagonalShift 1 '' cross)
    (hK : ∀ m ∈ K, ‖ι m‖ ≤ R) (hL₀R : ∀ m ∈ L₀, ‖ι m‖ ≤ R) (hVR : ∀ p ∈ V, ‖ι p.1‖ ≤ R) :
    IsConfinedMotion 𝒜 (fun _ => id) (L₀ ×ˢ antidiagonal N) V (planeBox N ι R ρ)
      (planeBox N ι (R + 1) (ρ + 1)) := by
  have hιc : IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have : T2Space M := hιc.isEmbedding.t2Space
  have hT (p) (hp : p ∈ L₀ ×ˢ antidiagonal N ∪ ⋃ r ∈ Icc (0 : ℝ) 1, id '' V) :
      ‖ι p.1‖ ≤ R ∧ ∀ k, (p.2 k).re + (p.2 k).im = 0 ∨
        ∃ r ∈ Icc (0 : ℝ) 1, p.2 k ∈ diagonalShift r '' cross := by
    rcases hp with hp | hp
    · exact ⟨hL₀R _ hp.1, fun k => .inl (hp.2 k)⟩
    · obtain ⟨-, -, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      exact ⟨hVR q hq, fun k => .inr ⟨1, right_mem_Icc.2 zero_le_one, hVk q hq k⟩⟩
  have hW {t : ℝ} (ht : 0 ≤ t) : IsConfining 𝒜 (L₀ ×ˢ antidiagonal N ∪
      ⋃ r ∈ Icc (0 : ℝ) 1, id '' V) (planeBox N ι (R + t) (ρ + t)) :=
    (isConfining_ball hι h𝒜 (fun m hm => (hK m hm).trans (le_add_of_nonneg_right ht))
      fun p hp => (hT p hp).1.trans (le_add_of_nonneg_right ht)).inter
      (isConfining_planes (fun r t' ht' p k hp => h𝒜' r t' ht' p k
        ((le_add_of_nonneg_right ht).trans_lt hp)) (hρ.trans (le_add_of_nonneg_right ht))
          fun p hp => (hT p hp).2)
  refine ⟨hL₀.isClosed.prod isClosed_antidiagonal, hV, isCompact_planeBox hιc, ?_,
    by simpa using hW le_rfl, hW zero_le_one, ?_⟩
  · have h1 : IsOpen {p : M × (Fin N → ℂ) | ‖ι p.1‖ < R + 1 ∧ ∀ k, ‖p.2 k‖ < ρ + 1} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_lt (hιc.continuous.comp continuous_fst).norm continuous_const).inter
        (isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const)
    have h2 : {p : M × (Fin N → ℂ) | ‖ι p.1‖ < R + 1 ∧ ∀ k, ‖p.2 k‖ < ρ + 1} ⊆
        planeBox N ι (R + 1) (ρ + 1) := fun q hq => ⟨hq.1.le, fun k => (hq.2 k).le⟩
    exact fun p hp => interior_maximal h2 h1
      ⟨hp.1.trans_lt (lt_add_one R), fun k => (hp.2 k).trans_lt (lt_add_one ρ)⟩
  · rintro r - p ⟨hp, q, hq, rfl⟩
    exact ⟨hL₀R _ hp.1, fun k => (norm_le_of_mem_cross (hp.2 k) (hVk _ hq k)).trans
      ((by norm_num : (_ : ℝ) ≤ 5).trans hρ)⟩

end SymplecticKhovanov
