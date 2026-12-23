/-
Diffeomorphisms which carry isotopic foams to each other.
-/
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.Flattening
import Canon.Lemmas.FurtherProofs.FoamMaps.BallPath
import Canon.Lemmas.FurtherProofs.FoamMaps.Balls

/-!
# Isotopic foams in the cylinder

An isotopy of foams in space is followed by a diffeomorphism of the line times the 3-sphere which
does not move small balls at infinity.

## Main result

* `FurtherProofs.FoamMaps.exists_diffeomorph_foam`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter InstantonWeb InstantonWeb.SphereModel Manifold
open GaugeAnalysis.FoamIsotopy (IsSlabFamily exists_flat_of_isSlabFamily)
open GaugeAnalysis.WebAtlas (coordMap signedPoint_true norm_mul_norm_eq_one norm_mul_lt_one
  norm_le_of_mem_hopfWeb)

noncomputable section

namespace FurtherProofs.FoamMaps

/-- **Isotopic foams** are carried to each other by a diffeomorphism off small balls, which moves
given points of the first foam as the isotopy does. -/
theorem exists_diffeomorph_foam {K₀ K₁ : Web} {F F' : Foam K₀ K₁} {r₀ r₁ : ℝ}
    {h h' : ℝ × SpaceTime → SpaceTime} (H : IsSlabFamily h h') (hh0 : ∀ q ∈ Foam.slab, h (0, q) = q)
    (hFF' : (fun q => h (1, q)) '' F.carrier = F'.carrier) {Z : Set SpaceTime} (hZ : Z.Finite)
    (hZF : ∀ q ∈ Z, q ∈ F.carrier ∧ q.1 ∈ Ioo 0 1 ∧ (h (1, q)).1 ∈ Ioo 0 1)
    (h₀ : IsBallRadius K₀ r₀) (h₁ : IsBallRadius K₁ r₁) :
    ∃ σ : ℝ → ℝ, IsBallPath F r₀ r₁ σ ∧ IsBallPath F' r₀ r₁ σ ∧
      ∃ Θ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace,
        (∀ p : CylinderSpace, p.1 ∉ Icc 0 1 → Θ p = p) ∧
          Θ ⁻¹' foamSharpSet F' σ = foamSharpSet F σ ∧ Θ ⁻¹' markedTube σ = markedTube σ ∧
            Θ ⁻¹' hopfBand σ = hopfBand σ ∧
              ∀ q ∈ Z, Θ (q.1, toSphere q.2) = ((h (1, q)).1, toSphere (h (1, q)).2) := by
  obtain ⟨f, k, hf, hk, hfk, hfix, hf0, hF, hfZ⟩ :=
    exists_flat_of_isSlabFamily H hh0 hFF' hZ fun q hq => (hZF q hq).2
  have hinj (s : ℝ) : Function.Injective fun q => f (s, q) :=
    Function.LeftInverse.injective (g := fun q => k (s, q)) fun q => (hfk s q).1
  have hend {s : ℝ} {q : SpaceTime} (hq : (f (s, q)).1 ∉ Ioo 0 1) : f (s, q) = q :=
    hinj s (hfix s _ hq)
  let T : Set SpaceTime := f '' (Icc 0 1 ×ˢ F.carrier)
  have hT : IsCompact T := (isCompact_Icc.prod F.isCompact_carrier).image hf.continuous
  have hTF (q) (hq : q ∈ F.carrier) : q ∈ T := ⟨(0, q), ⟨⟨le_rfl, zero_le_one⟩, hq⟩, hf0 q⟩
  have hTF' (q) (hq : q ∈ F'.carrier) : q ∈ T :=
    ⟨(1, k (1, q)), ⟨⟨zero_le_one, le_rfl⟩, (hF _).1 (by rwa [(hfk 1 q).2])⟩, (hfk 1 q).2⟩
  have hT' (q) (hq : q ∈ T) (h : q.1 ∉ Ioo 0 1) : q ∈ F.carrier := by
    obtain ⟨⟨s, q⟩, ⟨-, hq⟩, rfl⟩ := hq
    rwa [hend h]
  obtain ⟨ε, hε, hc⟩ := F.exists_collar
  have hT₀ : ∀ q ∈ T, q.1 ≤ 0 → ‖q.2‖ * r₀ < 1 := fun q hq h => by
    have h1 := hT' q hq fun h' => h'.1.not_ge h
    have h2 : q.1 = 0 := le_antisymm h (F.subset_slab h1).1.1
    exact norm_mul_lt_one h₀ (((hc q.1 q.2).1 h2.ge (h2 ▸ hε)).1 h1)
  have hT₁ : ∀ q ∈ T, 1 ≤ q.1 → ‖q.2‖ * r₁ < 1 := fun q hq h => by
    have h1 := hT' q hq fun h' => h'.2.not_ge h
    have h2 : q.1 = 1 := le_antisymm (F.subset_slab h1).1.2 h
    exact norm_mul_lt_one h₁ (((hc q.1 q.2).2 (by linarith) h2.le).1 h1)
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := exists_radii hT one_pos h₀.1 h₁.1 hT₀ hT₁
  refine ⟨σ, ⟨h1, h2, h3, h4, fun t x hx => notMem_image_closedBall (h5 (t, x) (hTF _ hx))⟩,
    ⟨h1, h2, h3, h4, fun t x hx => notMem_image_closedBall (h5 (t, x) (hTF' _ hx))⟩, ?_⟩
  have hder (s y) : Function.Bijective (fderiv ℝ (fun q => f (s, q)) y) := by
    have h1 : ContDiff ℝ ∞ fun q => f (s, q) := hf.comp (contDiff_const.prodMk contDiff_id)
    have h2 : ContDiff ℝ ∞ fun q => k (s, q) := hk.comp (contDiff_const.prodMk contDiff_id)
    rw [← mfderiv_eq_fderiv]
    exact bijective_mfderiv_of_leftInverse (h1.differentiable (by simp) y).mdifferentiableAt
      (h2.differentiable (by simp) _).mdifferentiableAt (.of_forall fun q => (hfk s q).1) rfl
  have hO : IsOpen {q : SpaceTime | ‖q.2‖ * σ q.1 < 1} :=
    isOpen_lt (continuous_snd.norm.mul (h1.continuous.comp continuous_fst)) continuous_const
  obtain ⟨Φ, τ, hΦ, -, -, h6, -, -, h7, -, h8⟩ := exists_supportedFamily_extending_fixing
    F.isCompact_carrier isOpen_univ (subset_univ _) (f := fun s q => f (s, q)) hf.contDiffOn
      (fun q _ => hf0 q) hO isOpen_empty (fun s y hy => hy.1.elim) (fun s _ => (hinj s).injOn)
        (fun s _ y _ => hder s y) (fun s hs y hy => .inl (h5 _ ⟨(s, y), ⟨hs, hy⟩, rfl⟩))
          (A₀ := {q | q.1 ∉ Ioo 0 1}) (isOpen_Ioo.preimage continuous_fst).isClosed_compl
            (fun s _ y hy => hfix s y hy.1) fun s _ y _ hy => hend hy ▸ hy
  have h9 (q) (hq : q ∈ F.carrier) : Φ 1 q = f (1, q) := by
    rw [h8.self_of_nhdsSet _ hq 1, h7]
  obtain ⟨Θ, h10, h11⟩ := exists_diffeomorph_coordMap true hΦ
  rw [show coordMap true = toSphere from signedPoint_true] at h10 h11
  have hfix' (p : CylinderSpace) (hp : ∀ x, toSphere x = p.2 → Φ 1 (p.1, x) = (p.1, x)) :
      Θ p = p := by
    by_cases h : p.2 ∈ range toSphere
    · obtain ⟨x, hx⟩ := h
      have h12 := h10 (p.1, x)
      rw [hp x hx, hx] at h12
      exact h12
    · exact h11 p h
  have h12 (p : CylinderSpace) (hp : p.1 ∉ Ioo 0 1) : Θ p = p := hfix' p fun x _ => h6 1 _ hp
  have h13 (p : CylinderSpace) (hp : p.2 ∈ fromInfinity '' closedBall 0 (σ p.1)) : Θ p = p :=
    hfix' p fun x hx => hΦ.eq_of_notMem 1 fun h => notMem_image_closedBall h (hx ▸ hp)
  have h14 {Z : Set CylinderSpace} (hZ : ∀ p ∈ Z, Θ p = p) : Θ ⁻¹' Z = Z :=
    ext fun p => ⟨fun h => Θ.injective (hZ _ h) ▸ h, fun h => by rwa [mem_preimage, hZ p h]⟩
  have h15 : Θ ⁻¹' {p | ∃ x, (p.1, x) ∈ F'.carrier ∧ toSphere x = p.2} =
      {p | ∃ x, (p.1, x) ∈ F.carrier ∧ toSphere x = p.2} := by
    refine ext fun p => ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, hx, e⟩ => ?_⟩
    · have h16 : k (1, ((Θ p).1, x)) ∈ F.carrier := (hF _).1 (by rwa [(hfk 1 _).2])
      have h17 := h10 (k (1, ((Θ p).1, x)))
      rw [h9 _ h16, (hfk 1 _).2, e] at h17
      rw [← Θ.injective h17]
      exact ⟨_, h16, rfl⟩
    · have h17 := h10 (p.1, x)
      rw [h9 _ hx, e] at h17
      exact ⟨(f (1, (p.1, x))).2, h17 ▸ (hF _).2 hx, (congrArg Prod.snd h17).symm⟩
  let B : Set CylinderSpace := {p | (∃ x, (p.1 < 0 ∧ x ∈ K₀.carrier ∨ 1 < p.1 ∧ x ∈ K₁.carrier) ∧
    toSphere x = p.2) ∨ p.2 ∈ fromInfinity '' hopfLink (σ p.1)}
  have h16 (G : Foam K₀ K₁) : foamSharpSet G σ =
      {p | ∃ x, (p.1, x) ∈ G.carrier ∧ toSphere x = p.2} ∪ B := ext fun p => by
    simp only [foamSharpSet, B, mem_image, mem_ofPred_eq, mem_union, or_and_right, exists_or,
      or_assoc]
  refine ⟨Θ, fun p hp => h12 p fun h => hp (Ioo_subset_Icc_self h), ?_, h14 ?_, h14 ?_,
    fun q hq => ?_⟩
  · rw [h16, h16, preimage_union, h15, h14]
    rintro p (⟨x, hx | hx, -⟩ | ⟨y, hy, e⟩)
    · exact h12 p fun h => h.1.not_gt hx.1
    · exact h12 p fun h => h.2.not_gt hx.1
    · exact h13 p ⟨y, mem_closedBall_zero_iff.2
        ((norm_le_of_mem_hopfWeb (h2 _) hy).trans (by linarith [h2 p.1])), e⟩
  · exact fun p hp => h13 p (image_mono ball_subset_closedBall hp)
  · exact fun p hp => h13 p (image_mono (fun y => mem_closedBall_of_mem_hopfSegment (h2 _)) hp)
  · rw [← hfZ q hq, ← h9 q (hZF q hq).1]
    exact h10 q

end FurtherProofs.FoamMaps
