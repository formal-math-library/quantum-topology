/-
Equivalent families of circles are joined through systems.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FurtherTheory.PantsBoundary
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.SlideConnected
import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Topology.FiberBundle.Classical

/-!
# Equivalent families and systems of circles

Isotopies and handleslides only see the circles of a family as sets.  When a family is a system,
disjoint smooth circles off the basepoint which do not cut the surface, the circles after a move
are again those of a system.  So a chain of moves from a system runs through systems.

## Main results

* `FurtherTheory.FloerNaturality.exists_isSystem_of_isotopy`: the circles after an isotopy.
* `FurtherTheory.FloerNaturality.exists_isSystem_of_handleslide`: the circles after a handleslide.
* `FurtherTheory.FloerNaturality.exists_systemsJoined`: a chain of moves.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {avoid : Set X} {w : X}
  {γ γ' : Fin n → Circle → X}

/-- The image of a round circle under an embedding of a neighbourhood is a smooth circle. -/
theorem exists_circle_of_sphere [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {U : Set ℂ} {P : ℂ → X}
    (hU : IsOpen U) (hinj : InjOn P U) (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdiff : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hs : Metric.sphere a r ⊆ U) :
    ∃ c : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
      range c = P '' Metric.sphere a r := by
  have ht : ContDiff ℝ ∞ fun z : ℂ => z + a := contDiff_id.add contDiff_const
  have hsub : ∀ z ∈ Metric.sphere (0 : ℂ) r, z + a ∈ U := fun z hz => hs <| by
    simpa [mem_sphere_iff_norm] using hz
  have hd : ∀ z ∈ (fun z : ℂ => z + a) ⁻¹' U,
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => P (z + a)) z) := fun z hz => by
    refine injective_mfderiv_comp_plane (g := P) ht.contDiffAt ?_
      (hP.contMDiffAt (hU.mem_nhds hz)) (hdiff _ hz)
    rw [fderiv_add_const, fderiv_fun_id]
    exact injective_id
  refine ⟨fun u => P ((r : ℂ) * u + a), INV.isSmoothEmbedding_comp_circle (g := fun z => P (z + a))
    (V := (fun z => z + a) ⁻¹' U) (hU.preimage ht.continuous)
    (hP.comp ht.contMDiff.contMDiffOn fun z hz => hz) hd hr hsub
    fun z hz z' hz' h => add_right_cancel (hinj (hsub z hz) (hsub z' hz') h), ?_⟩
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨_, ?_, rfl⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_sphere_iff_norm] at hz
    refine ⟨⟨(r : ℂ)⁻¹ * (z - a), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, hz,
        inv_mul_cancel₀ hr.ne']
    · show P ((r : ℂ) * ((r : ℂ)⁻¹ * (z - a)) + a) = P z
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne'), sub_add_cancel]

/-- A boundary circle of embedded pants is a smooth circle. -/
theorem exists_circle_of_mem_boundaryImages [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {U : Set ℂ}
    {P : ℂ → X} (hU : IsOpen U) (hsub : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hP : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hdiff : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {C : Set X}
    (hC : C ∈ BP.boundaryImages P) :
    ∃ c : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧ range c = C := by
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 3 → 1 / 4 ≤ ‖z‖ → 1 / 4 ≤ ‖z - 1‖ → z ∈ U := fun z h h' h'' =>
    hsub (mem_discWithHoles_two.2 ⟨h, h', h''⟩)
  rcases hC with rfl | rfl | rfl <;>
    refine exists_circle_of_sphere hU hinj hP hdiff (by norm_num) fun z hz => ?_ <;>
    rw [mem_sphere_iff_norm] at hz <;>
    have h1 := norm_sub_norm_le z 1 <;>
    have h2 := norm_sub_norm_le 1 z <;>
    rw [norm_one, norm_sub_rev] at h2 <;>
    rw [norm_one] at h1 <;>
    first
    | (rw [sub_zero] at hz; exact hmem z (by linarith) (by linarith) (by linarith))
    | exact hmem z (by linarith) (by linarith) hz.ge

/-- The circles after a handleslide of a system are those of a system. -/
theorem exists_isSystem_of_handleslide [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    (hγ : IsSystem avoid γ) (h : IsSmoothHandleslide avoid γ γ') :
    ∃ δ : Fin n → Circle → X, range (range ∘ δ) = range (range ∘ γ') ∧ IsSystem avoid δ ∧
      IsSmoothHandleslide avoid γ δ := by
  classical
  obtain ⟨σ, i, j, hij, hl, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := id h
  have hbd' : BP.boundaryImages P = {range (γ i), range (γ j), range (γ' (σ j))} := hbd
  have hmem : range (γ' (σ j)) ∈ BP.boundaryImages P := by simp [hbd']
  obtain ⟨c, hc, hcr⟩ := exists_circle_of_mem_boundaryImages hU hsub hinj hP hdiff hmem
  have hδ : ∀ l, range (update γ j c l) = range (γ' (σ l)) := fun l => by
    rcases eq_or_ne l j with rfl | hlj
    · rw [update_self, hcr]
    · rw [update_of_ne hlj, hl l hlj]
  have hcQ : range c ⊆ P '' Manifold3.discWithHoles 2 :=
    hcr ▸ ((BP.pants_image_topology hU hsub hinj hP hdiff).2.2 _ hmem).1
  have hcγ : ∀ l, l ≠ j → Disjoint (range c) (range (γ l)) := fun l hlj => by
    rcases eq_or_ne l i with rfl | hli
    · rw [hcr]
      exact (disjoint_of_pants_boundary hsub hinj
        (hbd.trans (insert_comm (range (γ l)) (range (γ j)) {range (γ' (σ j))}))).symm
    · exact (hdis l hli hlj).mono_left hcQ
  set T : Set X := ⋃ l : {l // l ≠ j}, range (γ l) with hTdef
  have hsplit : ∀ C : Fin n → Set X, (∀ l, l ≠ j → C l = range (γ l)) → (⋃ l, C l) = T ∪ C j := by
    intro C hC
    ext x
    simp only [T, mem_union, mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨l, hx⟩
      rcases eq_or_ne l j with rfl | hlj
      exacts [Or.inr hx, Or.inl ⟨l, hlj, hC l hlj ▸ hx⟩]
    · rintro (⟨l, hlj, hx⟩ | hx)
      exacts [⟨l, (hC l hlj).symm ▸ hx⟩, ⟨j, hx⟩]
  have hT : IsClosed T := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (hγ.isSmoothEmbedding l).isEmbedding.continuous).isClosed
  refine ⟨update γ j c, ?_, ⟨fun l => ?_, fun l l' hll => ?_, fun l => ?_, ?_⟩,
    FloerTheory.BorderedMoves.isSmoothHandleslide_reindex' h (Equiv.refl _) σ.symm (fun _ => rfl)
      fun l => by rw [hδ, σ.apply_symm_apply]⟩
  · rw [show range ∘ update γ j c = (range ∘ γ') ∘ σ from funext hδ, σ.surjective.range_comp]
  · rcases eq_or_ne l j with rfl | hlj
    · rwa [update_self]
    · rw [update_of_ne hlj]
      exact hγ.isSmoothEmbedding l
  · rcases eq_or_ne l j with rfl | hlj
    · rw [update_self, update_of_ne hll.symm]
      exact hcγ l' hll.symm
    · rw [update_of_ne hlj]
      rcases eq_or_ne l' j with rfl | hlj'
      · rw [update_self]
        exact (hcγ l hlj).symm
      · rw [update_of_ne hlj']
        exact hγ.disjoint hll
  · rcases eq_or_ne l j with rfl | hlj
    · rw [update_self]
      exact havoid.mono_left hcQ
    · rw [update_of_ne hlj]
      exact hγ.disjoint_avoid l
  · rw [hsplit (fun l => range (update γ j c l)) fun l hlj => by rw [update_of_ne hlj]]
    refine Sutured.Slides.isPreconnected_compl_slide (A := range (γ i)) (B := range (γ j))
      hU hsub hinj hP hdiff hT (by rw [update_self, hcr, hbd'])
      (fun x hx => mem_iUnion.2 ⟨⟨i, hij⟩, hx⟩) ?_ ?_
    · rintro x ⟨hx, hxQ⟩
      obtain ⟨⟨l, hlj⟩, hx⟩ := mem_iUnion.1 hx
      rcases eq_or_ne l i with rfl | hli
      exacts [hx, absurd hx (disjoint_left.1 (hdis l hli hlj) hxQ)]
    · rw [← hsplit (fun l => range (γ l)) fun _ _ => rfl]
      exact hγ.isPreconnected_compl

variable [RiemannSurface X] [CompactSpace X]

/-- The circles after an isotopy of a system are those of a system. -/
theorem exists_isSystem_of_isotopy (hav : IsClosed avoid) (hγ : IsSystem avoid γ)
    (h : IsSmoothCircleIsotopy avoid γ γ') :
    ∃ δ : Fin n → Circle → X, range (range ∘ δ) = range (range ∘ γ') ∧ IsSystem avoid δ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  obtain ⟨D, -, -, -, hfix, hD⟩ :=
    BP.exists_diffeotopy_of_isSmoothCircleIsotopy hav isCompact_univ (subset_univ _) h
  refine ⟨fun i => D 1 ∘ γ i, ?_, ?_⟩
  · rw [← hD]
    exact congrArg range (funext fun i => range_comp (D 1) (γ i))
  · have := hγ.map (D 1)
    rwa [(image_congr (hfix 1)).trans (image_id' avoid)] at this

/-- **A chain of moves from a system runs through systems.** -/
theorem exists_systemsJoined (hγ : IsSystem {w} γ) (h : AreEquivalentFamilies w γ γ') :
    ∃ δ : Fin n → Circle → X, range (range ∘ δ) = range (range ∘ γ') ∧ IsSystem {w} δ ∧
      SystemsJoined {w} γ δ := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have iso : ∀ {δ ε ε' : Fin n → Circle → X}, IsSystem {w} δ → SystemsJoined {w} γ δ →
      range (range ∘ δ) = range (range ∘ ε) → IsSmoothCircleIsotopy {w} ε ε' →
      ∃ δ' : Fin n → Circle → X, range (range ∘ δ') = range (range ∘ ε') ∧ IsSystem {w} δ' ∧
        SystemsJoined {w} γ δ' := fun {δ ε ε'} hδ hj he ⟨F, hF, h0, h1, ht⟩ => by
    have h' : IsSmoothCircleIsotopy {w} δ ε' := ⟨F, hF, h0.trans he.symm, h1, ht⟩
    obtain ⟨δ', he', hδ'⟩ := exists_isSystem_of_isotopy isClosed_singleton hδ h'
    exact ⟨δ', he', hδ', hj.tail ⟨hδ, hδ', .inl ⟨F, hF, h0.trans he.symm, h1.trans he'.symm, ht⟩⟩⟩
  induction h with
  | refl => exact ⟨γ, rfl, hγ, .refl _ _⟩
  | @tail ε ε' _ hm ih =>
    obtain ⟨δ, he, hδ, hj⟩ := ih
    rcases hm with hm | ⟨ζ, hs, hm⟩
    · exact iso hδ hj he hm
    · have hinj : Injective (range ∘ δ) := fun l l' hll => by
        by_contra hne
        have : Disjoint (range (δ l)) (range (δ l')) := hδ.disjoint hne
        rw [show range (δ l) = range (δ l') from hll, disjoint_self, bot_eq_empty] at this
        exact (range_nonempty (δ l')).ne_empty this
      choose f hf using fun l => he.subset (mem_range_self l)
      have hbij : Bijective f := Finite.injective_iff_bijective.1 fun l l' hll =>
        hinj (((hf l).symm.trans (congrArg (range ∘ ε) hll)).trans (hf l'))
      have hs' : IsSmoothHandleslide {w} δ ζ := FloerTheory.BorderedMoves.isSmoothHandleslide_reindex'
        hs (Equiv.ofBijective f hbij) (Equiv.refl _) (fun l => (hf l).symm) fun _ => rfl
      obtain ⟨η, heη, hη, hsη⟩ := exists_isSystem_of_handleslide hδ hs'
      exact iso hη (hj.tail ⟨hδ, hη, .inr hsη⟩) heη hm

end FurtherTheory.FloerNaturality

end
