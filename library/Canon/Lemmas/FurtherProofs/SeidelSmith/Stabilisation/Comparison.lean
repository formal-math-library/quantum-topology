import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherProofs.SeidelSmith.SmoothFibre
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.PotentialPullback

/-!
# Symplectic Khovanov cohomology by pairs that are exact for a potential

The comparison of the cohomology of data for a braid with that of a pair over other points remains
true for submanifolds that are exact for a potential, with structures tamed by its Kähler form.

## Main results

* `SeidelSmith.exists_isRegularPair_of_linkedAlong`: pairs that are exact for a potential come from
  flat ones.
* `SeidelSmith.nonempty_cohomology_equiv_of_linkedAlong`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport HeegaardFloer
open HeegaardFloer.NearlySymmetricTransport (transport intertwines_transport)
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

/-- A map that flattens a potential and is the identity far out carries structures tamed by the
potential back to tamed ones. -/
theorem IsTamedFor.exists_isTamedStructure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d D : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι : X → E}
    (hι : IsKahlerEmbedding (d := d) ι) (hY : HigherBord.IsSubmanifold D (range ι)) {Ψ κ : E → ℝ}
    (hΨ : ContDiff ℝ ∞ Ψ) (hκ : ContDiff ℝ ∞ κ) {g g' : E → E} (hg : ContDiff ℝ ∞ g)
    (hg' : ContDiff ℝ ∞ g') (h : LeftInverse g' g) (h' : LeftInverse g g')
    (hm : MapsTo g (range ι) (range ι)) (hm' : MapsTo g' (range ι) (range ι)) {R : ℝ}
    (hR : ∀ y, R ≤ ‖y‖ → g y = y)
    (he : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y,
      potentialForm Ψ (g y) (fderiv ℝ g y v) = liouvilleForm y v + fderiv ℝ κ y v) {C : Set X}
    (hC : IsCompact C) {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedFor ι Ψ C J) :
    ∃ (e : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X) (J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
      (C₁ : Set X), (∀ p, ι (e p) = g (ι p)) ∧ IsCompact C₁ ∧ IsTamedStructure ι C₁ J₁ ∧
        IntertwinesOn e univ J₁ J := by
  obtain ⟨e, hge⟩ := exists_diffeomorph_restriction hι hι hg hg' hm hm' h h'
  have hJ₁ : ModuliTransport.Intertwines e (transport e.symm J) J :=
    (intertwines_transport e.symm J).symm
  have hD : ∀ (p : X) (v : Fin d → ℂ), differentialAt ι (e p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e p v) =
        fderiv ℝ g (ι p) (differentialAt ι p v) := by
    intro p v
    have h1 : (fun p => ι (e p)) = fun p => g (ι p) := funext hge
    have h2 := mfderiv_comp p ((hι.1.contMDiff (e p)).mdifferentiableAt (by simp))
      (e.mdifferentiable (by simp) p)
    rw [← differentialAt_comp hι hg, ← h1]
    exact (ContinuousLinearMap.ext_iff.1 h2 v).symm
  refine ⟨e, transport e.symm J, e ⁻¹' C ∪ ι ⁻¹' Metric.closedBall 0 R, hge, ?_, ⟨?_, ?_, ?_⟩,
    fun s _ p _ v => (hJ₁ s p v).symm⟩
  · have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
    exact (e.toHomeomorph.isCompact_preimage.2 hC).union
      ((⟨hι.1.isEmbedding, hι.2.1⟩ : Topology.IsClosedEmbedding ι).isCompact_preimage
        (isCompact_closedBall 0 R))
  · exact ModuliTransport.isAlmostComplexPath_of_intertwines (intertwines_transport e.symm J)
      hJ.isAlmostComplexPath
  · intro s hs p v hv
    have h1 := hJ.pos s hs (e p) _ fun h => hv (ModuliTransport.mfderiv_injective e p
      (h.trans (map_zero _).symm))
    refine h1.trans_eq ((congrArg₂ (kahlerFormOf Ψ (ι (e p))) (hD p v) ((congrArg
      (differentialAt ι (e p)) (hJ₁ s p v).symm).trans (hD p _))).trans ?_)
    rw [hge]
    exact kahlerFormOf_eq_of_exact hY hΨ hg hκ he (mem_range_self p)
      (differentialAt_mem_tangent_range hι p v) (differentialAt_mem_tangent_range hι p _)
  · intro s hs p hp
    rw [mem_union, not_or] at hp
    have hRp : R < ‖ι p‖ := by simpa using hp.2
    have h1 : g =ᶠ[nhds (ι p)] id :=
      (continuous_norm.continuousAt.eventually_const_lt hRp).mono fun y hy => hR y hy.le
    have h2 : ∀ v, fderiv ℝ g (ι p) v = v := fun v => by rw [h1.fderiv_eq, fderiv_id]; rfl
    ext1 v
    refine hι.1.isImmersion.injective_mfderiv (by simp) p ?_
    have h3 := congrArg (differentialAt ι (e p)) (hJ₁ s p v)
    rw [hJ.eq_complexStructure s hs (e p) hp.1] at h3
    exact ((h2 _).symm.trans (hD p _).symm).trans (h3.trans ((hι.2.2 (e p) _).trans
      ((congrArg (Complex.I • ·) ((hD p v).trans (h2 _))).trans (hι.2.2 p v).symm)))

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}

/-- Submanifolds linked to one are contained in the fibre. -/
theorem LinkedAlong.subset_fibre {p : Path x y} {K K' : Set (Slice m)} {a a' : Slice m → ℝ}
    (h : LinkedAlong p K a K' a') {ν : Fin (2 * m) → ℂ} (hν : IsConfigurationOf ν y) :
    K' ⊆ fibre m ν := by
  obtain ⟨c, q, Φ, f, θ, -, hq, -, -, hf, -, rfl, -⟩ := h
  have hy : IsConfigurationOf (c 1) y := by simpa using hq 1
  rw [fibre_eq_of_range_eq hy.1 hν.1 (range_eq_of_isConfigurationOf hν hy)]
  exact (hf.mapsTo 1 (right_mem_Icc.2 zero_le_one)).image_subset

/-- **Pairs that are exact for a potential come from flat ones**, by a diffeomorphism `e` of the
fibre that is connected to the identity. -/
theorem exists_isRegularPair_of_linkedAlong (hm : 1 ≤ m) {p₀ p₁ : Path x y}
    {L₀ L₁ K₀ K₁ : Set (Slice m)} {c₀ c₁ b₀ b₁ : Slice m → ℝ} (h₀ : LinkedAlong p₀ L₀ c₀ K₀ b₀)
    (h₁ : LinkedAlong p₁ L₁ c₁ K₁ b₁)
    (hL₀ : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y,
      liouvilleForm y v = fderiv ℝ k y v)
    (hL₁ : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y,
      liouvilleForm y v = fderiv ℝ k y v) {ν : Fin (2 * m) → ℂ} (hν : IsConfigurationOf ν y)
    {Ψ : Slice m → ℝ}
    (hΨ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) univ 1 fun _ => Ψ)
    (hK₀ : IsExactFor Ψ K₀) (hK₁ : IsExactFor Ψ K₁) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin (2 * m) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ X] {ι : X → Slice m}
    (hι : IsKahlerEmbedding (d := 2 * m) ι) (hr : range ι = fibre m ν) {C : Set X}
    (hC : IsCompact C) {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) X} (hJ : IsTamedFor ι Ψ C J)
    (hreg : IsRegularFor J (ι ⁻¹' K₀) (ι ⁻¹' K₁)) {deg : X → ℤ}
    (hdeg : ∀ q, ι q ∈ K₀ ∩ K₁ → HasAngleDegree (fibre m ν) (ι q) (tangent K₀ (ι q)) (b₀ (ι q))
      (tangent K₁ (ι q)) (b₁ (ι q)) (deg q)) :
    ∃ (g : ℝ → Slice m → Slice m) (e : X ≃ₘ^∞⟮𝓘(ℝ, Fin (2 * m) → ℂ), 𝓘(ℝ, Fin (2 * m) → ℂ)⟯ X)
      (K₀' K₁' : Set (Slice m)) (a₀ a₁ : Slice m → ℝ)
      (J' : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) X), ContDiff ℝ ∞ (uncurry g) ∧
      EqOn (g 0) id (fibre m ν) ∧ (∀ r ∈ Icc (0 : ℝ) 1, MapsTo (g r) (fibre m ν) (fibre m ν)) ∧
      (∀ x, ι (e x) = g 1 (ι x)) ∧ JoinedAlong p₀ L₀ c₀ K₀' a₀ ∧ JoinedAlong p₁ L₁ c₁ K₁' a₁ ∧
      IsRegularPair (fibre m ν) K₀' a₀ K₁' a₁ ι J' (deg ∘ e) ∧ IntertwinesOn e univ J' J ∧
      e '' (ι ⁻¹' K₀') = ι ⁻¹' K₀ ∧ e '' (ι ⁻¹' K₁') = ι ⁻¹' K₁ := by
  obtain ⟨g, g', R, κ, a₀, a₁, hg, hg0, hm₀, hg', hκ, hgg', hR, hm₁, he, hj₀, hj₁, hd⟩ :=
    exists_flattening hm h₀ h₁ hL₀ hL₁ hν hΨ hK₀ hK₁
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hY : HigherBord.IsSubmanifold (4 * m) (fibre m ν) := by
    rw [← fibre_centred hm]
    exact isSubmanifold_fibre hm (sum_centred hm ν) fun i j h => hν.1 (by simpa [centred] using h)
  obtain ⟨e, J₁, C₁, hge, hC₁, hJ₁, hJJ₁⟩ := hJ.exists_isTamedStructure (g := g 1) hι (hr ▸ hY)
    (hΨ.contDiff.comp (contDiff_prodMk_right (0 : ℝ))) hκ (hg.comp (contDiff_prodMk_right 1)) hg'
    (fun y => (hgg' y).1) (fun y => (hgg' y).2) (hr ▸ hm₀ 1 h1) (hr ▸ hm₁) hR (hr ▸ he) hC
  have hi : ∀ (K : Set (Slice m)) (x : X), ι x ∈ g' '' K ↔ ι (e x) ∈ K := fun K x => by
    rw [hge]
    exact ⟨fun ⟨y, hy, h⟩ => h ▸ (hgg' y).2.symm ▸ hy, fun h => ⟨_, h, (hgg' _).1⟩⟩
  have him : ∀ K : Set (Slice m), e '' (ι ⁻¹' (g' '' K)) = ι ⁻¹' K := fun K => by
    rw [← e.surjective.image_preimage (ι ⁻¹' K)]
    exact congrArg (e '' ·) (ext (hi K))
  have hM : ∀ x, ι x ∈ g' '' K₀ ∩ g' '' K₁ → HasMaslovDegree (fibre m ν) (ι x)
      (tangent (g' '' K₀) (ι x)) (a₀ (ι x)) (tangent (g' '' K₁) (ι x)) (a₁ (ι x)) (deg (e x)) := by
    intro x hx
    have hx' : ι (e x) ∈ K₀ ∩ K₁ := ⟨(hi K₀ x).1 hx.1, (hi K₁ x).1 hx.2⟩
    have h := hd _ hx' _ (hdeg _ hx')
    rwa [hge, (hgg' _).1] at h
  refine ⟨g, e, g' '' K₀, g' '' K₁, a₀, a₁, J₁, hg, hg0, hm₀, hge, hj₀, hj₁,
    ⟨hι, hr, ⟨C₁, hC₁, hJ₁⟩, fun y hy => ?_, isRegularFor_of_image e isOpen_univ hJJ₁
      hJ₁.isAlmostComplexPath hJ.isAlmostComplexPath (fun _ _ _ _ _ _ _ _ => trivial)
      (by rwa [him, him]), fun x h h' => hM x ⟨h, h'⟩⟩, hJJ₁, him K₀, him K₁⟩
  obtain ⟨q, hq, rfl⟩ := hy.1
  obtain ⟨x, hx⟩ : g' q ∈ range ι := hr.symm ▸ hm₁ (h₀.subset_fibre hν hq)
  rw [← hx] at hy ⊢
  obtain ⟨d, e, α, he, h⟩ := hM x hy
  exact HasAngleDegree.inf_eq_bot ⟨d, e, α, he.linearIndependent, h⟩

/-- **The comparison**: cohomology of data computed by a pair to which their Lagrangian submanifold
is linked in two ways. -/
theorem nonempty_cohomology_equiv_of_linkedAlong (hm : 1 ≤ m) {β : BraidGroup m}
    (D : InvariantData m β) {p : Path x x} (hp : HasTrace D.loop p) {p₀ p₁ : Path x y}
    (H : (p.trans p₀).Homotopic p₁) {K₀ K₁ : Set (Slice m)} {b₀ b₁ : Slice m → ℝ}
    (h₀ : LinkedAlong p₀ D.lagrangian D.grading K₀ b₀)
    (h₁ : LinkedAlong p₁ D.lagrangian D.grading K₁ b₁) {ν : Fin (2 * m) → ℂ}
    (hν : IsConfigurationOf ν y) {Ψ : Slice m → ℝ}
    (hΨ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) univ 1 fun _ => Ψ)
    (hK₀ : IsExactFor Ψ K₀) (hK₁ : IsExactFor Ψ K₁) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Fin (2 * m) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ X] {ι : X → Slice m}
    (hι : IsKahlerEmbedding (d := 2 * m) ι) (hr : range ι = fibre m ν) {C : Set X}
    (hC : IsCompact C) {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) X} (hJ : IsTamedFor ι Ψ C J)
    (hreg : IsRegularFor J (ι ⁻¹' K₀) (ι ⁻¹' K₁)) {deg : X → ℤ}
    (hdeg : ∀ q, ι q ∈ K₀ ∩ K₁ → HasAngleDegree (fibre m ν) (ι q) (tangent K₀ (ι q)) (b₀ (ι q))
      (tangent K₁ (ι q)) (b₁ (ι q)) (deg q)) (k : ℤ) :
    Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2]
      DiscCohomology J (ι ⁻¹' K₀) (ι ⁻¹' K₁) deg k) := by
  obtain ⟨-, -, -, -, -, f, hf, hfL⟩ :=
    isCompactExactLagrangian_of_isNested hm D.isNestedMatchingLagrangian
  have hL : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ D.lagrangian, ∀ v ∈ tangent D.lagrangian y,
      liouvilleForm y v = fderiv ℝ k y v := ⟨f, hf, fun y hy v hv => (hfL y hy v hv).symm⟩
  obtain ⟨-, e, K₀', K₁', a₀, a₁, J', -, -, -, -, hj₀, hj₁, h, hJJ', e₀, e₁⟩ :=
    exists_isRegularPair_of_linkedAlong hm h₀ h₁ hL hL hν hΨ hK₀ hK₁ hι hr hC hJ hreg hdeg
  obtain ⟨C', hC', hJ'⟩ := h.isTamedStructure
  have h2 := nonempty_discCohomology_equiv_image e isOpen_univ hJJ' hJ'.isAlmostComplexPath
    hJ.isAlmostComplexPath (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ z => by simp)
    (Tα := ι ⁻¹' K₀') (Tβ := ι ⁻¹' K₁') (deg' := deg) (fun _ _ => rfl) k
  rw [e₀, e₁] at h2
  exact (nonempty_cohomology_equiv_of_joinedAlong hm D hp H hj₀ hj₁ h.inf_eq_bot hν hι hr hC' hJ'
    h.isRegularFor (fun q hq => h.hasMaslovDegree q hq.1 hq.2) k).map2 LinearEquiv.trans h2

end SeidelSmith
