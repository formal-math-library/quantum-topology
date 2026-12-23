/-
Isotopic tubes in a glued manifold read diagrams related by moves.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Bend
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Main

/-!
# Isotopic tubes read related diagrams

An isotopy of tubes is made of isotopies off the new cores and a small circle through the point
over infinity, and of crossings over these circles.  The first keep the diagram read up to
isotopy, a crossing over a new core is a slide over a dotted circle and one over the small circle
is again an isotopy.

## Main results

* `HandleCalculus.exists_fixed_circles`, `HandleCalculus.areReadRelated_of_isotopy`
-/

noncomputable section

open Set Filter Function Real Metric
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier} {m : ℕ} {T T' : Fin m → ℝ × ℂ → Y.carrier}

/-- The core points of finitely many tubes form a compact set. -/
theorem isCompact_coreSet {T : Fin m → ℝ × ℂ → Y.carrier} (hT : IsCores T) :
    IsCompact (⋃ i, range fun t : ℝ => T i (t, 0)) := isCompact_iUnion fun i => by
  rw [← (Periodic.image_Icc (f := fun t : ℝ => T i (t, 0)) (fun t => hT.periodic i t 0)
    two_pi_pos 0)]
  exact isCompact_Icc.image
    ((hT.contMDiff i).continuous.comp (continuous_id.prodMk continuous_const))

/-- **The fixed circles**: thin tubes about the new cores and a small circle through the point
over infinity, off a given closed set. -/
theorem exists_fixed_circles (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {A : Set Y.carrier} (hA : IsClosed A) (hP : ψ SphereThree.northPole ∉ A) :
    ∃ (r : ℝ) (γ : ℝ × ℂ → Y.carrier), 0 < r ∧ IsTubes (Fin.snoc (solidTube r σ) γ) ∧
      γ (0, 0) = ψ SphereThree.northPole ∧ (∀ p b t, γ p ≠ σ b (t, 0)) ∧ ∀ p, γ p ∉ A := by
  set C : Set Y.carrier := ⋃ a, range fun t : ℝ => σ a (t, 0)
  have hC : IsCompact C := isCompact_iUnion fun a => by
    rw [← (Periodic.image_Icc (f := fun t : ℝ => σ a (t, 0)) (fun t => g.solid_periodic a t 0)
      one_pos 0)]
    exact isCompact_Icc.image_of_continuousOn fun t _ =>
      (((g.solid_localDiffeomorph a (t, 0)).contMDiffAt.continuousAt).comp
        (f := fun t : ℝ => (t, (0 : ℂ))) (continuous_id.prodMk continuous_const).continuousAt)
        |>.continuousWithinAt
  have hPC : ψ SphereThree.northPole ∉ C := fun h => by
    obtain ⟨a, t, e⟩ := mem_iUnion.1 h
    refine g.core_notMem a t ⟨SphereThree.northPole, fun hm => ?_, e.symm⟩
    obtain ⟨x, -, hx⟩ := hm
    have : SphereThree.northPole ∈ range toSphereThree := ⟨x, hx⟩
    rw [Canon.range_toSphereThree] at this
    exact this rfl
  obtain ⟨K, B, hK, hK0, hB, hKB, hBA⟩ := exists_small_circle (ψ SphereThree.northPole)
    (hA.union hC.isClosed) (fun h => h.elim hP hPC)
  have hcont : ∀ a, Continuous (σ a) := fun a => continuous_iff_continuousAt.2 fun p =>
    (g.solid_localDiffeomorph a p).contMDiffAt.continuousAt
  have hCB : ∀ a t, σ a (t, 0) ∉ B := fun a t h =>
    disjoint_left.1 hBA h (Or.inr (mem_iUnion.2 ⟨a, t, rfl⟩))
  have hrad : ∀ a, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t w, ‖w‖ < δ → σ a (t, w) ∉ B := fun a => by
    obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℂ)))
      (n := σ a ⁻¹' Bᶜ) (hB.isClosed.isOpen_compl.preimage (hcont a))
      (by rintro ⟨t, w⟩ ⟨-, rfl : w = 0⟩; exact hCB a t)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (hV0 rfl))
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' t w hw
    have hper : Periodic (fun t => σ a (t, w)) 1 := fun t => g.solid_periodic a t w
    rw [show σ a (t, w) = σ a (Int.fract t, w) from
      ((congrArg (fun s => σ a (s, w)) (show Int.fract t = t - ⌊t⌋ * 1 by
        rw [mul_one, Int.fract])).trans (hper.sub_int_mul_eq ⌊t⌋)).symm]
    exact hUV (mk_mem_prod (hU ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
      (hδV (mem_ball_zero_iff.2 (hw.trans hδ'.2))))
  obtain ⟨δ, hδ, hδ0⟩ := ((eventually_all.2 hrad).and eventually_mem_nhdsWithin).exists
  have hr : 0 < δ / 2 := half_pos hδ0
  have hs := isTubes_solidTube g hr
  have hsep : ∀ a p q, solidTube (δ / 2) σ a p ≠ K q := fun a p q e => by
    refine hδ a _ _ ?_ ((solidTube_apply (δ / 2) a p.1 p.2).symm.trans e ▸ hKB ⟨q, rfl⟩)
    exact (norm_squeezeMix_zero_lt hr _).trans_eq (by ring)
  refine ⟨δ / 2, K, hr, ⟨fun i => ?_, fun i t w => ?_, fun i p => ?_, fun i j s t w w' e => ?_⟩, hK0,
    fun p b t e => hCB b t (e ▸ hKB ⟨p, rfl⟩),
    fun p h => disjoint_left.1 hBA (hKB ⟨p, rfl⟩) (Or.inl h)⟩
  · induction i using Fin.lastCases with
    | last => simpa using hK.contMDiff 0
    | cast a => simpa using hs.contMDiff a
  · induction i using Fin.lastCases with
    | last => simpa using hK.periodic 0 t w
    | cast a => simpa using hs.periodic a t w
  · induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hK.mfderiv_bijective 0 p
    | cast a => rw [Fin.snoc_castSucc]; exact hs.mfderiv_bijective a p
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last] at e
        exact ⟨rfl, (hK.injective 0 0 s t w w' e).2⟩
      | cast b =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd e.symm (hsep b _ _)
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at e
        exact absurd e (hsep a _ _)
      | cast b =>
        simp only [Fin.snoc_castSucc] at e
        obtain ⟨rfl, h⟩ := hs.injective a b s t w w' e
        exact ⟨rfl, h⟩

/-- Tubes off the fixed circles are readable. -/
theorem isReadable_of_isOff (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) {r : ℝ}
    {γ : ℝ × ℂ → Y.carrier} (hP : γ (0, 0) = ψ SphereThree.northPole) (hT : IsTubes T)
    (hoff : IsOff (Fin.snoc (solidTube r σ) γ) T) : IsReadable F ψ T := by
  refine ⟨hT.isCores, fun i s => mem_exteriorImage_of g (fun e => ?_) fun a t e => ?_⟩
  · refine hoff i (Fin.last _) (s, 0) 0 ?_
    rw [Fin.snoc_last, hP]
    exact e
  · refine hoff i a.castSucc (s, 0) (2 * π * t) ?_
    rw [Fin.snoc_castSucc, solidTube_apply, mul_div_cancel_left₀ _ two_pi_pos.ne', e]
    simp [squeezeMix]

/-- One step between tubes off the fixed circles keeps the diagram read up to moves. -/
theorem areReadRelated_of_isOffStep (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) {r : ℝ} (hr : 0 < r)
    {γ : ℝ × ℂ → Y.carrier} (hγ : IsTubes (Fin.snoc (solidTube r σ) γ))
    (hP : γ (0, 0) = ψ SphereThree.northPole) (hσ : ∀ p b t, γ p ≠ σ b (t, 0))
    (h : IsOffStep (Fin.snoc (solidTube r σ) γ) T T') : AreReadRelated g T T' := by
  obtain ⟨hT, hT', -, -, ⟨H, hH, hHt, hHoff, rfl, rfl⟩ | hcr⟩ := h
  · exact areReadRelated_of_family g hH fun u => isReadable_of_isOff g hP (hHt u) (hHoff u)
  obtain ⟨i, a, θ₀, ε, c, j₀, hε, hε1, hc, hj₀, hkeep, hdis, hin, hline, hfar⟩ := hcr
  induction a using Fin.lastCases with
  | last =>
    exact areReadRelated_of_poleCrossing g hγ (a := Fin.last _) (by simpa using hP)
      (by simpa using hσ) hT hT' hε hε1 hc hj₀ hkeep hdis hin hline hfar
  | cast b =>
    simp only [Fin.snoc_castSucc] at hdis hin hline
    exact areReadRelated_of_crossing g hτ hr hε hε1 hc hj₀ hkeep hdis hin hline hfar

/-- **Isotopic tubes read diagrams related by moves.** -/
theorem areReadRelated_of_isotopy (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) {H : ℝ → Fin m → ℝ × ℂ → Y.carrier}
    (hH : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hHt : ∀ u, IsTubes (H u)) : AreReadRelated g (H 0) (H 1) := fun h0 h1 => by
  set A : Set Y.carrier :=
    (⋃ i, range fun t : ℝ => H 0 i (t, 0)) ∪ ⋃ i, range fun t : ℝ => H 1 i (t, 0)
  have hPA : ψ SphereThree.northPole ∉ A := by
    refine fun h => northPole_notMem_exteriorImage g ?_
    rcases h with h | h <;> obtain ⟨i, t, e⟩ := mem_iUnion.1 h <;> rw [← e]
    exacts [h0.mem i t, h1.mem i t]
  obtain ⟨r, γ, hr, hγ, hγ0, hγσ, hγA⟩ := exists_fixed_circles g
    ((isCompact_coreSet (hHt 0).isCores).union (isCompact_coreSet (hHt 1).isCores)).isClosed hPA
  set τ' : Fin (F.numComponents + 1) → ℝ × ℂ → Y.carrier := Fin.snoc (solidTube r σ) γ
  have hoff : ∀ u ∈ ({0, 1} : Set ℝ), ∀ i a s t, H u i (s, 0) ≠ τ' a (t, 0) := by
    intro u hu i a s t e
    have hread : IsReadable F ψ (H u) := by rcases hu with rfl | rfl; exacts [h0, h1]
    induction a using Fin.lastCases with
    | last =>
      refine hγA (t, 0) ?_
      rw [show γ (t, 0) = H u i (s, 0) by rw [e]; simp [τ']]
      rcases hu with rfl | rfl
      exacts [Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩), Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)]
    | cast b =>
      refine core_notMem_exteriorImage g b (t / (2 * π)) ?_
      rw [show σ b (t / (2 * π), 0) = H u i (s, 0) by
        rw [e]; simp [τ', solidTube_apply, squeezeMix]]
      exact hread.mem i s
  obtain ⟨U, -, hSU, δ, hδ, hδoff⟩ := exists_radius_off (τ := τ')
    (fun a => (hγ.contMDiff a).continuous.comp (continuous_id.prodMk continuous_const))
    (fun a t => hγ.periodic a t 0) (fun i => (hH i).continuous)
    (fun u => (hHt u).periodic) ((finite_singleton (1 : ℝ)).insert 0).isCompact hoff
  set ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  set K : ℝ → Fin m → ℝ × ℂ → Y.carrier := fun u => shrink ρ (H u)
  have hK : ∀ u, IsTubes (K u) := fun u =>
    isTubes_squeezeMix (hHt u).contMDiff (hHt u).periodic (S := univ)
      (fun i s w _ => (hHt u).mfderiv_bijective i (s, w))
      (fun i j s t w _ w' _ => (hHt u).injective i j s t w w') le_rfl hρ.le (by linarith)
      fun _ => mem_univ _
  have hKoff : ∀ u ∈ ({0, 1} : Set ℝ), IsOff τ' (K u) := fun u hu i a p t =>
    hδoff u (hSU hu) i a p.1 t _ (mem_ball_zero_iff.2
      ((norm_squeezeMix_zero_lt hρ p.2).trans_eq (by ring)))
  have hKs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => K q.1 i q.2 := fun i => by
    simpa [K, shrink] using contMDiff_mix hH contDiff_id (contDiff_const (c := (0 : ℝ)))
      (contDiff_const (c := ρ)) i
  have hj := isJoinedOff_of_isotopy hγ hKs hK (hKoff 0 (Or.inl rfl)) (hKoff 1 (Or.inr rfl))
  -- joined tubes are equal, or both are off the circles and related
  let R : (Fin m → ℝ × ℂ → Y.carrier) → (Fin m → ℝ × ℂ → Y.carrier) → Prop := fun S S' =>
    S = S' ∨ (IsReadable F ψ S ∧ IsReadable F ψ S' ∧ AreReadRelated g S S')
  have hR : ∀ S S', Relation.EqvGen (IsOffStep τ') S S' → R S S' := by
    intro S S' h
    induction h with
    | rel S S' h =>
      exact Or.inr ⟨isReadable_of_isOff g hγ0 h.1 h.2.2.1, isReadable_of_isOff g hγ0 h.2.1 h.2.2.2.1,
        areReadRelated_of_isOffStep g hτ hr hγ hγ0 hγσ h⟩
    | refl S => exact Or.inl rfl
    | symm S S' _ ih =>
      rcases ih with rfl | ⟨a, b, c⟩
      exacts [Or.inl rfl, Or.inr ⟨b, a, c.symm⟩]
    | trans S S' S'' _ _ ih ih' =>
      rcases ih with rfl | ⟨a, b, c⟩
      · exact ih'
      rcases ih' with rfl | ⟨_, b', c'⟩
      exacts [Or.inr ⟨a, b, c⟩, Or.inr ⟨a, b', c.trans g b c'⟩]
  have hmid : AreReadRelated g (K 0) (K 1) := by
    rcases hR _ _ hj with h | h
    exacts [h ▸ AreReadRelated.refl g _, h.2.2]
  have hk0 := isReadable_of_isOff g hγ0 (hK 0) (hKoff 0 (Or.inl rfl))
  have hk1 := isReadable_of_isOff g hγ0 (hK 1) (hKoff 1 (Or.inr rfl))
  exact ((areReadRelated_shrink g (hHt 0) hρ).trans g hk0
    (hmid.trans g hk1 (areReadRelated_shrink g (hHt 1) hρ).symm)) h0 h1

end HandleCalculus

end
