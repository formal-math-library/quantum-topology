import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleGeneratorTriangles

/-!
# The match of a core with its copy

For small `ε` the copy of a core meets a lower circle once in the window of each crossing of that
circle with the core, and nowhere else.  So the crossings of the two are matched, and two matched
crossings are joined through the point of the top in the tunnel by a local triangle.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.exists_coreMatch`: the match and
  its triangles. -/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold

open Manifold3 FloerAnalysis.Isotopy

open scoped Manifold Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.TriangleFrame

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {t : ℕ} (F : TriangleFrame S t) {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}

/-- **The crossings with a core and with its copy match.**  For small `ε` one map carries, for
every lower circle and every core, their crossings onto those with the copy of the core, and each
crossing is joined with its image by a local triangle through the point of the top. -/
theorem exists_coreMatch (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ _h : F.IsSmall Q K circ lo hi ch q hε hε', ∃ Mu : S → S,
        ∀ (k : Fin (t + 1)) (i : Fin t),
          BijOn Mu (range (F.lower k) ∩ range (F.meridianSystem i.castSucc))
              (range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc)) ∧
            ∀ p ∈ range (F.lower k) ∩ range (F.meridianSystem i.castSucc),
              F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc p
                (F.band i (0, 0)) (Mu p) := by
  classical
  set Z := circleSet F.lower ∩ circleSet F.coarseSystem with hZ
  -- a point of a lower circle on a core is a crossing of the coarse picture
  have hmemZ : ∀ {p : S} {k : Fin (t + 1)} {j : Fin (t + 1)}, p ∈ range (F.lower k) →
      p ∈ range (F.meridianSystem j) → p ∈ Z := fun hk hj =>
    ⟨mem_iUnion.2 ⟨_, hk⟩, by rw [circleSet_coarseSystem]; exact Or.inl (mem_iUnion.2 ⟨_, hj⟩)⟩
  -- next to each crossing
  have hlocal : ∀ w : S × Fin (t + 1) × Fin t, ∃ N ∈ 𝓝 w.1, ∃ ε₀ > 0,
      ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ → w.1 ∈ range (F.lower w.2.1) →
        w.1 ∈ range (F.meridianSystem w.2.2.castSucc) → ∀ v ∈ N, v ∈ range (F.lower w.2.1) →
          v ∈ range (F.middleSystem hε hε' w.2.2.castSucc) →
            F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε w.2.1 w.2.2.castSucc w.1
              (F.band w.2.2 (0, 0)) v := by
    rintro ⟨p, k, i⟩
    dsimp only
    by_cases hp : p ∈ range (F.lower k) ∧ p ∈ range (F.meridianSystem i.castSucc)
    · obtain ⟨N, hN, ε₀, hε₀, hT⟩ := F.exists_bandTriangles i hp.1 hp.2
      exact ⟨N, hN, ε₀, hε₀, fun ε hε hε' hlt _ _ => (hT ε hε hε' hlt).1⟩
    · exact ⟨univ, univ_mem, 1, one_pos, fun _ _ _ _ h h' => absurd ⟨h, h'⟩ hp⟩
  choose N hN εN hεN hT using hlocal
  set M : S → Set S := fun p => ⋂ w : Fin (t + 1) × Fin t, N (p, w)
  have hM : ∀ p ∈ Z, M p ∈ 𝓝 p := fun p _ => iInter_mem.2 fun w => hN (p, w)
  obtain ⟨εw, hεw, hwin⟩ := exists_window_mem_nhds hfar hM
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Z, ∀ w : Fin (t + 1) × Fin t, ε < εN (p, w) :=
    (F.finite_lower_coarse.eventually_all).2 fun p _ => eventually_all.2 fun w =>
      gt_mem_nhds (hεN (p, w))
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min εw ρ, lt_min hεw hρ, fun ε hε hε' hlt h => ?_⟩
  obtain ⟨hlw, hlρ⟩ := lt_min_iff.1 hlt
  have hεN' := hsmall (show dist ε 0 < ρ by simpa [abs_of_pos hε] using hlρ)
  -- the crossing with the copy in each window
  have honce : ∀ p : S, ∃ θ : ℝ, p ∈ Z → θ ∈ Ioo (lo p) (hi p) ∧
      F.lower (circ p) (Circle.exp θ) ∈ circleSet (F.middleSystem hε hε') ∧
        ∀ θ' ∈ Icc (lo p) (hi p),
          F.lower (circ p) (Circle.exp θ') ∈ circleSet (F.middleSystem hε hε') → θ' = θ := fun p =>
    if hp : p ∈ Z then
      (h.isThin.middle_once p hp).imp fun θ hθ _ => ⟨hθ.1, hθ.2.1, hθ.2.2.1⟩
    else ⟨0, fun h' => absurd h' hp⟩
  choose Θ hΘ using honce
  refine ⟨fun p => F.lower (circ p) (Circle.exp (Θ p)), fun k i => ?_⟩
  have hcirc : ∀ {p : S}, p ∈ Z → p ∈ range (F.lower k) → circ p = k := fun {p} hp hk => by
    obtain ⟨-, θ, -, hθ⟩ := hfar.window p hp
    obtain ⟨u, rfl⟩ := hk
    exact F.eq_of_lower_eq hθ
  have hmid : ∀ {p : S}, p ∈ range (F.lower k) ∩ range (F.meridianSystem i.castSucc) →
      F.lower (circ p) (Circle.exp (Θ p)) ∈
        range (F.lower k) ∩ range (F.middleSystem hε hε' i.castSucc) := fun {p} hp => by
    have hpZ := hmemZ hp.1 hp.2
    obtain ⟨hθ, hmem, -⟩ := hΘ p hpZ
    refine ⟨hcirc hpZ hp.1 ▸ mem_range_self _, ?_⟩
    exact (h.same_index p hpZ _ (Ioo_subset_Icc_self hθ) _ (Or.inl hp.2)).1 hmem
  refine ⟨⟨fun p hp => hmid hp, fun p hp p' hp' he => ?_, fun v hv => ?_⟩, fun p hp => ?_⟩
  · -- the windows are disjoint
    have hpZ := hmemZ hp.1 hp.2
    have hpZ' := hmemZ hp'.1 hp'.2
    have hc : circ p = circ p' := (hcirc hpZ hp.1).trans (hcirc hpZ' hp'.1).symm
    simp only [← hc] at he
    exact hfar.separated p hpZ p' hpZ' hc _ (Ioo_subset_Icc_self (hΘ p hpZ).1) _
      (Ioo_subset_Icc_self (hΘ p' hpZ').1) (F.exp_eq_of_lower_eq he)
  · -- every crossing with the copy lies in the window of a crossing with the core
    obtain ⟨⟨u, rfl⟩, hvm⟩ := hv
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨p, hp, rfl, θ, hθ, hθs⟩ := h.isThin.outside k s (Or.inl (mem_iUnion.2 ⟨_, hvm⟩))
    rw [← hθs] at hvm ⊢
    obtain ⟨-, θ₀, -, hθ₀⟩ := hfar.window p hp
    have hcore : F.coreLongitude i.castSucc = F.meridianSystem i.castSucc := by
      simp [coreLongitude, meridianSystem]
    obtain ⟨j, hj⟩ : ∃ j, p ∈ range (F.meridianSystem j) ∪ range (F.coreLongitude j) := by
      have h2 := hp.2
      rw [circleSet_coarseSystem] at h2
      exact h2.elim (fun h' => (mem_iUnion.1 h').imp fun _ => Or.inl)
        fun h' => (mem_iUnion.1 h').imp fun _ => Or.inr
    have hidx := (h.same_index p hp θ (Ioo_subset_Icc_self hθ) j hj).1 (mem_iUnion.2 ⟨_, hvm⟩)
    obtain rfl : j = i.castSucc := by
      by_contra hne
      exact disjoint_left.1 (F.disjoint_middleSystem hε
        (h.lt_half.trans (by norm_num : (1 / 2 : ℝ) < 1)) h.le_radius hne) hidx hvm
    refine ⟨p, ⟨⟨_, hθ₀⟩, hj.elim id fun h' => hcore ▸ h'⟩, ?_⟩
    simp only
    rw [(hΘ p hp).2.2 θ (Ioo_subset_Icc_self hθ) (mem_iUnion.2 ⟨_, hvm⟩)]
  · have hpZ := hmemZ hp.1 hp.2
    obtain ⟨hθ, hmem, -⟩ := hΘ p hpZ
    exact hT (p, k, i) ε hε hε' (hεN' p hpZ (k, i)) hp.1 hp.2 _
      (mem_iInter.1 (hwin ε hε hε' hlw p hpZ _ (Ioo_subset_Icc_self hθ) (Or.inl hmem)) (k, i))
      (hmid hp).1 (hmid hp).2

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

end
