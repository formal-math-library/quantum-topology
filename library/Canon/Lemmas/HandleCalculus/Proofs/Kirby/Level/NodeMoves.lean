/-
Slides of nodes read through a fixed surgery of their level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.ChartSlide
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Tubes

/-!
# Moves of nodes read through a fixed surgery

A slide of one tube of a node over another, read in a copy of the level with a fixed surgery
map, relates the diagrams by moves, with the components renumbered as the tubes.

## Main results

* `HandleCalculus.IsLevelCopy.exists_areReadRelated_of_isSlide`
* `HandleCalculus.areMoveRelated_readPair_renumber`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

variable {Y : ClosedOrientedManifold 3} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- The diagrams read off tubes and off the same tubes renumbered are related. -/
theorem areMoveRelated_readPair_renumber (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {m n : ℕ} {T' : Fin n → ℝ × ℂ → Y.carrier} (e : Fin m ≃ Fin n)
    (h : IsReadable F ψ fun i => T' (e i)) (h' : IsReadable F ψ T') :
    AreMoveRelated (readPair g h) (pairDots (isApart_readLink g h)) (readPair g h')
      (pairDots (isApart_readLink g h')) := by
  let E : Fin (F.numComponents + m) ≃ Fin (F.numComponents + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv)
  have hEl : ∀ b, E (Fin.castAdd m b) = Fin.castAdd n b := fun b => by simp [E]
  have hEr : ∀ l, E (Fin.natAdd F.numComponents l) = Fin.natAdd F.numComponents (e l) :=
    fun l => by simp [E]
  refine areMoveRelated_of_isIsotopicVia (e := E)
    (isIsotopicVia_of_curve_eq (U := readPair g h) (U' := readPair g h') E (fun l => ?_)
      fun l => ?_) fun l => ?_
  · change Fin (F.numComponents + m) at l
    induction l using Fin.addCases with
    | left b =>
      exact ((congrArg (readPair g h').curve (hEl b)).trans
        (SpatialFramedLink.join_curve_left (isApart_readLink g h') b)).trans
        (SpatialFramedLink.join_curve_left (isApart_readLink g h) b).symm
    | right l =>
      exact ((congrArg (readPair g h').curve (hEr l)).trans
        (SpatialFramedLink.join_curve_right (isApart_readLink g h') (e l))).trans
        (SpatialFramedLink.join_curve_right (isApart_readLink g h) l).symm
  · change Fin (F.numComponents + m) at l
    induction l using Fin.addCases with
    | left b =>
      exact ((congrArg (readPair g h').framing (hEl b)).trans
        (SpatialFramedLink.join_framing_left (isApart_readLink g h') b)).trans
        (SpatialFramedLink.join_framing_left (isApart_readLink g h) b).symm
    | right l =>
      exact ((congrArg (readPair g h').framing (hEr l)).trans
        (SpatialFramedLink.join_framing_right (isApart_readLink g h') (e l))).trans
        (SpatialFramedLink.join_framing_right (isApart_readLink g h) l).symm
  · change Fin (F.numComponents + n) at l
    obtain ⟨l, rfl⟩ := E.surjective l
    refine Iff.trans ?_
      (iff_of_eq (congrArg (· ∈ pairDots (isApart_readLink g h)) (E.symm_apply_apply l))).symm
    induction l using Fin.addCases with
    | left b =>
      exact Iff.trans (iff_of_eq (congrArg (· ∈ pairDots (isApart_readLink g h')) (hEl b)))
        (iff_of_true b.isLt b.isLt)
    | right l =>
      refine Iff.trans (iff_of_eq (congrArg (· ∈ pairDots (isApart_readLink g h')) (hEr l))) ?_
      exact iff_of_false (Nat.not_lt.2 (Nat.le_add_right _ _)) (Nat.not_lt.2 (Nat.le_add_right _ _))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N N' : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M}
  {j : Y.carrier → M} {T : Fin N.count → ℝ × ℂ → Y.carrier}
  {T' : Fin N'.count → ℝ × ℂ → Y.carrier}

/-- **A slide of a tube of a node over another** relates the diagrams read. -/
theorem IsLevelCopy.exists_areReadRelated_of_isSlide (hj : IsLevelCopy N o Y j) (hN : N.IsRegular)
    (hN' : N'.IsRegular) (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber) (hT : (fun i p => j (T i p)) = N.tube)
    (hT' : (fun i p => j (T' i p)) = N'.tube) (h : N.IsSlide N') :
    ∃ e : Fin N.count ≃ Fin N'.count, AreReadRelated g T fun i => T' (e i) := by
  obtain ⟨-, hlevel, e, i, i₂, Φ, hne, hΦ, hΦi, hΦd, hΦl, hdis, hkeep, htube, hin, hline, hfar⟩ := h
  obtain ⟨Ψ, hΨ, hΨi, hjΨ⟩ := exists_region_lift hN hj hΦ hΦi hΦd hΦl
  have hTe : ∀ l p, j (T l p) = N.tube l p := fun l p => congrFun (congrFun hT l) p
  have hTe' : ∀ l p, j (T' (e l) p) = N'.tube (e l) p := fun l p => congrFun (congrFun hT' (e l)) p
  have hTt : IsTubes T := hj.isTubes hN (hT.symm ▸ hN.isTubeSystem)
  have hTt' : IsTubes fun l => T' (e l) := by
    refine hj.isTubes hN ⟨fun l => ?_, fun l t w => ?_, fun l p => ?_, fun a b s t w w' e' => ?_,
      fun l p => ?_⟩
    · rw [show (fun p => j (T' (e l) p)) = N'.tube (e l) from funext (hTe' l)]
      exact hN'.isTubeSystem.contMDiff _
    · simpa only [hTe'] using hN'.isTubeSystem.periodic (e l) t w
    · rw [show (fun p => j (T' (e l) p)) = N'.tube (e l) from funext (hTe' l)]
      exact hN'.isTubeSystem.mfderiv_injective _ p
    · simp only [hTe'] at e'
      obtain ⟨hab, hw, hn⟩ := hN'.isTubeSystem.injective _ _ _ _ _ _ e'
      exact ⟨e.injective hab, hw, hn⟩
    · show j (T' (e l) p) ∈ N.level
      rw [hTe', ← hlevel]
      exact hN'.isTubeSystem.mem _ p
  have hin' : ∀ l x, ∀ p ∈ slideRegion, T l x = Ψ p → N.tube l x ∈ Φ '' slideDomain :=
    fun l x p hp e' => ⟨planeModel p, planeModel_mem_slideDomain.2 hp, by
      rw [← hjΨ p hp, ← e', hTe]⟩
  have hgraph : ∀ (f : ℝ → ℝ), Profile f → ∀ (X : ℝ) (w : ℂ), |X| < 8 → ‖w‖ ≤ 1 →
      |f X| ≤ 3 → (f X = -3 ∨ 1 < X ^ 2 + f X ^ 2) →
      (((X, f X + w.re / 8), w.im / 8) : Model) ∈ slideRegion := fun f _ X w hX hw hb hout => by
    obtain ⟨hr1, hr2⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    refine ⟨?_, hX, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    · show 1 / 4 < X ^ 2 + (f X + w.re / 8) ^ 2
      rcases hout with h | h
      · rw [h]; nlinarith
      · have hm : |f X * (w.re / 8)| ≤ 3 * (1 / 8) := by
          rw [abs_mul]
          exact mul_le_mul hb (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
        nlinarith [(abs_le.1 hm).1, sq_nonneg (w.re / 8)]
    · show |w.im / 8| < 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith
  refine ⟨e, IsChartSlide.areReadRelated (i := i) (j := i₂) (Ψ := Ψ)
    ⟨hne, hΨ, hΨi, fun l h1 h2 => ?_, fun l hl => ?_, fun s w hw => ?_, fun x w hw hx => ?_,
      fun X w hX hw => ⟨?_, ?_⟩, fun x w hw hx => ?_⟩ g hτ hTt hTt'⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, e'⟩ := hy'
    exact disjoint_left.1 (hdis l h1 h2) (hin' l q p hp e') ⟨q, hq, rfl⟩
  · exact funext fun p => hj.2.1.injective (by rw [hTe', hkeep l hl, hTe])
  · have hmem : planeModel.symm (planarTube s w) ∈ slideRegion := by
      rw [planeModel_symm_planarTube]
      obtain ⟨hr1, hr2⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
      have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
      refine ⟨?_, ?_, ?_, ?_⟩
      · show 1 / 4 < ((1 + w.re / 8) * Real.cos s) ^ 2 + ((1 + w.re / 8) * Real.sin s) ^ 2
        rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
        nlinarith
      · show |(1 + w.re / 8) * Real.cos s| < 8
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith [Real.abs_cos_le_one s]
      · show |(1 + w.re / 8) * Real.sin s| < 8
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith [Real.abs_sin_le_one s]
      · show |w.im / 8| < 1
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
    refine hj.2.1.injective ?_
    rw [hTe, hjΨ _ hmem, planeModel.apply_symm_apply]
    exact htube s w hw
  · obtain ⟨p, hp, e'⟩ := hx
    exact hin x w hw (hin' i _ p hp e'.symm)
  · have hmem := hgraph _ profile_line X w hX hw (by norm_num) (Or.inl rfl)
    refine hj.2.1.injective ?_
    rw [hTe, hjΨ _ hmem, planeModel_apply]
    exact (hline X w hX hw).1
  · have hmem := hgraph _ profile_slideGraph X w hX hw
      (abs_le.2 ⟨(slideGraph_mem X).1, (slideGraph_mem X).2⟩)
      (Or.inr (profile_slideGraph.one_lt X))
    refine hj.2.1.injective ?_
    rw [hTe', hjΨ _ hmem, planeModel_apply]
    exact (hline X w hX hw).2
  · exact hj.2.1.injective (by rw [hTe', hTe]; exact hfar x w hw hx)

end HandleCalculus

end
