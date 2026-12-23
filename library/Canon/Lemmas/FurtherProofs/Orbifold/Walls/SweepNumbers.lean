/-
The numbers of solutions of two sweeps between the same data.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ExistsRegular
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Lines
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PlaneNumbers

/-!
# The numbers of two sweeps

The part between two walls is cut along two other walls.  Two sweeps with the same data inside of
these walls are two sides of a family over the plane.  On the other two sides there is a long neck
at one of the walls, and no solutions of dimension one.  So the numbers of solutions of both sweeps
are homotopic.

## Main result

* `FurtherProofs.Orbifold.Passage.exists_sub_eq_of_isSweep`
-/

open scoped Manifold ContDiff
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceTime)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

/-- One of the two directions of the line. -/
private def dir (b : Bool) : ℝ ≃L[ℝ] ℝ := cond b (.refl ℝ ℝ) (.neg ℝ)

private theorem dir_dir (b : Bool) (t : ℝ) : dir b (dir b t) = t := by cases b <;> simp [dir]

private theorem dir_symm (b : Bool) (t : ℝ) : (dir b).symm t = dir b t :=
  (dir b).injective (by rw [ContinuousLinearEquiv.apply_symm_apply, dir_dir])

private theorem eq_of_one_le_dir {b b' : Bool} {t : ℝ} (h : 1 ≤ dir b t) (h' : 1 ≤ dir b' t) :
    b = b' := by
  cases b <;> cases b' <;> simp only [dir, cond_true, cond_false, ContinuousLinearEquiv.coe_refl',
    ContinuousLinearEquiv.neg_apply, id_eq, reduceCtorEq] at h h' ⊢ <;> linarith

private theorem cocompact_le : cocompact ℝ ≤ ⨆ b, comap (dir b) atTop := by
  rw [cocompact_eq_atBot_atTop, iSup_bool_eq, sup_comm]
  refine sup_le_sup (le_of_eq ?_) (le_of_eq ?_)
  · exact comap_id.symm
  · exact comap_neg_atTop.symm

/-- The coordinates for the data on two sides of the plane. -/
private def side (b : Bool) : ((Unit × ℝ) × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).prodCongr (dir b)).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

private theorem faceTime_side (b : Bool) (l : ℝ × ℝ) : faceTime (side b) 0 l = dir b l.1 := by
  simp [faceTime, side, dir_symm]

/-- The coordinates for the data on the other two sides. -/
private def side' (b : Bool) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (dir b)

private theorem faceTime_side' (b : Bool) (l : ℝ × ℝ) : faceTime (side' b) 0 l = dir b l.2 := by
  simp [faceTime, side', dir_symm]

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r}

namespace WallPart

section Corner

variable {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r}
  {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {X : WallPart w ε}
  {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {K : SliceDatum (𝓡 3)} {u : Wall F K r}
  {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
  {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂}
  {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂}

/-- Corners between a side where the data are joined and one where they are constant. -/
private theorem exists_coincidesAt_corner {b b' : Bool} {V : Family Y.bundle Unit}
    {B : Family Z.bundle ℝ} {R R' : Family X.bundle (ℝ × ℝ)}
    (h : n.IsJoinedAlong S R V B (side b) 0)
    {P : Family X.bundle ℝ} (h' : ∃ a, ∀ l, a ≤ faceTime (side' b') 0 l →
      R'.CoincidesAt l P ((side' b').symm l).1) {Q : Family Z.bundle Unit}
    (hP : ∀ᶠ t in atTop, n.Joins S t P (dir b t) V () Q ())
    (hB : ∃ a, ∀ t, a ≤ t → B.CoincidesAt (dir b' t) Q ()) :
    ∃ a, ∀ l, a ≤ faceTime (side b) 0 l → a ≤ faceTime (side' b') 0 l → R.CoincidesAt l R' l := by
  obtain ⟨a, hB⟩ := hB
  refine Neck.exists_coincidesAt_constant h h' hP ⟨a, fun l hl => ⟨?_, ?_⟩⟩
  · rw [faceTime_side, dir_dir]
    rfl
  · have h1 := hB _ hl
    rw [faceTime_side', dir_dir] at h1
    exact h1

end Corner

end WallPart

private theorem det_side' (b : Bool) :
    LinearMap.det (side' b : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = cond b 1 (-1) := by
  have h1 : (side' b : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = LinearMap.prodMap .id (dir b : ℝ →ₗ[ℝ] ℝ) := rfl
  rw [h1, LinearMap.det_prodMap]
  cases b <;> simp [dir]

private theorem not_sameRay_side' (b : Bool) :
    ¬SameRay ℝ (side' b (0, 1)) (side' (!b) (0, 1)) := by
  have h1 : side' (!b) (0, 1) = -side' b (0, 1) := by cases b <;> simp [side', dir]
  rw [h1]
  intro h2
  have h3 := eq_zero_of_sameRay_self_neg h2
  cases b <;> simp [side', dir] at h3

private theorem cocompact_le_side : cocompact (ℝ × ℝ) ≤
    (⨆ b, comap (faceTime (side b) 0) atTop) ⊔ ⨆ b, comap (faceTime (side' b) 0) atTop := by
  rw [← coprod_cocompact]
  refine sup_le_sup ?_ ?_
  · refine (comap_mono cocompact_le).trans ?_
    rw [comap_iSup]
    exact iSup_mono fun b => by rw [comap_comap, funext (faceTime_side b)]; rfl
  · refine (comap_mono cocompact_le).trans ?_
    rw [comap_iSup]
    exact iSup_mono fun b => by rw [comap_comap, funext (faceTime_side' b)]; rfl

namespace Passage

variable {N N' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r} {p : Passage w w'}
  {κ₁ κ₂ κ₃ κ₄ κ₁' κ₂' κ₃' κ₄' : Type} [Finite κ₁] [Finite κ₂] [Finite κ₃] [Finite κ₄]
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)}
  {N₃ : κ₃ → SliceDatum (𝓡 3)} {N₄ : κ₄ → SliceDatum (𝓡 3)}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {w₃ : ∀ k, Wall F (N₃ k) r}
  {w₄ : ∀ k, Wall F (N₄ k) r} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ} {ε₄ : κ₄ → ℝ}
  {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {Y' : WallPart w₃ ε₃}
  {Z' : WallPart w₄ ε₄} {K K' : SliceDatum (𝓡 3)} {u : Wall F K r} {u' : Wall F K' r}
  {N₁' : κ₁' → SliceDatum (𝓡 3)} {N₂' : κ₂' → SliceDatum (𝓡 3)} {N₃' : κ₃' → SliceDatum (𝓡 3)}
  {N₄' : κ₄' → SliceDatum (𝓡 3)} {ε₁' : κ₁' → ℝ} {ε₂' : κ₂' → ℝ} {ε₃' : κ₃' → ℝ} {ε₄' : κ₄' → ℝ}
  {i₁ i₂ i₃ i₄ i₅ i₆} {n : p.toWallPart.Neck Y Z u N₁' N₂' ε₁' ε₂' i₁ i₂ i₃}
  {n' : p.toWallPart.Neck Y' Z' u' N₃' N₄' ε₃' ε₄' i₄ i₅ i₆} {V : Family Y.bundle Unit}
  {V' : Family Y'.bundle Unit}

/-- **The numbers of two sweeps** with the same data inside of the two walls are homotopic. -/
theorem exists_sub_eq_of_isSweep (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hK : K.IsMorse)
    (hK' : K'.IsMorse) (hN₂ : ∀ k, (N₂ k).IsMorse) (hN₄ : ∀ k, (N₄ k).IsMorse)
    (h𝓣₂ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₂ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣₄ : ∀ k, ∃ 𝓣 : Set (SliceTerm (N₄ k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hc : 2 ≤ c) (hr : c + 4 ≤ r) (hS : c + 2 ≤ S.lower) (hS' : S.upper + (c + 2) ≤ 2 * r)
    (hV : Y.IsComplete V c) (hVd : V.HasDimensionsAlong Y.ends ⊤ 1) (hV' : Y'.IsComplete V' c)
    (hVd' : V'.HasDimensionsAlong Y'.ends ⊤ 1) {P : Bool → Family p.bundle ℝ}
    (h : ∀ b, WallPart.IsSweep n n' S V V' (P b) c) :
    ∃ m : N.Generator → N'.Generator → ℤ, ∀ x y,
      p.signs.number (h true).isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y) -
        p.signs.number (h false).isAlmostComplete.isIn.toIsOver univ
          (limits (fun _ => x) fun _ => y) =
        ∑ s, N.differential x s * m s y - ∑ s, m x s * N'.differential s y := by
  have hN : ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
    Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse
  choose Q hQ hPQ using fun b => (h b).exists_joins
  choose Q' hQ' hPQ' using fun b => (h b).exists_joins_neg
  obtain ⟨B, hB, h1, a, ha⟩ := WallPart.exists_isComplete_line hM hN₂ h𝓣₂ hc (hQ true) (hQ false)
  obtain ⟨B', hB', h1', a', ha'⟩ := WallPart.exists_isComplete_line hM hN₄ h𝓣₄ hc (hQ' true)
    (hQ' false)
  have hBQ (b) : ∃ a, ∀ t, a ≤ t → B.CoincidesAt (dir b t) (Q b) () :=
    b.rec ⟨-a, fun t ht => ha (-t) (neg_le.1 ht)⟩ h1
  have hBQ' (b) : ∃ a, ∀ t, a ≤ t → B'.CoincidesAt (dir b t) (Q' b) () :=
    b.rec ⟨-a', fun t ht => ha' (-t) (neg_le.1 ht)⟩ h1'
  have hV₁ := hV.mono (show c ≤ c + 2 by linarith)
  have hV₁' := hV'.mono (show c ≤ c + 2 by linarith)
  have hc₁ : 2 ≤ c + 2 := by linarith
  have hr₁ : c + 2 + 2 ≤ r := by linarith
  -- a family over the plane which is given near its four sides
  let f : Bool ⊕ Bool → ℝ × ℝ → ℝ :=
    Sum.elim (fun b => faceTime (side b) 0) fun b => faceTime (side' b) 0
  let C : Bool ⊕ Bool → Family p.bundle (ℝ × ℝ) → Prop :=
    Sum.elim (fun b R => cond b (n.IsJoinedAlong S R V B (side true) 0)
      (n'.IsJoinedAlong S R V' B' (side false) 0)) fun b R =>
        ∃ a, ∀ l, a ≤ faceTime (side' b) 0 l → R.CoincidesAt l (P b) ((side' b).symm l).1
  have h1 (b) : p.HasFace (c + 2 + 5) (f b) (C b) := by
    rcases b with (_ | _) | b
    · exact n'.hasFace hM hK' hN hc₁ hr₁ hS hS' hV₁' hB' (side false) contDiff_const
    · exact n.hasFace hM hK hN hc₁ hr₁ hS hS' hV₁ hB (side true) contDiff_const
    · exact ((h b).isAlmostComplete.mono (by linarith)).hasFace hM hN (side' b) contDiff_const
  have h2 {b b'} {R R'} (hR : C (.inl b) R) (hR' : C (.inr b') R') :
      ∃ a, ∀ l, a ≤ f (.inl b) l → a ≤ f (.inr b') l → R.CoincidesAt l R' l := by
    cases b
    · exact WallPart.exists_coincidesAt_corner hR hR' (hPQ' b') (hBQ' b')
    · exact WallPart.exists_coincidesAt_corner hR hR' (hPQ b') (hBQ b')
  have h3 (b b' R R') (hb : b ≠ b') (hR : C b R) (hR' : C b' R') :
      ∃ a, ∀ l, a ≤ f b l → a ≤ f b' l → R.CoincidesAt l R' l := by
    rcases b with b | b <;> rcases b' with b' | b'
    · refine ⟨1, fun l hl hl' => (hb (congrArg _ (eq_of_one_le_dir (t := l.1) ?_ ?_))).elim⟩
      exacts [hl.trans_eq (faceTime_side b l), hl'.trans_eq (faceTime_side b' l)]
    · exact h2 hR hR'
    · obtain ⟨a, ha⟩ := h2 hR' hR
      exact ⟨a, fun l hl hl' => (ha l hl' hl).symm⟩
    · refine ⟨1, fun l hl hl' => (hb (congrArg _ (eq_of_one_le_dir (t := l.2) ?_ ?_))).elim⟩
      exacts [hl.trans_eq (faceTime_side' b l), hl'.trans_eq (faceTime_side' b' l)]
  obtain ⟨R, hR, hR'⟩ := WallPart.exists_isComplete_of_hasFace hN
    (Sum.rec (fun _ => N.exists_detects) fun _ => N'.exists_detects) (by linarith) h1
    (by rw [iSup_sum]; exact cocompact_le_side) h3
  have h4 (b) : R.HasDimensionsAlong p.ends (comap (faceTime (side b) 0) atTop) 2 := by
    cases b
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hR' (.inl false)) hM hK' hN hN₄
        hc₁ hr₁ hS hS' contDiff_const hR.isIn.toIsOver hV₁' hVd' hB'
    · exact WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap (hR' (.inl true)) hM hK hN hN₂
        hc₁ hr₁ hS hS' contDiff_const hR.isIn.toIsOver hV₁ hVd hB
  exact exists_sub_eq_of_isComplete hM (by linarith) hR (fun b => (h b).isAlmostComplete)
    (e := side') (g := fun _ => 0) (by simp [det_side']) (by simp [det_side']) not_sameRay_side'
    (fun _ => contDiff_const) (fun b => hR' (.inr b)) (.iSup h4)
    (cocompact_le_side.trans (sup_comm _ _).le)

end Passage

end FurtherProofs.Orbifold
