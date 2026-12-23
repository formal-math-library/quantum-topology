/-
Sweeps of a part between walls whose solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeingEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Laws
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LowestNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LowestPath
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ContinuationClass
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Lines

/-!
# Sweeps whose solutions of low energy are known

A sweep of a part between two equal slices goes from data with one long neck to data with another.
If the part has data with one solution of low energy from each class to its image under a
permutation, and if there are no solutions of low energy on the way from these data to the necks,
then the numbers of solutions of a sweep form an invertible matrix.

## Main results

* `FurtherProofs.Orbifold.Passage.exists_isSweep_isUnit`: for a family which is joined at the two
  necks.
* `FurtherProofs.Orbifold.Passage.exists_isSweep_isUnit_of_hasLowest`: for a family with paths to
  the two necks.
-/

open scoped Manifold ContDiff
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceMap faceMap_faceTime faceTime)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

/-- A direction of the line, as a face. -/
private def ray (b : Bool) : ((Unit × Unit) × ℝ) ≃L[ℝ] ℝ :=
  have : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  (ContinuousLinearEquiv.uniqueProd ℝ ℝ (Unit × Unit)).trans (cond b (.refl ℝ ℝ) (.neg ℝ))

private theorem faceMap_ray (b : Bool) (t : ℝ) (l : Unit × Unit) :
    faceMap (ray b) 0 t l = cond b t (-t) := by
  cases b <;> simp [faceMap, ray]

private theorem faceTime_ray (b : Bool) (t : ℝ) : faceTime (ray b) 0 t = cond b t (-t) := by
  cases b <;> simp [faceTime, ray]

private theorem cocompact_le : cocompact ℝ ≤ ⨆ b, comap (faceTime (ray b) 0) atTop := by
  rw [cocompact_eq_atBot_atTop, iSup_bool_eq, funext (faceTime_ray _), funext (faceTime_ray _)]
  exact sup_le (tendsto_neg_atBot_atTop.le_comap.trans le_sup_right)
    (tendsto_id.le_comap.trans le_sup_left)

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r} {N : FloerSlice} {w w' : Wall F N.datum r}
  {p : Passage w w'} {κ₁ κ₂ κ₃ κ₄ κ₁' κ₂' κ₃' κ₄' : Type} [Finite κ₁] [Finite κ₂] [Finite κ₃]
  [Finite κ₄] {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)}
  {N₃ : κ₃ → SliceDatum (𝓡 3)} {N₄ : κ₄ → SliceDatum (𝓡 3)}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {w₃ : ∀ k, Wall F (N₃ k) r}
  {w₄ : ∀ k, Wall F (N₄ k) r} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ} {ε₄ : κ₄ → ℝ}
  {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {Y' : WallPart w₃ ε₃}
  {Z' : WallPart w₄ ε₄} {K K' : SliceDatum (𝓡 3)} {u : Wall F K r} {u' : Wall F K' r}
  {N₁' : κ₁' → SliceDatum (𝓡 3)} {N₂' : κ₂' → SliceDatum (𝓡 3)} {N₃' : κ₃' → SliceDatum (𝓡 3)}
  {N₄' : κ₄' → SliceDatum (𝓡 3)} {ε₁' : κ₁' → ℝ} {ε₂' : κ₂' → ℝ} {ε₃' : κ₃' → ℝ} {ε₄' : κ₄' → ℝ}
  {i₁ i₂ i₃ i₄ i₅ i₆} {n : p.toWallPart.Neck Y Z u N₁' N₂' ε₁' ε₂' i₁ i₂ i₃}
  {n' : p.toWallPart.Neck Y' Z' u' N₃' N₄' ε₃' ε₄' i₄ i₅ i₆} {V : Family Y.bundle Unit}
  {Q : Family Z.bundle Unit} {V' : Family Y'.bundle Unit} {Q' : Family Z'.bundle Unit}
  {R : Family p.bundle ℝ} {e : ℝ}

omit [Finite κ₁] [Finite κ₂] in
/-- **Families which are joined** from the same data coincide near the face. -/
theorem WallPart.Neck.IsJoinedAlong.eventually_coincidesAt {Λ Λ' Λ'' : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
    [NormedSpace ℝ Λ''] {P P₁ : Family p.bundle Λ} {P' : Family Y.bundle Λ'}
    {P'' : Family Z.bundle Λ''} {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ} {g : Λ' × Λ'' → ℝ}
    (h : n.IsJoinedAlong S P P' P'' e g) (h₁ : n.IsJoinedAlong S P₁ P' P'' e g) :
    ∀ᶠ l in comap (faceTime e g) atTop, P.CoincidesAt l P₁ l := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h₁
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (max a b))] with l hl
  have h1 := ha _ (le_of_max_le_left hl) (e.symm l).1.1 (e.symm l).1.2
  have h2 := hb _ (le_of_max_le_right hl) (e.symm l).1.1 (e.symm l).1.2
  rw [Prod.mk.eta, faceMap_faceTime] at h1 h2
  exact Joins.coincidesAt h1 h2 ⟨rfl, fun _ _ => rfl⟩ ⟨rfl, fun _ _ => rfl⟩

/-- **A sweep whose numbers of solutions form an invertible matrix**, from a family which is joined
at the two necks and has one solution of low energy from each class to its image. -/
theorem Passage.exists_isSweep_isUnit (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hK : K.IsMorse) (hK' : K'.IsMorse) (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower)
    (hS' : S.upper + c ≤ 2 * r) (hV : Y.IsComplete V c) (hQ : Z.IsComplete Q c)
    (hV' : Y'.IsComplete V' c) (hQ' : Z'.IsComplete Q' c) (hd : ∀ x y, N.differential x y = 0)
    (hR : R.IsIn p.ends p.late (p.ends.continuationData 1))
    (hRn : ∀ᶠ t in atTop, n.Joins S t R t V () Q ())
    (hRn' : ∀ᶠ t in atTop, n'.Joins S t R (-t) V' () Q' ()) (s : Equiv.Perm N.Generator)
    (hs : p.ends.HasLowest (R.problem fun _ _ => ()) e
      {x | ∃ t, x = limits (fun _ => t) fun _ => s t}) :
    ∃ (P : Family p.bundle ℝ) (h : WallPart.IsSweep n n' S V V' P (c + 7)),
      IsUnit (Matrix.of fun x y => p.signs.number h.isAlmostComplete.isIn.toIsOver univ
        (limits (fun _ => x) fun _ => y)) := by
  have hN (k) : (slice (fun _ : Unit => N) (fun _ : Unit => N) k).IsMorse := FloerSlice.isMorse _
  have h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (slice (fun _ : Unit => N) (fun _ : Unit => N) k).bundle),
      𝓣.Countable ∧ SliceTerm.Detects 𝓣 := fun k => FloerSlice.exists_detects _
  have hX (k) : (p.ends.toEnd k).IsSliceTermAfter p.late.toFun c :=
    fun A hA t y ht => p.isSliceTermAfter k A hA t y (hc.trans_lt ht)
  have hM' := hM.hasIndexStep.openPart p.part
  -- the family is regular far out
  have j1 : n.IsJoinedAlong S R V Q (ray true) 0 := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hRn
    exact ⟨a, fun t ht l' l'' => by rw [faceMap_ray]; exact ha t ht⟩
  have j2 : n'.IsJoinedAlong S R V' Q' (ray false) 0 := by
    obtain ⟨a, ha⟩ := eventually_atTop.1 hRn'
    exact ⟨a, fun t ht l' l'' => by rw [faceMap_ray]; exact ha t ht⟩
  have h1 (b : Bool) : R.IsCompleteAlong p.ends (comap (faceTime (ray b) 0) atTop) := by
    cases b
    exacts [j2.isCompleteAlong hM hK' hN (by linarith) hr hS hS' hX hR.toIsOver contDiff_const
      hV' hQ', j1.isCompleteAlong hM hK hN (by linarith) hr hS hS' hX hR.toIsOver contDiff_const
      hV hQ]
  have h2 : R.IsCompleteAlong p.ends (cocompact ℝ) :=
    ⟨(eventually_iSup.2 fun b => (h1 b).eventually_isRegularTo).filter_mono cocompact_le,
      (Family.HasDimensionsAlong.iSup fun b => (h1 b).hasDimensionsAlong).mono cocompact_le le_rfl⟩
  obtain ⟨P₁, hP₁, h3, h4, h5⟩ := exists_isUnit_of_hasLowest p.signs
    isContinuationClass_continuationData hM' p.exists_time_pos hR h2.1 h2.2 s hs
  -- a sweep with the same data far out
  let C (b : Bool) (P : Family p.bundle ℝ) : Prop :=
    b.rec (n'.IsJoinedAlong S P V' Q' (ray false) 0) (n.IsJoinedAlong S P V Q (ray true) 0)
  have h6 (b : Bool) : p.HasFace (c + 5) (faceTime (ray b) 0) (C b) := by
    cases b
    · exact n'.hasFace hM hK' hN hc hr hS hS' hV' hQ' _ contDiff_const
    · exact n.hasFace hM hK hN hc hr hS hS' hV hQ _ contDiff_const
  have h7 (b b' : Bool) (hb : b ≠ b') (t : ℝ) (ht : 1 ≤ faceTime (ray b) 0 t)
      (ht' : 1 ≤ faceTime (ray b') 0 t) : False := by
    rw [faceTime_ray] at ht ht'
    cases b <;> cases b' <;> simp at hb ht ht' <;> linarith
  obtain ⟨P, hP, hP'⟩ := WallPart.exists_isComplete_of_hasFace hN h𝓣 (by linarith) h6 cocompact_le
    fun b b' _ _ hb _ _ => ⟨1, fun t ht ht' => (h7 b b' hb t ht ht').elim⟩
  have h8 : ∀ᶠ t in cocompact ℝ, P.CoincidesAt t P₁ t := by
    have h8 (b : Bool) : ∀ᶠ t in comap (faceTime (ray b) 0) atTop, P.CoincidesAt t R t := by
      cases b
      exacts [(hP' false).eventually_coincidesAt j2, (hP' true).eventually_coincidesAt j1]
    filter_upwards [(eventually_iSup.2 h8).filter_mono cocompact_le, h4] with t ht ht'
    exact ht.trans ht'.symm.coincidesAt
  -- its numbers are the same
  have hM₀ (U : Set p.part) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < p.ends.time y :=
    p.exists_time_pos U (isClopenOnStrata hU) hne
  have _ (k) := (hN k).connectedSpace
  have h9 : P.IsIn p.ends p.late (p.ends.continuationData 1) :=
    ⟨hP.isIn.toIsOver, fun l => (isContinuationClass_wallData one_pos hM₀).subset (hP.isIn.mem l)⟩
  obtain ⟨A, hA⟩ := (comparisonLaws_of_isContinuationClass p.signs hM' (by norm_num)
    p.exists_time_pos isContinuationClass_continuationData
    (isPathClosed_continuationData hM₀ p.isLateTerm.isLate)).exists_sub_eq_of_coincidesAt
      mem_continuationData_congr hP₁ h9 h3.isAlmostComplete hP.isComplete.isAlmostComplete h8
  have h10 (x y) : A.differentialRight (fun _ => 0) x y = 0 := by
    simp [Entries.differentialRight, signedSum, hd]
  have h11 (x y) : A.differentialLeft (fun _ => 0) x y = 0 := by
    simp [Entries.differentialLeft, signedSum, hd]
  refine ⟨P, ⟨(hP.mono (by linarith)).isAlmostComplete, ⟨Q, hQ.isAlmostComplete.mono (by linarith),
    ?_⟩, Q', hQ'.isAlmostComplete.mono (by linarith), ?_⟩, ?_⟩
  · obtain ⟨a, ha⟩ := hP' true
    refine eventually_atTop.2 ⟨a, fun t ht => ?_⟩
    have h12 := ha t ht () ()
    rwa [faceMap_ray] at h12
  · obtain ⟨a, ha⟩ := hP' false
    refine eventually_atTop.2 ⟨a, fun t ht => ?_⟩
    have h12 := ha t ht () ()
    rwa [faceMap_ray] at h12
  · convert h5 using 4 with x y
    have h12 := hA (fun _ => x) fun _ => y
    rw [h10, h11, mul_zero, add_zero, mul_zero] at h12
    exact sub_eq_zero.1 h12

omit [Finite κ₁] [Finite κ₂] in
/-- Joined data are given by the metric and the term. -/
private theorem joins_of_agreesAt {P : Family p.bundle ℝ} {t m l : ℝ}
    (h : n.Joins S t P l V () Q ()) (h' : R.AgreesAt m P l) : n.Joins S t R m V () Q () := by
  obtain ⟨q, hq, h2, h3⟩ := h
  have h4 := h'.inFrames (W := p.ends) (hG := n.metric_eq_one)
  exact ⟨q, hq, h4.1.trans h2, fun A hA => (congrFun h4.2 A).trans (h3 A hA)⟩

/-- **From a path whose solutions of low energy are known to a sweep.**  On both sides the path goes
on to data with long necks, without solutions of low energy. -/
theorem Passage.exists_isSweep_isUnit_of_hasLowest (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hK : K.IsMorse) (hK' : K'.IsMorse) (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower)
    (hS' : S.upper + c ≤ 2 * r) (hV : Y.IsComplete V c) (hQ : Z.IsComplete Q c)
    (hV' : Y'.IsComplete V' c) (hQ' : Z'.IsComplete Q' c) (hd : ∀ x y, N.differential x y = 0)
    (hR : R.IsIn p.ends p.late (p.ends.continuationData 1)) (s : Equiv.Perm N.Generator)
    (hs : p.ends.HasLowest (R.problem fun _ _ => ()) e
      {x | ∃ t, x = limits (fun _ => t) fun _ => s t})
    (hR₀ : ∀ t ≤ -1 / 2, R.AgreesAt t R (-1)) (hR₁ : ∀ t ≥ 1 / 2, R.AgreesAt t R 1)
    {P P' : Family p.bundle ℝ}
    (hP : P.IsIn p.ends p.late (p.ends.continuationData 1 ∩ p.ends.highData e))
    (hP0 : ∀ t ≤ 0, P.AgreesAt t R 1)
    (hPn : ∃ a, ∀ᶠ t in atTop, n.Joins S t P (t + a) V () Q ())
    (hP' : P'.IsIn p.ends p.late (p.ends.continuationData 1 ∩ p.ends.highData e))
    (hP0' : ∀ t ≤ 0, P'.AgreesAt t R (-1))
    (hPn' : ∃ a, ∀ᶠ t in atTop, n'.Joins S t P' (t + a) V' () Q' ()) :
    ∃ (P : Family p.bundle ℝ) (h : WallPart.IsSweep n n' S V V' P (c + 7)),
      IsUnit (Matrix.of fun x y => p.signs.number h.isAlmostComplete.isIn.toIsOver univ
        (limits (fun _ => x) fun _ => y)) := by
  obtain ⟨a, ha⟩ := hPn
  obtain ⟨a', ha'⟩ := hPn'
  -- the parameters of the paths are shifted far out
  let f (b t : ℝ) : ℝ := Real.smoothTransition t * (t + (b + 2))
  have hf (b : ℝ) : ContDiff ℝ ∞ (f b) :=
    Real.smoothTransition.contDiff.mul (contDiff_id.add contDiff_const)
  have hf0 (b : ℝ) {t : ℝ} (ht : t ≤ 0) : f b t = 0 := by
    simp only [f, Real.smoothTransition.zero_of_nonpos ht, zero_mul]
  have hf1 (b : ℝ) {t : ℝ} (ht : 3 ≤ t) : f b (t + (0 - 2)) = t + b := by
    simp only [f, Real.smoothTransition.one_of_one_le (show 1 ≤ t + (0 - 2) by linarith), one_mul]
    ring
  have h1 {P : Family p.bundle ℝ}
      (h : P.IsIn p.ends p.late (p.ends.continuationData 1 ∩ p.ends.highData e)) (b : ℝ) :
      (P.comp (hf b)).IsIn p.ends p.late (p.ends.continuationData 1 ∩ p.ends.highData e) :=
    ⟨h.toIsOver.comp (hf b), fun t => h.mem _⟩
  obtain ⟨R', h2, h3, h4, h5⟩ := Family.exists_hasLowest hR hR₀ hR₁ hs (h1 hP' a') (h1 hP a)
    (a := 0) (fun t ht => (congrArg P'.metric (hf0 a' ht)).trans (hP0' 0 le_rfl).1 |> fun h =>
      ⟨h, (congrArg P'.term (hf0 a' ht)).trans (hP0' 0 le_rfl).2⟩)
    (fun t ht => (congrArg P.metric (hf0 a ht)).trans (hP0 0 le_rfl).1 |> fun h =>
      ⟨h, (congrArg P.term (hf0 a ht)).trans (hP0 0 le_rfl).2⟩)
  refine exists_isSweep_isUnit hM hK hK' hc hr hS hS' hV hQ hV' hQ' hd h2 ?_ ?_ s h3
  · filter_upwards [ha, eventually_ge_atTop 3] with t h6 ht
    refine joins_of_agreesAt h6 ((h5 t (by linarith)).trans ?_)
    exact ⟨congrArg P.metric (hf1 a ht), congrArg P.term (hf1 a ht)⟩
  · filter_upwards [ha', eventually_ge_atTop 3] with t h6 ht
    refine joins_of_agreesAt h6 ((h4 (-t) (by linarith)).trans ?_)
    rw [neg_neg]
    exact ⟨congrArg P'.metric (hf1 a' ht), congrArg P'.term (hf1 a' ht)⟩

end FurtherProofs.Orbifold
