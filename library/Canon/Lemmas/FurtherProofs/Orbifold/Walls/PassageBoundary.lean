/-
The boundary of a complete family over the part between two walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Laws
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CompleteBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Jumps
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LengthenedJoined
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.NeckPlaces

/-!
# The boundary of a complete family between two walls

Near some faces at infinity of its parameters a complete family over the part between two walls is
joined from complete families in the neck at a third wall.  The numbers of solutions on all faces
are the boundary of the number of all solutions.

## Main result

* `FurtherProofs.Orbifold.Passage.eventually_sum_mul_eq`
-/

open scoped Manifold ContDiff NNReal
open Set Manifold Filter TopologicalSpace Module
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (faceMap faceTime)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

/-- The sum for one end. -/
private theorem signedSum_unit {S : Type*} [Fintype S] (A : Matrix S S ℤ) (f : (Unit → S) → ℤ)
    (x : S) (d : S → ZMod 2) :
    signedSum (fun _ => A) f (fun _ => x) (fun _ => 0) (fun _ => d) =
      ∑ s, A x s * f fun _ => s := by
  have h (s : S) : Function.update (fun _ : Unit => x) () s = fun _ => s :=
    funext fun _ => Function.update_self ..
  simp [signedSum, degreeSign, h]

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace Passage

variable {N N' N'' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r}
  {w'' : Wall F N''.datum r}

open Classical in
/-- **The boundary of a complete family.**  Near some faces it is joined in necks from complete
families, near others it is a complete family that does not change, and on the rest of infinity
there are no solutions of dimension one. -/
theorem eventually_sum_mul_eq (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {p : Passage w w''} {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family p.bundle Λ} {c c' : ℝ}
    (hP : p.IsComplete P c)
    -- the faces at necks
    {β : Type} [Fintype β] {K : β → FloerSlice} {k : ∀ b, Wall F (K b).datum r}
    {p' : ∀ b, Passage w (k b)} {p'' : ∀ b, Passage (k b) w''} {n : ∀ b, p.Neck (p' b) (p'' b)}
    {S : Slab r} {χ : β → ℝ≥0 → ℤˣ} (hχ : ∀ b, (n b).IsSign S (χ b)) {Λ' Λ'' : β → Type}
    [∀ b, NormedAddCommGroup (Λ' b)] [∀ b, NormedSpace ℝ (Λ' b)] [∀ b, FiniteDimensional ℝ (Λ' b)]
    [∀ b, NormedAddCommGroup (Λ'' b)] [∀ b, NormedSpace ℝ (Λ'' b)]
    [∀ b, FiniteDimensional ℝ (Λ'' b)] {P' : ∀ b, Family (p' b).bundle (Λ' b)}
    {P'' : ∀ b, Family (p'' b).bundle (Λ'' b)} (hP' : ∀ b, (p' b).IsComplete (P' b) c')
    (hP'' : ∀ b, (p'' b).IsComplete (P'' b) c') (hc : 0 < c') (hr : c' + 2 ≤ r)
    (hS : c' ≤ S.lower) (hS' : S.upper + c' ≤ 2 * r) {e : ∀ b, ((Λ' b × Λ'' b) × ℝ) ≃L[ℝ] Λ}
    {g : ∀ b, Λ' b × Λ'' b → ℝ} (hg : ∀ b, ContDiff ℝ ∞ (g b))
    (h : ∀ b, (n b).IsJoinedAlong S P (P' b) (P'' b) (e b) (g b))
    -- the constant faces
    {γ : Type} [Fintype γ] {Λ₁ : γ → Type} [∀ b, NormedAddCommGroup (Λ₁ b)]
    [∀ b, NormedSpace ℝ (Λ₁ b)] [∀ b, FiniteDimensional ℝ (Λ₁ b)]
    {P₁ : ∀ b, Family p.bundle (Λ₁ b)} (hP₁ : ∀ b, (P₁ b).IsOver p.ends p.late)
    {U₁ : ∀ b, Set (Λ₁ b)} (hU₁ : ∀ b, (P₁ b).IsRegularOver p.ends (fun _ _ => ()) (U₁ b) 0)
    (hU₁' : ∀ b, (P₁ b).HasDimensionsAlong p.ends (𝓟 (U₁ b)ᶜ) 1)
    {e₁ : ∀ b, (Λ₁ b × ℝ) ≃L[ℝ] Λ} {g₁ : ∀ b, Λ₁ b → ℝ} (hg₁ : ∀ b, ContDiff ℝ ∞ (g₁ b))
    (h₁ : ∀ b, ∀ᶠ t in atTop, ∀ l, P.CoincidesAt (faceMap (e₁ b) (g₁ b) t l) (P₁ b) l)
    -- the faces are in different places
    (he : Pairwise fun b b' : β ⊕ γ => ¬SameRay ℝ
      (Sum.elim (fun b => e b (0, 1)) (fun b => e₁ b (0, 1)) b)
      (Sum.elim (fun b => e b (0, 1)) (fun b => e₁ b (0, 1)) b')) {ℱ : Filter Λ}
    (hℱ : P.HasDimensionsAlong p.ends ℱ 2)
    (hΛ : cocompact Λ ≤ (⨆ b, comap (faceTime (e b) (g b)) atTop) ⊔
      (⨆ b, comap (faceTime (e₁ b) (g₁ b)) atTop) ⊔ ℱ) (x : N.Generator) (y : N''.Generator) :
    ∀ᶠ t in atTop, ∑ b, InstantonKnot.basisSign (e b) *
      (InstantonKnot.lastSign (Λ' b × Λ'' b) * InstantonKnot.lastSign Unit) *
        (InstantonKnot.productSign (Λ' b) (Λ'' b) * ((χ b t : ℤ) * ∑ u : (K b).Generator,
          (p' b).number (hP' b) x u * (p'' b).number (hP'' b) u y)) +
      ∑ b, InstantonKnot.basisSign (e₁ b) *
        (InstantonKnot.lastSign (Λ₁ b) * InstantonKnot.lastSign Unit) *
          p.signs.number (hP₁ b) univ (limits (fun _ => x) fun _ => y) =
      boundarySign Λ * (∑ s, N.differential x s * p.number hP s y +
        (-1) ^ (finrank ℝ Λ + 1) * ∑ s, p.number hP x s * N''.differential s y) := by
  have hM' (O : Opens M) := hM.hasIndexStep.openPart O
  have hQ := p.isLateTerm
  have : ∀ k, PreconnectedSpace (slice (fun _ : Unit => N) (fun _ : Unit => N'') k).Slice :=
    Sum.rec (fun _ => N.isMorse.connectedSpace.toPreconnectedSpace)
      fun _ => N''.isMorse.connectedSpace.toPreconnectedSpace
  have hK (b : β) (_ : Unit) : ConnectedSpace (K b).datum.Slice := (K b).isMorse.connectedSpace
  have h0 (b : β) (U : Set p.part) (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) U)
      (hne : U.Nonempty) : ∃ y ∈ U, 0 < (n b).outerEnds.time y := by
    obtain ⟨y, hy, h⟩ := p.exists_time_pos U hU hne
    exact ⟨y, hy, h.trans_eq ((congrFun (n b).isReindexed_outerEnds.time_eq y).trans
      (sub_zero _)).symm⟩
  choose σ₁ hσ hχ using hχ
  choose t₀ h using h
  -- the faces in the frames of the walls
  have h1 (b : β) (t : ℝ) (ht : 0 ≤ t) (htb : t₀ b ≤ t) (l) (x : p.part) :
      IsStraight ((P.metric (faceMap (e b) (g b) t l)).toFun x * ((n b).metric.toFun x)⁻¹) ∧
        ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • (n b).metric.toFun x +
          c • (P.metric (faceMap (e b) (g b) t l)).toFun x) := by
    exact WallPart.Neck.Joins.isStraight (h b t htb l.1 l.2) ht ((hP' b).isIn.mem l.1).2
      ((hP'' b).isIn.mem l.2).2 (hP.isIn.toIsOver.isStraight _ x)
  have h2 := isLateClosed_cylindricalData (W := p.ends) one_pos
  have h3 := ComparisonLaws.eventually_sum_mul_eq (ρ₀ := 1) (ρ₁ := 2) (a := t₀)
    (comparisonLaws_of_isContinuationClass p.signs (hM' p.part) (by norm_num) p.exists_time_pos
      (h2.isContinuationClass one_pos fun U hU => p.exists_time_pos U (isClopenOnStrata hU))
      (h2.isPathClosed ⟨fun _ _ => rfl, fun A x hx => p.late.eq_zero fun h =>
        (hQ.le_time x h).not_gt hx, hQ.isLate⟩))
    hχ (fun b => hM' _) (fun b => hM' _) (fun b => (p' b).exists_time_pos)
    (fun b => (p'' b).exists_time_pos)
    (fun b => (n b).neck.canBeJoined (h0 b) (n b).joinsEnds (n b).hasOuterEnds)
    one_pos hQ.le_time hQ.isLocalOver p.isSliceTermAfter hP.isIn.toIsOver hP.isComplete hσ
    (fun b => (hP' b).isIn.toIsOver)
    (fun b l _ => eq_one_of_mem_layeredData ((hP' b).isIn.mem l).1)
    (fun b => (hP' b).isComplete)
    (fun b => (hP'' b).isIn.toIsOver)
    (fun b l _ => eq_one_of_mem_layeredData ((hP'' b).isIn.mem l).1)
    (fun b => (hP'' b).isComplete) hg
    (fun b => by
      filter_upwards [eventually_ge_atTop (t₀ b), eventually_ge_atTop 0] with t ht ht'
      exact (hP.isIn.toIsOver.comp _).inFrames_of_isStraight _ (fun l x => (h1 b t ht' ht l x).1)
        one_pos hQ.le_time)
    (fun b => by
      filter_upwards [eventually_ge_atTop (t₀ b), eventually_ge_atTop 0] with t ht ht' l x c hc
      exact (h1 b t ht' ht l x).2 c hc)
    (fun b t ht htb l' l'' => (h b t htb l' l'').isJoinedAt_lengthened ht hc hr hS hS'
      ((n b).isReindexed_leftEnds.isCylindricalAfter (hP' b).isCylindricalAfter)
      ((n b).isReindexed_rightEnds.isCylindricalAfter (hP'' b).isCylindricalAfter))
    hP₁ hU₁ hU₁' hg₁ h₁ he hℱ hΛ x y
  exact h3.mono fun t ht => ht.trans (congrArg _ (congrArg₂ (· + ·) (signedSum_unit _ _ _ _)
    (congrArg _ ((signedSum_unit _ _ _ _).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)))))

end Passage

end FurtherProofs.Orbifold
