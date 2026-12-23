/-
Tubes with constant solutions, for finitely many terms on the slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.PlainHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeLevel

/-!
# Plain tubes

A tube without insertions has data whose solutions of the smallest index are the constant paths of
critical points, which are their own limits on the neck.  For finitely many terms on the slices the
terms may be switched off in the same gap.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.hasRegularLimit`: constant solutions.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_forall_isRegular`: plain tubes.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {o₁ : Manifold.Orientation (𝓡 3) N} {g : OrientedFrame o₁} {B : N → Matrix (Fin 4) (Fin 4) ℝ}
  {b : N → ℍ[ℝ]} {φ : ℤˣ → M → N} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {ϑ : Type} [Fintype ϑ]

/-- **Constant solutions** are their own limits. -/
theorem hasRegularLimit (h : R.IsTube f.toFun A c φ τ j)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y) {x : Fin 3 → M → ℍ[ℝ]}
    {Y : Fin 3 → N → ℍ[ℝ]} (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x i y)
    {X : Fin 4 → R.toPiece → ℍ[ℝ]} (hXx : ∀ t, IsConstantAt A j X x t)
    {P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {ι : Type*} [Fintype ι] [IsEmpty ι]
    {C : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {p : ι → R.toPiece}
    (hX : IsSolution R.toPiece.isLocalFrameOn P X) (hK : ∃ K, ∀ i x, ‖X i x‖ ≤ K)
    (hgap : ∃ K, HasGap (I := 𝓡 4) R.toPiece.frame pairTwist X K)
    (hreg : IsRegularInsertion R.toPiece.isLocalFrameOn P C X p) (r : ℝ≥0) :
    (R.later r).HasRegularLimit P C Y X X p := by
  have h1 : ∀ t, 0 < t → IsConstantAt B (R.later r).neck X Y t := fun t ht z => by
    obtain ⟨s, y, rfl⟩ := h.exists_eq z
    have h2 : ∀ i, productForm B (R.later r).neck X i (t, φ s y) =
        -((s : ℤ) : ℝ) • productForm A j X i (-((s : ℤ) : ℝ) * (t + 2 + r + 2), y) := fun i => by
      rw [← h.productForm_neck hB X (by positivity), productForm, later_neck]
      rfl
    refine ⟨by rw [h2, (hXx _ y).1, smul_zero], fun i => by rw [h2, (hXx _ y).2, hY]⟩
  have h0 : toForm (X - X) = 0 := by
    ext y i : 2
    simp
  refine ⟨⟨hX, hK, hgap, ⟨hX.isConnection, fun i y _ => hX.selfDualCurvature_add i y, ?_,
    0, fun y _ => ?_⟩, isEmptyElim, Subsingleton.elim _ _, hreg⟩, ⟨1, one_pos, 0, fun z hz i => ?_⟩,
    fun t ht => h1 t (one_pos.trans_le ht)⟩
  · rw [h0, indicator_zero']
    exact MeasureTheory.MemLp.zero
  · rw [h0, Pi.zero_apply, norm_zero]
    rfl
  · have hz0 : 0 < (R.later r).neckTime z := one_pos.trans_le hz
    obtain ⟨y, hy⟩ := (R.later r).isProductEnd.exists_eq hz0
    have hy' : (R.later r).neck.symm z = ((R.later r).neckTime z, y) := by
      conv_lhs => rw [← hy, (R.later r).neck.left_inv
        ((R.later r).isProductEnd.mem_source (p := ((R.later r).neckTime z, y)) hz0)]
    have h2 := (R.later r).isProductEnd.isProductPart.apply_eq_of_isConstantAt (h1 _ hz0) y i
    rw [hy] at h2
    rw [hy', h2, sub_self, norm_zero, zero_mul]

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {κ : Type} [Fintype κ]
  {D : Type*} [Finite D] {T : D → NeckTerm f.isFrame κ} {V : Set M}
  {ht : IsTwist f.toFun pairTwist}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

/-- **Plain tubes** for finitely many terms, which are switched off in the same gap: their solutions
are the constant paths `X d k` of the critical points. -/
theorem exists_forall_isRegular (h : R.IsTube f.toFun A c φ τ j) (ht₁ : IsTwist g.toFun pairTwist)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hT : ∀ d, (T d).term.IsFlatSystem (T d).point (T d).level) (hTr : ∀ d, (T d).IsRegular ht V K₀)
    (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) :
    ∃ (ρ : ℝ → ℝ) (P : D → Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
      (X : D → κ → Fin 4 → R.toPiece → ℍ[ℝ]), (∀ d, (P d).IsProductTerm (T d).term A j ρ) ∧
      (∀ d k, IsConnection (𝓡 4) pairTwist (X d k) ∧ ∀ t, IsConstantAt A j (X d k)
        ((T d).point k) t) ∧
      ∀ d r, (R.netPiece (ϑ := ϑ) (l := []) g.isFrame φ (P d) default (fun k _ => k)
        (fun k => (X d k, isEmptyElim)) (X d) 1).IsRegular r (fun s => -s) (fun _ => T d) V 0 := by
  classical
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  choose S' Y hS' hY g1 g2 g3 using fun d => NeckTerm.exists_copies (σ := fun s => -s) (ht₁ := ht₁)
    (T := fun _ => T d) (fun s => by simpa only [hneg] using hφ s) h.bijective_slices fun _ => hTr d
  have h4 : ∀ s y, φ s y ∈ ⋃ s, φ s '' V ↔ y ∈ V := fun s y => by
    refine ⟨fun hy => ?_, fun hy => mem_iUnion.2 ⟨s, y, hy, rfl⟩⟩
    obtain ⟨s', y', hy, hy'⟩ := mem_iUnion.1 hy
    obtain ⟨-, h4⟩ := Sigma.mk.inj_iff.1 (h.bijective_slices.1 (a₁ := ⟨s', y'⟩) (a₂ := ⟨s, y⟩) hy')
    exact eq_of_heq h4 ▸ hy
  have h1 := g1
  have h2 := g2
  have h3 := g3
  simp only [← hneg] at h1 h2 h3
  choose X hX a ha H using fun d => h.exists_isRegularData (hg := g.isFrame) (κ' := ℤˣ → κ)
    (p := fun k => k) (l := fun k => ∑ s, (((-s : ℤˣ) : ℤ) : ℝ) * (T d).level (k s)) (a₀ := 0) hB hφ
    (hT d) ht h.exists_eq (h3 d) fun k => by
      rw [UnitsInt.univ, Finset.sum_pair (by decide)]
      push_cast
      ring
  obtain ⟨a₀, ha₀, haa⟩ : ∃ a₀ > 0, ∀ d, a₀ ≤ a d := by
    obtain ⟨s, hs, hsr⟩ := Pi.exists_forall_pos_add_lt ha
    exact ⟨s, hs, fun l => by simpa using (hsr l).le⟩
  choose P hP _ hC using fun d => h.exists_isCountData (ϑ := ϑ) hB (hTr d).isLoopSum hV hVG h4
    (fun _ y => by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial) (h1 d) (h2 d) (lt_min ha₀ one_pos) (min_le_right _ _)
  have hc : ∀ x : R.toPiece, ∃ z, R.neck (1, z) ∈ connectedComponent x := fun x => by
    obtain ⟨y, hy⟩ := h.isProductPart.exists_eq (mem_univ (τ x))
    obtain ⟨z⟩ := ‹ConnectedSpace M›.toNonempty
    refine ⟨φ (-1) z, ?_⟩
    rw [h.neck_eq (-1) 1 z one_pos]
    exact (isPreconnected_range h.isProductPart.continuous_line).subset_connectedComponent
      (hy ▸ mem_range_self _) (mem_range_self _)
  refine ⟨gapCut (min a₀ 1), P, X, hP, hX, fun d r => ?_⟩
  obtain ⟨h5, h6⟩ := H d _ (P d) ((isGap_gapCut (lt_min ha₀ one_pos)).mono
    ((min_le_left _ _).trans (haa d))) (hP d) (default : Insertions R.toPiece.frame (Fin 2 → ℤˣ)
      (Fin ([] : List (Place R.toPiece)).length) ϑ ℂ)
  replace h5 := h5 r (S' d) _ (hC d r default)
  rw [← isSolutionSystem_later (b := r)] at h6
  refine ⟨S' d, Y d, ⟨g1 d, g2 d, g3 d⟩, ⟨ht₁, hS' d⟩, hY d, h5, fun hk _ => congrFun hk 1, ?_,
    fun _ => one_mem _, fun k => ?_⟩
  · convert h6 using 2 with k
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hk
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨k', rfl, rfl⟩
        exact Prod.ext rfl (Subsingleton.elim _ _)
      · rintro rfl
        refine ⟨k 1, funext fun s => ?_, Prod.ext rfl (Subsingleton.elim _ _)⟩
        rcases Int.units_eq_one_or s with rfl | rfl
        exacts [rfl, hk]
    · refine iff_of_false (fun ⟨k', hk', _⟩ => hk ?_) (Finset.notMem_empty _)
      rw [← hk']
  · obtain ⟨b, hb⟩ : ∃ b : ℝ, 2 * b + ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * (T d).level k - 0 =
      2 * (Fintype.card (Fin ([] : List (Place R.toPiece)).length) : ℝ) :=
      ⟨-(∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * (T d).level k) / 2, by simp⟩
    have hz := (h6 (fun _ => k) b hb).1 (X d k, isEmptyElim) (by
      dsimp only
      rw [if_pos rfl]
      exact Finset.mem_singleton.2 (Prod.ext rfl (Subsingleton.elim _ _)))
    have hreg := h5.isRegularInsertion (by simpa using hb) hz
    obtain ⟨w, hw, ξ, E, hXE, hE⟩ := exists_hasRegularLimit (L := R.later r)
      (h5.isCountData.isQuietHalf ht₁ (hY d).isQuietSystem fun U hU =>
        exists_one_lt_endTime_later hc r hU) h5.isCountData.isAdmissible hz hreg
    obtain ⟨K, hK⟩ := hE.isRegularToward.exists_hasGap
    obtain ⟨u, hu, hu'⟩ := hXE.symm
    have h7 := (isSignedField_of_mem_gaugeGroup R.toPiece.isTwist.ne_zero hu univ).hasGap
      R.toPiece.isTwist hK
    rw [signedTransform_of_mem_gaugeGroup hu, hu'] at h7
    have h8 := h.hasRegularLimit hB (h3 d fun _ => k) (hX d k).2 hz.1 hz.2.1 ⟨K, h7⟩ hreg r
    rw [← gaugeTransform_one (e := g.toFun) (Y d fun _ => k)] at h8
    exact h8

end FurtherProofs.PropertyP.TwistedHalf.IsTube
