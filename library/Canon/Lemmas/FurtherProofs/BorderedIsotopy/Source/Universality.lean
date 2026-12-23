/-
Nearby twisted curves live on the deformed sources of the curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.Universality
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.BranchLifts
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.LevelPieces
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.RamificationBound
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Transfer

/-!
# The universality of the deformations

Let the tautological maps of embedded twisted curves converge to that of an embedded twisted curve,
the structures too, the sources having the same Euler characteristic.  Then for small parameters,
tending to zero, the sources of the late curves are homeomorphic to the source of the limit, the
projections to the strip become the deformed projections, the punctures and the boundary correspond,
and the values on the surface converge.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedApproximationOn.exists_lifts_of_pieces`: the pieces together.
* `BorderedFloer.Isotopy.IsEmbeddedApproximation.exists_punctureLifts`: the lifts on the pieces.
* `BorderedFloer.Isotopy.IsEmbeddedApproximation.exists_deformedSource`: **universality**.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι : Type*} [Fintype ι] {D : DeformationData v ι (Fin ρs.length)}

namespace IsEmbeddedApproximationOn

/-- **The pieces together.**  Lifts on the branch discs and on a piece apart from them make one
lift. -/
theorem exists_lifts_of_pieces
    (hA : IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    {r : ι → ℝ} (hr : ∀ i, 0 < r i ∧ r i < (D.cut i).rIn)
    {bb : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hbb : Tendsto bb atTop (𝓝 0))
    {δ : ℕ → Fin ρs.length → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {Ψb : ∀ (_ : ι) (n : ℕ), ℂ → Xn n}
    (hΨb : ∀ i, ∀ᶠ n in atTop, ContinuousOn (Ψb i n) (closedBall 0 (r i)) ∧
      InjOn (Ψb i n) (closedBall 0 (r i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r i),
        Ψb i n z ∉ Pmn n ∪ Ppn n ∧
          vn n (Ψb i n z) = D.value i + (z ^ D.order i + ∑ j, bb n i j * z ^ (j : ℕ)))
    (hlimb : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
      Tendsto (fun a : ℕ × ℂ => un a.1 (Ψb i a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
        (𝓝 (u ((D.disc i).symm z))))
    {K' : Set X} (hK'c : IsCompact K') (hK' : ∀ p ∈ K', ∀ i, p ∉ (D.disc i).source)
    {Ψ' : ∀ n, X → Xn n} (hΨ' : IsLift Pm Pp u D (fun n => (bb n, δ n)) Pmn Ppn un vn K' Ψ') :
    ∃ (K : Set X) (Ψ : ∀ n, X → Xn n), IsClosed K ∧ K' ⊆ K ∧ (∀ i, K ∈ 𝓝 ((D.disc i).symm 0)) ∧
      IsLift Pm Pp u D (fun n => (bb n, δ n)) Pmn Ppn un vn K Ψ ∧
      ∀ n, EqOn (Ψ n) (Ψ' n) K' := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hv := hA.isStripMap
  set b : ℕ → D.Parameter := fun n => (bb n, δ n)
  have hb : Tendsto b atTop (𝓝 0) := hbb.prodMk_nhds hδ
  set K : Option ι → Set X := fun a => a.elim K' fun i => (D.disc i).symm '' closedBall 0 (r i)
  set F : Option ι → ∀ n, X → Xn n := fun a => a.elim Ψ' fun i n p => Ψb i n (D.disc i p)
  have hsub : ∀ i, closedBall (0 : ℂ) (r i) ⊆ (D.disc i).target := fun i =>
    (closedBall_subset_closedBall ((hr i).2.le.trans (D.cut i).rIn_lt_rOut.le)).trans
      (D.closedBall_subset i)
  have hKsrc : ∀ i, ∀ p ∈ K (some i), p ∈ (D.disc i).source := by
    rintro i _ ⟨z, hz, rfl⟩
    exact (D.disc i).map_target (hsub i hz)
  have hKc : ∀ a, IsCompact (K a) := by
    rintro (_ | i)
    · exact hK'c
    · exact (isCompact_closedBall _ _).image_of_continuousOn
        ((D.disc i).continuousOn_symm.mono (hsub i))
  have hdisj : Pairwise fun a a' => Disjoint (K a) (K a') := by
    rintro (_ | i) (_ | i') hne <;> refine disjoint_left.2 fun p hp hp' => ?_
    · exact hne rfl
    · exact hK' p hp i' (hKsrc i' p hp')
    · exact hK' p hp' i (hKsrc i p hp)
    · exact disjoint_left.1 (D.disjoint fun h => hne (congrArg _ h)) (hKsrc i p hp)
        (hKsrc i' p hp')
  have hlift : ∀ a, IsLift Pm Pp u D b Pmn Ppn un vn (K a) (F a) := by
    rintro (_ | i)
    · exact hΨ'
    · exact isLift_branch hv (hr i).2 (hΨb i) (hlimb i)
  have hnE : ∀ i, ∀ p ∈ K (some i), p ∉ E := fun i p hp h =>
    D.inside i p (hKsrc i p hp) (hA.curve.punctures.2.1 (.inr h))
  have hdiff : Pairwise fun a a' => ∀ᶠ n in atTop, ∀ p ∈ K a, ∀ p' ∈ K a', F a n p ≠ F a' n p' :=
    fun a a' hne => IsLift.eventually_ne (hF := hlift a) hA.toIsApproximationOn hb (hKc a) (hKc a')
        (hlift a')
      fun p hp p' hp' hf hu => by
    rcases a with _ | i
    · rcases a' with _ | i'
      · exact hne rfl
      · exact disjoint_left.1 (hdisj hne) hp
          (eq_of_completion_eq hA.embedded hu.symm hf.symm (hnE i' p' hp') ▸ hp')
    · exact disjoint_left.1 (hdisj hne) hp
        (eq_of_completion_eq hA.embedded hu hf (hnE i p hp) ▸ hp')
  obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_isLift_iUnion hA.nonempty_source (fun a => (hKc a).isClosed)
    hdisj hlift hdiff
  refine ⟨⋃ a, K a, Ψ, isClosed_iUnion_of_finite fun a => (hKc a).isClosed,
    subset_iUnion K none, fun i => ?_, hΨ, fun n => hΨeq none n⟩
  refine mem_of_superset (((D.disc i).isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans (hsub i))).mem_nhds ⟨0, mem_ball_self (hr i).1, rfl⟩) ?_
  exact (image_mono ball_subset_closedBall).trans (subset_iUnion K (some i))

end IsEmbeddedApproximationOn

namespace IsEmbeddedApproximation

/-- **The lifts on the pieces.** On a closed neighbourhood of the centres of the discs and of the
punctures at east infinity late curves have lifts of deformed projections with converging values,
under which their punctures at east infinity are the images of those of the curve. -/
theorem exists_punctureLifts
    (hA : IsEmbeddedApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hχ : ∀ᶠ n in atTop, AlgebraicTopology.eulerCharacteristic (Xn n) =
      AlgebraicTopology.eulerCharacteristic X)
    (hord : ∀ i, 2 ≤ D.order i) {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l) :
    ∃ (b : ℕ → D.Parameter) (K : Set X) (Ψ : ∀ n, X → Xn n),
      Tendsto b atTop (𝓝 0) ∧ IsClosed K ∧ (∀ q ∈ E, K ∈ 𝓝 q) ∧
      (∀ i, K ∈ 𝓝 ((D.disc i).symm 0)) ∧ IsLift Pm Pp u D b Pmn Ppn un vn K Ψ ∧
      ∀ᶠ n in atTop, Ψ n '' E = En n := by
  classical
  have := hA.toApproximationOn.borderedRiemannSurface
  have := hA.toApproximationOn.compactSpace
  -- the discs and the levels
  obtain ⟨r, bb, Ψb, hr, hbb, hΨb, hlimb⟩ := hA.toEmbeddedApproximationOn.exists_branchLifts
    (D := D) (fun c hc => mem_closedBall_zero_iff.2
      (norm_toDisc_le (Ioo_subset_Icc_self hc))) hJ hJn hord
  have hline : ∀ l, ∀ q ∉ Pm ∪ Pp ∪ E, dist (v q) (D.centre l) < 1 → ∀ p,
      completion v Pm Pp p = completion v Pm Pp q → u p = u q → p = q := fun l q hq _ p hf hu =>
    (eq_of_completion_eq hA.embedded hu.symm hf.symm fun h => hq (.inr h)).symm
  obtain ⟨δ, K', Ψ', hδ, hK'c, hK'E, hK', hΨ', hEn⟩ := hA.exists_levelPieces hV hJ
    hA.embedded.nonempty_chords ht hcentre hsep hEt one_pos hline
    (fun σ hσ => hA.eventually_unbranched D hχ (fun i => (hr i).1) hbb hΨb hlimb hσ) hbb
  obtain ⟨K, Ψ, hK, hK'K, hKc, hΨ, heq⟩ := hA.toEmbeddedApproximationOn.exists_lifts_of_pieces hr
    hbb hδ hΨb hlimb hK'c (fun p hp => (hK' p hp).2.1) hΨ'
  exact ⟨_, K, Ψ, hbb.prodMk_nhds hδ, hK, fun q hq => mem_of_superset (hK'E q hq) hK'K, hKc, hΨ,
    hEn.mono fun n hn => (image_congr fun q hq => heq n (mem_of_mem_nhds (hK'E q hq))).trans hn⟩

/-- **Universality.** Late curves are, for small parameters of deformation tending to zero, maps
of the deformed source: homeomorphisms of the sources carry the deformed projection to their
projections, respect the punctures and the boundary, and make their values converge. -/
theorem exists_deformedSource
    (hA : IsEmbeddedApproximation H J Jn x y ρs Pm Pp E u v w Pmn Ppn En un vn)
    {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hχ : ∀ᶠ n in atTop, AlgebraicTopology.eulerCharacteristic (Xn n) =
      AlgebraicTopology.eulerCharacteristic X)
    (hord : ∀ i, 2 ≤ D.order i) {t : Fin ρs.length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    (hEt : ∀ q ∈ E, ∃ l, v q = D.centre l) :
    ∃ (b : ℕ → D.Parameter) (Φ : ∀ n, X → Xn n), Tendsto b atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧
        Φ n '' E = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = D.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  obtain ⟨b, K, Ψ, hb, hK, hKE, hKc, hΨ, hΨE⟩ :=
    hA.exists_punctureLifts hV hJ hJn hχ hord ht hcentre hsep hEt
  obtain ⟨Φ, hΦ, hlim⟩ := hA.toApproximationOn.exists_homeomorphs hb hK
    (S := E ∪ range fun i => (D.disc i).symm 0)
    (fun q hq => hq.elim (hKE q) fun ⟨i, hi⟩ => hi ▸ hKc i)
    (fun i => .inr (mem_range_self i))
    (fun q hq r hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm
      fun h => hq (.inl h)).symm) hΨ
    (hΨE.mono fun n hn => ⟨fun q hq => mem_of_mem_nhds (hKE q hq), hn⟩)
  exact ⟨b, Φ, hb, hΦ, hlim⟩

end IsEmbeddedApproximation

end BorderedFloer.Isotopy
