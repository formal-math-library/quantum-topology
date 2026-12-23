/-
Discs in the inner ball by sheets in the covering of the exterior.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.LabelCount
import Canon.Lemmas.Knot.AlexanderOne.Chain.System
import Canon.Lemmas.Knot.AlexanderOne.Chain.Tube
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveData
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ExteriorSheets

/-!
# Discs against spheres of chains by sheets

Maps into the ball below the pushed surface lift with the constant zero potential.  When a disc
there meets the core of a chain only at branch points, its common points with small push-offs
have the potential of the branches, so that sheet numbers of the lifts are counts of signs in
four-space by the levels of the walk.

## Main results

* `Knot.AlexanderOne.CutData.continuous_mk_zero_of_norm_lt`
* `Knot.AlexanderOne.CutData.OffsetData.eventually_sheetNumber_disc`
-/

open Set Metric Filter Topology TopManifold Multiplicative
open scoped Manifold ContDiff
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior exteriorCharts isManifold_one_exterior
  exteriorOrientation)

open Knot.AlexanderOne.Chain (WalkSteps branchLabel)
open VanKampen (IsSideTransport)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}
  {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}
  {τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ)}

/-- A map to the ball below the pushed surface lifts with potential zero. -/
theorem continuous_mk_zero_of_norm_lt (hτ : IsSideTransport D.sideCollar D.offTrace τ)
    {A : Type} [TopologicalSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, exterior D.ballCompl ρ))
    (h : ∀ a, ‖(f a : EuclideanSpace ℝ (Fin 4))‖ < 1 - D.level) :
    Continuous fun a => (⟨f a, ofAdd (0 : ℤ)⟩ : (τ.comap (D.toPushed (ρ := ρ))).Cover) :=
  PathTransport.Cover.continuous_mk_potential f.continuous fun α => by
    rw [D.map_eq_one_of_norm_lt hτ (α.map f.continuous) fun t => h (α t)]
    simp

namespace OffsetData

variable (C₀ : D.OffsetData) {P : WalkSteps (Option (Fin D.genus ⊕ Fin D.genus))}
  (M : P.Movies C₀.curve (fun x t => D.normal (C₀.curve x t)) C₀.width)
  {hinj : ∀ y s t, C₀.curve y s = C₀.curve y t → (s : Real.Angle) = t}
  {hoff : ∀ y y' t t' s s', |s| ≤ C₀.width → |s'| ≤ C₀.width →
    C₀.curve y t + s • D.normal (C₀.curve y t) = C₀.curve y' t' + s' • D.normal (C₀.curve y' t') →
      s = s' ∧ C₀.curve y t = C₀.curve y' t'}
  {m A τ₀ : ℝ} {hA : 0 < A} {hT : 0 ≤ τ₀}
  {j : Fin P.count} {L : Fin (P.length j + 1) → ℤ}
  {σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → ℤ}

/-- Near zero the potential of a push-off agrees with that of the core at common points with a
compact space that meets the core only at branch points. -/
theorem eventually_potential_meet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {φ : X → EuclideanSpace ℝ (Fin 4)} (hφ : Continuous φ) (hσc : Continuous σ) (hσ0 : σ 0 = 0)
    (hn : ∀ (a : Fin (P.length j) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
          (M.system hinj hoff m hA hT).branchPoint (⟨j, a.1⟩, a.2) c t),
        n (w.2, w.1) = -branchLabel L a)
    (hmeet : ∀ x u, φ x = ((M.system hinj hoff m hA hT).chain j).depthMap (u, 0) →
      ∃ (a : Fin (P.length j) × Bool) (c t : ℝ), |c| ≤ 3 / 4 ∧
        (M.system hinj hoff m hA hT).branchPoint (⟨j, a.1⟩, a.2) c t = u) :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ (x : X)
      (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        φ x = ((M.system hinj hoff m hA hT).chain j).depthMap (u, σ v) →
          n (u, v) = n (u, 0) := by
  set Q := (M.system hinj hoff m hA hT).chain j
  have hQ : Continuous fun w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      EuclideanSpace ℝ (Fin 2) => Q.depthMap w := Q.contMDiff_depthMap.continuous
  suffices h : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ q ∈ (univ : Set
      (X × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      φ q.1 = Q.depthMap (q.2, σ v) → n (q.2, v) = n (q.2, 0) from
    h.mono fun v hv x u => hv (x, u) trivial
  refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
  by_cases hq : φ q.1 = Q.depthMap (q.2, 0)
  · obtain ⟨a, c, t, hc, hu⟩ := hmeet q.1 q.2 hq
    have hev := hn a c t hc
    rw [hu] at hev
    have h1 : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ×
        (X × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => (w.1, w.2.2)) (𝓝 (0, q)) (𝓝 (0, q.2)) :=
      (continuous_fst.prodMk continuous_snd.snd).tendsto _
    have h2 : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ×
        (X × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => ((0 : EuclideanSpace ℝ (Fin 2)), w.2.2))
        (𝓝 (0, q)) (𝓝 (0, q.2)) :=
      (continuous_const.prodMk continuous_snd.snd).tendsto _
    filter_upwards [h1.eventually hev, h2.eventually hev] with w hw1 hw2 _
    exact hw1.trans hw2.symm
  · have hne : ∀ᶠ w : EuclideanSpace ℝ (Fin 2) × (X × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) in
        𝓝 (0, q), φ w.2.1 ≠ Q.depthMap (w.2.2, σ w.1) :=
      (((hφ.comp continuous_snd.fst).prodMk (hQ.comp (continuous_snd.snd.prodMk
        (hσc.comp continuous_fst)))).continuousAt
          (x := ((0 : EuclideanSpace ℝ (Fin 2)), q))).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds
          (show (φ q.1, Q.depthMap (q.2, σ 0)) ∈ (diagonal _)ᶜ by rw [hσ0]; exact hq))
    exact hne.mono fun w hw h => absurd h hw

variable (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)

/-- **A disc against push-offs, by sheets.**  With the zero potential on the disc the sheet number
at `k` is the sum of the signs in four-space of the common points whose core label is `k`. -/
theorem eventually_sheetNumber_disc :
    letI := exteriorCharts hρ hd D.isOpen_ballCompl
    haveI := Manifold.SubdomainChart.isManifold
      (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
    haveI := isManifold_one_exterior hρ hd D.isOpen_ballCompl
    ∀ (g : Manifold.FramedImmersedSphere (exterior D.ballCompl ρ))
      (f : EuclideanSpace ℝ (Fin 2) → exterior D.ballCompl ρ)
      (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4)) (c : ℤ → ℤ),
      MDifferentiable (𝓡 2) (𝓡∂ 4) f → ContinuousOn φ (closedBall 0 1) →
      Continuous σ → (∀ v, σ v = 0 ↔ v = 0) →
      (∀ x, (f x : EuclideanSpace ℝ (Fin 4)) = φ (OpenPartialHomeomorph.univUnitBall x)) →
      (∀ u v, (g.toFun (u, v) : EuclideanSpace ℝ (Fin 4)) =
        ((M.system hinj hoff m hA hT).chain j).depthMap (u, σ v)) →
      (∀ (a : Fin (P.length j) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
        ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
            (M.system hinj hoff m hA hT).branchPoint (⟨j, a.1⟩, a.2) c t),
          n (w.2, w.1) = -branchLabel L a) →
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ u,
        φ x = ((M.system hinj hoff m hA hT).chain j).depthMap (u, 0) →
          ∃ (a : Fin (P.length j) × Bool) (c t : ℝ), |c| ≤ 3 / 4 ∧
            (M.system hinj hoff m hA hT).branchPoint (⟨j, a.1⟩, a.2) c t = u) →
      (∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
        (∀ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          φ (OpenPartialHomeomorph.univUnitBall q.1) =
            ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, v) →
          Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
            (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
            (fun x => φ (OpenPartialHomeomorph.univUnitBall x))
            (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, v)) q.1 q.2 ≠ 0) ∧
        ∀ k : ℤ, (∑ᶠ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          if -n (q.2, 0) = k then
            Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
              (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
              (fun x => φ (OpenPartialHomeomorph.univUnitBall x))
              (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, v)) q.1 q.2
          else 0) = c k) →
      ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
        Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) f (g.pushoff v) ∧
          ∀ k : ℤ, DiscEmbedding.sheetNumber (Manifold.Orientation.euclidean 2)
            (Manifold.sphereOrientation 2) (exteriorOrientation hρ hd D.isOpen_ballCompl)
            f (g.pushoff v)
            (fun x => (⟨f x, ofAdd (0 : ℤ)⟩ : (τ.comap (D.toPushed (ρ := ρ))).Cover))
            (fun u => ⟨g.toFun (u, v), ofAdd (n (u, v))⟩) (ofAdd k) = c k := by
  let _ := exteriorCharts hρ hd D.isOpen_ballCompl
  have := Manifold.SubdomainChart.isManifold (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := isManifold_one_exterior hρ hd D.isOpen_ballCompl
  intro g f φ c hf hφ hσc hσ0 hfφ hgQ hn hmeet hcount
  have hball : ∀ x : EuclideanSpace ℝ (Fin 2),
      OpenPartialHomeomorph.univUnitBall x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x => ball_subset_closedBall
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))
  have hdiff : ∀ w, MDifferentiable (𝓡 2) (𝓡∂ 4) fun u => g.toFun (u, w) := fun w =>
    (g.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  have hpot := eventually_potential_meet C₀ M
    (X := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) hφ.domRestrict hσc ((hσ0 0).2 rfl) hn
    fun x u => hmeet x x.2 u
  have hσt : Tendsto σ (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((hσc.tendsto' 0 0 ((hσ0 0).2 rfl))).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun v hv h => hv ((hσ0 v).1 h)⟩
  filter_upwards [hσt.eventually hcount, nhdsWithin_le_nhds hpot] with v ⟨hsign, hsum⟩ hv
  have hfv : Subtype.val ∘ f = fun x => φ (OpenPartialHomeomorph.univUnitBall x) := funext hfφ
  have hgv : Subtype.val ∘ (fun u => g.toFun (u, v)) =
      fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, σ v) :=
    funext fun u => hgQ u v
  refine ⟨fun a b hab => ?_, fun k => ?_⟩
  · have h := (congrFun hfv a).symm.trans ((congrArg Subtype.val hab).trans (congrFun hgv b))
    have hne := hsign (a, b) h
    rw [← hfv, ← hgv, ← Rim.intersectionSign_exteriorOrientation hρ hd D.isOpen_ballCompl
      (hf a) (hdiff v b), Manifold.intersectionSign_ne_zero_iff] at hne
    exact hne.2.2
  · refine (D.sheetNumber_exterior hρ hd (fun _ => 0) (fun u => n (u, v)) k hf
      (hdiff v)).trans ?_
    show (∑ᶠ q : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      if 0 - n (q.2, v) = k then
        Manifold.intersectionSign (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2)
          (Manifold.Orientation.euclidean 4) (Subtype.val ∘ f)
          (Subtype.val ∘ fun u => g.toFun (u, v)) q.1 q.2 else 0) = c k
    rw [hfv, hgv, ← hsum k]
    refine finsum_congr fun q => ?_
    by_cases hq : φ (OpenPartialHomeomorph.univUnitBall q.1) =
        ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, σ v)
    · rw [hv ⟨_, hball q.1⟩ q.2 hq]
      exact if_congr (by omega) rfl rfl
    · have hz : Manifold.intersectionSign (Manifold.Orientation.euclidean 2)
          (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
          (fun x => φ (OpenPartialHomeomorph.univUnitBall x))
          (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, σ v)) q.1 q.2 = 0 :=
        Manifold.intersectionSign_of_ne hq
      simp [hz]

end OffsetData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
