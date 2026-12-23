/-
The spheres of chains by sheets in the covering of the exterior.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Counting
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ChainInput
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ChainPotential
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ExteriorSheets
import Canon.Manifold.ImmersedSurface

/-!
# The spheres of chains by sheets

Framed spheres in the exterior that read chains over walks on the curves of the compression data
lift to the covering, near every point of a branch to minus the level of the walk.  When the walks
are isotropic, every sheet number of a core with a small push-off is zero, and so is the sum of
the signs of the double points of a lifted core.

## Main results

* `Knot.AlexanderOne.CutData.OffsetData.exists_branch_potential`
* `Knot.AlexanderOne.CutData.OffsetData.eventually_sheetNumber_spheres`
* `Knot.AlexanderOne.CutData.OffsetData.finsum_doublePoints_sphere`
-/

open Set Metric Filter Topology TopManifold Multiplicative
open scoped Manifold ContDiff LaurentPolynomial
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim exterior exteriorCharts isManifold_one_exterior
  exteriorOrientation)

open Knot.AlexanderOne.Chain (MovieChain WalkSteps branchLabel chainForm)
open LaurentPolynomial (C T)
open VanKampen (IsSideTransport)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}
  {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}
  {τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ)}

/-- The trace is closed in four-space. -/
theorem isClosed_image_surfaceTrace (D : CutData K) :
    IsClosed (Subtype.val '' D.surfaceTrace) :=
  (isClosed_closedBall.isClosedEmbedding_subtypeVal).isClosedMap _
    (isClosed_pushTrace D.isPushDepth (isCompact_stereoInv_image D.isSeifert))

namespace OffsetData

variable (C₀ : D.OffsetData)

/-- **Lifts of the spheres.**  Below some bound of the shifts: on a thickened map that reads a
chain over a walk some potential is near every branch point minus the level of the branch. -/
theorem exists_branch_potential :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ C₀.width ∧ ∀ {τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ)},
      IsSideTransport D.sideCollar D.offTrace τ →
      ∀ {P : WalkSteps (Option (Fin D.genus ⊕ Fin D.genus))}
        (M : P.Movies C₀.curve (fun x t => D.normal (C₀.curve x t)) C₀.width) {hinj hoff}
        {m A τ₀ : ℝ} {hA : 0 < A}
        {hT : 0 ≤ τ₀} (i : Fin P.count) (L : Fin (P.length i + 1) → ℤ),
      (∀ p, L p.succ = L p.castSucc + P.sign i p) → (∀ p, M.shift ⟨i, p⟩ ≤ δ) →
      A < m → m + A < C₀.floor → 1 - D.level < m + A + τ₀ →
      ∀ {σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}, σ 0 = 0 →
      ∀ {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))} (F : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
          exterior D.ballCompl ρ)),
      (∀ u v, (F (u, v) : EuclideanSpace ℝ (Fin 4)) =
        ((M.system hinj hoff m hA hT).chain i).depthMap (u, σ v)) →
      ∃ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → ℤ,
        (Continuous fun q => (⟨F q, ofAdd (n q)⟩ : (τ.comap (D.toPushed (ρ := ρ))).Cover)) ∧
        ∀ (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
          ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
              (M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
            n (w.2, w.1) = -branchLabel L a := by
  obtain ⟨δ, hδ, hδw, hpot⟩ := C₀.exists_potential_chain
  refine ⟨δ, hδ, hδw, ?_⟩
  intro τ hτ P M hinj hoff m A τ₀ hA hT i L hL hshift hAm hfloor htop σ hσ ρ F hF
  set S := M.system hinj hoff m hA hT with hS
  have hf : Continuous fun u => F (u, 0) :=
    F.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨n, hn, hoffT, hnp⟩ := hpot hτ (S.chain i) (P.label i) (P.sign i)
    (fun p => M.shift ⟨i, p⟩) L (P.sign_eq i) (fun p => ⟨M.shift_pos _, hshift p⟩) hL
    (fun p => M.curve_zero _) (fun p => M.field_zero _) hAm hfloor
    (fun p => show 1 - D.level < m + A + (τ₀ + M.shift ⟨i, p⟩) by
      linarith [M.shift_pos ⟨i, p⟩])
    hf (fun u => by rw [hF, hσ]; rfl)
  obtain ⟨n', hseg, hn'⟩ := D.exists_potential_tube hτ F (n := n) fun {a a'} α => by
    rw [← hnp α]
    exact congrArg (τ.comap D.toPushed).toFun (Path.ext (funext fun _ => rfl))
  have : LocallyPathConnectedSpace
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners ((𝓡 2).prod (𝓡 2)) _
  refine ⟨n', PathTransport.Cover.continuous_mk_potential F.continuous fun α => hn' α,
    fun a c t hc => ?_⟩
  have hev := S.eventually_topsBelow_branchPoint (⟨i, a.1⟩, a.2) hc t
  set u₀ := S.branchPoint (⟨i, a.1⟩, a.2) c t with hu₀
  -- near the branch point the fibre segments miss the trace
  have hmiss : ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), u₀), ∀ s ∈ Icc (0 : ℝ) 1,
      (F (w.2, s • w.1) : EuclideanSpace ℝ (Fin 4)) ∉ Subtype.val '' D.surfaceTrace := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    refine (((continuous_subtype_val.comp F.continuous).comp
      (continuous_fst.snd.prodMk (continuous_snd.smul continuous_fst.fst))).continuousAt
        (x := ((((0 : EuclideanSpace ℝ (Fin 2)), u₀)), s))).eventually
      (D.isClosed_image_surfaceTrace.isOpen_compl.mem_nhds ?_)
    show (F (u₀, s • (0 : EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 4)) ∉ _
    rw [smul_zero]
    exact hoffT u₀ hev.self_of_nhds.1
  filter_upwards [(continuous_snd.tendsto ((0 : EuclideanSpace ℝ (Fin 2)), u₀)).eventually hev,
    hmiss] with w hw hs
  rw [hseg _ _ hs, hn _ hw.1, hw.2, branchLabel]
  split_ifs <;> rfl

variable {P : WalkSteps (Option (Fin D.genus ⊕ Fin D.genus))}
  (M : P.Movies C₀.curve (fun x t => D.normal (C₀.curve x t)) C₀.width)
  {hinj : ∀ y s t, C₀.curve y s = C₀.curve y t → (s : Real.Angle) = t}
  {hoff : ∀ y y' t t' s s', |s| ≤ C₀.width → |s'| ≤ C₀.width →
    C₀.curve y t + s • D.normal (C₀.curve y t) = C₀.curve y' t' + s' • D.normal (C₀.curve y' t') →
      s = s' ∧ C₀.curve y t = C₀.curve y' t'}
  {m A τ₀ : ℝ} {hA : 0 < A} {hT : 0 ≤ τ₀} {L : ∀ i, Fin (P.length i + 1) → ℤ}
  {σ : Fin P.count → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {n : Fin P.count → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → ℤ}

/-- The label of the cores of potentials as in `exists_branch_potential`. -/
theorem eventually_label
    (hn : ∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
          (M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
        n i (w.2, w.1) = -branchLabel (L i) a)
    (i : Fin P.count) (a : Fin (P.length i) × Bool) (c t : ℝ) (hc : |c| ≤ 3 / 4) :
    ∀ᶠ u in 𝓝 ((M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
      -n i (u, 0) = branchLabel (L i) a := by
  filter_upwards [((continuous_const.prodMk continuous_id).tendsto' _ _ rfl).eventually
    (hn i a c t hc)] with u hu
  exact neg_eq_iff_eq_neg.2 hu

/-- Near zero the potential of a push-off agrees with that of the core at common points with a
core. -/
theorem eventually_potential_pushoff (hAm : A < m)
    (hn : ∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
          (M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
        n i (w.2, w.1) = -branchLabel (L i) a)
    (hσc : ∀ i, Continuous (σ i)) (hσ0 : ∀ i v, σ i v = 0 ↔ v = 0) (i j : Fin P.count) :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        v ≠ 0 → ((M.system hinj hoff m hA hT).chain i).depthMap (q.1, 0) =
          ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, σ j v) →
        n j (q.2, v) = n j (q.2, 0) := by
  set S := M.system hinj hoff m hA hT with hS
  suffices h : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ q ∈ (univ : Set
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      v ≠ 0 → (S.chain i).depthMap (q.1, 0) = (S.chain j).depthMap (q.2, σ j v) →
        n j (q.2, v) = n j (q.2, 0) from h.mono fun v hv q => hv q trivial
  refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
  by_cases hq : (S.chain i).point (q.1, 0) ≠ (S.chain j).point (q.2, 0) ∨ i = j ∧ q.1 = q.2
  · have hm : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (σ j w.1, w.2)) (𝓝 (0, q)) (𝓝 (0, q)) :=
      (((hσc j).comp continuous_fst).prodMk continuous_snd).tendsto' _ _
        (by simp [(hσ0 j 0).2 rfl])
    filter_upwards [hm.eventually (S.eventually_depthMap_ne (fun _ => hAm) i j q hq)] with w hw hv h
    exact absurd h (hw fun h0 => hv ((hσ0 j _).1 h0))
  obtain ⟨hq, hd⟩ := not_or.1 hq
  obtain ⟨B, B', x, hx, -, hBj, -, hu'⟩ :=
    S.exists_crossing_of_point_eq (not_not.1 hq) (not_and_or.1 hd)
  subst hBj
  have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.1.1.1], by linarith [hx.1.1.2]⟩
  obtain ⟨⟨⟨j', p⟩, d⟩, rfl⟩ : ∃ B'', B'' = B' := ⟨B', rfl⟩
  have hev := hn j' (p, d) x.1 x.2.2 habs
  rw [hu'] at hev
  have h1 : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (w.1, w.2.2)) (𝓝 (0, q)) (𝓝 (0, q.2)) :=
    (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have h2 : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => ((0 : EuclideanSpace ℝ (Fin 2)), w.2.2))
      (𝓝 (0, q)) (𝓝 (0, q.2)) :=
    (continuous_const.prodMk continuous_snd.snd).tendsto _
  filter_upwards [h1.eventually hev, h2.eventually hev] with w hw1 hw2 _ _
  exact hw1.trans hw2.symm

variable (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
  (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)

/-- **Cores against push-offs, by sheets.**  For small nonzero vectors they are transverse and
all sheet numbers vanish when the walks are isotropic. -/
theorem eventually_sheetNumber_spheres :
    letI := exteriorCharts hρ hd D.isOpen_ballCompl
    haveI := Manifold.SubdomainChart.isManifold
      (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
    haveI := isManifold_one_exterior hρ hd D.isOpen_ballCompl
    ∀ (g : Fin P.count → Manifold.FramedImmersedSphere (exterior D.ballCompl ρ)),
      (M.system hinj hoff m hA hT).IsGeneric → A < m →
      (∀ i p, L i p.succ = L i p.castSucc + P.sign i p) →
      (∀ i j, ∑ p, ∑ q, C (P.sign i p * P.sign j q) *
        T (min (L i p.castSucc) (L i p.succ) - min (L j q.castSucc) (L j q.succ)) *
          chainForm D.linking (P.label i p) (P.label j q) = 0) →
      (∀ i, Continuous (σ i)) → (∀ i v, σ i v = 0 ↔ v = 0) →
      (∀ i u v, ((g i).toFun (u, v) : EuclideanSpace ℝ (Fin 4)) =
        ((M.system hinj hoff m hA hT).chain i).depthMap (u, σ i v)) →
      (∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
        ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
            (M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
          n i (w.2, w.1) = -branchLabel (L i) a) →
      ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
        Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g j).pushoff v) ∧
          ∀ x : Multiplicative ℤ, DiscEmbedding.sheetNumber (Manifold.sphereOrientation 2)
            (Manifold.sphereOrientation 2) (exteriorOrientation hρ hd D.isOpen_ballCompl)
            (g i).core ((g j).pushoff v)
            (fun u => (⟨(g i).toFun (u, 0), ofAdd (n i (u, 0))⟩ :
              (τ.comap (D.toPushed (ρ := ρ))).Cover))
            (fun u => ⟨(g j).toFun (u, v), ofAdd (n j (u, v))⟩) x = 0 := by
  let _ := exteriorCharts hρ hd D.isOpen_ballCompl
  have := Manifold.SubdomainChart.isManifold (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := isManifold_one_exterior hρ hd D.isOpen_ballCompl
  intro g hg hAm hL hiso hσc hσ0 hgQ hn i j
  have hdiff : ∀ k w, MDifferentiable (𝓡 2) (𝓡∂ 4) fun u => (g k).toFun (u, w) := fun k w =>
    ((g k).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  have hσt : Tendsto (σ j) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(((hσc j).tendsto' 0 0 ((hσ0 j 0).2 rfl))).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun v hv h => hv ((hσ0 j v).1 h)⟩
  filter_upwards [hσt.eventually (M.eventually_sheet_count_pushoff D.linking
      C₀.linking_orderedEntry hL hg hAm (lab := fun k u => -n k (u, 0))
      (C₀.eventually_label M hn) i j),
    nhdsWithin_le_nhds (C₀.eventually_potential_pushoff M hAm hn hσc hσ0 i j),
    self_mem_nhdsWithin] with v ⟨_, hsign, hsum⟩ hpot hv
  have he : ∀ (k : Fin P.count) w, Subtype.val ∘ (fun u => (g k).toFun (u, w)) =
      fun u => ((M.system hinj hoff m hA hT).chain k).depthMap (u, σ k w) := fun k w =>
    funext fun u => hgQ k u w
  have hcore := he i 0
  rw [(hσ0 i 0).2 rfl] at hcore
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · have h := (congrFun hcore a).symm.trans ((congrArg Subtype.val hab).trans (congrFun (he j v) b))
    have hne := hsign (a, b) h
    rw [← hcore, ← he j v, ← Rim.intersectionSign_exteriorOrientation hρ hd D.isOpen_ballCompl
      (hdiff i 0 a) (hdiff j v b), Manifold.intersectionSign_ne_zero_iff] at hne
    exact hne.2.2
  · obtain ⟨k, rfl⟩ := ofAdd.surjective x
    refine (D.sheetNumber_exterior hρ hd (fun u => n i (u, 0)) (fun u => n j (u, v)) k
      (hdiff i 0) (hdiff j v)).trans ?_
    show (∑ᶠ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      if n i (q.1, 0) - n j (q.2, v) = k then
        Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
          (Manifold.Orientation.euclidean 4) (Subtype.val ∘ fun u => (g i).toFun (u, 0))
          (Subtype.val ∘ fun u => (g j).toFun (u, v)) q.1 q.2 else 0) = 0
    rw [hcore, he j v]
    have h0 := hsum (-k)
    simp only [hiso, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      mul_zero] at h0
    refine Eq.trans (finsum_congr fun q => ?_) h0
    by_cases hq : ((M.system hinj hoff m hA hT).chain i).depthMap (q.1, 0) =
        ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, σ j v)
    · rw [hpot q hv hq]
      exact if_congr (by omega) rfl rfl
    · have hz : Manifold.intersectionSign (Manifold.sphereOrientation 2)
          (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
          (fun u => ((M.system hinj hoff m hA hT).chain i).depthMap (u, 0))
          (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, σ j v)) q.1 q.2 = 0 :=
        Manifold.intersectionSign_of_ne hq
      simp [hz]

/-- **The double points of a lifted core** have signs with sum zero when the walks are
isotropic. -/
theorem finsum_doublePoints_sphere :
    letI := exteriorCharts hρ hd D.isOpen_ballCompl
    haveI := Manifold.SubdomainChart.isManifold
      (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
    haveI := isManifold_one_exterior hρ hd D.isOpen_ballCompl
    ∀ (g : Fin P.count → Manifold.FramedImmersedSphere (exterior D.ballCompl ρ)),
      (M.system hinj hoff m hA hT).IsGeneric → A < m →
      (∀ i p, L i p.succ = L i p.castSucc + P.sign i p) →
      (∀ i j, ∑ p, ∑ q, C (P.sign i p * P.sign j q) *
        T (min (L i p.castSucc) (L i p.succ) - min (L j q.castSucc) (L j q.succ)) *
          chainForm D.linking (P.label i p) (P.label j q) = 0) →
      (∀ i v, σ i v = 0 ↔ v = 0) →
      (∀ i u v, ((g i).toFun (u, v) : EuclideanSpace ℝ (Fin 4)) =
        ((M.system hinj hoff m hA hT).chain i).depthMap (u, σ i v)) →
      (∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
        ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)),
            (M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
          n i (w.2, w.1) = -branchLabel (L i) a) →
      ∀ i, (∑ᶠ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        open scoped Classical in
        if q.1 ≠ q.2 ∧ (⟨(g i).toFun (q.1, 0), ofAdd (n i (q.1, 0))⟩ :
            (τ.comap (D.toPushed (ρ := ρ))).Cover) = ⟨(g i).toFun (q.2, 0), ofAdd (n i (q.2, 0))⟩
        then Manifold.intersectionSign (Manifold.sphereOrientation 2)
          (Manifold.sphereOrientation 2) (exteriorOrientation hρ hd D.isOpen_ballCompl)
          (g i).core (g i).core q.1 q.2 else 0) = 0 := by
  classical
  let _ := exteriorCharts hρ hd D.isOpen_ballCompl
  have := Manifold.SubdomainChart.isManifold (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := isManifold_one_exterior hρ hd D.isOpen_ballCompl
  intro g hg hAm hL hiso hσ0 hgQ hn i
  have hdiff : MDifferentiable (𝓡 2) (𝓡∂ 4) fun u => (g i).toFun (u, 0) :=
    ((g i).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
  obtain ⟨-, -, hsum⟩ := M.sheet_count_core D.linking C₀.linking_orderedEntry hL hg hAm
    (lab := fun k u => -n k (u, 0)) (C₀.eventually_label M hn) i i
  have h0 := hsum 0
  simp only [hiso, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    mul_zero] at h0
  have hcore : Subtype.val ∘ (g i).core =
      fun u => ((M.system hinj hoff m hA hT).chain i).depthMap (u, 0) := funext fun u => by
    show ((g i).toFun (u, 0) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hgQ, (hσ0 i 0).2 rfl]
  refine Eq.trans (finsum_congr fun q => ?_) h0
  rw [← hcore, show (g i).core = fun u => (g i).toFun (u, 0) from rfl,
    Rim.intersectionSign_exteriorOrientation hρ hd D.isOpen_ballCompl (hdiff q.1) (hdiff q.2)]
  by_cases h : (g i).toFun (q.1, 0) = (g i).toFun (q.2, 0)
  · refine if_congr ?_ rfl rfl
    simp only [PathTransport.Cover.ext_iff, h, true_and, ofAdd.apply_eq_iff_eq, ne_eq,
      not_true_eq_false, false_or]
    exact and_congr_right fun _ => by omega
  · have hz : Manifold.intersectionSign (Manifold.sphereOrientation 2)
        (Manifold.sphereOrientation 2) (Manifold.Orientation.euclidean 4)
        (Subtype.val ∘ fun u => (g i).toFun (u, 0)) (Subtype.val ∘ fun u => (g i).toFun (u, 0))
          q.1 q.2 = 0 :=
      Manifold.intersectionSign_of_ne fun he => h (Subtype.ext he)
    simp [hz]

end OffsetData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
