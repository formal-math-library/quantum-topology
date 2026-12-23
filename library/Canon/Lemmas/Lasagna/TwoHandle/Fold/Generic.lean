/-
A filling made generic over a segment of cocores.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Patch
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Shear
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Fillings in general position over a segment of cocores

Let `F` be a filling whose balls miss the discs over the segment from `a` to `b` in one handle
and whose surface is transverse to the two discs at the ends.  A small shear, cut off near the
compact part of the surface over the segment, moves `F` to a filling which over the segment is
generic: the curve of the surface over the segment is smooth and the parameter of the segment is
a Morse function on it.  The move keeps all transversality to the cocores at either end.

## Main definitions

* `Lasagna.HandleChart.TransversePoint`: transversality at one point of a handle.
* `Lasagna.HandleChart.IsGenericOver`: general position over a segment.

## Main results

* `Lasagna.HandleChart.isCompact_segment_handlePart`: the part of the surface over a segment.
* `Lasagna.HandleChart.exists_patch_cover`, `Lasagna.HandleChart.exists_perturbation`: small
  supported moves over a segment, read in finitely many patches.
* `Lasagna.HandleChart.exists_generic`: the perturbation.
* `Lasagna.HandleChart.finite_not_transversePoint`,
  `Lasagna.HandleChart.finite_not_transverseAt`: finitely many points and positions over the
  segment are not transverse.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter MeasureTheory

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]

/-- The surjective linear maps from the plane of pairs to the complex plane form an open set. -/
theorem eventually_surjective_of_surjective {D : ℝ × ℝ →L[ℝ] ℂ} (hD : Surjective D) :
    ∀ᶠ D' : ℝ × ℝ →L[ℝ] ℂ in 𝓝 D, Surjective D' := by
  let e : ℂ →L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have key : ∀ D' : ℝ × ℝ →L[ℝ] ℂ, Surjective D' ↔ (e.comp D').det ≠ 0 := fun D' => by
    rw [ContinuousLinearMap.det, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det,
      LinearMap.isUnit_iff_range_eq_top, LinearMap.range_eq_top]
    refine ⟨fun h => Complex.equivRealProdCLM.surjective.comp h, fun h w => ?_⟩
    obtain ⟨v, hv⟩ := h (e w)
    exact ⟨v, Complex.equivRealProdCLM.injective hv⟩
  have hc : Continuous fun D' : ℝ × ℝ →L[ℝ] ℂ => (e.comp D').det :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.clm_comp continuous_id)
  filter_upwards [(isOpen_ne.preimage hc).mem_nhds ((key D).1 hD)] with D' hD'
  exact (key D').2 hD'

namespace HandleChart

variable {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

omit [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- A segment of the open unit disc times the open unit disc lies in the domain. -/
theorem segment_prod_subset {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    segment ℝ a b ×ˢ ball (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 :=
  prod_mono ((convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 ha)
    (mem_ball_zero_iff.2 hb)) subset_rfl

omit [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The product of the open unit discs lies in the domain. -/
theorem ball_prod_subset : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ⊆ handleDomain :=
  prod_mono (ball_subset_ball one_le_two) subset_rfl

omit [T2Space W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- A segment of the plane is closed. -/
theorem isClosed_segment_disc (a b : ℂ) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

variable (H) in
/-- At the point `x` of the `i`-th chart the surface with positive bases `P` is transverse to the
disc `w = const` through it. -/
def TransversePoint (i : Fin m) (x : ℂ × ℂ)
    (P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)) : Prop :=
  ∀ Q ∈ P, Q.1.proj = H i x →
    Submodule.span ℝ ({Q.1.snd, Q.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) ⊔
      Submodule.span ℝ (range fun v : ℂ =>
        ((H.push i x (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤

variable (H) in
/-- Over the segment from `a` to `b` in the `i`-th handle the surface is in general position:
every point lies in a patch whose first coordinate meets the segment generically there. -/
def IsGenericOver (i : Fin m) (a b : ℂ) (S : Surface (𝓡∂ 4) W) : Prop :=
  ∀ x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i x ∈ S.carrier →
    ∃ O f p, H.IsPatch i S O f ∧ p ∈ O ∧ f p = x ∧ IsNondegenerateAt a b f p

omit [T2Space W] in
/-- A disc is transverse if all its points are. -/
theorem transverseAt_iff_transversePoint {i : Fin m} {w : ℂ}
    {P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)} :
    H.TransverseAt i w P ↔ ∀ z : ℂ, ‖z‖ < 1 → H.TransversePoint i (w, z) P :=
  ⟨fun h z hz Q hQ e => h Q hQ z hz e, fun h Q hQ z hz e => h z hz Q hQ e⟩

omit [T2Space W] in
/-- **A compact set of interior points over a closed part of the disc**: it is the compact set
less the open 0-handle and the charts away from that part. -/
theorem isCompact_prod_handlePart (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (i : Fin m) {X : Set W} (hX : IsCompact X) (hXi : ∀ x ∈ X, (𝓡∂ 4).IsInteriorPoint x)
    {D : Set ℂ} (hD : IsClosed D) (hD1 : D ⊆ closedBall 0 1) :
    IsCompact (D ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i X) := by
  classical
  have hS : D ×ˢ ball (0 : ℂ) 1 ⊆ handleDomain :=
    prod_mono (hD1.trans (closedBall_subset_ball one_lt_two)) subset_rfl
  let U : Set W := g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1 ∪
    ⋃ j, H j '' (handleDomain \ if j = i then D ×ˢ univ else ∅)
  have hU : IsOpen U := hg.union (isOpen_iUnion fun j => H.isOpen_image j
    (isOpen_domain.sdiff (by split_ifs <;> [exact hD.prod isClosed_univ; exact isClosed_empty]))
    sdiff_subset)
  have hK : H i '' (D ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i X) = X \ U := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw, hz⟩, hd, hc⟩, rfl⟩
      refine ⟨hc, ?_⟩
      rintro (h | h)
      · exact H.notMem_ball' i w z (mem_closedBall_zero_iff.1 (hD1 hw))
          (mem_ball_zero_iff.1 hz) h
      · obtain ⟨j, q, ⟨hq, hq'⟩, e⟩ := mem_iUnion.1 h
        obtain ⟨rfl, rfl⟩ := H.injective' j i q hq (w, z) hd e
        exact hq' (by rw [if_pos rfl]; exact (Set.mk_mem_prod hw (mem_univ z)))
    · rintro x ⟨hc, hx⟩
      rcases H.exists_of_isInteriorPoint' x (hXi x hc) with h | ⟨j, q, hq, rfl⟩
      · exact absurd (Or.inl h) hx
      by_cases hji : j = i
      · subst hji
        refine ⟨q, ⟨⟨?_, hq.2⟩, hq, hc⟩, rfl⟩
        by_contra hq1
        exact hx (Or.inr (mem_iUnion.2 ⟨j, q, ⟨hq, by simp [hq1]⟩, rfl⟩))
      · exact (hx (Or.inr (mem_iUnion.2 ⟨j, q, ⟨hq, by simp [hji]⟩, rfl⟩))).elim
  have hKc : IsCompact (X \ U) := hX.diff hU
  have hinv : ContinuousOn (invFunOn (H i) handleDomain) (H i '' handleDomain) := by
    rintro _ ⟨q, hq, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_domain (H.injOn_apply i) hq
      (H.isLocalDiffeomorphAt' i q hq)).contMDiffAt.continuousAt.continuousWithinAt
  have hsub : D ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i X ⊆ handleDomain := inter_subset_left.trans hS
  have := hKc.image_of_continuousOn (hinv.mono (hK ▸ image_mono hsub))
  rw [← hK, (H.injOn_apply i).invFunOn_image hsub] at this
  exact this

/-- The points of the surface of a filling without boundary link are interior. -/
theorem isInteriorPoint_of_mem_carrier
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) {x : W}
    (hx : x ∈ F.surface.carrier) : (𝓡∂ 4).IsInteriorPoint x := by
  rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x with h | h
  · exact h
  · have : x ∈ (OrientedFramedLink.empty (𝓡∂ 4) W).carrier := by
      rw [← F.inter_boundary']
      exact ⟨hx, h⟩
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at this

/-- **The part of the surface over a segment is compact.** -/
theorem isCompact_segment_handlePart (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (i : Fin m) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    IsCompact (segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier) :=
  isCompact_prod_handlePart hg i F.surface.isCompact_carrier'
    (fun _ => isInteriorPoint_of_mem_carrier F) (isClosed_segment_disc a b)
    (((convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 ha)
      (mem_ball_zero_iff.2 hb)).trans ball_subset_closedBall)

variable {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {a b : ℂ}

/-- **A finite cover by patches.**  Patches through the points of a compact part of the surface
in a handle, shrunk into given neighbourhoods, cover the part of the surface near the compact
set by finitely many closed discs of parameters. -/
theorem exists_patch_cover {S : Surface (𝓡∂ 4) W} {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    {O : K → Set (ℝ × ℝ)} {f : K → ℝ × ℝ → ℂ × ℂ}
    {p : K → ℝ × ℝ} (hf : ∀ x, H.IsPatch i S (O x) (f x)) (hp : ∀ x, p x ∈ O x)
    (hfp : ∀ x, f x (p x) = x) {N : K → Set (ℂ × ℂ)} (hN : ∀ x : K, N x ∈ 𝓝 (x : ℂ × ℂ)) :
    ∃ (t : Finset K) (r : K → ℝ) (N' : Set (ℂ × ℂ)), IsOpen N' ∧ K ⊆ N' ∧
      (∀ x, 0 < r x ∧ closedBall (p x) (r x) ⊆ O x ∧ MapsTo (f x) (closedBall (p x) (r x)) (N x)) ∧
      N' ∩ H.handlePart i S.carrier ⊆ ⋃ x ∈ t, f x '' ball (p x) (r x) := by
  have hr : ∀ x, ∃ r : ℝ, 0 < r ∧ closedBall (p x) r ⊆ O x ∧
      MapsTo (f x) (closedBall (p x) r) (N x) := fun x => by
    have hnhd : O x ∩ f x ⁻¹' N x ∈ 𝓝 (p x) := inter_mem ((hf x).isOpen.mem_nhds (hp x))
      (((hf x).contDiffOn.continuousOn.continuousAt
        ((hf x).isOpen.mem_nhds (hp x))).preimage_mem_nhds (by rw [hfp x]; exact hN x))
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hnhd
    exact ⟨r, hr, fun p' hp' => (hsub hp').1, fun p' hp' => (hsub hp').2⟩
  choose r hr hrO hrN using hr
  choose Ω hΩ hΩe using fun x =>
    (hf x).exists_open (ball (p x) (r x)) (ball_subset_closedBall.trans (hrO x)) isOpen_ball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Ω hΩ fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩,
    ((hΩe ⟨x, hx⟩).subset ⟨p ⟨x, hx⟩, mem_ball_self (hr _), hfp _⟩).1⟩
  refine ⟨t, r, ⋃ x ∈ t, Ω x, isOpen_biUnion fun x _ => hΩ x, ht,
    fun x => ⟨hr x, hrO x, hrN x⟩, fun y hy => ?_⟩
  obtain ⟨x, hx, hyΩ⟩ := mem_iUnion₂.1 hy.1
  exact mem_iUnion₂.2 ⟨x, hx, (hΩe x).symm.subset ⟨hyΩ, hy.2⟩⟩

/-- **Small supported moves over a segment.**  Let finitely many patches cover the surface of `F`
near its part over the segment, and let `y ↦ y + G q y` be moves with compact support in the
handle off the balls.  For small `q` the moved filling has the same balls, is transversely
isotopic to `F` for all charts with cocores at either end, and over the segment consists of
moved points of these patches only. -/
theorem exists_perturbation (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (ha : H.TransverseAt i a F.surface.frames) (hb : H.TransverseAt i b F.surface.frames)
    {κ : Type*} {t : Finset κ} {O : κ → Set (ℝ × ℝ)} {f : κ → ℝ × ℝ → ℂ × ℂ} {p : κ → ℝ × ℝ}
    {r : κ → ℝ} (hf : ∀ x, H.IsPatch i F.surface (O x) (f x))
    (hrO : ∀ x, closedBall (p x) (r x) ⊆ O x) {N' : Set (ℂ × ℂ)} (hN' : IsOpen N')
    (hKN' : segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier ⊆ N')
    (hcover : N' ∩ H.handlePart i F.surface.carrier ⊆ ⋃ x ∈ t, f x '' ball (p x) (r x))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → ℂ × ℂ → ℂ × ℂ}
    (hG : ContDiff ℝ ∞ (uncurry G)) (hG0 : ∀ x, G 0 x = 0) {C : Set (ℂ × ℂ)} (hC : IsCompact C)
    (hCU : C ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∩ H i ⁻¹' (⋃ j, (F.ball j).image)ᶜ)
    (hGC : ∀ q, ∀ x ∉ C, G q x = 0) :
    ∃ δ > (0 : ℝ), ∀ q : P, ‖q‖ < δ →
      ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls,
        (∀ j, EqOn (F'.ball j).toFun (F.ball j).toFun (closedBall 0 1)) ∧
        H.TransverseAt i a F'.surface.frames ∧ H.TransverseAt i b F'.surface.frames ∧
        (∀ (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ j w, 1 ≤ ‖w‖ → A j w = w),
          A i 0 = a ∨ A i 0 = b →
          (H.shift A hA).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
          (H.shift A hA).TransverseIsotopic F F') ∧
        ∀ y ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i y ∈ F'.surface.carrier →
          ∃ x ∈ t, ∃ p' ∈ ball (p x) (r x), f x p' + G q (f x p') = y ∧
            H.IsPatch i F'.surface (ball (p x) (r x)) (fun p'' => f x p'' + G q (f x p'')) := by
  classical
  set S : Set (ℂ × ℂ) := segment ℝ a b ×ˢ ball (0 : ℂ) 1 with hS
  set B : Set W := ⋃ j, (F.ball j).image
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (F.ball j).isCompact_image.isClosed
  set U₀ : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∩ H i ⁻¹' Bᶜ with hU₀def
  have hU₀d : U₀ ⊆ handleDomain := inter_subset_left.trans ball_prod_subset
  obtain ⟨δ, hδ, hfam⟩ := Manifold.exists_forall_isSupportedFamily_add hG hG0 hC hCU hGC
  have hΦ : Continuous fun z : P × ℂ × ℂ => z.2 + G z.1 z.2 :=
    continuous_snd.add hG.continuous
  have hout : ∀ᶠ q in 𝓝 (0 : P),
      ∀ y ∈ (C ∩ H i ⁻¹' F.surface.carrier) \ N', (y + G q y).1 ∉ segment ℝ a b := by
    have hcomp : IsCompact ((C ∩ H i ⁻¹' F.surface.carrier) \ N') :=
      (hC.of_isClosed_subset (((H.contMDiffOn_apply i).continuousOn.mono
        (hCU.trans hU₀d)).preimage_isClosed_of_isClosed hC.isClosed
          F.surface.isCompact_carrier'.isClosed) inter_subset_left).diff hN'
    have hseg : IsClosed (segment ℝ a b) := isClosed_segment_disc a b
    refine hcomp.eventually_forall_of_forall_eventually fun y hy => ?_
    refine (hseg.isOpen_compl.preimage (continuous_fst.comp hΦ)).mem_nhds ?_
    intro hys
    have hys' : y.1 ∈ segment ℝ a b := by simpa [hG0] using hys
    have hy0 : y ∈ handleDomain := hU₀d (hCU hy.1.1)
    exact hy.2 (hKN' ⟨⟨hys', hy0.2⟩, hy0, hy.1.2⟩)
  have htrans : ∀ w ∈ ({a, b} : Set ℂ), ∀ x : κ, ∀ᶠ q in 𝓝 (0 : P),
      ∀ p' ∈ closedBall (p x) (r x), (f x p' + G q (f x p')).1 = w →
        Surjective ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
          ((fderiv ℝ (fun y => y + G q y) (f x p')).comp (fderiv ℝ (f x) p'))) := by
    intro w hw x
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun p' hp' => ?_
    have hpO : p' ∈ O x := hrO x hp'
    have hcf : ContinuousAt (fun z : P × ℝ × ℝ => f x z.2) (0, p') :=
      ((hf x).contDiffOn.continuousOn.continuousAt ((hf x).isOpen.mem_nhds hpO)).comp
        continuousAt_snd
    by_cases hpw : (f x p').1 = w
    · have hwT : H.TransverseAt i w F.surface.frames := by
        rcases hw with rfl | rfl <;> assumption
      have hdom : f x p' ∈ handleDomain := (hf x).mapsTo hpO
      obtain ⟨Q, hQ, hQp⟩ := F.surface.exists_mem_frames ((hf x).apply_mem hpO)
      have hsurj : Surjective fun v : ℝ × ℝ => (fderiv ℝ (f x) p' v).1 := by
        refine ((hf x).span_sup_eq_top_iff hQ hpO hQp).1 ?_
        have e : f x p' = (w, (f x p').2) := Prod.ext hpw rfl
        have h' := hwT Q hQ (f x p').2 (mem_ball_zero_iff.1 hdom.2) (by rw [← e]; exact hQp)
        rw [← e] at h'
        exact h'
      have hcd : ContinuousAt (fun z : P × ℝ × ℝ =>
          (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
            ((fderiv ℝ (fun y => y + G z.1 y) (f x z.2)).comp (fderiv ℝ (f x) z.2))) (0, p') := by
        have h1 : Continuous fun z : P × ℂ × ℂ =>
            fderiv ℝ (fun y => y + G z.1 y) z.2 :=
          (ContDiff.fderiv (f := fun (z : P × ℂ × ℂ) y => y + G z.1 y)
            (g := fun z : P × ℂ × ℂ => z.2) (n := 0) (m := 1)
            ((contDiff_snd.add (hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
              contDiff_snd))).of_le (by simp)) contDiff_snd (by norm_num)).continuous
        have h2 : ContinuousAt (fun z : P × ℝ × ℝ => fderiv ℝ (f x) z.2)
            (0, p') :=
          (((hf x).contDiffOn.continuousOn_fderiv_of_isOpen (hf x).isOpen (by simp)).continuousAt
            ((hf x).isOpen.mem_nhds hpO)).comp continuousAt_snd
        exact continuousAt_const.clm_comp
          ((h1.continuousAt.comp (continuousAt_fst.prodMk hcf)).clm_comp h2)
      refine Eventually.mono (hcd.eventually (eventually_surjective_of_surjective ?_))
        fun z hz _ => hz
      have hid : (fun y : ℂ × ℂ => y + G 0 y) = id := funext fun y => by simp [hG0]
      simp only [hid, fderiv_id, ContinuousLinearMap.id_comp]
      exact hsurj
    · refine Eventually.mono ((hΦ.continuousAt.comp (continuousAt_fst.prodMk hcf)).preimage_mem_nhds
        ((isOpen_compl_singleton.preimage continuous_fst).mem_nhds
          (x := (f x p' + G 0 (f x p'))) ?_)) fun z hz h => absurd h hz
      simpa [hG0] using hpw
  obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.1 (hout.and
    ((t.finite_toSet.eventually_all.2 fun x _ => (htrans a (Or.inl rfl) x)).and
      (t.finite_toSet.eventually_all.2 fun x _ => (htrans b (Or.inr rfl) x))))
  refine ⟨min ε δ, lt_min hε hδ, fun q hqball => ?_⟩
  rw [lt_min_iff] at hqball
  let σ : ℝ → P := fun s => Real.smoothTransition s • q
  have hσn : ∀ s, ‖σ s‖ ≤ ‖q‖ := fun s => by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact mul_le_of_le_one_left (norm_nonneg q) (Real.smoothTransition.le_one s)
  let Θ : ℝ → ℂ × ℂ → ℂ × ℂ := fun s x => x + G (σ s) x
  have hΘ : Manifold.IsSupportedFamily U₀ Θ :=
    hfam σ (Real.smoothTransition.contDiff.smul contDiff_const)
      (by simp [σ, Real.smoothTransition.zero_of_nonpos])
      fun s => (hσn s).trans_lt hqball.2
  have hsmall : ∀ s, dist (σ s) (0 : P) < ε := fun s => by
    rw [dist_zero_right]
    exact (hσn s).trans_lt hqball.1
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C', hC', hC'U₀, -, hψout⟩, hψH, hψd⟩ := exists_isotopy_implant
    isOpen_domain (H.isLocalDiffeomorphAt' i) (H.injOn_apply i) hU₀d hΘ
  obtain ⟨F', hF', hF'b, -⟩ := F.exists_isIsotopyTo hψ hψ0 hψb
  have hmem : ∀ s y, Θ s y ∈ handleDomain ↔ y ∈ handleDomain := fun s => (hΘ.mono hU₀d).mem_iff s
  have hfixB : ∀ s, ∀ x ∈ B, ψ s x = x := fun s x hx => hψout s x fun ⟨z, hz, e⟩ =>
    (hC'U₀ hz).2 (show H i z ∈ B from e ▸ hx)
  -- a moved point over the segment comes from a patch, before any shear
  have hloc : ∀ s, ∀ y' ∈ S, H i y' ∈ ψ s '' F.surface.carrier →
      ∃ x ∈ t, ∃ p' ∈ ball (p x) (r x), Θ s (f x p') = y' := by
    rintro s y' hy' ⟨x₀, hx₀, he⟩
    have hy'd : y' ∈ handleDomain := (segment_prod_subset ha1 hb1).trans ball_prod_subset hy'
    obtain ⟨y, hy, rfl⟩ : x₀ ∈ H i '' handleDomain := by
      by_contra hn
      have : ψ s x₀ = x₀ := hψout s x₀ fun h => hn (image_mono (hC'U₀.trans hU₀d) h)
      exact hn ⟨y', hy'd, he.symm.trans this⟩
    have hΘy : Θ s y = y' := H.injOn_apply i ((hmem s y).2 hy) hy'd ((hψH s y hy).symm.trans he)
    have hyN' : y ∈ N' := by
      by_contra hn
      by_cases hyC : y ∈ C
      · exact (hεall (hsmall s)).1 y ⟨⟨hyC, hx₀⟩, hn⟩
          (show (Θ s y).1 ∈ segment ℝ a b by rw [hΘy]; exact hy'.1)
      · have : y = y' := by rw [← hΘy]; simp [Θ, hGC _ y hyC]
        exact hn (hKN' ⟨this ▸ hy', hy, hx₀⟩)
    obtain ⟨x, hx, hy''⟩ := mem_iUnion₂.1 (hcover ⟨hyN', hy, hx₀⟩)
    obtain ⟨p', hp', rfl⟩ := hy''
    exact ⟨x, hx, p', hp', hΘy⟩
  -- transversality of every stage at the two ends
  have hends : ∀ s, ∀ w ∈ ({a, b} : Set ℂ),
      H.TransverseAt i w (F.surface.push (ψ s)).frames := by
    intro s w hw Q hQ z hz hQp
    have hwS : ((w, z) : ℂ × ℂ) ∈ S := by
      refine ⟨?_, mem_ball_zero_iff.2 hz⟩
      rcases hw with rfl | rfl
      exacts [left_mem_segment ℝ w b, right_mem_segment ℝ a w]
    have hmem' : H i (w, z) ∈ ψ s '' F.surface.carrier := by
      rw [← hQp]
      exact ((F.surface.push (ψ s)).proj_mem_carrier_of_mem_frames hQ).1
    obtain ⟨x, hx, p', hp', he⟩ := hloc s _ hwS hmem'
    have hp'O : p' ∈ O x := hrO x (ball_subset_closedBall hp')
    have hpm : H.IsPatch i (F.surface.push (ψ s)) (O x) (Θ s ∘ f x) :=
      (hf x).map hΘ hU₀d s (hψH s) (fun y hy => hψd s y hy) rfl rfl
    have hk := (hpm.span_sup_eq_top_iff hQ hp'O (hQp.trans (congrArg (H i) he.symm))).2 ?_
    · rw [show (Θ s ∘ f x) p' = (w, z) from he] at hk
      exact hk
    have hd : fderiv ℝ (Θ s ∘ f x) p' = (fderiv ℝ (Θ s) (f x p')).comp (fderiv ℝ (f x) p') :=
      fderiv_comp p' ((hΘ.contDiff s).differentiable (by simp) _)
        (((hf x).contDiffOn.contDiffAt ((hf x).isOpen.mem_nhds hp'O)).differentiableAt (by simp))
    rw [hd]
    have hfst : (Θ s (f x p')).1 = w := by rw [he]
    rcases hw with rfl | rfl
    · exact ((hεall (hsmall s)).2.1 x hx p' (ball_subset_closedBall hp') hfst :)
    · exact ((hεall (hsmall s)).2.2 x hx p' (ball_subset_closedBall hp') hfst :)
  obtain ⟨hF'c, hF'f⟩ : ψ 1 '' F.surface.carrier = F'.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) ''
        F.surface.frames = F'.surface.frames := ⟨hF'.2.2.2.2.1, hF'.2.2.2.2.2.1⟩
  refine ⟨F', fun j p' hp' => ?_, hF'f ▸ hends 1 a (Or.inl rfl), hF'f ▸ hends 1 b (Or.inr rfl),
    fun A hA hAi htr => ?_, fun y' hy' hy'c => ?_⟩
  · rw [hF'b, hfixB 1 _ (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp'⟩)]
  · refine ⟨ψ, hF', fun s _ => ?_⟩
    have himg : (fun j => ψ s '' (F.ball j).image) = fun j => (F.ball j).image := funext fun j =>
      (image_congr fun x hx => hfixB s x (mem_iUnion.2 ⟨j, hx⟩)).trans (image_id' _)
    rw [himg]
    obtain ⟨h1, h2⟩ := (isTransverse_shift_iff H A hA).1 htr
    refine (isTransverse_shift_iff H A hA).2 ⟨h1, fun j => ?_⟩
    by_cases hji : j = i
    · subst hji
      exact hends s _ (hAi.imp id id)
    intro Q hQ z hz hQp
    have hw1 : ‖A j 0‖ < 1 := norm_apply_lt_one (A j) (hA j) (by simp)
    have hwz : ((A j 0, z) : ℂ × ℂ) ∈ handleDomain :=
      ball_prod_subset ⟨mem_ball_zero_iff.2 hw1, mem_ball_zero_iff.2 hz⟩
    obtain ⟨Q₀, hQ₀, rfl⟩ := hQ
    have hnot : H j (A j 0, z) ∉ H i '' C' := fun ⟨y, hy, e⟩ =>
      hji (H.injective' i j y (hU₀d (hC'U₀ hy)) _ hwz e).1.symm
    have hx₀ : Q₀.1.proj = H j (A j 0, z) :=
      (ψ s).injective (hQp.trans (hψout s _ hnot).symm)
    have hclosed : IsClosed (H i '' C') := (hC'.image_of_continuousOn
      ((H.contMDiffOn_apply i).continuousOn.mono (hC'U₀.trans hU₀d))).isClosed
    have hev : ⇑(ψ s) =ᶠ[𝓝 (H j (A j 0, z))] id :=
      eventually_of_mem (hclosed.isOpen_compl.mem_nhds hnot) fun y hy => hψout s y hy
    have hT : ∀ v : TangentBundle (𝓡∂ 4) W, v.proj = H j (A j 0, z) →
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ s) v = v := by
      rintro ⟨x, v⟩ (rfl : x = _)
      refine Bundle.TotalSpace.ext (hev.eq_of_nhds :) (heq_of_eq ?_)
      show mfderiv (𝓡∂ 4) (𝓡∂ 4) (ψ s) _ v = v
      rw [hev.mfderiv_eq, mfderiv_id]
      rfl
    have hfix : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ s))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ s)) Q₀ = Q₀ :=
      Prod.ext (hT _ hx₀) (hT _ ((F.surface.proj_eq_of_mem_frames hQ₀).trans hx₀))
    rw [hfix]
    exact h2 j Q₀ hQ₀ z hz hx₀
  · rw [← hF'c] at hy'c
    obtain ⟨x, hx, p', hp', he⟩ := hloc 1 y' hy' hy'c
    have hσ1 : σ 1 = q := by simp [σ]
    have he' : (fun p'' => f x p'' + G q (f x p'')) = Θ 1 ∘ f x := funext fun p'' => by
      simp [Θ, hσ1]
    refine ⟨x, hx, p', hp', (congrFun he' p').trans he, ?_⟩
    rw [he']
    exact ((hf x).map hΘ hU₀d 1 (hψH 1) (fun y hy => hψd 1 y hy) hF'c hF'f).mono isOpen_ball
      (ball_subset_closedBall.trans (hrO x))

/-- **General position over a segment.**  There is a filling with the same balls, transversely
isotopic to the given one for all charts with cocores at either end, whose surface over the
segment is generic. -/
theorem exists_generic (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hab : a ≠ b)
    (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (hball : ∀ j, ∀ x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1, H i x ∉ (F.ball j).image)
    (ha : H.TransverseAt i a F.surface.frames) (hb : H.TransverseAt i b F.surface.frames) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls,
      (∀ j, EqOn (F'.ball j).toFun (F.ball j).toFun (closedBall 0 1)) ∧
      H.TransverseAt i a F'.surface.frames ∧ H.TransverseAt i b F'.surface.frames ∧
      (∀ (A : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (hA : ∀ j w, 1 ≤ ‖w‖ → A j w = w),
        A i 0 = a ∨ A i 0 = b →
        (H.shift A hA).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
        (H.shift A hA).TransverseIsotopic F F') ∧
      H.IsGenericOver i a b F'.surface := by
  classical
  set K : Set (ℂ × ℂ) :=
    segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier with hKdef
  have hK : IsCompact K := isCompact_segment_handlePart hg F i ha1 hb1
  set B : Set W := ⋃ j, (F.ball j).image
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (F.ball j).isCompact_image.isClosed
  set U₀ : Set (ℂ × ℂ) := ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 ∩ H i ⁻¹' Bᶜ
  have hU₀ : IsOpen U₀ := ((H.contMDiffOn_apply i).continuousOn.mono
    ball_prod_subset).isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hB.isOpen_compl
  have hKU₀ : K ⊆ U₀ := fun x hx => ⟨segment_prod_subset ha1 hb1 hx.1,
    fun h => (mem_iUnion.1 h).elim fun j => hball j x hx.1⟩
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU₀, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hK hU₀ hKU₀
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.1 hχ1
  have hpatch : ∀ x : K, ∃ (O : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℂ × ℂ) (p : ℝ × ℝ),
      H.IsPatch i F.surface O f ∧ p ∈ O ∧ f p = x := fun x => by
    obtain ⟨O, f, hf, p, hp, hpx⟩ := exists_isPatch F x.2.2.1 x.2.2.2 fun j => hball j _ x.2.1
    exact ⟨O, f, p, hf, hp, hpx⟩
  choose O f p hf hp hfp using hpatch
  obtain ⟨t, r, N', hN'o, hKN', hr, hcover⟩ := exists_patch_cover hK hf hp hfp
    (N := fun _ => N) fun x => hN.mem_nhds (hKN x.2)
  -- the shears
  let G : GenericShear.Coeff → ℂ × ℂ → ℂ × ℂ := fun q x => χ x • shearField a b q x
  have hG : ContDiff ℝ ∞ (uncurry G) := (hχ.comp contDiff_snd).smul contDiff_shearField
  have hG0 : ∀ x, G 0 x = 0 := fun x => by simp [G, shearField_zero]
  have hGC : ∀ q, ∀ x ∉ C, G q x = 0 := fun q x hx => by simp [G, hχ0 x hx]
  obtain ⟨δ, hδ, hmove⟩ := exists_perturbation ha1 hb1 ha hb hf (fun x => (hr x).2.1) hN'o hKN'
    hcover hG hG0 hC hCU₀ hGC
  have hnull : volume (⋃ x ∈ t, {q : GenericShear.Coeff | ∃ p' ∈ O x,
      GenericShear.Degenerate (fun p => (segCoord a b (f x p).1).re)
        (fun p => (segCoord a b (f x p).1).im) (fun p => (f x p).2.re)
        (fun p => (f x p).2.im) q p'}) = 0 :=
    (measure_biUnion_null_iff t.countable_toSet).2 fun x _ =>
      volume_shear_degenerate_eq_zero hab (hf x).isOpen (hf x).contDiffOn (hf x).injective_fderiv
  obtain ⟨q, hqball, hqgood⟩ : ∃ q ∈ ball (0 : GenericShear.Coeff) δ,
      q ∉ ⋃ x ∈ t, {q : GenericShear.Coeff | ∃ p' ∈ O x,
        GenericShear.Degenerate (fun p => (segCoord a b (f x p).1).re)
          (fun p => (segCoord a b (f x p).1).im) (fun p => (f x p).2.re)
          (fun p => (f x p).2.im) q p'} := by
    by_contra hne
    have := GenericShear.isAddHaarMeasure_volume
    exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hδ⟩).ne'
      (measure_mono_null (fun q hq => by_contra fun h => hne ⟨q, hq, h⟩) hnull)
  obtain ⟨F', hball', ha', hb', hiso, hpts⟩ := hmove q (mem_ball_zero_iff.1 hqball)
  refine ⟨F', hball', ha', hb', hiso, fun y hy hyc => ?_⟩
  obtain ⟨x, hx, p', hp', he, hP⟩ := hpts y hy hyc
  have hsub : ball (p x) (r x) ⊆ O x := ball_subset_closedBall.trans (hr x).2.1
  refine ⟨_, _, p', hP, hp', he, isNondegenerateAt_of_shear hab (hf x).isOpen (hf x).contDiffOn
    (hsub hp') ?_ fun hdeg => hqgood (mem_iUnion₂.2 ⟨x, hx, p', hsub hp', hdeg⟩)⟩
  filter_upwards [isOpen_ball.mem_nhds hp'] with p'' hp''
  simp [G, hN1 _ ((hr x).2.2 (ball_subset_closedBall hp''))]

/-- **Finitely many points over a generic segment are not transverse.** -/
theorem finite_not_transversePoint (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hab : a ≠ b) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (hgen : H.IsGenericOver i a b F.surface) :
    {x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier |
      ¬H.TransversePoint i x F.surface.frames}.Finite := by
  let Bad : Set (ℂ × ℂ) := {x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩
    H.handlePart i F.surface.carrier | ¬H.TransversePoint i x F.surface.frames}
  have hfin : Bad.Finite := by
    suffices hiso : ∀ x ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1 ∩ H.handlePart i F.surface.carrier,
        ∀ᶠ y in 𝓝[≠] x, y ∉ Bad by
      obtain ⟨t, -, ht⟩ := (isCompact_segment_handlePart hg F i ha1 hb1).elim_nhds_subcover
        (fun x => {y | y ≠ x → y ∉ Bad}) fun x hx => eventually_nhdsWithin_iff.1 (hiso x hx)
      refine t.finite_toSet.subset fun y hy => ?_
      obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy.1)
      by_cases e : y = x
      · exact e ▸ hx
      · exact absurd hy (hxy e)
    rintro x ⟨hxS, hxd, hxc⟩
    obtain ⟨O, f, p, hf, hp, rfl, hnd⟩ := hgen x hxS hxc
    have hev : ∀ᶠ p' in 𝓝[≠] p, p' ∈ O → f p' ∉ Bad := by
      have hgood : ∀ p' ∈ O, (Surjective fun v : ℝ × ℝ => (fderiv ℝ f p' v).1) → f p' ∉ Bad :=
        fun p' hp' hs hbad => hbad.2 fun Q hQ hQp =>
          (hf.span_sup_eq_top_iff hQ hp' hQp).2 hs
      by_cases hs : Surjective fun v : ℝ × ℝ => (fderiv ℝ f p v).1
      · have hD : ∀ᶠ p' in 𝓝 p, Surjective
            ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (fderiv ℝ f p')) :=
          (((continuousAt_const (y := ContinuousLinearMap.fst ℝ ℂ ℂ)).clm_comp
            ((hf.contDiffOn.continuousOn_fderiv_of_isOpen hf.isOpen (by simp)).continuousAt
              (hf.isOpen.mem_nhds hp))).eventually (eventually_surjective_of_surjective hs))
        exact (hD.filter_mono nhdsWithin_le_nhds).mono fun p' h hp' => hgood p' hp' h
      · filter_upwards [eventually_not_critical hab hf.isOpen hf.contDiffOn hp hnd hxS.1 hs]
          with p' h hp'
        exact fun hbad => hgood p' hp' (h (segCoord_im_eq_zero hab hbad.1.1.1)) hbad
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hev
    obtain ⟨V, hV, hVo, hpV⟩ := hev
    obtain ⟨Ω, hΩ, hΩe⟩ := hf.exists_open (V ∩ O) inter_subset_right (hVo.inter hf.isOpen)
    have hxΩ : f p ∈ Ω :=
      (hΩe.subset (mem_image_of_mem f ⟨hpV, hp⟩)).1
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hΩ.mem_nhds hxΩ] with y hyΩ hne hbad
    obtain ⟨p', ⟨hp'V, hp'O⟩, rfl⟩ : y ∈ f '' (V ∩ O) := hΩe.symm.subset ⟨hyΩ, hbad.1.2⟩
    exact hV p' hp'V (fun e => hne (by rw [e]; rfl)) hp'O hbad
  exact hfin

/-- **Finitely many positions on a generic segment are not transverse.** -/
theorem finite_not_transverseAt (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hab : a ≠ b) (ha1 : ‖a‖ < 1) (hb1 : ‖b‖ < 1)
    (hgen : H.IsGenericOver i a b F.surface) :
    {w ∈ segment ℝ a b | ¬H.TransverseAt i w F.surface.frames}.Finite := by
  refine ((finite_not_transversePoint hg hab ha1 hb1 hgen).image Prod.fst).subset
    fun w ⟨hw, hnt⟩ => ?_
  simp only [transverseAt_iff_transversePoint, not_forall] at hnt
  obtain ⟨z, hz, hne⟩ := hnt
  obtain ⟨Q, hQ, hQp⟩ : ∃ Q ∈ F.surface.frames, Q.1.proj = H i (w, z) := by
    simp only [TransversePoint, not_forall] at hne
    obtain ⟨Q, hQ, hQp, -⟩ := hne
    exact ⟨Q, hQ, hQp⟩
  have hwz : ((w, z) : ℂ × ℂ) ∈ segment ℝ a b ×ˢ ball (0 : ℂ) 1 := ⟨hw, mem_ball_zero_iff.2 hz⟩
  exact ⟨(w, z), ⟨⟨hwz, (segment_prod_subset ha1 hb1).trans ball_prod_subset hwz,
    hQp ▸ (F.surface.proj_mem_carrier_of_mem_frames hQ).1⟩, hne⟩, rfl⟩

end HandleChart

end Lasagna

end
