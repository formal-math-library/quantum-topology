/-
The input of disc embedding with infinite cyclic group from compression data.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscCount
import Canon.Lemmas.Knot.AlexanderOne.Chain.DiscStretch
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.DiscSheets
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.DualSpheres
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.FaceMovies
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.SphereSheets

/-!
# The input of disc embedding

Compression data of a knot with Alexander polynomial one give, in the exterior of thin tori around
the pushed ovals, with its infinite cyclic universal covering, immersed discs on the faces and
framed immersed spheres that are algebraically dual to them on the sheets: disc against sphere
one on the sheet `1` for equal indices and zero otherwise, sphere against sphere zero on every
sheet, and zero for the double points of each lifted sphere.

## Main results

* `Knot.AlexanderOne.CutData.exists_discInput`
-/

open Set Metric Filter Topology TopManifold Multiplicative
open scoped Manifold ContDiff LaurentPolynomial
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (IsRim rimDomain exterior exteriorCharts isManifold_one_exterior
  exteriorOrientation)

open LaurentPolynomial (C T)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

/-- The fixed sign squares to one. -/
theorem Chain.depthSign_mul_self : Chain.depthSign * Chain.depthSign = 1 := by
  have hne := Chain.depthSign_ne_zero
  rw [Chain.depthSign] at hne ⊢
  revert hne
  cases SignType.sign (LinearMap.det (fderiv ℝ Chain.depthChange (Chain.flatten (0, 1)) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) <;> simp

namespace CutData

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)

/-- **The input of disc embedding.** -/
theorem exists_discInput :
    ∃ (ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4)))
      (hρ : ∀ k, IsRim (ρ k) D.ballCompl)
      (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target),
      (∀ k, ∀ p ∈ rimDomain, ‖ρ k p‖ < 1) ∧
      (∀ k, ρ k '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
          (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) =
        Subtype.val '' pushedSurface (stereoInv '' range (D.curve (.inr k))) D.depth) ∧
      letI := exteriorCharts hρ hd D.isOpen_ballCompl
      haveI := Manifold.SubdomainChart.isManifold
        (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
      haveI := isManifold_one_exterior hρ hd D.isOpen_ballCompl
      ∃ (f : Fin D.genus → EuclideanSpace ℝ (Fin 2) → exterior D.ballCompl ρ)
        (F : Fin D.genus → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
          exterior D.ballCompl ρ)
        (r : Fin D.genus → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (g : Fin D.genus → Manifold.FramedImmersedSphere (exterior D.ballCompl ρ))
        (E : Type) (_ : TopologicalSpace E) (_ : MulAction (Multiplicative ℤ) E)
        (p : E → exterior D.ballCompl ρ) (fl : Fin D.genus → EuclideanSpace ℝ (Fin 2) → E)
        (gl : Fin D.genus → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → E),
        IsQuotientCoveringMap p (Multiplicative ℤ) ∧ SimplyConnectedSpace E ∧
        (Pairwise fun i j => Disjoint (f i '' sphere 0 1) (f j '' sphere 0 1)) ∧
        (∀ i, Manifold.IsGenericDiscImmersion (f i) ∧ Manifold.IsNormalThickening (f i) (F i) ∧
          ((∀ v, ‖r i v‖ < 1) ∧ ContDiff ℝ ∞ (r i) ∧ Function.Injective (r i) ∧ r i 0 = 0 ∧
            ∀ v, r i v 1 = 0 ↔ v 1 = 0) ∧
          ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
            (F i (x, v) : EuclideanSpace ℝ (Fin 4)) =
              ρ i ((3 / 4 : ℝ) • x, r i v 0, r i v 1)) ∧
        (∀ i, Continuous (fl i) ∧
          ∀ x, p (fl i x) = f i (OpenPartialHomeomorph.univUnitBall x)) ∧
        (∀ j, Continuous (gl j) ∧ ∀ q, p (gl j q) = (g j).toFun q) ∧
        (∀ i j, ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
          Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4)
              (f i ∘ OpenPartialHomeomorph.univUnitBall) ((g j).pushoff v) ∧
            ∀ x : Multiplicative ℤ, DiscEmbedding.sheetNumber (Manifold.Orientation.euclidean 2)
              (Manifold.sphereOrientation 2) (exteriorOrientation hρ hd D.isOpen_ballCompl)
              (f i ∘ OpenPartialHomeomorph.univUnitBall) ((g j).pushoff v) (fl i)
              (fun u => gl j (u, v)) x = open scoped Classical in if i = j ∧ x = 1 then 1 else 0) ∧
        (∀ i j, ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
          Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g j).pushoff v) ∧
            ∀ x : Multiplicative ℤ, DiscEmbedding.sheetNumber (Manifold.sphereOrientation 2)
              (Manifold.sphereOrientation 2) (exteriorOrientation hρ hd D.isOpen_ballCompl)
              (g i).core ((g j).pushoff v) (fun u => gl i (u, 0)) (fun u => gl j (u, v)) x = 0) ∧
        ∀ i, (∑ᶠ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          open scoped Classical in
          if q.1 ≠ q.2 ∧ gl i (q.1, 0) = gl i (q.2, 0) then
            Manifold.intersectionSign (Manifold.sphereOrientation 2)
              (Manifold.sphereOrientation 2) (exteriorOrientation hρ hd D.isOpen_ballCompl)
              (g i).core (g i).core q.1 q.2 else 0) = 0 := by
  obtain ⟨C₀⟩ := D.nonempty_offsetData
  obtain ⟨N, lab, e, L, hwalk, hdual, hiso⟩ :=
    Chain.exists_dual_walks D.linking D.linking_inr D.linking_unit (-Chain.depthSign)
  let P : Chain.WalkSteps (Option (Fin D.genus ⊕ Fin D.genus)) :=
    ⟨D.genus, N, fun i => (hwalk i).1, lab, e, fun i p => ((hwalk i).2.2 p).1⟩
  obtain ⟨m, A, T₀, δ₁, hA, hAm, hT, hδ₁, hfloor, hlow, htop, hle⟩ := C₀.exists_heights
  obtain ⟨δ₂, hδ₂, hδw, hpot⟩ := C₀.exists_branch_potential
  have hrim1 : D.rimScale ≤ 1 - D.level := min_le_right _ _
  have hmR : m ≤ D.faceRadius := by
    unfold faceRadius
    linarith
  obtain ⟨M, Dm, hshift, hDmf, hDmb, -, hsys⟩ :=
    C₀.exists_faceMovies P (lt_min hδ₁ hδ₂) hA hAm.le hmR
  obtain ⟨hg, h3, hdisc⟩ := hsys T₀ hT
  obtain ⟨η₀, hη₀, hsph⟩ := C₀.exists_framedSpheres M hg h3 hAm hfloor hlow htop hle
    (fun z => (hshift z).trans_le (min_le_left _ _))
  obtain ⟨η, ρ, hη, hηle, hηw, hρ, hd, hball, -, hcore, hform⟩ := D.exists_rims hη₀
  refine ⟨ρ, hρ, hd, hball, hcore, ?_⟩
  let _ := exteriorCharts hρ hd D.isOpen_ballCompl
  have := Manifold.SubdomainChart.isManifold (Rim.exists_subdomainChart hρ hd D.isOpen_ballCompl)
  have := isManifold_one_exterior hρ hd D.isOpen_ballCompl
  obtain ⟨τ, hτ, hsc⟩ := D.exists_exteriorTransport hρ hd
  choose g β hβ hβ0 hβi hgQ using hsph η ρ hη hηle hηw hρ hd hform
  have hσ0 : ∀ j v, β j v = 0 ↔ v = 0 := fun j v =>
    ⟨fun h => hβi j (h.trans (hβ0 j).symm), fun h => h ▸ hβ0 j⟩
  choose n hnc hn using fun j => hpot hτ M j (L j) (fun p => ((hwalk j).2.2 p).2)
    (fun p => ((hshift _).trans_le (min_le_right _ _)).le) hAm hfloor
    (by linarith [D.rimScale_pos]) (hβ0 j) ⟨(g j).toFun, (g j).contMDiff.continuous⟩ (hgQ j)
  obtain ⟨f, F, r, hdisj, hf⟩ := D.exists_faceImmersions hDmf hη hηw hρ hd hform
  have hface : ∀ k, ∃ φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 4),
      ContDiff ℝ 1 φ ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (f k p : EuclideanSpace ℝ (Fin 4)) = φ p ∧ ‖φ p‖ < 1 - D.level) ∧
      (∀ B : (M.system C₀.angle_eq_of_curve_eq C₀.offset_inj m hA hT).Branch,
        ∀ x ∈ Chain.crossings (Dm k).movie
            ((M.system C₀.angle_eq_of_curve_eq C₀.offset_inj m hA hT).movie B) (-1 / 2) 0,
          φ =ᶠ[𝓝 (polarPoint (1 + (Dm k).slope * x.1) x.2.1)]
            fun p => depthPoint ((Dm k).map (p, 0))) ∧
      ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ u,
        φ p = ((M.system C₀.angle_eq_of_curve_eq C₀.offset_inj m hA hT).chain j).depthMap (u, 0) →
        ∃ B : (M.system C₀.angle_eq_of_curve_eq C₀.offset_inj m hA hT).Branch, B.1.1 = j ∧
          ∃ x ∈ Chain.crossings (Dm k).movie
              ((M.system C₀.angle_eq_of_curve_eq C₀.offset_inj m hA hT).movie B) (-1 / 2) 0,
            p = polarPoint (1 + (Dm k).slope * x.1) x.2.1 ∧
              (M.system C₀.angle_eq_of_curve_eq C₀.offset_inj m hA hT).branchPoint B x.1 x.2.2 =
                u := by
    intro k
    obtain ⟨hbase, hslope⟩ := hDmb k
    obtain ⟨hfits, hoffs, -⟩ := hdisc k
    have hrim := D.rimScale_pos
    have hbR : (Dm k).base ≤ D.faceRadius := (hDmf k).base_le
    have htopR : (Dm k).stretch D.faceRadius (Dm k).base = D.faceRadius := by
      rw [(Dm k).stretch_of_ge (by linarith [(Dm k).slope_pos])]
      ring
    refine ⟨(Dm k).core D.faceRadius, ((Dm k).contDiff_core _).of_le (by simp),
      fun p hp => ⟨(hf k).2.2.1 p hp, ?_⟩, fun B x hx => ?_, fun j p hp u h => ?_⟩
    · rw [(Dm k).norm_core hbR]
      refine ((((Dm k).strictMono_stretch hbR).monotone ?_).trans_eq htopR).trans_lt ?_
      · refine ((Dm k).heightAt_mono (mem_closedBall_zero_iff.1 hp)).trans_eq ?_
        rw [(Dm k).heightAt_of_ge (by linarith [(Dm k).slope_pos])]
        ring
      · unfold faceRadius
        linarith
    · have hx' := (Chain.DiscMovie.map_eq_point_of_crossing hfits hx).1
      refine Chain.DiscMovie.depthPoint_stretch_eventuallyEq
        (fun h hh => (Dm k).stretch_of_le hh _) ?_
      rw [(Dm k).map_polarPoint
        (by nlinarith [hx'.1, hslope, hA]), Chain.DiscMovie.time, hbase, hslope]
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hA.ne']
      nlinarith [hx'.2]
    · refine Chain.DiscMovie.exists_crossing_chain_stretch hfits
        (g := (Dm k).stretch D.faceRadius) (R := D.faceRadius)
        (fun h hh => (Dm k).stretch_of_le hh _)
        (fun h hh _ => hh.trans_le ((Dm k).le_stretch hbR h))
        (fun h hh => (((Dm k).strictMono_stretch hbR).monotone hh).trans_eq htopR)
        (fun i p => ?_) hoffs (fun _ => hAm) (mem_closedBall_zero_iff.1 hp) h
      rw [hbase, hslope]
      show D.faceRadius < m + A + (T₀ + M.shift ⟨i, p⟩)
      unfold faceRadius
      linarith [M.shift_pos ⟨i, p⟩]
  choose φ hφ hφf hloc hmeet using hface
  have hball' : ∀ x : EuclideanSpace ℝ (Fin 2),
      OpenPartialHomeomorph.univUnitBall x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x => ball_subset_closedBall
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ x))
  have hfu : ∀ i, ContMDiff (𝓡 2) (𝓡∂ 4) 1
      (f i ∘ OpenPartialHomeomorph.univUnitBall) := fun i =>
    ((hf i).1.contMDiffOn.of_le (by simp)).comp_contMDiff
      ((OpenPartialHomeomorph.contDiff_univUnitBall (n := 1)).contMDiff) hball'
  let gl := fun j q => (⟨(g j).toFun q, ofAdd (n j q)⟩ : (τ.comap (D.toPushed (ρ := ρ))).Cover)
  refine ⟨f, F, r, g, _, inferInstance, inferInstance, PathTransport.Cover.base,
    fun i x => ⟨f i (OpenPartialHomeomorph.univUnitBall x), ofAdd (0 : ℤ)⟩, gl,
    D.isQuotientCoveringMap_exterior hρ hd _, hsc, hdisj,
    fun i => ⟨(hf i).1, (hf i).2.1, (hf i).2.2.2⟩,
    fun i => ⟨?_, fun _ => rfl⟩, fun j => ⟨hnc j, fun _ => rfl⟩, fun i j => ?_,
    fun i j => ?_, fun i => ?_⟩
  · exact D.continuous_mk_zero_of_norm_lt hτ ⟨_, (hfu i).continuous⟩ fun a => by
      show ‖(f i (OpenPartialHomeomorph.univUnitBall a) : EuclideanSpace ℝ (Fin 4))‖ < _
      rw [(hφf i _ (hball' a)).1]
      exact (hφf i _ (hball' a)).2
  · have hc := M.eventually_sheet_count_disc (D := Dm i) (W := D.linking)
      (i₀ := some (.inr i)) (L := L) C₀.linking_orderedEntry (fun i p => ((hwalk i).2.2 p).2) hAm
      (hdisc i).1 ((hDmf i).curve_zero.trans (C₀.curve_inr_eq i).symm) j
      (lab := fun u => -n j (u, 0))
      (C₀.eventually_label M hn j) (hdisc i).2.2 (hφ i) (hloc i) (hmeet i j)
    have hev := C₀.eventually_sheetNumber_disc M (j := j) (L := L j) (σ := β j) (n := n j)
      (τ := τ) hρ hd (g j) (f i ∘ OpenPartialHomeomorph.univUnitBall) (φ i)
      (fun k => open scoped Classical in if i = j ∧ k = 0 then 1 else 0)
      ((hfu i).mdifferentiable one_ne_zero) (hφ i).continuous.continuousOn (hβ j).continuous
      (hσ0 j) (fun x => (hφf i _ (hball' x)).1) (hgQ j) (hn j) (fun x hx u hu => ?_)
      (hc.mono fun v hv => ⟨hv.1, fun k => ?_⟩)
    · refine hev.mono fun v hv => ⟨hv.1, fun x => ?_⟩
      obtain ⟨k, rfl⟩ := ofAdd.surjective x
      refine (hv.2 k).trans ?_
      simp [ofAdd_eq_one]
    · obtain ⟨⟨⟨j', p⟩, d⟩, hj, x', hx', -, hu'⟩ := hmeet i j x hx u hu
      obtain rfl : j' = j := hj
      exact ⟨(p, d), x'.1, x'.2.2, abs_le.2 ⟨by linarith [hx'.1.1], by linarith [hx'.1.2]⟩, hu'⟩
    · refine (hv.2 k).trans ?_
      rw [hdual j i]
      by_cases hij : i = j
      · rw [if_pos hij, show (C (-Chain.depthSign) : ℤ[T;T⁻¹]) = C (-Chain.depthSign) * T 0 by
          simp, Chain.coeff_C_mul_T]
        simp only [hij, true_and]
        by_cases hk : k = 0
        · simpa [hk] using Chain.depthSign_mul_self
        · simp [hk, eq_comm (a := (0 : ℤ))]
      · simp [hij]
  · exact C₀.eventually_sheetNumber_spheres M hρ hd g hg hAm (fun i p => ((hwalk i).2.2 p).2)
      hiso (fun j => (hβ j).continuous) hσ0 hgQ hn i j
  · exact C₀.finsum_doublePoints_sphere M hρ hd g hg hAm (fun i p => ((hwalk i).2.2 p).2)
      hiso hσ0 hgQ hn i

end CutData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne
