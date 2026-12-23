/-
Embedded thickened discs on the faces of the thin tori give the slice disc.
-/
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.DiscAssembly

/-!
# From embedded discs in the exterior to the slice disc

Embedded thickened discs with disjoint cores in the exterior of the thin tori, each over its
circle a squeeze of given thickened discs on the faces, with fibre discs at the centres off the
other cores and meridians null-homotopic off all cores, give the slice disc: squeezing the fibres
makes the thickened discs disjoint and keeps their meridians null-homotopic.

## Main results

* `Knot.AlexanderOne.CutData.exists_sliceDisc_of_flatDiscs`
-/

open scoped Manifold ContinuousMap Topology
open Set Metric Filter TopManifold
open TopManifold.Compression (Coords)

noncomputable section

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : CutData K)
  {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}

/-- **Embedded discs on the thickened face discs give the slice disc.**  Only the values of the
given thickenings `G` over the circle matter, where they are the faces squeezed by `s`; the discs
`e` are there `G` squeezed by `r`, both squeezes keeping the axis. -/
theorem exists_sliceDisc_of_flatDiscs (hρ : ∀ i, Rim.IsRim (ρ i) D.ballCompl)
    (hd : Pairwise fun i j => Disjoint (ρ i).target (ρ j).target)
    (hball : ∀ i, ∀ p ∈ Rim.rimDomain, ‖ρ i p‖ < 1)
    (hcore : ∀ i, ρ i '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
        (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) =
      Subtype.val '' pushedSurface (stereoInv '' range (D.curve (.inr i))) D.depth)
    (G : Fin D.genus → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      Rim.exterior D.ballCompl ρ)
    (s : Fin D.genus → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hs : ∀ i v, ‖s i v‖ < 1) (hsc : ∀ i, Continuous (s i))
    (hsi : ∀ i, Function.Injective (s i)) (hs0 : ∀ i, s i 0 = 0)
    (hsaxis : ∀ i v, s i v 1 = 0 ↔ v 1 = 0)
    (hG : ∀ i, ∀ p ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ v,
      (G i (p, v) : EuclideanSpace ℝ (Fin 4)) = ρ i ((3 / 4 : ℝ) • p, s i v 0, s i v 1))
    (e : Fin D.genus → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 2) →
      Rim.exterior D.ballCompl ρ)
    (hec : ∀ i, Continuous (e i)) (hei : ∀ i, Function.Injective (e i))
    (hed : Pairwise fun i j => ∀ x y, e i (x, 0) ≠ e j (y, 0))
    (hfibre : Pairwise fun i j => ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → ∀ y,
      e i (⟨0, mem_closedBall_self zero_le_one⟩, v) ≠ e j (y, 0))
    (r : Fin D.genus → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hrc : ∀ i, Continuous (r i)) (hri : ∀ i, Function.Injective (r i))
    (hr0 : ∀ i, r i 0 = 0) (hraxis : ∀ i v, r i v 1 = 0 ↔ v 1 = 0)
    (hface : ∀ i p, ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 →
      e i p = G i ((p.1 : EuclideanSpace ℝ (Fin 2)), r i p.2))
    (hm : ∀ i, ∃ m : C(Circle,
        ↥((⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => e j (x, 0))ᶜ)),
      (∀ z : Circle, (m z : Rim.exterior D.ballCompl ρ) =
        e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧ m.Nullhomotopic) :
    ∃ Δ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsSliceDisc Δ {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Δᶜ ∧
        ∀ x : ↥Δᶜ, Nonempty (FundamentalGroup ↥Δᶜ x ≃* Multiplicative ℤ) := by
  -- close to the cores the discs are disjoint
  have hev : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      ∀ i j, i ≠ j → ∀ x y, e i (x, w.1) ≠ e j (y, w.2) :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => by
      have h : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          ∀ q ∈ (univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
            closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)),
            e i (q.1, w.1) ≠ e j (q.2, w.2) := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
        exact ((((hec i).comp (continuous_snd.fst.prodMk continuous_fst.fst)).prodMk
          ((hec j).comp (continuous_snd.snd.prodMk continuous_fst.snd))).continuousAt
            (x := ((0 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)), q))).eventually
            (isClosed_diagonal.isOpen_compl.mem_nhds
              (show (e i (q.1, 0), e j (q.2, 0)) ∈ (diagonal _)ᶜ from hed hij q.1 q.2))
      exact h.mono fun w hw x y => hw (x, y) trivial
  obtain ⟨δ, hδ, hδe⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  set σ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    ε • OpenPartialHomeomorph.univUnitBall v
  have hσc : Continuous σ :=
    OpenPartialHomeomorph.contDiff_univUnitBall (E := EuclideanSpace ℝ (Fin 2))
      (n := (⊤ : ℕ∞)) |>.continuous.const_smul ε
  have hσ0 : σ 0 = 0 := by simp [σ, OpenPartialHomeomorph.univUnitBall_apply_zero]
  have hσi : Function.Injective σ := fun v w h =>
    OpenPartialHomeomorph.univUnitBall.injOn (mem_univ v) (mem_univ w)
      (smul_right_injective _ hε.ne' h)
  have hσlt : ∀ v, ‖σ v‖ < ε := fun v => by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ v)))
  have hσaxis : ∀ v, σ v 1 = 0 ↔ v 1 = 0 := fun v => by
    simp [σ, OpenPartialHomeomorph.univUnitBall_apply, hε.ne',
      (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖v‖ ^ 2 by positivity)).ne']
  refine D.exists_sliceDisc_of_discs hρ hd hball hcore (fun i q => e i (q.1, σ q.2))
    (fun i v => s i (r i (σ v))) (fun i v => hs i _)
    (fun i => (hec i).comp (continuous_fst.prodMk (hσc.comp continuous_snd)))
    (fun i q q' h => ?_) (fun i j hij => disjoint_left.2 ?_)
    (fun i => (hsc i).comp ((hrc i).comp hσc))
    (fun i => (hsi i).comp ((hri i).comp hσi))
    (fun i => by simp [hσ0, hr0, hs0])
    (fun i v => (hsaxis i _).trans ((hraxis i _).trans (hσaxis v))) (fun i q hq => ?_)
    (fun i => ?_)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hei i h)
    exact Prod.ext h1 (hσi h2)
  · rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    refine hδe (y := (σ q.2, σ q'.2)) ?_ i j hij q.1 q'.1 h.symm
    rw [Prod.dist_eq, max_lt_iff, Prod.fst_zero, Prod.snd_zero, dist_zero_right, dist_zero_right]
    exact ⟨(hσlt _).trans_le (min_le_left _ _), (hσlt _).trans_le (min_le_left _ _)⟩
  · rw [hface i (q.1, σ q.2) hq]
    exact hG i _ (mem_sphere_zero_iff_norm.2 hq) _
  obtain ⟨m, hmz, hnull⟩ := hm i
  set U : Set (EuclideanSpace ℝ (Fin 4)) := Rim.exterior D.ballCompl ρ \
    ⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (e j (x, 0) : EuclideanSpace ℝ (Fin 4))
  let φ : C(↥((⋃ j, range fun x : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      e j (x, 0))ᶜ), U) :=
    { toFun := fun y => ⟨((y : Rim.exterior D.ballCompl ρ) : EuclideanSpace ℝ (Fin 4)),
        y.1.2, fun h => y.2 (by
          obtain ⟨j, x, hx⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨j, x, Subtype.ext hx⟩)⟩
      continuous_toFun := by fun_prop }
  -- the fibre disc at the centre meets the cores only at the centre
  have hoff : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → v ≠ 0 →
      (e i (⟨0, mem_closedBall_self zero_le_one⟩, v) : EuclideanSpace ℝ (Fin 4)) ∈ U :=
    fun v hv hv0 => ⟨Subtype.prop _, fun h => by
      obtain ⟨j, x, hx⟩ := mem_iUnion.1 h
      rcases eq_or_ne i j with rfl | hij
      · exact hv0 (congrArg Prod.snd (hei i (Subtype.ext hx))).symm
      · exact hfibre hij v hv x (Subtype.ext hx).symm⟩
  have hcirc : ∀ z : Circle, ‖Surface.circlePlane z‖ = 1 := Surface.norm_circlePlane
  set a : ℝ := ε * (√2)⁻¹
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := mul_le_one₀ (min_le_right _ _) (by positivity)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))
  have hσcirc : ∀ z, σ (Surface.circlePlane z) = a • Surface.circlePlane z := fun z => by
    simp [σ, a, OpenPartialHomeomorph.univUnitBall_apply, hcirc, smul_smul]
    norm_num
  have hc01 : ∀ t : unitInterval, 0 < 1 - (t : ℝ) + t * a ∧ 1 - (t : ℝ) + t * a ≤ 1 := fun t =>
    ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  let H : C(unitInterval × Circle, U) :=
    { toFun := fun w => ⟨_, hoff ((1 - (w.1 : ℝ) + w.1 * a) • Surface.circlePlane w.2)
        (by rw [norm_smul, hcirc, mul_one, Real.norm_of_nonneg (hc01 w.1).1.le]; exact (hc01 w.1).2)
        (smul_ne_zero (hc01 w.1).1.ne' fun h => by simpa [h] using hcirc w.2)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_subtype_val.comp ((hec i).comp
          (continuous_const.prodMk ?_))) _
        exact (by fun_prop : Continuous fun w : unitInterval × Circle => 1 - (w.1 : ℝ) + w.1 * a)
          |>.smul (Surface.continuous_circlePlane.comp continuous_snd) }
  suffices h : ∀ S : Set (EuclideanSpace ℝ (Fin 4)), S = U → ∃ m' : C(Circle, S),
      (∀ z : Circle, (m' z : EuclideanSpace ℝ (Fin 4)) =
        e i (⟨0, mem_closedBall_self zero_le_one⟩, σ (Surface.circlePlane z))) ∧
        m'.Nullhomotopic from h _ (by simp [U, hσ0])
  rintro S rfl
  refine ⟨H.curry 1, fun z => ?_, ?_⟩
  · show (e i (_, (1 - (1 : ℝ) + 1 * a) • Surface.circlePlane z) : EuclideanSpace ℝ (Fin 4)) = _
    rw [sub_self, zero_add, one_mul, hσcirc]
  obtain ⟨y, hy⟩ := hnull.comp_right φ
  have h0 : φ.comp m = H.curry 0 := ContinuousMap.ext fun z => Subtype.ext (by
    show ((m z : Rim.exterior D.ballCompl ρ) : EuclideanSpace ℝ (Fin 4)) =
      e i (_, (1 - (0 : ℝ) + 0 * a) • Surface.circlePlane z)
    simp [hmz z])
  have hH : (H.curry 0).Homotopic (H.curry 1) :=
    ⟨{ toContinuousMap := H
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  exact ⟨y, hH.symm.trans (h0 ▸ hy)⟩

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
