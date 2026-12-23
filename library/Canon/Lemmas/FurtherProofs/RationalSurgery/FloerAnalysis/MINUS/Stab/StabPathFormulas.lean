/-
The formulas for the path of a long neck near the configurations of the map to the split model.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathFields

/-!
# The formulas for the path of a long neck

Away from the annulus of the cut-off, with the point of the torus near the cross, the path is the
product of the path with `i`; with two points inside the circle of radius one and none in the
annulus it is `i`; and on the zone, where the cut-off of the others is one and the sum is near the
cross, it is carried by the blend of the pair to `i`.

## Main results

* `FloerAnalysis.Stab.IsNeckZone.stabPath_gluePoint`: the product.
* `FloerAnalysis.Stab.IsNeckZone.stabPath_eq_I_of_two`: two inner points off the annulus.
* `FloerAnalysis.Stab.IsNeckZone.stabPath_zone`: the zone.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {m : ℕ} {c c₀ : BoundaryCoordinates X 1} {r B l : ℝ} {β : ℂ → ℝ}
  {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)}

namespace IsNeckZone

variable (h : IsNeckZone c c₀ r B l β χ₃ κ K₃) {χ : AngleTorus → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  {V : Set (SymmetricProductSpace X (m + 1))}
  (hV : ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g
    (neckBasePath c χ J))

include h hV hJ

/-- **Away from the annulus, near the cross, the path is the product with `i`.** -/
theorem stabPath_gluePoint (hχ1 : ∀ e ∈ crossNbhd (3 / 2), χ e = 1)
    (hJone : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X (m + 1),
      Scaling.scaleToI 1 (Scaling.modelMap (J s x)) = Scaling.modelMap (J s x))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace X (m + 1)}
    (hx : ∀ a ∈ points x, a ∈ (c₀.coord 0).source → 2 * r < ‖c₀.coord 0 a‖) {e : AngleTorus}
    (he : e ∈ crossNbhd 1) (v : Fin (m + 1) → ℂ) (b : ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s (gluePoint (oldMap c) (x, newMap c e))
        (mfderiv ((𝓘(ℝ, Fin (m + 1) → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          (fun p : SymmetricProductSpace X (m + 1) × AngleTorus =>
            gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e) ((v, b) : (Fin (m + 1) → ℂ) × ℂ)) =
      mfderiv ((𝓘(ℝ, Fin (m + 1) → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
        (fun p : SymmetricProductSpace X (m + 1) × AngleTorus =>
          gluePoint (oldMap c) (p.1, newMap c p.2)) (x, e)
        ((J s x v, Complex.I * b) : (Fin (m + 1) → ℂ) × ℂ) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  have hen : e ∉ (torusCoordinates.coord 0).source := fun hs' =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) hs' he
  have hed : ∀ ρ < (4 : ℝ), e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 ρ :=
    fun ρ hρ => notMem_disc torusCoordinates_target hρ hen
  have hes : e ∈ (newMap c).source := by
    rw [newMap_source c h.shrunk.target]
    exact hed _ (by norm_num)
  have hband : newMap c e ∈ torusBand c := ⟨e, ⟨hes, hed 3 (by norm_num)⟩, rfl⟩
  have hxo : ∀ a ∈ points x, a ∈ (oldPiece c).source := fun a ha => h.mem_oldPiece fun ha₀ => by
    linarith [hx a ha ha₀, h.four_mul_le, h.cutoff.pos]
  have hxe : (x, newMap c e) ∈ (splitChart (d := m + 1) (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c)).source := (mem_splitChart_source _ _ _).2 ⟨hxo, hband⟩
  -- the point is off the core
  have hcore : gluePoint (oldMap c) (x, newMap c e) ∉ neckZoneChart c c₀ r '' zoneCore r K₃ := by
    rintro ⟨q, hq, hqe⟩
    obtain ⟨a, has, ha₀, hval, hpts, -, -⟩ := h.points_zone (h.zoneCore_subset hq)
    have hmem : oldMap c a ∈ points (gluePoint (oldMap c) (x, newMap c e)) := by
      rw [← hqe, hpts]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
    rw [points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at hmem
    obtain ⟨h1, h2⟩ := hq.2.1
    rw [← hval] at h1 h2
    rcases hmem with hae | ⟨b, hb, hba⟩
    · obtain ⟨-, hlt⟩ :=
        h.shrunk.norm_lt_of_mem_newMap_target has (hae ▸ (newMap c).map_source hes)
      linarith [h.four_mul_le]
    · obtain rfl := (oldMap c).injOn (oldPiece_source_subset c (hxo b hb)) has hba
      linarith [hx b hb ha₀]
  -- the derivative through the torus piece
  have hsplit := (((contMDiffOn_splitChart (d := m + 1) (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hf hf').mdifferentiableOn (by simp)).mdifferentiableAt
      ((splitChart _ _ _).open_source.mem_nhds hxe)).hasMFDerivAt
  have hnew : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) e (Stab.planeDeriv (newMap c) e) :=
    (((contMDiffOn_real (contMDiffOn_newMap c).1).mdifferentiableOn (by simp)).mdifferentiableAt
      ((newMap c).open_source.mem_nhds hes)).hasMFDerivAt
  have hP : HasMFDerivAt ((𝓘(ℝ, Fin (m + 1) → ℂ)).prod 𝓘(ℝ, ℂ))
      ((𝓘(ℝ, Fin (m + 1) → ℂ)).prod 𝓘(ℝ, ℂ))
      (fun p : SymmetricProductSpace X (m + 1) × AngleTorus => (p.1, newMap c p.2)) (x, e)
      ((ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℂ) ℂ).prod
        ((Stab.planeDeriv (newMap c) e).comp (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℂ) ℂ))) :=
    (hasMFDerivAt_fst (x, e)).prodMk (hnew.comp (x, e) (hasMFDerivAt_snd (x, e)))
  have hD := ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp (x, e) hsplit hP).mfderiv
  have hI : Stab.planeDeriv (newMap c) e (Complex.I * b) = Complex.I * Stab.planeDeriv (newMap
      c) e b :=
    mfderiv_mul_I (newMap c) (contMDiffOn_newMap c).1 hes b
  refine (h.stabPath_eq_base hV hJ hs hcore _).trans ?_
  refine Eq.trans (congrArg _ (hD (v, b))) (Eq.trans ?_ (hD (J s x v, Complex.I * b)).symm)
  refine (splitPath_apply (χ := torusFunction c χ) (J := J) (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hf hf' s hxe v (Stab.planeDeriv (newMap c) e b)).trans ?_
  rw [torusFunction, if_pos ((newMap c).map_source hes), (newMap c).left_inv hes,
    hχ1 e (crossNbhd_mono (by norm_num) he), hJone s hs x, ← hI]
  rfl

variable (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X (m + 1),
  (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → ∀ v : Fin (m + 1) → ℂ, J s x v = Complex.I • v)

include hJI

open Classical in
/-- **With two points inside the circle of radius one and none in the annulus the path is `i`.** -/
theorem stabPath_eq_I_of_two {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (h2 : (points y).countP (· ∈ innerSide c c₀ 1) = 2)
    (hann : ∀ a ∈ (oldMap c).source, a ∈ (c₀.coord 0).source →
      r ≤ ‖c₀.coord 0 a‖ → ‖c₀.coord 0 a‖ ≤ 2 * r → oldMap c a ∉ points y)
    (v : Fin (m + 1 + 1) → ℂ) :
    stabPath c c₀ r χ χ₃ κ l β J s y v = Complex.I • v := by
  have hcore : y ∉ neckZoneChart c c₀ r '' zoneCore r K₃ := by
    rintro ⟨q, hq, rfl⟩
    obtain ⟨a, has, ha₀, hval, hpts, -, -⟩ := h.points_zone (h.zoneCore_subset hq)
    refine hann a has ha₀ (hval.symm ▸ hq.2.1.1) (hval.symm ▸ hq.2.1.2) ?_
    rw [hpts]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  exact (h.stabPath_eq_base hV hJ hs hcore v).trans
    (neckBasePath_eq_I_of_two hJI h.shrunk hs h.four_mul_le_one h2.ge v)

omit h hJI hV hJ in
/-- The tuple of the zone written with the maps of the pieces. -/
theorem gluePoint_eq_neckZoneChart :
    (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
      gluePoint (oldMap c) (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2)) =
      neckZoneChart c c₀ r := by
  funext q
  refine SymmetricProductSpace.ext ?_
  rw [points_gluePoint, points_appendPoint, Multiset.map_cons]
  exact (points_zoneChart (oldPiece c) (puncturedPiece c).open_target
    (disjoint_oldPiece_puncturedPiece c) (neckAnnulus c₀ r) isOpen_interior
    (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c) q).symm

omit hJI hV hJ in
/-- **On the zone the blend of the pair carries the path to `i`.** -/
theorem stabPath_zone (hκ1 : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ e = 1)
    (s : ℝ) {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} (hχ₃ : χ₃ q.1 = 1)
    (hfar : ∀ a ∈ points q.1, a ∈ farSide c₀) (hζ : r ≤ ‖q.2.1‖ ∧ ‖q.2.1‖ ≤ 2 * r)
    (hsum : (torusBlend (l / 4) β q.2).2 ∈ crossNbhd 1) (v : Fin m → ℂ) {a b : ℂ × ℂ}
    (hab : (show ℂ × ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (torusBlend (l / 4) β) q.2 b) =
      Complex.I • (show ℂ × ℂ from mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
        (torusBlend (l / 4) β) q.2 a)) :
    stabPath c c₀ r χ χ₃ κ l β J s
        (gluePoint (oldMap c) (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2))
        (mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
            gluePoint (oldMap c) (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2)) q
          ((v, a) : (Fin m → ℂ) × (ℂ × ℂ))) =
      mfderiv (zoneModel m) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
        (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
          gluePoint (oldMap c) (appendPoint (q.1, (c₀.coord 0).symm q.2.1), newMap c q.2.2)) q
        ((Complex.I • v, b) : (Fin m → ℂ) × (ℂ × ℂ)) := by
  have hG := gluePoint_eq_neckZoneChart (c := c) (c₀ := c₀) (r := r) (m := m)
  have hsum3 : (torusBlend (l / 4) β q.2).2 ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3 := fun ⟨w, hw, hwe⟩ =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num))
      ((torusCoordinates.coord 0).map_target
        (torusCoordinates_target ▸ closedBall_subset_ball (by norm_num) hw)) (hwe ▸ hsum)
  have hr := h.cutoff.pos
  have he := notMem_closedBall_of_torusBlend (a := 1 / 16)
    (norm_shift_le h.cutoff h.shrunk.pos.le h.long (ζ := q.2.1) (by linarith [hζ.1])) hsum3
  have hq : q ∈ (neckZoneChart c c₀ r).source :=
    (h.mem_source_iff).2 ⟨hfar, ⟨by linarith [hζ.1], by linarith [hζ.2]⟩,
      fun he' => he (image_mono (closedBall_subset_closedBall (by norm_num)) he')⟩
  obtain ⟨hT, hTn, -⟩ := h.twist_of_mem hq
  have hN : neckTwist χ₃ κ l β q = blendTwist (l / 4) β q.2 := by
    rw [neckTwist, hχ₃, hκ1, one_mul, one_smul]
    exact fun he' => hsum3 (image_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) he')
  rw [hT.mfderiv] at hab
  have hu := isUnit_one_add_of_norm_le hTn
  have hinj : Function.Injective
      ((1 : ℂ × ℂ →L[ℝ] ℂ × ℂ) + blendTwist (l / 4) β q.2) :=
    Function.LeftInverse.injective (g := ⇑(Ring.inverse
      ((1 : ℂ × ℂ →L[ℝ] ℂ × ℂ) + blendTwist (l / 4) β q.2) : ℂ × ℂ →L[ℝ] ℂ × ℂ))
      fun z => ContinuousLinearMap.ext_iff.1 (Ring.inverse_mul_cancel _ hu) z
  have hb : b = conjI (blendTwist (l / 4) β q.2) a :=
    hinj (hab.trans (ContinuousLinearMap.ext_iff.1 (one_add_mul_conjI hu) a).symm)
  rw [congrFun hG q, hG, hb, ← hN]
  exact stabPath_apply c c₀ r χ χ₃ κ l β J s hq v a

end IsNeckZone

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
