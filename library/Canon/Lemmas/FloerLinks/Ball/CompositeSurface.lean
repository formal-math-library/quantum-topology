/-
Surfaces in linked balls read in the coordinates of the unit ball.
-/
import Canon.Lemmas.FloerLinks.Ball.ParamDiffeo
import Canon.Lemmas.FloerLinks.Ball.SurfaceParam
import Canon.FoamCategories.Ball.OrientedSurface

/-!
# Surfaces in linked balls in coordinates

A linked ball has coordinates in the closed unit ball of `ℝ⁴`, in which an oriented surface is
known by the images of its points and of its positive bases.  Two surfaces are united to one as
soon as their union has local parametrisations at the points they share.

## Main definitions and results

* `FloerLinks.LinkedBall.UnitCoordinates`, `nonempty_unitCoordinates`: the coordinates.
* `FloerLinks.LinkedBall.UnitCoordinates.pairs`: the positive pairs of a surface in them.
* `FloerLinks.LinkedBall.UnitCoordinates.exists_union`: the union of two surfaces.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Module Manifold FoamCat

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Coordinates of a linked ball in the closed unit ball, with their inverse. -/
structure UnitCoordinates (X : BallLink) where
  /-- The coordinates. -/
  toFun : X.space → E4
  /-- The point with given coordinates. -/
  inv : E4 → X.space
  /-- The coordinates are smooth. -/
  contMDiff : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ toFun
  /-- Their differentials are bijective. -/
  bijective_mfderiv : ∀ w, Bijective (mfderiv (𝓡∂ 4) (𝓡 4) toFun w)
  /-- The inverse is smooth on the ball. -/
  contMDiffOn_inv : ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ inv (closedBall 0 1)
  /-- The coordinates lie in the ball. -/
  norm_le : ∀ w, ‖toFun w‖ ≤ 1
  /-- The inverse is inverse to the coordinates. -/
  inv_toFun : ∀ w, inv (toFun w) = w
  /-- The coordinates fill the ball. -/
  toFun_inv : ∀ x, ‖x‖ ≤ 1 → toFun (inv x) = x
  /-- The boundary has the coordinates of norm one. -/
  mem_boundary_iff : ∀ w, w ∈ (𝓡∂ 4).boundary X.space ↔ ‖toFun w‖ = 1

/-- Every linked ball has coordinates. -/
theorem nonempty_unitCoordinates (X : BallLink) : Nonempty (UnitCoordinates X) := by
  obtain ⟨φ, hφ⟩ := X.exists_parametrization'
  set T := Ball.paramDiffeo hφ with hT
  exact ⟨
    { toFun := fun w => UnitBall.val (T.symm w)
      inv := fun x => T (UnitBall.retract x)
      contMDiff := UnitBall.contMDiff_val.comp T.symm.contMDiff
      bijective_mfderiv := fun w => by
        rw [show (fun w => UnitBall.val (T.symm w)) = UnitBall.val ∘ T.symm from rfl,
          mfderiv_comp w ((UnitBall.contMDiff_val _).mdifferentiableAt (by simp))
            ((T.symm.contMDiff w).mdifferentiableAt (by simp))]
        exact (UnitBall.bijective_mfderiv_val _).comp
          (T.symm.mfderivToContinuousLinearEquiv (by simp) w).bijective
      contMDiffOn_inv := T.contMDiff.comp_contMDiffOn UnitBall.contMDiffOn_retract
      norm_le := fun w => UnitBall.norm_val_le _
      inv_toFun := fun w => by
        show T (UnitBall.retract (UnitBall.val (T.symm w))) = w
        rw [UnitBall.val_injective (UnitBall.coe_retract (UnitBall.norm_val_le (T.symm w))),
          T.apply_symm_apply]
      toFun_inv := fun x hx => by
        show UnitBall.val (T.symm (T (UnitBall.retract x))) = x
        rw [T.symm_apply_apply]
        exact UnitBall.coe_retract hx
      mem_boundary_iff := fun w => by
        rw [← T.image_boundary (by simp)]
        constructor
        · rintro ⟨p, hp, rfl⟩
          rw [T.symm_apply_apply]
          exact (UnitBall.isBoundaryPoint_iff p).1 hp
        · exact fun h => ⟨T.symm w, (UnitBall.isBoundaryPoint_iff _).2 h, T.apply_symm_apply w⟩ }⟩

namespace UnitCoordinates

variable {X : BallLink} (κ : UnitCoordinates X)

/-- The coordinates are injective. -/
theorem injective : Injective κ.toFun := LeftInverse.injective κ.inv_toFun

/-- A linked ball is compact. -/
theorem compactSpace (κ : UnitCoordinates X) : CompactSpace X.space :=
  ⟨by
    have h : κ.inv '' closedBall 0 1 = univ := eq_univ_of_forall fun w =>
      ⟨κ.toFun w, mem_closedBall_zero_iff.2 (κ.norm_le w), κ.inv_toFun w⟩
    exact h ▸ (isCompact_closedBall 0 1).image_of_continuousOn κ.contMDiffOn_inv.continuousOn⟩

/-- An interior point has coordinates of norm less than one. -/
theorem norm_lt_of_mem_interior {w : X.space} (hw : w ∈ (𝓡∂ 4).interior X.space) :
    ‖κ.toFun w‖ < 1 :=
  (κ.norm_le w).lt_of_ne fun h => by
    have hb := (κ.mem_boundary_iff w).2 h
    rw [← ModelWithCorners.compl_interior] at hb
    exact hb hw

/-- A point with coordinates of norm less than one is interior. -/
theorem mem_interior_of_norm_lt {w : X.space} (hw : ‖κ.toFun w‖ < 1) :
    w ∈ (𝓡∂ 4).interior X.space := by
  rw [← ModelWithCorners.compl_boundary]
  exact fun h => hw.ne ((κ.mem_boundary_iff w).1 h)

/-- A pair of tangent vectors at one point in coordinates. -/
def coordPair (p : TangentBundle (𝓡∂ 4) X.space × TangentBundle (𝓡∂ 4) X.space) : E4 × E4 × E4 :=
  (κ.toFun p.1.proj, (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun p.1.proj p.1.2 : E4),
    (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun p.2.proj p.2.2 : E4))

/-- The positive pairs of a surface in coordinates. -/
def pairs (A : OrientedSurface (𝓡∂ 4) X.space) : Set (E4 × E4 × E4) := κ.coordPair '' A.frames

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : S → X.space}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The differential of a surface read in coordinates. -/
theorem mfderiv_comp_apply (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι) (s : S)
    (v : TangentSpace (𝓡∂ 2) s) : (mfderiv (𝓡∂ 2) (𝓡 4) (κ.toFun ∘ ι) s v : E4) =
      (mfderiv (𝓡∂ 4) (𝓡 4) κ.toFun (ι s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v) : E4) :=
  DFunLike.congr_fun (mfderiv_comp s ((κ.contMDiff _).mdifferentiableAt (by simp))
    ((hι s).mdifferentiableAt (by simp))) v

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- An immersed surface stays immersed in coordinates. -/
theorem injective_mfderiv_comp (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι)
    (hd : ∀ s, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s)) (s : S) :
    Injective (mfderiv (𝓡∂ 2) (𝓡 4) (κ.toFun ∘ ι) s) := fun v w h => hd s
  ((κ.bijective_mfderiv (ι s)).1 ((κ.mfderiv_comp_apply hι s v).symm.trans
    (h.trans (κ.mfderiv_comp_apply hι s w))))

/-- The frames of a parametrised surface in coordinates are its positive pairs. -/
theorem image_coordPair (oS : Manifold.Orientation (𝓡∂ 2) S)
    (hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι) :
    κ.coordPair '' {p | ∃ (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
      p = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 0)⟩, ⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 1)⟩)} =
      positivePairs oS (κ.toFun ∘ ι) := by
  ext q
  constructor
  · rintro ⟨-, ⟨s, b, hb, rfl⟩, rfl⟩
    exact ⟨s, b, hb, Prod.ext rfl (Prod.ext (κ.mfderiv_comp_apply hι s _).symm
      (κ.mfderiv_comp_apply hι s _).symm)⟩
  · rintro ⟨s, b, hb, rfl⟩
    exact ⟨_, ⟨s, b, hb, rfl⟩, Prod.ext rfl (Prod.ext (κ.mfderiv_comp_apply hι s _).symm
      (κ.mfderiv_comp_apply hι s _).symm)⟩

/-- The two vectors of a frame have one base point. -/
theorem proj_eq_of_mem_frames {A : OrientedSurface (𝓡∂ 4) X.space}
    {p : TangentBundle (𝓡∂ 4) X.space × TangentBundle (𝓡∂ 4) X.space} (hp : p ∈ A.frames) :
    p.1.proj ∈ A.carrier ∧ p.1.proj = p.2.proj := by
  obtain ⟨T, _, _, _, _, _, o, i, -, -, -, hc, -, hf⟩ := A.exists_parametrization'
  rw [hf] at hp
  obtain ⟨s, b, -, rfl⟩ := hp
  exact ⟨hc ▸ mem_range_self s, rfl⟩

/-- Pairs over one point are known by their coordinates. -/
theorem coordPair_inj {p q : TangentBundle (𝓡∂ 4) X.space × TangentBundle (𝓡∂ 4) X.space}
    (hp : p.1.proj = p.2.proj) (hq : q.1.proj = q.2.proj) (h : κ.coordPair p = κ.coordPair q) :
    p = q := by
  obtain ⟨⟨x, u⟩, ⟨x', v⟩⟩ := p
  obtain ⟨⟨y, u'⟩, ⟨y', v'⟩⟩ := q
  simp only at hp hq
  subst hp hq
  obtain rfl : x = y := κ.injective (congrArg Prod.fst h)
  obtain rfl := (κ.bijective_mfderiv x).1 (congrArg (fun r : E4 × E4 × E4 => r.2.1) h)
  obtain rfl := (κ.bijective_mfderiv x).1 (congrArg (fun r : E4 × E4 × E4 => r.2.2) h)
  rfl

/-- Where it does not meet the second one, the union of two surfaces has the parametrisations of the
first. -/
theorem exists_param_of_notMem (A B : OrientedSurface (𝓡∂ 4) X.space) {C : Set X.space}
    (hC : C ⊆ A.carrier ∪ B.carrier)
    (hA : ∀ x ∈ A.carrier, x ∉ B.carrier → (x ∈ C ↔ x ∈ A.boundary)) {x : X.space}
    (hxA : x ∈ A.carrier) (hxB : x ∉ B.carrier) :
    ∃ (D : Set E2) (e : E2 → E4) (q₀ : E2), q₀ ∈ D ∧ 0 ≤ q₀ 0 ∧ e q₀ = κ.toFun x ∧
      IsSurfaceParam (κ.toFun '' A.carrier ∪ κ.toFun '' B.carrier) (κ.toFun '' C)
        (κ.pairs A ∪ κ.pairs B) D e := by
  obtain ⟨T, _, _, _, _, _, o, i, hi, hii, hid, hAc, hAb, hAf⟩ := A.exists_parametrization'
  obtain ⟨U, _, _, _, _, _, o', i', hi', -, -, hBc, -, -⟩ := B.exists_parametrization'
  have hcl : IsClosed (κ.toFun '' B.carrier) :=
    (hBc ▸ (isCompact_range hi'.continuous).image κ.contMDiff.continuous :
      IsCompact (κ.toFun '' B.carrier)).isClosed
  obtain ⟨s, rfl⟩ : x ∈ range i := hAc ▸ hxA
  obtain ⟨D, e, q₀, hq, hq0, he, hpar⟩ := exists_param_of_surface o (κ.contMDiff.comp hi)
    (κ.injective.comp hii) (κ.injective_mfderiv_comp hi hid) s
  rw [range_comp, ← hAc, image_comp, ← hAb, ← κ.image_coordPair o hi, ← hAf] at hpar
  have hxB' : κ.toFun (i s) ∈ (κ.toFun '' B.carrier)ᶜ := by
    rwa [mem_compl_iff, κ.injective.mem_set_image]
  refine ⟨D ∩ e ⁻¹' (κ.toFun '' B.carrier)ᶜ, e, q₀, ⟨hq, by rw [mem_preimage, he]; exact hxB'⟩,
    hq0, he, hpar.of_inter hcl.isOpen_compl ?_ ?_ fun y hy u v => ?_⟩
  · rw [union_inter_distrib_right, inter_compl_self, union_empty]
  · ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      have hzB : z ∉ B.carrier := fun h => hy (mem_image_of_mem _ h)
      have hzA : z ∈ A.carrier := by
        rw [hAc]; rw [hAb] at hz
        exact image_subset_range _ _ hz
      exact ⟨mem_image_of_mem _ ((hA z hzA hzB).2 hz), hy⟩
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      have hzB : z ∉ B.carrier := fun h => hy (mem_image_of_mem _ h)
      exact ⟨mem_image_of_mem _ ((hA z ((hC hz).resolve_right hzB) hzB).1 hz), hy⟩
  · refine (or_iff_left fun h => hy ?_).symm
    obtain ⟨p, hp, hpe⟩ := h
    rw [← show κ.toFun p.1.proj = y from congrArg Prod.fst hpe]
    exact mem_image_of_mem _ (proj_eq_of_mem_frames hp).1

/-- **The union of two surfaces.**  Two surfaces form one with edge `C` and the positive bases of
both when, away from their common points, `C` is the edge of each and, at the common points, their
union has parametrisations. -/
theorem exists_union (A B : OrientedSurface (𝓡∂ 4) X.space) {C : Set X.space}
    (hC : C ⊆ A.carrier ∪ B.carrier)
    (hA : ∀ x ∈ A.carrier, x ∉ B.carrier → (x ∈ C ↔ x ∈ A.boundary))
    (hB : ∀ x ∈ B.carrier, x ∉ A.carrier → (x ∈ C ↔ x ∈ B.boundary))
    (hseam : ∀ x ∈ A.carrier, x ∈ B.carrier → ∃ (D : Set E2) (e : E2 → E4) (q₀ : E2),
      q₀ ∈ D ∧ 0 ≤ q₀ 0 ∧ e q₀ = κ.toFun x ∧
      IsSurfaceParam (κ.toFun '' A.carrier ∪ κ.toFun '' B.carrier) (κ.toFun '' C)
        (κ.pairs A ∪ κ.pairs B) D e) :
    ∃ S : OrientedSurface (𝓡∂ 4) X.space, S.carrier = A.carrier ∪ B.carrier ∧ S.boundary = C ∧
      S.frames = A.frames ∪ B.frames := by
  obtain ⟨TA, _, _, _, _, _, oA, iA, hiA, -, -, hAc, -, -⟩ := A.exists_parametrization'
  obtain ⟨TB, _, _, _, _, _, oB, iB, hiB, -, -, hBc, -, -⟩ := B.exists_parametrization'
  have hcompact : IsCompact (κ.toFun '' A.carrier ∪ κ.toFun '' B.carrier) := by
    rw [hAc, hBc]
    exact ((isCompact_range hiA.continuous).image κ.contMDiff.continuous).union
      ((isCompact_range hiB.continuous).image κ.contMDiff.continuous)
  obtain ⟨S, _, _, _, _, _, oS, j, hj, hji, hjd, hjF, hjC, hjP⟩ :=
    exists_surface_of_params hcompact (C := κ.toFun '' C)
      (P := κ.pairs A ∪ κ.pairs B) (by rw [← image_union]; exact image_mono hC)
      (by
        rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact Or.inl (mem_image_of_mem _ (proj_eq_of_mem_frames hp).1)
        · exact Or.inr (mem_image_of_mem _ (proj_eq_of_mem_frames hp).1))
      (by
        rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · by_cases h : x ∈ B.carrier
          · exact hseam x hx h
          · exact κ.exists_param_of_notMem A B hC hA hx h
        · by_cases h : x ∈ A.carrier
          · exact hseam x h hx
          · rw [union_comm, union_comm (κ.pairs A)]
            exact κ.exists_param_of_notMem B A (hC.trans (union_comm _ _).subset) hB hx h)
  have hball : ∀ s, j s ∈ closedBall (0 : E4) 1 := fun s => by
    rcases hjF.le (mem_range_self s) with ⟨x, -, e⟩ | ⟨x, -, e⟩ <;>
      exact e ▸ mem_closedBall_zero_iff.2 (κ.norm_le x)
  have hι : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (κ.inv ∘ j) := κ.contMDiffOn_inv.comp_contMDiff hj hball
  have hκι : κ.toFun ∘ (κ.inv ∘ j) = j :=
    funext fun s => κ.toFun_inv _ (mem_closedBall_zero_iff.1 (hball s))
  refine ⟨⟨A.carrier ∪ B.carrier, C, A.frames ∪ B.frames, S, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, oS, κ.inv ∘ j, hι,
    fun s t h => hji (by rw [← congrFun hκι s, ← congrFun hκι t, comp_apply, h]; rfl),
    fun s v w h => hjd s (?_ : (mfderiv (𝓡∂ 2) (𝓡 4) j s v : E4) = mfderiv (𝓡∂ 2) (𝓡 4) j s w),
    κ.injective.image_injective ?_, κ.injective.image_injective ?_, ?_⟩, rfl, rfl, rfl⟩
  · rw [← hκι, κ.mfderiv_comp_apply hι, κ.mfderiv_comp_apply hι, h]
  · rw [image_union, ← range_comp, hκι, hjF]
  · rw [← image_comp, hκι, hjC]
  · have hset : κ.coordPair '' (A.frames ∪ B.frames) = κ.coordPair '' {p | ∃ (s : S)
        (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) ∧
        p = (⟨(κ.inv ∘ j) s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (κ.inv ∘ j) s (b 0)⟩,
          ⟨(κ.inv ∘ j) s, mfderiv (𝓡∂ 2) (𝓡∂ 4) (κ.inv ∘ j) s (b 1)⟩)} := by
      rw [κ.image_coordPair oS hι, hκι, hjP, image_union]
      rfl
    have h1 : ∀ p ∈ A.frames ∪ B.frames, p.1.proj = p.2.proj := fun p hp =>
      hp.elim (fun h => (proj_eq_of_mem_frames h).2) fun h => (proj_eq_of_mem_frames h).2
    refine Subset.antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q, hq, e⟩ := hset.le (mem_image_of_mem _ hp)
      obtain ⟨s, b, hb, rfl⟩ := hq
      exact ⟨s, b, hb, κ.coordPair_inj (h1 p hp) rfl e.symm⟩
    · obtain ⟨q, hq, e⟩ := hset.ge (mem_image_of_mem _ hp)
      obtain ⟨s, b, -, rfl⟩ := hp
      rwa [← κ.coordPair_inj (h1 q hq) rfl e]

end UnitCoordinates

end FloerLinks.LinkedBall

end
