import Canon.CobordismSingularities.Structured.Proofs.Extend.SmoothFamilies
import Canon.CobordismSingularities.Structured.Proofs.Extend.WallFacts
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.Lemmas.FurtherNotions.SingularManifold.LinkLabels
import Canon.Lemmas.FurtherNotions.SingularManifold.Proofs.Nested
import Canon.Lemmas.FurtherNotions.SingularManifold.Strata

/-!
# The cones of the space of a tuple are smooth

Off the vertex the maps from the cones of the space glued from a member of a tuple are embeddings of
smooth manifolds with structures.  In the coordinates of the ambient space the distance from a
stratum is a radial coordinate, and the point of the stratum consists of the coordinates of the
stratum; so these maps are smooth, and along the links the identification of the wall is.

## Main results

* `CobordismSingularities.StratifiedFrames.IsPlaced.contMDiffOn_of_comp`: maps to a stratum are
  smooth when they are to the ambient space, and
  `CobordismSingularities.StratifiedFrames.IsPlaced.tangentMap_eq` gives their derivatives.
* `CobordismSingularities.ConeMaps.IsGlued.exists_isSmoothCone`: the maps from the cones are smooth.
-/

open Bundle HigherBord Set Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

open Extend StrataSmoothing

variable {n k m : ℕ} {K : Fin n → ℕ} {X : StructuredSingularityDatum n k} {M : Type}
  [TopologicalSpace M]

namespace StratifiedFrames.IsPlaced

variable {S : StratifiedFrames X M} {p : X.toStructuredShape.Tuple m K 0} {β : Fin m}
  {φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k} {j : Fin (k + 1)} {r : ℕ}
  {Φ : S.Stratum j → (Fin r → ℝ) × (Fin n → ℝ)} (hΦ : S.IsPlaced p β φ j Φ)
include hΦ

/-- Points of a stratum are equal when their points in the glued space are. -/
theorem eq_of_point_eq {x y : S.Stratum j} (h : (φ x.1).point = (φ y.1).point) : x = y := by
  rw [hΦ.point_eq, hΦ.point_eq] at h
  exact hΦ.isEmbedding.injective (Prod.ext (extendZero_injective r (congrArg Prod.fst h :))
    (congrArg (fun z => z.2.1) h :))

/-- A map to a stratum is smooth when it is smooth to the Euclidean space. -/
theorem contMDiffOn_of_comp {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → S.Stratum j} {s : Set N}
    (hf : ContMDiffOn I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (fun x => Φ (f x)) s) :
    ContMDiffOn I (𝓡 (n - (j : ℕ))) ∞ f s := fun x hx =>
  contMDiffWithinAt_of_comp hΦ.isEmbedding hΦ.exists_chartAt_eq (hf x hx)

/-- The tangent vector to which a map to a stratum takes a vector is found in the Euclidean
space. -/
theorem tangentMap_eq {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {f : N → S.Stratum j}
    {x : N} (hf : MDifferentiableAt I (𝓡 (n - (j : ℕ))) f x)
    {g : TangentSpace I x →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)}
    (hg : HasMFDerivAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (fun y => Φ (f y)) x g)
    {s : S.Stratum j} (hs : f x = s) {v : TangentSpace I x} {w : TangentSpace (𝓡 (n - (j : ℕ))) s}
    (h : g v = mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ s w) :
    tangentMap I (𝓡 (n - (j : ℕ))) f ⟨x, v⟩ = ⟨s, w⟩ := by
  subst hs
  refine congrArg (TotalSpace.mk (f x)) (hΦ.injective_mfderiv (f x) ?_)
  rw [← h, ← hg.mfderiv]
  exact (congrArg (fun L => L v) (mfderiv_comp x
    ((hΦ.contMDiff.mdifferentiable (by simp)) (f x)) hf)).symm

/-- A smooth function of a stratum is near a point the restriction of a smooth function of the
Euclidean space. -/
theorem exists_extension {g : S.Stratum j → ℝ} (hg : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ) ∞ g)
    (x : S.Stratum j) :
    ∃ (O : Set ((Fin r → ℝ) × (Fin n → ℝ))) (h : (Fin r → ℝ) × (Fin n → ℝ) → ℝ), IsOpen O ∧
      Φ x ∈ O ∧ ContDiffOn ℝ ∞ h O ∧ ∀ y, Φ y ∈ O → h (Φ y) = g y := by
  obtain ⟨A, hA, hAe⟩ := hΦ.exists_chartAt_eq x
  obtain ⟨V, hV, hVs⟩ := hΦ.isEmbedding.isInducing.isOpen_iff.1
    (chartAt (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) x).open_source
  have hs : ∀ y, Φ y ∈ V ↔ y ∈ (chartAt (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) x).source :=
    fun y => Set.ext_iff.1 hVs y
  have hA' : ∀ y, extChartAt (𝓡 (n - (j : ℕ))) x y = A (Φ y) := hAe
  refine ⟨V ∩ A ⁻¹' (extChartAt (𝓡 (n - (j : ℕ))) x).target,
    fun v => g ((extChartAt (𝓡 (n - (j : ℕ))) x).symm (A v)),
    hV.inter ((isOpen_extChartAt_target x).preimage hA.continuous),
    ⟨(hs x).2 (mem_chart_source _ x),
      show A (Φ x) ∈ _ from hA' x ▸ mem_extChartAt_target x⟩,
    contMDiffOn_iff_contDiffOn.1 ((hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).comp
      hA.contMDiff.contMDiffOn fun v hv => hv.2), fun y hy => congrArg g ?_⟩
  rw [← hA']
  exact (extChartAt (𝓡 (n - (j : ℕ))) x).left_inv
    (extChartAt_source (𝓡 (n - (j : ℕ))) x ▸ (hs y).1 hy.1)

/-- The tangent vectors of a stratum with their values are in the graph. -/
theorem mem_strata {x : S.Stratum j} (v : TangentSpace (𝓡 (n - (j : ℕ))) x) :
    ((((φ x.1).point,
        (extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).1,
          (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x v).2)),
      S.frame j ⟨x, v⟩) : X.toStructuredShape.Graph j 0) ∈ p.strata j β :=
  (hΦ.mem_strata_iff x _ _).2 ⟨v, rfl, rfl⟩

/-- The points of a stratum with the values of their zero vectors are in the graph. -/
theorem mem_strata_zero (x : S.Stratum j) :
    ((((φ x.1).point, 0), S.frame j ⟨x, 0⟩) : X.toStructuredShape.Graph j 0) ∈ p.strata j β := by
  have h0 : mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ x 0 = 0 := map_zero _
  have h1 : (extendZero r (0 : Fin r → ℝ), (0 : Fin n → ℝ)) = 0 := by
    rw [extendZero_zero_vector]
    rfl
  exact (hΦ.mem_strata_iff x _ _).2 ⟨0, rfl, ((congrArg
    (fun v : (Fin r → ℝ) × (Fin n → ℝ) => (extendZero r v.1, v.2)) h0).trans h1).symm⟩

/-- The points of a stratum in the glued space depend continuously on them. -/
theorem continuous_point : Continuous fun x : S.Stratum j => (φ x.1).point := by
  rw [funext hΦ.point_eq]
  have hc := hΦ.contMDiff.continuous
  exact ((continuous_extendZero r).comp (continuous_fst.comp hc)).prodMk
    ((continuous_snd.comp hc).prodMk continuous_const)

end StratifiedFrames.IsPlaced

namespace ConeSpace

/-- The point under a point does not depend on the radial coordinate. -/
theorem stratumPoint_setRadial {l : ℕ} (i : Fin k) (a : ℝ) (x : TotalInf n l) :
    stratumPoint i (setRadial i a x) = stratumPoint i x := by
  refine Prod.ext (Set.indicator_congr fun c hc => Function.update_of_ne ?_ _ _) rfl
  rintro rfl
  exact radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _) hc

end ConeSpace

/-- A set of coordinates does not see the others. -/
theorem indicator_single_add {A : Set ℕ} {c : ℕ} (hc : c ∉ A) (b : ℝ) (q : ℕ → ℝ) :
    A.indicator (Pi.single c b + q) = A.indicator q := by
  refine Set.indicator_congr fun d hd => ?_
  have : d ≠ c := fun e => hc (e ▸ hd)
  simp [this]

/-- A coordinate replaced. -/
theorem update_single_add {c : ℕ} {q : ℕ → ℝ} (hq : q c = 0) (b b' : ℝ) :
    Function.update (Pi.single c b + q) c b' = Pi.single c b' + q := by
  funext d
  by_cases hd : d = c
  · subst hd
    simp [hq]
  · simp [hd]

/-- The coordinates of the stratum under a point. -/
noncomputable def footMap (n k i r r' : ℕ) :
    (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r' → ℝ) × (Fin n → ℝ) :=
  ((padTo r r').comp (keepCoords r (stratumCoords k (i + 1)))).prodMap
    (ContinuousLinearMap.id ℝ (Fin n → ℝ))

/-- The coordinates of the stratum under a point, in sequences. -/
theorem footMap_eq {i r r' : ℕ} {v : (Fin r → ℝ) × (Fin n → ℝ)} {v' : (Fin r' → ℝ) × (Fin n → ℝ)}
    (h1 : (stratumCoords k (i + 1)).indicator (extendZero r v.1) = extendZero r' v'.1)
    (h2 : v.2 = v'.2) : footMap n k i r r' v = v' := by
  refine Prod.ext (funext fun c => ?_) h2
  change padTo r r' (keepCoords r (stratumCoords k (i + 1)) v.1) c = v'.1 c
  rw [padTo_apply, extendZero_keepCoords, h1]
  simp [extendZero]

open scoped Classical in
/-- A radial coordinate of a point replaced. -/
noncomputable def slideMap (n k i r : ℕ) :
    ℝ × ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun c : Fin r =>
    if (c : ℕ) = radialCoord k i then ContinuousLinearMap.fst ℝ ℝ _ else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) c).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- A radial coordinate replaced, in sequences. -/
theorem slideMap_eq {i r : ℕ} {a : ℝ} {v v' : (Fin r → ℝ) × (Fin n → ℝ)}
    (h1 : Function.update (extendZero r v.1) (radialCoord k i) a = extendZero r v'.1)
    (h2 : v.2 = v'.2) : slideMap n k i r (a, v) = v' := by
  refine Prod.ext (funext fun c => ?_) h2
  have h := congrFun h1 c
  have e : ∀ v : Fin r → ℝ, extendZero r v c = v c := fun v => by simp [extendZero]
  rw [e] at h
  rw [← h]
  by_cases hc : (c : ℕ) = radialCoord k i
  · simp [slideMap, hc]
  · simp [slideMap, hc, e]

namespace ConeMaps.IsGlued

variable {S : ConeMaps X M} {p : X.toStructuredShape.Tuple m K 0} {β : Fin m}
  {w : (Fin n → ℝ) × ExtSimplex 0 → ℝ}
  {hw : ∀ i, ConeSpace.IsCollarHeight (P := p.pointSets β) (B := boxFamily p.intervals) i w}
  {φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k}
  {e : ∀ i, S.Links i ≃ₜ ConeSpace.OpenWall (p.isConfiguration_pointSets β) i}
  (hS : S.IsGlued hw φ e) {i : Fin k} {j : Fin ((i : ℕ) + 1)}
include hS

/-- A point of a lower stratum near a stratum lies on a cone, off the vertex. -/
theorem exists_cone_eq {y : S.Stratum (linkCodim j)} (hy : y ∈ S.nearStratum i j) :
    ∃ q ∈ S.coneSet i, 0 < q.1 ∧ S.cone i q = y.1 := by
  have hj : linkCodim j ≠ i.succ := fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castLE, Fin.val_succ] at this
    omega
  rcases hy with hy | ⟨q, hq, he⟩
  · exact absurd (y.2.symm.trans hy) hj
  · refine ⟨q, hq, hq.1.lt_of_ne fun h0 => hj ?_, he⟩
    have h1 : S.cone i q = q.2.param := by
      rw [← hS.isConical.cone_zero, h0]
    rw [← y.2, ← he, h1]
    exact q.2.param.2

/-- The point of the stratum under a point of a cone, and its radius. -/
theorem point_of_cone_eq {y : M} {q : ℝ × S.Links i} (hq : q ∈ S.coneSet i) (h0 : 0 < q.1)
    (he : S.cone i q = y) :
    (φ y).point = ConeSpace.setRadial i q.1 (e i q.2).1.1.point ∧
      (φ q.2.param).point = ConeSpace.stratumPoint i (φ y).point := by
  have h1 : (φ y).point = ConeSpace.setRadial i q.1 (e i q.2).1.1.point := by
    rw [← he, hS.cone_eq]
    exact (ConeSpace.cone_of_pos (hw i) (q := ⟨_, (hS.mem_coneSet_iff i q).1 hq⟩) h0).2
  refine ⟨h1, ?_⟩
  rw [h1, ConeSpace.stratumPoint_setRadial, hS.param_eq]
  rfl

/-- The projection of the points near a stratum to the stratum. -/
theorem exists_foot (hne : Nonempty (S.Stratum i.succ)) :
    ∃ foot : S.Stratum (linkCodim j) → S.Stratum i.succ, ∀ y ∈ S.nearStratum i j,
      (φ (foot y).1).point = ConeSpace.stratumPoint i (φ y.1).point := by
  have h : ∀ y : S.Stratum (linkCodim j), ∃ s : S.Stratum i.succ, y ∈ S.nearStratum i j →
      (φ s.1).point = ConeSpace.stratumPoint i (φ y.1).point := by
    intro y
    by_cases hy : y ∈ S.nearStratum i j
    · obtain ⟨q, hq, h0, he⟩ := hS.exists_cone_eq hy
      exact ⟨q.2.param, fun _ => (hS.point_of_cone_eq hq h0 he).2⟩
    · exact ⟨hne.some, fun h => absurd h hy⟩
  choose foot hfoot using h
  exact ⟨foot, hfoot⟩

/-- The points near a stratum moved to another distance from it. -/
theorem exists_slide (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    ∃ slide : ℝ × S.Stratum (linkCodim j) → S.Stratum (linkCodim j), ∀ q,
      q.2 ∈ S.nearStratum i j → 0 < q.1 → q.1 < S.width q.2 → (φ (slide q).1).point =
        ConeSpace.setRadial i q.1 (φ q.2.1).point := by
  have h : ∀ b : ℝ × S.Stratum (linkCodim j), ∃ s : S.Stratum (linkCodim j),
      b.2 ∈ S.nearStratum i j → 0 < b.1 → b.1 < S.width b.2 →
        (φ s.1).point = ConeSpace.setRadial i b.1 (φ b.2.1).point := by
    rintro ⟨a, y⟩
    by_cases hy : y ∈ S.nearStratum i j ∧ 0 < a ∧ a < S.width y
    · obtain ⟨⟨r, z⟩, hq, h0, he⟩ := hS.exists_cone_eq hy.1
      have hw' : S.width y = S.width z.param := he ▸ hS.isConical.width_cone i _ hq
      have hq' : (a, z) ∈ S.coneSet i := ⟨hy.2.1.le, hw' ▸ hy.2.2⟩
      have hc := ConeSpace.cone_of_pos (hw i) (q := ⟨_, (hS.mem_coneSet_iff i _).1 hq⟩) h0
      have hc' := ConeSpace.cone_of_pos (hw i) (q := ⟨_, (hS.mem_coneSet_iff i _).1 hq'⟩) hy.2.1
      refine ⟨⟨S.cone i (a, z), ?_⟩, fun _ _ _ => ?_⟩
      · rw [hS.codim_eq, hS.cone_eq, hc'.1, ← y.2, ← he, hS.codim_eq, hS.cone_eq]
        exact hc.1.symm
      · rw [(hS.point_of_cone_eq hq' hy.2.1 rfl).1, (hS.point_of_cone_eq hq h0 he).1,
          ConeSpace.setRadial_setRadial]
    · exact ⟨y, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hy⟩
  choose slide hslide using h
  exact ⟨slide, hslide⟩

variable
  (hcol : X.toStructuredShape.IsCollared i j w (p.strata i.succ β) (p.strata (linkCodim j) β)
    (p.walls i j β))
  (hwall : ∀ (x : S.linkPoints i j) (q : ℕ → ℝ),
    (((((φ x.1.2).point, 0), (x.1.1, 0)), (q, 0)) : WallGraph n 0) ∈ p.walls i j β →
      ∃ hq, (e i (.mk j x)).1.1 = ConeSpace.glue (p.isConfiguration_pointSets β)
        ⟨⟨linkCodim j, Nat.le_of_lt_succ j.isLt⟩, (q, (φ x.1.2).point.2), hq⟩)

include hwall in
/-- The point of a cone over a point of a link. -/
theorem point_cone_mk {x : S.linkPoints i j} {a : ℝ} (ha : 0 ≤ a) (haw : a < S.width x.1.2)
    {y : S.Stratum (linkCodim j)} (hy : y.1 = S.cone i (a, .mk j x))
    {q : FamilyVector n 0 × PointVector} (hq : q ∈ wallSource p i j β)
    (h1 : q.1.1 = (φ x.1.2).point) (h2 : q.2.1 = x.1.1) :
    (φ y.1).point =
      (Pi.single (radialCoord k i) a + (wallFun p i j β q).1, (φ x.1.2).point.2) := by
  have hreg := isRegularLink_of_isLinkFibre (X := X.toStructuredShape)
    (i.isLt.trans_le X.length_le) (X.isLink i) j
  have h0 := zero_mem_wallSource hreg hq
  rw [wallFun_fst_eq hq h0 rfl rfl]
  rw [h1, h2] at h0 ⊢
  obtain ⟨hm, he⟩ := hwall x _ (mem_walls_iff.2
    ⟨h0, Prod.ext rfl (wallFun_zero hreg h0)⟩)
  obtain ⟨hm', hx⟩ := hS.exists_cone_mk (wallFun_proj h0).2.2.1 hm he ha haw
  rw [← hy] at hx
  have hi : (φ y.1).idx = linkCodim j := (hS.codim_eq y.1).symm.trans y.2
  rw [hx] at hi ⊢
  exact ConeSpace.point_glue_of_idx_eq _ _ hi

variable {r : ℕ} {Φ : S.Stratum (linkCodim j) → (Fin r → ℝ) × (Fin n → ℝ)}
  (hΦ : S.toStratifiedFrames.IsPlaced p β φ (linkCodim j) Φ)

include hwall hcol hΦ in
/-- The tangent vectors of a lower stratum at a point of a cone. -/
theorem exists_frame_eq {x : S.linkPoints i j} {a : ℝ} (ha : 0 ≤ a) (haw : a < S.width x.1.2)
    {y : S.Stratum (linkCodim j)} (hy : y.1 = S.cone i (a, .mk j x))
    {D : (ℕ → ℝ) × (Fin n → ℝ)} {c : (X.bundle i.succ).Total}
    (hD : ((((φ x.1.2).point, D), c) : X.toStructuredShape.Graph i.succ 0) ∈ p.strata i.succ β)
    {u : ℕ → ℝ} {b : ℝ} {z} (hz : (((x.1.1, u), (b, c)), z) ∈ X.link i j) :
    ∃ v : TangentSpace (𝓡 (n - (linkCodim j : ℕ))) y, S.frame (linkCodim j) ⟨y, v⟩ = z ∧
      extendZero r (mfderiv (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v).1 =
        Pi.single (radialCoord k i) b +
          (wallFun p i j β (((φ x.1.2).point, D), (x.1.1, u))).2 ∧
      (mfderiv (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v).2 = D.2 := by
  have hq : ((((φ x.1.2).point, D), (x.1.1, u)) : FamilyVector n 0 × PointVector) ∈
      wallSource p i j β := ⟨_, hD, _, hz, rfl, rfl⟩
  have hp := hS.point_cone_mk hwall ha haw hy hq rfl rfl
  set q := wallFun p i j β (((φ x.1.2).point, D), (x.1.1, u)) with hqdef
  have hmem := (hcol (((Pi.single (radialCoord k i) a + q.1, (φ x.1.2).point.2),
    (Pi.single (radialCoord k i) b + q.2, D.2)), z) (by
      have : S.width x.1.2 = w (φ x.1.2).point.2 := hS.width_eq _
      simpa [(wallFun_proj hq).2.2.1, hqdef, ← this] using haw)).2
    ⟨_, hD, _, hz, q, mem_walls_iff.2 ⟨hq, rfl⟩, a, b, ha, rfl, rfl, rfl, rfl⟩
  rw [← hp] at hmem
  obtain ⟨v, hv, he⟩ := (hΦ.mem_strata_iff y _ _).1 hmem
  exact ⟨v, hv.symm, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

omit hS in
include hΦ in
/-- A point moved to another distance from a stratum, in coordinates. -/
theorem comp_slide {y y' : S.Stratum (linkCodim j)} {a : ℝ}
    (h : (φ y'.1).point = ConeSpace.setRadial i a (φ y.1).point) :
    Φ y' = slideMap n k i r (a, Φ y) := by
  rw [hΦ.point_eq, hΦ.point_eq] at h
  exact (slideMap_eq (congrArg Prod.fst h).symm (congrArg (fun z => z.2.1) h).symm).symm

variable {r' : ℕ} {Ψ : S.Stratum i.succ → (Fin r' → ℝ) × (Fin n → ℝ)}
  (hΨ : S.toStratifiedFrames.IsPlaced p β φ i.succ Ψ)

omit hS in
include hΦ hΨ in
/-- The projection to the stratum, in coordinates. -/
theorem comp_foot {y : S.Stratum (linkCodim j)} {s : S.Stratum i.succ}
    (h : (φ s.1).point = ConeSpace.stratumPoint i (φ y.1).point) :
    Ψ s = footMap n k i r r' (Φ y) := by
  rw [hΨ.point_eq, hΦ.point_eq] at h
  exact (footMap_eq (congrArg Prod.fst h).symm (congrArg (fun z => z.2.1) h).symm).symm

include hwall hcol hΦ hΨ in
/-- Along the links the maps from the cones are continuous families of smooth maps. -/
theorem exists_isSmoothFamily {g : S.Stratum (linkCodim j) → ℝ}
    (hg : ContMDiff (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ) ∞ g) {x₀ : S.linkPoints i j}
    (hx₀ : x₀ ∈ S.openLinkPoints i j) {a : ℝ} (ha : 0 < a) (haw : a < S.width x₀.1.2) :
    ∃ (U : Set (S.Stratum i.succ)) (O : Set (ℕ → ℝ)) (N : ℕ)
      (F : S.Stratum i.succ → (Fin N → ℝ) → (Fin 1 → ℝ)), IsOpen U ∧ x₀.1.2 ∈ U ∧ IsOpen O ∧
      x₀.1.1 ∈ O ∧ IsSmoothFamily U F ∧ ∀ x ∈ S.openLinkPoints i j, x.1.1 ∈ O → x.1.2 ∈ U →
      a < S.width x.1.2 → ∀ y : S.Stratum (linkCodim j), y.1 = S.cone i (a, .mk j x) →
      ∀ u z, (((x.1.1, u), (0, S.frame i.succ ⟨x.1.2, 0⟩)), z) ∈ X.link i j →
        ∃ e' u' : Fin N → ℝ, x.1.1 = extendZero N e' ∧ u = extendZero N u' ∧ g y = F x.1.2 e' 0 ∧
          ∀ t : TangentSpace (𝓡 (n - (linkCodim j : ℕ))) y,
            S.frame (linkCodim j) ⟨y, t⟩ = z →
            mfderiv (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ) g y t = fderiv ℝ (F x.1.2) e' u' 0 := by
  let P : S.Stratum i.succ → TotalInf n 0 := fun s => (φ s.1).point
  have hP : Continuous P := hΨ.continuous_point
  let y₀ : S.Stratum (linkCodim j) := ⟨_, hS.isConical.codim_cone i j x₀ a hx₀ ha haw⟩
  obtain ⟨O, h, hO, hyO, hh, hhg⟩ := hΦ.exists_extension hg y₀
  -- the family of the wall
  have hq₀ : ((P x₀.1.2, 0), (x₀.1.1, 0)) ∈ wallSource p i j β :=
    mem_wallSource_iff.2 ⟨_, hΨ.mem_strata_zero x₀.1.2, rfl, x₀.2⟩
  obtain ⟨U, hU, hxU, R, R', Θ, hΘ, hr⟩ :=
    (p.2.2.2.1 i j β).choose_spec.2.2.2.2.2.2 _ hq₀
  obtain ⟨e₀, u₀, he₀, hv₀⟩ := hr _ hq₀ hxU rfl
  -- the points of the cones in coordinates
  let A : (Fin R' → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (padTo R' r).prodMap (ContinuousLinearMap.id ℝ _)
  let ρ : (Fin r → ℝ) × (Fin n → ℝ) :=
    (fun d => (Pi.single (radialCoord k i) a : ℕ → ℝ) d, 0)
  have hA : ∀ {q : FamilyVector n 0 × PointVector} {x : S.linkPoints i j}
      {y : S.Stratum (linkCodim j)} {v : Fin R' → ℝ}, q ∈ wallSource p i j β →
      q.1.1 = P x.1.2 → q.2.1 = x.1.1 → a < S.width x.1.2 → y.1 = S.cone i (a, .mk j x) →
      (wallFun p i j β q).1 = extendZero R' v → ρ + A (v, (P x.1.2).2.1) = Φ y := by
    intro q x y v hq h1 h2 haw hy hv
    have hp := hS.point_cone_mk hwall ha.le haw hy hq h1 h2
    rw [hΦ.point_eq, hv] at hp
    refine Prod.ext (funext fun d => ?_) ((zero_add _).trans (congrArg (fun z => z.2.1) hp).symm)
    have h3 := congrFun (congrArg Prod.fst hp) d
    simp only [extendZero, dif_pos d.is_lt] at h3
    exact (congrArg _ (padTo_apply v d)).trans h3.symm
  have hP2 : Continuous fun s => (P s).2.1 := (continuous_fst.comp continuous_snd).comp hP
  have hA' : ContDiff ℝ ∞ fun z => ρ + A z := contDiff_const.add A.contDiff
  obtain ⟨U', N', F, hU', hxU', hUU, hN', heN, hF, hval⟩ := exists_isSmoothFamily_comp
    (hU.preimage hP) hxU (Ψ := fun s => Θ (P s)) (c := fun s => (P s).2.1)
    (g := fun z (_ : Fin 1) => h (ρ + A z)) (O := (fun z => ρ + A z) ⁻¹' O)
    (K := {e₀}) ⟨fun s hs => hΘ.1 _ hs, fun q => (hΘ.2 q).comp
      (f := fun z : S.Stratum i.succ × (Fin R → ℝ) => (P z.1, z.2))
      ((hP.comp continuous_fst).prodMk continuous_snd).continuousOn fun z hz => hz⟩
    hP2.continuousOn (hO.preimage hA'.continuous)
    (contDiffOn_pi.2 fun _ => hh.comp hA'.contDiffOn fun z hz => hz) isCompact_singleton
    (by
      rintro _ rfl
      change ρ + A _ ∈ O
      rwa [hA hq₀ rfl rfl haw (y := y₀) rfl (congrArg Prod.fst hv₀)])
  have hcut : ∀ (x : ℕ → ℝ) (e : Fin R → ℝ), x = extendZero R e → (fun d : Fin R => x d) = e := by
    rintro x e rfl
    funext d
    simp [extendZero]
  refine ⟨U', (fun v (d : Fin R) => v d) ⁻¹' N', R, F, hU', hxU',
    hN'.preimage (continuous_pi fun d => continuous_apply _), ?_, hF, ?_⟩
  · change (fun d : Fin R => x₀.1.1 d) ∈ N'
    rw [hcut _ _ (congrArg Prod.fst he₀)]
    exact heN rfl
  · intro x _ hxO hxU haw y hy u z hz
    have hq : ((P x.1.2, 0), (x.1.1, u)) ∈ wallSource p i j β :=
      ⟨_, hΨ.mem_strata_zero x.1.2, _, hz, rfl, rfl⟩
    obtain ⟨e', u', he, hv⟩ := hr _ hq (hUU hxU) rfl
    obtain ⟨hzO, hFe, hFd⟩ := hval _ hxU e'
      (mem_of_eq_of_mem (hcut _ _ (congrArg Prod.fst he)).symm hxO)
    have hy' := hA hq rfl rfl haw hy (congrArg Prod.fst hv)
    refine ⟨e', u', congrArg Prod.fst he, congrArg Prod.snd he, ?_, fun t ht => ?_⟩
    · rw [hFe]
      change g y = h (ρ + A _)
      rw [hy', hhg y (hy' ▸ hzO)]
    · obtain ⟨t', ht', h1, h2⟩ :=
        hS.exists_frame_eq hcol hwall hΦ ha.le haw hy (hΨ.mem_strata_zero x.1.2) hz
      obtain rfl : t = t' := S.frame_injective y (ht.trans ht'.symm)
      have hyO : Φ y ∈ O := hy' ▸ hzO
      have hdh : HasFDerivAt h (fderiv ℝ h (Φ y)) (Φ y) :=
        ((hh.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt
      have hdg := (hdh.hasMFDerivAt.comp y
        ((hΦ.contMDiff.mdifferentiable (by simp)) y).hasMFDerivAt).congr_of_eventuallyEq
          (f₁ := g) (Filter.eventually_of_mem
            ((hO.preimage hΦ.contMDiff.continuous).mem_nhds hyO) fun y hy => (hhg y hy).symm)
      have hdA : HasFDerivAt (fun z (_ : Fin 1) => h (ρ + A z))
          (ContinuousLinearMap.pi fun _ => (fderiv ℝ h (Φ y)).comp A)
          (Θ (P x.1.2) e', (P x.1.2).2.1) :=
        hasFDerivAt_pi.2 fun _ => HasFDerivAt.comp _ (hy'.symm ▸ hdh) (A.hasFDerivAt.const_add ρ)
      rw [hdg.mfderiv, hFd, hdA.fderiv]
      refine congrArg (fderiv ℝ h (Φ y)) (Prod.ext (funext fun d => ?_) h2)
      have h3 := congrFun (h1.trans (congrArg _ (congrArg Prod.snd hv))) d
      rw [Pi.single_zero, zero_add] at h3
      exact ((padTo_apply _ d).trans (h3.symm.trans (by simp [extendZero]))).symm

include hwall hcol hΦ hΨ in
/-- The maps from the cones are smooth. -/
theorem exists_isSmoothCone (hne : Nonempty (S.Stratum i.succ)) :
    ∃ height foot slide, S.IsSmoothCone i j height foot slide := by
  obtain ⟨foot, hfoot⟩ := hS.exists_foot (j := j) hne
  obtain ⟨slide, hslide⟩ := hS.exists_slide i j
  let ℓ : (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] ℝ :=
    (radialFunctional r k i).comp (ContinuousLinearMap.fst ℝ _ _)
  have hℓ : ∀ v, ℓ v = extendZero r v.1 (radialCoord k i) := fun v =>
    radialFunctional_apply r k i v.1
  have hfs : ContMDiffOn (𝓡 (n - (linkCodim j : ℕ))) (𝓡 (n - (i.succ : ℕ))) ∞ foot
      (S.nearStratum i j) :=
    hΨ.contMDiffOn_of_comp (((footMap n k i r r').contMDiff.comp hΦ.contMDiff).contMDiffOn.congr
      fun y hy => comp_foot hΦ hΨ (hfoot y hy))
  have hss : ContMDiffOn (𝓘(ℝ).prod (𝓡 (n - (linkCodim j : ℕ))))
      (𝓡 (n - (linkCodim j : ℕ))) ∞ slide
      {q | q.2 ∈ S.nearStratum i j ∧ 0 < q.1 ∧ q.1 < S.width q.2} :=
    hΦ.contMDiffOn_of_comp (((slideMap n k i r).contMDiff.comp
      (contMDiff_fst.prodMk_space (hΦ.contMDiff.comp contMDiff_snd))).contMDiffOn.congr
      fun q hq => comp_slide hΦ (hslide q hq.1 hq.2.1 hq.2.2))
  have hdΦ : ∀ y, HasMFDerivAt (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y
      (mfderiv (𝓡 (n - (linkCodim j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y) := fun y =>
    ((hΦ.contMDiff.mdifferentiable (by simp)) y).hasMFDerivAt
  have hnear : IsOpen (S.nearStratum i j) :=
    (hS.isConical.isOpen_near i).preimage continuous_subtype_val
  have happly : ∀ x ∈ S.openLinkPoints i j, ∀ a, 0 < a → a < S.width x.1.2 →
      ∀ y : S.Stratum (linkCodim j), y.1 = S.cone i (a, .mk j x) →
        ℓ (Φ y) = a ∧ foot y = x.1.2 ∧ ∀ a', 0 < a' → a' < S.width x.1.2 →
          (slide (a', y)).1 = S.cone i (a', .mk j x) := by
    intro x hx a ha haw y hy
    have hq : (a, .mk j x) ∈ S.coneSet i := ⟨ha.le, haw⟩
    obtain ⟨h1, h2⟩ := hS.point_of_cone_eq hq ha hy.symm
    have hn : y ∈ S.nearStratum i j := Or.inr ⟨_, hq, hy.symm⟩
    refine ⟨?_, hΨ.eq_of_point_eq ((hfoot y hn).trans h2.symm), fun a' ha' haw' => ?_⟩
    · have h3 : ℓ (Φ y) = ConeSpace.radial i (φ y.1).point :=
        (hℓ _).trans (congrFun (congrArg Prod.fst (hΦ.point_eq y)) _).symm
      rw [h3, h1]
      exact ConeSpace.radial_setRadial_self i a _
    · have hw' : S.width y = S.width x.1.2 := hy ▸ hS.isConical.width_cone i _ hq
      have hy' := hS.isConical.codim_cone i j x a' hx ha' haw'
      refine congrArg Subtype.val (hΦ.eq_of_point_eq (x := slide (a', y)) (y := ⟨_, hy'⟩) ?_)
      rw [hslide (a', y) hn ha' (hw' ▸ haw'), h1, ConeSpace.setRadial_setRadial]
      exact (hS.point_of_cone_eq (q := (a', .mk j x)) ⟨ha'.le, haw'⟩ ha' rfl).1.symm
  refine ⟨fun y => ℓ (Φ y), foot, slide, (ℓ.contMDiff.comp hΦ.contMDiff).contMDiffOn, hfs, hss,
    happly, ?_, ?_, ?_⟩
  · intro x hx a ha haw y hy u b v z hz
    obtain ⟨t, ht, h1, h2⟩ := hS.exists_frame_eq hcol hwall hΦ ha.le haw hy (hΨ.mem_strata v) hz
    obtain ⟨-, h3, -, h4⟩ := wallFun_proj (p := p) (i := i) (j := j) (β := β)
      ⟨_, hΨ.mem_strata v, _, hz, rfl, rfl⟩
    have hN := hnear.mem_nhds (show y ∈ S.nearStratum i j from Or.inr ⟨_, ⟨ha.le, haw⟩, hy.symm⟩)
    refine ⟨t, ht, ?_, hΨ.tangentMap_eq ((hfs.contMDiffAt hN).mdifferentiableAt (by simp))
        (((footMap n k i r r').hasMFDerivAt.comp y (hdΦ y)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hN fun y hy => comp_foot hΦ hΨ (hfoot y hy)))
        (happly x hx a ha haw y hy).2.1 (footMap_eq ?_ h2)⟩
    · refine (congrArg (fun L => L t) (ℓ.hasMFDerivAt.comp y (hdΦ y)).mfderiv).trans
        ((hℓ _).trans ((congrFun h1 _).trans ?_))
      rw [Pi.add_apply, h4, Pi.single_eq_same, add_zero]
    · exact (congrArg _ h1).trans
        ((indicator_single_add
          (radialCoord_notMem_stratumCoords i.isLt (Nat.lt_succ_self _)) _ _).trans h3)
  · intro x hx a ha haw y hy u b b' v z z' hz hz' t ht a' ha' haw'
    let y' : S.Stratum (linkCodim j) := ⟨_, hS.isConical.codim_cone i j x a' hx ha' haw'⟩
    obtain ⟨t', ht', h1, h2⟩ :=
      hS.exists_frame_eq hcol hwall hΦ ha.le haw hy (hΨ.mem_strata v) hz'
    obtain rfl : t = t' := S.frame_injective y (ht.trans ht'.symm)
    obtain ⟨t', rfl, h3, h4⟩ :=
      hS.exists_frame_eq hcol hwall hΦ ha'.le haw' (y := y') rfl (hΨ.mem_strata v) hz
    obtain ⟨-, -, -, h5⟩ := wallFun_proj (p := p) (i := i) (j := j) (β := β)
      ⟨_, hΨ.mem_strata v, _, hz, rfl, rfl⟩
    have hq : (a, .mk j x) ∈ S.coneSet i := ⟨ha.le, haw⟩
    have hN : {q : ℝ × S.Stratum (linkCodim j) | q.2 ∈ S.nearStratum i j ∧ 0 < q.1 ∧
        q.1 < S.width q.2} ∈ 𝓝 (a', y) :=
      ((hnear.preimage continuous_snd).inter ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst (S.continuous_width.comp
          (continuous_subtype_val.comp continuous_snd))))).mem_nhds
        ⟨Or.inr ⟨_, hq, hy.symm⟩, ha',
          haw'.trans_eq (hy ▸ hS.isConical.width_cone i _ hq).symm⟩
    have h1' := hasMFDerivAt_fst (I := 𝓘(ℝ)) (I' := 𝓡 (n - (linkCodim j : ℕ))) (a', y)
    have h2' := (hdΦ y).comp (a', y)
      (hasMFDerivAt_snd (I := 𝓘(ℝ)) (I' := 𝓡 (n - (linkCodim j : ℕ))) (a', y))
    have hd : HasMFDerivAt (𝓘(ℝ).prod (𝓡 (n - (linkCodim j : ℕ))))
        𝓘(ℝ, ℝ × ((Fin r → ℝ) × (Fin n → ℝ)))
        (fun q : ℝ × S.Stratum (linkCodim j) => (q.1, Φ q.2)) (a', y) _ :=
      ⟨h1'.1.prodMk h2'.1, h1'.2.prodMk h2'.2⟩
    refine congrArg (S.frame (linkCodim j)) (hΦ.tangentMap_eq
      ((hss.contMDiffAt hN).mdifferentiableAt (by simp))
      (((slideMap n k i r).hasMFDerivAt.comp (a', y) hd).congr_of_eventuallyEq
        (Filter.eventually_of_mem hN fun q hq => comp_slide hΦ (hslide q hq.1 hq.2.1 hq.2.2)))
      (Subtype.ext ((happly x hx a ha haw y hy).2.2 a' ha' haw'))
      (slideMap_eq ?_ (h2.trans h4.symm)))
    exact (congrArg (fun q => Function.update q _ _) h1).trans
      ((update_single_add h5 _ _).trans h3.symm)
  · exact fun _ hg _ hx _ ha haw => hS.exists_isSmoothFamily hcol hwall hΦ hΨ hg hx ha haw

end ConeMaps.IsGlued

end CobordismSingularities
