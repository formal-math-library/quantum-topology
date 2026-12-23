import Canon.Lemmas.Manifold.InequalityDomain
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.HalfRetract
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabTangent
import Canon.Lemmas.FurtherNotions.FilledBordism.WholeBordism
import Canon.Lemmas.FurtherNotions.FilledBordism.Witnesses.EveryObject

/-!
# The coloured boundary between two heights of a cell

The coloured boundary of a cell of the bordisms with coloured boundary, between two heights, is a
compact oriented 3-manifold.  It is a face of the 4-manifold of the cell.

## Main results

* `FurtherNotions.mem_tangentSpace_inter_hyperplane`: the tangent vectors of a submanifold on a
  hyperplane.
* `FurtherNotions.exists_wallManifold`: the 3-manifold, and its boundary.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

/-- The part of a submanifold on a hyperplane that it crosses transversally has the tangent vectors
along the hyperplane. -/
theorem mem_tangentSpace_inter_hyperplane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} {N : Set V} {L : V →L[ℝ] ℝ} (hN : IsSubmanifold m N) {x v : V}
    (hx : x ∈ N) (hx0 : L x = 0) (hL : ∃ u ∈ tangentSpace N x, L u ≠ 0) (hv : v ∈ tangentSpace N x)
    (hv0 : L v = 0) : v ∈ tangentSpace (N ∩ {y | L y = 0}) x := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, F, -, hF⟩ := hN x hx
  obtain ⟨u, hu, hu0⟩ := hL
  rw [tangentSpace_eq_ker hF hx] at hu hv
  have h := tangentSpace_eq_ker (hF.inter_level L hu hu0) ⟨hx, rfl⟩
  rw [hx0] at h
  refine h.ge ?_
  show fderiv ℝ _ x v = 0
  rw [(HasFDerivAt.finCons (L.hasFDerivAt.sub_const 0)
    (hF.1.differentiable (by simp) _).hasFDerivAt).fderiv]
  exact funext fun i => Fin.cases hv0 (fun i => congrFun hv i) i

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {s t : ℝ}

/-- **The coloured boundary of a cell between two heights is a compact oriented 3-manifold.**  Its
boundary consists of its points at the two heights, which it crosses there. -/
theorem exists_wallManifold
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 K))) _⦋0⦌}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) c = p)
    (hs : 0 < s) (hs' : s < 1) (ht' : 0 < t) (ht : t < 1) {a b : ℝ} (ha : height p 0 s = a)
    (hb : height p (Fin.last _) t = b) (hab : a < b) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (oM : Manifold.Orientation (𝓡∂ 3) M) (r : ℕ) (j : M → (Fin r → ℝ) × (Fin 4 → ℝ)),
      IsFace (positiveFrames hφ c s t) {y | y.1 0 = 0} (fun v => v.1 0) oM j ∧
      ∀ x, ((𝓡∂ 3).IsBoundaryPoint x ↔ (j x).2 3 = a ∨ (j x).2 3 = b) ∧
        ((𝓡∂ 3).IsBoundaryPoint x →
          ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j x v).2 3 ≠ 0) := by
  obtain ⟨r, hr⟩ := exists_strSimplex p
  obtain ⟨σ, hσI, htr, hG⟩ := hr r le_rfl
  have haI : a ∈ Icc ((σ.I 3).a 0 (ExtSimplex.vertex 0)) ((σ.I 3).b 0 (ExtSimplex.vertex 0)) := by
    rw [hσI, ← ha]
    exact ⟨le_height hs.le 0, height_le hs'.le 0⟩
  have hbI : b ∈ Icc ((σ.I 3).a (Fin.last _) (ExtSimplex.vertex 0))
      ((σ.I 3).b (Fin.last _) (ExtSimplex.vertex 0)) := by
    rw [hσI, ← hb]
    exact ⟨le_height ht'.le _, height_le ht.le _⟩
  let V := (Fin r → ℝ) × (Fin 4 → ℝ)
  let B : Set V := bordismPoints σ.toPBordSimplex
  let L : V →L[ℝ] ℝ := wallCoord r 4
  have hB : IsSubmanifold (3 + 1) B := σ.isSubmanifold_base
  have hcross : ∀ y ∈ B, L y = 0 → ∃ v ∈ tangentSpace B y, L v ≠ 0 := fun y hy h0 => by
    obtain ⟨v, hv, hv0⟩ := ((isSubmersiveOnAt_iff_map_tangentSpace hy).1
      (isSubmersiveOnAt_bordismPoints htr hy h0)).2.ge (trivial : (1 : ℝ) ∈ ⊤)
    exact ⟨v, hv, ne_of_eq_of_ne hv0 one_ne_zero⟩
  have hN := isSubmanifold_inter_hyperplane hB hcross
  -- the inequalities
  let ℓ : Fin 2 → V →L[ℝ] ℝ := ![heightCoord r 3, -heightCoord r 3]
  let τ : Fin 2 → ℝ := ![a, -b]
  have hinj : ∀ y : V, {l | ℓ l y = τ l}.Subsingleton := fun y => by
    have h : ℓ 0 y = τ 0 → ℓ 1 y = τ 1 → False := fun h0 h1 =>
      hab.ne ((show heightCoord r 3 y = a from h0).symm.trans (neg_inj.1 h1))
    intro i hi j hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h hi hj).elim
    · exact (h hj hi).elim
    · rfl
  have hvec : ∀ y ∈ B, ∀ u : Fin 2 → ℝ, ∃ v ∈ tangentSpace B y, (L y = 0 → L v = 0) ∧
      ∀ l, ℓ l y = τ l → ℓ l v = u l := fun y hy u => by
    obtain ⟨v, hv, h0, h1, h2⟩ :=
      exists_mem_tangentSpace_of_heights htr hab haI hbI hy ![0, u 0, -u 1]
    exact ⟨v, hv, h0, Fin.forall_fin_two.2 ⟨h1, fun h => neg_eq_iff_eq_neg.2 (h2 (neg_inj.1 h))⟩⟩
  have hregW : ∀ y ∈ B, (∀ l, τ l ≤ ℓ l y) →
      InjOn (fun _ => (0 : Fin (3 + 1))) {l | ℓ l y = τ l} ∧
        ∀ u : Fin 2 → ℝ, ∃ v ∈ tangentSpace B y, ∀ l, ℓ l y = τ l → ℓ l v = u l :=
    fun y hy _ => ⟨(hinj y).injOn _, fun u => (hvec y hy u).imp fun v hv => ⟨hv.1, hv.2.2⟩⟩
  have hregM : ∀ y ∈ B ∩ {y | L y = 0}, (∀ l, τ l ≤ ℓ l y) →
      InjOn (fun _ => (0 : Fin 3)) {l | ℓ l y = τ l} ∧
        ∀ u : Fin 2 → ℝ, ∃ v ∈ tangentSpace (B ∩ {y | L y = 0}) y,
          ∀ l, ℓ l y = τ l → ℓ l v = u l :=
    fun y hy _ => ⟨(hinj y).injOn _, fun u => (hvec y hy.1 u).imp fun v hv =>
      ⟨mem_tangentSpace_inter_hyperplane hB hy.1 hy.2 (hcross y hy.1 hy.2) hv.1 (hv.2.1 hy.2),
        hv.2.2⟩⟩
  have hI : ∀ n : ℕ, range (𝓡∂ (n + 1)) = {z | ∀ j ∈ ({0} : Set (Fin (n + 1))), 0 ≤ z j} :=
    fun n => (range_modelWithCornersEuclideanHalfSpace (n + 1)).trans (by simp)
  have hW := fun x => (exists_domainChart_of_inequalities (hI 3) (fun _ => rfl) hB hregW x).imp
    fun _ h => h.1
  have hM := fun x => (exists_domainChart_of_inequalities (hI 2) (fun _ => rfl) hN hregM x).imp
    fun _ h => h.1
  let W : Set V := {y | y ∈ B ∧ ∀ l, τ l ≤ ℓ l y}
  let M : Set V := {y | y ∈ B ∩ {y | L y = 0} ∧ ∀ l, τ l ≤ ℓ l y}
  have hmem : ∀ y, (∀ l, τ l ≤ ℓ l y) ↔ a ≤ y.2 3 ∧ y.2 3 ≤ b := fun y =>
    Fin.forall_fin_two.trans (and_congr Iff.rfl neg_le_neg_iff)
  let _ := DomainChart.chartedSpace hW
  let _ := DomainChart.chartedSpace hM
  have := DomainChart.isManifold hW
  have := DomainChart.isManifold hM
  have hval := DomainChart.contMDiff_val hW
  have hvalM := DomainChart.contMDiff_val hM
  let ι : M → W := fun x => ⟨x, x.2.1.1, x.2.2⟩
  have hι : ContMDiff (𝓡∂ 3) (𝓡∂ 4) ∞ ι := fun x =>
    DomainChart.contMDiffAt_of_comp_val hW (𝓡∂ 3) ι x (hvalM x)
  have hder : ∀ x v, mfderiv (𝓡∂ 3) 𝓘(ℝ, V) (Subtype.val : M → V) x v =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : W → V) (ι x) (mfderiv (𝓡∂ 3) (𝓡∂ 4) ι x v) :=
    fun x v =>
      mfderiv_comp_apply x (hval.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp)) v
  -- it is oriented as the level set of the distance behind the hyperplane
  obtain ⟨oW, hoW⟩ := σ.exists_orientation_of_forall_mem hφ (J := (Subtype.val : W → V)) hval
    (DomainChart.injective_mfderiv_val hW) fun w => w.2.1
  have hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ ((-L) ∘ (Subtype.val : W → V)) :=
    (-L).contMDiff.comp hval
  have hdg : ∀ (w : W) v, mvfderiv (𝓡∂ 4) ((-L) ∘ (Subtype.val : W → V)) w v =
      -L (mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : W → V) w v) := fun w v => by
    refine (mfderiv_comp_apply w (-L).differentiableAt.mdifferentiableAt
      (hval.mdifferentiableAt (by simp)) v).trans ?_
    rw [mfderiv_eq_fderiv, (-L).fderiv]
    rfl
  have hreg : ∀ w : W, (-L) w = 0 → ∀ s : ℝ, ∃ v,
      mvfderiv (𝓡∂ 4) ((-L) ∘ (Subtype.val : W → V)) w v = s := fun w hw s => by
    obtain ⟨e, he, he1⟩ := hcross w w.2.1 (neg_eq_zero.1 hw)
    obtain ⟨v, hv⟩ := exists_mfderiv_eq_of_mem_tangentSpace finrank_euclideanSpace_fin hB
      (hval.mdifferentiableAt (by simp)) (.of_forall fun w : W => w.2.1)
      (DomainChart.injective_mfderiv_val hW w) (Submodule.smul_mem _ (-s / L e) he)
    refine ⟨v, ?_⟩
    rw [hdg, hv]
    simp [he1]
  obtain ⟨oM, hoM, -⟩ : ∃! oM : Manifold.Orientation (𝓡∂ 3) M,
      Published3.IsOrientedLevelSet oM ι oW ((-L) ∘ (Subtype.val : W → V)) 0 := by
    refine Published3.existsUnique_isOrientedLevelSet oW hg (fun w _ hw =>
      ⟨hg.mdifferentiableAt (by simp), hreg w hw⟩) hι
      (Topology.IsEmbedding.of_comp hι.continuous continuous_subtype_val .subtypeVal)
      (fun x v v' h => DomainChart.injective_mfderiv_val hM x ?_) ?_ (by simp)
    · rw [hder, hder, h]
    · refine Subset.antisymm ?_ fun w hw => ⟨⟨w, ⟨w.2.1, neg_eq_zero.1 hw⟩, w.2.2⟩, rfl⟩
      rintro _ ⟨x, rfl⟩
      exact neg_eq_zero.2 x.2.1.2
  have hframe : ∀ x : M, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡∂ 3) x)) (ν : Ambient), b.orientation = oM.toFun x ∧ ν.1 0 < 0 ∧
      (extend (x : V), Fin.cons ν fun i => extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, V) (Subtype.val : M → V) x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ positiveFrames hφ c s t := fun x => by
      let D := mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : W → V) (ι x)
      obtain ⟨b, q, hb', hq⟩ := hoW (ι x)
      obtain ⟨e, ν, he, hν, q', hq'⟩ := exists_frame_level hφ σ hoM x
        ((extendZeroProd r 4).comp D.toLinearMap) hb' hq
      have hx := (hmem _).1 x.2.2
      refine ⟨e, extendZeroProd r 4 (D ν), he,
        (firstCoord_apply _).symm.trans_lt (neg_pos.1 (hν.trans_eq (hdg _ _))),
        (mem_positiveFrames_iff hp).2 ⟨⟨ha.trans_le hx.1, hx.2.trans_eq hb.symm⟩, q',
          fun i => hG.ge ⟨?_, x.2.1.2.symm.trans_le (firstCoord_apply _).le⟩⟩⟩
      exact (congrArg (fun u : Fin 4 → Ambient => ((Total.toInf (x.1.1, x.1.2,
        ExtSimplex.vertex 0), u i), (⟨OrthonormalFrameB.proj (φ q'),
          OrthonormalFrameB.basis (φ q') i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈
            σ.graphInf) (congrArg (Fin.cons (extendZeroProd r 4 (D ν)))
              (funext fun l => (congrArg extend (hder x _)).symm))).mp (hq' i)
  have hrange : (range fun x : M => extend (x : V)) =
      {y | y.1 0 = 0} ∩ Prod.fst '' positiveFrames hφ c s t := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨b, ν, -, -, h⟩ := hframe x
      exact ⟨(firstCoord_apply _).symm.trans x.2.1.2, _, h, rfl⟩
    · rintro _ ⟨hw0, w, hw, rfl⟩
      obtain ⟨hw3, q', hq'⟩ := (mem_positiveFrames_iff hp).1 hw
      obtain ⟨⟨⟨⟨y, v⟩, hy, hv⟩, h1⟩, -⟩ := hG.le (hq' 0)
      have hy1 : extendZero r y.1 = w.1.1 := congrArg (fun z => z.1.1.1) h1
      have hy2 : y.2.1 = w.1.2 := congrArg (fun z => z.1.1.2.1) h1
      refine ⟨⟨(y.1, y.2.1), ⟨?_, ?_⟩, (hmem _).2 ⟨?_, ?_⟩⟩, Prod.ext hy1 hy2⟩
      · exact (congrArg (fun s => (y.1, y.2.1, s) ∈ σ.M) (ExtSimplex.eq_vertex_zero y.2.2)).mp hy
      · exact (firstCoord_apply _).trans ((congrFun hy1 0).trans hw0)
      · exact ha.symm.trans_le (hw3.1.trans_eq (congrFun hy2 3).symm)
      · exact (congrFun hy2 3).trans_le (hw3.2.trans_eq hb)
  have : CompactSpace M := by
    have hc := (isCompact_image_positiveFrames hφ c hs ht).inter_left
      (isClosed_eq (g := fun _ => 0) ((continuous_apply 0).comp continuous_fst) continuous_const)
    replace hc := hrange.symm ▸ hc
    rw [← image_univ] at hc
    exact isCompact_univ_iff.1 (((LinearMap.isClosedEmbedding_of_injective
      (f := extendZeroProd r 4) (LinearMap.ker_eq_bot.2
        (extendZeroProd_injective r 4))).isEmbedding.comp .subtypeVal).isCompact_iff.2 hc)
  refine ⟨M, _, _, inferInstance, inferInstance, inferInstance, oM, r, Subtype.val,
    ⟨hvalM, Subtype.val_injective, hrange, hframe⟩, fun x => ?_⟩
  have hx := (hmem _).1 x.2.2
  have hbd : (𝓡∂ 3).IsBoundaryPoint x ↔ x.1.2 3 = a ∨ x.1.2 3 = b := by
    have h1 := isInteriorPoint_iff_of_inequalities (hI 2) (fun _ => rfl) hN hregM
      (by rw [interior_range_modelWithCornersEuclideanHalfSpace]; simp) x
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    refine (not_congr h1).trans ?_
    rw [not_forall, Fin.exists_fin_two]
    exact or_congr (not_lt.trans hx.1.ge_iff_eq') (not_lt.trans
      (neg_le_neg_iff.trans hx.2.ge_iff_eq))
  refine ⟨hbd, fun h => ?_⟩
  obtain ⟨v, hv, hv1⟩ := (hregM x x.2.1 x.2.2).2 fun _ => 1
  obtain ⟨u, hu⟩ := exists_mfderiv_eq_of_mem_tangentSpace finrank_euclideanSpace_fin hN
    (hvalM.mdifferentiableAt (by simp)) (.of_forall fun x : M => x.2.1)
    (DomainChart.injective_mfderiv_val hM x) hv
  refine ⟨u, fun h0 => ?_⟩
  rw [hu] at h0
  rcases hbd.1 h with h | h
  · exact zero_ne_one (h0.symm.trans (hv1 0 h))
  · exact zero_ne_one ((neg_eq_zero.2 h0).symm.trans (hv1 1 (congrArg Neg.neg h)))

end FurtherNotions
