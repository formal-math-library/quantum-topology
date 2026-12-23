import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Checks.UncollaredBordism
import Canon.Lemmas.Manifold.FundamentalCycleCorners
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.FurtherNotions.FilledBordism.ArrowFillings
import Canon.Lemmas.FurtherNotions.FilledBordism.CornerManifold
import Canon.Lemmas.FurtherNotions.FilledBordism.FaceSlice
import Canon.Lemmas.FurtherNotions.FilledBordism.Proofs.ColouredBoundary
import Canon.Lemmas.FurtherNotions.FilledBordism.Proofs.Corner
import Canon.Lemmas.FurtherNotions.FilledBordism.Witnesses.Generators

/-!
# Every arrow between filled surfaces is a filled cobordism

An arrow between closed 3-morphisms of the bordisms with coloured boundary goes from the filling of
one surface to that of another.  If these lie at different heights, the coloured boundary between
them is a bordism between the surfaces, and the 4-manifold between them bounds it together with the
fillings.

## Main results

* `FurtherNotions.FilledSurface.exists_end`, `FurtherNotions.FilledSurface.orientation_end_iff`: the surface
  as an end of the coloured boundary.
* `FurtherNotions.exists_filledCobordism_cell_eq`: **every arrow between two fillings at different
  heights is a filled cobordism.**
* `FurtherNotions.FilledSurface.induction_on_filledCobordism`: **every morphism of filled surfaces is a
  composite of isomorphisms and filled cobordisms.**
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- The filling of a filled surface lies on one side of the hyperplane, has its boundary on the
hyperplane and crosses it there. -/
theorem FilledSurface.wall_embedding (N : FilledSurface hφ) (x : N.filling.carrier) :
    0 ≤ (extend (N.embedding x)).1 0 ∧
      ((𝓡∂ 3).IsBoundaryPoint x ↔ (extend (N.embedding x)).1 0 = 0) ∧
      ((𝓡∂ 3).IsBoundaryPoint x → ∃ v, (extend
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin N.dim → ℝ) × (Fin 4 → ℝ)) N.embedding x v)).1 0 ≠ 0) := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1)).app (op ⦋0⦌) N.cell = p :=
      ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := exists_strSimplex p
  obtain ⟨σ, hσI, htr, hσ⟩ := hr (max N.dim r + 1) (by omega)
  have hpad (v : (Fin N.dim → ℝ) × (Fin 4 → ℝ)) :
      (pad N.dim (max N.dim r + 1) v).1 0 = (extend v).1 0 := by
    rw [← extend_pad (show N.dim ≤ max N.dim r + 1 by omega) v]
    simp [extend, extendZero]
  have h := (IsFace.isHalfSlice hφ hp (N.isFace.pad (by omega)) hσ).isNeat (m := 3) htr (i := 0)
    (by rw [hσI]; exact le_height (by norm_num) 0) (by rw [hσI]; exact height_le (by norm_num) 0)
  refine ⟨(h.nonneg x).trans_eq (hpad _),
    (h.isBoundaryPoint_iff x).trans (iff_of_eq (congrArg (· = 0) (hpad _))), fun hx => ?_⟩
  obtain ⟨v, hv⟩ := h.exists_mfderiv_ne_zero x hx
  refine ⟨v, fun h0 => hv ?_⟩
  have hd := N.isFace.1.mdifferentiableAt (x := x) (by simp)
  rw [mfderiv_clm_comp _ ((pad _ _).differentiableAt.mdifferentiableAt.comp x hd),
    mfderiv_clm_comp _ hd]
  exact (hpad _).trans h0

variable {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {s t : ℝ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {oM : Manifold.Orientation (𝓡∂ 3) M} {r : ℕ} {j : M → (Fin r → ℝ) × (Fin 4 → ℝ)}

/-- If a filling is the slice of a cell at a height, its surface is the part of the coloured
boundary at this height. -/
theorem FilledSurface.exists_end [CompactSpace M] (N : FilledSurface hφ) {h : ℝ}
    (hN : IsFace (positiveFrames hφ c s t) {y | y.2 3 = h} (fun v => v.2 3) N.filling.orientation
      N.embedding)
    (hM : IsFace (positiveFrames hφ c s t) {y | y.1 0 = 0} (fun v => v.1 0) oM j) :
    ∃ k : N.surface.carrier → M, ContMDiff (𝓡 2) (𝓡∂ 3) ∞ k ∧ Injective k ∧
      (∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 3) k x)) ∧ range k = {y | (j y).2 3 = h} ∧
      ∀ x, extend (j (k x)) = extend (N.embedding (N.filling.outEnd x)) := by
  have h0 : ∀ x, (extend (N.embedding (N.filling.outEnd x))).1 0 = 0 := fun x =>
    (N.wall_embedding _).2.1.1 (N.filling.isBoundaryPoint_outEnd x)
  have hex : ∀ x, ∃ y, extend (j y) = extend (N.embedding (N.filling.outEnd x)) := fun x =>
    hM.2.2.1.ge ⟨h0 x, (hN.2.2.1.le ⟨_, rfl⟩).2⟩
  choose k hk using hex
  obtain ⟨-, ho, hor, hod, -⟩ := N.filling.isBoundary_outEnd_of_empty
  have hks : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ k :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hM.1 hM.2.1 hM.injective_mfderiv
      ((padProd N.dim r 4).contMDiff.comp (hN.1.comp N.filling.contMDiff_outEnd)) fun x =>
        eq_padProd_of_toInf_eq (s := ExtSimplex.vertex 0)
          (congrArg (fun y : Ambient => (y.1, y.2, ExtSimplex.vertex 0)) (hk x))
  refine ⟨k, hks, fun x x' h => ho.injective (hN.2.1 (extend_injective
    ((hk x).symm.trans ((congrArg (fun y => extend (j y)) h).trans (hk x'))))), fun x v v' h => ?_,
    Subset.antisymm ?_ fun y hy => ?_, hk⟩
  · have hi := hN.1.mdifferentiableAt (x := N.filling.outEnd x) (by simp)
    have hi' := N.filling.contMDiff_outEnd.mdifferentiableAt (x := x) (by simp)
    have h1 := fun v => (extend_mfderiv_comp (hi.comp x hi') (hM.1.mdifferentiableAt (by simp))
      (hks.mdifferentiableAt (by simp)) hk v).trans
        (congrArg extend (mfderiv_comp_apply x hi hi' v))
    exact hod x (hN.injective_mfderiv _ (extend_injective ((h1 v).symm.trans
      ((congrArg (fun u => extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x) u))
        h).trans (h1 v')))))
  · rintro _ ⟨x, rfl⟩
    exact (congrArg (fun y : Ambient => y.2 3 = h) (hk x)).mpr (hN.2.2.1.le ⟨_, rfl⟩).1
  · obtain ⟨z, hz⟩ := hN.2.2.1.ge ⟨hy, (hM.2.2.1.le ⟨y, rfl⟩).2⟩
    obtain ⟨x, rfl⟩ := hor.ge ((N.wall_embedding z).2.1.2
      ((congrArg (fun y : Ambient => y.1 0) hz).trans (hM.2.2.1.le ⟨y, rfl⟩).1))
    exact ⟨x, hM.2.1 (extend_injective ((hk x).trans hz))⟩

/-- The surface is an end of the coloured boundary: an incoming end, with its orientation reversed,
if the filling is the lowest slice, and an outgoing one if it is the highest. -/
theorem FilledSurface.orientation_end_iff (N : FilledSurface hφ) {h : ℝ}
    (hN : IsFace (positiveFrames hφ c s t) {y | y.2 3 = h} (fun v => v.2 3) N.filling.orientation
      N.embedding)
    (hM : IsFace (positiveFrames hφ c s t) {y | y.1 0 = 0} (fun v => v.1 0) oM j)
    {k : N.surface.carrier → M} (hks : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ k)
    (hk : ∀ x, extend (j (k x)) = extend (N.embedding (N.filling.outEnd x)))
    (hd : finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 3)))
    {x : N.surface.carrier}
    (hj : ∃ v, (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x) v).2 3 ≠ 0)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x))
    {C : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) (k x))}
    (hC0 : Manifold.IsOutwardPointing (𝓡∂ 3) (k x) (C (Fin.cast hd 0)))
    (hC : ∀ i, C (Fin.cast hd i.succ) = mfderiv (𝓡 2) (𝓡∂ 3) k x (b i)) :
    ((∀ y, h ≤ (j y).2 3) → (b.orientation = (-N.surface.orientation).toFun x ↔
      C.orientation = oM.toFun (k x))) ∧
    ((∀ y, (j y).2 3 ≤ h) → (b.orientation = N.surface.orientation.toFun x ↔
      C.orientation = oM.toFun (k x))) := by
  obtain ⟨hos, -, -, hoi, _, hor⟩ := N.filling.isBoundary_outEnd_of_empty
  obtain ⟨B, hB0, hB⟩ := Manifold.exists_basis_isOutwardPointing
    ((hos x).mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint
    (N.filling.isBoundaryPoint_outEnd x) (hoi x) hd b
  let f : Ambient →ₗ[ℝ] ℝ := (LinearMap.proj 3).comp (LinearMap.snd ℝ _ _)
  let g : Ambient →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp (LinearMap.fst ℝ _ _)
  have hi := N.isFace.1.mdifferentiableAt (x := N.filling.outEnd x) (by simp)
  have hj' := hM.1.mdifferentiableAt (x := k x) (by simp)
  have key (hC₁ : f (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x)
      (C (Fin.cast hd 0)))) ≠ 0) := by
    refine IsFace.orientation_eq_iff_of_corner hM hN (f := f) (g := g) (hk x).symm
      (hM.apply_mfderiv_eq_zero (f := g) (a := 0) (fun y hy => hy.1) (k x))
      (hN.apply_mfderiv_eq_zero (f := f) (a := h) (fun y hy => hy.1) (N.filling.outEnd x))
      (c₁ := C) (c₂ := B) (fun i => ?_) ?_ hC₁
    · have hi' := N.filling.contMDiff_outEnd.mdifferentiableAt (x := x) (by simp)
      have h1 := extend_mfderiv_comp (hi.comp x hi') hj'
        (hks.mdifferentiableAt (by simp)) hk (b (Fin.cast finrank_euclideanSpace_fin.symm i))
      rw [mfderiv_comp_apply x hi hi', ← hC, ← hB] at h1
      exact h1
    · have hbd := N.filling.isBoundaryPoint_outEnd x
      have hg := apply_extend_mfderiv g hi
      refine (hg _).trans_lt (hB0.mfderiv_neg_of_corners ?_ ?_ fun h0 => ?_)
      · exact (LinearMap.toContinuousLinearMap
          (g.comp (extendZeroProd N.dim 4))).differentiableAt.mdifferentiableAt.comp _ hi
      · exact fun y => ((N.wall_embedding _).2.1.1 hbd).trans_le (N.wall_embedding y).1
      · obtain ⟨v, hv⟩ := (N.wall_embedding _).2.2 hbd
        exact hv ((hg v).trans (DFunLike.congr_fun h0 v))
  have hkh : (j (k x)).2 3 = h := (congrArg (fun y : Ambient => y.2 3) (hk x)).trans
    (hN.2.2.1.le ⟨_, rfl⟩).1
  have hout (f' : Ambient →ₗ[ℝ] ℝ) (hmin : ∀ y, f' (extend (j (k x))) ≤ f' (extend (j y)))
      (hne : ∃ v, f' (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x) v)) ≠ 0) :
      f' (extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) j (k x)
        (C (Fin.cast hd 0)))) < 0 := by
    have hf := apply_extend_mfderiv f' hj'
    refine (hf _).trans_lt (hC0.mfderiv_neg_of_corners ?_ hmin fun h0 => ?_)
    · exact (LinearMap.toContinuousLinearMap
        (f'.comp (extendZeroProd r 4))).differentiableAt.mdifferentiableAt.comp _ hj'
    · obtain ⟨v, hv⟩ := hne
      exact hv ((hf v).trans (DFunLike.congr_fun h0 v))
  refine ⟨fun hmin => ?_, fun hmax => ?_⟩
  · have h1 := hout f (fun y => hkh.trans_le (hmin y)) hj
    refine Iff.trans ⟨fun hb hb' => Module.Ray.ne_neg_self _ (hb'.symm.trans hb), fun hb => ?_⟩
      ((key h1.ne).trans ((iff_congr (hor x b B hB0 hB).symm Iff.rfl).trans
        (iff_false_right h1.not_gt))).symm
    exact ((congrArg Neg.neg ((b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb))).trans
      (_root_.Orientation.neg_neg_eq _)).symm
  · have h1 := hout (-f) (fun y => neg_le_neg ((hmax y).trans_eq hkh.symm))
      (hj.imp fun v hv => neg_ne_zero.2 hv)
    have h2 := neg_lt_zero.1 h1
    exact ((key h2.ne').trans ((iff_congr (hor x b B hB0 hB).symm Iff.rfl).trans
      (iff_true_right h2))).symm

/-- **Every arrow between two fillings at different heights is a filled cobordism**: the coloured
boundary between the heights is a bordism between the two surfaces, and the 4-manifold between them
bounds it together with the fillings. -/
theorem exists_filledCobordism_cell_eq {N₀ N₁ : FilledSurface hφ}
    {c : (((filledBord E).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    (hp : (@closedCells.toCell 1 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) c = p)
    (hs : edgeSource ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero N₀.cell)
    (ht : edgeTarget ((filledBord E).obj (1 : ℕ)).zeroSlice c =
      ((filledBord E).obj (1 : ℕ)).objZero N₁.cell)
    (hlt : height p 0 (1 / 2) < height p (Fin.last _) (1 / 2)) :
    ∃ F : FilledCobordism (hoCat.homOfEdge c hs ht : N₀ ⟶ N₁), F.cell = c := by
  obtain ⟨M, _, _, _, _, _, oM, r, j, hM, hMb⟩ := exists_wallManifold hφ hp (s := 1 / 2)
    (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl hlt
  obtain ⟨W, _, _, _, _, _, _, oW, r', jW, hW, -⟩ := exists_cornerManifold hφ hp (s := 1 / 2)
    (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl hlt
  have h₀ := N₀.isFace_end hp 0 hs
  have h₁ := N₁.isFace_end hp 1 ht
  obtain ⟨k₀, hk₀, hki₀, hkd₀, hkr₀, hkj₀⟩ := N₀.exists_end h₀ hM
  obtain ⟨k₁, hk₁, hki₁, hkd₁, hkr₁, hkj₁⟩ := N₁.exists_end h₁ hM
  -- the coloured boundary is a bordism
  have hbox (y : M) : (j y).2 3 ∈
      Icc (height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p 0 (1 / 2))
        (height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p (Fin.last _) (1 / 2)) := by
    obtain ⟨-, w, hw, hwy⟩ := hM.2.2.1.le ⟨y, rfl⟩
    exact (congrArg (fun y : Ambient => y.2 3 ∈ Icc _ _) hwy).mp
      ((mem_positiveFrames_iff hp).1 hw).1
  have hks := hk₀.sumElim hk₁
  have hinj : Injective (Sum.elim k₀ k₁) := hki₀.sumElim hki₁ fun x y h =>
    hlt.ne ((hkr₀.le ⟨x, rfl⟩).symm.trans ((congrArg (fun y => (j y).2 3) h).trans
      (hkr₁.le ⟨y, rfl⟩)))
  have hrange : range (Sum.elim k₀ k₁) = (𝓡∂ 3).boundary M := by
    rw [Sum.elim_range, hkr₀, hkr₁]
    exact Set.ext fun y => (hMb y).1.symm
  have hbd (z) : (𝓡∂ 3).IsBoundaryPoint (Sum.elim k₀ k₁ z) := hrange.le ⟨z, rfl⟩
  have hcob : Manifold.IsOrientedCobordism (n := 2) N₀.surface.orientation N₁.surface.orientation
      oM (Sum.elim k₀ k₁) := by
    refine ⟨hks, hks.of_le (by simp), (hks.continuous.isClosedEmbedding hinj).isEmbedding, hrange,
      ?_, by simp, ?_⟩
    · rintro (x | x)
      · rw [← Manifold.mfderiv_comp_inl]
        exact hkd₀ x
      · rw [← Manifold.mfderiv_comp_inr]
        exact hkd₁ x
    · rintro (x | x) b C hC0 hC
      · rw [← Manifold.mfderiv_comp_inl] at hC
        exact (N₀.orientation_end_iff h₀ hM hk₀ hkj₀ (by simp) ((hMb _).2 (hbd (Sum.inl x))) b hC0
          hC).1 fun y => (hbox y).1
      · rw [← Manifold.mfderiv_comp_inr] at hC
        exact (N₁.orientation_end_iff h₁ hM hk₁ hkj₁ (by simp) ((hMb _).2 (hbd (Sum.inr x))) b hC0
          hC).2 fun y => (hbox y).2
  let V : Checks.UncollaredBordism N₀.surface N₁.surface :=
    { carrier := M
      orientation := oM
      inEnd := k₀
      outEnd := k₁
      isOrientedCobordism := hcob }
  obtain ⟨γ, hγ, hγi, hγ₀, hrev⟩ := hcob.2.exists_collar_reverses hcob.1
  -- the 4-manifold has a signature
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_corners oW (n := 4)
    finrank_euclideanSpace_fin
  obtain ⟨n, hn⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1) hz
  exact ⟨{
    bordism := V.withCollar hγ hγi hγ₀ hrev
    bounding := ⟨_, _, modelWithCornersEuclideanQuadrant 4, ⟨W, oW⟩⟩
    signature := n
    isSignature := hn
    cell := c
    source := hs
    target := ht
    homOfEdge_eq := rfl
    dim := max r r'
    boundingEmbedding := _
    isWhole := hW.comp_diffeomorph (le_max_right _ _) (Diffeomorph.refl _ _ _) (.id _)
    embedding := pad r _ ∘ j
    isFace := hM.pad (le_max_left _ _)
    embedding_inEnd := fun x => (extend_pad (le_max_left _ _) _).trans
      ((congrArg (fun y => extend (j y)) (hγ₀ (Sum.inl x))).trans (hkj₀ x))
    embedding_outEnd := fun x => (extend_pad (le_max_left _ _) _).trans
      ((congrArg (fun y => extend (j y)) (hγ₀ (Sum.inr x))).trans (hkj₁ x)) }, rfl⟩

/-- **The category of filled surfaces is generated by filled cobordisms and isomorphisms.**  A
property of its morphisms that is closed under composition holds for all of them if it holds for the
isomorphisms and for the morphisms that have a filled cobordism. -/
theorem FilledSurface.induction_on_filledCobordism
    {motive : ∀ {N₀ N₁ : FilledSurface hφ}, (N₀ ⟶ N₁) → Prop}
    (iso : ∀ {N₀ N₁ : FilledSurface hφ} (f : N₀ ⟶ N₁), IsIso f → motive f)
    (cobordism : ∀ {N₀ N₁ : FilledSurface hφ} (f : N₀ ⟶ N₁), FilledCobordism f → motive f)
    (comp : ∀ {N₀ N₁ N₂ : FilledSurface hφ} (f : N₀ ⟶ N₁) (g : N₁ ⟶ N₂),
      motive f → motive g → motive (f ≫ g)) {N₀ N₁ : FilledSurface hφ} (f : N₀ ⟶ N₁) :
    motive f :=
  FilledSurface.induction_on_edges iso (fun _ hs ht _ hp hlt => by
    obtain ⟨F, -⟩ := exists_filledCobordism_cell_eq hp hs ht
      ((height_le (by norm_num) _).trans_lt (hlt.trans_le (le_height (by norm_num) _)))
    exact cobordism _ F) comp f

end FurtherNotions
