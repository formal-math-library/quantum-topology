import Canon.Lemmas.Bordism.Higher.ShiftEmbedding
import Canon.Lemmas.FurtherNotions.FilledBordism.FamilyStructure

/-!
# Products of a family of embeddings with a line

## Main definitions and results

* `FurtherNotions.addHeight`: a point of `ℝ^r × ℝ^m` and a height, as a point of `ℝ^r × ℝ^(m+1)`.
* `FurtherNotions.heightElement`: an element of the graph space whose point and vector have a height.
* `FurtherNotions.exists_strSimplex_addHeight`: a structure on the product of a family of embedded
  closed manifolds with the interval of the last direction.
-/

open Bundle Module Set Function Topology HigherBord FusionFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

/-- A point of `ℝ^r × ℝ^m` and a height, as a point of `ℝ^r × ℝ^(m+1)`. -/
def addHeight (r m : ℕ) :
    ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →L[ℝ] (Fin r → ℝ) × (Fin (m + 1) → ℝ) :=
  ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.pi (Fin.snoc (α := fun _ => ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ →L[ℝ] ℝ)
      (fun i => (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.fst ℝ _ _))) (ContinuousLinearMap.snd ℝ _ _)))

section Height

variable {r m : ℕ} (v : ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ)

theorem addHeight_fst : (addHeight r m v).1 = v.1.1 := rfl

theorem addHeight_castSucc (i : Fin m) : (addHeight r m v).2 i.castSucc = v.1.2 i := by
  simp [addHeight]

theorem addHeight_last : (addHeight r m v).2 (Fin.last m) = v.2 := by
  simp [addHeight]

theorem addHeight_injective (r m : ℕ) : Injective (addHeight r m) := fun v w h => by
  refine Prod.ext (Prod.ext (congrArg Prod.fst h :) (funext fun i => ?_)) ?_
  · rw [← addHeight_castSucc v, h, addHeight_castSucc]
  · rw [← addHeight_last v, h, addHeight_last]

/-- The element of the graph space with a given point, vector and value, the point and the vector
with a height. -/
def heightElement {l : ℕ} {X F : Type} {E : X → Type} (t : ExtSimplex l)
    (u : ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ) (e : TotalSpace F E) : GraphInf F E (m + 1) l :=
  ((Total.toInf ((addHeight r m v).1, (addHeight r m v).2, t),
    extendZeroProd r (m + 1) (addHeight r m u)), e)

end Height

variable {r m : ℕ} [NeZero m] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace m) N] [IsManifold (𝓡∂ m) ∞ N]

/-- A family of maps to `ℝ^r × ℝ^m`, with a height. -/
def heightMap (G : ℝ → N → (Fin r → ℝ) × (Fin m → ℝ)) (t : Fin 1 → ℝ) (x : N × ℝ) :
    (Fin r → ℝ) × (Fin (m + 1) → ℝ) :=
  addHeight r m (G (t 0) x.1, x.2)

omit [IsManifold (𝓡∂ m) ∞ N] in
theorem mfderiv_heightMap {G : ℝ → N → (Fin r → ℝ) × (Fin m → ℝ)} {t : Fin 1 → ℝ} {x : N × ℝ}
    (hG : MDifferentiableAt (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) (G (t 0)) x.1)
    (v : TangentSpace ((𝓡∂ m).prod 𝓘(ℝ, ℝ)) x) :
    mfderiv ((𝓡∂ m).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) (heightMap G t) x v =
      addHeight r m (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) (G (t 0)) x.1 v.1, v.2) := by
  have h₁ : HasMFDerivAt ((𝓡∂ m).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ))
      (fun x : N × ℝ => G (t 0) x.1) x _ := hG.hasMFDerivAt.comp x (hasMFDerivAt_fst x)
  have h₂ : HasMFDerivAt ((𝓡∂ m).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun x : N × ℝ => x.2) x _ :=
    hasMFDerivAt_snd x
  have h₃ : HasMFDerivAt ((𝓡∂ m).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ((Fin r → ℝ) × (Fin m → ℝ)) × ℝ)
      (fun x : N × ℝ => (G (t 0) x.1, x.2)) x _ := ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  exact DFunLike.congr_fun ((addHeight r m).hasMFDerivAt.comp x h₃).mfderiv v

variable [CompactSpace N] [BoundarylessManifold (𝓡∂ m) N]
  {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]

/-- **The product of a family of closed manifolds with a line.**  Let the members of the family `G`
of embeddings lie strictly between the intervals of the first directions.  Linear maps from the
tangent spaces with a height to the fibres are a structure on the product. -/
theorem exists_strSimplex_addHeight {k : Fin (m + 1) → ℕ} (I : ∀ i, IntSimplex (k i) 1)
    (hk : ∀ i : Fin m, k i.castSucc = 1) {G : ℝ → N → (Fin r → ℝ) × (Fin m → ℝ)}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ m)) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) ∞
      (fun z : ℝ × N => G z.1 z.2))
    (hinj : ∀ t, Injective (G t))
    (hd : ∀ t x, Injective (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) (G t) x))
    (hbdd : Bornology.IsBounded (range fun z : ℝ × N => (G z.1 z.2).1))
    (hbtw : ∀ (t : Fin 1 → ℝ) x (i : Fin m), (I i.castSucc).b 0 (timePoint t) < (G (t 0) x).2 i ∧
      (G (t 0) x).2 i < (I i.castSucc).a (Fin.last _) (timePoint t))
    {g : ℝ → N → X} {A : ∀ t (x : N), TangentSpace (𝓡∂ m) x × ℝ →ₗ[ℝ] E (g t x)}
    (hA : Continuous fun w : ℝ × TangentBundle (𝓡∂ m) N × ℝ =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1 w.2.1.1)
        (A w.1 w.2.1.1 (w.2.1.2, w.2.2)))
    (hAi : ∀ t x, Injective (A t x)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E r (m + 1) (m + 1) k 1, σ.I = I ∧
      ∀ z, z ∈ σ.graphInf ↔ ∃ (t : Fin 1 → ℝ) (x : N) (s : ℝ) (u : TangentSpace (𝓡∂ m) x) (c : ℝ),
        ((addHeight r m (G (t 0) x, s)).2, timePoint t) ∈ boxFamily I ∧
        z = heightElement (G (t 0) x, s) (timePoint t)
          (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) (G (t 0)) x u, c)
          ⟨g (t 0) x, A (t 0) x (u, c)⟩ := by
  have hGt (t : ℝ) : ContMDiff (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin m → ℝ)) ∞ (G t) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  have hB : finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) = m + 1 := by simp [finrank_prod]
  have hJ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod ((𝓡∂ m).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) ∞
      (fun q : (Fin 1 → ℝ) × (N × ℝ) => heightMap G q.1 q.2) := by
    have h₁ : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod ((𝓡∂ m).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : (Fin 1 → ℝ) × (N × ℝ) => q.1 0) :=
      (contDiff_apply ℝ ℝ (0 : Fin 1)).contMDiff.comp contMDiff_fst
    exact (addHeight r m).contMDiff.comp ((hG.comp (h₁.prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  have hder (t : Fin 1 → ℝ) (x : N × ℝ) := mfderiv_heightMap (G := G) (t := t) (x := x)
    ((hGt _).mdifferentiableAt (by simp))
  have hdJ (t : Fin 1 → ℝ) (x : N × ℝ) : Injective (mfderiv ((𝓡∂ m).prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) (heightMap G t) x) := fun v w h => by
    rw [hder, hder] at h
    have h' := addHeight_injective r m h
    exact Prod.ext (hd _ _ (congrArg Prod.fst h')) (congrArg Prod.snd h' :)
  have hemb : IsClosedEmbedding fun q : (Fin 1 → ℝ) × (N × ℝ) =>
      (familyPoint (heightMap G) q).toAmbient := by
    have hc : Continuous fun q : (Fin 1 → ℝ) × (N × ℝ) => (familyPoint (heightMap G) q).toAmbient :=
      (continuous_fst.comp hJ.continuous).prodMk ((continuous_snd.comp hJ.continuous).prodMk
        (contDiff_timePoint.continuous.comp continuous_fst))
    let T : Ambient r (m + 1) 1 →L[ℝ] (Fin 1 → ℝ) × ℝ :=
      ((ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))).prod
      ((ContinuousLinearMap.proj (Fin.last m)).comp ((ContinuousLinearMap.fst ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)))
    have hT : (T ∘ fun q : (Fin 1 → ℝ) × (N × ℝ) => (familyPoint (heightMap G) q).toAmbient) =
        fun q => (q.1, q.2.2) := funext fun q => by
      refine Prod.ext (funext fun i => ?_) (addHeight_last _)
      simp [T, familyPoint, timePoint, Total.toAmbient]
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hc (fun q q' h => ?_) ?_
    · have h₁ := (congrFun hT q).symm.trans ((congrArg T h).trans (congrFun hT q'))
      obtain ⟨t, x, s⟩ := q
      obtain ⟨t', x', s'⟩ := q'
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h₁
      have h₂ : heightMap G t (x, s) = heightMap G t (x', s) :=
        Prod.ext (congrArg (fun z : Ambient r (m + 1) 1 => z.1) h)
          (congrArg (fun z : Ambient r (m + 1) 1 => z.2.1) h)
      exact congrArg (fun x => (t, x, s)) (hinj _ (congrArg Prod.fst (addHeight_injective r m h₂)))
    · refine (isProperMap_of_comp_of_t2 hc T.continuous ?_).isClosedMap
      rw [hT]
      exact isProperMap_id.prodMap isProperMap_snd_of_compactSpace
  obtain ⟨τ, rfl, hτM, hτe, hτv⟩ := exists_pBordSimplex_of_isClosedEmbedding hB I (heightMap G) hJ
    hemb hdJ (hbdd.subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨(q.1 0, q.2.1), rfl⟩)) (fun q hq => absurd hq
        ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
          BoundarylessManifold.isInteriorPoint)) fun t x _ i j h₁ h₂ w => by
      induction i using Fin.lastCases with
      | last =>
        refine ⟨((0 : EuclideanSpace ℝ (Fin m)), w (Fin.last m)), fun i' hi' => ?_⟩
        obtain rfl := Fin.last_le_iff.1 hi'
        exact (congrArg (fun y : (Fin r → ℝ) × (Fin (m + 1) → ℝ) => y.2 (Fin.last m))
          (hder t x _)).trans (addHeight_last _)
      | cast i =>
        exfalso
        have h₃ := hbtw t x.1 i
        rw [← addHeight_castSucc (G (t 0) x.1, x.2)] at h₃
        have hj : j = 0 ∨ j = Fin.last _ := by
          have h₄ := hk i
          refine j.val.eq_zero_or_pos.imp (fun h => Fin.ext h) fun h => Fin.ext ?_
          simp only [Fin.val_last]
          omega
        obtain rfl | rfl := hj
        exacts [h₂.not_gt h₃.1, h₁.not_gt h₃.2]
  obtain ⟨σ, hσ, hσG⟩ := exists_strSimplex_of_linearMaps_family hB hJ hdJ hτe τ hτM hτv
    (g := fun q => g (q.1 0) q.2.1) (A := fun q => A (q.1 0) q.2.1) (by
      have : IsManifold (𝓡∂ m) 1 N := .of_le (n := ∞) (by simp)
      have he := (contMDiff_equivTangentBundleProd (I := 𝓡∂ m) (M := N) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ)
        (n := 0)).continuous.comp (continuous_snd (X := Fin 1 → ℝ))
      exact hA.comp (((continuous_apply (0 : Fin 1)).comp continuous_fst).prodMk
        ((continuous_fst.comp he).prodMk (continuous_snd.comp
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
            (continuous_snd.comp he)))))) fun q => hAi _ _
  have key (t : Fin 1 → ℝ) (x : N) (s : ℝ) (u : TangentSpace (𝓡∂ m) x) (c : ℝ) :=
    congrArg (fun w => (((familyPoint (heightMap G) (t, x, s)).toInf, extendZeroProd r (m + 1) w),
      (⟨g (t 0) x, A (t 0) x (u, c)⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)))
        (hder t (x, s) (u, c))
  refine ⟨σ, congrArg _ hσ, fun z => (hσG z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t, x, s⟩, ⟨u, c⟩, hq, rfl⟩
    exact ⟨t, x, s, u, c, hq, key t x s u c⟩
  · rintro ⟨t, x, s, u, c, hq, rfl⟩
    exact ⟨⟨t, x, s⟩, ⟨u, c⟩, hq, (key t x s u c).symm⟩

end FurtherNotions
