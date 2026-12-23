/-
The product with one plane over an edge of the cube.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Isotropic
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.TamedProduct
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Vertices

/-!
# The planes over an edge

Over an edge of the cube of vertices all planes but one stand still.  So the product of a manifold
with one plane lies in that with all planes, for each edge.  Structures that are sheared near the
origins of the planes restrict to such structures over the edge.

## Main definitions

* `SymplecticKhovanov.planeSplitting d k`: the tangent vectors over one plane and over the others.
* `SymplecticKhovanov.edgeInclusion M k S`: the product with one plane over an edge.
* `SymplecticKhovanov.edgePath A k S`: the structures over an edge.

## Main results

* `SymplecticKhovanov.isSheared_edgePath`, `SymplecticKhovanov.isTamedStructure_edgePath`: their
  properties.
* `SymplecticKhovanov.tangentVectors_edge`: the tangent vectors of products.
-/

open Set EmbeddedKahler HeegaardFloer SeidelSmith FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ}

/-- One coordinate, at the place `k`, and the others. -/
def insertPlane (k : Fin (n + 1)) : ((Fin 1 → ℂ) × (Fin n → ℂ)) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun v := k.insertNth (α := fun _ => ℂ) (v.1 0) v.2
      invFun w := (fun _ => w k, fun l => w (k.succAbove l))
      map_add' v w := funext (k.forall_iff_succAbove.2 ⟨by simp, fun l => by simp⟩)
      map_smul' c v := funext (k.forall_iff_succAbove.2 ⟨by simp, fun l => by simp⟩)
      left_inv v := Prod.ext (funext fun i => by simp [Subsingleton.elim i 0]) (by ext; simp)
      right_inv w := funext (k.forall_iff_succAbove.2 ⟨by simp, fun l => by simp⟩) }

/-- The value at the plane. -/
theorem insertPlane_apply_same (k : Fin (n + 1)) (v : (Fin 1 → ℂ) × (Fin n → ℂ)) :
    insertPlane k v k = v.1 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) k _ _

/-- The values at the other planes. -/
theorem insertPlane_apply_succAbove (k : Fin (n + 1)) (v : (Fin 1 → ℂ) × (Fin n → ℂ)) (l : Fin n) :
    insertPlane k v (k.succAbove l) = v.2 l :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℂ) k _ _ l

/-- The vectors of a product with planes, split into the part over one plane and the others. -/
def splitPlane (d : ℕ) (k : Fin (n + 1)) :
    ((Fin (d + 1) → ℂ) × (Fin n → ℂ)) ≃L[ℂ] (Fin (d + (n + 1)) → ℂ) :=
  (((joinSplitting d 1).equiv.symm.prodCongr (.refl ℂ (Fin n → ℂ))).trans
    (.prodAssoc ℂ (Fin d → ℂ) (Fin 1 → ℂ) (Fin n → ℂ))).trans
      (((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)).prodCongr (insertPlane k)).trans
        (joinSplitting d (n + 1)).equiv)

/-- The splitting on joined tuples. -/
theorem splitPlane_join (k : Fin (n + 1)) (v : (Fin d → ℂ) × (Fin 1 → ℂ)) (w : Fin n → ℂ) :
    splitPlane d k (joinEquiv d 1 v, w) = joinEquiv d (n + 1) (v.1, insertPlane k (v.2, w)) :=
  congrArg (fun v : (Fin d → ℂ) × (Fin 1 → ℂ) => joinEquiv d (n + 1) (v.1, insertPlane k (v.2, w)))
    ((joinEquiv d 1).symm_apply_apply v)

/-- The same splitting, which respects real vectors. -/
def planeSplitting (d : ℕ) (k : Fin (n + 1)) : FibreSplitting (d + 1) n (d + (n + 1)) where
  equiv := splitPlane d k
  mem_realVectors_iff v w := by
    obtain ⟨v, rfl⟩ := (joinEquiv d 1).surjective v
    rw [splitPlane_join]
    refine ((joinSplitting d (n + 1)).mem_realVectors_iff _ _).trans (Iff.trans ?_
      (and_congr_left' ((joinSplitting d 1).mem_realVectors_iff v.1 v.2).symm))
    rw [and_assoc]
    refine and_congr_right fun _ => k.forall_iff_succAbove.trans (and_congr ?_ ?_)
    · rw [insertPlane_apply_same]
      exact ⟨fun h i => Subsingleton.elim i 0 ▸ h, fun h => h 0⟩
    · simp only [insertPlane_apply_succAbove]
      rfl

section Values

variable (k : Fin (n + 1))

/-- The vectors over one plane. -/
theorem planeSplitting_inl (v : (Fin d → ℂ) × (Fin 1 → ℂ)) :
    (planeSplitting d k).inl (joinEquiv d 1 v) =
      joinEquiv d (n + 1) (v.1, insertPlane k (v.2, 0)) :=
  splitPlane_join k v 0

/-- The vectors of the other planes. -/
theorem planeSplitting_inr (w : Fin n → ℂ) :
    (planeSplitting d k).inr w = joinEquiv d (n + 1) (0, insertPlane k (0, w)) := by
  have h := splitPlane_join (d := d) k 0 w
  rwa [map_zero] at h

/-- The two parts of a vector. -/
theorem planeSplitting_join (v : (Fin d → ℂ) × (Fin (n + 1) → ℂ)) :
    (planeSplitting d k).fst (joinEquiv d (n + 1) v) = joinEquiv d 1 (v.1, fun _ => v.2 k) ∧
      (planeSplitting d k).snd (joinEquiv d (n + 1) v) = fun l => v.2 (k.succAbove l) := by
  have h : (splitPlane d k).symm (joinEquiv d (n + 1) v) =
      (joinEquiv d 1 (v.1, fun _ => v.2 k), fun l => v.2 (k.succAbove l)) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, splitPlane_join]
    exact congrArg (joinEquiv d (n + 1)) (Prod.ext rfl ((insertPlane k).apply_symm_apply v.2).symm)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Values

variable {M : Type*} [TopologicalSpace M]

/-- The product with one plane, over the edge of the cube in the direction `k` at `S`. -/
def edgeInclusion (M : Type*) [TopologicalSpace M] (k : Fin (n + 1)) (S : Fin n → Bool) :
    C(M × (Fin 1 → ℂ), M × (Fin (n + 1) → ℂ)) where
  toFun q := (q.1, insertPlane k (q.2, vertex S))

/-- The projection to one plane. -/
def edgeProjection (M : Type*) [TopologicalSpace M] (k : Fin (n + 1)) :
    C(M × (Fin (n + 1) → ℂ), M × (Fin 1 → ℂ)) where
  toFun q := (q.1, fun _ => q.2 k)

variable {k : Fin (n + 1)} {S : Fin n → Bool}

/-- The projection to one plane is a left inverse. -/
theorem edgeProjection_insertPlane (q : M × (Fin 1 → ℂ)) (ζ : Fin n → ℂ) :
    edgeProjection M k (q.1, insertPlane k (q.2, ζ)) = q :=
  Prod.ext rfl (funext fun i => (insertPlane_apply_same k _).trans
    (congrArg q.2 (Subsingleton.elim 0 i)))

variable [ChartedSpace (Fin d → ℂ) M]

/-- The derivative of the inclusion. -/
theorem hasMFDerivAt_edgeInclusion (q : M × (Fin 1 → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (edgeInclusion M k S) q
      (planeSplitting d k).inl := by
  have h : HasFDerivAt (fun ζ => insertPlane k (ζ, vertex S)) _ q.2 :=
    ((insertPlane k).hasFDerivAt.restrictScalars ℝ).comp q.2 (hasFDerivAt_prodMk_left q.2 _)
  exact ((hasMFDerivAt_toJoined (edgeInclusion M k S q)).comp q ((hasMFDerivAt_joinFst q).prodMk
    (h.hasMFDerivAt.comp q (hasMFDerivAt_joinSnd q)))).congr_mfderiv
      (ContinuousLinearMap.ext fun _ => rfl)

/-- The derivative of the projection. -/
theorem hasMFDerivAt_edgeProjection (q : M × (Fin (n + 1) → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (edgeProjection M k) q
      (planeSplitting d k).fst := by
  have h := (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) => ℂ) k).hasFDerivAt (x := q.2)
  exact ((hasMFDerivAt_toJoined (edgeProjection M k q)).comp q ((hasMFDerivAt_joinFst q).prodMk
    (h.hasMFDerivAt.comp q (hasMFDerivAt_joinSnd q)))).congr_mfderiv
      (ContinuousLinearMap.ext fun _ => rfl)

/-- The inclusion is smooth. -/
theorem contMDiff_edgeInclusion :
    ContMDiff 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) ∞ (edgeInclusion M k S) :=
  contMDiff_toJoined.comp ((contMDiff_fst.comp contMDiff_ofJoined).prodMk
    ((((insertPlane k).contDiff.restrict_scalars ℝ).comp
      (contDiff_id.prodMk contDiff_const)).contMDiff.comp (contMDiff_snd.comp contMDiff_ofJoined)))

/-- The projection is smooth. -/
theorem contMDiff_edgeProjection :
    ContMDiff 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (edgeProjection M k) :=
  contMDiff_toJoined.comp ((contMDiff_fst.comp contMDiff_ofJoined).prodMk
    ((contDiff_pi.2 fun _ => contDiff_apply ℝ ℂ k).contMDiff.comp
      (contMDiff_snd.comp contMDiff_ofJoined)))

/-- The part over an edge of a path of structures. -/
def edgePath (A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ)))
    (k : Fin (n + 1)) (S : Fin n → Bool) :
    EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (M × (Fin 1 → ℂ)) := fun s q =>
  (planeSplitting d k).fst.comp ((A s (edgeInclusion M k S q) :
    (Fin (d + (n + 1)) → ℂ) →L[ℝ] Fin (d + (n + 1)) → ℂ).comp (planeSplitting d k).inl)

omit [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] in
/-- A shear over one plane. -/
theorem shearedMap_inl (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (b : (Fin (n + 1) → ℂ) →L[ℝ] (Fin d → ℂ)) (v : Fin (d + 1) → ℂ) :
    shearedMap B b ((planeSplitting d k).inl v) = (planeSplitting d k).inl (shearedMap B
      (b.comp ((joinSplitting d (n + 1)).snd.comp
        ((planeSplitting d k).inl.comp (joinSplitting d 1).inr))) v) := by
  obtain ⟨v, rfl⟩ := (joinEquiv d 1).surjective v
  rw [planeSplitting_inl, shearedMap_joinEquiv, shearedMap_joinEquiv, planeSplitting_inl]
  have h : (joinSplitting d (n + 1)).snd ((planeSplitting d k).inl ((joinSplitting d 1).inr v.2)) =
      insertPlane k (v.2, 0) :=
    (congrArg (joinSplitting d (n + 1)).snd (planeSplitting_inl k (0, v.2))).trans
      ((joinSplitting d (n + 1)).snd_inr _)
  have h1 := map_smul (insertPlane k) Complex.I (v.2, 0)
  rw [Prod.smul_mk, smul_zero] at h1
  rw [← h1]
  simp only [ContinuousLinearMap.comp_apply, h]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type*} [Norm E] {ι : M → E} {R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (M × (Fin (n + 1) → ℂ))}

/-- The structures of the product over an edge. -/
theorem inl_edgePath (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (q : M × (Fin 1 → ℂ)) (v : Fin (d + 1) → ℂ) :
    (planeSplitting d k).inl (edgePath A k S s q v) =
      A s (edgeInclusion M k S q) ((planeSplitting d k).inl v) := by
  obtain ⟨b, hb⟩ := hA.exists_shear s hs (edgeInclusion M k S q)
  have h1 := (congrArg (fun B : (Fin (d + (n + 1)) → ℂ) →L[ℝ] Fin (d + (n + 1)) → ℂ =>
    B ((planeSplitting d k).inl v)) hb).trans (shearedMap_inl _ b v)
  have h2 := congrArg (fun w => (planeSplitting d k).inl ((planeSplitting d k).fst w)) h1
  exact h2.trans ((congrArg _ ((planeSplitting d k).fst_inl _)).trans h1.symm)

/-- **The structures over an edge are sheared**, near the origin of its plane only. -/
theorem isSheared_edgePath (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A) :
    IsSheared (fun _ => J) (planeShears 1 ι R) (edgePath A k S) := by
  have key : ∀ s q b, A s (edgeInclusion M k S q) = shearedMap (J s q.1) b →
      edgePath A k S s q = shearedMap (J s q.1) (b.comp ((joinSplitting d (n + 1)).snd.comp
        ((planeSplitting d k).inl.comp (joinSplitting d 1).inr))) := fun s q b hb =>
    ContinuousLinearMap.ext fun v => (congrArg (planeSplitting d k).fst
      ((congrArg (fun B : (Fin (d + (n + 1)) → ℂ) →L[ℝ] Fin (d + (n + 1)) → ℂ =>
        B ((planeSplitting d k).inl v)) hb).trans (shearedMap_inl _ b v))).trans
          ((planeSplitting d k).fst_inl _)
  refine ⟨⟨fun s hs q v => ?_, ?_⟩, fun s hs q => ?_, fun s hs q hq => ?_⟩
  · have h1 := (inl_edgePath (k := k) (S := S) hA hs q _).trans ((congrArg _
      (inl_edgePath hA hs q v)).trans (hA.isAlmostComplexPath.1 s hs _ _))
    have h2 := h1.trans (map_neg (planeSplitting d k).inl v).symm
    exact ((planeSplitting d k).fst_inl _).symm.trans
      ((congrArg (planeSplitting d k).fst h2).trans ((planeSplitting d k).fst_inl _))
  · have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (d + (n + 1)) → ℂ).tangent) ∞ (Prod.map (id : ℝ → ℝ)
          (tangentMap 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (edgeInclusion M k S))) :=
      contMDiff_id.prodMap (contMDiff_edgeInclusion.contMDiff_tangentMap le_rfl)
    refine (((contMDiff_edgeProjection (k := k)).contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hA.isAlmostComplexPath.2.comp (s := Icc (0 : ℝ) 1 ×ˢ univ) hT.contMDiffOn
        fun a ha => ⟨ha.1, mem_univ _⟩)).congr fun a ha => ?_
    obtain ⟨s, q, v⟩ := a
    have h1 : (mfderiv 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (edgeProjection M k)
        (edgeInclusion M k S q) (A s (edgeInclusion M k S q) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ)
          𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (edgeInclusion M k S) q v)) : Fin (d + 1) → ℂ) =
        edgePath A k S s q v := by
      rw [(hasMFDerivAt_edgeProjection _).mfderiv, (hasMFDerivAt_edgeInclusion q).mfderiv]
      rfl
    exact congrArg₂ (fun (p : M × (Fin 1 → ℂ)) (w : Fin (d + 1) → ℂ) =>
      (⟨p, w⟩ : TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ) (M × (Fin 1 → ℂ))))
        (edgeProjection_insertPlane q _).symm h1.symm
  · obtain ⟨b, hb⟩ := hA.exists_shear s hs (edgeInclusion M k S q)
    exact ⟨_, key s q b hb⟩
  · refine (key s q 0 (hA.eq_product s hs _ fun h => hq ⟨h.1, ?_, fun i => ?_⟩)).trans ?_
    · obtain ⟨l, hl⟩ := h.2.1
      refine ⟨0, ?_⟩
      obtain rfl | ⟨l, rfl⟩ := k.eq_self_or_eq_succAbove l
      · exact (congrArg (‖·‖ < 1 / 2) (insertPlane_apply_same l (q.2, vertex S))).mp hl
      · exact ((half_lt_norm_vertex S l).not_gt ((congrArg (‖·‖ < 1 / 2)
          (insertPlane_apply_succAbove k (q.2, vertex S) l)).mp hl)).elim
    · rw [Subsingleton.elim i 0]
      exact (congrArg (‖·‖ < 6) (insertPlane_apply_same k (q.2, vertex S))).mp (h.2.2 k)
    · rw [ContinuousLinearMap.zero_comp]

/-- **The structures over an edge are tamed.** -/
theorem isTamedStructure_edgePath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : M → E} {s : ℝ} (hs : s ≠ 0) (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) {C : Set M}
    (hA : IsSheared (fun _ => J) (planeShears (n + 1) ι R) A)
    (hAt : IsTamedStructure (planesEmbedding s (n + 1) ι) (C ×ˢ univ) A) :
    IsTamedStructure (planesEmbedding s 1 ι) (C ×ˢ univ) (edgePath A k S) where
  isAlmostComplexPath := (isSheared_edgePath hA).isAlmostComplexPath
  pos t ht q v hv := by
    have h1 : ∀ v w, inducedForm (planesEmbedding s (n + 1) ι) (edgeInclusion M k S q)
        ((planeSplitting d k).inl v) ((planeSplitting d k).inl w) =
          inducedForm (planesEmbedding s 1 ι) q v w := fun v w => by
      obtain ⟨v, rfl⟩ := (joinEquiv d 1).surjective v
      obtain ⟨w, rfl⟩ := (joinEquiv d 1).surjective w
      rw [planeSplitting_inl, planeSplitting_inl, inducedForm_planesEmbedding hs hι,
        inducedForm_planesEmbedding hs hι, Fin.sum_univ_succAbove _ k]
      exact congrArg₂ (· + ·) rfl
        (by simp [insertPlane_apply_same, insertPlane_apply_succAbove])
    have h2 := hAt.pos t ht (edgeInclusion M k S q) ((planeSplitting d k).inl v) fun h => hv
      (((planeSplitting d k).fst_inl v).symm.trans ((congrArg _ h).trans (map_zero _)))
    rw [← inl_edgePath hA ht] at h2
    exact h2.trans_eq (h1 _ _)
  eq_complexStructure t ht q hq := by
    have h := hAt.eq_complexStructure t ht (edgeInclusion M k S q) fun h => hq ⟨h.1, mem_univ _⟩
    exact ContinuousLinearMap.ext fun v => (congrArg (fun B : (Fin (d + (n + 1)) → ℂ) →L[ℝ]
      Fin (d + (n + 1)) → ℂ => (planeSplitting d k).fst (B ((planeSplitting d k).inl v))) h).trans
        ((congrArg _ ((planeSplitting d k).inl_smul_I v).symm).trans
          ((planeSplitting d k).fst_inl _))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The tangent vectors of a product of subsets over one plane and over the others. -/
theorem tangentVectors_edge (B : Set (M × (Fin 1 → ℂ))) (C : Set (Fin n → ℂ))
    (p : M × (Fin (n + 1) → ℂ)) :
    tangentVectors {p | edgeProjection M k p ∈ B ∧ (fun l => p.2 (k.succAbove l)) ∈ C} p =
      {u | (planeSplitting d k).fst u ∈ tangentVectors B (edgeProjection M k p) ∧
        (planeSplitting d k).snd u ∈ tangentVectors C fun l => p.2 (k.succAbove l)} := by
  have h (p : M × (Fin (n + 1) → ℂ)) : HasMFDerivAt 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (fun p : M × (Fin (n + 1) → ℂ) => fun l => p.2 (k.succAbove l)) p (planeSplitting d k).snd :=
    (ContinuousLinearMap.pi fun l : Fin n => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) => ℂ) (k.succAbove l)).hasFDerivAt.hasMFDerivAt.comp p
        (hasMFDerivAt_joinSnd p)
  have h' : ContMDiff 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun p : M × (Fin (n + 1) → ℂ) => fun l => p.2 (k.succAbove l)) :=
    (contDiff_pi.2 fun l => contDiff_apply ℝ ℂ (k.succAbove l)).contMDiff.comp
      (contMDiff_snd.comp contMDiff_ofJoined)
  ext u
  constructor
  · intro hu
    have h1 := mfderiv_mem_tangentVectors contMDiff_edgeProjection (S := B) (fun p hp => hp.1) hu
    have h2 := mfderiv_mem_tangentVectors h' (S := C) (fun p hp => hp.2) hu
    rw [(hasMFDerivAt_edgeProjection p).mfderiv] at h1
    rw [(h p).mfderiv] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨⟨c, hc, hcB, h0, h1⟩, ⟨c', hc', hcC, h0', h1'⟩⟩
    refine ⟨fun τ => ((c τ).1, insertPlane k ((c τ).2, c' τ)), ?_, ?_, ?_, ?_⟩
    · exact contMDiff_toJoined.comp ((contMDiff_fst.comp (contMDiff_ofJoined.comp hc)).prodMk
        (((insertPlane k).contDiff.restrict_scalars ℝ).contMDiff.comp
          ((contMDiff_snd.comp (contMDiff_ofJoined.comp hc)).prodMk_space hc')))
    · rintro _ ⟨τ, rfl⟩
      refine ⟨(edgeProjection_insertPlane (c τ) (c' τ)).symm ▸ hcB ⟨τ, rfl⟩, ?_⟩
      simp only [insertPlane_apply_succAbove]
      exact hcC ⟨τ, rfl⟩
    · beta_reduce
      rw [h0, h0']
      exact Prod.ext rfl ((insertPlane k).apply_symm_apply p.2)
    · have hd := (hc.mdifferentiableAt (x := 0) (by simp)).hasMFDerivAt
      have hd' := (hc'.mdifferentiableAt (x := 0) (by simp)).hasMFDerivAt
      have h2 := (hasMFDerivAt_joinSnd (c 0)).comp 0 hd
      have h3 := ((insertPlane k).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp (0 : ℝ)
        (show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 1 → ℂ) × (Fin n → ℂ)) (fun τ => ((c τ).2, c' τ)) 0 _
          from ⟨h2.1.prodMk hd'.1, h2.2.prodMk hd'.2⟩)
      have h4 := (hasMFDerivAt_toJoined ((c 0).1, insertPlane k ((c 0).2, c' 0))).comp 0
        (((hasMFDerivAt_joinFst (c 0)).comp 0 hd).prodMk h3)
      have h5 : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + 1) → ℂ) c 0 (1 : ℝ) : Fin (d + 1) → ℂ),
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) c' 0 (1 : ℝ) : Fin n → ℂ)) = (splitPlane d k).symm u :=
        Prod.ext h1 h1'
      exact (congrArg (fun L : ℝ →L[ℝ] Fin (d + (n + 1)) → ℂ => L 1) h4.mfderiv).trans
        ((congrArg (splitPlane d k) h5).trans ((splitPlane d k).apply_symm_apply u))

end SymplecticKhovanov
