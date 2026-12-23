/-
Products with planes in which one plane is kept apart.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent

/-!
# One plane apart

In the product of a manifold with planes one plane can be put to the manifold and the other ones
apart.  Fixed values in the other planes give a submanifold, the product of the manifold with the
one plane, and the other planes are its normal directions.

## Main definitions

* `SymplecticKhovanov.edgeSplitting d k`: the decomposition of the tangent spaces.
* `SymplecticKhovanov.edgeInclusion ζ k`: the submanifold over the values `ζ` in the other planes.
* `SymplecticKhovanov.edgeProjection k`: the projection to the manifold and the one plane.

## Main results

* `SymplecticKhovanov.tangentVectors_apart`: the tangent vectors of a product.
* `SeidelSmith.IntertwinesPaths.isAlmostComplexPath`,
  `SeidelSmith.IntertwinesPaths.isHolomorphicDisk_of_comp`: the structures and discs of a retract.
-/

open Set Metric HeegaardFloer SeidelSmith FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

/-! ### Retracts -/

namespace SeidelSmith

variable {m d : ℕ} {Z X : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J' : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {q : X → Z}

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivative of a retraction on the vectors of the retract. -/
theorem mfderiv_retraction {j : Z → X} (hj : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j)
    (hq : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ q) (hqj : Function.LeftInverse q j) (z : Z)
    (v : TangentSpace 𝓘(ℝ, Fin m → ℂ) z) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) q (j z)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j z v) = v :=
  DFunLike.congr_fun (hasMFDerivAt_unique
    (((hq (j z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((hj z).mdifferentiableAt (by simp)).hasMFDerivAt)
    ((hasMFDerivAt_id z).congr_of_eventuallyEq (.of_forall hqj))) v

/-- **The structures of a retract** of a manifold with a path of almost complex structures. -/
theorem IntertwinesPaths.isAlmostComplexPath {j : Z → X} (h : IntertwinesPaths j J' J)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hj : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j)
    (hq : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ q) (hqj : Function.LeftInverse q j) :
    IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J' := by
  have hd := mfderiv_retraction hj hq hqj
  refine ⟨fun s hs z v => ?_, ?_⟩
  · refine (hd z _).symm.trans ?_
    rw [h s hs, h s hs, hJ.1 s hs, map_neg]
    exact congrArg (- ·) (hd z v)
  · have hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin m → ℂ).tangent)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞ (Prod.map (id : ℝ → ℝ)
          (tangentMap 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) j)) :=
      contMDiff_id.prodMap (hj.contMDiff_tangentMap le_rfl)
    refine ((hq.contMDiff_tangentMap le_rfl).comp_contMDiffOn
      (hJ.2.comp (s := Icc (0 : ℝ) 1 ×ˢ univ) hT.contMDiffOn
        fun a ha => ⟨ha.1, mem_univ _⟩)).congr fun a ha => ?_
    obtain ⟨s, z, v⟩ := a
    have h1 : ∀ (z' : Z) (_ : z' = z) (w : Fin m → ℂ),
        (⟨z', w⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) Z) = ⟨z, w⟩ := by
      rintro _ rfl _
      rfl
    refine Eq.trans ?_ (h1 _ (hqj z) _).symm
    exact congrArg (fun w : Fin m → ℂ => (⟨z, w⟩ : TangentBundle 𝓘(ℝ, Fin m → ℂ) Z))
      ((hd z _).symm.trans (congrArg _ (h s ha.1 z v)))

omit [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The discs of a retract** that are holomorphic in the manifold are holomorphic. -/
theorem IntertwinesPaths.isHolomorphicDisk_of_comp {j : C(Z, X)} (h : IntertwinesPaths j J' J)
    (hj : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j)
    (hq : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ q) (hqj : Function.LeftInverse q j)
    {w : C(closedBall (0 : ℂ) 1, Z)} (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (j.comp w)) :
    IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) J' w := by
  have hext : diskExtension (j.comp w) = j ∘ diskExtension w :=
    funext fun z => MaslovTransport.diskExtension_comp j w z
  obtain ⟨hs, hw⟩ := hw
  rw [hext] at hs hw
  have hs' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension w) (ball 0 1) :=
    (hq.comp_contMDiffOn hs).congr fun z _ => (hqj _).symm
  refine ⟨hs', fun z hz => ?_⟩
  have hd := (hs'.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hjd := (hj (diskExtension w z)).mdifferentiableAt (by simp)
  have h1 := hw z hz
  rw [mfderiv_comp z hjd hd] at h1
  have h2 := h1.trans (h _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ _).symm
  have h3 := mfderiv_retraction hj hq hqj (diskExtension w z)
  exact (h3 _).symm.trans ((congrArg _ h2).trans (h3 _))

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ}

/-- The tuples whose entry `k` is put apart. -/
def apartEquiv (k : Fin (n + 1)) : ((Fin 1 → ℂ) × (Fin n → ℂ)) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun v := k.insertNth (v.1 0) v.2
  map_add' v w := Fin.insertNth_eq_iff.2 ⟨by simp, funext fun i => by simp [Fin.removeNth]⟩
  map_smul' c v := Fin.insertNth_eq_iff.2 ⟨by simp, funext fun i => by simp [Fin.removeNth]⟩
  invFun w := (fun _ => w k, k.removeNth w)
  left_inv v := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [Subsingleton.elim i 0]
      exact Fin.insertNth_apply_same (α := fun _ => ℂ) k (v.1 0) v.2
    · exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) k (v.1 0) v.2 i
  right_inv w := Fin.insertNth_self_removeNth k w

/-- The decomposition of the tangent spaces of the product with planes in the directions of the
manifold and of the plane `k`, and those of the other planes. -/
def edgeSplitting (d : ℕ) (k : Fin (n + 1)) : FibreSplitting (d + 1) n (d + (n + 1)) where
  equiv := (((joinSplitting d 1).equiv.symm.prodCongr (.refl ℂ (Fin n → ℂ))).trans
    (.prodAssoc ℂ (Fin d → ℂ) (Fin 1 → ℂ) (Fin n → ℂ))).trans
      (((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)).prodCongr
        (apartEquiv k).toContinuousLinearEquiv).trans (joinSplitting d (n + 1)).equiv)
  mem_realVectors_iff v w := by
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinSplitting d 1).equiv.surjective v
    rw [(joinSplitting d 1).mem_realVectors_iff]
    have h : (((joinSplitting d 1).equiv.symm.prodCongr (.refl ℂ (Fin n → ℂ))).trans
        (.prodAssoc ℂ (Fin d → ℂ) (Fin 1 → ℂ) (Fin n → ℂ)))
          ((joinSplitting d 1).equiv (a, t), w) = (a, t, w) := by simp
    rw [ContinuousLinearEquiv.trans_apply, h]
    refine ((joinSplitting d (n + 1)).mem_realVectors_iff a (k.insertNth (t 0) w)).trans ?_
    rw [and_assoc]
    refine and_congr_right fun _ => ?_
    constructor
    · refine fun h => ⟨fun i => ?_, fun i => ?_⟩
      · rw [Subsingleton.elim i 0]
        simpa using h k
      · simpa using h (k.succAbove i)
    · refine fun h => Fin.succAboveCases k ?_ fun i => ?_
      · simpa using h.1 0
      · simpa using h.2 i

variable {k : Fin (n + 1)}

/-- The vectors in the directions of the manifold and of the plane `k`. -/
theorem edgeSplitting_inl (a : Fin d → ℂ) (t : Fin 1 → ℂ) :
    (edgeSplitting d k).inl (joinEquiv d 1 (a, t)) =
      joinEquiv d (n + 1) (a, Pi.single k (t 0)) := by
  have h : (((joinSplitting d 1).equiv.symm.prodCongr (.refl ℂ (Fin n → ℂ))).trans
      (.prodAssoc ℂ (Fin d → ℂ) (Fin 1 → ℂ) (Fin n → ℂ)))
        ((joinSplitting d 1).equiv (a, t), 0) = (a, t, 0) := by simp
  refine (congrArg (((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)).prodCongr
    (apartEquiv k).toContinuousLinearEquiv).trans (joinSplitting d (n + 1)).equiv) h).trans ?_
  exact congrArg (fun w => joinEquiv d (n + 1) (a, w))
    (Fin.insertNth_zero_right (α := fun _ => ℂ) k (t 0))

/-- The vectors in the directions of the other planes. -/
theorem edgeSplitting_inr (w : Fin n → ℂ) :
    (edgeSplitting d k).inr w = joinEquiv d (n + 1) (0, k.insertNth 0 w) := by
  have h : (((joinSplitting d 1).equiv.symm.prodCongr (.refl ℂ (Fin n → ℂ))).trans
      (.prodAssoc ℂ (Fin d → ℂ) (Fin 1 → ℂ) (Fin n → ℂ))) (0, w) = (0, 0, w) := by simp
  exact congrArg (((ContinuousLinearEquiv.refl ℂ (Fin d → ℂ)).prodCongr
    (apartEquiv k).toContinuousLinearEquiv).trans (joinSplitting d (n + 1)).equiv) h

/-- The parts of a vector. -/
theorem edgeSplitting_joinEquiv (a : Fin d → ℂ) (t : Fin (n + 1) → ℂ) :
    (edgeSplitting d k).fst (joinEquiv d (n + 1) (a, t)) = joinEquiv d 1 (a, fun _ => t k) ∧
      (edgeSplitting d k).snd (joinEquiv d (n + 1) (a, t)) = k.removeNth t := by
  have h : joinEquiv d (n + 1) (a, t) = (edgeSplitting d k).inl (joinEquiv d 1 (a, fun _ => t k)) +
      (edgeSplitting d k).inr (k.removeNth t) := by
    rw [edgeSplitting_inl, edgeSplitting_inr, ← map_add, Prod.mk_add_mk, add_zero]
    refine congrArg (fun w => joinEquiv d (n + 1) (a, w)) (funext ?_)
    exact Fin.succAboveCases k (by simp) fun i => by simp
  rw [h]
  simp

/-! ### The projection and the inclusion -/

variable {M : Type*}

/-- The projection to the manifold and the plane `k`. -/
def edgeProjection (k : Fin (n + 1)) (p : M × (Fin (n + 1) → ℂ)) : M × (Fin 1 → ℂ) :=
  (p.1, fun _ => p.2 k)

variable [TopologicalSpace M]

/-- The product of the manifold with the plane `k`, over the values `ζ` in the other planes. -/
def edgeInclusion (ζ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    C(M × (Fin 1 → ℂ), M × (Fin (n + 1) → ℂ)) where
  toFun p := (p.1, Function.update ζ k (p.2 0))
  continuous_toFun := continuous_fst.prodMk (continuous_const.update k (by fun_prop))

theorem edgeProjection_edgeInclusion (ζ : Fin (n + 1) → ℂ) (p : M × (Fin 1 → ℂ)) :
    edgeProjection k (edgeInclusion ζ k p) = p :=
  Prod.ext rfl (funext fun i => by simp [edgeProjection, edgeInclusion, Subsingleton.elim i 0])

variable [ChartedSpace (Fin d → ℂ) M]

/-- The derivative of the projection. -/
theorem hasMFDerivAt_edgeProjection (p : M × (Fin (n + 1) → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (edgeProjection k) p
      (edgeSplitting d k).fst := by
  have h : HasFDerivAt (fun (ζ : Fin (n + 1) → ℂ) (_ : Fin 1) => ζ k)
      (ContinuousLinearMap.pi fun _ => .proj k) p.2 :=
    (ContinuousLinearMap.pi fun _ : Fin 1 =>
      (.proj k : (Fin (n + 1) → ℂ) →L[ℝ] ℂ)).hasFDerivAt
  refine ((hasMFDerivAt_toJoined (d := d) (n := 1) (edgeProjection k p)).comp p
    ((hasMFDerivAt_joinFst p).prodMk
      (h.hasMFDerivAt.comp p (hasMFDerivAt_joinSnd p)))).congr_mfderiv
        (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (n + 1)).surjective v
  exact (congrArg (fun v : (Fin d → ℂ) × (Fin (n + 1) → ℂ) => joinEquiv d 1 (v.1, fun _ => v.2 k))
    ((joinEquiv d (n + 1)).symm_apply_apply (a, t))).trans (edgeSplitting_joinEquiv a t).1.symm

/-- The derivative of the coordinates in the other planes. -/
theorem hasMFDerivAt_removeNth (p : M × (Fin (n + 1) → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (fun p : M × (Fin (n + 1) → ℂ) => k.removeNth p.2) p (edgeSplitting d k).snd := by
  have h : HasFDerivAt (fun ζ : Fin (n + 1) → ℂ => k.removeNth ζ)
      (ContinuousLinearMap.pi fun i => .proj (k.succAbove i)) p.2 :=
    (ContinuousLinearMap.pi fun i : Fin n =>
      (.proj (k.succAbove i) : (Fin (n + 1) → ℂ) →L[ℝ] ℂ)).hasFDerivAt
  refine (h.hasMFDerivAt.comp p (hasMFDerivAt_joinSnd p)).congr_mfderiv
    (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (n + 1)).surjective v
  exact (congrArg (fun v : (Fin d → ℂ) × (Fin (n + 1) → ℂ) => k.removeNth v.2)
    ((joinEquiv d (n + 1)).symm_apply_apply (a, t))).trans (edgeSplitting_joinEquiv a t).2.symm

/-- The derivative of the inclusion. -/
theorem hasMFDerivAt_edgeInclusion (ζ : Fin (n + 1) → ℂ) (p : M × (Fin 1 → ℂ)) :
    HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) (edgeInclusion ζ k) p
      (edgeSplitting d k).inl := by
  have h : HasFDerivAt (fun z : Fin 1 → ℂ => Function.update ζ k (z 0))
      (ContinuousLinearMap.pi fun l => if l = k then
        (.proj 0 : (Fin 1 → ℂ) →L[ℝ] ℂ) else 0) p.2 := by
    refine hasFDerivAt_pi.2 fun l => ?_
    by_cases hl : l = k
    · subst hl
      simpa using hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) p.2
    · simpa [hl] using hasFDerivAt_const (𝕜 := ℝ) (ζ l) p.2
  refine ((hasMFDerivAt_toJoined (d := d) (n := n + 1) (edgeInclusion ζ k p)).comp p
    ((hasMFDerivAt_joinFst p).prodMk
      (h.hasMFDerivAt.comp p (hasMFDerivAt_joinSnd p)))).congr_mfderiv
        (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d 1).surjective v
  refine (congrArg (fun v : (Fin d → ℂ) × (Fin 1 → ℂ) => joinEquiv d (n + 1) (v.1, fun l =>
    (if l = k then .proj 0 else 0 : (Fin 1 → ℂ) →L[ℝ] ℂ) v.2))
      ((joinEquiv d 1).symm_apply_apply (a, t))).trans (Eq.trans ?_ (edgeSplitting_inl a t).symm)
  refine congrArg (fun w => joinEquiv d (n + 1) (a, w)) (funext fun l => ?_)
  by_cases hl : l = k
  · subst hl
    simp
  · simp [hl]

/-- The projection is smooth. -/
theorem contMDiff_edgeProjection :
    ContMDiff 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞
      (edgeProjection k : M × (Fin (n + 1) → ℂ) → M × (Fin 1 → ℂ)) :=
  contMDiff_toJoined.comp ((contMDiff_fst.comp contMDiff_ofJoined).prodMk
    ((contDiff_pi.2 fun _ => contDiff_apply ℝ ℂ k).contMDiff.comp
      (contMDiff_snd.comp contMDiff_ofJoined)))

/-- A point of the product and values in the other planes, together, depend smoothly on them. -/
theorem contMDiff_insertNth : ContMDiff (𝓘(ℝ, Fin (d + 1) → ℂ).prod 𝓘(ℝ, Fin n → ℂ))
    𝓘(ℝ, Fin (d + (n + 1)) → ℂ) ∞ fun q : (M × (Fin 1 → ℂ)) × (Fin n → ℂ) =>
      ((q.1.1, k.insertNth (q.1.2 0) q.2) : M × (Fin (n + 1) → ℂ)) := by
  have h : ContDiff ℝ ∞ fun v : (Fin 1 → ℂ) × (Fin n → ℂ) =>
      (k.insertNth (v.1 0) v.2 : Fin (n + 1) → ℂ) :=
    (apartEquiv k).toContinuousLinearEquiv.contDiff.restrict_scalars ℝ
  have h1 := contMDiff_ofJoined.comp (contMDiff_fst (I := 𝓘(ℝ, Fin (d + 1) → ℂ))
    (J := 𝓘(ℝ, Fin n → ℂ)) (M := M × (Fin 1 → ℂ)) (N := Fin n → ℂ))
  exact contMDiff_toJoined.comp ((contMDiff_fst.comp h1).prodMk
    (h.contMDiff.comp ((contMDiff_snd.comp h1).prodMk_space contMDiff_snd)))

/-- The inclusion is smooth. -/
theorem contMDiff_edgeInclusion (ζ : Fin (n + 1) → ℂ) :
    ContMDiff 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) ∞
      (edgeInclusion (M := M) ζ k) := by
  refine ((contMDiff_insertNth (k := k)).comp (contMDiff_id.prodMk
    (contMDiff_const (c := k.removeNth ζ)))).congr fun p => Prod.ext rfl ?_
  exact (Fin.insertNth_removeNth k _ ζ).symm

/-- **The tangent vectors of a product** of a subset of the manifold and the plane `k` with one of
the other planes. -/
theorem tangentVectors_apart {U : Set (M × (Fin 1 → ℂ))} {B : Set (Fin n → ℂ)}
    {p : M × (Fin (n + 1) → ℂ)} :
    tangentVectors (d := d + (n + 1))
        {p : M × (Fin (n + 1) → ℂ) | edgeProjection k p ∈ U ∧ k.removeNth p.2 ∈ B} p =
      {v | (edgeSplitting d k).fst v ∈ tangentVectors (d := d + 1) U (edgeProjection k p) ∧
        (edgeSplitting d k).snd v ∈ tangentVectors (d := n) B (k.removeNth p.2)} := by
  ext v
  constructor
  · rintro ⟨c, hc, hcU, rfl, rfl⟩
    have hd := ((hc 0).mdifferentiableAt (by simp)).hasMFDerivAt
    refine ⟨⟨fun t => edgeProjection k (c t), contMDiff_edgeProjection.comp hc, ?_, rfl, ?_⟩,
      ⟨fun t => k.removeNth (c t).2, ?_, ?_, rfl, ?_⟩⟩
    · rintro _ ⟨t, rfl⟩
      exact (hcU ⟨t, rfl⟩).1
    · exact DFunLike.congr_fun ((hasMFDerivAt_edgeProjection (c 0)).comp 0 hd).mfderiv (1 : ℝ)
    · exact (contDiff_pi.2 fun i => contDiff_apply ℝ ℂ (k.succAbove i)).contMDiff.comp
        (contMDiff_snd.comp (contMDiff_ofJoined.comp hc))
    · rintro _ ⟨t, rfl⟩
      exact (hcU ⟨t, rfl⟩).2
    · exact DFunLike.congr_fun ((hasMFDerivAt_removeNth (c 0)).comp 0 hd).mfderiv (1 : ℝ)
  · rintro ⟨⟨c, hc, hcU, hc0, h1⟩, ⟨c', hc', hcB, hc0', h2⟩⟩
    let q (t : ℝ) : M × (Fin (n + 1) → ℂ) := ((c t).1, k.insertNth ((c t).2 0) (c' t))
    have hq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + (n + 1)) → ℂ) ∞ q :=
      contMDiff_insertNth.comp (hc.prodMk hc')
    have hq1 : ∀ t, edgeProjection k (q t) = c t := fun t => Prod.ext rfl (funext fun i => by
      simp [edgeProjection, q, Subsingleton.elim i 0])
    have hq2 : ∀ t, k.removeNth (q t).2 = c' t := fun t => by simp [q]
    have hq0 : q 0 = p := Prod.ext (show (c 0).1 = p.1 by rw [hc0]; rfl)
      ((Fin.insertNth_eq_iff (α := fun _ => ℂ)).2 ⟨by rw [hc0]; rfl, hc0'⟩)
    have hd := ((hq 0).mdifferentiableAt (by simp)).hasMFDerivAt
    refine ⟨q, hq, ?_, hq0, ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hq1]
        exact hcU ⟨t, rfl⟩
      · rw [hq2]
        exact hcB ⟨t, rfl⟩
    · have h3 := DFunLike.congr_fun ((hasMFDerivAt_edgeProjection (d := d) (k := k) (q 0)).comp 0
        hd).mfderiv (1 : ℝ)
      have h4 := DFunLike.congr_fun ((hasMFDerivAt_removeNth (d := d) (k := k) (q 0)).comp 0
        hd).mfderiv (1 : ℝ)
      rw [show edgeProjection k ∘ q = c from funext hq1] at h3
      rw [show (fun p : M × (Fin (n + 1) → ℂ) => k.removeNth p.2) ∘ q = c' from funext hq2] at h4
      have h5 := (edgeSplitting d k).inl_add_inr v
      rw [← h1, ← h2] at h5
      refine Eq.trans ?_ h5
      refine ((edgeSplitting d k).inl_add_inr _).symm.trans ?_
      exact congrArg₂ (fun a b => (edgeSplitting d k).inl a + (edgeSplitting d k).inr b) h3.symm
        h4.symm

end SymplecticKhovanov
