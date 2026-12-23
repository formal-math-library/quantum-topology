/-
Boxes over squares in a surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Strand
import Canon.Lemmas.Manifold.TimeDerivative

/-!
# Boxes over squares

The box over a square in a surface is embedded in the cylinder over the surface, as the strata of a
ribbon graph are.  An arc runs down in it if its sign is `+` and upwards otherwise.

## Main results

* `FurtherTheory.GraphHQFT.isThick_boxOver`: the box over a square with the right orientation.
-/

open Set HQFT RibbonGraphB Module
open Manifold.ProdOverHalfSpace InstantonFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type*} [TopologicalSpace X] {x : X} (M : HQFT.XManifold.{0} X x 2)

/-- The height in the box over a square of sign `ε`: an arc runs from the height `1` to the height
`0` if the sign is `+` and from `0` to `1` otherwise. -/
def turned (ε : Bool) (t : ℝ) : ℝ :=
  bif ε then t else 1 - t

/-- The box of sign `ε` over the square `f`, in the cylinder. -/
def boxOver (ε : Bool) (f : ℝ × ℝ → M.M) (p : ℝ × ℝ × ℝ) : M.cylinderCobordism.W :=
  M.slice (projIcc 0 1 zero_le_one (turned ε p.2.1)) (f (p.1, p.2.2))

theorem turned_mem {ε : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : turned ε t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := ht
  cases ε
  · exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₀⟩
  · exact ⟨h₀, h₁⟩

theorem turned_turned (ε : Bool) (t : ℝ) : turned ε (turned ε t) = t := by
  cases ε <;> simp [turned]

/-- The derivative of the height. -/
def speed (ε : Bool) : ℝ :=
  bif ε then 1 else -1

theorem speed_ne_zero (ε : Bool) : speed ε ≠ 0 := by
  cases ε <;> simp [speed]

theorem hasFDerivAt_turned (ε : Bool) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ => turned ε p.2.1)
      (speed ε • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
  have h : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  cases ε
  · exact (h.const_sub 1).congr_fderiv (neg_one_smul ℝ _).symm
  · simpa [turned, speed] using h

/-- The inclusion of the interval, inverted between its ends. -/
theorem hasMFDerivAt_projIcc {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    HasMFDerivAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t :=
    ((contMDiffOn_projIcc (n := 1)).contMDiffAt (Icc_mem_nhds h₀ h₁)).mdifferentiableAt (by simp)
  have hp : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, h₀.le, h₁.le⟩ := projIcc_of_mem _ ⟨h₀.le, h₁.le⟩
  refine hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun a => ?_)
  have h := mfderiv_comp t (Manifold.mdifferentiableAt_subtypeVal_unitInterval
    (projIcc (0 : ℝ) 1 zero_le_one t)) hd
  have he : (Subtype.val : unitInterval → ℝ) ∘ projIcc (0 : ℝ) 1 zero_le_one =ᶠ[𝓝 t] id := by
    filter_upwards [Icc_mem_nhds h₀ h₁] with s hs
    simp [projIcc_of_mem _ hs]
  rw [he.mfderiv_eq, mfderiv_id] at h
  have h' := (DFunLike.congr_fun h a).trans (Manifold.mfderiv_subtypeVal_apply_of_lt
    (projIcc (0 : ℝ) 1 zero_le_one t) (by rw [hp]; exact h₁)
    (mfderiv 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t a))
  have key : ∀ (b : ℝ) (v : EuclideanSpace ℝ (Fin 1)), b = v 0 →
      v = (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) b := by
    rintro _ v rfl
    ext j
    rw [Subsingleton.elim j 0]
    simp
  exact key _ _ h'

variable {M} {f : ℝ × ℝ → M.M} {q : ℝ × ℝ} {ε : Bool}

/-- The projection of space along the heights. -/
def flat : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem mfderiv_boxOver (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q) (ε : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (boxOver M ε f) (q.1, t, q.2) v =
      modelEquiv 2 (EuclideanSpace.single 0 (speed ε * v.2.1),
        (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q)
          (flat v)) := by
  have ht' : turned ε t ∈ Ioo (0 : ℝ) 1 := by
    cases ε
    · exact ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
    · exact ht
  have h₂ := (hasMFDerivAt_projIcc ht'.1 ht'.2).comp (q.1, t, q.2)
    (hasFDerivAt_turned ε (q.1, t, q.2)).hasMFDerivAt
  have h₃ := HasMFDerivAt.comp (f := flat) (q.1, t, q.2) hf.hasMFDerivAt
    flat.hasFDerivAt.hasMFDerivAt
  have h := (hasMFDerivAt_ofProd _).comp (q.1, t, q.2) (h₂.prodMk h₃)
  refine (DFunLike.congr_fun h.mfderiv v).trans (congrArg (modelEquiv 2) (Prod.ext ?_ rfl))
  change (speed ε * v.2.1) • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = _
  ext j
  simp

/-- The determinant of the differential of the box over a square, with upwards first. -/
theorem det_boxOver (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (D : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)))
    (hD : ∀ v, D v = modelEquiv 2 (EuclideanSpace.single 0 (c * v.2.1), L (flat v))) :
    ((EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.det fun i =>
      D (((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1)) i)) =
      c * (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i => L (Basis.finTwoProd ℝ i) := by
  have e : ((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1) : Fin 3 → ℝ × ℝ × ℝ) =
      ![(0, 1, 0), (1, 0, 0), (0, 0, 1)] := by
    funext j
    have hs : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := rfl
    fin_cases j <;> simp [spaceCoord, hs]
  rw [Basis.det_apply, Basis.det_apply, Matrix.det_fin_three, Matrix.det_fin_two, e]
  have h₀ : L (0, 0) = 0 := map_zero L
  have h₂ : ∀ v : Fin 3 → ℝ, v 2 = v (Fin.succ 1) := fun v => rfl
  have h₁ : ∀ v : Fin 3 → ℝ, v 1 = v (Fin.succ 0) := fun v => rfl
  simp only [Basis.toMatrix_apply, hD, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  simp [modelEquiv, flat, h₀, h₂, h₁]
  simp only [Fin.cons_succ]
  ring

theorem mem_within_univ {p : ℝ × ℝ × ℝ} : p ∈ within univ ↔ p.2.1 ∈ Icc (0 : ℝ) 1 :=
  ⟨fun h => ⟨h.1 trivial, h.2 trivial⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

theorem turned_level (ε e : Bool) : turned ε (level e) = level (e == ε) := by
  cases ε <;> cases e <;> simp [turned, level]

theorem boxOver_eq_slice_iff {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (0 : ℝ) 1) {t : Icc (0 : ℝ) 1}
    {m : M.M} : boxOver M ε f p = M.slice t m ↔ turned ε p.2.1 = t ∧ f (p.1, p.2.2) = m := by
  constructor
  · intro h
    have h := congrArg (fun w : OrientedCylinder.Space 2 M.M => toProd w) h
    have h₁ : projIcc 0 1 zero_le_one (turned ε p.2.1) = t := congrArg Prod.fst h
    rw [projIcc_of_mem _ (turned_mem hp)] at h₁
    exact ⟨congrArg Subtype.val h₁, congrArg Prod.snd h⟩
  · rintro ⟨h, rfl⟩
    exact congrArg (fun t => M.slice t _) ((projIcc_of_mem _ (turned_mem hp)).trans (Subtype.ext h))

theorem boxOver_mem_boundary_iff {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (0 : ℝ) 1) :
    boxOver M ε f p ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W ↔
      ∃ e ∈ univ, p.2.1 = level e := by
  have h' : ∀ e, turned ε p.2.1 = level e ↔ p.2.1 = level (e == ε) := fun e => by
    rw [← turned_level, ← (Function.LeftInverse.injective (turned_turned ε)).eq_iff, turned_turned]
  rw [← M.cylinderCobordism.range_union]
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · exact ⟨_, trivial, (h' false).1 ((boxOver_eq_slice_iff hp).1 hm.symm).1⟩
    · exact ⟨_, trivial, (h' true).1 ((boxOver_eq_slice_iff hp).1 hm.symm).1⟩
  · rintro ⟨e, -, he⟩
    have he' : turned ε p.2.1 = level (e == ε) := he ▸ turned_level ε e
    cases hb : e == ε
    · exact .inl ⟨_, ((boxOver_eq_slice_iff (t := ⊥) hp).2 ⟨by rw [he', hb]; rfl, rfl⟩).symm⟩
    · exact .inr ⟨_, ((boxOver_eq_slice_iff (t := ⊤) hp).2 ⟨by rw [he', hb]; rfl, rfl⟩).symm⟩

/-- The orientation of the box over a square in its middle. -/
theorem preservesAt_boxOver (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : speed ε * (((M.orientation.sign (f q) : ℤˣ) : ℤ) : ℝ) *
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
        (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q)
          (Basis.finTwoProd ℝ i)) < 0) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
      (-M.cylinderCobordism.orientation.toOrientation) (boxOver M ε f) (q.1, t, q.2) := by
  have hdet := det_boxOver _ _ _ (mfderiv_boxOver hf ε ht)
  have h3' : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 3 := by simp
  have hc : couponOrientation = (((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1)).reindex
      (finCongr finrank_space.symm)).orientation :=
    congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)
  have hσ : M.cylinderCobordism.orientation.sign (boxOver M ε f (q.1, t, q.2)) =
      M.orientation.sign (f q) := by
    refine OrientedCylinder.sign_of_lt _ ?_
    change ((projIcc (0 : ℝ) 1 zero_le_one (turned ε t) : Icc (0 : ℝ) 1) : ℝ) < 1
    rw [projIcc_of_mem _ (turned_mem ⟨ht.1.le, ht.2.le⟩)]
    cases ε
    · exact sub_lt_self _ ht.1
    · exact ht.2
  rcases Int.units_eq_one_or (M.orientation.sign (f q)) with h' | h'
  · refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg finrank_space h3'
      ((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1))
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis hc (if_pos (hσ.trans h')) ?_
    refine (iff_of_eq (congrArg (· < 0) hdet)).2 ?_
    simpa [h'] using h
  · have h₁ : M.orientation.sign (f q) ≠ 1 := by simp [h']
    refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_space h3'
      ((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1))
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis hc ((congrArg Neg.neg
        (if_neg (hσ ▸ h₁))).trans (@neg_neg (Orientation ℝ (EuclideanSpace ℝ
          (Fin (2 + 1))) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))))) _ _)) ?_
    refine (iff_of_eq (congrArg (0 < ·) hdet)).2 ?_
    simpa [h'] using h

/-- The box over a smoothly embedded square is embedded in the cylinder as the strata of a ribbon
graph are, if the orientation is right in the middle of the square. -/
theorem isThick_boxOver {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hc : Convex ℝ U)
    (hbU : Icc 0 1 ×ˢ Icc (-1) 1 ⊆ U) (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f U) (hi : InjOn f U)
    (hd : ∀ q ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q))
    (ho : speed ε * (((M.orientation.sign (f (1 / 2, 0)) : ℤˣ) : ℤ) : ℝ) *
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det fun i =>
        (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (1 / 2, 0)) (Basis.finTwoProd ℝ i)) < 0) :
    IsThick M.cylinderCobordism.toCobordism univ (boxOver M ε f) := by
  let D := Manifold.ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M.M) ∞
  have hV := hU.preimage flat.continuous
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (boxOver M ε f)
      (flat ⁻¹' U ∩ within univ) := by
    refine D.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk
      (contMDiffOn_projIcc.comp (t := Icc (0 : ℝ) 1) ?_ fun p hp =>
        turned_mem (mem_within_univ.1 hp.2)) (hs.comp flat.contDiff.contMDiff.contMDiffOn
          fun p hp => hp.1))
    refine ContDiff.contMDiff (n := ∞) ?_ |>.contMDiffOn
    cases ε <;> simp only [turned, cond_false, cond_true] <;> fun_prop
  have hinj : ∀ p ∈ flat ⁻¹' U ∩ within univ, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (boxOver M ε f) (within univ) p) := by
    intro p hp
    have hdp : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (boxOver M ε f)
        (within univ) p := ((hF p hp).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hp.1)) self_mem_nhdsWithin)
    have hu := uniqueMDiffOn_within univ p hp.2
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (flat p) :=
      (hs.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)
    have h₀ : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) D.symm (boxOver M ε f p) :=
      D.symm.contMDiff.mdifferentiableAt (by simp)
    let g₁ : M.cylinderCobordism.W → ℝ := fun w => (D.symm w).1
    let g₂ : M.cylinderCobordism.W → M.M := fun w => (D.symm w).2
    have h₁ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ) g₁ (boxOver M ε f p) :=
      (contMDiff_subtypeVal_Icc (n := ∞).mdifferentiableAt (by simp)).comp (boxOver M ε f p)
        (mdifferentiableAt_fst.comp _ h₀)
    have h₂ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) g₂ (boxOver M ε f p) :=
      mdifferentiableAt_snd.comp _ h₀
    have c : ∀ p, D.symm (boxOver M ε f p) =
        (projIcc 0 1 zero_le_one (turned ε p.2.1), f (flat p)) := fun p => D.symm_apply_apply _
    have c₁ : ∀ p ∈ within univ, (g₁ ∘ boxOver M ε f) p = turned ε p.2.1 := fun p hp => by
      simp only [g₁, Function.comp_apply, c,
        projIcc_of_mem _ (turned_mem (ε := ε) (mem_within_univ.1 hp))]
    have c₂ : g₂ ∘ boxOver M ε f = f ∘ flat := funext fun p => congrArg Prod.snd (c p)
    have e₁ := mfderiv_comp_mfderivWithin p h₁ hdp hu
    have e₂ := mfderiv_comp_mfderivWithin p h₂ hdp hu
    rw [mfderivWithin_congr c₁ (c₁ p hp.2),
      (hasFDerivAt_turned ε p).hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin hu] at e₁
    rw [c₂, (hfd.hasMFDerivAt.comp p flat.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt.mfderivWithin
      hu] at e₂
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have a₁ : speed ε * v.2.1 = 0 := (DFunLike.congr_fun e₁ v).trans
      ((congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ) g₁ _) hv).trans (map_zero _))
    have a₂ : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (flat p) (flat v) = 0 := (DFunLike.congr_fun e₂ v).trans
      ((congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) g₂ _) hv).trans (map_zero _))
    have a₃ : flat v = 0 := (injective_iff_map_eq_zero _).1 (hd _ hp.1) _ a₂
    exact Prod.ext (congrArg Prod.fst a₃ : v.1 = 0)
      (Prod.ext ((mul_eq_zero.1 a₁).resolve_left (speed_ne_zero ε)) (congrArg Prod.snd a₃ : v.2.2 = 0))
  refine ⟨flat ⁻¹' U, hV, fun p hp => hbU ⟨hp.1, hp.2.2⟩, hF, ?_,
    fun p hp => ⟨hinj p hp, boxOver_mem_boundary_iff (mem_within_univ.1 hp.2), fun hpi => ?_⟩⟩
  · rintro p ⟨hp, hp₁⟩ p' ⟨hp', hp₁'⟩ h
    obtain ⟨h₁, h₂⟩ := (boxOver_eq_slice_iff (mem_within_univ.1 hp₁)).1 h
    rw [projIcc_of_mem _ (turned_mem (mem_within_univ.1 hp₁'))] at h₁
    have h₃ : (p.1, p.2.2) = (p'.1, p'.2.2) := hi hp hp' h₂
    obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
    exact Prod.ext h₄ (Prod.ext ((Function.LeftInverse.injective (turned_turned ε)) h₁) h₅)
  · have hin : p ∈ interior (within univ) := mem_interior_within hp.2 fun e _ he => by
      rw [← ModelWithCorners.compl_boundary] at hpi
      exact hpi ((boxOver_mem_boundary_iff (mem_within_univ.1 hp.2)).2 ⟨e, trivial, he⟩)
    have hF' : ∀ q ∈ flat ⁻¹' U ∩ interior (within univ),
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (boxOver M ε f) q := fun q hq =>
      (hF q ⟨hq.1, interior_subset hq.2⟩).contMDiffAt
        (Filter.inter_mem (hV.mem_nhds hq.1) (mem_interior_iff_mem_nhds.1 hq.2))
    refine (preservesAt_boxOver ((hs.contMDiffAt (hU.mem_nhds ?_)).mdifferentiableAt (by simp))
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ho).of_isPreconnected
      ((hc.linear_preimage flat.toLinearMap).inter (convex_within univ).interior).isPreconnected
      (fun q hq => (hF' q hq).of_le (by simp)) (fun q hq => ?_)
      ⟨hbU ?_, centre_mem_interior_within⟩ ⟨hp.1, hin⟩
    · exact hbU ⟨by norm_num, by norm_num⟩
    · have h := hinj q ⟨hq.1, interior_subset hq.2⟩
      rw [mfderivWithin_eq_mfderiv ((uniqueMDiffOn_within univ) q (interior_subset hq.2))
        ((hF' q hq).mdifferentiableAt (by simp))] at h
      let L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (boxOver M ε f) q
      exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 + 1))))
          (by rw [finrank_space]; simp)).1 h⟩
    · change ((1 / 2 : ℝ), (0 : ℝ)) ∈ _
      exact ⟨by norm_num, by norm_num⟩

end FurtherTheory.GraphHQFT
