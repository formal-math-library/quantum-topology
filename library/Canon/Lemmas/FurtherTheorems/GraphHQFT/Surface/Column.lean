/-
Tiles of a surface and boxes in its cylinder.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Strand
import Canon.Lemmas.Manifold.TimeDerivative
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface

/-!
# Boxes over tiles

The box over a tile of a surface is embedded in the cylinder over the surface, as the strata of a
ribbon graph are.  An arc runs down in it if the sign of the tile is `+` and upwards otherwise.

## Main results

* `FurtherTheorems.GraphHQFT.isThick_overTile_iff`: a square with a sign is a tile if and only if the
  box over it is embedded.
-/

open Set HQFT RibbonGraphB Module FurtherTheory.GraphHQFT
open Manifold.ProdOverHalfSpace InstantonFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold J' 1 M'] {o : Orientation J M} {o' : Orientation J' M'} {f : M → M'} {x : M} {n : ℕ}

theorem PreservesAt.det_ne_zero (h : o.PreservesAt o' f x) (b : Basis (Fin n) ℝ (TangentSpace J x))
    (b' : Basis (Fin n) ℝ (TangentSpace J' (f x))) :
    b'.det (fun i => mfderiv J J' f x (b i)) ≠ 0 := by
  obtain ⟨A, hA, -⟩ := h
  convert (b'.isUnit_det (b.map A)).ne_zero using 2
  funext i
  rw [Basis.map_apply, hA]

variable (hn : finrank ℝ E = n) (hn' : finrank ℝ E' = n) (b : Basis (Fin n) ℝ (TangentSpace J x))
  (b' : Basis (Fin n) ℝ (TangentSpace J' (f x)))
  (hb : o.toFun x = (b.reindex (finCongr hn.symm)).orientation)
  (hb' : o'.toFun (f x) = (b'.reindex (finCongr hn'.symm)).orientation)

include hb hb'

theorem preservesAt_iff_basis_det_pos :
    o.PreservesAt o' f x ↔ 0 < b'.det fun i => mfderiv J J' f x (b i) :=
  ⟨fun h => (not_lt.1 fun hd => h.not_neg
    (preservesAt_neg_of_basis_det_neg hn hn' b b' hb hb' hd)).lt_of_ne (h.det_ne_zero b b').symm,
      preservesAt_of_basis_det_pos hn hn' b b' hb hb'⟩

theorem preservesAt_neg_iff_basis_det_neg :
    o.PreservesAt (-o') f x ↔ (b'.det fun i => mfderiv J J' f x (b i)) < 0 :=
  ⟨fun h => (not_lt.1 fun hd => (preservesAt_of_basis_det_pos hn hn' b b' hb hb' hd).not_neg
    h).lt_of_ne (h.det_ne_zero b b'), preservesAt_neg_of_basis_det_neg hn hn' b b' hb hb'⟩

end Manifold.Orientation

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {x : X} (M : HQFT.XManifold.{0} X x 2)

/-- The height in the box over a tile of sign `ε`, in which an arc runs from the height `1` to the
height `0` if the sign is `+` and from `0` to `1` otherwise. -/
def turned (ε : Bool) (t : ℝ) : ℝ :=
  bif ε then t else 1 - t

/-- The box in the cylinder over the tile `f` of sign `ε`. -/
def overTile (ε : Bool) (f : ℝ × ℝ → M.M) (p : ℝ × ℝ × ℝ) : M.cylinderCobordism.W :=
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

variable {M} {f : ℝ × ℝ → M.M} {q : ℝ × ℝ}

/-- The projection of space along the heights. -/
private def flat : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

theorem mfderiv_overTile (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q) (ε : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (overTile M ε f) (q.1, t, q.2) v =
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
theorem det_overTile (L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ)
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

/-- **The orientations.**  Between its ends the box over a square is oriented as the strata of
ribbon graphs are exactly where the square is oriented as a tile. -/
theorem preservesAt_overTile_iff (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q) (ε : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) couponOrientation).PreservesAt
        (-M.cylinderCobordism.orientation.toOrientation) (overTile M ε f) (q.1, t, q.2) ↔
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
        (bif ε then -M.orientation.toOrientation else M.orientation.toOrientation) f q := by
  have hdet := det_overTile _ _ _ (mfderiv_overTile hf ε ht)
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h2' : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h3' : finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 3 := by simp
  have hc : couponOrientation = (((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1)).reindex
      (finCongr finrank_space.symm)).orientation :=
    congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => by simp)
  have hσ : M.cylinderCobordism.orientation.sign (overTile M ε f (q.1, t, q.2)) =
      M.orientation.sign (f q) := by
    refine OrientedCylinder.sign_of_lt _ ?_
    change ((projIcc (0 : ℝ) 1 zero_le_one (turned ε t) : Icc (0 : ℝ) 1) : ℝ) < 1
    rw [projIcc_of_mem _ (turned_mem ⟨ht.1.le, ht.2.le⟩)]
    cases ε
    · exact sub_lt_self _ ht.1
    · exact ht.2
  rcases Int.units_eq_one_or (M.orientation.sign (f q)) with h | h
  · have ho : M.orientation.toOrientation.toFun (f q) =
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr h2'.symm)).orientation :=
      if_pos h
    refine (Manifold.Orientation.preservesAt_neg_iff_basis_det_neg finrank_space h3'
      ((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1))
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis hc (if_pos (hσ.trans h))).trans
      ((iff_of_eq (congrArg (· < 0) hdet)).trans ?_)
    cases ε
    · refine Iff.trans ?_ (Manifold.Orientation.preservesAt_iff_basis_det_pos h2 h2'
        (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ho).symm
      exact (by simp [speed] : ∀ d : ℝ, speed false * d < 0 ↔ 0 < d) _
    · refine Iff.trans ?_ (Manifold.Orientation.preservesAt_neg_iff_basis_det_neg h2 h2'
        (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ho).symm
      exact (by simp [speed] : ∀ d : ℝ, speed true * d < 0 ↔ d < 0) _
  · have h' : M.orientation.sign (f q) ≠ 1 := by simp [h]
    have ho : (-M.orientation.toOrientation).toFun (f q) =
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr h2'.symm)).orientation :=
      (congrArg Neg.neg (if_neg h')).trans (@neg_neg (Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) _ _)
    refine (Manifold.Orientation.preservesAt_iff_basis_det_pos finrank_space h3'
      ((Basis.ofEquivFun spaceCoord).reindex (Equiv.swap 0 1))
      (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis hc
      ((congrArg Neg.neg (if_neg (hσ ▸ h'))).trans (@neg_neg (Orientation ℝ (EuclideanSpace ℝ
        (Fin (2 + 1))) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1)))))) _ _))).trans
      ((iff_of_eq (congrArg (0 < ·) hdet)).trans ?_)
    cases ε
    · rw [← Manifold.Orientation.neg_neg M.orientation.toOrientation]
      refine Iff.trans ?_ (Manifold.Orientation.preservesAt_neg_iff_basis_det_neg h2 h2'
        (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ho).symm
      exact (by simp [speed] : ∀ d : ℝ, 0 < speed false * d ↔ d < 0) _
    · refine Iff.trans ?_ (Manifold.Orientation.preservesAt_iff_basis_det_pos h2 h2'
        (Basis.finTwoProd ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis rfl ho).symm
      exact (by simp [speed] : ∀ d : ℝ, 0 < speed true * d ↔ 0 < d) _

theorem mem_within_univ {p : ℝ × ℝ × ℝ} : p ∈ within univ ↔ p.2.1 ∈ Icc (0 : ℝ) 1 :=
  ⟨fun h => ⟨h.1 trivial, h.2 trivial⟩, fun h => ⟨fun _ => h.1, fun _ => h.2⟩⟩

theorem turned_level (ε e : Bool) : turned ε (level e) = level (e == ε) := by
  cases ε <;> cases e <;> simp [turned, level]

theorem overTile_mem_boundary_iff (ε : Bool) {p : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Icc (0 : ℝ) 1) :
    overTile M ε f p ∈ (𝓡∂ (2 + 1)).boundary M.cylinderCobordism.W ↔
      ∃ e ∈ univ, p.2.1 = level e := by
  have h : ∀ t m, overTile M ε f p = M.slice t m ↔ turned ε p.2.1 = t ∧ f (p.1, p.2.2) = m :=
    fun t m => by
      constructor
      · intro h
        have h := congrArg (fun w : OrientedCylinder.Space 2 M.M => toProd w) h
        have h₁ : projIcc 0 1 zero_le_one (turned ε p.2.1) = t := congrArg Prod.fst h
        rw [projIcc_of_mem _ (turned_mem hp)] at h₁
        exact ⟨congrArg Subtype.val h₁, congrArg Prod.snd h⟩
      · rintro ⟨h, rfl⟩
        exact congrArg (fun t => M.slice t _) ((projIcc_of_mem _ (turned_mem hp)).trans
          (Subtype.ext h))
  have h' : ∀ e, turned ε p.2.1 = level e ↔ p.2.1 = level (e == ε) := fun e => by
    rw [← turned_level, ← (Function.LeftInverse.injective (turned_turned ε)).eq_iff, turned_turned]
  rw [← M.cylinderCobordism.range_union]
  constructor
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · exact ⟨_, trivial, (h' false).1 ((h _ _).1 hm.symm).1⟩
    · exact ⟨_, trivial, (h' true).1 ((h _ _).1 hm.symm).1⟩
  · rintro ⟨e, -, he⟩
    have he' : turned ε p.2.1 = level (e == ε) := he ▸ turned_level ε e
    cases hb : e == ε
    · exact .inl ⟨_, ((h ⊥ _).2 ⟨by rw [he', hb]; rfl, rfl⟩).symm⟩
    · exact .inr ⟨_, ((h ⊤ _).2 ⟨by rw [he', hb]; rfl, rfl⟩).symm⟩

theorem isThick_overTile {ε : Bool} (hf : IsTile M.toPointedClosedManifold ε f) :
    IsThick M.cylinderCobordism.toCobordism univ (overTile M ε f) := by
  obtain ⟨U, hU, hbU, hs, hi, ho⟩ := hf
  let D := Manifold.ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M.M) ∞
  have hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (overTile M ε f)
      (flat ⁻¹' U ∩ within univ) := by
    refine D.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk
      (contMDiffOn_projIcc.comp (t := Icc (0 : ℝ) 1) ?_ fun p hp =>
        turned_mem (mem_within_univ.1 hp.2)) (hs.comp flat.contDiff.contMDiff.contMDiffOn
          fun p hp => hp.1))
    refine ContDiff.contMDiff (n := ∞) ?_ |>.contMDiffOn
    cases ε <;> simp only [turned, cond_false, cond_true] <;> fun_prop
  refine ⟨flat ⁻¹' U, hU.preimage flat.continuous, fun p hp => hbU ⟨hp.1, hp.2.2⟩, hF, ?_,
    fun p hp => ⟨?_, overTile_mem_boundary_iff ε (mem_within_univ.1 hp.2), fun hpi => ?_⟩⟩
  · rintro p ⟨hp, hp₁⟩ p' ⟨hp', hp₁'⟩ h
    have h := congrArg (fun w : OrientedCylinder.Space 2 M.M => toProd w) h
    have h₁ : projIcc 0 1 zero_le_one (turned ε p.2.1) =
        projIcc 0 1 zero_le_one (turned ε p'.2.1) := congrArg Prod.fst h
    rw [projIcc_of_mem _ (turned_mem (mem_within_univ.1 hp₁)),
      projIcc_of_mem _ (turned_mem (mem_within_univ.1 hp₁'))] at h₁
    have h₁ := (Function.LeftInverse.injective (turned_turned ε)) (congrArg Subtype.val h₁)
    have h₂ : flat p = flat p' := hi hp hp' (congrArg Prod.snd h)
    have h₃ : (flat p).1 = (flat p').1 := congrArg Prod.fst h₂
    have h₄ : (flat p).2 = (flat p').2 := congrArg Prod.snd h₂
    exact Prod.ext h₃ (Prod.ext h₁ h₄)
  · have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (overTile M ε f)
        (within univ) p := ((hF p hp).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
        ((hU.preimage flat.continuous).mem_nhds hp.1)) self_mem_nhdsWithin)
    have hu := uniqueMDiffOn_within univ p hp.2
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (flat p) :=
      (hs.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)
    have h₀ : MDifferentiableAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) D.symm (overTile M ε f p) :=
      D.symm.contMDiff.mdifferentiableAt (by simp)
    let g₁ : M.cylinderCobordism.W → ℝ := fun w => (D.symm w).1
    let g₂ : M.cylinderCobordism.W → M.M := fun w => (D.symm w).2
    have h₁ : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ) g₁ (overTile M ε f p) :=
      (contMDiff_subtypeVal_Icc (n := ∞).mdifferentiableAt (by simp)).comp (overTile M ε f p)
        (mdifferentiableAt_fst.comp _ h₀)
    have h₂ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) g₂ (overTile M ε f p) :=
      mdifferentiableAt_snd.comp _ h₀
    have c : ∀ p, D.symm (overTile M ε f p) =
        (projIcc 0 1 zero_le_one (turned ε p.2.1), f (flat p)) := fun p => D.symm_apply_apply _
    have c₁ : ∀ p ∈ within univ, (g₁ ∘ overTile M ε f) p = turned ε p.2.1 := fun p hp => by
      simp only [g₁, Function.comp_apply, c,
        projIcc_of_mem _ (turned_mem (ε := ε) (mem_within_univ.1 hp))]
    have c₂ : g₂ ∘ overTile M ε f = f ∘ flat := funext fun p => congrArg Prod.snd (c p)
    have e₁ := mfderiv_comp_mfderivWithin p h₁ hd hu
    have e₂ := mfderiv_comp_mfderivWithin p h₂ hd hu
    rw [mfderivWithin_congr c₁ (c₁ p hp.2),
      (hasFDerivAt_turned ε p).hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin hu] at e₁
    rw [c₂, (hfd.hasMFDerivAt.comp p flat.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt.mfderivWithin
      hu] at e₂
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have a₁ : speed ε * v.2.1 = 0 := (DFunLike.congr_fun e₁ v).trans
      ((congrArg (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ) g₁ _) hv).trans (map_zero _))
    have a₂ : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (flat p) (flat v) = 0 := (DFunLike.congr_fun e₂ v).trans
      ((congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) g₂ _) hv).trans (map_zero _))
    obtain ⟨A, hA, -⟩ := ho _ hp.1
    have a₃ : flat v = 0 := A.injective (((hA _).trans a₂).trans (map_zero A).symm)
    have a₄ : (flat v).1 = 0 := congrArg Prod.fst a₃
    have a₅ : (flat v).2 = 0 := congrArg Prod.snd a₃
    exact Prod.ext a₄ (Prod.ext ((mul_eq_zero.1 a₁).resolve_left (by cases ε <;> simp [speed])) a₅)
  · have h : ∀ e, p.2.1 ≠ level e := fun e he => by
      rw [← ModelWithCorners.compl_boundary] at hpi
      exact hpi ((overTile_mem_boundary_iff ε (mem_within_univ.1 hp.2)).2 ⟨e, trivial, he⟩)
    have ht := mem_within_univ.1 hp.2
    have hd := (hs.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)
    exact (preservesAt_overTile_iff hd ε (t := p.2.1)
      ⟨ht.1.lt_of_ne (h false).symm, ht.2.lt_of_ne (h true)⟩).2 (ho _ hp.1)

/-- **Tiles and boxes.**  A square with the sign `ε` is a tile exactly if the box over it is
embedded in the cylinder. -/
theorem isThick_overTile_iff {ε : Bool} :
    IsThick M.cylinderCobordism.toCobordism univ (overTile M ε f) ↔
      IsTile M.toPointedClosedManifold ε f := by
  refine ⟨fun h => ?_, isThick_overTile⟩
  obtain ⟨U, hU, hbU, hs, hi, H⟩ := h
  let j : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, 1 / 2, q.2)
  have hj : ContDiff ℝ ∞ j := by fun_prop
  have hw : ∀ q, j q ∈ within univ := fun q => mem_within_univ.2 ⟨by norm_num [j], by norm_num [j]⟩
  have hm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (j ⁻¹' U) := by
    have h₁ : ContMDiff (𝓡∂ (2 + 1)) (𝓡 2) ∞ fun w : OrientedCylinder.Space 2 M.M =>
        ((Manifold.ProdOverHalfSpace.diffeomorph 2 (Icc (0 : ℝ) 1 × M.M) ∞).symm w).2 :=
      contMDiff_snd.comp (Manifold.ProdOverHalfSpace.diffeomorph 2 _ ∞).symm.contMDiff
    exact h₁.comp_contMDiffOn (hs.comp hj.contMDiff.contMDiffOn fun q hq => ⟨hq, hw q⟩)
  refine ⟨_, hU.preimage hj.continuous, fun q hq => hbU ⟨hq.1, by norm_num [j], hq.2⟩, hm,
    fun q hq q' hq' h => ?_, fun q hq => ?_⟩
  · have := hi ⟨hq, hw q⟩ ⟨hq', hw q'⟩ (congrArg (M.slice _) h)
    simpa [j, Prod.ext_iff] using this
  · refine (preservesAt_overTile_iff ((hm.contMDiffAt ((hU.preimage hj.continuous).mem_nhds
      hq)).mdifferentiableAt (by simp)) ε (t := 1 / 2) ⟨by norm_num, by norm_num⟩).1
        ((H _ ⟨hq, hw q⟩).2.2 ?_)
    rw [← ModelWithCorners.compl_boundary]
    intro h
    obtain ⟨e, -, he⟩ := (H _ ⟨hq, hw q⟩).2.1.1 h
    cases e <;> norm_num [level, j] at he

end FurtherTheorems.GraphHQFT

end
