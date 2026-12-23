import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FurtherNotions.FredholmK.ToKaroubi
import Canon.Lemmas.FurtherNotions.FredholmK.TwistedOp

/-!
# The index of a Fredholm family

At every point the operator of an odd Fredholm family has an index, the difference of the dimensions
of the even and of the odd part of its kernel.  If an element of the extended group fixes the point
and acts linearly and evenly, each of its eigenspaces has such an index.  They give homomorphisms on
the group of families.

## Main definitions

* `FurtherNotions.TwistedFredholm.kernelAt`: the parts of the kernel.
* `FurtherNotions.FredholmK.eigenIndex`: the index on the eigenvectors of an element.
* `FurtherNotions.FredholmK.indexAt`: the index at a point.
-/

noncomputable section

open KTheory Module
open ContinuousLinearMap (IsFredholm)
open Module.End (eigenspace mem_eigenspace_iff)
open scoped InnerProductSpace unitInterval

namespace FurtherNotions

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V W : Submodule ℂ H) [CompleteSpace V] [CompleteSpace W] (A : H →L[ℂ] H)

/-- The part of an operator from one closed subspace to another. -/
def corner : V →L[ℂ] W := W.orthogonalProjectionOnto.comp (A.comp V.subtypeL)

variable {V W A}

omit [CompleteSpace H] [CompleteSpace V] in
lemma coe_corner (h : ∀ v ∈ V, A v ∈ W) (v : V) : (corner V W A v : H) = A v :=
  Submodule.starProjection_eq_self_iff.2 (h v v.2)

omit [CompleteSpace H] in
/-- An estimate of the norm for an operator whose square is `1` up to a compact operator. -/
lemma norm_le_of_isCompactOperator_sub (A : H →L[ℂ] H) (v : H) :
    ‖v‖ ≤ (‖A‖ + 1) * (‖A v‖ + ‖(A * A - 1) v‖) := by
  have h : v = A (A v) - (A * A - 1) v := by simp
  calc ‖v‖ = ‖A (A v) - (A * A - 1) v‖ := by rw [← h]
    _ ≤ ‖A‖ * ‖A v‖ + ‖(A * A - 1) v‖ := (norm_sub_le _ _).trans
        (add_le_add_left (A.le_opNorm _) _)
    _ ≤ _ := by nlinarith [norm_nonneg A, norm_nonneg (A v), norm_nonneg ((A * A - 1) v)]

omit [CompleteSpace H] in
/-- The part of such an operator has a kernel of finite dimension and closed range. -/
lemma semiFredholm_corner (h : ∀ v ∈ V, A v ∈ W) (hk : IsCompactOperator (A * A - 1 : H →L[ℂ] H)) :
    FiniteDimensional ℂ (corner V W A).ker ∧ IsClosed ((corner V W A).range : Set W) :=
  FloerAnalysis.semiFredholm_of_norm_le _ ((A * A - 1 : H →L[ℂ] H).comp V.subtypeL)
    (hk.comp_clm _) fun v => by
      have h' := norm_le_of_isCompactOperator_sub A v
      rwa [← coe_corner h] at h'

/-- If a self-adjoint operator exchanges two subspaces, its kernel on the second is a complement of
the range of the first. -/
lemma isCompl_range_corner (h : ∀ v ∈ V, A v ∈ W) (h' : ∀ w ∈ W, A w ∈ V) (hA : IsSelfAdjoint A)
    (hk : IsCompactOperator (A * A - 1 : H →L[ℂ] H)) :
    IsCompl (corner V W A).range (A.ker.comap W.subtype) := by
  have hi (v w : H) : ⟪A v, w⟫_ℂ = ⟪v, A w⟫_ℂ := hA.isSymmetric v w
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨v, rfl⟩ hv
    have h₀ : A (A v) = 0 := by
      rw [← coe_corner h]
      exact hv
    refine Subtype.ext ((coe_corner h v).trans ?_)
    exact inner_self_eq_zero.1 (by rw [hi, h₀, inner_zero_right])
  · have hc := (semiFredholm_corner h hk).2
    have : CompleteSpace (corner V W A).range := hc.completeSpace_coe
    refine codisjoint_iff_le_sup.2 ((Submodule.sup_orthogonal_of_hasOrthogonalProjection).ge.trans
      (sup_le_sup_left (fun w hw => ?_) _))
    have h₁ := (Submodule.mem_orthogonal _ _).1 hw _ ⟨⟨A w, h' w w.2⟩, rfl⟩
    exact inner_self_eq_zero.1 ((hi _ _).symm.trans
      ((congrArg (inner ℂ · (w : H)) (coe_corner h _).symm).trans h₁))

/-- If a self-adjoint operator exchanges two subspaces, its part from the first to the second is a
Fredholm operator whose index is the difference of the dimensions of the kernels. -/
lemma isFredholm_corner (h : ∀ v ∈ V, A v ∈ W) (h' : ∀ w ∈ W, A w ∈ V) (hA : IsSelfAdjoint A)
    (hk : IsCompactOperator (A * A - 1 : H →L[ℂ] H)) : IsFredholm (corner V W A) ∧
      (corner V W A).toLinearMap.index =
        finrank ℂ ↥(V ⊓ A.ker) - finrank ℂ ↥(W ⊓ A.ker) := by
  obtain ⟨h₁, h₂⟩ := semiFredholm_corner h hk
  have e := Submodule.quotientEquivOfIsCompl _ _ (isCompl_range_corner h h' hA hk)
  have h₀ : FiniteDimensional ℂ A.ker :=
    (FloerAnalysis.semiFredholm_of_norm_le A _ hk (norm_le_of_isCompactOperator_sub A)).1
  have h₃ : FiniteDimensional ℂ (A.ker.comap W.subtype) :=
    .of_injective (LinearMap.restrict (q := A.ker) W.subtype fun _ h => h)
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (A.ker.subtype) h))
  have h₄ := e.symm.finiteDimensional
  refine ⟨FloerAnalysis.isFredholm_of_semiFredholm h₁ h₂ h₄, ?_⟩
  have h₅ : (corner V W A).ker = A.ker.comap V.subtype :=
    Submodule.ext fun v => Subtype.ext_iff.trans (Eq.congr_left (coe_corner h v))
  rw [LinearMap.index_eq_finrank_sub, e.finrank_eq, h₅, ← Submodule.finrank_map_subtype_eq,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, Submodule.map_comap_subtype]

/-- The difference of the dimensions of the kernels is constant along a path. -/
theorem finrank_sub_eq_of_path {F : I → H →L[ℂ] H} (hF : Continuous F)
    (h : ∀ t, ∀ v ∈ V, F t v ∈ W) (h' : ∀ t, ∀ w ∈ W, F t w ∈ V) (hs : ∀ t, IsSelfAdjoint (F t))
    (hk : ∀ t, IsCompactOperator (F t * F t - 1 : H →L[ℂ] H)) :
    (finrank ℂ ↥(V ⊓ (F 0).ker) : ℤ) - finrank ℂ ↥(W ⊓ (F 0).ker) =
      finrank ℂ ↥(V ⊓ (F 1).ker) - finrank ℂ ↥(W ⊓ (F 1).ker) := by
  rw [← (isFredholm_corner (h 0) (h' 0) (hs 0) (hk 0)).2,
    ← (isFredholm_corner (h 1) (h' 1) (hs 1) (hk 1)).2]
  exact (FloerAnalysis.isFredholm_index_eq_of_preconnected (u := fun t => corner V W (F t))
    (continuous_const.clm_comp (hF.clm_comp continuous_const))
    (fun t => semiFredholm_corner (h t) (hk t))
    (isFredholm_corner (h 1) (h' 1) (hs 1) (hk 1)).1 0).2

end Operator

variable {τ : EquivariantTwist}

/-- The vectors of the fibre over `x` on which an element of the extended group that acts linearly
acts as the number `z`. -/
def TwistedHilbertBundle.eigenvectors (H : TwistedHilbertBundle τ) (x : τ.space)
    {e : τ.extension.carrier} (he : τ.antilinearSign (τ.extension.ext.rightHom e) = 1) (z : ℂ) :
    Submodule ℂ H.fiber where
  carrier := {v | H.op e x v = z • v}
  add_mem' {v w} hv hw := by
    rw [Set.mem_ofPred_eq] at hv hw ⊢
    rw [map_add, hv, hw, smul_add]
  zero_mem' := by simp
  smul_mem' a v hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    have h : cjNum (τ.antiFlag e) a = a :=
      (τ.signConj_apply e a).symm.trans (by simp [he, signConj])
    rw [H.op_smul, h, hv, smul_comm]

namespace TwistedFredholm

/-- The vectors of the kernel at a point on which the gradation is `s`. -/
abbrev kernelAt (P : TwistedFredholm τ) (x : τ.space) (s : ℂ) : Submodule ℂ P.bundle.fiber :=
  eigenspace (P.bundle.grading x).toLinearMap s ⊓ (P.operator.toFun x).ker

/-- The kernel at a point by its equations. -/
lemma mem_kernelAt {P : TwistedFredholm τ} {x : τ.space} {s : ℂ} {v : P.bundle.fiber} :
    v ∈ P.kernelAt x s ↔ P.bundle.grading x v = s • v ∧ P.operator.toFun x v = 0 :=
  and_congr mem_eigenspace_iff Iff.rfl

/-- The kernel at a point has finite dimension. -/
instance (P : TwistedFredholm τ) (x : τ.space) : FiniteDimensional ℂ (P.operator.toFun x).ker :=
  (FloerAnalysis.semiFredholm_of_norm_le _ _ (P.operator.isCompactOperator x)
    (norm_le_of_isCompactOperator_sub _)).1

instance (P : TwistedFredholm τ) (x : τ.space) (s : ℂ) : FiniteDimensional ℂ (P.kernelAt x s) :=
  Submodule.finiteDimensional_inf_right _ _

variable {x : τ.space} {e : τ.extension.carrier}
  (he : τ.antilinearSign (τ.extension.ext.rightHom e) = 1)
  (hc : τ.paritySign (τ.extension.ext.rightHom e) = 1)
  (hx : τ.act (τ.extension.ext.rightHom e) x = x) (z : ℂ)

/-- The eigenvectors in a part of the kernel by their equations. -/
lemma mem_kernelAt_inf {P : TwistedFredholm τ} {s : ℂ} {v : P.bundle.fiber} :
    v ∈ P.kernelAt x s ⊓ P.bundle.eigenvectors x he z ↔
      (P.bundle.grading x v = s • v ∧ P.operator.toFun x v = 0) ∧ P.bundle.op e x v = z • v :=
  and_congr mem_kernelAt Iff.rfl

include hx in
/-- The eigenvectors in the kernel of a direct sum are the sum of those of the summands. -/
lemma IsDirectSum.finrank_eigenvectors {P Q R : TwistedFredholm τ} (h : P.IsDirectSum Q R) (s : ℂ) :
    finrank ℂ ↥(P.kernelAt x s ⊓ P.bundle.eigenvectors x he z) =
      finrank ℂ ↥(Q.kernelAt x s ⊓ Q.bundle.eigenvectors x he z) +
        finrank ℂ ↥(R.kernelAt x s ⊓ R.bundle.eigenvectors x he z) := by
  obtain ⟨S, h₁, h₂⟩ := h.exists_splitting
  have p₁ v := S.fst_op e x v
  have p₂ v := S.snd_op e x v
  rw [hx] at p₁ p₂
  have m₁ (v) (hv : v ∈ P.kernelAt x s ⊓ P.bundle.eigenvectors x he z) :
      S.fst x v ∈ Q.kernelAt x s ⊓ Q.bundle.eigenvectors x he z := by
    rw [mem_kernelAt_inf] at hv ⊢
    rw [← S.fst_grading, ← h₁, ← p₁, hv.1.1, hv.1.2, hv.2, map_smul, map_smul, map_zero]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  have m₂ (v) (hv : v ∈ P.kernelAt x s ⊓ P.bundle.eigenvectors x he z) :
      S.snd x v ∈ R.kernelAt x s ⊓ R.bundle.eigenvectors x he z := by
    rw [mem_kernelAt_inf] at hv ⊢
    rw [← S.snd_grading, ← h₂, ← p₂, hv.1.1, hv.1.2, hv.2, map_smul, map_smul, map_zero]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  rw [← finrank_prod]
  refine (LinearEquiv.ofBijective (((S.fst x).toLinearMap.restrict m₁).prod
    ((S.snd x).toLinearMap.restrict m₂)) ⟨fun v w h => ?_, fun ⟨⟨a, ha⟩, b, hb⟩ => ?_⟩).finrank_eq
  · exact Subtype.ext (S.eq_of_proj (congrArg (fun u => (u.1 : Q.bundle.fiber)) h)
      (congrArg (fun u => (u.2 : R.bundle.fiber)) h))
  · obtain ⟨v, rfl, rfl⟩ := S.surjective x a b
    rw [mem_kernelAt_inf] at ha hb
    exact ⟨⟨v, (mem_kernelAt_inf he z).2 ⟨⟨S.eq_of_proj (by rw [S.fst_grading, ha.1.1, map_smul])
      (by rw [S.snd_grading, hb.1.1, map_smul]), S.eq_of_proj (by rw [h₁, ha.1.2, map_zero])
        (by rw [h₂, hb.1.2, map_zero])⟩, S.eq_of_proj (by rw [p₁, ha.2, map_smul])
          (by rw [p₂, hb.2, map_smul])⟩⟩, rfl⟩

include hc hx in
/-- The index on the eigenvectors is constant along homotopies. -/
lemma Homotopic.index_eq {P Q : TwistedFredholm τ} (h : P.Homotopic Q) :
    (finrank ℂ ↥(P.kernelAt x 1 ⊓ P.bundle.eigenvectors x he z) : ℤ) -
        finrank ℂ ↥(P.kernelAt x (-1) ⊓ P.bundle.eigenvectors x he z) =
      finrank ℂ ↥(Q.kernelAt x 1 ⊓ Q.bundle.eigenvectors x he z) -
        finrank ℂ ↥(Q.kernelAt x (-1) ⊓ Q.bundle.eigenvectors x he z) := by
  obtain ⟨H, F, hF, rfl, rfl⟩ := h
  let V (s : ℂ) : Submodule ℂ H.fiber :=
    eigenspace (H.grading x).toLinearMap s ⊓ H.eigenvectors x he z
  have hV (s : ℂ) (v : H.fiber) : v ∈ V s ↔ H.grading x v = s • v ∧ H.op e x v = z • v :=
    and_congr mem_eigenspace_iff Iff.rfl
  have (s : ℂ) : CompleteSpace (V s) := by
    have h : (V s : Set H.fiber) = {v | H.grading x v = s • v} ∩ {v | H.op e x v = z • v} :=
      Set.ext (hV s)
    exact (h ▸ (isClosed_eq (H.grading x).continuous (continuous_const_smul s)).inter
      (isClosed_eq (H.op e x).continuous (continuous_const_smul z)) :
        IsClosed (V s : Set H.fiber)).completeSpace_coe
  have hF' (t : I) (s : ℂ) (v : H.fiber) (hv : v ∈ V s) : (F t).toFun x v ∈ V (-s) := by
    have h₁ := (F t).odd x v
    have h₂ := (F t).op_toFun e x v
    rw [hV] at hv ⊢
    rw [hv.1, map_smul, eq_neg_iff_add_eq_zero] at h₁
    rw [hx, hc, hv.2, map_smul] at h₂
    exact ⟨by linear_combination (norm := module) h₁, by simpa using h₂⟩
  have h := finrank_sub_eq_of_path (V := V 1) (W := V (-1)) (F := fun t => (F t).toFun x)
    (hF.comp (by fun_prop : Continuous fun t : I => (t, x))) (fun t => hF' t 1)
    (fun t v hv => by simpa using hF' t (-1) v hv) (fun t => (F t).isSelfAdjoint x)
    fun t => (F t).isCompactOperator x
  have h' (t : I) (s : ℂ) : kernelAt ⟨H, F t⟩ x s ⊓ H.eigenvectors x he z =
    V s ⊓ ((F t).toFun x).ker := inf_right_comm _ _ _
  rwa [h', h', h', h']

end TwistedFredholm

namespace FredholmK

variable {x : τ.space} {e : τ.extension.carrier}
  (he : τ.antilinearSign (τ.extension.ext.rightHom e) = 1)
  (hc : τ.paritySign (τ.extension.ext.rightHom e) = 1)
  (hx : τ.act (τ.extension.ext.rightHom e) x = x) (z : ℂ)

/-- **The index on the eigenvectors of an element of the extended group**: the difference of the
dimensions of the eigenspaces of `z` in the even and in the odd part of the kernel. -/
def eigenIndex : FredholmK τ →+ ℤ :=
  lift (fun P => finrank ℂ ↥(P.kernelAt x 1 ⊓ P.bundle.eigenvectors x he z) -
    finrank ℂ ↥(P.kernelAt x (-1) ⊓ P.bundle.eigenvectors x he z))
    (fun _ _ h => h.index_eq he hc hx z)
    (fun P Q R h => by
      rw [h.finrank_eigenvectors he hx, h.finrank_eigenvectors he hx]
      push_cast
      ring)
    fun P h => by
      have hb (s : ℂ) : P.kernelAt x s = ⊥ := eq_bot_iff.2 fun v hv => by
        have h' := DFunLike.congr_fun (h x) v
        rw [mul_apply_eq_comp, (TwistedFredholm.mem_kernelAt.1 hv).2, map_zero] at h'
        exact h'.symm
      rw [hb, hb, sub_self]

/-- The values of the index. -/
lemma eigenIndex_mk (P : TwistedFredholm τ) : eigenIndex he hc hx z (mk P) =
    finrank ℂ ↥(P.kernelAt x 1 ⊓ P.bundle.eigenvectors x he z) -
      finrank ℂ ↥(P.kernelAt x (-1) ⊓ P.bundle.eigenvectors x he z) :=
  lift_mk _ _ _ _ P

variable (x) in
/-- **The index at a point**: the difference of the dimensions of the even and of the odd part of
the kernel. -/
def indexAt : FredholmK τ →+ ℤ :=
  eigenIndex (x := x) (e := 1) (by simp) (by simp) (by simp [τ.act_one]) 1

variable (x) in
/-- The values of the index. -/
lemma indexAt_mk (P : TwistedFredholm τ) :
    indexAt x (mk P) = finrank ℂ (P.kernelAt x 1) - finrank ℂ (P.kernelAt x (-1)) := by
  have h : P.bundle.eigenvectors x (e := 1) (by simp) 1 = ⊤ :=
    eq_top_iff.2 fun v _ => (P.bundle.op_one x v).trans (one_smul ℂ v).symm
  rw [indexAt, eigenIndex_mk, h, inf_top_eq, inf_top_eq]

end FredholmK

end FurtherNotions

end
