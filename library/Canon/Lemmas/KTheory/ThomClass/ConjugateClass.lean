/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.EquivariantTrace
import Canon.Lemmas.KTheory.ThomClass.PullBack

/-!
# Complex conjugation on equivariant `K`-groups

A conjugate-linear homomorphism of complex algebras on which a group acts takes equivariant
idempotents to equivariant idempotents with the conjugate representations, so it acts on the
equivariant `K`-groups.  For the complex numbers this takes a representation to the conjugate one,
and for the scalar functions on a space it takes an equivariant vector bundle to the conjugate one.
The conjugate of the Thom class of a module of spinors is the Thom class of the conjugate spinors.

## Main definitions

* `KTheory.conjMap`: the homomorphism of equivariant `K_0` of a conjugate-linear map.
* `KTheory.repConj`: conjugate representations.
* `KTheory.conjClass`: conjugate classes of scalar functions.
* `KTheory.SpinorModule.conj`: conjugate spinors.

## Main results

* `KTheory.conjMap_repAct`: conjugation is semilinear over the representation ring.
* `KTheory.SpinorModule.conjClass_thomClass`: the conjugate of a Thom class.
-/

noncomputable section

open Matrix

namespace KTheory

section conjugate

variable {G : Type*} [Group G] {R S : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
  {σ : G →* (R →ₐ[ℂ] R)} {σ' : G →* (S →ₐ[ℂ] S)} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The conjugate of a representation by matrices. -/
def conjRep [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) : G →* Matrix ι ι ℂ where
  toFun g := (ρ g).map (starRingEnd ℂ)
  map_one' := by rw [map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  map_mul' g h := by rw [map_mul, Matrix.map_mul]

/-- Its values. -/
@[simp]
theorem conjRep_apply [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) (g : G) :
    conjRep ρ g = (ρ g).map (starRingEnd ℂ) :=
  rfl

/-- The conjugate of a continuous representation is continuous. -/
theorem continuous_conjRep [DecidableEq ι] [TopologicalSpace G] {ρ : G →* Matrix ι ι ℂ}
    (hρ : Continuous ρ) : Continuous (conjRep ρ) :=
  hρ.matrix_map Complex.continuous_conj

variable {f : R →+* S} (hc : ∀ z : ℂ, f (algebraMap ℂ R z) = algebraMap ℂ S (starRingEnd ℂ z))
  (hf : ∀ g r, f (σ g r) = σ' g (f r))

include hc hf in
/-- The image of an intertwiner intertwines the conjugate representations. -/
theorem Intertwines.map_conj {π : G → Matrix κ κ ℂ} {ρ : G → Matrix ι ι ℂ} {u : Matrix κ ι R}
    (hu : Intertwines σ π ρ u) :
    Intertwines σ' (fun g => (π g).map (starRingEnd ℂ)) (fun g => (ρ g).map (starRingEnd ℂ))
      (u.map f) := fun g => by
  have h := congrArg (fun M : Matrix κ ι R => M.map f) (hu g)
  have hσ : (u.map (σ g)).map f = (u.map f).map (σ' g) := by
    ext i j
    simp [hf]
  have hπ : ((π g).map (algebraMap ℂ R)).map f =
      ((π g).map (starRingEnd ℂ)).map (algebraMap ℂ S) := Matrix.ext fun _ _ => hc _
  have hρ : ((ρ g).map (algebraMap ℂ R)).map f =
      ((ρ g).map (starRingEnd ℂ)).map (algebraMap ℂ S) := Matrix.ext fun _ _ => hc _
  simpa only [Matrix.map_mul, hσ, hπ, hρ] using h

include hc hf in
/-- The images of equivalent idempotents are equivalent. -/
theorem IdemEquiv.map_conj {ρ : G → Matrix ι ι ℂ} {π : G → Matrix κ κ ℂ} {e : Matrix ι ι R}
    {d : Matrix κ κ R} (h : IdemEquiv σ ρ e π d) :
    IdemEquiv σ' (fun g => (ρ g).map (starRingEnd ℂ)) (e.map f)
      (fun g => (π g).map (starRingEnd ℂ)) (d.map f) := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨u.map f, v.map f, by rw [← Matrix.map_mul, h₁], by rw [← Matrix.map_mul, h₂],
    h₃.map_conj hc hf, h₄.map_conj hc hf⟩

omit [Algebra ℂ R] [Algebra ℂ S] in
/-- The image of a block diagonal matrix. -/
theorem map_reindex_fromBlocks (f : R →+* S) {m n : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (N : Matrix (Fin n) (Fin n) R) :
    (reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 N)).map f =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (M.map f) 0 0 (N.map f)) := by
  rw [reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map,
    Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]

omit [Algebra ℂ R] [Algebra ℂ S] in
/-- The image of an idempotent matrix is idempotent. -/
theorem isIdempotentElem_map_ringHom {e : Matrix ι ι R} (he : IsIdempotentElem e) (f : R →+* S) :
    IsIdempotentElem (e.map f) := by
  rw [IsIdempotentElem, ← Matrix.map_mul, he.eq]

variable [TopologicalSpace G]

/-- The image of an equivariant idempotent, with the conjugate representation. -/
def conjIdempotent (P : EquivariantIdempotent σ) : EquivariantIdempotent σ' where
  rank := P.rank
  rep := conjRep P.rep
  continuous_rep := continuous_conjRep P.continuous_rep
  matrix := P.matrix.map f
  isIdempotentElem := isIdempotentElem_map_ringHom P.isIdempotentElem f
  equivariant := Intertwines.map_conj hc hf P.equivariant

/-- **The homomorphism of equivariant `K_0` of a conjugate-linear map.** -/
def conjMap : equivariantK0 σ →+ equivariantK0 σ' :=
  equivariantK0.lift (fun P => equivariantK0.of (conjIdempotent hc hf P))
    (fun _ _ h => equivariantK0.of_eq_of_equivalent (IdemEquiv.map_conj hc hf h))
    (fun P Q => by
      rw [← equivariantK0.of_sum]
      congr 1
      have hrep : conjRep (P.sum Q).rep = EquivariantIdempotent.sumRep (conjRep P.rep)
          (conjRep Q.rep) := MonoidHom.ext fun g => map_reindex_fromBlocks _ _ _
      have hmat : (P.sum Q).matrix.map f = reindex finSumFinEquiv finSumFinEquiv
          (fromBlocks (P.matrix.map f) 0 0 (Q.matrix.map f)) :=
        map_reindex_fromBlocks _ _ _
      simp only [conjIdempotent, hrep, hmat]
      rfl)

/-- The value of the homomorphism on the class of an idempotent. -/
@[simp]
theorem conjMap_of (P : EquivariantIdempotent σ) :
    conjMap hc hf (equivariantK0.of P) = equivariantK0.of (conjIdempotent hc hf P) :=
  equivariantK0.lift_of _ _ _ P

/-- The value of the homomorphism on the class of a matrix on a finite index type. -/
theorem conjMap_idemClass [DecidableEq ι] {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ)
    {e : Matrix ι ι R} (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) :
    conjMap hc hf (idemClass σ ρ hρ e he heq) =
      idemClass σ' (conjRep ρ) (continuous_conjRep hρ) (e.map f)
        (isIdempotentElem_map_ringHom he f) (heq.map_conj hc hf) := by
  rw [idemClass, conjMap_of]
  exact equivariantK0.of_eq_of_equivalent ((IdemEquiv.map_conj hc hf
    (idemEquiv_numbered σ hρ he heq)).symm.trans (conjIdempotent hc hf
      (numbered σ ρ hρ e he heq)).isIdempotentElem (numbered σ' _ _ _ _ _).isIdempotentElem
    (idemEquiv_numbered σ' (continuous_conjRep hρ) (isIdempotentElem_map_ringHom he f)
      (heq.map_conj hc hf)))

omit [TopologicalSpace G] in
/-- Conjugation of complex numbers commutes with the trivial action. -/
theorem starRingEnd_trivial (g : G) (z : ℂ) : starRingEnd ℂ ((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g z) =
    (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (starRingEnd ℂ z) :=
  rfl

/-- **The conjugate of a class of representations.** -/
def repConj : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  conjMap (f := starRingEnd ℂ) (fun _ => rfl) starRingEnd_trivial

/-- Its value on the class of an idempotent. -/
theorem repConj_of (P : EquivariantIdempotent (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    repConj (equivariantK0.of P) =
      equivariantK0.of (conjIdempotent (fun _ => rfl) starRingEnd_trivial P) :=
  conjMap_of _ _ P

/-- The character of the conjugate is the conjugate of the character. -/
theorem character_repConj (g : G)
    (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character g (repConj r) = starRingEnd ℂ (equivariantK0.character g r) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.character g).comp repConj)
    (ψ := (starRingEnd ℂ : ℂ →+ ℂ).comp (equivariantK0.character g)) fun P => ?_) r
  rw [AddMonoidHom.comp_apply, repConj_of, equivariantK0.character_of, AddMonoidHom.comp_apply,
    equivariantK0.character_of]
  show ((P.rep g).map (starRingEnd ℂ) * P.matrix.map (starRingEnd ℂ)).trace =
    starRingEnd ℂ (P.rep g * P.matrix).trace
  rw [← Matrix.map_mul]
  exact (AddMonoidHom.map_trace (starRingEnd ℂ) _).symm

/-- **Conjugation is semilinear** over the representation ring. -/
theorem conjMap_repAct (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (u : equivariantK0 σ) :
    conjMap hc hf (repAct r u) = repAct (repConj r) (conjMap hc hf u) := by
  revert u
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := (conjMap hc hf).comp (repAct r))
    (ψ := (repAct (repConj r)).comp (conjMap hc hf)) fun Q => ?_)
  revert r
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (conjMap hc hf).comp (repAct.flip (equivariantK0.of Q)))
    (ψ := (repAct.flip (conjMap hc hf (equivariantK0.of Q))).comp repConj) fun P => ?_)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, repAct, repConj_of, conjMap_of,
    k0Product_of, tensorClass, conjMap_idemClass]
  refine idemClass_congr _ _ _ _ _ _ ?_
  let P' := conjIdempotent (fun _ => rfl) starRingEnd_trivial P
  let Q' := conjIdempotent hc hf Q
  have hrep : ⇑(conjRep (tensorRep P.rep Q.rep)) = ⇑(tensorRep P'.rep Q'.rep) :=
    funext fun g => Matrix.ext fun p q => map_mul (starRingEnd ℂ) (P.rep g p.1 q.1) _
  have hmat : (tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) P.matrix Q.matrix).map f =
      tensorMatrix (Algebra.ofId ℂ S) (AlgHom.id ℂ S) P'.matrix Q'.matrix := by
    ext p q
    simp [P', Q', conjIdempotent, Algebra.ofId_apply, hc]
  rw [hrep, hmat]
  exact IdemEquiv.refl (isIdempotentElem_tensorMatrix (isCommutingPair_numbers σ')
    P'.isIdempotentElem Q'.isIdempotentElem) (Intertwines.tensor (isCommutingPair_numbers σ')
      P'.equivariant Q'.equivariant)

/-- **Conjugation commutes with changes of the group and of the algebra.** -/
theorem conjMap_restrictMap {K : Type*} [Group K] [TopologicalSpace K] {T : Type*} [Semiring T]
    [Algebra ℂ T] {σT : K →* (T →ₐ[ℂ] T)} {T' : Type*} [Semiring T'] [Algebra ℂ T']
    {σT' : K →* (T' →ₐ[ℂ] T')} {φ : K →* G} (hφ : Continuous φ) {p : R →ₐ[ℂ] T}
    (hp : ∀ k r, p (σ (φ k) r) = σT k (p r)) {p' : S →ₐ[ℂ] T'}
    (hp' : ∀ k r, p' (σ' (φ k) r) = σT' k (p' r)) {d : T →+* T'}
    (hd : ∀ z : ℂ, d (algebraMap ℂ T z) = algebraMap ℂ T' (starRingEnd ℂ z))
    (hdσ : ∀ k t, d (σT k t) = σT' k (d t)) (h : ∀ r, d (p r) = p' (f r)) (u : equivariantK0 σ) :
    conjMap hd hdσ (restrictMap hp hφ u) = restrictMap hp' hφ (conjMap hc hf u) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (conjMap hd hdσ).comp (restrictMap hp hφ))
    (ψ := (restrictMap hp' hφ).comp (conjMap hc hf)) fun P => ?_) u
  rw [AddMonoidHom.comp_apply, restrictMap_of, conjMap_of, AddMonoidHom.comp_apply, conjMap_of,
    restrictMap_of]
  have hmat : (P.matrix.map p).map d = (P.matrix.map f).map p' := Matrix.ext fun i j => h _
  refine congrArg equivariantK0.of ?_
  simp only [conjIdempotent, mapIdempotent, hmat]
  rfl

end conjugate

section scalar

open CompactOperatorBundle

variable {G V : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V]

/-- The conjugate of a scalar function that vanishes at infinity. -/
def conjSection (s : (trivialTwisting G V ℂ).sectionAlgebra) :
    (trivialTwisting G V ℂ).sectionAlgebra :=
  ⟨fun r => star (s.1 r), s.2.1.star, fun r => (isCompactOperator_id (E := ℂ)).comp_clm _,
    fun r u => by
      show star (s.1 _) = star (u : ℂ →L[ℂ] ℂ) * star (s.1 r) * u
      rw [s.2.2.2.1, star_mul, star_mul, star_star, mul_assoc],
    fun ε hε => by
      obtain ⟨K, hK, h⟩ := s.2.2.2.2 ε hε
      exact ⟨K, hK, fun r hr => (norm_star _).trans_lt (h r hr)⟩⟩

variable (G V) in
/-- Conjugation of the scalar functions with a unit adjoined. -/
def conjUnit : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra →+*
    Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra where
  toFun a := ⟨(starRingEnd ℂ a.fst, conjSection a.snd)⟩
  map_one' := Unitization.ext (map_one _) (Subtype.ext (funext fun _ => star_zero _))
  map_mul' a b := by
    refine Unitization.ext (map_mul _ _ _) (Subtype.ext (funext fun r => ?_))
    show star (a.fst • b.snd.1 r + b.fst • a.snd.1 r + a.snd.1 r * b.snd.1 r) =
      star a.fst • star (b.snd.1 r) + star b.fst • star (a.snd.1 r) +
        star (a.snd.1 r) * star (b.snd.1 r)
    have hcomm : a.snd.1 r * b.snd.1 r = b.snd.1 r * a.snd.1 r := by
      rw [eq_scalarOf_smul_one (a.snd.1 r), smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [hcomm, star_add, star_add, star_smul, star_smul, star_mul]
  map_zero' := Unitization.ext (map_zero _) (Subtype.ext (funext fun _ => star_zero _))
  map_add' a b := Unitization.ext (map_add _ _ _) (Subtype.ext (funext fun _ => star_add _ _))

/-- The scalar part of the conjugate. -/
theorem fst_conjUnit (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    (conjUnit G V a).fst = starRingEnd ℂ a.fst :=
  rfl

/-- The function of the conjugate. -/
theorem snd_conjUnit (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    (conjUnit G V a).snd = conjSection a.snd :=
  rfl

/-- Conjugation is conjugate-linear. -/
theorem conjUnit_algebraMap (z : ℂ) :
    conjUnit G V (algebraMap ℂ (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) z) =
      algebraMap ℂ (Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) (starRingEnd ℂ z) :=
  Unitization.ext rfl (Subtype.ext (funext fun _ => star_zero _))

/-- Conjugation is equivariant. -/
theorem conjUnit_action (g : G) (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    conjUnit G V ((trivialTwisting G V ℂ).action g a) =
      (trivialTwisting G V ℂ).action g (conjUnit G V a) := by
  refine Unitization.ext ?_ ?_
  · rw [fst_conjUnit, CompactOperatorBundle.fst_action, CompactOperatorBundle.fst_action,
      fst_conjUnit]
  · rw [snd_conjUnit, snd_action, snd_action, snd_conjUnit]
    rfl

/-- **The conjugate of a class of scalar functions.** -/
def conjClass : ScalarK G V →+ ScalarK G V :=
  conjMap (σ := (trivialTwisting G V ℂ).action) (σ' := (trivialTwisting G V ℂ).action)
    (f := conjUnit G V) conjUnit_algebraMap conjUnit_action

/-- Conjugation of classes is semilinear over the representation ring. -/
theorem conjClass_repAct (r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (u : ScalarK G V) :
    conjClass (repAct r u) = repAct (repConj r) (conjClass u) :=
  conjMap_repAct _ _ r u

/-- Conjugation commutes with pull-backs. -/
theorem conjClass_scalarPull {K W : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace W]
    [MulAction K W] [ContinuousSMul K W] {ψ : K →* G} (hψ : Continuous ψ) {v : W → V}
    (hv : IsProperMap v) (hvg : ∀ k w, v (k • w) = ψ k • v w) (u : ScalarK G V) :
    conjClass (scalarPull hψ hv hvg u) = scalarPull hψ hv hvg (conjClass u) := by
  have h (a) : conjUnit K W (sectionUnitMap (scalarsComp (G := G) (K := K) hv) a) =
      sectionUnitMap (scalarsComp (G := G) (K := K) hv) (conjUnit G V a) := by
    refine Unitization.ext ?_ ?_
    · rw [fst_conjUnit, fst_sectionUnitMap, fst_sectionUnitMap, fst_conjUnit]
    · rw [snd_conjUnit, snd_sectionUnitMap, snd_sectionUnitMap, snd_conjUnit]
      rfl
  have hs := sectionUnitMap_action_along _ (scalarsComp_translate hv hvg)
  exact conjMap_restrictMap (f := conjUnit G V) (d := conjUnit K W) conjUnit_algebraMap
    conjUnit_action hψ hs hs conjUnit_algebraMap conjUnit_action h u

/-- The augmentation of the conjugate is the conjugate of the augmentation. -/
theorem augmentation_conjClass (u : ScalarK G V) :
    (trivialTwisting G V ℂ).augmentation (conjClass u) =
      repConj ((trivialTwisting G V ℂ).augmentation u) := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (trivialTwisting G V ℂ).augmentation.comp conjClass)
    (ψ := repConj.comp (trivialTwisting G V ℂ).augmentation) fun P => ?_) u
  rw [AddMonoidHom.comp_apply, conjClass, conjMap_of, AddMonoidHom.comp_apply, augmentation,
    equivariantK0.map, equivariantK0.lift_of, equivariantK0.lift_of, repConj_of]
  rfl

/-- The conjugate of a class with compact supports has compact supports. -/
theorem conjClass_mem_twistedK [IsTopologicalGroup G] [CompactSpace G] {u : ScalarK G V}
    (hu : u ∈ (trivialTwisting G V ℂ).twistedK) :
    conjClass u ∈ (trivialTwisting G V ℂ).twistedK := by
  show (trivialTwisting G V ℂ).augmentation (conjClass u) = 0
  rw [augmentation_conjClass, show (trivialTwisting G V ℂ).augmentation u = 0 from hu, map_zero]

end scalar

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- **The conjugate spinors.** -/
def conj : SpinorModule G V q :=
  { S with
    rep := conjRep S.rep
    continuous_rep := continuous_conjRep S.continuous_rep
    rep_mem_unitary := fun g => Matrix.mem_unitaryGroup_iff.2 <| by
      have h := congrArg (fun M => M.map (starRingEnd ℂ))
        (Matrix.mem_unitaryGroup_iff.1 (S.rep_mem_unitary g))
      exact Matrix.map_mul.symm.trans (h.trans (Matrix.map_one _ (map_zero _) (map_one _)))
    rep_even := fun g i j h => by
      rw [conjRep_apply, map_apply, S.rep_even g i j h, map_zero]
    clifford :=
      { toFun := fun v => (S.clifford v).map (starRingEnd ℂ)
        map_add' := fun v w => by rw [map_add, Matrix.map_add _ (map_add _)]
        map_smul' := fun r v => by
          ext i j
          simp }
    continuous_clifford := S.continuous_clifford.matrix_map Complex.continuous_conj
    clifford_odd := fun v i j h => by
      show starRingEnd ℂ (S.clifford v i j) = 0
      rw [S.clifford_odd v i j h, map_zero]
    clifford_conjTranspose := fun v =>
      congrArg (fun M => M.map (starRingEnd ℂ)) (S.clifford_conjTranspose v)
    clifford_mul_self := fun v => by
      have h := congrArg (fun M => M.map (starRingEnd ℂ)) (S.clifford_mul_self v)
      refine (Matrix.map_mul.symm.trans h).trans ?_
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rep_clifford := fun g v => by
      have h := congrArg (fun M => M.map (starRingEnd ℂ)) (S.rep_clifford g v)
      exact Matrix.map_mul.symm.trans (h.trans Matrix.map_mul) }

/-- The projection on the odd spinors is real. -/
theorem oddProj_map_conj : S.oddProj.map (starRingEnd ℂ) = S.oddProj := by
  ext i j
  by_cases hij : i = j <;> cases h : S.even j <;> simp [oddProj, hij, h]

/-- The graph projection of the conjugate spinors is the conjugate. -/
theorem graphProj_conj (v : V) : S.conj.graphProj v = (S.graphProj v).map (starRingEnd ℂ) := by
  have he : S.evenProj.map (starRingEnd ℂ) = S.evenProj := by
    ext i j
    by_cases hij : i = j <;> cases h : S.even j <;> simp [evenProj, hij, h]
  show ((1 + q v : ℝ) : ℂ)⁻¹ • (S.evenProj + (S.clifford v).map (starRingEnd ℂ) +
    (q v : ℂ) • S.oddProj) = _
  conv_lhs => rw [← he, ← S.oddProj_map_conj]
  ext i j
  simp [graphProj, mul_add]

variable [ContinuousSMul G V]

omit [AddCommGroup V] [Module ℝ V] in
/-- The values of the conjugate function are conjugate. -/
theorem evalAt_conjUnit (r : (trivialProjectiveRep G ℂ).Frames V)
    (a : Unitization ℂ (trivialTwisting G V ℂ).sectionAlgebra) :
    evalAt r (conjUnit G V a) = star (evalAt r a) := by
  rw [evalAt, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
    NonUnitalAlgHom.toAlgHom_apply]
  exact (congrArg (· + star (a.snd.1 r)) (algebraMap_star_comm (A := ℂ →L[ℂ] ℂ) a.fst)).trans
    (star_add (algebraMap ℂ (ℂ →L[ℂ] ℂ) a.fst) (a.snd.1 r)).symm

/-- The matrix of the graph projection of the conjugate spinors is the conjugate. -/
theorem graphMatrix_map_conjUnit : S.graphMatrix.map (conjUnit G V) = S.conj.graphMatrix := by
  refine matrix_ext (Eq.trans ?_ S.conj.graphMatrix_map_fst.symm)
    fun r => Eq.trans ?_ (S.conj.graphMatrix_map_evalAt r).symm
  · exact (congrArg (fun M => M.map (starRingEnd ℂ)) S.graphMatrix_map_fst).trans
      S.oddProj_map_conj
  · rw [graphProj_conj]
    ext1 i j
    refine (evalAt_conjUnit r _).trans ?_
    refine (congrArg star (congrFun (congrFun (S.graphMatrix_map_evalAt r) i) j)).trans ?_
    exact (algebraMap_star_comm (A := ℂ →L[ℂ] ℂ) (S.graphProj r.1 i j)).symm

/-- **The conjugate of the Thom class** is the Thom class of the conjugate spinors. -/
theorem conjClass_thomClass : conjClass S.thomClass = S.conj.thomClass := by
  have h₁ : conjIdempotent (σ' := (trivialTwisting G V ℂ).action) (f := conjUnit G V)
      conjUnit_algebraMap conjUnit_action S.graphIdempotent = S.conj.graphIdempotent := by
    simp only [conjIdempotent, graphIdempotent, graphMatrix_map_conjUnit]
    rfl
  have h₂ : conjIdempotent (σ' := (trivialTwisting G V ℂ).action) (f := conjUnit G V)
      conjUnit_algebraMap conjUnit_action S.oddIdempotent = S.conj.oddIdempotent := by
    have h : (S.oddProj.map (algebraMap ℂ _)).map (conjUnit G V) =
        S.oddProj.map (algebraMap ℂ _) := by
      conv_rhs => rw [← S.oddProj_map_conj]
      exact Matrix.ext fun i j => conjUnit_algebraMap _
    simp only [conjIdempotent, oddIdempotent, h]
    rfl
  rw [thomClass, thomClass, map_sub, conjClass, conjMap_of, conjMap_of, h₁, h₂]

end SpinorModule

end KTheory

end
