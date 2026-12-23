/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.AlcoveTower
import Canon.Lemmas.KTheory.Banach.EuclideanPeriodicity
import Canon.Lemmas.KTheory.CellTower
import Canon.Lemmas.KTheory.Sections.Product
import Canon.Lemmas.KTheory.Sections.Skeleta

/-!
# The twisted group in one degree and the tower of the skeleta

The sections of a suspended twisting are the functions on the Euclidean space that vanish at
infinity with values in the sections, so the twisted group in degree `-d` is the `d`-th suspended
group of the sections.  For a filtration of the base whose complex of strata in high degrees is a
complex of invariants it is the quotient by the relations of the single walls, also in the lowest
degree when all cells are points.

## Main results

* `KTheory.CompactOperatorBundle.twistedKDegreeEquiv`: the comparison of the two groups.
* `KTheory.CompactOperatorBundle.exists_addEquiv_twistedKDegree`: the quotient and the group in
  degree `-d`.
-/

open Topology Verlinde.AlcoveComplex
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory

namespace SkeletalTower

universe u v

variable {A : ℕ → ℕ → Type u} {S : ℕ → ℕ → Type v} [∀ p j, AddCommGroup (A p j)]
  [∀ p j, AddCommGroup (S p j)] {ι Λ : Type*} [DecidableEq ι] [Fintype ι]
  {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {rk : Λ → ℕ} {D : Λ → Finset ι} {s : Finset ι → ι → ℤ}
  {T : SkeletalTower A S} {N c : ℕ} {proj : ∀ p j, S p (c + j) →+ (Finset ι → Λ →₀ ℤ)}

/-- The group of the whole space of a complex in high degrees, carried along an isomorphism.  When
there are cells of positive dimension the degree must not be the lowest one. -/
theorem IsCellComplex.exists_addEquiv_of_shift (h : (T.shift c).IsCellComplex N M s proj)
    (hs : IsSign s) (hT : IsTriangular M rk D) (hbot : ∀ P, N < P.card → M P = ⊥) {j : ℕ}
    (hj : 0 < N → 0 < j) (heven : Even (N + j)) {B B' : Type*} [AddCommGroup B] [AddCommGroup B']
    (v : B ≃+ B') (u : B' ≃+ A N (c + j)) :
    ∃ Θ : ((Λ →₀ ℤ) ⧸ relations M) ≃+ B,
      ∀ y, u (v (Θ (Submodule.Quotient.mk (proj N j y ∅)))) = T.inclusion N (c + j) y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- a filtration by vertices: the lowest stratum is the whole skeleton
    have hr : relations M = ⊥ := iSup_eq_bot.2 fun i => hbot {i} (by simp)
    let f : S 0 (c + j) →+ (Λ →₀ ℤ) := (Pi.evalAddMonoidHom (fun _ => Λ →₀ ℤ) ∅).comp (proj 0 j)
    have hf : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).2 fun x hx => h.injective le_rfl heven ?_, fun m => ?_⟩
      · rw [map_zero]
        funext P
        by_contra hP
        have hP' := Finset.card_eq_zero.1 (by simpa using h.card_eq le_rfl x P hP)
        exact hP (by rw [hP']; exact hx)
      · obtain ⟨x, hx⟩ := h.surjective (j := j) le_rfl heven (Pi.single ∅ m)
          (fun P => by
            rcases eq_or_ne P ∅ with rfl | hP
            · rw [Pi.single_eq_same]
              exact hT.mem_empty m
            · rw [Pi.single_eq_of_ne hP]
              exact zero_mem _)
          (fun P hP => by
            rcases eq_or_ne P ∅ with rfl | hne
            · simp
            · exact absurd (Pi.single_eq_of_ne hne _) hP)
        exact ⟨x, by simp [f, hx]⟩
    let q : (Λ →₀ ℤ) →+ ((Λ →₀ ℤ) ⧸ relations M) := (relations M).mkQ.toAddMonoidHom
    have hq : Function.Bijective q := by
      refine ⟨(injective_iff_map_eq_zero q).2 fun x hx => ?_, Submodule.mkQ_surjective _⟩
      have : x ∈ relations M := (Submodule.Quotient.mk_eq_zero _).1 hx
      rwa [hr, Submodule.mem_bot] at this
    let e := ((AddEquiv.ofBijective q hq).symm.trans (AddEquiv.ofBijective f hf).symm).trans
      (AddEquiv.ofBijective (T.inclusion 0 (c + j)) (T.bijective_zero (c + j)))
    refine ⟨(e.trans u.symm).trans v.symm, fun y => ?_⟩
    refine ((congrArg u (v.apply_symm_apply _)).trans (u.apply_symm_apply _)).trans ?_
    show T.inclusion 0 (c + j) ((AddEquiv.ofBijective f hf).symm
      ((AddEquiv.ofBijective q hq).symm (q (f y)))) = _
    rw [show (AddEquiv.ofBijective q hq).symm (q (f y)) = f y from
      (AddEquiv.ofBijective q hq).symm_apply_apply (f y),
      show (AddEquiv.ofBijective f hf).symm (f y) = y from
      (AddEquiv.ofBijective f hf).symm_apply_apply y]
  · obtain ⟨e, he⟩ := h.exists_addEquiv_quotient hs hT hbot (hj hN) heven
    exact ⟨(e.trans u.symm).trans v.symm, fun y =>
      ((congrArg u (v.apply_symm_apply _)).trans (u.apply_symm_apply _)).trans (he y)⟩

end SkeletalTower

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

instance {d : ℕ} : LocallyCompactSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (LocallyCompactSpace (EuclideanSpace ℝ (Fin d)))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The frames of a suspension are the frames times the Euclidean space. -/
theorem isBundleMap_suspension (d : ℕ) :
    IsBundleMap (τ.suspension d)
      (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d))))
      (Homeomorph.refl (Suspended G X d)) fun q => (q.1.2, q.1.1.2) :=
  ⟨(continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)),
    fun q => Prod.ext q.2.symm rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The twisted group in degree `-d` is the `d`-th suspended group of the sections.** -/
def twistedKDegreeEquiv [T2Space X] (d : ℕ) :
    τ.TwistedKDegree d ≃+ (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))).k0 :=
  let W := WithTrivialAction G (EuclideanSpace ℝ (Fin d))
  let e := Homeomorph.refl (Suspended G X d)
  ((τ.suspension d).twistedKEquiv.symm.trans
    (AlgAction.k0Equiv ((τ.isBundleMap_suspension d).extend e.isOpenEmbedding)
      ((τ.isBundleMap_suspension d).pullback e.isProperMap)
      (IsBundleMap.isEquivariant_extend _ _) (IsBundleMap.isEquivariant_pullback _ _)
      (fun f => Sections.ext fun q =>
        (τ.isBundleMap_suspension d).extend_apply_map e.isOpenEmbedding f q)
      fun f => Sections.ext fun q => by
        obtain ⟨p, rfl⟩ : q ∈ Set.range fun r : τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X) =>
            ((r.1.2, r.1.1.2) : P × W) := ⟨⟨((τ.proj q.1, q.2), q.1), rfl⟩, rfl⟩
        exact (τ.isBundleMap_suspension d).extend_apply_map e.isOpenEmbedding _ p)).trans
  ((τ.k0EquivProd W).trans
    (AlgAction.k0Equiv
      (compNonUnitalAlgHom (R := ℂ)
        (Homeomorph.refl (EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) ≃ₜ W).toCocompactMap)
      (compNonUnitalAlgHom (R := ℂ)
        (Homeomorph.refl (EuclideanSpace ℝ (Fin d)) : W ≃ₜ EuclideanSpace ℝ (Fin d)).toCocompactMap)
      (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
      (fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
      (fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
      fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl))

variable [LocallyCompactSpace X] [T2Space X] {F : ℕ → SubMulAction G X}
  (hclosed : ∀ p, IsClosed (F p : Set X)) (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1))
  {ι Λ : Type*} [Fintype ι] [DecidableEq ι] {M : Finset ι → Submodule ℤ (Λ →₀ ℤ)}
  {rk : Λ → ℕ} {D : Λ → Finset ι} {s : Finset ι → ι → ℤ} {N c : ℕ}

/-- **The twisted group from the complex of a filtration.**  If the complex of the strata in the
degrees from `c` on is the complex of the subgroups `M`, the quotient by the relations of the
single walls is the twisted group in degree `-(c + j)`, by the inclusion of the top stratum. -/
theorem exists_addEquiv_twistedKDegree (hs : IsSign s) (hT : IsTriangular M rk D)
    (hbot : ∀ P, N < P.card → M P = ⊥) (huniv : (F N : Set X) = Set.univ)
    {proj : ∀ p j, ↥((τ.restrict (stratum F p)).sectionsAction.zeroAtInfty
      (EuclideanSpace ℝ (Fin (c + j)))).k0 →+ (Finset ι → Λ →₀ ℤ)}
    (h : ((τ.skeletaTower hclosed hmono).shift c).IsCellComplex N M s proj) {j : ℕ}
    (hj : 0 < N → 0 < j) (heven : Even (N + j)) :
    ∃ Θ : ((Λ →₀ ℤ) ⧸ relations M) ≃+ τ.TwistedKDegree (c + j),
      ∀ y, τ.suspendedK0EquivRestrict huniv _
          (τ.twistedKDegreeEquiv (c + j) (Θ (Submodule.Quotient.mk (proj N j y ∅)))) =
        (τ.skeletaTower hclosed hmono).inclusion N (c + j) y := by
  have h1 := SkeletalTower.IsCellComplex.exists_addEquiv_of_shift
    (T := τ.skeletaTower hclosed hmono) (proj := proj) h hs hT hbot hj heven
    (τ.twistedKDegreeEquiv (c + j))
    (τ.suspendedK0EquivRestrict huniv (EuclideanSpace ℝ (Fin (c + j))))
  exact h1

/-- **Periodicity of the twisted groups**: two degrees more give the same group. -/
def twistedKDegreePeriodicity (d : ℕ) : τ.TwistedKDegree d ≃+ τ.TwistedKDegree (d + 2) :=
  (τ.twistedKDegreeEquiv d).trans
    ((τ.sectionsAction.euclideanPeriodicity d).trans (τ.twistedKDegreeEquiv (d + 2)).symm)

end CompactOperatorBundle

end KTheory
