/-
Smooth splittings from bicollars and the standard splitting of the boundary of the model.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.HandleCalculus.Model.Halves
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Boundary
import Canon.Lemmas.Manifold3.Heegaard

/-!
# The standard smooth splitting of the boundary of the model

A topological Heegaard splitting whose two pieces meet along the middle of a smooth bicollar is a
smooth one. The hyperplane `q₃ = 0` cuts the boundary of `Trisection.model k` in such a surface,
so its two halves are a smooth splitting of genus `k`.

## Main results

* `HandleCalculus.PieceSplitting.isSmoothHeegaardSplitting_of_bicollar`.
* `HandleCalculus.PieceSplitting.isSmoothHeegaardSplitting_halves`.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.PieceSplitting

open Manifold3

section Bicollar

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- Two closed sets covering the manifold, meeting in the middle of a smooth product about it and
lying on its two sides, have bicollars. -/
theorem isSideBicollar_of_cover {A B : Set M} {u : S × ℝ → M} (hA : IsClosed A) (hB : IsClosed B)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (hinj : Injective u)
    (hcov : A ∪ B = univ) (hmid : (range fun p => u (p, 0)) = A ∩ B)
    (hmem : ∀ p t, u (p, t) ∈ A ↔ t ≤ 0) : Bridge.IsSideBicollar A u :=
  Bridge.IsSideBicollar.of_interior hA hu hinj hmem fun _ hx =>
    interior_maximal (fun _ hy => (hcov.ge (mem_univ _)).resolve_right hy) hB.isOpen_compl
      fun hxB => hx.2 (hmid ▸ ⟨hx.1, hxB⟩)

/-- A Heegaard splitting along the middle of a smooth bicollar is a smooth splitting. -/
theorem isSmoothHeegaardSplitting_of_bicollar {g : ℕ} {A B : Set M} {u : S × ℝ → M}
    (h : IsHeegaardSplitting g A B) (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u)
    (hinj : Injective u) (hmid : (range fun p => u (p, 0)) = A ∩ B)
    (hA : ∀ p t, u (p, t) ∈ A ↔ t ≤ 0) (hB : ∀ p t, u (p, t) ∈ B ↔ 0 ≤ t) :
    IsSmoothHeegaardSplitting g A B := by
  let r : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (S × ℝ) :=
    (Diffeomorph.refl (𝓡 2) S ∞).prodCongr
      (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  have hr : ∀ p t, r (p, t) = (p, -t) := fun p t => rfl
  have hmid' : (range fun p => (u ∘ r) (p, 0)) = B ∩ A := by
    rw [inter_comm, ← hmid]
    simp only [comp_apply, hr, neg_zero]
  have hu' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (u ∘ r) := fun z =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M (r.isLocalDiffeomorph z) (hu _)
  have h₁ := isSideBicollar_of_cover h.isClosed_fst h.isClosed_snd hu hinj h.union_eq_univ hmid hA
  have h₂ := isSideBicollar_of_cover h.isClosed_snd h.isClosed_fst hu' (hinj.comp r.injective)
    (by rw [union_comm, h.union_eq_univ]) hmid'
    (fun p t => by rw [comp_apply, hr, hB, neg_nonneg])
  have hf₁ : A ∩ B = frontier A := by rw [h₁.frontier_eq, hmid]
  have hf₂ : A ∩ B = frontier B := by rw [h₂.frontier_eq, hmid', inter_comm]
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  exact ⟨Bridge.isSmoothHandlebody_of_isSideBicollar h₁ e₁ fun x => by
      rw [← he₁, ← hf₁]; exact and_iff_right x.2,
    Bridge.isSmoothHandlebody_of_isSideBicollar h₂ e₂ fun x => by
      rw [← he₂, ← hf₂]; exact and_iff_left x.2,
    h.union_eq_univ, hf₁, hf₂⟩

end Bicollar

open Manifold.SpunDomain Manifold3.GenusBound Surface.StandardModel

variable {k : ℕ}

/-- The points of the boundary on the side `0 ≤ s q₃`. -/
def side (k : ℕ) (s : ℝ) : Set (boundary k).carrier :=
  {x | 0 ≤ s * incl x 3}

/-- The boundary and the frontier of the model correspond. -/
def frontierHomeomorph (k : ℕ) : (boundary k).carrier ≃ₜ frontier (Trisection.model k) :=
  isClosedEmbedding_incl.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr range_incl)

/-- The halves of the boundary form a Heegaard splitting. -/
theorem isHeegaardSplitting_side (k : ℕ) :
    IsHeegaardSplitting k (side k 1) (side k (-1)) := by
  have he : ∀ s, (frontierHomeomorph k).symm '' Model.half k s = side k s := fun s => by
    rw [Homeomorph.image_symm]
    rfl
  rw [← he, ← he]
  exact (Model.isHeegaardSplitting_halves k).1.image _

/-- The standard surface as a point of the boundary. -/
def equatorPoint (y : (Bridge.defectFunction k).ZeroSet) : (boundary k).carrier :=
  (isDefining_profileFun k Finset.univ).point
    (!₂[Canon.RegularFunction.incl y 0, Canon.RegularFunction.incl y 1],
      !₂[Canon.RegularFunction.incl y 2, 0]) (by
    have h : defect k (Canon.RegularFunction.incl y) = 0 := Canon.RegularFunction.toFun_incl y
    rw [defect] at h
    simp [spinFun, profileFun_univ, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith)

/-- Space in the hyperplane `q₃ = 0`. -/
def addZero : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => !₂[y 0, y 1, y 2, 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp
      map_smul' := fun a w => by ext i; fin_cases i <;> simp }

/-- The values of the coordinates in the hyperplane. -/
theorem addZero_apply (y : EuclideanSpace ℝ (Fin 3)) : addZero y = !₂[y 0, y 1, y 2, 0] :=
  rfl

/-- The inclusion of the standard surface. -/
theorem incl_equatorPoint (y : (Bridge.defectFunction k).ZeroSet) :
    incl (equatorPoint y) = addZero (Canon.RegularFunction.incl y) := by
  ext i
  fin_cases i <;> simp [incl, equatorPoint, addZero_apply, toFour_apply]

/-- The inclusion of the standard surface is smooth. -/
theorem contMDiff_equatorPoint : ContMDiff (𝓡 2) (𝓡 3) ∞ (equatorPoint (k := k)) := by
  refine (isDefining_profileFun k Finset.univ).contMDiff_of_comp_val ?_
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] Ambient := LinearMap.toContinuousLinearMap
    { toFun := fun y => (!₂[y 0, y 1], !₂[y 2, 0])
      map_add' := fun v w => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
      map_smul' := fun a w => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp }
  exact L.contDiff.contMDiff.comp Canon.RegularFunction.contMDiff_incl

/-- The differential of the inclusion of the standard surface is injective. -/
theorem injective_mfderiv_equatorPoint (y : (Bridge.defectFunction k).ZeroSet) :
    Injective (mfderiv (𝓡 2) (𝓡 3) equatorPoint y) := by
  have h1 := mfderiv_comp y ((contMDiff_incl (k := k)).mdifferentiableAt (by simp))
    ((contMDiff_equatorPoint (k := k)).mdifferentiableAt (by simp) (x := y))
  have h2 := mfderiv_comp y (g := addZero) addZero.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    ((Canon.RegularFunction.contMDiff_incl (f := Bridge.defectFunction k)).mdifferentiableAt
      (by simp))
  rw [show incl ∘ equatorPoint = addZero ∘ Canon.RegularFunction.incl from
    funext (incl_equatorPoint (k := k)), h2, addZero.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  intro v w hvw
  refine Canon.RegularFunction.injective_differential_incl y ?_
  have hinj : Injective addZero := fun a b h => by
    ext i
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u i.castSucc) h
    fin_cases i <;> simpa [addZero_apply] using this
  refine hinj ?_
  exact (DFunLike.congr_fun h1 v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun h1 w).symm)

/-- The last coordinate is regular on the standard surface in the boundary. -/
theorem mfderiv_incl_last_ne_zero {x : (boundary k).carrier} (hx : incl x 3 = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ) (fun z => incl z 3) x ≠ 0 := by
  set P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj 3
  set D := fderiv ℝ (Model.height k) (incl x) with hD
  have hcomp : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ) (fun z => incl z 3) x v =
      P (mfderiv (𝓡 3) (𝓡 4) incl x v) := fun v => by
    have h := (P.hasFDerivAt.hasMFDerivAt (x := incl x)).comp x
      ((contMDiff_incl (k := k)).mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
    exact DFunLike.congr_fun h.mfderiv v
  have hker : ∀ v, D (mfderiv (𝓡 3) (𝓡 4) incl x v) = 0 := fun v => by
    have h := ((((Model.contDiff_height k).differentiable (by simp)) (incl x)).hasFDerivAt
      |>.hasMFDerivAt).comp x
        ((contMDiff_incl (k := k)).mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
    have h0 : HasMFDerivAt (𝓡 3) 𝓘(ℝ) (Model.height k ∘ incl) x 0 := by
      rw [show Model.height k ∘ incl = fun _ => (0 : ℝ) from funext height_incl]
      exact hasMFDerivAt_const 0 x
    exact DFunLike.congr_fun (h.mfderiv.symm.trans h0.mfderiv) v
  let J : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (𝓡 3) (𝓡 4) incl x).toLinearMap
  have hle : LinearMap.range J ≤ LinearMap.ker D.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact hker v
  have hne : D.toLinearMap ≠ 0 := fun h => Model.fderiv_height_ne_zero (height_incl x)
    (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v)
  have heq : LinearMap.range J = LinearMap.ker D.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have h1 := D.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h1
    have h2 : Module.finrank ℝ (LinearMap.range J) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.finrank_range_of_inj (f := J) (injective_mfderiv_incl x)
    rw [h2, finrank_euclideanSpace_fin]
    omega
  have hlast : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ LinearMap.ker D.toLinearMap := by
    have h0 : HasDerivAt (fun t : ℝ => Model.height k (incl x + t • EuclideanSpace.single 3 1))
        0 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).pow 2).const_add (Model.height k (incl x))
      refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
      simp [Model.height, hx]
      ring
    have h1 : HasDerivAt (fun t : ℝ => Model.height k (incl x + t • EuclideanSpace.single 3 1))
        (D (EuclideanSpace.single 3 1)) 0 :=
      ((Model.contDiff_height k).differentiable (by simp) (incl x)).hasFDerivAt.hasLineDerivAt _
    exact h1.unique h0
  obtain ⟨v, hv⟩ := heq.ge hlast
  intro h
  have h1 := hcomp v
  rw [h, show mfderiv (𝓡 3) (𝓡 4) incl x v = EuclideanSpace.single 3 1 from hv] at h1
  have h2 : (0 : ℝ) = 1 := Eq.trans h1 (by simp [P])
  exact zero_ne_one h2

/-- **The halves of the boundary of the model are a smooth Heegaard splitting.** -/
theorem isSmoothHeegaardSplitting_halves (k : ℕ) :
    IsSmoothHeegaardSplitting k (side k 1) (side k (-1)) := by
  let f : (boundary k).carrier → ℝ := fun x => -incl x 3
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f :=
    (-EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contMDiff.comp contMDiff_incl
  have hrange : range (equatorPoint (k := k)) = f ⁻¹' {0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simp [f, incl_equatorPoint, addZero_apply]
    · intro hx
      have h3 : incl x 3 = 0 := by simpa [f] using hx
      have h0 := height_incl x
      have hz : defect k !₂[incl x 0, incl x 1, incl x 2] = 0 := by
        simp [Model.height, h3] at h0
        simp [defect]
        linarith
      refine ⟨(⟨_, hz⟩ : (Bridge.defectFunction k).ZeroSet), incl_injective ?_⟩
      refine (incl_equatorPoint _).trans ?_
      ext i
      fin_cases i <;> simp [addZero_apply, Canon.RegularFunction.incl, h3]
  have hinj : Injective (equatorPoint (k := k)) := fun a b h => by
    have := congrArg incl h
    rw [incl_equatorPoint, incl_equatorPoint] at this
    refine Canon.RegularFunction.isEmbedding_incl.injective ?_
    ext i
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 4) => u i.castSucc) this
    fin_cases i <;> simpa [addZero_apply] using this
  obtain ⟨δ, hδ, c, hc, hci, hc0, hch⟩ := Canon.exists_levelCollar (n := 2) hf
    (contMDiff_equatorPoint (k := k)) hinj (fun y => injective_mfderiv_equatorPoint y) hrange
    fun y h => by
      have h3 : incl (equatorPoint y) 3 = 0 := by simp [incl_equatorPoint, addZero_apply]
      refine mfderiv_incl_last_ne_zero h3 ?_
      have : f = -fun z => incl z 3 := rfl
      rw [Canon.differential, this, mfderiv_neg] at h
      refine ContinuousLinearMap.ext fun v => ?_
      exact neg_eq_zero.1 (DFunLike.congr_fun h v)
  have hside : ∀ x, (x ∈ side k 1 ↔ f x ≤ 0) ∧ (x ∈ side k (-1) ↔ 0 ≤ f x) := fun x => by
    simp [side, f]
  refine isSmoothHeegaardSplitting_of_bicollar (isHeegaardSplitting_side k) hc hci ?_
    (fun p t => ?_) fun p t => ?_
  · rw [show (fun p => c (p, 0)) = equatorPoint from funext hc0, hrange]
    ext x
    rw [mem_inter_iff, (hside x).1, (hside x).2]
    exact ⟨fun h => ⟨(show f x = 0 from h).le, (show f x = 0 from h).ge⟩,
      fun h => show f x = 0 from le_antisymm h.1 h.2⟩
  · rw [(hside _).1, hch, Canon.collarHeight_nonpos_iff hδ]
  · rw [(hside _).2, hch, Canon.collarHeight_nonneg_iff hδ]

end HandleCalculus.PieceSplitting

end
