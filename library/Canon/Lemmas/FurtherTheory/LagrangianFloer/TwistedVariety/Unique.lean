/-
Uniqueness of the twisted character variety.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Chart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.Exists
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The twisted character variety is unique

The classes of the representations of a slice are coordinates of every model of the twisted
character variety, in which its form is that of the slice.  So two models are identified by a
biholomorphic map which preserves the forms and the matrices at the standard generators.

## Main results

* `FurtherTheory.LagrangianFloer.exists_diffeomorph_of_isTwistedCharacterVariety`
-/

open Filter Topology Function FarTopology.SkeinFloer Manifold
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u v

/-- Through every tuple there is a holomorphic family on which the symplectic form has no
radical. -/
theorem exists_symplecticFamily {n : ℕ} {y : SurfaceTuple (n + 1)}
    (hy : y ∈ twistedRepresentations (n + 1)) :
    ∃ ψ : Coord (n * 3 + n * 3) → SurfaceTuple (n + 1), AnalyticAt ℂ ψ 0 ∧ ψ 0 = y ∧
      (∀ u, ψ u ∈ twistedRepresentations (n + 1)) ∧
      ∀ u, (∀ v, twistedSurfaceForm ψ 0 u v = 0) → u = 0 := by
  classical
  obtain ⟨φ, hφ, rfl, hT, hinj, hspan, -⟩ := exists_slice hy
  let L : Coord (n * 3 + n * 3) ≃L[ℂ] Coord (n * 3) × Coord (n * 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ψ : Coord (n * 3 + n * 3) → SurfaceTuple (n + 1) := fun u =>
    if φ (L u) ∈ twistedRepresentations (n + 1) then φ (L u) else φ 0
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
  have he : ψ =ᶠ[𝓝 0] φ ∘ L := (hL.eventually hT).mono fun u hu => if_pos hu
  have h0 : ψ 0 = φ 0 := by simp [ψ]
  have hd : fderiv ℂ ψ 0 = (fderiv ℂ φ 0).comp L.toContinuousLinearMap := by
    have h := (hφ.differentiableAt.hasFDerivAt : HasFDerivAt φ _ 0)
    rw [← map_zero L] at h
    rw [he.fderiv_eq]
    exact (map_zero L) ▸ (h.comp (0 : Coord (n * 3 + n * 3)) L.hasFDerivAt).fderiv
  refine ⟨ψ, (hφ.comp_of_eq (L.analyticAt 0) (map_zero L)).congr he.symm, h0, fun u => ?_,
    fun u hu => (map_eq_zero_iff L L.injective).1
      (eq_zero_of_twistedSurfaceForm_eq_zero hφ hT hinj hspan fun v => ?_)⟩
  · show ite _ _ _ ∈ _
    split_ifs with h
    exacts [h, hy]
  · have h := hu (L.symm v)
    rw [twistedSurfaceForm, LinearMap.compl₁₂_apply, h0, hd] at h
    simpa [twistedSurfaceForm] using h

/-- **The classes of such a family are coordinates** of every model of the variety. -/
theorem isLocalDiffeomorphAt_classes {π : Type u} [Group π] {n : ℕ}
    {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M] [IsManifold (𝓙 n) ω M]
    {σ : (x : M) → TangentSpace (𝓙 n) x [⋀^Fin 2]→L[ℂ] ℂ} {c : TwistedRep e → M}
    (hc : IsTwistedCharacterVariety σ c) {r : Coord (n * 3 + n * 3) → TwistedRep e}
    (hr : AnalyticAt ℂ (fun u => (r u).matrices) 0)
    (h : ∀ u, (∀ v, twistedSurfaceForm (fun u => (r u).matrices) 0 u v = 0) → u = 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) ω (fun u => c (r u)) 0 := by
  obtain ⟨h1, h2⟩ := hc.2.2 _ r 0 hr.contDiffAt
  let D : Coord (n * 3 + n * 3) →ₗ[ℂ] Coord (n * 3) × Coord (n * 3) :=
    (mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) (fun u => c (r u)) 0).toLinearMap
  have hD : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => h v fun w =>
    (h2 v w).symm.trans ((σ (c (r 0))).map_coord_zero 0 hv)
  have hD' : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D) (by simp)).1 hD
  exact isLocalDiffeomorphAt_of_bijective_mfderiv_complex h1 ⟨hD, hD'⟩

/-- **The twisted character variety is unique**, and depends only on the matrices at the standard
generators. -/
theorem exists_diffeomorph_of_isTwistedCharacterVariety {π : Type u} {π' : Type v} [Group π]
    [Group π'] {n : ℕ} {e : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π}
    {e' : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) ≃* π'} {M M' : Type}
    [TopologicalSpace M] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M]
    [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M]
    [TopologicalSpace M'] [ChartedSpace (Coord (n * 3) × Coord (n * 3)) M']
    [IsManifold 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) ω M']
    {σ : (x : M) → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
    {σ' : (x : M') → TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x [⋀^Fin 2]→L[ℂ] ℂ}
    {c : TwistedRep e → M} {c' : TwistedRep e' → M'} (hc : IsTwistedCharacterVariety σ c)
    (hc' : IsTwistedCharacterVariety σ' c') :
    ∃ F : M ≃ₘ^ω⟮𝓘(ℂ, Coord (n * 3) × Coord (n * 3)), 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))⟯ M',
      (∀ ρ ρ', ρ.matrices = ρ'.matrices → F (c ρ) = c' ρ') ∧
      ∀ (x : M) (v w : TangentSpace 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) x),
        σ' (F x) ![mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3))
            𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) F x v,
          mfderiv 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) 𝓘(ℂ, Coord (n * 3) × Coord (n * 3)) F x w] =
            σ x ![v, w] := by
  choose s hs using hc.1
  choose r' hr' using fun ρ : TwistedRep e => TwistedRep.exists_matrices_eq e' ρ.matrices_mem
  let F : M → M' := fun x => c' (r' (s x))
  have hF : ∀ ρ ρ', ρ.matrices = ρ'.matrices → F (c ρ) = c' ρ' := fun ρ ρ' h => by
    obtain ⟨A, hA⟩ := (hc.2.1 _ _).1 (hs (c ρ))
    refine (hc'.2.1 _ _).2 ⟨A, TwistedRep.conjugation_matrices_eq_iff.1 ?_⟩
    rw [hr', ← h]
    exact TwistedRep.conjugation_matrices_eq_iff.2 hA
  have hbij : Bijective F := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · obtain ⟨A, hA⟩ := (hc'.2.1 _ _).1 h
      rw [← TwistedRep.conjugation_matrices_eq_iff, hr', hr',
        TwistedRep.conjugation_matrices_eq_iff] at hA
      rw [← hs x, ← hs y]
      exact (hc.2.1 _ _).2 ⟨A, hA⟩
    · obtain ⟨ρ', rfl⟩ := hc'.1 y
      obtain ⟨ρ, hρ⟩ := TwistedRep.exists_matrices_eq e ρ'.matrices_mem
      exact ⟨c ρ, hF ρ ρ' hρ⟩
  -- Coordinates of both varieties at a point.
  have key : ∀ x, IsLocalDiffeomorphAt (𝓙 n) (𝓙 n) ω F x ∧ ∀ v w : TangentSpace (𝓙 n) x,
      σ' (F x) ![mfderiv (𝓙 n) (𝓙 n) F x v, mfderiv (𝓙 n) (𝓙 n) F x w] = σ x ![v, w] := by
    intro x
    obtain ⟨ρ, rfl⟩ := hc.1 x
    obtain ⟨ψ, hψ, h0, hψt, hψs⟩ := exists_symplecticFamily ρ.matrices_mem
    choose q hq using fun u => TwistedRep.exists_matrices_eq e (hψt u)
    choose q' hq' using fun u => TwistedRep.exists_matrices_eq e' (hψt u)
    have hqf : (fun u => (q u).matrices) = ψ := funext hq
    have hqf' : (fun u => (q' u).matrices) = ψ := funext hq'
    have hl := isLocalDiffeomorphAt_classes hc (r := q) (hqf ▸ hψ) (hqf ▸ hψs)
    have hl' := isLocalDiffeomorphAt_classes hc' (r := q') (hqf' ▸ hψ) (hqf' ▸ hψs)
    have hx : c ρ = c (q 0) := (hc.2.1 _ _).2 ⟨1, TwistedRep.conjugation_matrices_eq_iff.1 (by
      rw [conjugation_one, hq, h0])⟩
    have hFq : F ∘ (fun u => c (q u)) = fun u => c' (q' u) := funext fun u =>
      hF _ _ ((hq u).trans (hq' u).symm)
    rw [hx]
    have hFl : IsLocalDiffeomorphAt (𝓙 n) (𝓙 n) ω F (c (q 0)) := by
      have h3 : IsLocalDiffeomorphAt 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) ω (fun u => c' (q' u))
          (hl.localInverse (c (q 0))) := by
        rwa [hl.localInverse_left_inv hl.localInverse_mem_target]
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq
        (hl.localInverse_isLocalDiffeomorphAt.comp (𝓙 n) M' h3) ?_
      filter_upwards [hl.localInverse_eventuallyEq_right] with y hy
      exact (congrFun hFq _).symm.trans (congrArg F hy)
    have hd : ∀ u, mfderiv (𝓙 n) (𝓙 n) F (c (q 0))
        (mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) (fun u => c (q u)) 0 u) =
          mfderiv 𝓘(ℂ, Coord (n * 3 + n * 3)) (𝓙 n) (fun u => c' (q' u)) 0 u := fun u => by
      rw [← hFq]
      exact (mfderiv_comp_apply 0 (hFl.mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp)) u).symm
    refine ⟨hFl, fun v w => ?_⟩
    obtain ⟨v, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    obtain ⟨w, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective w
    have h4 := (hc.2.2 _ q 0 (hqf ▸ hψ.contDiffAt)).2 v w
    have h5 := (hc'.2.2 _ q' 0 (hqf' ▸ hψ.contDiffAt)).2 v w
    rw [hqf] at h4
    rw [hqf'] at h5
    refine ((congrArg₂ (fun a b : Coord (n * 3) × Coord (n * 3) => σ' (F (c (q 0))) ![a, b])
      (hd v) (hd w)).trans ?_).trans (h5.trans h4.symm)
    exact congrArg (fun y => σ' y ![_, _]) (congrFun hFq 0)
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun x => (key x).1) hbij, hF,
    fun x => (key x).2⟩

end FurtherTheory.LagrangianFloer

end
