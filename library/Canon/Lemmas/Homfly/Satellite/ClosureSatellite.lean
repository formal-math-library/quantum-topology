/-
Satellites of closed braids in the skein: closures of cabled braids.
-/
import Canon.Lemmas.Homfly.Annulus.ClosureHecke
import Canon.Lemmas.Homfly.Annulus.MulClosure
import Canon.Lemmas.Homfly.Satellite.ClosedBraidPush
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Satellites of closed braids in the skein

The map of skeins given by the tubes of a closed braid takes closures of combinations of braids to
the closure, in the surrounding surface, of their product in the slots of the cables times the
cabled braid.

## Main results

* `Homfly.pushMap_eq_proj_of_id`: the closure of a braid seen in a larger surface.
* `Homfly.exists_pushMap_closureLin`: the satellite of a closed braid by closures of combinations.
* `Homfly.apply_pushMap_closureLin`: a functional on a closure seen in a larger surface.
-/

noncomputable section

namespace Homfly

open Set Function Annulus AnnulusLoop
open Braid (IsConfLoop IdleOn ReadsOn BraidGroup cableOffset cableBraid cableOffset_add_le)
open Braid.ClosedBraid (existsUnique_sameCycle_cycleMin)

variable {F : Set ℂ} (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)
  {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- The closure of a braid in the annulus, seen in a surface that contains the annulus, is the
closure of the braid there. -/
theorem pushMap_eq_proj_of_id {N : ℕ} (hI : IsEmbeddingFamily (fun _ => region) F fun _ : Fin 1 => id)
    (g : BraidGroup N) :
    ClosedSkein.pushMap hI x v z (fun _ => braidClosure x v z g) =
      ClosedSkein.proj F x v z (Finsupp.single (braidClass hF g) 1) := by
  obtain ⟨w, rfl⟩ := exists_word g
  have hc := Braid.ClosedBraid.isConfLoop_strandPos w
  let D : ClosedLink region :=
    ⟨_, isSurfaceTangle_curves mem_interior_region_of hc (existsUnique_sameCycle_cycleMin _)⟩
  have hD : braidClosure x v z (BraidGroup.mk _ (FreeGroup.mk w)) = ClosedSkein.mk x v z D := by
    rw [braidClosure, closureClass_eq_braidClass, braidClass_mk]
    rfl
  rw [hD, ClosedSkein.pushMap_mk]
  show ClosedSkein.proj F x v z (Finsupp.single (Quot.mk _ (hI.push fun _ => D)) 1) = _
  rw [braidClass_mk]
  refine congrArg (fun q => ClosedSkein.proj F x v z (Finsupp.single q 1)) ?_
  refine mk_eq_loopClass hc ((hI.points_pushUnion fun _ => D.2).trans ?_)
  rw [points_curves hc (existsUnique_sameCycle_cycleMin _), iUnion_const]
  refine (image_congr fun q _ => ?_).trans (image_id _)
  simp [pushPoints]

/-- The inclusion of the thickened annulus into space is an embedding. -/
theorem isEmbeddingFamily_id_univ : IsEmbeddingFamily (fun _ => region) univ fun _ : Fin 1 => id :=
  ⟨fun _ => contDiffOn_id, fun _ p _ => preservesAt_euclidean_of_det_pos (by
    simp [fderiv_id, ContinuousLinearMap.det]),
    fun i j _ _ _ _ e => ⟨Subsingleton.elim i j, e⟩, fun _ _ _ => by simp [thickening]⟩

include hF in
/-- A functional that takes the value `τ g` at the closure of every braid `g` takes, at the
closure of a combination seen in the surface, the combination of these values. -/
theorem apply_pushMap_closureLin {N : ℕ} (hI : IsEmbeddingFamily (fun _ => region) F fun _ : Fin 1 => id)
    {M : Type*} [AddCommGroup M] [Module R M] (L : ClosedSkein F x v z →ₗ[R] M)
    (T : MonoidAlgebra R (BraidGroup N) →ₗ[R] M)
    (hT : ∀ g, L (ClosedSkein.proj F x v z (Finsupp.single (braidClass hF g) 1)) =
      T (MonoidAlgebra.single g 1)) (u : MonoidAlgebra R (BraidGroup N)) :
    L (ClosedSkein.pushMap hI x v z fun _ => closureLin x v z N u) = T u := by
  have key : L ∘ₗ (ClosedSkein.pushMap hI x v z).toLinearMap (fun _ => 0) 0 ∘ₗ closureLin x v z N =
      T := (MonoidAlgebra.basis (BraidGroup N) R).ext fun g => by
    simp only [LinearMap.comp_apply, MonoidAlgebra.basis_apply, closureLin_single, one_smul,
      MultilinearMap.toLinearMap_apply]
    rw [← hT g, ← pushMap_eq_proj_of_id hF x v z hI g]
    congr 2
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  refine (congrArg L (congrArg _ (funext fun i => ?_))).trans (LinearMap.congr_fun key u)
  rw [Subsingleton.elim i 0, Function.update_self]

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {r z₀ : Fin n → ℝ → ℝ} {f : Fin m → Fin n}

include hF in
/-- **The satellite of a closed braid by closed braids in the skein.**  For thin tubes around the
closed curves of a loop that rests in the slots and then reads `w`, the closures of combinations
`a c` of braids go to the closure of their product in the slots of the cables of the base slots
times the cabled braid of `w`. -/
theorem exists_pushMap_closureLin (hc : IsConfLoop π r z₀) {w : List (Fin (n - 1) × Bool)}
    {γ : ℝ} (hγ : 0 < γ) (hidle : IdleOn r (Equiv.refl _) 0 γ)
    (hread : ReadsOn r z₀ w (Equiv.refl _) γ (2 * Real.pi))
    (hf : ∀ k : Fin n, ∃! c : Fin m, π.SameCycle (f c) k) (s : Fin n → ℕ)
    (hs : ∀ a, s (π a) = s a) {N : ℕ} (hN : ∑ a, s a = N)
    (hI : IsEmbeddingFamily (fun _ => region) F fun _ : Fin 1 => id) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ (hE : IsEmbeddingFamily (fun _ => region) F fun c =>
          cableTube (minimalPeriod π (f c)) (squashPos r z₀ (f c)) ε)
        (a : ∀ c, MonoidAlgebra R (BraidGroup (s (f c)))),
        ClosedSkein.pushMap hE x v z (fun c => closureLin x v z _ (a c)) =
          ClosedSkein.pushMap hI x v z (fun _ => closureLin x v z N
            ((List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom R R
                (BraidGroup.shiftHom (cableOffset s (Equiv.refl _) (f c))
                  (cableOffset_add_le hN _ _)) (a c)).prod *
              MonoidAlgebra.single (cableBraid s hN w (Equiv.refl _)) 1)) := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_push_eq_braidClass hF hc hγ hidle hread hf s hs hN
  refine ⟨ε₀, hε₀, fun ε hε hle hE a => ?_⟩
  let toN : MonoidAlgebra R (BraidGroup N) →ₗ[R] ClosedSkein F x v z :=
    (ClosedSkein.pushMap hI x v z).toLinearMap (fun _ => 0) 0 ∘ₗ closureLin x v z N ∘ₗ
      LinearMap.mulRight R (MonoidAlgebra.single (cableBraid s hN w (Equiv.refl _)) (1 : R))
  have htoN : ∀ u, toN u = ClosedSkein.pushMap hI x v z (fun _ => closureLin x v z N
      (u * MonoidAlgebra.single (cableBraid s hN w (Equiv.refl _)) 1)) := fun u => by
    simp only [toN, LinearMap.comp_apply, LinearMap.mulRight_apply,
      MultilinearMap.toLinearMap_apply]
    congr 1
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  have key : (ClosedSkein.pushMap hE x v z).compLinearMap (fun c => closureLin x v z (s (f c))) =
      toN.compMultilinearMap ((MultilinearMap.mkPiAlgebraFin R m
        (MonoidAlgebra R (BraidGroup N))).compLinearMap fun c =>
          (MonoidAlgebra.mapDomainAlgHom R R (BraidGroup.shiftHom
            (cableOffset s (Equiv.refl _) (f c)) (cableOffset_add_le hN _ _))).toLinearMap) := by
    refine Module.Basis.ext_multilinear
      (fun c => MonoidAlgebra.basis (BraidGroup (s (f c))) R) fun β => ?_
    simp only [MultilinearMap.compLinearMap_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.mkPiAlgebraFin_apply, MonoidAlgebra.basis_apply, htoN, closureLin_single,
      one_smul, AlgHom.toLinearMap_apply]
    choose u hu using fun c => exists_word (β c)
    obtain ⟨D, hD, hpush⟩ := hmain ε hε hle hE u
    have hDc : (fun c => braidClosure x v z (β c)) = fun c => ClosedSkein.mk x v z (D c) :=
      funext fun c => by
        rw [braidClosure, closureClass_eq_braidClass, ← hu c, braidClass_mk, ← hD c]
        rfl
    have hsingle : ((List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom R R
        (BraidGroup.shiftHom (cableOffset s (Equiv.refl _) (f c)) (cableOffset_add_le hN _ _))
          (MonoidAlgebra.single (β c) (1 : R))).prod) = MonoidAlgebra.of R (BraidGroup N)
        (List.ofFn fun c => BraidGroup.shiftHom (cableOffset s (Equiv.refl _) (f c))
          (cableOffset_add_le hN _ _) (β c)).prod := by
      rw [map_list_prod, List.map_ofFn]
      congr 2
      funext c
      simp [MonoidAlgebra.of_apply]
    rw [hDc, ClosedSkein.pushMap_mk, hsingle, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul, closureLin_single, one_smul,
      pushMap_eq_proj_of_id hF x v z hI, show ClosedSkein.mk x v z (hE.push D) =
        ClosedSkein.proj F x v z (Finsupp.single (Quot.mk _ (hE.push D)) 1) from rfl, hpush]
    simp only [hu]
  have := DFunLike.congr_fun key a
  rw [LinearMap.compMultilinearMap_apply, htoN] at this
  exact this

end Homfly
