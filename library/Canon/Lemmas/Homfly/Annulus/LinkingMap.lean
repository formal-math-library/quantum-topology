/-
Closed braids with parallel circles linked around them.
-/
import Canon.Lemmas.Braid.Cable.Relations
import Canon.Lemmas.Homfly.LinkingCircles
import Canon.Lemmas.Homfly.Satellite.UprightCompanion

/-!
# Linking parallel circles around the skein of the annulus

Decorate the first component of the closed linking word with an element of the skein of the
annulus and each of the others with one strand.  This is a linear map to the skein of space which
takes the closure of a braid on `m + 1` strands to that of the braid times the linking braid, and
the empty diagram to parallel circles.

## Main results

* `Homfly.Annulus.pushMap_linkingWord`: the map, for tubes around any framed link that is isotopic
  to the closed linking word.
* `Homfly.Annulus.exists_linkingMap`: its existence.
-/

noncomputable section

namespace Homfly.Annulus

open Set Function AnnulusLoop
open Braid (BraidGroup cableOffset cableOffset_add_le cableBraid strandPerm)
open scoped Manifold

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- Closures of trivial braids on one strand agree, however their number of strands is written. -/
theorem braidClosure_one_of_eq {k : ℕ} (h : k = 1) :
    braidClosure x v z (1 : BraidGroup k) = braidClosure x v z (1 : BraidGroup 1) := by
  subst h
  rfl

/-- **Parallel circles linked around an element of the skein of the annulus**, on any framed link
that is isotopic to the closed linking word. -/
theorem pushMap_linkingWord {j : ℕ} {w : List (Fin (j + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (j + 1) (FreeGroup.mk w) =
      BraidGroup.mk (j + 1) (FreeGroup.mk (linkingWord j)))
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) (j + 1)}
    {E : Fin (j + 1) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsTubularFamily K E)
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (j + 1)}
    (h₀ : Braid.IsClosedBraidFrom w id L₀)
    (hK : K.IsotopicB (Braid.upright L₀ (Braid.IsClosedBraid.isBraided ⟨id, h₀⟩))) :
    (ClosedSkein.pushMap hE.1 x v z).toLinearMap (fun _ => braidClosure x v z (1 : BraidGroup 1)) 0
        (ClosedSkein.mk x v z (ClosedLink.empty region)) = ClosedSkein.proj univ x v z
          (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
            (1 : BraidGroup j)) 1) ∧
      ∀ (m : ℕ) (β : BraidGroup (m + 1)),
        (ClosedSkein.pushMap hE.1 x v z).toLinearMap
            (fun _ => braidClosure x v z (1 : BraidGroup 1)) 0 (braidClosure x v z β) =
          ClosedSkein.proj univ x v z
            (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
              (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
                linkingBraid m j)) 1) := by
  have hπ : strandPerm w = 1 := by
    rw [Braid.strandPerm_eq_toPerm_inv, hw, ← Braid.strandPerm_eq_toPerm_inv,
      strandPerm_linkingWord]
  have main : ∀ (S : Fin (j + 1) → ℕ) {N : ℕ} (hN : ∑ a, S a = N)
      (_ : ∀ c : Fin j, S c.succ = 1) (g : BraidGroup (S 0)),
      (ClosedSkein.pushMap hE.1 x v z).toLinearMap
          (fun _ => braidClosure x v z (1 : BraidGroup 1)) 0 (braidClosure x v z g) =
        ClosedSkein.proj univ x v z
          (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
            (BraidGroup.shiftHom (cableOffset S (Equiv.refl _) 0) (cableOffset_add_le hN _ _) g *
              cableBraid S hN (linkingWord j) (Equiv.refl _))) 1) := by
    intro S N hN h1 g
    let a : ∀ c, MonoidAlgebra R (BraidGroup (S c)) :=
      Fin.cases (MonoidAlgebra.single g 1) fun _ => MonoidAlgebra.single 1 1
    have key := exists_pushMap_closureLin_of_isotopicB_upright x v z hE h₀ hK S
      (fun c => by rw [hπ]; rfl) hN a
    rw [Braid.cableBraid_eq_of_mk_eq S hN hw] at key
    have harg : update (fun _ => braidClosure x v z (1 : BraidGroup 1)) 0 (braidClosure x v z g) =
        fun c => closureLin x v z _ (a c) := by
      funext c
      induction c using Fin.cases with
      | zero => simp [a, closureLin_single]
      | succ i =>
        rw [update_of_ne (Fin.succ_ne_zero i)]
        simpa [a, closureLin_single] using (braidClosure_one_of_eq x v z (h1 i)).symm
    have hprod : (List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom R R
        (BraidGroup.shiftHom (cableOffset S (Equiv.refl _) c) (cableOffset_add_le hN _ _))
          (a c)).prod = MonoidAlgebra.single (BraidGroup.shiftHom (cableOffset S (Equiv.refl _) 0)
            (cableOffset_add_le hN _ _) g) 1 := by
      rw [List.ofFn_succ, List.prod_cons, List.prod_eq_one (fun y hy => ?_), mul_one]
      · simp [a]
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        simp [a, MonoidAlgebra.one_def]
    rw [MultilinearMap.toLinearMap_apply, harg]
    refine key.trans ?_
    simp only [id] at hprod ⊢
    rw [hprod, MonoidAlgebra.single_mul_single, one_mul, closureLin_single, one_smul]
    exact pushMap_eq_proj_of_id (fun _ _ _ => by simp) x v z isEmbeddingFamily_id_univ _
  refine ⟨?_, fun m β => ?_⟩
  · have h := main (circleSizes j) (sum_circleSizes j) (fun c => by simp [circleSizes])
      (1 : BraidGroup (circleSizes j 0))
    rw [map_one, one_mul, cableBraid_linkingWord_empty] at h
    rw [← braidClosure_zero]
    exact h
  · have h := main (linkingSizes m j) (sum_linkingSizes m j) (fun c => by simp [linkingSizes]) β
    rw [cableBraid_linkingWord] at h
    refine h.trans ?_
    have e : ∀ (h₁ : cableOffset (linkingSizes m j) (Equiv.refl _) 0 + (m + 1) ≤ m + j + 1),
        BraidGroup.shiftHom (cableOffset (linkingSizes m j) (Equiv.refl _) 0) h₁ β =
          SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β := fun h₁ => by
      refine DFunLike.congr_fun (BraidGroup.hom_ext (fun i => ?_)) β
      rw [BraidGroup.shiftHom_σ, SkeinAlgebra.castBraid, BraidGroup.lift_σ]
      exact congrArg BraidGroup.σ (Fin.ext (by simp [cableOffset]))
    exact congrArg (fun b => ClosedSkein.proj univ x v z (Finsupp.single (AnnulusLoop.braidClass _
      (b * linkingBraid m j)) 1)) (e _)

/-- **Parallel circles linked around an element of the skein of the annulus.** -/
theorem exists_linkingMap (j : ℕ) :
    ∃ G : ClosedSkein region x v z →ₗ[R] ClosedSkein univ x v z,
      G (ClosedSkein.mk x v z (ClosedLink.empty region)) = ClosedSkein.proj univ x v z
          (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
            (1 : BraidGroup j)) 1) ∧
      ∀ (m : ℕ) (β : BraidGroup (m + 1)),
        G (braidClosure x v z β) = ClosedSkein.proj univ x v z
          (Finsupp.single (AnnulusLoop.braidClass (F := univ) (fun _ _ _ => by simp)
            (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β *
              linkingBraid m j)) 1) := by
  have hf : ∀ k : Fin (j + 1), ∃! c : Fin (j + 1),
      (strandPerm (linkingWord j)).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => by
      rw [strandPerm_linkingWord] at hc
      exact Equiv.Perm.sameCycle_one.1 hc⟩
  have h₀ := Braid.ClosedBraid.isClosedBraidFrom_closedBraid (linkingWord j) id hf
  obtain ⟨E, hE⟩ := exists_isTubularFamily (Braid.upright _
    (Braid.IsClosedBraid.isBraided ⟨id, h₀⟩))
  exact ⟨_, pushMap_linkingWord x v z rfl hE h₀ (Knot.FramedLink.IsotopicB.refl _)⟩

end Homfly.Annulus
