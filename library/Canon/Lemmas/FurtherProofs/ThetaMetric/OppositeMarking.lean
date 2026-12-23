import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.FurtherProofs.ThetaMetric.Marking
import Canon.Lemmas.WittenVolume.CycleSign

/-!
# Markings opposite to the orientation

The fundamental class of a marked surface is the chain of the relator up to a sign.  An automorphism
of the surface group that exchanges the two generators of each handle changes the sign, so every
oriented surface has a marking opposite to its orientation.

## Main definitions and results

* `ThetaMetric.reverseHandles`: the automorphism.
* `ThetaMetric.exists_isOppositeMarking`
-/

open Goldman
open scoped Manifold ContDiff commutatorElement

namespace ThetaMetric

variable {g : ℕ}

/-- **The value of a product of two characters on the relator** is their intersection number. -/
theorem handleSum_mul_characters {Γ : Type*} [Group Γ] (a b : Fin g → Γ)
    (h k : Γ →* Multiplicative ℤ) :
    handleSum a b (fun x y => ((h x).toAdd * (k y).toAdd : ℝ)) =
      ∑ i, ((h (a i)).toAdd * (k (b i)).toAdd - (h (b i)).toAdd * (k (a i)).toAdd : ℝ) := by
  have h1 : ∀ n, h (commutatorPrefix a b n) = 1 := fun n => by
    rw [commutatorPrefix, map_list_prod, List.map_take, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
    simp [commutatorElement_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_inv, h1, toAdd_mul, toAdd_inv, toAdd_one]
  push_cast
  ring

/-- The endomorphism of the surface group that exchanges the two generators of a handle and reverses
the order of the handles. -/
noncomputable def reverseHandles (g : ℕ) : SurfaceGroup g →* SurfaceGroup g :=
  PresentedGroup.toGroup (f := Sum.elim (fun i => surfaceB g i.rev) fun i => surfaceA g i.rev) (by
    rintro _ rfl
    have h : (List.ofFn fun i : Fin g => ⁅surfaceB g i.rev, surfaceA g i.rev⁆) =
        ((List.ofFn fun i => ⁅surfaceA g i, surfaceB g i⁆).map (·⁻¹)).reverse := by
      refine List.ext_getElem (by simp) fun i _ _ => ?_
      simp [Fin.rev, Nat.sub_sub, Nat.add_comm]
    have h1 := commutatorPrefix_surface (g := g)
    rw [commutatorPrefix_self] at h1
    simp only [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      map_commutatorElement, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    rw [h, ← List.prod_inv_reverse, h1, inv_one])

/-- The images of the first generators. -/
@[simp]
theorem reverseHandles_surfaceA (i : Fin g) :
    reverseHandles g (surfaceA g i) = surfaceB g i.rev :=
  PresentedGroup.toGroup.of _

/-- The images of the second generators. -/
@[simp]
theorem reverseHandles_surfaceB (i : Fin g) :
    reverseHandles g (surfaceB g i) = surfaceA g i.rev :=
  PresentedGroup.toGroup.of _

/-- The endomorphism is an involution. -/
theorem reverseHandles_comp_self : (reverseHandles g).comp (reverseHandles g) = MonoidHom.id _ := by
  refine PresentedGroup.ext fun i => ?_
  rcases i with i | i
  · exact (congrArg (reverseHandles g) (reverseHandles_surfaceA i)).trans (by simp [surfaceA])
  · exact (congrArg (reverseHandles g) (reverseHandles_surfaceB i)).trans (by simp [surfaceB])

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (x : S)

/-- **A surface has a marking opposite to its orientation.** -/
theorem exists_isOppositeMarking (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) :
    ∃ e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g, IsOppositeMarking oS e := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulOpposite_mulEquiv hS x
  obtain ⟨s, hs, he⟩ := exists_sign_linearCombination_eq_handleSum oS hS hg e
  let σ : SurfaceGroup g ≃* SurfaceGroup g := (reverseHandles g).toMulEquiv (reverseHandles g)
    reverseHandles_comp_self reverseHandles_comp_self
  obtain ⟨s', hs', he'⟩ := exists_sign_linearCombination_eq_handleSum oS hS hg (e.trans σ)
  by_cases hc : ∃ c, IsFundamentalGroupCycle oS x c
  swap
  · exact ⟨e, fun c h => absurd ⟨c, h⟩ hc⟩
  obtain ⟨c, hc⟩ := hc
  -- two characters that meet once
  have hrel : ∀ v : Fin g ⊕ Fin g → Multiplicative ℤ,
      ∀ w ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
        FreeGroup.lift v w = 1 := by
    rintro v w rfl
    simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  let i₀ : Fin g := ⟨0, hg⟩
  let h : SurfaceGroup g →* Multiplicative ℤ :=
    PresentedGroup.toGroup (hrel (Pi.mulSingle (Sum.inl i₀) (Multiplicative.ofAdd 1)))
  let k : SurfaceGroup g →* Multiplicative ℤ :=
    PresentedGroup.toGroup (hrel (Pi.mulSingle (Sum.inr i₀) (Multiplicative.ofAdd 1)))
  let F : Fin g → ℝ := fun i => (h (surfaceA g i)).toAdd * (k (surfaceB g i)).toAdd -
    (h (surfaceB g i)).toAdd * (k (surfaceA g i)).toAdd
  have hF : ∑ i, F i = 1 := by
    have hh : ∀ i, h (surfaceB g i) = 1 ∧ h (surfaceA g i₀) = Multiplicative.ofAdd 1 ∧
        (i ≠ i₀ → h (surfaceA g i) = 1) ∧ k (surfaceB g i₀) = Multiplicative.ofAdd 1 := fun i => by
      refine ⟨?_, ?_, fun hi => ?_, ?_⟩ <;>
      exact (PresentedGroup.toGroup.of _).trans (by simp_all)
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [F, hh i, hi]) (by simp)]
    simp [F, hh i₀]
  have hf : ∀ a b d, ((h (e b)).toAdd * (k (e d)).toAdd +
      (h (e a)).toAdd * (k (e (b * d))).toAdd : ℝ) =
        (h (e (a * b))).toAdd * (k (e d)).toAdd + (h (e a)).toAdd * (k (e b)).toAdd := by
    intro a b d
    simp only [map_mul, toAdd_mul, Int.cast_add]
    ring
  have hf1 : ((h (e 1)).toAdd * (k (e 1)).toAdd : ℝ) = 0 := by
    rw [map_one, map_one, toAdd_one, Int.cast_zero, zero_mul]
  have h1 := he c hc (fun a b => ((h (e a)).toAdd * (k (e b)).toAdd : ℝ)) hf hf1
  rw [he' c hc (fun a b => ((h (e a)).toAdd * (k (e b)).toAdd : ℝ)) hf hf1] at h1
  simp only [MulEquiv.apply_symm_apply, handleSum_mul_characters] at h1
  have h2 : ∑ i : Fin g, F i.rev = 1 := (Equiv.sum_comp Fin.revPerm F).trans hF
  have h3 := handleSum_mul_characters (surfaceA g) (surfaceB g) (h.comp (reverseHandles g))
    (k.comp (reverseHandles g))
  have h4 : ∀ a, e ((e.trans σ).symm a) = reverseHandles g a := fun a =>
    e.apply_symm_apply (reverseHandles g a)
  simp only [MonoidHom.comp_apply, reverseHandles_surfaceA, reverseHandles_surfaceB] at h3
  simp only [h4] at h1
  have h5 : s' * -∑ i : Fin g, F i.rev = s * ∑ i, F i := by
    rw [← Finset.sum_neg_distrib, ← h1, h3]
    simp only [F, neg_sub]
  rw [h2, hF] at h5
  rcases hs with rfl | rfl
  · refine ⟨e.trans σ, fun c hc f hf hf1 => ?_⟩
    rw [he' c hc f hf hf1, show s' = -1 by linarith, neg_one_mul]
  · exact ⟨e, fun c hc f hf hf1 => by rw [he c hc f hf hf1, neg_one_mul]⟩

end ThetaMetric
