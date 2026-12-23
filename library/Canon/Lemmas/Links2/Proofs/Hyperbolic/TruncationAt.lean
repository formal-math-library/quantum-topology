/-
Truncations of a hyperbolic 3-manifold at some of its cusps.
-/
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HoroballSystems
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.CuspEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledCover
import Canon.Published2.Cusp.TruncationAt

/-!
# Truncation at some of the cusps

The official `Published2.Cusp.truncationAt` deletes from a complete hyperbolic 3-manifold the open
horoball neighbourhoods of some of its cusps. The proof of the theorem on hyperbolic Dehn filling
deletes the closed ones from the orbit space, with `Canon.lowerRegion`, so that what is left is
open: it is the interior of the official truncation.

## Main results

* `Published2.Links.CuspTruncation.preimage_lowerRegion`: the two truncations.
* `Published2.Links.CuspTruncation.exists_lowerRegion`: every official truncation arises.
-/

noncomputable section

open Hyperbolic Set Topology
open scoped MatrixGroups

namespace Published2.Links.CuspTruncation

section Ends

variable {ι M : Type*} {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3} {e : ι → Canon.Torus → M}
  {η : ι → ℝ} {E : ι → Canon.Torus × ℝ → MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3}

/-- The vectors that wind the torus of a cusp are independent. -/
theorem linearIndependent_of_isCuspEnds (hE : Canon.IsCuspEnds g h a b j e η E) (i : ι) :
    LinearIndependent ℝ ![a i, b i] := by
  have key (s t : ℝ) (hst : s * a i + t * b i = 0) :
      Circle.exp (2 * Real.pi * s) = 1 ∧ Circle.exp (2 * Real.pi * t) = 1 := by
    let p : Canon.UpperHalfSpace3 := ⟨0, h i, (hE.eta_pos i).trans (hE.eta_lt i)⟩
    have h1 := (hE.apply_eq i s t p (hE.eta_lt i) hst.symm).trans
      (hE.apply_eq i 0 0 p (hE.eta_lt i) (by simp [p])).symm
    have h2 := @hE.isOpenEmbedding.injective ⟨i, _, hE.eta_lt i⟩ ⟨i, _, hE.eta_lt i⟩ h1
    simpa using h2
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  simp only [Complex.real_smul] at hst
  have h1 (x : ℝ) := key (x * s) (x * t) (by
    push_cast
    linear_combination (x : ℂ) * hst)
  have h2 (u : ℝ) (hu : ∀ x : ℝ, Circle.exp (2 * Real.pi * (x * u)) = 1) : u = 0 := by
    by_contra h0
    have h3 := hu (1 / (2 * u))
    rw [show 2 * Real.pi * (1 / (2 * u) * u) = Real.pi by field_simp] at h3
    have h4 := congrArg Subtype.val h3
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h4
  exact ⟨h2 s fun x => (h1 x).1, h2 t fun x => (h1 x).2⟩

/-- The part of an end above a height is the image of the closed horoball. -/
theorem image_setOf_le (hE : Canon.IsCuspEnds g h a b j e η E) (i : ι) :
    E i '' {p | h i ≤ p.2} =
      Quotient.mk (MulAction.orbitRel Γ Canon.UpperHalfSpace3) ''
        ((fun p => g i • p) '' {p : Canon.UpperHalfSpace3 | h i ≤ p.height}) := by
  rw [image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨⟨z, w⟩, t⟩, ht, rfl⟩
    change h i ≤ t at ht
    obtain ⟨⟨s, u⟩, hv⟩ := Canon.UpperHalfSpace3.Gaussian.isOpenQuotientMap_torusExp.surjective
      (z, w)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hv
    exact ⟨⟨s * a i + u * b i, t, ((hE.eta_pos i).trans (hE.eta_lt i)).trans_le ht⟩, ht,
      (hE.apply_eq i _ _ _ ((hE.eta_lt i).trans_le ht) rfl).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    let B := basisOfLinearIndependentOfCardEqFinrank (linearIndependent_of_isCuspEnds hE i)
      (by simp [Complex.finrank_real_complex])
    have hB : ⇑B = ![a i, b i] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    refine ⟨((Circle.exp (2 * Real.pi * B.repr p.base 0),
      Circle.exp (2 * Real.pi * B.repr p.base 1)), p.height), hp,
      hE.apply_eq i _ _ p ((hE.eta_lt i).trans_le hp) ?_⟩
    conv_lhs => rw [← B.sum_repr p.base]
    simp [Fin.sum_univ_two, hB, Complex.real_smul]

end Ends

variable {X M : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ} {a b : Fin k → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : Fin k → Canon.Torus → M} {η : Fin k → ℝ}
  {E : Fin k → Canon.Torus × ℝ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}

/-- The closed neighbourhoods of a cusp agree. -/
theorem preimage_image_setOf_le (hE : Canon.IsCuspEnds g h a b j e η E) (i : Fin k) :
    S.otherHomeomorph ⁻¹' (E i '' {p | h i ≤ p.2}) =
      S.proj '' closedHoroball
        (g i * dilationMatrix (h i) ((hE.eta_pos i).trans (hE.eta_lt i))) := by
  have h1 : (fun p => g i • p) '' {p : Canon.UpperHalfSpace3 | h i ≤ p.height} =
      UpperHalfSpace.toOther '' ((fun p => g i • p) '' {p : UpperHalfSpace | h i ≤ p.t}) := by
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
      exact ⟨p, hq, UpperHalfSpace.toOther_smul _ p⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.toOther, hp, (UpperHalfSpace.toOther_smul _ p).symm⟩
  rw [image_setOf_le hE, closedHoroball_mul_dilationMatrix, h1,
    ← S.otherHomeomorph.preimage_image (S.proj '' _)]
  simp only [image_image, CompleteStructure.otherHomeomorph_proj]

/-- **Truncation at some of the cusps**: what the proof leaves of the orbit space when it deletes
the closed horoballs of the cusps in a set `F` is the interior of the official truncation at these
cusps, for all sets `F` of cusps and for all systems of horoballs. -/
theorem preimage_lowerRegion (hE : Canon.IsCuspEnds g h a b j e η E) {B : S.CuspBasis k}
    (hg : B.IsHoroballSystem fun i =>
      g i * dilationMatrix (h i) ((hE.eta_pos i).trans (hE.eta_lt i))) (F : Set (Fin k)) :
    S.otherHomeomorph ⁻¹' Canon.lowerRegion F h E =
      interior (Published2.Cusp.truncationAt S hg F) := by
  have hcl (i : Fin k) : closure (S.horoballNeighbourhood hg i) =
      S.otherHomeomorph ⁻¹' (E i '' {p | h i ≤ p.2}) := by
    rw [preimage_image_setOf_le hE]
    refine Subset.antisymm (closure_minimal (image_mono ?_) ?_) ?_
    · exact image_mono fun p (hp : 1 < p.t) => hp.le
    · rw [← preimage_image_setOf_le hE]
      exact (hE.isClosed_image i _ (hE.eta_lt i)).preimage S.otherHomeomorph.continuous
    · have := closure_image_smul_setOf_one_lt_t
        (g i * dilationMatrix (h i) ((hE.eta_pos i).trans (hE.eta_lt i)))
      exact (image_mono this.ge).trans (image_closure_subset_closure_image S.proj_continuous)
  rw [Published2.Cusp.truncationAt, interior_compl, (toFinite F).closure_biUnion,
    Canon.lowerRegion, preimage_compl, preimage_iUnion₂]
  simp only [hcl]

/-- **Every official truncation arises in the proof**: for every official system of horoballs there
are parametrisations of the cusps such that, for all sets `F` of cusps, the proof's truncation at
`F` is the interior of the official one. -/
theorem exists_lowerRegion {B : S.CuspBasis k} (hg : B.IsHoroballSystem g) :
    ∃ (h : Fin k → ℝ)
      (E : Fin k → Canon.Torus × ℝ →
        MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3),
      ∀ F : Set (Fin k), S.otherHomeomorph ⁻¹' Canon.lowerRegion F h E =
        interior (Published2.Cusp.truncationAt S hg F) := by
  obtain ⟨c, hc, hc1, α, β, hC⟩ := HoroballSystem.isHoroballSystem_iff.1 hg
  obtain ⟨M₀, e₀, H₀, -, -, -⟩ :=
    hC.exists_isHoroballTruncationBy (fun _ => c⁻¹) fun _ => (one_lt_inv₀ hc).2 hc1
  obtain ⟨η, E, hE⟩ := H₀.exists_cuspEnds
  have h1 (hc' : 0 < c⁻¹) (i : Fin k) :
      g i * dilationMatrix c hc * dilationMatrix c⁻¹ hc' = g i := by
    rw [mul_assoc, HoroballSystem.dilationMatrix_mul]
    simp only [mul_inv_cancel₀ hc.ne', HoroballSystem.dilationMatrix_one, mul_one]
  refine ⟨_, E, fun F => (preimage_lowerRegion hE (B := B) ?_ F).trans ?_⟩
  · simpa only [h1] using hg
  · simp only [Published2.Cusp.truncationAt, CompleteStructure.horoballNeighbourhood, h1]

end Published2.Links.CuspTruncation

end
