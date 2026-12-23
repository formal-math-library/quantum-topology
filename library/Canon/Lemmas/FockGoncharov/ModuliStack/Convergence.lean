/-
Framed local systems given by matrices that converge.
-/
import Canon.Lemmas.ComparisonTheorems.FramedModuli.Limit
import Canon.Lemmas.FockGoncharov.ModuliStack.MatrixWords

/-!
# Limits of framed local systems from limits of matrices

Framed local systems whose framed representations are given by matrices that converge have the
system given by the limit of these matrices as a limit.

## Main statement

* `FockGoncharov.PunctureGenerators.isLimit`: the limit of the systems.
-/

open ComparisonTheorems.FramedModuli Filter Matrix Topology
open scoped MatrixGroups

namespace FockGoncharov

universe u

variable {m g n : ℕ} {A : Type*} [CommRing A] {f : ℕ → A →+* ℂ} {f₀ : A →+* ℂ}

/-- Along homomorphisms that converge the images of an invertible matrix converge. -/
theorem tendsto_map_generalLinearGroup (hf : ∀ a, Tendsto (fun k => f k a) atTop (𝓝 (f₀ a)))
    (u : GL (Fin m) A) : Tendsto (fun k => GeneralLinearGroup.map (f k) u) atTop
      (𝓝 (GeneralLinearGroup.map f₀ u)) := by
  have h : ∀ v : GL (Fin m) A, Tendsto (fun k => (GeneralLinearGroup.map (f k) v).1) atTop
      (𝓝 (GeneralLinearGroup.map f₀ v).1) := fun v =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hf (v i j)
  refine Units.isInducing_embedProduct.tendsto_nhds_iff.2 ((h u).prodMk_nhds ?_)
  refine (MulOpposite.continuous_op.tendsto _).comp ?_
  simpa only [map_inv] using h u⁻¹

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)}
  [PathConnectedSpace ↥((P : Set M)ᶜ)]

/-- **Systems given by matrices that converge have the system given by the limit as a limit.** -/
theorem PunctureGenerators.isLimit (S : PunctureGenerators P x₀ g n) (y : FramedMatrices m g n A)
    (hf : ∀ a, Tendsto (fun k => f k a) atTop (𝓝 (f₀ a)))
    {Lseq : ℕ → FramedLocalSystem ℂ m P} {L : FramedLocalSystem ℂ m P}
    (hseq : ∀ k, S.Represents (Lseq k) (y.map (f k)).representation)
    (hL : S.Represents L (y.map f₀).representation) : FramedLocalSystem.IsLimit Lseq L := by
  have : Countable (FundamentalGroup ↥((P : Set M)ᶜ) x₀) := S.surjective_lift.countable
  choose s hs hsy using fun k => S.represents_iff.1 (hseq k)
  obtain ⟨r, hr, hry⟩ := S.represents_iff.1 hL
  refine (ComparisonTheorems.FramedModuli.isLimit_iff (D := S.toDiscs)
    (s := fun k => PunctureRepresentation.equivFramedRep (s k))
    (r := PunctureRepresentation.equivFramedRep r) hs hr).2 ?_
  refine (continuous_quotient_mk'.tendsto _).comp (tendsto_iff.2 ⟨fun c => ?_, fun p => ?_⟩)
  · show Tendsto (fun k => quotClass ((s k).hom c)) atTop (𝓝 (quotClass (r.hom c)))
    simp only [S.hom_eq_mk_word hry, S.hom_eq_mk_word (hsy _), FramedMatrices.word_map]
    exact (QuotientGroup.continuous_mk.tendsto _).comp
      (tendsto_map_generalLinearGroup hf (y.word (S.word c)))
  · show Tendsto (fun k => (s k).flag p) atTop (𝓝 (r.flag p))
    simp only [S.flag_eq_mk hry, S.flag_eq_mk (hsy _)]
    exact (QuotientGroup.continuous_mk.tendsto _).comp
      (tendsto_map_generalLinearGroup hf (y.h (S.index p)))

end FockGoncharov
