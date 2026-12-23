/-
Smooth families of long manifolds with cuts in one Euclidean space.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Graphs
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SmoothCuts
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Published2.LongManifold.BoundedCuts

/-!
# Smooth families of long manifolds with cuts in one Euclidean space

In the proofs a smooth family of long manifolds with cuts in `ℝ^q × ℝ` is a function from the
extended simplex to manifolds with values and chains of cuts.  Officially it is the graph of the
tangential structure of the family, together with the cuts.  For the manifolds with a tangential
structure `θ` the graph and the cuts of a family determine it, and every official family arises, so
that the two simplicial spaces of long manifolds with cuts in `ℝ^q × ℝ` are isomorphic.

## Main definitions

* `Published2.Links.LongManifold.ofSmoothCuts`: the official family of a smooth family with cuts.

## Main results

* `Published2.Links.LongManifold.ofSmoothCuts_bijective`
* `Published2.Links.LongManifold.smoothCutsIso`
-/

open CategoryTheory CobordismProgram CobordismProgram.CutsResolution
  CobordismProgram.Smoothing CobordismProgram.Stages CobordismProgram.Submanifolds HigherBord Set

namespace Published2.Links.LongManifold

open Published2.LongManifold (BoundedCuts)

variable {d l p q : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The official family of long manifolds with cuts of a smooth family with cuts of the proofs: the
graph of the tangential structure, with the same cuts. -/
def ofSmoothCuts {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) :
    BoundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q p l where
  graph := valueGraph fun s ↦ (v s).2
  isFamily := isStructuredFamily_valueGraph (B := ∅)
    ⟨isMember_longClass_empty_iff.2 hv.1.2.2.2, hv.2.2⟩
  cut i s := (v s).1 i
  isSmooth_cut := hv.2.1
  monotone_cut _ _ h s := (hv.1.2.2.1 s).1 h
  isOpen_cut_eq := hv.1.2.1
  isTransverseAt i _ hz hzi := regular_valueGraph_of_isSmoothCuts hv i hz hzi
  coordinate_eq_zero := by
    rintro z ⟨e, s, y, w, -, rfl⟩ i hi
    exact dif_neg (Nat.not_lt.2 hi)

/-- **Smooth families of long manifolds with cuts.**  Over an extended simplex the smooth families
of the proofs, of long manifolds in `ℝ^q × ℝ` with a tangential structure `θ` and `p + 1` cuts,
correspond to the official ones. -/
theorem ofSmoothCuts_bijective :
    Function.Bijective fun v : {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1)) //
      IsSmoothCuts (kind θ (q + 1)) d p v} ↦ ofSmoothCuts v.2 := by
  refine ⟨fun v v' h ↦ Subtype.ext (isSmoothCuts_ext v.2 v'.2 (fun s ↦ funext fun i ↦ ?_) ?_),
    fun W ↦ ?_⟩
  · exact congrArg (fun W ↦ W.cut i s) h
  · exact congrArg (fun W ↦ W.graph) h
  · obtain ⟨M, f, hM, hf, hG⟩ := W.isFamily.exists_isFamily_of_support isOpen_univ
      W.coordinate_eq_zero
    obtain ⟨μ, hμ, hμG⟩ := exists_valueGraph_eq hM hf
    rw [hG] at hμG
    refine ⟨⟨fun s ↦ (fun i ↦ W.cut i s, μ s), ⟨continuous_pi W.continuous_cut, W.isOpen_cut_eq,
      fun s ↦ ⟨fun _ _ h ↦ W.monotone_cut h s, fun i ↦ ?_⟩, hμ.1.1⟩, W.isSmooth_cut, hμ.2⟩,
      BoundedCuts.ext hμG rfl⟩
    refine (isRegularAt_iff_valueGraph hμ.1.1.1 _ _).2 fun z hz hs hb ↦ ?_
    rw [hμG] at hz ⊢
    exact W.isTransverseAt i z hz ((show z.1.1.2.1 0 = W.cut i s from hb).trans (by rw [← hs]; rfl))

/-- **The simplicial space of long manifolds with cuts.**  The simplicial space of smooth families
of long manifolds with a tangential structure `θ` and chains of cuts in `ℝ^q × ℝ` in the proofs is
isomorphic to the official one, by the graphs of the tangential structures. -/
noncomputable def smoothCutsIso (θ : C(X, TopCat.infiniteGrassmannian d)) (q : ℕ) :
    smoothCuts (kind θ (q + 1)) d ≅ (Functor.pi' fun _ : Fin 1 ↦ 𝟭 SimplexCategory).op ⋙
      Published2.LongManifold.boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d q :=
  NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun L ↦ (Equiv.ofBijective _ (ofSmoothCuts_bijective (θ := θ) (q := q))).toIso)
      fun f ↦ by
        ext v
        exact BoundedCuts.ext (valueGraph_comp (fun s ↦ (v.1 s).2) f.unop.toOrderHom) rfl)
    fun _ ↦ rfl

end Published2.Links.LongManifold
