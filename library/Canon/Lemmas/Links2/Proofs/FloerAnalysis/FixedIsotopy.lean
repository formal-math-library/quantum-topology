/-
Ambient isotopies of the Floer proofs that fix a set, and the official ones.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Published2.AmbientIsotopy.Operations

/-!
# Ambient isotopies that fix a set

The proofs about isotopies of Heegaard circles use ambient isotopies of a manifold that fix the
points of a set `P` at all times, `FloerAnalysis.Isotopy.AmbientIsotopy I P`.  They are the official
ambient isotopies with this property, and the stationary one is the official constant isotopy.

## Main statements

* `Published2.Links.FixedIsotopy.equiv`, `Published2.Links.FixedIsotopy.equiv_refl`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FixedIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The ambient isotopies of the proofs that fix the set `P` are the official ambient isotopies
whose stages fix `P`, with the same diffeomorphism at every time. -/
def equiv (P : Set M) : _root_.FloerAnalysis.Isotopy.AmbientIsotopy I P ≃
    {F : AmbientIsotopy I M // ∀ t, ∀ x ∈ P, F.stage t x = x} where
  toFun A := ⟨{
    track :=
      { toFun := fun p => (p.1, A.map p.1 p.2)
        invFun := fun p => (p.1, (A.map p.1).symm p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        contMDiff_toFun := contMDiff_fst.prodMk A.contMDiff_map
        contMDiff_invFun := contMDiff_fst.prodMk A.contMDiff_symm }
    fst_track := fun _ => rfl
    track_zero := fun x => Prod.ext rfl (A.map_zero x) }, A.map_eq_self⟩
  invFun F :=
    { map := F.1.stage
      contMDiff_map := contMDiff_snd.comp F.1.track.contMDiff
      contMDiff_symm := contMDiff_snd.comp F.1.track.symm.contMDiff
      map_zero := fun x => congrArg Prod.snd (F.1.track_zero x)
      map_eq_self := F.2 }
  left_inv A := rfl
  right_inv F := by
    refine Subtype.ext (AmbientIsotopy.ext (Diffeomorph.ext fun p => ?_))
    exact (F.1.track_apply p.1 p.2).symm

/-- The official isotopy has at every time the diffeomorphism of the isotopy of the proofs. -/
theorem stage_equiv {P : Set M} (A : _root_.FloerAnalysis.Isotopy.AmbientIsotopy I P) (t : ℝ) :
    (equiv P A).1.stage t = A.map t := rfl

/-- The stationary isotopy of the proofs is the official constant isotopy. -/
theorem equiv_refl (P : Set M) :
    (equiv P (_root_.FloerAnalysis.Isotopy.AmbientIsotopy.refl (I := I))).1 =
      AmbientIsotopy.refl I M := rfl

end Published2.Links.FixedIsotopy
