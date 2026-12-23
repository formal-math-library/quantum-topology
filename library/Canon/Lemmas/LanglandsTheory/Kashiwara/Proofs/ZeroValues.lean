import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.SurjectionConservative
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Closed
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.FibreValue

/-!
# Crystals acyclic over a locus

A crystal that is acyclic at every dg point over a set of points has zero values over it, so
Kashiwara's theorem applies to crystals whose support is detected by homology.

## Main results

* `LanglandsTheory.Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes`;
* `LanglandsTheory.Kashiwara.CutOut.nonempty_iso_of_forall_homologyVanishes`: two crystals acyclic
  over the open locus with equivalent restrictions to the closed one are equivalent.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **A crystal acyclic at the dg points over a set has zero values over it.** -/
theorem mem_zeroCrystals_of_forall_homologyVanishes {W : ClassicalPrestack k} {O : Set W.obj}
    (N : (QCoh (ClassicalPrestack.deRham W) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (n : ℤ) a,
      ((valueTuple (ClassicalPrestack.deRham W) N y).obj a).toDGModule.HomologyVanishes n) :
    N ∈ zeroCrystals W O := fun b hb =>
  ⟨(dgPoints.algebra (ClassicalPrestack.deRham W)).app _ b, _,
    isZeroVertex_app_iso (moduleFibreIso _).symm
      (isZeroVertex_of_forall_homologyVanishes
        (x := (underlyingEvaluation (ClassicalPrestack.deRham W) b).app _ N)
        fun a n => h b hb n a),
    moduleFibreIso_inv_underlyingEvaluation N b⟩

variable {Z W : ClassicalPrestack k} {S O : Set W.obj}

/-- **Crystals supported in a cut-out locus are determined by their restrictions to it**, support
being read on homology at dg points over the open locus. -/
theorem CutOut.nonempty_iso_of_forall_homologyVanishes (h : CutOut W S O)
    (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory) (hS : ∀ z, IsReduced (Z.p.obj z) → G.obj z ∈ S)
    (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') →
      Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
    (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))
    {M N : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    (hM : ∀ y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (n : ℤ) a,
      ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj a).toDGModule.HomologyVanishes n)
    (hN : ∀ y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (n : ℤ) a,
      ((valueTuple (ClassicalPrestack.deRham W) N.as.as y).obj a).toDGModule.HomologyVanishes n)
    (e : (sheafPullback (ClassicalPrestack.deRhamMap G)).obj M ≅
      (sheafPullback (ClassicalPrestack.deRhamMap G)).obj N) : Nonempty (M ≅ N) :=
  h.nonempty_iso_of_zeroValues G hS hff hcov (mem_zeroCrystals_of_forall_homologyVanishes _ hM)
    (mem_zeroCrystals_of_forall_homologyVanishes _ hN) e

end LanglandsTheory.Kashiwara
