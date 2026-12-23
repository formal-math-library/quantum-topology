/-
The concordance classes of knots form an abelian group under connected sum.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.ConcordanceConnectedSum
import Canon.Lemmas.Knot.ConcordanceSum
import Canon.Lemmas.Knot.ConnectedSumAssoc
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The group of concordance classes

The connected sum of knots of the 3-sphere induces an operation on concordance classes
(`Knot.IsSphereConnectedSum.concordant`), and with it the classes form an abelian group: the
class of the unknot is the zero and the class of the reversed mirror image is the negative.

* `Knot.exists_addCommGroup_concordant`: there is an abelian group `G` with a surjection `c` from
  the knots of the 3-sphere whose fibres are the concordance classes and which sends every
  connected sum to the sum.
-/

open scoped Manifold
open Metric

namespace Knot

/-- **The concordance classes form an abelian group under connected sum.**  There are an abelian
group `G` and a surjective map `c` from the knots of the 3-sphere to `G` such that two knots have
the same image exactly when they are concordant, every connected sum of `K₁` and `K₂` is sent to
`c K₁ + c K₂`, the unknot is sent to `0`, and the reversed mirror image of a knot of `ℝ³` is sent
to the negative of the image of the knot. -/
theorem exists_addCommGroup_concordant :
    ∃ (G : Type) (_ : AddCommGroup G)
      (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
      Function.Surjective c ∧ (∀ K K', c K = c K' ↔ Concordant K K') ∧
        (∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K → c K = c K₁ + c K₂) ∧
        c unknot.toSphere = 0 ∧
        ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          c k.mirror.reverse.toSphere = -c k.toSphere := by
  classical
  let s : Setoid (Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :=
    ⟨Concordant, concordant_equivalence⟩
  -- the laws of the connected sum in the 3-sphere
  have hex : ∀ K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ K, IsSphereConnectedSum K₁ K₂ K := by
    intro K₁ K₂
    obtain ⟨k₁, i₁⟩ := K₁.exists_isotopic_toSphere
    obtain ⟨k₂, i₂⟩ := K₂.exists_isotopic_toSphere
    obtain ⟨k, hk⟩ := exists_isConnectedSum k₁ k₂
    exact ⟨k.toSphere, k₁, k₂, k, i₁, i₂, Link.IsotopicB.refl _, hk⟩
  have hcomm : ∀ {A B S : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      IsSphereConnectedSum A B S → IsSphereConnectedSum B A S := by
    rintro A B S ⟨x₁, x₂, x, j₁, j₂, j, hx⟩
    exact ⟨x₂, x₁, x, j₂, j₁, j, hx.comm⟩
  have hassoc : ∀ {K₁ K₂ K₃ A K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      IsSphereConnectedSum K₁ K₂ A → IsSphereConnectedSum A K₃ K →
        ∃ B, IsSphereConnectedSum K₂ K₃ B ∧ IsSphereConnectedSum K₁ B K := by
    rintro K₁ K₂ K₃ A K ⟨k₁, k₂, a, i₁, i₂, ia, hs⟩ ⟨a', k₃, k, ia', i₃, i, hs'⟩
    have haa : a.IsotopicB a' := Link.isotopic_toSphere_iff.1 (ia.symm.trans ia')
    have hs'' : IsConnectedSum a k₃ k :=
      hs'.congr haa.symm (Link.IsotopicB.refl k₃) (Link.IsotopicB.refl k)
    obtain ⟨b, hb, hk⟩ := hs.assoc hs''
    exact ⟨b.toSphere, ⟨k₂, k₃, b, i₂, i₃, Link.IsotopicB.refl _, hb⟩,
      ⟨k₁, b, k, i₁, Link.IsotopicB.refl _, i, hk⟩⟩
  have hunit : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsSphereConnectedSum unknot.toSphere K K := by
    intro K
    obtain ⟨k, i⟩ := K.exists_isotopic_toSphere
    exact ⟨unknot, k, k, Link.IsotopicB.refl _, i, i, isConnectedSum_unknot_left k⟩
  -- the operation on classes
  let sum : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    fun K₁ K₂ => Classical.choose (hex K₁ K₂)
  have hsum : ∀ K₁ K₂, IsSphereConnectedSum K₁ K₂ (sum K₁ K₂) := fun K₁ K₂ =>
    Classical.choose_spec (hex K₁ K₂)
  let add : Quotient s → Quotient s → Quotient s :=
    Quotient.map₂ sum fun a₁ a₂ ha b₁ b₂ hb =>
      IsSphereConnectedSum.concordant ha hb (hsum a₁ b₁) (hsum a₂ b₂)
  have hadd : ∀ K₁ K₂ K, IsSphereConnectedSum K₁ K₂ K →
      (Quotient.mk s K : Quotient s) = add (Quotient.mk s K₁) (Quotient.mk s K₂) :=
    fun K₁ K₂ K h => Quotient.sound
      (IsSphereConnectedSum.concordant (Concordant.refl K₁) (Concordant.refl K₂) h (hsum K₁ K₂))
  let : Add (Quotient s) := ⟨add⟩
  let : Zero (Quotient s) := ⟨Quotient.mk s unknot.toSphere⟩
  have hrev : ∀ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (Quotient.mk s k.mirror.reverse.toSphere : Quotient s) + Quotient.mk s k.toSphere = 0 := by
    intro k
    obtain ⟨J, hJ⟩ := exists_isConnectedSum k k.mirror.reverse
    have h1 : IsSphereConnectedSum k.mirror.reverse.toSphere k.toSphere J.toSphere :=
      hcomm ⟨k, k.mirror.reverse, J, Link.IsotopicB.refl _, Link.IsotopicB.refl _,
        Link.IsotopicB.refl _, hJ⟩
    exact (hadd _ _ _ h1).symm.trans
      (Quotient.sound hJ.concordant_unknot_of_mirror_reverse.toSphere)
  have hinv : ∀ x : Quotient s, ∃ y : Quotient s, y + x = 0 := by
    intro x
    induction x using Quotient.inductionOn with
    | _ K =>
      obtain ⟨k, ik⟩ := K.exists_isotopic_toSphere
      refine ⟨Quotient.mk s k.mirror.reverse.toSphere, ?_⟩
      have h2 : (Quotient.mk s K : Quotient s) = Quotient.mk s k.toSphere :=
        Quotient.sound ik.concordant
      rw [h2]
      exact hrev k
  let : Neg (Quotient s) := ⟨fun x => Classical.choose (hinv x)⟩
  have hneg : ∀ x : Quotient s, -x + x = 0 := fun x => Classical.choose_spec (hinv x)
  have hassoc' : ∀ a b c : Quotient s, a + b + c = a + (b + c) := by
    intro a b c
    induction a using Quotient.inductionOn with
    | _ K₁ =>
      induction b using Quotient.inductionOn with
      | _ K₂ =>
        induction c using Quotient.inductionOn with
        | _ K₃ =>
          obtain ⟨B, hB, hK⟩ := hassoc (hsum K₁ K₂) (hsum (sum K₁ K₂) K₃)
          have e1 : (Quotient.mk s K₁ : Quotient s) + Quotient.mk s K₂ + Quotient.mk s K₃ =
              Quotient.mk s (sum (sum K₁ K₂) K₃) := rfl
          rw [e1, hadd _ _ _ hK, hadd _ _ _ hB]
          rfl
  have hzero : ∀ a : Quotient s, 0 + a = a := by
    intro a
    induction a using Quotient.inductionOn with
    | _ K => exact (hadd _ _ _ (hunit K)).symm
  have hcomm' : ∀ a b : Quotient s, a + b = b + a := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ K₁ =>
      induction b using Quotient.inductionOn with
      | _ K₂ => exact (hadd _ _ _ (hcomm (hsum K₂ K₁))).symm
  let G : AddGroup (Quotient s) := AddGroup.ofLeftAxioms hassoc' hzero hneg
  refine ⟨Quotient s, { G with add_comm := hcomm' }, Quotient.mk s, Quotient.mk_surjective,
    fun K K' => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩, hadd, rfl, fun k => ?_⟩
  exact eq_neg_of_add_eq_zero_left (hrev k)

end Knot
