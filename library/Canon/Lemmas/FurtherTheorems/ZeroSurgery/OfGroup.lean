/-
Path connected sets that carry the fundamental group of the space.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.InjectiveOnto

/-!
# Sets that carry the fundamental group

A path connected subset of a path connected space whose inclusion is bijective on fundamental
groups is an equivalence of fundamental groupoids into the space.

## Main results

* `FurtherTheorems.ZeroSurgery.isGroupoidEquiv_univ_of_bijective`
-/

open Set Topology unitInterval Function FarFloer.FibredDetection

namespace FurtherTheorems.ZeroSurgery

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- In the whole space homotopic paths are homotopic inside the set of all points. -/
theorem homotopicIn_univ {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    p.HomotopicIn univ q := by
  obtain ⟨F⟩ := h
  exact Path.HomotopicIn.of_homotopy F fun _ => mem_univ _

/-- **Sets that carry the fundamental group** are equivalences of fundamental groupoids. -/
theorem isGroupoidEquiv_univ_of_bijective [PathConnectedSpace X] (hA : IsPathConnected A)
    (h : ∀ x : A, Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) x)) :
    IsGroupoidEquiv A univ := by
  have honto : IsGroupoidOnto A univ := by
    refine ⟨subset_univ A, fun b _ => ?_, fun {a a'} ha ha' p _ => ?_⟩
    · obtain ⟨a, ha⟩ := hA.nonempty
      exact ⟨a, ha, PathConnectedSpace.somePath b a, fun _ => mem_univ _⟩
    · -- close the path up in the set
      have hr := hA.joinedIn a' ha' a ha
      set r := hr.somePath
      have hrA : ∀ t, r t ∈ A := hr.somePath_mem
      obtain ⟨γ, hγ⟩ := (h ⟨a, ha⟩).2
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans r)))
      induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
      have hl : (l.map continuous_subtype_val : Path a a).Homotopic (p.trans r) :=
        Path.Homotopic.Quotient.eq.1 hγ
      have hlA : ∀ t, (l.map continuous_subtype_val : Path a a) t ∈ A := fun t => (l t).2
      refine ⟨_, Path.trans_mem hlA (Path.symm_mem hrA), ?_⟩
      have hu : ∀ {x y : X} (w : Path x y) (t : I), w t ∈ (univ : Set X) := fun _ _ => mem_univ _
      exact (Path.HomotopicIn.trans_refl' (hu p)).symm.trans
        (((Path.HomotopicIn.refl (hu p)).hcomp (Path.HomotopicIn.trans_symm' (hu r)).symm).trans
          ((Path.HomotopicIn.assoc (hu p) (hu r) (hu r.symm)).symm.trans
            ((homotopicIn_univ hl).symm.hcomp (.refl (hu r.symm)))))
  refine honto.isGroupoidEquiv_of_injective fun x γ δ hγδ => (h x).1 ?_
  induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk m => ?_
  have h1 := Path.Homotopic.map (Path.Homotopic.Quotient.eq.1 hγδ)
    (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))
  exact Path.Homotopic.Quotient.eq.2 h1

end FurtherTheorems.ZeroSurgery
