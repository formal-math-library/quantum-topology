/-
Isotopies of a closed piece extended by the identity.
-/
import Canon.Lemmas.Topology.CellwiseHomeomorph
import Canon.Manifold3.Waldhausen.Proofs

/-!
# Isotopies of a closed piece

A space is covered by two closed sets.  A homeomorphism or an isotopy of the first set that fixes
the common points extends by the identity.

## Main results

* `FurtherProofs.SmoothIsotopy.exists_homeomorph_of_isClosed`
* `FurtherProofs.SmoothIsotopy.isIsotopicToIdRel_of_isClosed`
-/

open Set
open scoped unitInterval

namespace FurtherProofs.SmoothIsotopy

open Canon (IsIsotopicToIdRel)

variable {X : Type*} [TopologicalSpace X] {S T : Set X}

/-- A homeomorphism of a closed piece that fixes the points of a closed complement extends by the
identity. -/
theorem exists_homeomorph_of_isClosed (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = univ)
    (h : S ≃ₜ S) (hh : ∀ x : S, (x : X) ∈ T → h x = x) :
    ∃ H : X ≃ₜ X, (∀ x : S, H x = h x) ∧ ∀ x ∈ T, H x = x := by
  have hh' : ∀ x : S, (x : X) ∈ T → h.symm x = x := fun x hx => h.symm_apply_eq.2 (hh x hx).symm
  obtain ⟨H, hH⟩ := Homeomorph.exists_homeomorph_of_locallyFinite
    (C := fun b : Bool => cond b S T) (locallyFinite_of_finite _) (Bool.forall_bool.2 ⟨hT, hS⟩)
    (fun x => (hST.superset (mem_univ x)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
    (Bool.rec (.refl T) h) (by
      rintro (_ | _) (_ | _) x hi hj
      exacts [rfl, (congrArg Subtype.val (hh ⟨x, hj⟩ hi)).symm,
        congrArg Subtype.val (hh ⟨x, hi⟩ hj), rfl]) (by
      rintro (_ | _) (_ | _) x hi hj
      exacts [rfl, (congrArg Subtype.val (hh' ⟨x, hj⟩ hi)).symm,
        congrArg Subtype.val (hh' ⟨x, hi⟩ hj), rfl])
  exact ⟨H, fun x => (hH true x).1, fun x hx => (hH false ⟨x, hx⟩).1⟩

/-- An isotopy of a closed piece that fixes the points of a closed complement extends by the
identity. -/
theorem isIsotopicToIdRel_of_isClosed (hS : IsClosed S) (hT : IsClosed T) (hST : S ∪ T = univ)
    {A : Set S} (hA : ∀ x : S, (x : X) ∈ T → x ∈ A) {g : S ≃ₜ S} (hg : IsIsotopicToIdRel A g)
    {f : X ≃ₜ X} (hf : ∀ x : S, f x = g x) (hfT : ∀ x ∈ T, f x = x) : IsIsotopicToIdRel T f := by
  obtain ⟨G, hG, hG0, hG1, hGA⟩ := hg
  let e : (univ ×ˢ S : Set (I × X)) ≃ₜ I × S :=
    (Homeomorph.Set.prod univ S).trans ((Homeomorph.Set.univ I).prodCongr (.refl _))
  obtain ⟨F, hF, hF'⟩ := exists_homeomorph_of_isClosed (isClosed_univ.prod hS)
    (isClosed_univ.prod hT) (by rw [← prod_union, hST, univ_prod_univ]) ((e.trans G).trans e.symm)
    fun x hx => e.symm_apply_eq.2 (hGA _ _ (hA _ hx.2))
  have key : ∀ s (x : S), F (s, x) = ((G (s, x)).1, ((G (s, x)).2 : X)) := fun s x =>
    hF ⟨(s, x), trivial, x.2⟩
  have hx : ∀ x, x ∈ S ∨ x ∈ T := fun x => hST.superset (mem_univ x)
  refine ⟨F, fun p => ?_, fun x => ?_, fun x => ?_, fun s x hx => hF' _ ⟨trivial, hx⟩⟩
  · obtain h | h := hx p.2
    · exact (congrArg Prod.fst (key p.1 ⟨p.2, h⟩)).trans (hG _)
    · rw [hF' p ⟨trivial, h⟩]
  · obtain h | h := hx x
    · rw [key 0 ⟨x, h⟩, hG0]
    · exact hF' _ ⟨trivial, h⟩
  · obtain h | h := hx x
    · rw [key 1 ⟨x, h⟩, hG1, hf ⟨x, h⟩]
    · rw [hF' _ ⟨trivial, h⟩, hfT x h]

end FurtherProofs.SmoothIsotopy
