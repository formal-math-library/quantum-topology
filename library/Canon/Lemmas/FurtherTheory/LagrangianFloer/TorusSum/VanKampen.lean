/-
The theorem of Seifert and van Kampen for two open embeddings.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The theorem of Seifert and van Kampen for two open embeddings

Let two open embeddings `i : A → X` and `j : B → X` of path-connected spaces cover `X`, with a simply
connected meeting of their images.  Then a pair of homomorphisms from the fundamental groups of `A`
and `B` extends in exactly one way to that of `X`.
-/

open Set Topology

noncomputable section

namespace FundamentalGroup

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]

/-- The isomorphism of fundamental groups of a homeomorphism. -/
def mulEquivOfHomeomorph (e : A ≃ₜ B) {a : A} {b : B} (h : e a = b) :
    FundamentalGroup A a ≃* FundamentalGroup B b :=
  MulEquiv.ofBijective (mapOfEq (e : C(A, B)) h) <|
    bijective_mapOfEq_of_homotopicRel _ (e.symm : C(B, A)) h (by simp [← h])
      (by rw [show (e.symm : C(B, A)).comp (e : C(A, B)) = ContinuousMap.id A from
        ContinuousMap.ext e.symm_apply_apply]; exact .refl _)
      (by rw [show (e : C(A, B)).comp (e.symm : C(B, A)) = ContinuousMap.id B from
        ContinuousMap.ext e.apply_symm_apply]; exact .refl _)

/-- The homomorphisms out of the image of an embedding. -/
theorem exists_comp_range {H : Type*} [Group H] {i : C(A, X)} (hi : IsEmbedding i) {a : A} {x : X}
    (ha : i a = x) (f : FundamentalGroup A a →* H) :
    ∃ f' : FundamentalGroup (range i) ⟨x, a, ha⟩ →* H, ∀ k : FundamentalGroup X x →* H,
      k.comp (map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, a, ha⟩) = f' ↔
        k.comp (mapOfEq i ha) = f := by
  let e : A ≃ₜ range i := hi.toHomeomorph
  have he : (e : C(A, range i)) a = ⟨x, a, ha⟩ := Subtype.ext ha
  let E := mulEquivOfHomeomorph e he
  have h : mapOfEq i ha = (map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, a, ha⟩).comp E.toMonoidHom := by
    refine (mapOfEq_comp (e : C(A, range i)) (⟨Subtype.val, continuous_subtype_val⟩ : C(range i, X)) he
      rfl ha).symm.trans ?_
    exact MonoidHom.ext fun p =>
      mapOfEq_rfl_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(range i, X)) (E p)
  refine ⟨f.comp E.symm.toMonoidHom, fun k => ?_⟩
  rw [h, ← MonoidHom.comp_assoc]
  constructor <;> intro h'
  · rw [h', MonoidHom.comp_assoc]
    exact MonoidHom.ext fun p => congrArg f (E.symm_apply_apply p)
  · rw [← h', MonoidHom.comp_assoc]
    exact MonoidHom.ext fun p => congrArg _ (E.apply_symm_apply p).symm

/-- **The theorem of Seifert and van Kampen** for two open embeddings with a simply connected meeting
of their images. -/
theorem existsUnique_monoidHom_of_isOpenEmbedding [PathConnectedSpace A] [PathConnectedSpace B]
    {i : C(A, X)} {j : C(B, X)} (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hij : range i ∪ range j = univ) (hs : IsSimplyConnected (range i ∩ range j)) {a : A} {b : B}
    {x : X} (ha : i a = x) (hb : j b = x) {H : Type*} [Group H] (f : FundamentalGroup A a →* H)
    (g : FundamentalGroup B b →* H) :
    ∃! k : FundamentalGroup X x →* H, k.comp (mapOfEq i ha) = f ∧ k.comp (mapOfEq j hb) = g := by
  obtain ⟨f', hf⟩ := exists_comp_range hi.isEmbedding ha f
  obtain ⟨g', hg⟩ := exists_comp_range hj.isEmbedding hb g
  have := hs.simplyConnectedSpace
  simp_rw [← hf, ← hg]
  exact existsUnique_monoidHom_of_isOpen_union_of_subsingleton hi.isOpen_range hj.isOpen_range hij
    (isPathConnected_range i.continuous) (isPathConnected_range j.continuous) hs.isPathConnected
    ⟨a, ha⟩ ⟨b, hb⟩ inferInstance f' g'

end FundamentalGroup

end
