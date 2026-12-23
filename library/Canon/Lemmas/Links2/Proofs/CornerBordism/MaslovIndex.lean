/-
The Maslov index and the subspaces carried through linear relations, in the proofs and officially.
-/
import Canon.Export.TQFT.BoundaryRelation
import Canon.Lemmas.LinearAlgebra.MaslovEquiv
import Canon.Other.Proofs.Lemmas.Algebra.LagrangianRelation

/-!
# Maslov indices and linear relations

The weights of bordisms with corners are corrected by a Maslov index of three subspaces, two of
which are carried through linear relations. The proofs and the official definitions compute this
number in two vector spaces that are isomorphic, with forms that differ by a sign.

## Main results

* `Published2.Links.CornerBordism.maslovIndexB_eq_neg`: the two Maslov indices differ by a sign.
* `Published2.Links.CornerBordism.map_relationImage`,
  `Published2.Links.CornerBordism.map_relationPreimage`: the subspaces carried through a relation
  agree.
-/

namespace Published2.Links.CornerBordism

variable {V V' U U' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']

/-- If an isomorphism takes a form to the negative of an alternating form, then the official Maslov
index of three subspaces is the negative of the Maslov index of the proofs of their images. -/
theorem maslovIndexB_eq_neg {β : LinearMap.BilinForm ℝ V} {ω : LinearMap.BilinForm ℝ U}
    (hω : ω.IsAlt) (e : V ≃ₗ[ℝ] U) (h : ∀ u v, β u v = -ω (e u) (e v)) (L₁ L₂ L₃ : Submodule ℝ V) :
    β.maslovIndexB L₁ L₂ L₃ = -Canon.maslovIndex ω (L₁.map e.toLinearMap) (L₂.map e.toLinearMap)
      (L₃.map e.toLinearMap) := by
  obtain rfl : β = (-ω).compl₁₂ e.toLinearMap e.toLinearMap :=
    LinearMap.ext fun u => LinearMap.ext fun v => h u v
  rw [LinearMap.BilinForm.maslovIndexB_compl₁₂ _ e.toLinearMap e.bijective]
  generalize L₁.map e.toLinearMap = A, L₂.map e.toLinearMap = B, L₃.map e.toLinearMap = C
  set q := Canon.maslovForm ω A B C
  have h : LinearMap.BilinForm.maslovForm (-ω) A B C = -q := by
    ext x
    show -ω x.1.2 (x.1.1 + x.1.2) = -ω x.1.2 x.1.1
    rw [map_add, hω.self_eq_zero, add_zero]
  refine (congrArg (fun r : QuadraticForm ℝ (Canon.maslovSpace A B C) =>
    (sigPos r : ℤ) - sigNeg r) h).trans ?_
  show (sigPos (-q) : ℤ) - sigNeg (-q) = -((sigPos q : ℤ) - sigNeg q)
  rw [sigPos_neg, sigNeg_neg, neg_sub]

variable {I : Submodule ℝ U} {I' : Submodule ℝ U'} {R : Submodule ℝ (V × V')}
  {S : Submodule ℝ (I × I')} {e : V ≃ₗ[ℝ] U} {e' : V' ≃ₗ[ℝ] U'}
  (hR : R.map (e.prodCongr e').toLinearMap = S.map (I.subtype.prodMap I'.subtype))

include hR

/-- The pairs of a relation, when isomorphisms take it to a relation between subspaces. -/
theorem mem_iff_of_map_eq (v : V) (w : V') :
    (v, w) ∈ R ↔ ∃ a b, (a, b) ∈ S ∧ e v = a ∧ e' w = b := by
  have h : (v, w) ∈ R ↔ (e v, e' w) ∈ S.map (I.subtype.prodMap I'.subtype) := by
    rw [← hR, Submodule.mem_map_equiv]
    simp
  rw [h]
  simp [Prod.ext_iff]

/-- If isomorphisms take a relation to a relation between subspaces, then they take the image of a
subspace in the official sense to its image in the proofs. -/
theorem map_relationImage {L : Submodule ℝ V} {K : Submodule ℝ I}
    (hL : L.map e.toLinearMap = K.map I.subtype) :
    (Export.relationImage R L).map e'.toLinearMap =
      (Canon.relationImage S K).map I'.subtype := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨v, hv, h⟩ := Canon.mem_relationImage.1 hw
    obtain ⟨a, b, hab, ha, hb⟩ := (mem_iff_of_map_eq hR v w).1 h
    obtain ⟨a', ha', h'⟩ := hL.le ⟨v, hv, rfl⟩
    exact ⟨b, Canon.mem_relationImage.2 ⟨a, Subtype.ext (h'.trans ha) ▸ ha', hab⟩, hb.symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, hab⟩ := Canon.mem_relationImage.1 hb
    obtain ⟨v, hv, h⟩ := hL.ge ⟨a, ha, rfl⟩
    exact ⟨e'.symm b, Canon.mem_relationImage.2 ⟨v, hv, (mem_iff_of_map_eq hR _ _).2
      ⟨a, b, hab, h, e'.apply_symm_apply _⟩⟩, e'.apply_symm_apply _⟩

/-- If isomorphisms take a relation to a relation between subspaces, then they take the preimage of
a subspace in the official sense to its preimage in the proofs. -/
theorem map_relationPreimage {L : Submodule ℝ V'} {K : Submodule ℝ I'}
    (hL : L.map e'.toLinearMap = K.map I'.subtype) :
    (Export.relationPreimage R L).map e.toLinearMap =
      (Canon.relationPreimage S K).map I.subtype := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, h⟩ := Canon.mem_relationPreimage.1 hv
    obtain ⟨a, b, hab, ha, hb⟩ := (mem_iff_of_map_eq hR v w).1 h
    obtain ⟨b', hb', h'⟩ := hL.le ⟨w, hw, rfl⟩
    exact ⟨a, Canon.mem_relationPreimage.2 ⟨b, Subtype.ext (h'.trans hb) ▸ hb', hab⟩, ha.symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := Canon.mem_relationPreimage.1 ha
    obtain ⟨w, hw, h⟩ := hL.ge ⟨b, hb, rfl⟩
    exact ⟨e.symm a, Canon.mem_relationPreimage.2 ⟨w, hw, (mem_iff_of_map_eq hR _ _).2
      ⟨a, b, hab, e.apply_symm_apply _, h⟩⟩, e.apply_symm_apply _⟩

end Published2.Links.CornerBordism
