import Canon.Lemmas.Bordism.Torus.ProductComap
import Canon.Lemmas.Bordism.Torus.StructuredFamily
import Canon.Published3.Submanifold.StructureHomotopy

/-!
# Submanifolds with a tangential structure

The proofs about bordisms use submanifolds with a tangential structure, bundled in one type
`HigherBord.StructuredSubset`, and families of structures over `[0, 1]`, bundled with the manifold
in the type `HigherBord.StructuredFamily`. They are the submanifolds with an official tangential
structure and with an official homotopy of tangential structures.

## Main definitions

* `Published3.Links.TangentialStructures.subsetEquiv`: the bijection for single structures.
* `Published3.Links.TangentialStructures.familyEquiv`: the bijection for families.

## Main results

* `Published3.Links.TangentialStructures.subsetEquiv_comap`: pullbacks of structures agree.
-/

open Bundle HigherBord Published3.Submanifold

namespace Published3.Links.TangentialStructures

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Tangential structures.** A submanifold with a tangential structure in the sense of the proofs
is a submanifold with an official tangential structure: the map to `X` and the isomorphisms of the
tangent spaces are kept. -/
noncomputable def subsetEquiv :
    StructuredSubset F E n V ≃
      Σ M : {M : Set V // IsSubmanifold n M}, TangentialStructure F E M where
  toFun N := ⟨⟨N.carrier, N.isSubmanifold⟩,
    { base := ⟨N.base, N.continuous_base⟩
      triv := N.triv
      isHomeomorph_triv := isHomeomorph_of_continuous
        (fun y hy => let ⟨c, G, _, hG⟩ := N.isSubmanifold y hy; ⟨c, G, hG⟩) N.base N.triv
        (N.continuous_triv.comp (((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd).comp continuous_subtype_val |>.subtype_mk fun p => ⟨p.1.1.2, p.2⟩)) }⟩
  invFun σ :=
    { carrier := σ.1
      isSubmanifold := σ.1.2
      base := σ.2.base
      continuous_base := σ.2.base.continuous
      triv := σ.2.triv
      continuous_triv := σ.2.continuous_total.comp
        (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val) |>.subtype_mk fun q => q.2.2) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Pullbacks.** The pullback of a structure along a map `g` and linear maps `L v` of the tangent
spaces is the official one. -/
theorem subsetEquiv_comap {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] (N : StructuredSubset F E n V') {M : Set V} (hM : IsSubmanifold n M)
    {g : V → V'} (hgM : ∀ v ∈ M, g v ∈ N.carrier) {L : V → V →L[ℝ] V'}
    (hmem : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L v u ∈ tangentSpace N.carrier (g v))
    (hinj : ∀ v ∈ M, ∀ u ∈ tangentSpace M v, L v u = 0 → u = 0) (hg : ContinuousOn g M)
    (hL : ContinuousOn L M) :
    subsetEquiv (N.comap hM hgM hmem hinj hg hL) =
      ⟨⟨M, hM⟩, (subsetEquiv N).2.pullback
        ⟨fun v => ⟨g v, hgM v v.2⟩, hg.domRestrict.subtype_mk _⟩
        (N.comapTangentEquiv hM hgM hmem hinj)
        ((hL.domRestrict.comp (continuous_fst.comp continuous_subtype_val)).clm_apply
          (continuous_snd.comp continuous_subtype_val))⟩ :=
  rfl

/-- **Homotopies.** A submanifold with a family of structures over `[0, 1]` in the sense of the
proofs is a submanifold with an official homotopy between two tangential structures. -/
noncomputable def familyEquiv :
    StructuredFamily F E n V ≃ Σ M : {M : Set V // IsSubmanifold n M},
      Σ στ : TangentialStructure F E M × TangentialStructure F E M, στ.1.Homotopy στ.2 where
  toFun S := ⟨⟨S.carrier, S.isSubmanifold⟩,
    ((subsetEquiv (S.at' 0)).2, (subsetEquiv (S.at' 1)).2),
    { stage := fun t => (subsetEquiv (S.at' t)).2
      stage_zero := rfl
      stage_one := rfl
      continuous_total := S.continuous_triv.comp
        ((((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).comp
          (continuous_subtype_val.comp continuous_snd) |>.subtype_mk
            fun p => ⟨p.2.1.1.2, p.2.2⟩).prodMk continuous_fst) }⟩
  invFun h :=
    { carrier := h.1
      isSubmanifold := h.1.2
      base := fun z => (h.2.2.stage z.2).base z.1
      continuous_base := by
        have h0 : Continuous fun z : h.1.1 × unitInterval =>
            (z.2, (⟨(z.1, 0), Submodule.zero_mem _⟩ : Published3.Submanifold.TangentBundle h.1)) :=
          continuous_snd.prodMk ((continuous_fst.prodMk continuous_const).subtype_mk _)
        exact (FiberBundle.continuous_proj F E).comp (h.2.2.continuous_total.comp h0)
      triv := fun z => (h.2.2.stage z.2).triv z.1
      continuous_triv := h.2.2.continuous_total.comp (continuous_snd.prodMk
        ((((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk
            fun q => q.1.2.2)) }
  left_inv _ := rfl
  right_inv := by
    rintro ⟨M, στ, ⟨stage, h₀, h₁, h⟩⟩
    obtain rfl : στ = (stage 0, stage 1) := Prod.ext h₀.symm h₁.symm
    rfl

end Published3.Links.TangentialStructures
