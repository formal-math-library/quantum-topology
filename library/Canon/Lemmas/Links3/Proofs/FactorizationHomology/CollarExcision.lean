import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Main

/-!
# Excision for functors on surfaces

The proof of the excision theorem for surfaces has its own name for the third property of
factorization homology. This property says that the values at all collar-gluings are relative tensor
products in the sense of `FactorizationHomology.IsRelativeTensorProduct`.
-/

universe u

open CategoryTheory SSet InfinityCat FactorizationHomology

namespace Published3.Links

/-- A functor `G` on surfaces satisfies collar excision exactly when, for every collar-gluing `f` of
a surface `M` and every trivialisation `g` of its collar, the cocone of the inclusions exhibits
`G M` as the relative tensor product of the values on the two pieces over the algebra of the
collar. -/
theorem hasCollarExcision_iff (s : Bool) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    (G : (Mfld2Op.{u} s).1 ⟶ V) :
    FactorizationHomology.Bridge.HasCollarExcision s q G ↔
      ∀ (M : Surface.{u} s) (f : C(M, ℝ)) (hf : M.IsCollarGluing f) (Y : Type u)
        [TopologicalSpace Y] (g : M.collar hf ≃ₜ Y × ℝ), M.IsCollarTrivialization f g →
        IsRelativeTensorProduct q
          ((Mfld2Op.preimage (M.collar hf) Set.univ
            (ContinuousMap.snd.comp (g : C(M.collar hf, Y × ℝ)))
            (fun _ => Set.mem_univ _)).1.1 ≫ G)
          ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).1.1 ≫ G)
          ((Mfld2Op.preimage M (Set.Icc (-1) 1) f hf.1).2.1 ≫ G) :=
  ⟨fun h M f hf Y _ g hg => (h M f hf Y g hg).2,
    fun h M f hf Y _ g hg => ⟨(h M f hf Y g hg).1, h M f hf Y g hg⟩⟩

end Published3.Links
