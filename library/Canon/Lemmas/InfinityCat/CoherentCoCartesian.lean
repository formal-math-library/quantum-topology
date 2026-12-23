import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.CoherentOver

/-!
# Strictly coCartesian morphisms give coCartesian edges of the coherent nerve

Let `C` be a simplicial category and `G` a functor from
`C` to a category `D` that is constant on the edges of the mapping objects.  The edge of the
coherent nerve of `C` given by a strictly coCartesian morphism is coCartesian for the map from
the coherent nerve of `C` to the nerve of `D` defined by `G`, if the mapping objects out of
the source of that morphism are Kan complexes.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v)} [Category.{0} D]

/-- The edge of the coherent nerve given by a strictly coCartesian morphism `e` is coCartesian
for the map `pG` to the nerve of `D` defined by a functor `G` that is constant on edges, when
the mapping objects of `C` out of its source are Kan complexes: every horn `Λ[n + 2, 0]` whose first edge is `e`
is a partial diagram, which extends to a coherent diagram over the given simplex of the nerve
of `D`. -/
theorem isCoCartesianEdge_ofNerve_app_mk₁ (G : C ⥤ D) (hG : IsConstantOnEdges G)
    (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    {X Y : C} [∀ Z : C, KanComplex (sHom X Z)] (e : X ⟶ Y)
    (he : IsStrictlyCoCartesian G e) :
    InfinityCat.IsCoCartesianEdge pG ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) := by
  intro n σ₀ τ hτ hedge
  obtain ⟨obj, P, hP⟩ := exists_hornDiagram 0 σ₀
  obtain ⟨T, hT, hPT, hF⟩ := exists_over_of_comp_eq σ₀ P hP G hG pG hpG τ hτ
  have hzo : (ULift.up (0 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up 1 :=
    (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
  have hot : (ULift.up (1 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up (Fin.last _) := by
    change (1 : Fin (n + 3)) < Fin.last _
    rw [Fin.lt_def]
    simp
  have hmem : Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) hzo.le (op ⦋0⦌) ∈
      (Chains.avoid (ULift.up (Fin.last _)) (ULift.up 0) (ULift.up 1)).obj (op ⦋0⦌) := by
    intro _ h
    rcases h with h | h
    · exact (hzo.trans hot).ne' h
    · exact hot.ne' h
  have key := hornDiagram_app_edge σ₀ P hP hzo.le (ULift.up (Fin.last _))
    (hzo.trans hot).ne' hmem
  rw [hedge] at key
  have hmap : (underlying ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e))).map
      (edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) = e :=
    underlying_ofOrderFunctor_map_edgePath _ _ _ _
  have key' : (⟨obj (ULift.up 0), obj (ULift.up 1),
      (homEquiv' (obj (ULift.up 0)) (obj (ULift.up 1))).symm
        (P.app (ULift.up 0) (ULift.up 1) (op ⦋0⦌)
          (Chains.edge (ULift.up (0 : Fin (n + 3))) (ULift.up 1) hzo.le (op ⦋0⦌))
          (ULift.up (Fin.last _)) (hzo.trans hot).ne' hmem)⟩ : Σ X Y : C, X ⟶ Y) = ⟨X, Y, e⟩ :=
    key.trans (congrArg (fun f : X ⟶ Y => (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y)) hmap)
  have hstrict : ∀ t : Σ X Y : C, X ⟶ Y, t = ⟨X, Y, e⟩ → IsStrictlyCoCartesian G t.2.2 := by
    rintro t rfl
    exact he
  have : KanComplex (sHom (obj (ULift.up 0)) (obj (ULift.up (Fin.last (n + 2))))) := by
    rw [show obj (ULift.up 0) = X from congrArg Sigma.fst key']
    infer_instance
  obtain ⟨F, hFP, hFT⟩ := P.exists_diagram (z := ULift.up 0) (o := ULift.up 1)
    (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) hzo
    (fun x hx => Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hx)) hot
    (fun x => Fin.le_last x.down) G hG T hT hPT (hstrict _ key')
  exact ⟨yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌),
    ι_comp_yonedaEquiv_symm_toFunctor 0 σ₀ P hP F hFP, hF F hFT⟩

end CoherentNerve
