import Canon.Lemmas.InfinityCat.BarRealization.SubcategoryCocones
import Canon.Lemmas.InfinityCat.EdgeSubcomplexQuasicategory

/-!
# Cocones joined to a colimit cocone of a subcategory

Let `P` be a class of edges of an infinity-category closed under composition and under cancelling
degenerate edges.  A cocone joined to a colimit cocone of the subcategory of `P` by a map that is
the identity of the apex is itself a colimit cocone of this subcategory.

## Main results

* `InfinityCat.BarRealization.exists_isColimitCocone_of_edge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat.BarRealization

variable {X K : SSet.{u}} {P : Set (X _⦋1⦌)}

/-- A cocone joined to a colimit cocone of a subcategory by a map that is the identity of the apex
is a colimit cocone of this subcategory. -/
theorem exists_isColimitCocone_of_edge [Quasicategory X]
    (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P)
    (hP' : ∀ (t : X _⦋2⦌) (x : X _⦋0⦌), X.δ 2 t = X.σ 0 x → X.δ 1 t ∈ P → X.δ 0 t ∈ P)
    {c : K ⊗ Δ[1] ⟶ (edgeSubcomplex X P : SSet.{u})} {L : (edgeSubcomplex X P : SSet.{u}) _⦋0⦌}
    (hc : IsColimitCocone c L) {p : K ⟶ X} (h₀ : ι₀ ≫ c ≫ (edgeSubcomplex X P).ι = p)
    (h₁ : ι₁ ≫ c ≫ (edgeSubcomplex X P).ι = SSet.const L.1) {c' : K ⊗ Δ[1] ⟶ X} (h₀' : ι₀ ≫ c' = p)
    (h₁' : ι₁ ≫ c' = SSet.const L.1)
    (e : Edge (altSlice.coconeVertexOf (c ≫ (edgeSubcomplex X P).ι) L.1 h₀ h₁)
      (altSlice.coconeVertexOf c' L.1 h₀' h₁'))
    (he : (altSlice.forget p).app _ e.edge = X.σ 0 L.1) :
    ∃ c'' : K ⊗ Δ[1] ⟶ (edgeSubcomplex X P : SSet.{u}),
      c'' ≫ (edgeSubcomplex X P).ι = c' ∧ IsColimitCocone c'' L := by
  have : Quasicategory (edgeSubcomplex X P : SSet.{u}) := quasicategory_edgeSubcomplex P hP
  have hL : X.σ 0 L.1 ∈ P := edge_mem_of_mem_edgeSubcomplex ((edgeSubcomplex X P).map _ L.2)
  -- the legs of the cocone
  have hleg : ∀ k, altSlice.legEdge (altSlice.coconeVertexOf c' L.1 h₀' h₁') k ∈ P := fun k => by
    obtain ⟨t, t', k₁, k₂, k₃, k₄, k₅⟩ := exists_triangles e k
    refine k₂ ▸ hP' t _ k₁ (k₅ ▸ hP t' (k₃ ▸ ?_) (k₄ ▸ he ▸ hL))
    exact edge_mem_of_mem_edgeSubcomplex (c.app _ _).2
  have hc' : Subcomplex.range c' ≤ edgeSubcomplex X P := range_le_edgeSubcomplex _ _ fun z => by
    refine app_mem_of_homotopy c' h₀' h₁' hP z ?_
      (edge_mem_of_mem_edgeSubcomplex ((edgeSubcomplex X P).map _ L.2))
      (MapEdge.component_edge c' h₀' h₁' _ ▸ hleg _)
    exact h₀ ▸ edge_mem_of_mem_edgeSubcomplex (c.app _ _).2
  let c'' := Subcomplex.lift c' hc'
  have hι : c'' ≫ (edgeSubcomplex X P).ι = c' := Subcomplex.lift_ι _ _
  have k₀ : ι₀ ≫ c'' = ι₀ ≫ c := by
    rw [← cancel_mono (edgeSubcomplex X P).ι, Category.assoc, hι, h₀', Category.assoc, h₀]
  have k₁ : ι₁ ≫ c'' = SSet.const L := by
    rw [← cancel_mono (edgeSubcomplex X P).ι, Category.assoc, hι, h₁']
    exact (const_comp L (edgeSubcomplex X P).ι).symm
  refine ⟨c'', hι, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ k₀ k₁).2 ?_⟩
  -- the edge in the subcategory
  have hq : (ι₀ ≫ c) ≫ (edgeSubcomplex X P).ι = p := (Category.assoc _ _ _).trans h₀
  have hσ : ∀ {Y : SSet.{u}} (y : Y _⦋0⦌), Y.σ 0 y = SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ Y) :=
    fun {Y} y => congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.map φ.op y)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hv : SSet.yonedaEquiv.symm e.edge ≫ altSlice.forget p =
      (SSet.const L : Δ[1] ⟶ _) ≫ (edgeSubcomplex X P).ι := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he, const_comp]
    exact hσ _
  have hlegs : ∀ z : (Δ[1] : SSet.{u}) _⦋0⦌,
      (SSet.yonedaEquiv.symm e.edge).app _ z ∈ legsIn p P := fun z => by
    obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    obtain rfl | rfl : φ = SimplexCategory.δ 1 ∨ φ = SimplexCategory.δ 0 := by
      rw [SimplexCategory.eq_const_of_zero φ, SimplexCategory.δ_one_eq_const,
        SimplexCategory.δ_zero_eq_const]
      rcases Fin.exists_fin_two.1 ⟨φ.toOrderHom 0, rfl⟩ with h | h
      · exact Or.inl (congrArg _ h)
      · exact Or.inr (congrArg _ h)
    · refine Set.mem_of_eq_of_mem e.src_eq fun k => edge_mem_of_mem_edgeSubcomplex (c.app _ _).2
    · exact Set.mem_of_eq_of_mem e.tgt_eq hleg
  obtain ⟨f, hf, hfL⟩ := exists_comp_postcomp_eq hP hq (SSet.yonedaEquiv.symm e.edge)
    (SSet.const L) hv hlegs
  have hf' : (altSlice.postcomp (edgeSubcomplex X P).ι hq).app _ (SSet.yonedaEquiv f) = e.edge := by
    rw [← SSet.yonedaEquiv_comp, hf, Equiv.apply_symm_apply]
  have hinj := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app
    (altSlice.postcomp (edgeSubcomplex X P).ι hq)).1 (mono_postcomp_ι hq) (op ⦋0⦌))
  have hend : ∀ i, (altSlice.postcomp (edgeSubcomplex X P).ι hq).app _
      ((altSlice (ι₀ ≫ c)).δ i (SSet.yonedaEquiv f)) = (altSlice p).δ i e.edge := fun i =>
    (δ_naturality_apply _ _ _).trans (congrArg ((altSlice p).δ i) hf')
  let e' : Edge (altSlice.coconeVertexOf c L rfl hc.1) (altSlice.coconeVertexOf c'' L k₀ k₁) := by
    refine Edge.mk (SSet.yonedaEquiv f) (hinj ((hend 1).trans (e.src_eq.trans ?_)))
      (hinj ((hend 0).trans (e.tgt_eq.trans ?_)))
    · exact altSlice.obj_ext (Category.assoc _ _ _).symm (const_comp L (edgeSubcomplex X P).ι).symm
    · exact altSlice.obj_ext ((congrArg (_ ≫ ·) hι.symm).trans (Category.assoc _ _ _).symm)
        (const_comp L (edgeSubcomplex X P).ι).symm
  refine IsStronglyInitial.of_invertible_forget
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ rfl hc.1).1 hc) e' ?_
  refine isInvertibleEdge_of_edge_eq (f := Edge.id L) ?_ (isInvertibleEdge_id L)
  exact (hσ L).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hfL)).symm

end InfinityCat.BarRealization
