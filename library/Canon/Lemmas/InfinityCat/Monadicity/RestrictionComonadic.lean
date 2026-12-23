import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.Monadicity.SplitSectionLimits
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Restriction of coCartesian sections along a covering map is comonadic

Let `q` be a coCartesian fibration over a quasicategory and `z : L ⟶ K` a map such that every
vertex of `K` receives an edge from the image of `z`.  Restriction of coCartesian sections along
`z` is conservative, and every cosimplicial object that it splits has a totalisation that it
preserves: these are the conditions of comonadicity, satisfied by pullback of quasi-coherent
sheaves to an atlas through which every point factors.

See more: Lurie, *Higher algebra*, Theorem 4.7.3.5 and Corollary 4.7.5.3.

## Main results

* `InfinityCat.isFinalCone_coCartesianSections`: limit cones are detected by the values.
* `InfinityCat.isConservative_coCartesianSectionsRestrict`
* `InfinityCat.hasPreservedTotalization_coCartesianSectionsRestrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K L N : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- An isomorphism is a full inclusion. -/
theorem isFullInclusion_of_isIso {C D : SSet.{u}} (φ : C ≅ D) : IsFullInclusion φ.hom where
  mono := inferInstance
  exists_lift f _ := ⟨f ≫ φ.inv, by rw [Category.assoc, φ.inv_hom_id, Category.comp_id]⟩

/-- Evaluation of coCartesian sections over a point, as a map to a fibre. -/
noncomputable def evalToFibre (q : X ⟶ S) {g : K ⊗ Δ[0] ⟶ S} {M : K ⟶ S}
    (hg : g = fst _ _ ≫ M) (k : K _⦋0⦌) :
    (coCartesianSections q g : SSet.{u}) ⟶ (fibre q (M.app _ k) : SSet.{u}) :=
  Subcomplex.lift (coCartesianSectionsEval q g k) (range_le_fibre q _ _ (by
    rw [coCartesianSectionsEval_comp, hg, lift_fst_assoc, const_comp]))

omit [Quasicategory S] in
/-- The evaluation to a fibre is the evaluation. -/
@[simp]
theorem evalToFibre_ι {g : K ⊗ Δ[0] ⟶ S} {M : K ⟶ S} (hg : g = fst _ _ ≫ M) (k : K _⦋0⦌) :
    evalToFibre q hg k ≫ (fibre q (M.app _ k)).ι = coCartesianSectionsEval q g k :=
  Subcomplex.lift_ι _ _

omit [Quasicategory S] in
/-- The sections restricted lie over the restricted map. -/
theorem restrictedBase_eq (z : L ⟶ K) {g : K ⊗ Δ[0] ⟶ S} {M : K ⟶ S} (hg : g = fst _ _ ≫ M) :
    z ▷ Δ[0] ≫ g = fst _ _ ≫ z ≫ M := by
  rw [hg, whiskerRight_fst_assoc]

omit [Quasicategory S] in
/-- The value of a restriction at a vertex is the value at its image. -/
theorem restrict_comp_evalToFibre (z : L ⟶ K) {g : K ⊗ Δ[0] ⟶ S} {M : K ⟶ S}
    (hg : g = fst _ _ ≫ M) (l : L _⦋0⦌) :
    coCartesianSectionsRestrict q g z ≫ evalToFibre q (restrictedBase_eq z hg) l =
      evalToFibre q hg (z.app _ l) :=
  (cancel_mono (fibre q (M.app _ (z.app _ l))).ι).1 ((Category.assoc _ _ _).trans
    (((congrArg (_ ≫ ·) (evalToFibre_ι (restrictedBase_eq z hg) l)).trans
      (coCartesianSectionsRestrict_comp_eval q g z l)).trans (evalToFibre_ι hg _).symm))

/-- **A cone of coCartesian sections is a limit cone when its values are.** -/
theorem isFinalCone_coCartesianSections (hq : IsCoCartesianFibration q) {g : K ⊗ Δ[0] ⟶ S}
    {M : K ⟶ S} (hg : g = fst _ _ ≫ M)
    {h : N ⊗ Δ[1] ⟶ (coCartesianSections q g : SSet.{u})}
    {x : (coCartesianSections q g : SSet.{u}) _⦋0⦌}
    (hk : ∀ k, IsFinalCone (h ≫ evalToFibre q hg k) ((evalToFibre q hg k).app _ x)) :
    IsFinalCone h x := by
  subst hg
  let C : Set (((ihom K).obj X) _⦋0⦌) :=
    {s | ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)}
  let φ := fullSectionsIsoCoCartesianSections q M
  refine IsFinalCone.of_isFullInclusion (isFullInclusion_of_isIso φ.symm)
    (IsFinalCone.of_isFullInclusion (isFullInclusion_fullSections q M C)
      (isFinalCone_sections fun k w hw hw' =>
        relativeLimitCones.isFinalOver_toDiagrams hq w fun s h' x' hh' hx' => ?_))
  have hv : φ.inv ≫ fullSectionsValue q M C k = evalToFibre q (rfl : fst K Δ[0] ≫ M = _) k := by
    rw [fullSectionsValue_eq_iso_hom_comp q M k (evalToFibre_ι _ k), Iso.inv_hom_id_assoc]
  have hx : x'.1 = ((evalToFibre q (rfl : fst K Δ[0] ≫ M = _) k).app _ x).1 := by
    rw [hx', hw', ← hv]
    exact (fullSectionsValue_app_val k _).symm
  obtain rfl : s = M.app _ k := by
    rw [← (vertex_mem_fibre_iff q s x'.1).1 x'.2, hx]
    exact (vertex_mem_fibre_iff q _ _).1 ((evalToFibre q _ k).app _ x).2
  obtain rfl : x' = (evalToFibre q (rfl : fst K Δ[0] ≫ M = _) k).app _ x := Subtype.ext hx
  obtain rfl : h' = h ≫ evalToFibre q (rfl : fst K Δ[0] ≫ M = _) k := by
    rw [← cancel_mono (fibre q (M.app _ k)).ι, hh', hw, ← hv]
    ext m a
    rfl
  exact hk k

variable (hq : IsCoCartesianFibration q) (z : L ⟶ K)
  (hz : ∀ k, ∃ l, Nonempty (Edge (z.app _ l) k)) {g : K ⊗ Δ[0] ⟶ S} {M : K ⟶ S}
  (hg : g = fst _ _ ≫ M)

include hq hz

/-- **Restriction along a covering map is conservative.** -/
theorem isConservative_coCartesianSectionsRestrict :
    IsConservative (coCartesianSectionsRestrict q g z) := by
  have := hq.1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have : Quasicategory (coCartesianSections q g : SSet.{u}) :=
    quasicategory_coCartesianSections_point q _
  have : Quasicategory (coCartesianSections q (z ▷ Δ[0] ≫ g) : SSet.{u}) :=
    quasicategory_coCartesianSections_point q _
  have : Quasicategory X := quasicategory_of_innerFibration q
  intro s t ε hε
  have hε₀ : (coCartesianSectionsProj q g).app _ ε.edge =
      (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) :=
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_coCartesianFamilies_of_forall ε hε₀
    fun k => ?_)
  obtain ⟨l, ⟨f⟩⟩ := hz k
  refine isInvertibleEdge_eval_of_edge ε hε₀ f ?_
  have h := (isInvertibleEdge_iff_edge _).1
    (hε.map (coCartesianSectionsEval q (z ▷ Δ[0] ≫ g) l))
  rw [← coCartesianSectionsRestrict_comp_eval q g z l]
  exact h

include hg

/-- **Split totalisations exist and are preserved by restriction along a covering map.** -/
theorem hasPreservedTotalization_coCartesianSectionsRestrict
    (V : CosimplicialObjectIn (coCartesianSections q g : SSet.{u}))
    (hV : IsFSplit (coCartesianSectionsRestrict q g z) V) :
    HasPreservedTotalization (coCartesianSectionsRestrict q g z) V := by
  have := hq.1
  have : Quasicategory (coCartesianSections q g : SSet.{u}) :=
    quasicategory_coCartesianSections_point q _
  have : Quasicategory (coCartesianSections q (z ▷ Δ[0] ≫ g) : SSet.{u}) :=
    quasicategory_coCartesianSections_point q _
  have hsplit : ∀ k, ∃ l, Nonempty (Edge (z.app _ l) k) ∧
      IsSplitCosimplicialObject (V ≫ evalToFibre q hg (z.app _ l)) := fun k => by
    obtain ⟨l, hl⟩ := hz k
    refine ⟨l, hl, ?_⟩
    rw [← restrict_comp_evalToFibre z hg l]
    exact (congrArg IsSplitCosimplicialObject (Category.assoc _ _ _)).mp
      (IsSplitCosimplicialObject.map hV _)
  subst hg
  let C : Set (((ihom K).obj X) _⦋0⦌) :=
    {s | ∀ e : K _⦋1⦌, IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)}
  let φ := fullSectionsIsoCoCartesianSections q M
  have hv : ∀ k, fullSectionsValue q M C k =
      φ.hom ≫ evalToFibre q (rfl : fst K Δ[0] ≫ M = _) k := fun k =>
    fullSectionsValue_eq_iso_hom_comp q M k (evalToFibre_ι _ k)
  have hC : ∀ v ∈ (sections q M).obj (op ⦋0⦌), (v ∈ C ↔
      ∀ e, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)) := fun _ _ => Iff.rfl
  obtain ⟨h, x, hd, hx, -, hval⟩ := exists_isFinalCone_fullSections_of_isSplit (E := Set.univ) hq
    (P := C) (fun v hv => (hC v hv).trans ⟨fun h e _ => h e, fun h e => h e trivial⟩)
    (V ≫ φ.inv) fun k => by
      obtain ⟨l, ⟨f⟩, hl⟩ := hsplit k
      refine isSplit_fullSectionsValue_of_edge hq hC f ?_
      rw [Category.assoc, hv, Iso.inv_hom_id_assoc]
      exact hl
  have key : ∀ k (F : (fullSections q M C : SSet.{u}) ⟶ (fibre q (M.app _ k) : SSet.{u})),
      F = fullSectionsValue q M C k → IsFinalCone (h ≫ F) (F.app _ x) := by
    rintro k F rfl
    have : Quasicategory (fibre q (M.app _ k) : SSet.{u}) := quasicategory_fibre q _
    exact (congrArg (fun G => IsFinalCone (h ≫ G) (G.app _ x)) (Category.comp_id _)).mp
      (hval k _ (𝟙 _))
  obtain ⟨c, hc, hcx⟩ := exists_coneCylinder_eq (p := V) (h ≫ φ.hom) (φ.hom.app _ x)
    (by rw [← Category.assoc, hx, const_comp])
    (by rw [← Category.assoc, hd, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  refine ⟨c, (isLimitCone_iff_isFinalCone c).2 ?_,
    (mapsToLimit_iff_isLimitCone_coneSpaceMap _ c).2 ((isLimitCone_iff_isFinalCone _).2 ?_)⟩
  · rw [hc, hcx]
    refine isFinalCone_coCartesianSections hq (rfl : fst K Δ[0] ≫ M = _) fun k => ?_
    exact (congrArg (IsFinalCone · _) (Category.assoc _ _ _)).mpr (key k _ (hv k).symm)
  · rw [coneCylinder_coneSpaceMap, coneApex_coneSpaceMap, hc, hcx]
    refine isFinalCone_coCartesianSections hq (restrictedBase_eq z rfl) fun l => ?_
    refine (congrArg (IsFinalCone · _)
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _))).mpr (key (z.app _ l) _ ?_)
    exact (congrArg (φ.hom ≫ ·) (restrict_comp_evalToFibre z rfl l)).trans (hv _).symm

end InfinityCat
