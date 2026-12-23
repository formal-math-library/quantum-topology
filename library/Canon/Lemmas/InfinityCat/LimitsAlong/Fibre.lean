import Canon.Lemmas.InfinityCat.LimitsAlong.Basic
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.SatakeTheory.Tori.Localisation.SectionAdjunction

/-!
# The fibres of the limits along a Cartesian fibration

The fibre over `s` of the family of limits along `t` consists of the coCartesian sections over the
fibre of `t` at `s`.

## Main definitions and results

* `InfinityCat.limitsAlong.exists_fibreIso`: the isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.limitsAlong

open SatakeTheory MarkedPair

variable {S T E : SSet.{u}} {t : T ⟶ S} {p : E ⟶ T} {s : S _⦋0⦌}

/-- Sections over a vertex and points above it lie over the same vertex. -/
theorem fibre_comp_eq : (snd (fibre t s : SSet.{u}) (fibre (proj t p) s : SSet.{u}) ≫
    (fibre (proj t p) s).ι ≫ (limitsAlong t p).ι) ≫ SectionFamily.proj t p =
      (fst _ _ ≫ (fibre t s).ι) ≫ t := by
  simp only [Category.assoc, fibre_ι_comp, comp_const]

variable (t p s) in
/-- The values of the sections over a vertex. -/
noncomputable def fibreEval : (fibre t s : SSet.{u}) ⊗ (fibre (proj t p) s : SSet.{u}) ⟶ E :=
  SectionFamily.valueMap _ _ fibre_comp_eq

/-- The values lie over their arguments. -/
theorem fibreEval_comp : fibreEval t p s ≫ p = fst _ _ ≫ (fibre t s).ι :=
  SectionFamily.valueMap_comp _ _ _

/-- Sections have coCartesian values. -/
theorem isCoCartesianEdge_fibreEval (e : (fibre t s : SSet.{u}) _⦋1⦌)
    (x : (fibre (proj t p) s : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p ((fibreEval t p s).app _ (e, (fibre (proj t p) s : SSet.{u}).σ 0 x)) :=
  (vertex_mem_fullSubcomplex_iff _).1 x.1.2 e.1
    (SectionFamily.app_eq_of_comp_eq fibre_comp_eq
      ((e, (fibre (proj t p) s : SSet.{u}).σ 0 x) :
        ((fibre t s : SSet.{u}) ⊗ (fibre (proj t p) s : SSet.{u}) : SSet.{u}) _⦋1⦌))

/-- A family of coCartesian sections over the fibre, as a map to the sections over the vertex. -/
theorem exists_hom_fibre {L : SSet.{u}} (l : (fibre t s : SSet.{u}) ⊗ L ⟶ E)
    (hl : l ≫ p = fst _ _ ≫ (fibre t s).ι)
    (he : ∀ (e : (fibre t s : SSet.{u}) _⦋1⦌) (y : L _⦋0⦌),
      IsCoCartesianEdge p (l.app _ (e, L.σ 0 y))) :
    ∃ h : L ⟶ fibre (proj t p) s, _ ◁ h ≫ fibreEval t p s = l := by
  let g : (matchedPairs (SSet.const s : L ⟶ S) t : SSet.{u}) ⟶ E :=
    CartesianMonoidalCategory.lift (Subcomplex.lift ((matchedPairs _ _).ι ≫ snd _ _)
      (range_le_fibre _ _ _ (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
        z.2.symm))) ((matchedPairs _ _).ι ≫ fst _ _) ≫ l
  have hg : g ≫ p = (matchedPairs _ _).ι ≫ snd _ _ := by
    rw [Category.assoc, hl, lift_fst_assoc, Subcomplex.lift_ι]
  have hv {n : SimplexCategoryᵒᵖ} (y : L.obj n) (z : T.obj n) (h) (hz : z ∈ (fibre t s).obj n) :
      SectionFamily.eval ((SectionFamily.lift g hg).app n y) z h = l.app n (⟨z, hz⟩, y) :=
    SectionFamily.eval_lift g hg y z h h.symm
  have hc (y : L _⦋0⦌) : (SectionFamily.lift g hg).app _ y ∈ vertices t p := fun z hz => by
    have hσ := (σ_naturality_apply (SectionFamily.lift g hg) 0 y).symm
    have hz' : t.app _ z = (SSet.const s : L ⟶ S).app _ (L.σ 0 y) := hz.trans
      ((congrArg ((SectionFamily.proj t p).app _) hσ).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (SectionFamily.lift_proj g hg) _) _))
    have hm := mem_fibre_of_app_eq _ hz'
    rw [SectionFamily.eval_congr hσ rfl hz (hz.trans (congrArg _ hσ)), hv _ _ _ hm]
    exact he _ _
  let h : L ⟶ (limitsAlong t p : SSet.{u}) :=
    Subcomplex.lift (SectionFamily.lift g hg) (range_le_fullSubcomplex _ hc)
  have hw : (snd (fibre t s : SSet.{u}) L ≫ SectionFamily.lift g hg) ≫ SectionFamily.proj t p =
      (fst _ _ ≫ (fibre t s).ι) ≫ t := by
    rw [Category.assoc, SectionFamily.lift_proj, Category.assoc, fibre_ι_comp, comp_const,
      comp_const]
  exact ⟨Subcomplex.lift h (range_le_fibre _ _ _ (SectionFamily.lift_proj g hg)),
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
      hv z.2 z.1.1 (SectionFamily.app_eq_of_comp_eq hw z) z.1.2⟩

/-- Maps to the sections over a vertex are determined by the values. -/
theorem fibre_hom_ext {L : SSet.{u}} {f g : L ⟶ fibre (proj t p) s}
    (h : (fibre t s : SSet.{u}) ◁ f ≫ fibreEval t p s = _ ◁ g ≫ fibreEval t p s) : f = g := by
  refine (cancel_mono (fibre (proj t p) s).ι).1 ((cancel_mono (limitsAlong t p).ι).1
    (SectionFamily.hom_ext ?_ fun z y h₁ h₂ => ?_))
  · simp only [Category.assoc, fibre_ι_comp, comp_const]
  · have hy : t.app _ y = (SSet.const s : L ⟶ S).app _ z := h₁.trans (ConcreteCategory.congr_hom
      (NatTrans.congr_app (show ((f ≫ _) ≫ _) ≫ SectionFamily.proj t p = SSet.const s by
        simp only [Category.assoc, fibre_ι_comp, comp_const]) _) z)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h _)
      ((⟨y, mem_fibre_of_app_eq _ hy⟩, z) : ((fibre t s : SSet.{u}) ⊗ L : SSet.{u}).obj _)

variable (t p s) in
/-- **The fibres of the family of limits** are the coCartesian sections over the fibres of `t`. -/
theorem exists_fibreIso : ∃ φ : (fibre (proj t p) s : SSet.{u}) ≅ sectionsOver p (fibre t s).ι,
    (fibre t s : SSet.{u}) ◁ φ.hom ≫ sectionFamily p (fst _ Δ[0] ≫ (fibre t s).ι)
      (stdSimplex.obj₀Equiv.symm 0) = fibreEval t p s := by
  obtain ⟨f, hf⟩ := exists_hom_sectionsAt (g := fst _ Δ[0] ≫ (fibre t s).ι)
    (t := stdSimplex.obj₀Equiv.symm 0) (fibreEval t p s) (by rw [fibreEval_comp, baseAt_fst])
    isCoCartesianEdge_fibreEval
  obtain ⟨g, hg⟩ := exists_hom_fibre (sectionFamily p (fst _ Δ[0] ≫ (fibre t s).ι)
    (stdSimplex.obj₀Equiv.symm 0)) (by rw [sectionFamily_comp, baseAt_fst])
    isCoCartesianEdge_sectionFamily
  exact ⟨⟨f, g, fibre_hom_ext (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, hf,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]),
    sectionsAt_hom_ext (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hf, hg,
      MonoidalCategory.whiskerLeft_id, Category.id_comp])⟩, hf⟩

end InfinityCat.limitsAlong
