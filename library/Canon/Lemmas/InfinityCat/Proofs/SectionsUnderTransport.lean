import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.FinalTransport
import Canon.Lemmas.InfinityCat.Proofs.SectionsUnderVertex
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Maps out of a vertex into the values of a final section

Let `r : C ⟶ K` be a map over `S`, let `c` be a vertex of the total space of `q : X ⟶ S` over an
initial vertex, and let some section over `K` be free on `c`.  If a section over `K` with an edge
from its restriction to a section `N` over `C` is strongly final among these, restricting families
of arrows from `c` and transporting them along the values of the edge is a weak equivalence to the
families of arrows from `c` to the values of `N`.

Route: restriction is left adjoint to taking the final section, and sends free sections to free
ones; `IsTransport.isWeakEquivalence_of_isStronglyFinal` makes this precise.

## Main results

* `InfinityCat.MarkedPair.sectionsUnder.exists_fibreIso`: the fibres.
* `InfinityCat.MarkedPair.sectionsUnder.isWeakEquivalence_transport`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K C : SSet.{u}} {q : X ⟶ S} {c : X _⦋0⦌} {v : K ⟶ S} {u : C ⟶ S}

/-- The values of one section. -/
abbrev valueMap (b : (sectionsOver q v) _⦋0⦌) : K ⟶ X :=
  lift (𝟙 K) (SSet.const b) ≫ valuesOver q v

/-- A constant family of sections has the values of the section. -/
theorem whiskerLeft_const_valuesOver {L : SSet.{u}} (b : (sectionsOver q v) _⦋0⦌) :
    K ◁ (SSet.const b : L ⟶ sectionsOver q v) ≫ valuesOver q v = fst K L ≫ valueMap b := by
  rw [← Category.assoc (fst K L)]
  congr 1

namespace sectionsUnder

/-- The fibre of the sections under `c` at a section is the space of the families of arrows from
`c` to its values. -/
theorem exists_fibreIso (b : (sectionsOver q v) _⦋0⦌) :
    ∃ i : pullback (proj q c v) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ sectionsOver q v) ≅
        mapOver (valueMap b) (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)),
      K ◁ i.hom ≫ mapOver.ev _ _ = K ◁ pullback.fst _ _ ≫ family q c v ∧
        K ◁ (i.inv ≫ pullback.fst _ _) ≫ family q c v = mapOver.ev _ _ := by
  let fg := altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)
  let F := pullback (proj q c v) (SSet.const b : (Δ[0] : SSet.{u}) ⟶ sectionsOver q v)
  have hF : (K ◁ pullback.fst (proj q c v) (SSet.const b) ≫ family q c v) ≫ fg =
      fst K F ≫ valueMap b := by
    rw [Category.assoc, family_forget, ← MonoidalCategory.whiskerLeft_comp_assoc,
      pullback.condition, comp_const, whiskerLeft_const_valuesOver]
  obtain ⟨g, hg, hgf⟩ := exists_lift (c := c) (SSet.const b : mapOver (valueMap b) fg ⟶ _)
    (mapOver.ev (valueMap b) fg) (by rw [mapOver.ev_comp, whiskerLeft_const_valuesOver])
  refine ⟨⟨mapOver.curry _ fg (K ◁ pullback.fst _ _ ≫ family q c v) hF, pullback.lift g (stdSimplex.isTerminalObj₀.from _)
    (by rw [hg, comp_const]), ?_, ?_⟩, mapOver.whiskerLeft_curry_ev _ fg _ hF,
    by rw [pullback.lift_fst, hgf]⟩
  · refine pullback.hom_ext (hom_ext ?_ ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, hg, Category.id_comp,
        pullback.condition, comp_const, comp_const]
    · rw [Category.assoc, pullback.lift_fst, MonoidalCategory.whiskerLeft_comp_assoc, hgf,
        mapOver.whiskerLeft_curry_ev, Category.id_comp]
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_curry_ev,
      ← MonoidalCategory.whiskerLeft_comp_assoc, pullback.lift_fst, hgf,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable (r : C ⟶ K) (hr : r ≫ v = u)

/-- Restriction of sections lifts to the sections under `c`. -/
theorem exists_restrictionUnder :
    ∃ ρ : sectionsUnder q c v ⟶ sectionsUnder q c u,
      ρ ≫ proj q c u = proj q c v ≫ restriction q r hr ∧
        C ◁ ρ ≫ family q c u = r ▷ _ ≫ family q c v :=
  exists_lift _ _ (by
    rw [Category.assoc, family_forget, MonoidalCategory.whiskerLeft_comp_assoc,
      restriction_family, whisker_exchange_assoc])

/-- **Transport to a final section**: if the section `b` with its arrow `e` to `N` is strongly
final and some section over `K` is free on `c`, restricting the families of arrows from `c` to the
values of `b` and transporting them along those of `e` is a weak equivalence. -/
theorem isWeakEquivalence_transport [Quasicategory X] [Quasicategory S] [InnerFibration q]
    (hc : IsStronglyInitial (q.app _ c))
    (hfree : ∃ y : (sectionsUnder q c v) _⦋0⦌, ∀ x : K _⦋0⦌, IsCoCartesianEdge q
      (homotopyEdge (altSlice.pointCylinder c) ((family q c v).app _ (x, y))).edge)
    {N : (sectionsOver q u) _⦋0⦌} {w : (overObjects (restriction q r hr) N) _⦋0⦌}
    (hw : IsStronglyFinal w) {b : (sectionsOver q v) _⦋0⦌}
    (hb : (overObjects.base (restriction q r hr) N).app _ w = b) {e : Δ[1] ⟶ sectionsOver q u}
    (he : overObjects.homotopy (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) = snd _ _ ≫ e)
    (Ψ : mapOver (valueMap b) (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)) ⟶
      mapOver (valueMap N) (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)))
    (H : (C ⊗ mapOver (valueMap b) (altSlice.forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))) ⊗
      Δ[1] ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X))
    (h₀ : ι₀ ≫ H = r ▷ _ ≫ mapOver.ev _ _)
    (hH : H ≫ altSlice.forget _ = fst C _ ▷ Δ[1] ≫ C ◁ e ≫ valuesOver q u)
    (h₁ : ι₁ ≫ H = C ◁ Ψ ≫ mapOver.ev _ _) :
    HigherCat.IsWeakEquivalence Ψ := by
  subst hb
  obtain ⟨y, hy⟩ := hfree
  obtain ⟨ρ, hρ, hρf⟩ := exists_restrictionUnder (c := c) r hr
  obtain ⟨i, hi, -⟩ := exists_fibreIso (c := c) ((overObjects.base (restriction q r hr) N).app _ w)
  obtain ⟨j, -, hj⟩ := exists_fibreIso (c := c) N
  have hy' : IsStronglyInitial (ρ.app _ y) := isStronglyInitial_of_isCoCartesianEdge hc fun x => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hρf (op ⦋0⦌))
      ((x, y) : (C ⊗ sectionsUnder q c v : SSet.{u}).obj (op ⦋0⦌))
    exact (congrArg (fun a => IsCoCartesianEdge q (homotopyEdge (altSlice.pointCylinder c) a).edge)
      h).mpr (hy _)
  let F := pullback (proj q c v) (SSet.const ((overObjects.base (restriction q r hr) N).app _ w) :
    (Δ[0] : SSet.{u}) ⟶ sectionsOver q v)
  let κ : F ⊗ Δ[1] ⟶ sectionsOver q u := overObjects.homotopy (SSet.const w)
  have hκ : κ = snd F Δ[1] ≫ e := by
    rw [show κ = overObjects.homotopy (SSet.const w : F ⟶ _) from rfl,
      show (SSet.const w : F ⟶ _) = stdSimplex.isTerminalObj₀.from F ≫
        (SSet.const w : (Δ[0] : SSet.{u}) ⟶ _) from (comp_const _ _).symm,
      overObjects.homotopy_comp, he, whiskerRight_snd_assoc]
  have hl : ((α_ C F Δ[1]).inv ≫ (C ◁ i.hom) ▷ Δ[1] ≫ H) ≫ altSlice.forget _ =
      C ◁ κ ≫ valuesOver q u := by
    simp only [Category.assoc, hH, hκ, MonoidalCategory.whiskerLeft_comp]
    simp only [← Category.assoc]
    refine congrArg (fun f => (f ≫ C ◁ e) ≫ valuesOver q u) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> rfl
  obtain ⟨H', hH'κ, hH'⟩ := exists_lift (c := c) κ _ hl
  have hend₀ : C ◁ (ι₀ : F ⟶ F ⊗ Δ[1]) ≫ (α_ C F Δ[1]).inv ≫ (C ◁ i.hom) ▷ Δ[1] ≫ H =
      C ◁ i.hom ≫ ι₀ ≫ H := by
    simp only [← Category.assoc]
    congr 1
  have hend₁ : C ◁ (ι₁ : F ⟶ F ⊗ Δ[1]) ≫ (α_ C F Δ[1]).inv ≫ (C ◁ i.hom) ▷ Δ[1] ≫ H =
      C ◁ i.hom ≫ ι₁ ≫ H := by
    simp only [← Category.assoc]
    congr 1
  have hT : IsTransport (proj q c u) (pullback.fst _ _ ≫ ρ) κ (i.hom ≫ Ψ ≫ j.inv) := by
    refine ⟨H', hom_ext ?_ ?_, hH'κ, hom_ext ?_ ?_⟩
    · rw [Category.assoc, hH'κ, overObjects.ι₀_homotopy,
        Category.assoc (pullback.fst _ _) ρ, hρ, pullback.condition_assoc, ← Category.assoc,
        const_comp, comp_const, const_comp]
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, hH', MonoidalCategory.whiskerLeft_comp_assoc,
        hρf, hend₀, h₀, whisker_exchange_assoc,
        whisker_exchange_assoc, hi]
    · rw [Category.assoc, hH'κ, overObjects.ι₁_homotopy, Category.assoc, Category.assoc,
        Category.assoc, pullback.condition, comp_const, comp_const, comp_const, comp_const]
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, hH',
        hend₁, h₁, Category.assoc, Category.assoc,
        MonoidalCategory.whiskerLeft_comp_assoc C i.hom,
        MonoidalCategory.whiskerLeft_comp_assoc C Ψ, hj]
  have := quasicategory_sectionsOver (q := q) inferInstance u
  have hw' := hT.isWeakEquivalence_of_isStronglyFinal leftFibrations_proj leftFibrations_proj hρ
    (isStronglyInitial_of_isCoCartesianEdge hc hy) hy' rfl hw
  exact (isWeakEquivalence_of_inverse _ _ j.inv_hom_id j.hom_inv_id).of_comp_right
    ((isWeakEquivalence_of_inverse _ _ i.hom_inv_id i.inv_hom_id).of_comp_left hw')

end sectionsUnder

end InfinityCat.MarkedPair

end
