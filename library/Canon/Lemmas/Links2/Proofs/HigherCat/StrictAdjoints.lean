import Canon.Lemmas.Links2.Proofs.HigherCat.StrictModel
import Canon.CobordismLurie.HomotopyBicategory.Proofs.MarkedAdjoints
import Canon.CobordismLurie.HomotopyBicategory.Proofs.AdjunctionTransfer

/-!
# Strict adjoints and adjoints up to paths

A morphism of an injectively fibrant n-fold Segal space has a right adjoint, with a unit and a
counit between strict composites, exactly when its point has one in the bisimplicial space of
1-morphisms and 2-morphisms, with a unit and a counit on a 4-simplex. The same holds for left
adjoints.

## Main results

* `Published2.Links.HigherCat.exists_isAdjointPair_right_iff`
* `Published2.Links.HigherCat.exists_isAdjointPair_left_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open CobordismLow.DimensionTwo.DualPart
open Canon.MultiSimplicialSpace
open scoped Bicategory

namespace Published2.Links.HigherCat

/-- Every point of the first line is an object. -/
theorem exists_lineObject_eq {m : ℕ} {P : Canon.MultiSimplicialSpace.{0} (m + 1)}
    (z : ((firstLine P) _⦋0⦌) _⦋0⦌) : ∃ p : P.Object, lineObject p = z := by
  let q : Canon.MultiSimplex.zero (m + 1) ⟶
      (Canon.MultiSimplex.cons m).obj (⦋0⦌, Canon.MultiSimplex.zero m) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  refine ⟨(P.map q.op).app _ z, ?_⟩
  refine (map_map_app P q _ z).trans ((congrArg (fun r => (P.map (Quiver.Hom.op r)).app (op ⦋0⦌) z)
    (show _ = 𝟙 _ from funext fun i => ?_)).trans ?_)
  · refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id _) _) z

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)} {x y : X.Object}
  (hX : Canon.IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
  (hr : ∀ a, IsSegalSpace ((firstTwo X).obj a))
  (hc : ∀ b, IsSegalSpace (firstTwo X ⋙ (evaluation _ _).obj b))

/-- A morphism as a 1-morphism of the bicategory of the pinned space. -/
noncomputable abbrev strictMor (f : (Hom x y).Object) : strictObj hr hc x ⟶ strictObj hr hc y :=
  strictArr hr hc f

include hX in
/-- Every arrow between the marks of two objects is isomorphic to a morphism between them. -/
theorem exists_strictArr_iso (g : strictObj hr hc x ⟶ strictObj hr hc y) :
    ∃ f : (Hom x y).Object, Nonempty (strictMor hr hc f ≅ g) := by
  have hg : pinnedMarks (firstTwo X) (N := 1) (b := 0) (MarkedArr.edge g) =
      objectMark ∘ ![x, y] := by
    funext i
    refine (pinnedMarks_apply _ _ i).trans ?_
    fin_cases i
    · refine (congrArg (fun θ => markOf _ (levelMap θ _)) SimplexCategory.δ_one_eq_const).symm.trans
        (MarkedArr.start_eq g)
    · refine (congrArg (fun θ => markOf _ (levelMap θ _))
        SimplexCategory.δ_zero_eq_const).symm.trans (MarkedArr.end_eq g)
  obtain ⟨m, hm⟩ := mem_range_markFibreι _ hg
  obtain ⟨c, hc'⟩ := (isWeakEquivalence_homToMarkFibre hX x y (op ⦋0⦌)).bijective_mapπ₀.2
    (SSet.π₀.mk m)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨f, rfl⟩ := exists_lineObject_eq z
  have e : SSet.π₀.mk (strictArr hr hc f).edge = SSet.π₀.mk (MarkedArr.edge g) := by
    rw [← hm]
    exact π₀_mk_app_eq (((markFibreι (firstTwo X) (objectMark ∘ ![x, y])).app (op ⦋0⦌)))
      ((SSet.mapπ₀_mk _ _).symm.trans hc')
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := (isMarked_pinned hr hc).isPinned.segal 1)
    (p := (strictArr hr hc f).point) (q := MarkedArr.point g) e
  exact ⟨f, ⟨isoOfCell i⟩⟩

include hX hN in
/-- Morphisms with adjoint images are adjoint. -/
theorem isAdjointPair_of_adjunction {f : (Hom x y).Object} {g : (Hom y x).Object}
    (adj : Bicategory.Adjunction (strictMor hr hc f) (strictMor hr hc g)) :
    Canon.MultiSimplicialSpace.IsAdjointPair f g := by
  obtain ⟨b, β, hβ⟩ := exists_isComposite_of_isSegalSpace hX hN.isSegalSpace_direction_zero f g
  obtain ⟨a, α, hα⟩ := exists_isComposite_of_isSegalSpace hX hN.isSegalSpace_direction_zero g f
  have : ∀ x y, ((strictModel hr hc hX hN).hom x y).Full := fun x y =>
    inferInstanceAs (strictHom hr hc hX hN x y).Full
  have : ∀ x y, ((strictModel hr hc hX hN).hom x y).Faithful := fun x y =>
    inferInstanceAs (strictHom hr hc hX hN x y).Faithful
  obtain ⟨u, v, h₁, h₂⟩ := (strictModel hr hc hX hN).exists_isZigzag ⟨β, hβ⟩ ⟨α, hα⟩ adj
  exact isAdjointPair_of_isZigzag hX hN h₁ h₂

variable (hc₁ : IsCompleteSegalSpace (firstTwo X _⦋1⦌))
  (hc₂ : IsCompleteSegalSpace (firstTwo X _⦋2⦌))

include hX hN hr hc hc₁ hc₂

/-- A morphism has a right adjoint exactly when its point has one up to paths. -/
theorem exists_isAdjointPair_right_iff (f : (Hom x y).Object) :
    (∃ g : (Hom y x).Object, Canon.MultiSimplicialSpace.IsAdjointPair f g) ↔
      ∃ r, AdmitsAdjoints.IsAdjointPair (firstTwo X) (cellVertex f.1) r := by
  have := (hr (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨ω, hω, e, -⟩ := exists_isAdjunctionCell hX hN.isSegalSpace_direction_zero hg
    exact ⟨_, ω, hω, HigherCat.Bridge.exists_isIso_of_π₀_eq (congrArg SSet.π₀.mk e.symm),
      HigherCat.Bridge.exists_isIso_of_π₀_eq rfl⟩
  · intro h
    rw [← mapPoint_strictArr hr hc f] at h
    obtain ⟨g, ⟨adj⟩⟩ := (HomotopyBicategory.exists_isAdjointPair_right_iff (hrows := hr)
      (hcols := hc) hc₁ hc₂ (strictMor hr hc f)).1 h
    obtain ⟨g', ⟨i⟩⟩ := exists_strictArr_iso hX hr hc g
    exact ⟨g', isAdjointPair_of_adjunction hX hN hr hc (adj.ofIsoRight i.symm)⟩

/-- A morphism has a left adjoint exactly when its point has one up to paths. -/
theorem exists_isAdjointPair_left_iff (f : (Hom x y).Object) :
    (∃ g : (Hom y x).Object, Canon.MultiSimplicialSpace.IsAdjointPair g f) ↔
      ∃ l, AdmitsAdjoints.IsAdjointPair (firstTwo X) l (cellVertex f.1) := by
  have := (hr (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨ω, hω, -, e⟩ := exists_isAdjunctionCell hX hN.isSegalSpace_direction_zero hg
    exact ⟨_, ω, hω, HigherCat.Bridge.exists_isIso_of_π₀_eq rfl,
      HigherCat.Bridge.exists_isIso_of_π₀_eq (congrArg SSet.π₀.mk e.symm)⟩
  · intro h
    rw [← mapPoint_strictArr hr hc f] at h
    obtain ⟨g, ⟨adj⟩⟩ := (HomotopyBicategory.exists_isAdjointPair_left_iff (hrows := hr)
      (hcols := hc) hc₁ hc₂ (strictMor hr hc f)).1 h
    obtain ⟨g', ⟨i⟩⟩ := exists_strictArr_iso hX hr hc g
    exact ⟨g', isAdjointPair_of_adjunction hX hN hr hc (adj.ofIsoLeft i.symm)⟩

end Published2.Links.HigherCat
