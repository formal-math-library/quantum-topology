import Canon.Lemmas.LanglandsSatake.Exact.CostalkTransport
import Canon.Lemmas.LanglandsSatake.Exact.SupportedClosed

/-!
# Costalks of a complex and of its dual from a local form

If over an open a holonomic complex is the direct image of `N` along a closed immersion `ι`, then
at a point of the open its costalk, and that of its dual, is zero off the image of `ι` and bounded
as those of `N` and of the dual of `N` on it.

## Main results

* `LanglandsSatake.isGE_costalk_of_localForm`
* `LanglandsSatake.isGE_costalk_dual_of_localForm`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison

noncomputable section

namespace LanglandsSatake

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- Duality commutes with restriction to an open on holonomic complexes. -/
theorem nonempty_holDual_holPull_openInclusion_iso (T : SmoothVariety k) (W : T.obj.left.Opens)
    (K : Hol.{w} T) :
    Nonempty ((P.holDual _).obj (.op ((P.holPull (openInclusion T W)).obj K)) ≅
      (P.holPull (openInclusion T W)).obj ((P.holDual T).obj (.op K))) := by
  let j := openInclusion T W
  obtain ⟨e⟩ := I.operations.nonempty_star_iso_pull j
  exact ⟨(P.holDual _).mapIso (((P.holPull j).mapIso (P.holBiduality T |>.app K)).op.symm) ≪≫
    e.app ((P.holDual T).obj (.op K))⟩

variable {T T₀ : SmoothVariety k} (W : T.obj.left.Opens) (ι : T₀ ⟶ restrictOpen T W)
  [IsClosedImmersion (toSchemeHom ι)] (K : Hol.{w} T) (N : Hol.{w} T₀)
  (e : (P.holPull (openInclusion T W)).obj K ≅ (P.holPush ι).obj N)
  (x : point (k := k) ⟶ restrictOpen T W)

include I in
/-- Off the image of a closed immersion the costalks of a direct image vanish. -/
theorem isZero_costalk_closedPush (hx : pointImage x ∉ Set.range (toSchemeHom ι)) :
    IsZero ((P.holPull x).obj ((P.holPush ι).obj N)) := by
  let O := I.operations
  let U : (restrictOpen T W).obj.left.Opens :=
    ⟨_, (toSchemeHom ι).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : toSchemeHom ι ⁻¹ᵁ U = ⊥ :=
    TopologicalSpace.Opens.ext (Set.eq_empty_iff_forall_notMem.2 fun p hp => hp ⟨p, rfl⟩)
  have hN : O.vanishesOn T₀ (toSchemeHom ι ⁻¹ᵁ U) N := by
    rw [hU]; exact O.vanishesOn_bot N
  obtain ⟨x', hx'⟩ := exists_lift_openInclusion (U := U) x hx
  subst hx'
  exact ((O.pull x').map_isZero (O.vanishesOn_push ι hN)).of_iso
    ((O.pullComp x' (openInclusion _ U)).some.app _).symm

omit [IsAlgClosed k] in
/-- Composing the restriction to an open with a point gives the costalk at the point. -/
theorem nonempty_costalk_restrict_iso :
    Nonempty ((P.holPull x).obj ((P.holPull (openInclusion T W)).obj K) ≅
      (P.holPull (x ≫ openInclusion T W)).obj K) :=
  ⟨(P.nonempty_holPullComp x (openInclusion T W)).some.app K⟩

include I e in
/-- **Costalks from a local form.** -/
theorem isGE_costalk_of_localForm {a : ℤ}
    (h : ∀ z : point ⟶ T₀, z ≫ ι = x → ((shriekPullback z.hom).obj N.obj).IsGE a) :
    ((shriekPullback (x ≫ openInclusion T W).hom).obj K.obj).IsGE a := by
  obtain ⟨c⟩ := nonempty_costalk_restrict_iso W K x
  suffices h' : ((P.holPull x).obj ((P.holPush ι).obj N)).obj.IsGE a from
    haveI : DerivedCategory.TStructure.t.IsGE ((holonomicComplexes _).ι.obj
      ((P.holPull x).obj ((P.holPush ι).obj N))) a := h'
    DerivedCategory.TStructure.t.isGE_of_iso ((holonomicComplexes _).ι.mapIso
      ((P.holPull x).mapIso e.symm ≪≫ c)) a
  by_cases hx : pointImage x ∈ Set.range (toSchemeHom ι)
  · obtain ⟨z, hz⟩ := exists_point_lift ι x hx
    subst hz
    exact isGE_costalk_closedPush P ι N.property z (h z rfl)
  · exact (DerivedCategory.isGE_iff _ _).2 fun i _ =>
      (DerivedCategory.homologyFunctor _ i).map_isZero
        ((holonomicComplexes _).ι.map_isZero (isZero_costalk_closedPush I W ι N x hx))

include I e in
/-- **Costalks of the dual from a local form.** -/
theorem isGE_costalk_dual_of_localForm {a : ℤ}
    (h : ∀ z : point ⟶ T₀, z ≫ ι = x →
      ((shriekPullback z.hom).obj ((duality T₀.obj).obj (.op N.obj))).IsGE a) :
    ((shriekPullback (x ≫ openInclusion T W).hom).obj
      ((duality T.obj).obj (.op K.obj))).IsGE a := by
  obtain ⟨d⟩ := nonempty_holDual_holPull_openInclusion_iso I T W K
  obtain ⟨g⟩ := I.closedDual ι ‹_›
  exact isGE_costalk_of_localForm I W ι ((P.holDual T).obj (.op K)) ((P.holDual T₀).obj (.op N))
    (d.symm ≪≫ (P.holDual _).mapIso e.symm.op ≪≫ (g.app (.op N)).symm) x h

end LanglandsSatake

end
