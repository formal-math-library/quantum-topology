import Canon.Lemmas.LanglandsStatement.GrassmannianValue.HalfTwistedSimple
import Canon.Lemmas.LanglandsStatement.GrassmannianValue.RootPullback
import Canon.Lemmas.LanglandsStatement.HalfTwistedColimits
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DirectSum

/-!
# Two copies of the simple crystal

For the trivial group the direct sum of two copies of a half-twisted sheaf on the gerbe of roots
gives a half-twisted sheaf on the local Hecke spaces.  At a rational point of the curve it is two
copies of the simple crystal of the cocharacter zero: perverse, with the same support, and not
simple.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_dmodPullback_iso_biprod`: pullback of direct sums.
* `LanglandsStatement.exists_isHalfTwisted_isPerverse_not_isSimplePerverse`: the two copies.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsTheory SatakeTheory

noncomputable section

/-- The pullback of crystals keeps direct sums. -/
theorem DerivedGeometry.ClassicalPrestack.nonempty_dmodPullback_iso_biprod {k : Type u} [Field k]
    [CharZero k] {X Y : ClassicalPrestack k} (g : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    {F F₁ F₂ : (Prestack.QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌}
    (e : stableObj (SheafSuspensions.qcoh_stable_colimits Y.deRham).1 F ≅
      stableObj _ F₁ ⊞ stableObj _ F₂) :
    Nonempty (stableObj (SheafSuspensions.qcoh_stable_colimits X.deRham).1
      ((dmodPullback g).app _ F) ≅ stableObj _ ((dmodPullback g).app _ F₁) ⊞
        stableObj _ ((dmodPullback g).app _ F₂)) := by
  let Φ := StableHomotopy.map (SheafSuspensions.qcoh_stable_colimits Y.deRham).1
    (SheafSuspensions.qcoh_stable_colimits X.deRham).1 (dmodPullback g)
  have : Φ.Additive := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
      (hC := (SheafSuspensions.qcoh_stable_colimits Y.deRham).1)
      (hD := (SheafSuspensions.qcoh_stable_colimits X.deRham).1) (F := dmodPullback g)
      (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (deRhamMap g))
    infer_instance
  have := preservesBinaryBiproducts_of_preservesBiproducts Φ
  have i : Φ.obj (stableObj _ F) ≅ Φ.obj (stableObj _ F₁) ⊞ Φ.obj (stableObj _ F₂) :=
    Φ.mapIso e ≪≫ Φ.mapBiprod _ _
  exact ⟨i⟩

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Two copies of the simple crystal**: for the trivial group some half-twisted sheaf is perverse
at a rational point, with the support of the simple crystal of the cocharacter zero, and not
simple. -/
theorem exists_isHalfTwisted_isPerverse_not_isSimplePerverse
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (M : (localHeckeSheaves k k X) _⦋0⦌)
      (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))),
      IsHalfTwisted M ∧ IsPerverse _ (fibreRestriction M hM x) ∧
        ¬ IsSimplePerverse _ (fibreRestriction M hM x) ∧
        IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0)) ∧
        ¬ IsSupportedIn _ (fibreRestriction M hM x)
          (pointsOver x (orbitClosurePoints (TrivialGroup.borelTorus k) x 0 \
            orbitPoints (TrivialGroup.borelTorus k) x 0)) := by
  obtain ⟨F₁, hF₁, h⟩ := exists_halfTwisted_restriction X 0 0
  obtain ⟨-, hs, -, -, -⟩ := h.isSimpleOfWeightAt x (isHalfTwisted_heckeSheaf 0 hF₁)
  obtain ⟨w, hw, ⟨j⟩⟩ := h.exists_pointValue x
  obtain ⟨F, hF⟩ := exists_stableObj_eq (stableObj (SheafSuspensions.qcoh_stable_colimits
    (squareRootGerbe (baseLine k)).deRham).1 F₁ ⊞ stableObj _ F₁)
  have ht : F ∈ (halfTwisted (baseLine k)).obj (op ⦋0⦌) :=
    (vertex_mem_fullSubcomplex_iff _).2 fun ε hε =>
      have h₁ := (vertex_mem_fullSubcomplex_iff _).1 hF₁ ε hε
      (isInvolutiveLoop_of_mem_automorphismLoops (fun P => (gerbeNeg (baseLine k)).hom_inv_id_app P)
        hε).isNegatedBy_of_iso_biprod (eqToIso hF) h₁ h₁
  obtain ⟨i⟩ := ClassicalPrestack.nonempty_dmodPullback_iso_biprod (grassmannianRoot X 0)
    (eqToIso hF)
  rw [← grassmannianRestriction_heckeSheaf, ← grassmannianRestriction_heckeSheaf] at i
  obtain ⟨i⟩ := ClassicalPrestack.nonempty_dmodPullback_iso_biprod
    (grassmannianGerbeAt.inclusion (H := k) x) i
  have hz := (hs.2 _ hs.1 (𝟙 _) fun w _ f g hfg => by simpa using hfg).1 inferInstance
  have hv : ¬ ValueVanishes _ (fibreRestriction (heckeSheaf X 0 F) rfl x) w 0 := fun hv =>
    (valueVanishes_iff_ne_zero hw j.symm 0).1 ((valueVanishes_iff_of_iso_biprod i).1 hv).1 rfl
  exact ⟨heckeSheaf X 0 F, rfl, isHalfTwisted_heckeSheaf 0 ht, isPerverse_of_iso_biprod i hs.1 hs.1,
    not_isSimplePerverse_of_iso_biprod i hs.1 hz hz, isSupportedIn_zero_of_trivialGroup hw hv⟩

end LanglandsStatement
