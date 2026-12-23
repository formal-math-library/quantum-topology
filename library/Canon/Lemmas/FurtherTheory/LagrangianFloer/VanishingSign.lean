/-
The exchange of the sheets of a double cover changes the sign of the pull back of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ResolvedCone

/-!
# The sign of the pull back of vanishing cycles

The exchange of the sheets of a double cover changes the sign of odd functions.  So it changes the
sign of the map of vanishing cycles, in the derived category.

## Main results

* `FurtherTheory.LagrangianFloer.Q_map_vanishingCyclesMap_neg`: the map given by `-c`.
* `FurtherTheory.LagrangianFloer.localSystemMap_eq_neg`: the map of local systems given by the other
  sheet.
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Cycles

/-- The change of sign of both parts of a map of mapping cones is that of the map. -/
theorem mappingConeMap_neg {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K L K' L' : CochainComplex C ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (h : φ ≫ b = a ≫ φ') (h' : φ ≫ (-b) = (-a) ≫ φ') :
    CochainComplex.mappingCone.map φ φ' (-a) (-b) h' =
      -CochainComplex.mappingCone.map φ φ' a b h := by
  ext n
  simp [CochainComplex.mappingCone.ext_from_iff φ (n + 1) n rfl, CochainComplex.mappingCone.map]

variable {k : Type} [CommRing k] {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) {f : U → ℂ} {f' : U' → ℂ} {l : C(expCover f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) {C : SheafComplex k U} {C' : SheafComplex k U'}
  (c : C ⟶ (directImageFunctor k G).obj C')

omit c in
theorem restrictHom_neg (s : C ⟶ (directImageFunctor k G).obj C') :
    restrictHom k h (-s) = -restrictHom k h s :=
  (AddMonoidHom.mk' (restrictHom k h) (restrictHom_add h)).map_neg s

omit c in
/-- The map of cones given by `-s` and `-t`. -/
theorem restrictCone_neg {D : SheafComplex k U} {a : C ⟶ D} {D' : SheafComplex k U'} {a' : C' ⟶ D'}
    (s : C ⟶ (directImageFunctor k G).obj C') (t : D ⟶ (directImageFunctor k G).obj D')
    (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    (w' : a ≫ (-t) = (-s) ≫ (directImageFunctor k G).map a') :
    restrictCone h (-s) (-t) w' = -restrictCone h s t w := by
  simp only [restrictCone, restrictHom_neg]
  exact (congrArg (_ ≫ ·) (mappingConeMap_neg _ _ _ _ _ _)).trans
    (Preadditive.comp_neg _ _)

/-- In the derived category, the map of vanishing cycles is given by any extension of the map of
coefficients to the resolutions on the covers. -/
theorem Q_map_vanishingCyclesMap_eq {e : (resolution k _).obj
      ((inverseImageFunctor k (expProjection f)).obj C) ⟶
        (directImageFunctor k (expCoverMap hl)).obj
          ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj C'))}
    (he : (toCoverDirectImage k f).app C ≫ coverHom hl e =
      c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C')) :
    DerivedCategory.Q.map (vanishingCyclesMap k h hl c) =
      DerivedCategory.Q.map (restrictCone h c (coverHom hl e) he) :=
  have := (resolution_spec k ((inverseImageFunctor k (expProjection f')).obj C')).2.2.1
  Q_map_restrictCone_eq_of_extension h hl _ _

/-- **The sign of the map of vanishing cycles** in the derived category is that of the map of
coefficients. -/
theorem Q_map_vanishingCyclesMap_neg : DerivedCategory.Q.map (vanishingCyclesMap k h hl (-c)) =
    -DerivedCategory.Q.map (vanishingCyclesMap k h hl c) := by
  obtain ⟨e, he⟩ := exists_resolution_map k hl c
  have he' : (toCoverDirectImage k f).app C ≫ (-coverHom hl e) =
      (-c) ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C') :=
    (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg he).trans
      (Preadditive.neg_comp _ _).symm)
  exact (Q_map_vanishingCyclesMap_eq h hl (-c) (e := -e) he').trans
    ((congrArg DerivedCategory.Q.map (restrictCone_neg h c (coverHom hl e) he he')).trans
      ((DerivedCategory.Q.map_neg).trans
        (congrArg Neg.neg (Q_map_vanishingCyclesMap_eq h hl c he).symm)))

end Cycles

section LocalSystem

variable {k : Type} [CommRing k] {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q]
  {p : Q → U} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'} (hp : IsDoubleCovering p)
  (hp' : IsDoubleCovering p') (G : C(U', U)) {m l : C(Q', Q)} (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) (hl : ∀ y, p (l y) = G (p' y))
  (hl' : ∀ y z, p' y = p' z → l y = l z → y = z)

/-- **The exchange of the sheets changes the sign of the map of local systems.** -/
theorem localSystemMap_eq_neg (h : ∀ y, l y = hp.sheetSwap (m y)) :
    localSystemMap k hp hp' G l hl hl' = -localSystemMap k hp hp' G m hm hm' := by
  refine localSystem_hom_ext fun V s => ?_
  refine (localSystemMap_localSection hp hp' G l hl hl' V s).trans (Eq.trans ?_
    (congrArg Neg.neg (localSystemMap_localSection hp hp' G m hm hm' V s)).symm)
  refine Eq.trans (congrArg _ (Subtype.ext (funext fun y => ?_))) (map_neg _ _)
  have hy := mapsTo_preimage G m hm V y.2
  exact (congrArg s.1 (Subtype.ext (h y.1))).trans (s.2.2 (m y.1) hy
    (show p (hp.sheetSwap (m y.1)) ∈ V from (hp.apply_otherPoint _).symm ▸ hy))

end LocalSystem

end FurtherTheory.LagrangianFloer

end
