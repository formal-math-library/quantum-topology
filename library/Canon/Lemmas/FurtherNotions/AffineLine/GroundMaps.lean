import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.HomComplexSquares

/-!
# Maps out of the ground ring in degree zero

The morphisms of degree `p` from the ground ring, as a complex in degree zero, to a complex of
modules are the elements of degree `p`, compatibly with the differentials and with chain maps.

## Main definitions and results

* `FurtherNotions.groundComplex K`: the ground ring in degree zero.
* `FurtherNotions.groundValue N p`: a morphism of degree `p` is its value at one.
* `FurtherNotions.groundValue_d`, `FurtherNotions.groundValue_postCycle`: the compatibilities.
-/

universe u

open CategoryTheory EnrichedDGCategory CochainComplex.HomComplex LanglandsSpectral

noncomputable section

namespace FurtherNotions

variable (K : Type u) [CommRing K]

/-- The ground ring, as a complex in degree zero. -/
abbrev groundComplex : ChainComplex (ModuleCat.{u} K) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} K) (ComplexShape.down ℤ) 0).obj (ModuleCat.of K K)

/-- Its module in degree zero. -/
abbrev groundIso : (groundComplex K).X 0 ≅ ModuleCat.of K K :=
  HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of K K)

variable {K} (N : ChainComplex (ModuleCat.{u} K) ℤ)

/-- The value at one of a map out of the ground ring. -/
def mapValue (p : ℤ) (f : (groundComplex K).X 0 ⟶ N.X (- -p)) : N.X p :=
  ((groundIso K).inv ≫ f ≫ (N.XIsoOfEq (neg_neg p)).hom).hom (1 : K)

/-- An element as a map out of the ground ring. -/
def elementMap (p : ℤ) (z : N.X p) : (groundComplex K).X 0 ⟶ N.X (- -p) :=
  (groundIso K).hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton K (N.X p) z) ≫
    (N.XIsoOfEq (neg_neg p)).inv

variable {N}

/-- A map out of the ground ring is that of its value. -/
theorem elementMap_mapValue (p : ℤ) (f : (groundComplex K).X 0 ⟶ N.X (- -p)) :
    elementMap N p (mapValue N p f) = f := by
  have h : ModuleCat.ofHom (LinearMap.toSpanSingleton K (N.X p) (mapValue N p f)) =
      (groundIso K).inv ≫ f ≫ (N.XIsoOfEq (neg_neg p)).hom :=
    ModuleCat.hom_ext (LinearMap.ext_ring (one_smul K _))
  rw [elementMap, h]
  simp

/-- An element is the value of its map. -/
theorem mapValue_elementMap (p : ℤ) (z : N.X p) : mapValue N p (elementMap N p z) = z := by
  have h : (groundIso K).inv ≫ elementMap N p z ≫ (N.XIsoOfEq (neg_neg p)).hom =
      ModuleCat.ofHom (LinearMap.toSpanSingleton K (N.X p) z) := by
    simp [elementMap]
  exact (congr($h (1 : K))).trans (one_smul K z)

/-- The value of a sum. -/
theorem mapValue_add (p : ℤ) (f g : (groundComplex K).X 0 ⟶ N.X (- -p)) :
    mapValue N p (f + g) = mapValue N p f + mapValue N p g := by
  have h : (groundIso K).inv ≫ (f + g) ≫ (N.XIsoOfEq (neg_neg p)).hom =
      (groundIso K).inv ≫ f ≫ (N.XIsoOfEq (neg_neg p)).hom +
        (groundIso K).inv ≫ g ≫ (N.XIsoOfEq (neg_neg p)).hom := by
    rw [Preadditive.add_comp, Preadditive.comp_add]
  exact congr($h (1 : K))

/-- The value of a composite with the differential. -/
theorem mapValue_comp_d (p q : ℤ) (f : (groundComplex K).X 0 ⟶ N.X (- -p)) :
    mapValue N q (f ≫ N.d (- -p) (- -q)) = (N.d p q).hom (mapValue N p f) := by
  have h : (groundIso K).inv ≫ (f ≫ N.d (- -p) (- -q)) ≫ (N.XIsoOfEq (neg_neg q)).hom =
      ((groundIso K).inv ≫ f ≫ (N.XIsoOfEq (neg_neg p)).hom) ≫ N.d p q := by
    simp
  exact congr($h (1 : K))

/-- The value of a composite with a chain map. -/
theorem mapValue_comp_f {N' : ChainComplex (ModuleCat.{u} K) ℤ} (φ : N ⟶ N') (p : ℤ)
    (f : (groundComplex K).X 0 ⟶ N.X (- -p)) :
    mapValue N' p (f ≫ φ.f (- -p)) = (φ.f p).hom (mapValue N p f) := by
  have h : (groundIso K).inv ≫ (f ≫ φ.f (- -p)) ≫ (N'.XIsoOfEq (neg_neg p)).hom =
      ((groundIso K).inv ≫ f ≫ (N.XIsoOfEq (neg_neg p)).hom) ≫ φ.f p := by
    simp [HomologicalComplex.XIsoOfEq_hom_naturality]
  exact congr($h (1 : K))

variable (N)

/-- **A morphism out of the ground ring is its value at one.** -/
def groundValue (p : ℤ) : (hom (k := ℤ) (groundComplex K) N).X p ≃+ N.X p where
  toFun x := mapValue N p ((asCochain x).v 0 (-p) (zero_add _))
  invFun z := (Cochain.single (K := reindexUp (ModuleCat.{u} K) (groundComplex K))
    (L := reindexUp (ModuleCat.{u} K) N) (p := 0) (q := -p) (elementMap N p z) (-p))
  left_inv x := by
    refine Cochain.ext _ _ fun i j hij => ?_
    by_cases hi : i = 0
    · subst hi
      obtain rfl : -p = j := by omega
      exact (Cochain.single_v _ _ _).trans (elementMap_mapValue p _)
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of K K) (-i)
        (by omega)).eq_of_src _ _
  right_inv z := (congrArg (mapValue N p) (Cochain.single_v _ _ _)).trans (mapValue_elementMap p z)
  map_add' _ _ := mapValue_add p _ _

variable {N}

/-- The value of a differential is the differential of the value. -/
theorem groundValue_d {p q : ℤ} (h : q + 1 = p) (x : (hom (k := ℤ) (groundComplex K) N).X p) :
    groundValue N q (((hom (k := ℤ) (groundComplex K) N).d p q).hom x) =
      (N.d p q).hom (groundValue N p x) := by
  refine (congrArg (mapValue N q) ?_).trans (mapValue_comp_d p q _)
  refine (δ_v (-p) (-q) (by omega) (asCochain x) 0 (-q) (zero_add _) (-p) 1 (by omega) rfl).trans
    ((congrArg (_ + ·) ?_).trans (add_zero _))
  have hd : (reindexUp (ModuleCat.{u} K) (groundComplex K)).d 0 1 = 0 :=
    HomologicalComplex.single_obj_d (ComplexShape.down ℤ) _ _ _ _
  rw [hd, Limits.zero_comp, smul_zero]

/-- The value of a composite with a chain map is the image of the value. -/
theorem groundValue_postCycle {N' : ChainComplex (ModuleCat.{u} K) ℤ} (f : N ⟶ N') (p : ℤ)
    (x : (hom (k := ℤ) (groundComplex K) N).X p) :
    groundValue N' p (((postCycle (groundComplex K)
      ((chainMapCycles (ModuleCat.{u} K)).map f)).f p).hom x) = (f.f p).hom (groundValue N p x) :=
  (congrArg (mapValue N' p) (postCycle_chainMapCycles_v f p x 0 (-p) (zero_add _))).trans
    (mapValue_comp_f f p _)

end FurtherNotions

end
