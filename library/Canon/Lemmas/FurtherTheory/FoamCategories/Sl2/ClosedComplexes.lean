/-
Complexes of webs over labels without 1.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.KhovanovComplex
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedWebs
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ShiftedHoms
import Canon.Lemmas.FurtherTheory.Homology.DetectingObjects
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees

/-!
# Complexes of webs over labels without `1`

With vanishing parameter every web over labels `0` and `2` is a sum of shifted identity webs, the
only foams of degree zero from the identity web to itself are the multiples of the identity, and
there are none between different shifts of it. So a complex of such webs is determined by the foams
from the shifted identity webs to it.
-/

open CategoryTheory Bicategory Limits PresentedBicategory
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Homology

variable {m : ℕ} {ℓ : Labels m}

/-- A label of a sequence without `1` is `0` or `2`. -/
theorem eq_zero_or_two (hℓ : IsClosedLabels ℓ) (j : Fin m) : ℓ j = 0 ∨ ℓ j = 2 := by
  have := hℓ j
  generalize ℓ j = v at this ⊢
  revert this
  fin_cases v <;> simp

section

variable {x y : Option (Labels m)} {u v : List (Rung m)} {t t' : ℤ}
  {hu : wordAct Rung.act u x = y} {hv : wordAct Rung.act v x = y}

/-- Combinations of foams to morphisms between webs, as a map of groups. -/
def webHomHom : cellsDeg x u v (t - t') →+ (FoamZero.web u t hu ⟶ FoamZero.web v t' hv) where
  toFun c := webHom c.2
  map_zero' := webHom_zero
  map_add' c d := webHom_add c.2 d.2

end

/-- The identity web of `ℓ` multiplied by `q ^ k`. -/
abbrev unitWeb (ℓ : Labels m) (k : ℤ) : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ) :=
  FoamZero.web [] (-k) rfl

/-- The identity of a closed web factors through shifted identity webs. -/
theorem exists_resolution (hℓ : IsClosedLabels ℓ) {u : List (Rung m)}
    (hu : wordAct Rung.act u (some ℓ) = some ℓ) (t : ℤ) :
    ∃ (n : ℕ) (k : Finset (Fin n) → ℤ) (a : ∀ i, FoamZero.web u t hu ⟶ unitWeb ℓ (k i))
      (b : ∀ i, unitWeb ℓ (k i) ⟶ FoamZero.web u t hu), ∑ i, a i ≫ b i = 𝟙 _ := by
  obtain ⟨n, -, q, p, h⟩ := FreeFoam.exists_dualCups (eq_zero_or_two hℓ) hu
  have hp : ∀ T : Finset (Fin n), p T ∈ cellsDeg (some ℓ) u [] (t - - -(t + 2 * T.card - n)) :=
    fun T => cellsDeg_of_eq (h.cap_mem T) (by ring)
  have hq : ∀ T : Finset (Fin n), q T ∈ cellsDeg (some ℓ) [] u (- -(t + 2 * T.card - n) - t) :=
    fun T => cellsDeg_of_eq (h.cup_mem T) (by ring)
  refine ⟨n, fun T => -(t + 2 * T.card - n), fun T => webHom (hp T), fun T => webHom (hq T), ?_⟩
  have hpq : ∀ T, p T * q T ∈ cellsDeg (some ℓ) u u (t - t) := fun T =>
    cellsDeg_of_eq (mul_mem_cellsDeg (hp T) (hq T)) (by ring)
  have hsum : ∑ T, p T * q T ∈ cellsDeg (some ℓ) u u (t - t) := Submodule.sum_mem _ fun T _ => hpq T
  calc ∑ T, webHom (hp T) ≫ webHom (hq T) = ∑ T, webHomHom ⟨_, hpq T⟩ :=
        Finset.sum_congr rfl fun T _ => webHom_comp
    _ = webHomHom ⟨_, hsum⟩ := (map_sum webHomHom _ _).symm.trans (congrArg webHomHom
        (Subtype.ext (AddSubmonoidClass.coe_finsetSum _ _)))
    _ = 𝟙 _ := ((webHom_eq_iff (hc := hsum)).2 (foamIdeal_le_zeroIdeal h.resolve)).trans webHom_one

/-- Every identity factors through shifted identity webs. -/
theorem resolves_unitWeb (hℓ : IsClosedLabels ℓ) : DetectingObjects.Resolves (unitWeb ℓ) :=
  fun W => by
  let E i : FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ) := (Mat_.embedding _).obj (W.X i)
  let e : W ≅ ⨁ E := Mat_.isoBiproductEmbedding W
  have h : ∀ i, ∃ (n : ℕ) (k : Finset (Fin n) → ℤ) (a : ∀ T, E i ⟶ unitWeb ℓ (k T))
      (b : ∀ T, unitWeb ℓ (k T) ⟶ E i), ∑ T, a T ≫ b T = 𝟙 _ :=
    fun i => exists_resolution hℓ (W.X i).1.2 (W.X i).2
  choose n k a b h using h
  refine ⟨Σ i : W.ι, Finset (Fin (n i)), inferInstance, fun p => k p.1 p.2,
    fun p => e.hom ≫ biproduct.π E p.1 ≫ a p.1 p.2, fun p => b p.1 p.2 ≫ biproduct.ι E p.1 ≫ e.inv,
    ?_⟩
  have h' : ∀ i, ∑ T, (e.hom ≫ biproduct.π E i ≫ a i T) ≫ b i T ≫ biproduct.ι E i ≫ e.inv =
      e.hom ≫ (biproduct.π E i ≫ biproduct.ι E i) ≫ e.inv := fun i => by
    conv_rhs => rw [← Category.id_comp (biproduct.ι E i), ← h i]
    simp [Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => h' i, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]

/-- There are no foams between different shifts of the identity web. -/
theorem unitWeb_hom_eq_zero (hℓ : IsClosedLabels ℓ) {i j : ℤ} (hij : i ≠ j)
    (f : unitWeb ℓ i ⟶ unitWeb ℓ j) : f = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_webHom f
  have h := mem_zeroIdeal_of_degree_ne (eq_zero_or_two hℓ) (by omega) hc.1 hc.2
  exact (webHom_eq_iff.2 (by rwa [sub_zero])).trans webHom_zero

/-- The endomorphisms of a shifted identity web are the multiples of the identity. -/
theorem exists_zsmul_eq (hℓ : IsClosedLabels ℓ) (i : ℤ) (f : unitWeb ℓ i ⟶ unitWeb ℓ i) :
    ∃ n : ℤ, f = n • 𝟙 _ := by
  obtain ⟨n, hn⟩ := (Sl2Foam.bijective_smul_id (eq_zero_or_two hℓ) (-i)).2 f
  exact ⟨n, hn.symm⟩

/-- **Complexes of webs over labels without `1` are homotopy equivalent** as soon as the complexes
of foams of every degree from the identity web to them are. -/
theorem nonempty_homotopyEquiv_of_homDegree (hℓ : IsClosedLabels ℓ)
    {K L : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ}
    (e : ∀ k, Nonempty (HomotopyEquiv
      (((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      (((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj L))) :
    Nonempty (HomotopyEquiv K L) :=
  DetectingObjects.nonempty_homotopyEquiv (resolves_unitWeb hℓ)
    (fun _ _ hij => unitWeb_hom_eq_zero hℓ hij) (exists_zsmul_eq hℓ) e

/-- Bounded complexes of such webs are homotopy equivalent as soon as the complexes of foams have
isomorphic homology. -/
theorem nonempty_homotopyEquiv_of_homology (hℓ : IsClosedLabels ℓ)
    {K L : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ}
    (hK : K.IsBounded) (hL : L.IsBounded) (e : ∀ h k, Nonempty
      ((((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology h ≅
        (((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj L).homology h)) :
    Nonempty (HomotopyEquiv K L) := by
  have hb : ∀ {M : CochainComplex (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ)) ℤ}
      (_ : M.IsBounded) k, BddAbove {i | ¬ IsZero
        ((((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).X i)} := fun hM k =>
    Set.Finite.bddAbove (hM.subset fun _ hi h => hi ((homDegree ℓ k).map_isZero h))
  exact nonempty_homotopyEquiv_of_homDegree hℓ fun k => FreeComplex.nonempty_homotopyEquiv
    (fun _ => Sl2Foam.free_hom hℓ _ _) (fun _ => (Sl2Foam.free_hom hℓ _ _).1)
    (hb hK k) (hb hL k) fun h => e h k

/-- The foams from the identity web to the complex of an oriented link diagram have the Khovanov
homology of the diagram, without its renormalisation by the writhe. -/
theorem nonempty_homology_linkComplex (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation)
    {h k j : ℤ} (hj : k + (linkDiagram ℓ w).writhe o = j) :
    Nonempty ((((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (linkComplex hℓ w hw o).1).homology h ≃+
        KhovanovB.khovanovHomology (linkDiagram ℓ w) o h j) := by
  obtain rfl : k = j - (linkDiagram ℓ w).writhe o := eq_sub_of_add_eq hj
  exact nonempty_equiv_khovanov hℓ w hw o h j

section

variable (hℓ : IsClosedLabels ℓ) {w w' : List (Letter m)}
  (hw : wordAct Letter.act w (some ℓ) = some ℓ)
  (hw' : wordAct Letter.act w' (some ℓ) = some ℓ) {o : (linkDiagram ℓ w).Orientation}
  {o' : (linkDiagram ℓ w').Orientation}

/-- Two oriented diagrams with the same Khovanov homology have homotopy equivalent complexes when
powers of `q` make up for the difference of the writhes. -/
theorem nonempty_linkComplex_shift (e : ∀ h k, Nonempty
    (KhovanovB.khovanovHomology (linkDiagram ℓ w) o h k ≃+
      KhovanovB.khovanovHomology (linkDiagram ℓ w') o' h k)) {t t' : ℤ}
    (ht : (linkDiagram ℓ w).writhe o + t = (linkDiagram ℓ w').writhe o' + t') :
    Nonempty (HomotopyEquiv
      (((FoamZero.shift _ _ t).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (linkComplex hℓ w hw o).1)
      (((FoamZero.shift _ _ t').mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (linkComplex hℓ w' hw' o').1)) :=
  nonempty_homotopyEquiv_of_homology hℓ
    ((linkComplex hℓ w hw o).2.subset fun _ hi h =>
      hi ((FoamZero.shift _ _ t).map_isZero h))
    ((linkComplex hℓ w' hw' o').2.subset fun _ hi h =>
      hi ((FoamZero.shift _ _ t').map_isZero h)) fun h k => by
    obtain ⟨a⟩ := nonempty_homology_linkComplex hℓ w hw o (h := h) (k := k + t) rfl
    obtain ⟨b⟩ := nonempty_homology_linkComplex hℓ w' hw' o' (h := h) (k := k + t')
      (j := k + t + (linkDiagram ℓ w).writhe o) (by omega)
    obtain ⟨c⟩ := e h (k + t + (linkDiagram ℓ w).writhe o)
    exact ⟨ShiftedHoms.homologyTranslateIso ℓ _ h rfl ≪≫
      ((a.trans c).trans b.symm).toAddCommGrpIso ≪≫
        (ShiftedHoms.homologyTranslateIso ℓ _ h rfl).symm⟩

/-- **Two oriented diagrams with the same writhe and Khovanov homology** have homotopy equivalent
complexes. -/
theorem nonempty_linkComplex_homotopyEquiv
    (ht : (linkDiagram ℓ w).writhe o = (linkDiagram ℓ w').writhe o') (e : ∀ h k, Nonempty
      (KhovanovB.khovanovHomology (linkDiagram ℓ w) o h k ≃+
        KhovanovB.khovanovHomology (linkDiagram ℓ w') o' h k)) :
    Nonempty (HomotopyEquiv (linkComplex hℓ w hw o).1 (linkComplex hℓ w' hw' o').1) :=
  nonempty_homotopyEquiv_of_homology hℓ (linkComplex hℓ w hw o).2
    (linkComplex hℓ w' hw' o').2 fun h k => by
    obtain ⟨a⟩ := nonempty_homology_linkComplex hℓ w hw o (h := h) (k := k) rfl
    obtain ⟨b⟩ := nonempty_homology_linkComplex hℓ w' hw' o' (h := h) (k := k)
      (j := k + (linkDiagram ℓ w).writhe o) (by omega)
    obtain ⟨c⟩ := e h (k + (linkDiagram ℓ w).writhe o)
    exact ⟨((a.trans c).trans b.symm).toAddCommGrpIso⟩

end

end FurtherTheory.Sl2Homology

end
