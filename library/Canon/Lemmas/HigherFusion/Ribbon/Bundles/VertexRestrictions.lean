import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibres
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Groupoids

/-!
# Restrictions of morphisms of constructible bundles to the vertices

The restriction of a morphism of constructible bundles over the simplex to a vertex is given by its
values over this vertex.  So isomorphisms of the restrictions are isomorphisms of the fibres.

## Main definitions and results

* `HigherFusion.ConstructibleBundle.reindexFunctor_map_eq_iff`
* `HigherFusion.ConstructibleBundle.fibreIso`: the isomorphism of the fibres over a vertex.
-/

open CategoryTheory Set

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (toVertexHom unzipMap unzipMap_one)

variable {P : ParameterSpace} {m n : ℕ}

/-- Isomorphisms of equal families, in the same spaces. -/
@[simps]
def FramedFamily.Iso.congr {N N' : ℕ} {S S₁ T T₁ : Set (P.Points N)}
    {S' S'₁ T' T'₁ : Set (P.Points N')} {A A₁ : P.Points N → Matrix (Fin 3) (Fin N) ℝ}
    {A' A'₁ : P.Points N' → Matrix (Fin 3) (Fin N') ℝ} {C : Set P.Point}
    (e : FramedFamily.Iso ⟨N, S, T, A⟩ ⟨N', S', T', A'⟩ C)
    (h : (⟨N, S, T, A⟩ : FramedFamily P) = ⟨N, S₁, T₁, A₁⟩)
    (h' : (⟨N', S', T', A'⟩ : FramedFamily P) = ⟨N', S'₁, T'₁, A'₁⟩) :
    FramedFamily.Iso ⟨N, S₁, T₁, A₁⟩ ⟨N', S'₁, T'₁, A'₁⟩ C where
  hom := e.hom
  homFrame := e.homFrame
  inv := e.inv
  invFrame := e.invFrame
  isFramedMap_hom := e.isFramedMap_hom.congr h h' rfl rfl
  isFramedMap_inv := e.isFramedMap_inv.congr h' h rfl rfl
  hom_inv w hw := e.hom_inv w (by
    obtain ⟨-, rfl, -, -⟩ := FramedFamily.mk.inj h
    exact hw)
  inv_hom w hw := e.inv_hom w (by
    obtain ⟨-, rfl, -, -⟩ := FramedFamily.mk.inj h'
    exact hw)

namespace ConstructibleBundle

variable {X Y Z : ConstructibleBundle P n}

/-- The identity of equal bundles leaves the points where they are. -/
theorem map_eqToHom (h : X = Y) (j : Fin (n + 1)) {w : (P.prod (cube j)).Points (X.unzip j).dim}
    (hw : w ∈ (X.unzip j).space) :
    HEq (Hom.map (eqToHom h) j w) w.1 ∧ ∀ t, Hom.mapFrame (eqToHom h) j w t = 1 := by
  subst h
  have h := Hom.eq_id_iff.1 (Eq.refl (𝟙 X)) j w hw
  exact ⟨heq_of_eq h.1, h.2⟩

/-- Morphisms from equal bundles. -/
theorem map_eqToHom_comp (h : X = Y) (g : Y ⟶ Z) (j : Fin (n + 1))
    {w : (P.prod (cube j)).Points (X.unzip j).dim} {w' : (P.prod (cube j)).Points (Y.unzip j).dim}
    (hw : HEq w.1 w'.1) (hw' : w.2 = w'.2) : Hom.map (eqToHom h ≫ g) j w = Hom.map g j w' ∧
      Hom.mapFrame (eqToHom h ≫ g) j w = Hom.mapFrame g j w' := by
  subst h
  obtain rfl : w = w' := Prod.ext (eq_of_heq hw) hw'
  rw [eqToHom_refl, Category.id_comp]
  exact ⟨rfl, rfl⟩

/-- The points over a vertex of the simplex. -/
theorem unzipPoint_toVertexHom {v : Fin (n + 1)} {x : (P.prod (cube v)).Points (X.unzip v).dim}
    (hx : x.2.2 = 1) : unzipPoint (toVertexHom v) 0 (x.1, x.2.1, 1) = x :=
  Prod.ext rfl (Prod.ext rfl ((unzipMap_one _ 0).trans hx.symm))

/-- The points over a vertex of the simplex are those of the restriction to the vertex. -/
theorem mem_reindex_toVertexHom {v : Fin (n + 1)} {x : (P.prod (cube v)).Points (X.unzip v).dim}
    (hx : x ∈ (X.unzip v).space) (hx' : x.2.2 = 1) :
    (x.1, x.2.1, 1) ∈ ((X.reindex (toVertexHom v)).unzip 0).space :=
  ⟨(congrArg (· ∈ (X.unzip v).space) (unzipPoint_toVertexHom hx')).mpr hx,
    fun k => absurd k.2 (Nat.not_lt_zero _)⟩

/-- The restriction of a morphism to a vertex of the simplex. -/
theorem reindexFunctor_map_eq_iff (f : X ⟶ Y) (v : Fin (n + 1))
    (g : X.reindex (toVertexHom v) ⟶ Y.reindex (toVertexHom v)) :
    (reindexFunctor P (toVertexHom v)).map f = g ↔ ∀ x ∈ (X.unzip v).space, x.2.2 = 1 →
      Hom.map f v x = Hom.map g 0 (x.1, x.2.1, 1) ∧
        Hom.mapFrame f v x = Hom.mapFrame g 0 (x.1, x.2.1, 1) := by
  constructor
  · rintro rfl x hx hx'
    have h := Hom.reindexMap_of_mem (toVertexHom v) f (mem_reindex_toVertexHom hx hx')
    have e := unzipPoint_toVertexHom (X := X) hx'
    exact ⟨(h.1.trans (congrArg (Hom.map f v) e)).symm,
      (h.2.trans (congrArg (Hom.mapFrame f v) e)).symm⟩
  · refine fun H => Hom.ext_of_mem fun j w hw => ?_
    obtain rfl : j = 0 := Fin.ext (by omega)
    have h := Hom.reindexMap_of_mem (toVertexHom v) f hw
    have e : w.2.2 = 1 := funext fun k => absurd k.2 (Nat.not_lt_zero _)
    have e' : (w.1, w.2.1, 1) = w := Prod.ext rfl (Prod.ext rfl e.symm)
    have h' := H _ hw.1 ((congrArg (unzipMap (toVertexHom v) 0) e).trans (unzipMap_one _ 0))
    exact ⟨h.1.trans (h'.1.trans (congrArg (Hom.map g 0) e')), fun t =>
      congrFun (h.2.trans (h'.2.trans (congrArg (Hom.mapFrame g 0) e'))) t⟩

/-- The map of the fibres over a vertex of the simplex. -/
theorem isFramedMap_fibre (f : X ⟶ Y) (j : Fin (n + 1)) : (X.fibre j).IsFramedMap (Y.fibre j) id
    univ (fun w => Hom.map f j (w.1, w.2, 1)) fun w => Hom.mapFrame f j (w.1, w.2, 1) := by
  have h : (fun s : P.Point => (s, (1 : Fin j → ℝ))) ⁻¹' overCube P j = univ :=
    eq_univ_of_forall fun _ _ => ⟨zero_le_one, le_rfl⟩
  have hs : ParameterSpace.IsSmooth (P := P) (Q := P.prod (cube j)) fun s => (s, 1) :=
    P.contDiff_vec_retract.prodMk contDiff_const
  have H := (Hom.isFramedMap f j).pull (R' := P) (q := fun s => (s, 1)) (σ := id) hs
    (fun _ _ => rfl) (X.isManifold j).subset
  rwa [h] at H

/-- The isomorphism of the fibres over a vertex of the simplex. -/
@[simps]
def fibreIso (e : X ≅ Y) (j : Fin (n + 1)) : (X.fibre j).Iso (Y.fibre j) univ where
  hom w := Hom.map e.hom j (w.1, w.2, 1)
  homFrame w := Hom.mapFrame e.hom j (w.1, w.2, 1)
  inv w := Hom.map e.inv j (w.1, w.2, 1)
  invFrame w := Hom.mapFrame e.inv j (w.1, w.2, 1)
  isFramedMap_hom := isFramedMap_fibre e.hom j
  isFramedMap_inv := isFramedMap_fibre e.inv j
  hom_inv w hw _ :=
    have h := Hom.comp_eq_iff.1 e.hom_inv_id j (w.1, w.2, 1) hw
    have h' := Hom.eq_id_iff.1 (Eq.refl (𝟙 X)) j (w.1, w.2, 1) hw
    ⟨h.1.trans h'.1, fun t => (h.2 t).trans (h'.2 t)⟩
  inv_hom w hw _ :=
    have h := Hom.comp_eq_iff.1 e.inv_hom_id j (w.1, w.2, 1) hw
    have h' := Hom.eq_id_iff.1 (Eq.refl (𝟙 Y)) j (w.1, w.2, 1) hw
    ⟨h.1.trans h'.1, fun t => (h.2 t).trans (h'.2 t)⟩

/-- The fibres of a restriction along an operator of the simplex. -/
theorem fibre_reindex (θ : Fin (m + 1) →o Fin (n + 1)) (X : ConstructibleBundle P n)
    (j : Fin (m + 1)) : (X.reindex θ).fibre j = X.fibre (θ j) :=
  (FramedFamily.inter_pull (X.reindexFamily θ j) (S := {w | w.2 ∈ overCube P j})
    (g := fun s => (s, 1)) fun _ _ => ⟨zero_le_one, le_rfl⟩).trans (congrArg (fun u =>
      (X.unzip (θ j)).pull fun s : P.Point => (s, u)) (unzipMap_one θ j))

end ConstructibleBundle

end HigherFusion

end
