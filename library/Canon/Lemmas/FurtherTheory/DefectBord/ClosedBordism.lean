/-
Closed decorated manifolds as endomorphisms of the empty manifold.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.FurtherTheory.DefectBord.ClosedManifold
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.Renaming

/-!
# The endomorphisms of the empty manifold

* `DefectTQFT.FurtherTheory.closedHomEquiv`: morphisms from the empty manifold to itself are the
  closed decorated manifolds up to piecewise linear homeomorphism.
* `DefectTQFT.FurtherTheory.closedBordism_comp`: composition of two of them is their union, under
  any renamings with disjoint images.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT.FurtherTheory

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- The markings of the empty manifold in any complexes are fixed by any isomorphism. -/
theorem fixes_empty {P Q : StratifiedComplex D.Label 0} (e : StratifiedComplex.Iso P Q)
    (f g : ℕ → ℕ) : e.Fixes (DefectObj.empty D).complex.faces f g :=
  fun s hs => absurd hs (notMem_empty_faces s)

/-- The complex of a bordism between empty manifolds is closed and modelled throughout. -/
def closedPart (W : DefectBordism (DefectObj.empty D) (DefectObj.empty D)) : ClosedDecorated D :=
  ⟨W.complex, fun v hv => W.isModelled v hv (by simp [DefectObj.vertices_empty_eq])
    (by simp [DefectObj.vertices_empty_eq])⟩

/-- Bordisms between empty manifolds agree as morphisms exactly when their complexes are
piecewise linearly homeomorphic with labels and orientations. -/
theorem toHom_eq_iff_of_empty
    (W V : DefectBordism (DefectObj.empty D) (DefectObj.empty D)) :
    W.toHom = V.toHom ↔ StratifiedComplex.Equivalent W.complex V.complex := by
  refine ⟨fun h => ?_, fun ⟨e⟩ =>
    DefectBordism.toHom_eq_of_isoRelEnds ⟨e, fixes_empty e _ _, fixes_empty e _ _⟩⟩
  obtain ⟨e, -, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1
    (DefectBordism.toHom_eq_toHom_iff.1 h)
  exact ⟨e⟩

/-- Closed decorated manifolds up to piecewise linear homeomorphism keeping all the data. -/
abbrev ClosedClass (D : DefectData.{u} n) :=
  Quot fun K L : ClosedDecorated D => StratifiedComplex.Equivalent K.1 L.1

/-- The morphisms from the empty manifold to itself are the classes of closed decorated
manifolds. -/
def closedHomEquiv :
    ClosedClass D ≃ (𝟙_ (DefectObj D) ⟶ 𝟙_ (DefectObj D)) where
  toFun := Quot.lift (fun K => (closedBordism K).toHom) fun K L h =>
    (toHom_eq_iff_of_empty (closedBordism K) (closedBordism L)).2 h
  invFun := Quotient.lift (fun W => Quot.mk _ (closedPart W)) fun W V h => Quot.sound
    ((toHom_eq_iff_of_empty W V).1 (DefectBordism.toHom_eq_toHom_iff.2 h))
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quotient.ind fun W =>
    (toHom_eq_iff_of_empty (closedBordism (closedPart W)) W).2 (equivalence_equivalent.refl _)

/-- Equal morphisms of closed manifolds are homeomorphic manifolds. -/
theorem equivalent_of_closedHom_eq {K L : ClosedDecorated D}
    (h : (closedBordism K).toHom = (closedBordism L).toHom) :
    StratifiedComplex.Equivalent K.1 L.1 :=
  (toHom_eq_iff_of_empty (closedBordism K) (closedBordism L)).1 h

/-- Composing two closed manifolds gives their union, whatever renamings keep them apart. -/
theorem closedBordism_comp (K L : ClosedDecorated D) {r r' : ℕ → ℕ}
    (hr : Set.InjOn r K.1.vertices) (hr' : Set.InjOn r' L.1.vertices)
    (hd : Disjoint (r '' K.1.vertices) (r' '' L.1.vertices)) :
    (closedBordism K).toHom ≫ (closedBordism L).toHom =
      (closedBordism (closedUnion K L hr hr' hd)).toHom := by
  rw [DefectBordism.toHom_comp]
  refine (toHom_eq_iff_of_empty _ _).2 ?_
  let c : ℕ → ℕ := fun x => if x % 3 = 0 then r (x / 3) else r' (x / 3)
  have hc : ((closedBordism K).comp (closedBordism L)).complex =
      (K.1.map (3 * ·)).union (L.1.map (3 * · + 2)) := by
    change (((K.1.map (3 * ·)).union ((Prebordism.prism (DefectObj.empty D).complex).map
      (Prebordism.collarMap _ _))).union (L.1.map (3 * · + 2))) = _
    rw [Prebordism.prism_empty, map_empty, union_empty]
  have e₁ : c ∘ (3 * ·) = r := funext fun x => by simp [c]
  have e₂ : c ∘ (3 * · + 2) = r' := funext fun x => by
    simp [c, show (3 * x + 2) % 3 = 2 by omega, show (3 * x + 2) / 3 = x by omega]
  have hi : Set.InjOn c ((K.1.map (3 * ·)).vertices ∪ (L.1.map (3 * · + 2)).vertices) := by
    rw [vertices_map (Prebordism.injOn_three _), vertices_map (Prebordism.injOn_three_add_two _)]
    rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) q (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) h
    all_goals simp only at h ⊢
    · rw [hr hx hy ((congrFun e₁ x).symm.trans (h.trans (congrFun e₁ y)))]
    · exact absurd ((congrFun e₁ x).symm.trans (h.trans (congrFun e₂ y)))
        (hd.ne_of_mem (Set.mem_image_of_mem r hx) (Set.mem_image_of_mem r' hy))
    · exact absurd ((congrFun e₁ y).symm.trans (h.symm.trans (congrFun e₂ x)))
        (hd.ne_of_mem (Set.mem_image_of_mem r hy) (Set.mem_image_of_mem r' hx))
    · rw [hr' hx hy ((congrFun e₂ x).symm.trans (h.trans (congrFun e₂ y)))]
  have hmap : ((K.1.map (3 * ·)).union (L.1.map (3 * · + 2))).map c =
      (K.1.map r).union (L.1.map r') := by
    rw [map_union hi, map_map (Prebordism.injOn_three _) (hi.mono ?_),
      map_map (Prebordism.injOn_three_add_two _) (hi.mono ?_), e₁, e₂]
    · rw [vertices_map (Prebordism.injOn_three_add_two _)]
      exact Set.subset_union_right
    · rw [vertices_map (Prebordism.injOn_three _)]
      exact Set.subset_union_left
  obtain ⟨e, -⟩ := exists_iso_map ((K.1.map (3 * ·)).union (L.1.map (3 * · + 2))) (f := c)
    (by rwa [vertices_union])
  rw [hc]
  rw [hmap] at e
  exact ⟨e⟩

end DefectTQFT.FurtherTheory

end
