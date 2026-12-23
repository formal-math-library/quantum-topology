import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Coordinates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Descent
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Plane
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Terms

/-!
# The graded pieces of a closed braid are pure

On the space of the diagram of a closed braid, the complex of graded pieces of the constant sheaf
consists of direct sums of constant sheaves of intersections of walls, shifted by `k` and twisted by
`k / 2`. These intersections are smooth, so these sheaves are pure of weight zero.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_support_wall_iso`: the sections supported in one wall.
* `FurtherNotions.WebsterWilliamson.nonempty_piece_iso_biproduct`: the graded pieces.
-/

open CategoryTheory Limits TopologicalSpace Finset
open WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The closed subset where the matrix of a letter is triangular. -/
abbrev wall (a : Fin w.length) :
    InvariantClosed (TopCat.ofHom (DiagramSpace.frobenius (w := w))) :=
  ⟨DiagramSpace.wall a, DiagramSpace.preimage_wall a⟩

/-- A point lies in an intersection of walls exactly if it lies in each of them. -/
theorem mem_interClosed_wall (J : Finset (Fin w.length)) (y : DiagramSpace w) :
    y ∈ (interClosed wall J).1 ↔ ∀ a ∈ J, y ∈ DiagramSpace.wall a := by
  simp [interClosed]

/-- **Purity at one wall.** The derived sections of the twisted constant sheaf of an intersection of
walls that are supported in a further wall are the twisted constant sheaf of the smaller
intersection. -/
theorem nonempty_support_wall_iso (J : Finset (Fin w.length)) (a : Fin w.length) (ha : a ∉ J)
    (k : ℤ) : Nonempty ((kernel (restriction (wall a).compl)).rightDerivedFunctorPlus.obj
      (interConstant wall J k) ≅ interConstant wall (insert a J) (k - 2)) := by
  let f : TopCat.of (DiagramPoint w) ⟶ TopCat.of (DiagramSpace w) := TopCat.ofHom DiagramSpace.mk
  let φ : TopCat.of (DiagramPoint w) ⟶ TopCat.of (DiagramPoint w) :=
    TopCat.ofHom ⟨DiagramPoint.frobenius, DiagramPoint.continuous_frobenius⟩
  have hf : φ ≫ f = f ≫ TopCat.ofHom DiagramSpace.frobenius := rfl
  let c : TopCat.of (DiagramPoint w) ⟶ TopCat.of ℂ :=
    TopCat.ofHom ⟨fun x ↦ x.1.1 a 1 0, DiagramPoint.continuous_entry a 1 0⟩
  have hc : φ ≫ c = c ≫ squareMap := rfl
  have hu : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} ℂ) f).unit :=
    have (F : (TopCat.of (DiagramSpace w)).Sheaf (ModuleCat.{0} ℂ)) :=
      isIso_unit_of_isPreconnected (f := f) F DiagramSpace.isOpenQuotientMap_mk.isOpenMap
        DiagramSpace.isOpenQuotientMap_mk.surjective isPreconnected_preimage_mk
    NatIso.isIso_of_isIso_app _
  refine nonempty_support_restrict_iso_of_preimage hf hu preservesLocal_mk
    (nonempty_support_restrict_iso_of_coordinate hc (nonempty_support_origin_iso k) rfl
      (Closeds.ext (Set.ext fun x ↦ ?_)) (preservesLocal_entry ha _ fun x ↦
        mem_interClosed_wall J (DiagramSpace.mk x)))
  exact (mem_interClosed_wall _ _).trans ((forall_mem_insert _ _ _).trans
    (and_congr Iff.rfl (mem_interClosed_wall J _).symm))

/-- Direct sums over equivalent conditions agree. -/
theorem nonempty_biproduct_iso_of_iff {ι D : Type*} [Finite ι] [Category* D] [HasZeroMorphisms D]
    [HasFiniteBiproducts D] {P Q : ι → Prop} (h : ∀ i, P i ↔ Q i) (R : ι → D) :
    Nonempty ((⨁ fun i : {i // P i} ↦ R i) ≅ ⨁ fun i : {i // Q i} ↦ R i) :=
  ⟨biproduct.whiskerEquiv (f := fun i : {i // P i} ↦ R i) (g := fun i : {i // Q i} ↦ R i)
    (Equiv.subtypeEquivRight h) fun _ ↦ Iso.refl _⟩

/-- **The graded pieces are pure.** Let the sign `s a` tell whether the constant sheaf is extended
over the wall `a` by the direct image or by zero. The term `p` of the complex of graded pieces is a
direct sum over the sets `J` of walls, where the number of those with the sign `false` minus the
number of those with the sign `true` is `p`, of the twisted constant sheaves of their
intersections. -/
theorem nonempty_piece_iso_biproduct (s : Fin w.length → Bool) (m p : ℤ) :
    Nonempty ((chromatographicComplex (φ := TopCat.ofHom DiagramSpace.frobenius)
      (List.ofFn fun a ↦ (wall a, s a)) (twistedConstant _ m)).1.X p ≅
        ⨁ fun J : {J : Finset (Fin w.length) // ∑ a ∈ J, (if s a then -1 else 1) = p} ↦
          interConstant wall J.1 (m - 2 * #{a ∈ J.1 | s a})) := by
  obtain ⟨e⟩ := nonempty_term_iso_biproduct nonempty_support_wall_iso s
    (List.nodup_finRange w.length) m p
  rw [← List.ofFn_eq_map] at e
  have h (J : Finset (Fin w.length)) : J ⊆ (List.finRange w.length).toFinset ∧
      ∑ a ∈ J, (if s a then -1 else 1) = p ↔ ∑ a ∈ J, (if s a then -1 else 1) = p :=
    and_iff_right (List.toFinset_finRange _ ▸ subset_univ J)
  obtain ⟨i⟩ := nonempty_biproduct_iso_of_iff h fun J ↦
    interConstant (wall (w := w)) J (m - 2 * #{a ∈ J | s a})
  exact ⟨e ≪≫ i⟩

end FurtherNotions.WebsterWilliamson
