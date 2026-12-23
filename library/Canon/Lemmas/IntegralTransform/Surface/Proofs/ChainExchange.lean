import Canon.Lemmas.IntegralTransform.Surface.Components
import Canon.Lemmas.IntegralTransform.Surface.Proofs.ChainSquares

/-!
# Adding the entries over a position one at a time

Let `l' ≤ l ≤ b ≤ b'` be indices of a chain of simplices of bordisms and fix a position at `b'`.
Its piece over `[l', b']` is built from the one over `[l, b']`, pulled back, by adding for each
position at `b` over it the piece over `[l', b]` along that over `[l, b]`.  So the mapping stack
is an iterated fibre product by paths, and one step of this is proved here.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `IntegralTransform.Surface.isWeakEquivalence_lift_step`: the step.
* `IntegralTransform.Surface.piece_inter_entries`, `IntegralTransform.Surface.isOpen_piece_sub`:
  the overlaps and openness it needs.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat DerivedGeometry HigherBord
open DerivedGeometry.Prestack Set

noncomputable section

namespace IntegralTransform.Surface

variable {n m l : ℕ} {K : Fin 1 → ℕ} (p : StablePBordTuple n 1 m K l)

/-- The piece of some of the entries over a lower family of intervals meets that of all of them
over an upper one in their piece over the middle one. -/
theorem piece_inter_entries {S S' : Set (Fin m)} (hS : S ⊆ S') {i i' j j' : Fin (K 0 + 1)}
    (hi : i ≤ i') (hj : j ≤ j') :
    piece p S' i' j' ∩ piece p S i j = piece p S i' j := by
  ext x
  exact ⟨fun h => ⟨h.2.1, h.1.2.1, h.2.2.2⟩, fun h => ⟨piece_mono_entries p hS _ _
    (piece_mono p S le_rfl hj h), piece_mono p S hi le_rfl h⟩⟩

/-- The piece of some of the entries over a smaller family of intervals is open in that of all
of them. -/
theorem isOpen_piece_sub {S S' : Set (Fin m)} (hS : S ⊆ S') {i i' j j' : Fin (K 0 + 1)}
    (h : i' ≤ j') (hi : i' ≤ i) (hj : j ≤ j') {D : Set (TotalInf 1 l)}
    (hD : D ⊆ piece p S' i' j') :
    IsOpen (Subtype.val ⁻¹' piece p S i j : Set D) := by
  have hu : piece p S' i' j' = piece p S i' j' ∪ piece p (S' \ S) i' j' := by
    rw [← piece_union_entries, union_diff_cancel hS]
  have h₀ : IsOpen (Subtype.val ⁻¹' piece p S i' j' : Set D) :=
    (isOpen_piece_preimage_union p (disjoint_sdiff_self_right (x := S) (y := S')) h).preimage
      (f := fun x : D => (⟨x.1, hu.subset (hD x.2)⟩ :
        ↥(piece p S i' j' ∪ piece p (S' \ S) i' j')))
      (continuous_subtype_val.subtype_mk _)
  have h₁ : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' slab (p.1.1 0) i j) : Set D) :=
    ((isOpen_slab _ i j).preimage continuous_snd).preimage continuous_subtype_val
  have e : (Subtype.val ⁻¹' piece p S i j : Set D) =
      Subtype.val ⁻¹' piece p S i' j' ∩ Subtype.val ⁻¹' (Prod.snd ⁻¹' slab (p.1.1 0) i j) :=
    Set.ext fun x => ⟨fun hx => ⟨piece_mono p S hi hj hx, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  rw [e]
  exact h₀.inter h₁

variable {k : Type u} [CommRing k] {X S : Prestack k} (f : X ⟶ S)

/-- The maps on fibres of maps of spaces compose. -/
theorem fibreOverMap_spaceMap_comp (s : (animatedAlgebras k) _⦋0⦌) {P Q R : Type}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] (x : C(P, Q)) (y : C(Q, R)) :
    fibreOverMap (spaceMap f y).hom s ≫ fibreOverMap (spaceMap f x).hom s =
      fibreOverMap (spaceMap f (y.comp x)).hom s := by
  rw [spaceMap, spaceMap, spaceMap, TopCat.ofHom_comp, Functor.map_comp, mappingMap_comp]
  exact (pathFibreProduct.fibreMap_comp _ _ s).symm

/-- **The step.** Let `U` and `A` be open in their union `D`, let `C₁` map by a weak homotopy
equivalence to `U ∩ A` over a map of ambient spaces, and let `e` be an equivalence from maps out
of `U` to a stack `W` over maps out of `C₁`.  Then maps out of `D` are the fibre product by paths
of `W` and maps out of `A` over maps out of `C₁`. -/
theorem isWeakEquivalence_lift_step {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
    (g : T' → T) {D U A : Set T} {C₁ : Set T'} (hD : D = U ∪ A)
    (hU : IsOpen (Subtype.val ⁻¹' U : Set D)) (hA : IsOpen (Subtype.val ⁻¹' A : Set D))
    {ψ : C(↥C₁, ↥(U ∩ A))} (hψ : ∀ y, (ψ y).1 = g y.1)
    (hψ' : HigherCat.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom ψ)))
    {a : C(↥U, ↥D)} {b : C(↥A, ↥D)} {i : C(↥C₁, ↥U)} {j : C(↥C₁, ↥A)}
    (ha : ∀ y, (a y).1 = y.1) (hb : ∀ y, (b y).1 = y.1) (hi : ∀ y, (i y).1 = g y.1)
    (hj : ∀ y, (j y).1 = g y.1) {W : Prestack k}
    (e : mappingStackOver (singular.{u}.obj (TopCat.of U)) f ⟶ W)
    (he : ∀ s, HigherCat.IsWeakEquivalence (fibreOverMap e.hom s))
    (q : W ⟶ mappingStackOver (singular.{u}.obj (TopCat.of C₁)) f)
    (hq : e ≫ q = spaceMap f i)
    (w : (spaceMap f a ≫ e) ≫ q = spaceMap f b ≫ spaceMap f j) (s : (animatedAlgebras k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (fibreOverMap (fibreProduct.lift _ _ w).hom s) := by
  have := animatedAlgebras.quasicategory k
  let i₀ : C(↥(U ∩ A), ↥U) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  let j₀ : C(↥(U ∩ A), ↥A) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
  have ei : i₀.comp ψ = i := ContinuousMap.ext fun y => Subtype.ext ((hψ y).trans (hi y).symm)
  have ej : j₀.comp ψ = j := ContinuousMap.ext fun y => Subtype.ext ((hψ y).trans (hj y).symm)
  refine (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ W.property
        (mappingStackOver _ f).property (mappingStackOver _ f).property _ _
        (congrArg InducedCategory.Hom.hom w) s).2 ?_
  have h₀ := isHomotopyPullback_spaceMap_fibre_union f hD rfl hU hA (a := a) (b := b) (i := i₀)
    (j := j₀) ha hb (fun _ => rfl) (fun _ => rfl) s
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (he s) (isWeakEquivalence_id _)
    (isWeakEquivalence_spaceMap_fibre f s hψ') ?_ ?_ ?_ ?_ h₀.w
    (pathFibreProduct.fibreMap_comm (congrArg InducedCategory.Hom.hom w) s)).1 h₀
  · exact (pathFibreProduct.fibreMap_comp _ _ s).symm.trans (Category.id_comp _).symm
  · rw [Category.comp_id, Category.id_comp]
  · refine (fibreOverMap_spaceMap_comp f s ψ i₀).trans ?_
    rw [ei, ← hq]
    exact pathFibreProduct.fibreMap_comp _ _ s
  · rw [Category.id_comp, fibreOverMap_spaceMap_comp, ej]

end IntegralTransform.Surface
