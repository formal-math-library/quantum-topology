/-
The maps of surfaces between circles are the values of Khovanov's topological field theory.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Khovanov.ArcAlgebra.Surface

/-!
# Surfaces between circles and Khovanov's field theory

A surface between two finite collections of circles is a cobordism without corners.  The map that is
given to it by its components and their genera is its value under Khovanov's topological field
theory.

* `KhovanovArc.surface`: the cobordism with given components.
* `KhovanovArc.exists_eq_surface`: all cobordisms between circles are of this form.
* `KhovanovArc.surfaceMap_eq_khovanovTQFT`: **the value of the field theory.**
-/

open BarNatan Finset

namespace KhovanovArc

variable {C C' K : Type} [Fintype C] [Fintype C'] [DecidableEq C] [DecidableEq C'] [Fintype K]
  [DecidableEq K]

/-- A finite collection of circles as a closed one-manifold. -/
abbrev circles (C : Type) [Fintype C] [DecidableEq C] : Smoothing 0 :=
  ⟨fun q => q, fun q => q.elim0, fun q => q.elim0, fun q => q.elim0, C⟩

/-- The component of a boundary circle. -/
def componentOf (ι : C → K) (ο : C' → K) : Port (circles C) (circles C') → K :=
  Sum.elim (fun q => q.elim0) (Sum.elim ι ο)

/-- The surface from the circles `C` to the circles `C'` with the components `K`, to which the
boundary circles are attached by `ι` and `ο`, of genus `g`. -/
def surface (ι : C → K) (ο : C' → K) (g : K → ℕ) : Cobordism (circles C) (circles C') where
  rel := Setoid.ker (componentOf ι ο)
  decRel := fun x y => inferInstanceAs (Decidable (componentOf ι ο x = componentOf ι ο y))
  rel_pair := fun q => q.elim0
  rel_pair' := fun q => q.elim0
  genus := g ∘ componentOf ι ο
  genus_congr := fun _ _ h => congrArg g h
  closed := (univ.image (componentOf ι ο))ᶜ.val.map g

/-- The circles that carry `X` in a labelling. -/
def marked (ℓ : C → Bool) : Finset C := univ.filter fun x => ℓ x = true

/-- The entries of the matrix of a surface are those of Khovanov's field theory. -/
theorem khovanovEntry_surface (ι : C → K) (ο : C' → K) (g : K → ℕ) (ℓ : C → Bool)
    (ℓ' : C' → Bool) : (surface ι ο g).khovanovEntry (marked ℓ) (marked ℓ') =
      surfaceCoeff ι ο g ℓ ℓ' := by
  rw [Cobordism.khovanovEntry_eq_prod_label _ (componentOf ι ο) g (fun _ _ => Iff.rfl)
    fun _ => rfl, surfaceCoeff, ← prod_mul_prod_compl (univ.image (componentOf ι ο))]
  refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => ?_) ?_
  · refine congrArg (pieceValue (g k)) (congrArg₂ (· + ·) (congrArg card ?_) (congrArg card ?_))
    · ext x
      exact mem_filter.trans (by simp [marked, componentOf, and_comm])
    · ext x
      exact mem_filter.trans (by simp [marked, componentOf, and_comm])
  · refine (congrArg Multiset.prod (Multiset.map_map _ _ _)).trans
      (prod_congr rfl fun k hk => congrArg (pieceValue (g k)) ?_)
    have h : ∀ x, componentOf ι ο x ≠ k := fun x hx =>
      mem_compl.1 hk (mem_image.2 ⟨x, mem_univ _, hx⟩)
    rw [filter_eq_empty_iff.2 fun x _ hx => h (.inr (.inl x)) hx.1, filter_eq_empty_iff.2
      fun x _ hx => h (.inr (.inr x)) hx.1]
    rfl

/-- **The map of a surface is its value under Khovanov's topological field theory**: a labelling of
the circles by `1` and `X` is the state of the circles that carry `X`. -/
theorem surfaceMap_eq_khovanovTQFT (ι : C → K) (ο : C' → K) (g : K → ℕ) (v : Finset C → ℤ)
    (ℓ' : C' → Bool) : surfaceMap ι ο g (v ∘ marked) ℓ' =
      (khovanovTQFT.map (Cob3l.homMk (surface ι ο g))).hom.hom v (marked ℓ') := by
  refine Eq.trans ?_ (khovanovFunctor_map_homMk (surface ι ο g) v (marked ℓ')).symm
  rw [surfaceMap, Matrix.vecMulLinear_apply]
  refine sum_bij (fun ℓ _ => marked ℓ) (fun _ _ => mem_univ _) (fun ℓ _ ℓ₁ _ h => ?_)
    (fun S _ => ⟨fun x => decide (x ∈ S), mem_univ _, by ext; simp [marked]⟩) fun ℓ _ => ?_
  · exact funext fun x => by simpa [marked] using congrArg (x ∈ ·) h
  · exact congrArg (v (marked ℓ) * ·) (khovanovEntry_surface ι ο g ℓ ℓ').symm

/-- Every surface between circles is given by its components. -/
theorem exists_eq_surface (S : Cobordism (circles C) (circles C')) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (ι : C → K) (ο : C' → K) (g : K → ℕ),
      S = surface ι ο g := by
  classical
  refine ⟨Quotient S.rel ⊕ Fin S.closed.toList.length, inferInstance, inferInstance,
    fun x => .inl ⟦.inr (.inl x)⟧, fun y => .inl ⟦.inr (.inr y)⟧,
    Sum.elim (Quotient.lift S.genus S.genus_congr) S.closed.toList.get, Cobordism.ext' ?_ ?_ ?_⟩
  · rintro (q | x | y) (q' | x' | y')
    all_goals first
      | exact q.elim0
      | exact q'.elim0
      | exact Quotient.eq.symm.trans Sum.inl_injective.eq_iff.symm
  · rintro (q | x | y)
    exacts [q.elim0, rfl, rfl]
  · have h : ∀ (ι : C → Quotient S.rel ⊕ Fin S.closed.toList.length) (ο : C' → _),
        (∀ x, ι x = .inl ⟦.inr (.inl x)⟧) → (∀ y, ο y = .inl ⟦.inr (.inr y)⟧) →
          (univ.image (componentOf ι ο))ᶜ = univ.map Function.Embedding.inr := fun ι ο hι hο => by
      ext (k | i)
      · obtain ⟨(q | x | y), rfl⟩ := Quotient.exists_rep k
        · exact q.elim0
        · simpa using fun h => absurd (hι x) (h x)
        · simpa using fun _ => ⟨y, hο y⟩
      · simp [componentOf, hι, hο]
    refine .trans ?_ (congrArg (fun T => Multiset.map _ T.val)
      (h _ _ (fun _ => rfl) fun _ => rfl)).symm
    rw [map_val, Multiset.map_map]
    refine .trans ?_ (Fin.univ_val_map S.closed.toList.get).symm
    rw [List.ofFn_get, Multiset.coe_toList]

end KhovanovArc
