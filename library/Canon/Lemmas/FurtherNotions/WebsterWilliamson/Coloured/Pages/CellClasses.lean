import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Levels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.CrossingCells
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClosedClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.OpenEquations

/-!
# Classes on closed substacks of open cells of webs

Let the strands of a web be cut into two parts. On the cell where the minors for the first parts are
invertible, the elimination gives the classes on the closed substacks where some rows of the columns
in the first parts vanish. If all other entries of these columns vanish on a closed substack, then
it lies in the cell.

## Main results

* `WebsterWilliamson.Web.IsCut.bijective_closedPull`: closed substacks inside the cell.
* `WebsterWilliamson.Web.IsCut.bijective_restrictPull`: the classes after the elimination.
* `WebsterWilliamson.Web.bijective_closedPull_fromCrossing`: the first columns of square blocks are
  split off on both sides.
-/

universe w

open CategoryTheory Abelian Matrix StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts
open FurtherNotions.WebsterWilliamson hiding extMap extMap_apply

section Corner

variable {N : ℕ} {A : Type*} [CommRing A] {p M : Matrix (Fin N) (Fin N) A}

/-- The corner of an invertible block triangular matrix is invertible. -/
theorem isUnit_corner_of_mul_eq_zero (hp : p * p = p) (hM : IsUnit M) (h : (1 - p) * M * p = 0) :
    IsUnit (corner p M) := by
  obtain ⟨M, rfl⟩ := hM
  have h' : p * (M * p) = M * p := by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at h
    exact h.symm
  have h₁ : corner p M⁻¹.1 * corner p M.1 = 1 := by
    simp only [corner, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp, h',
      Units.inv_mul_cancel_left]
    abel
  exact ⟨⟨_, _, mul_eq_one_comm.1 h₁, h₁⟩, rfl⟩

end Corner

variable {N : ℕ}

section Cut

variable {k : Type} {V : Web N} {D : V.Vertex → Set (Fin N)} (h : V.IsCut D) [Fintype V.Vertex]
  {E : V.Vertex → Set (Fin N × Fin N)}

theorem Web.IsCut.comp_cellMap {V' X : Web N} {D' : V'.Vertex → Set (Fin N)} [Fintype V'.Vertex]
    (h' : V'.IsCut D') (f : V'.Hom V) (hD : ∀ a, D' (f.vertex a) = D a) (k : Type) [CommRing k]
    {g : V.Hom X} {g' : V'.Hom X} (hg : g.comp f = g') :
    ((g.map k).comp (h.entry k).openPart.inclusion).comp (h.cellMap h' f hD k) =
      (g'.map k).comp (h'.entry k).openPart.inclusion := by
  subst hg
  rfl

theorem Web.IsCut.isSmooth_cellMap [Field k] {V' : Web N} {D' : V'.Vertex → Set (Fin N)}
    [Fintype V'.Vertex] (h' : V'.IsCut D') {f : V'.Hom V} (hD : ∀ a, D' (f.vertex a) = D a)
    (hf : (f.map k).IsSmooth) : (h.cellMap h' f hD k).IsSmooth :=
  hf.restrict _

/-- The minors are invertible where the other entries of the columns vanish. -/
theorem Web.IsCut.isUnit_entry [CommRing k] {A : Type} [CommRing A] [Algebra k A]
    (hD : ∀ a i j, i ∉ D a → j ∈ D a → (i, j) ∈ E a) (x : (V.stack k).Points A) :
    IsUnit (Ideal.Quotient.mk (entryIdeal E x) ((h.entry k).value x)) := by
  let π := Ideal.Quotient.mkₐ k (entryIdeal E x)
  have h₁ : π ((h.entry k).value x) = (h.entry k).value (mapPoint π x) := (h.entry k).map_value π x
  refine (congrArg IsUnit h₁).mpr ((h.mem_openPart_iff _).2 fun a ↦ ?_)
  refine isUnit_corner_of_mul_eq_zero coordinateProjector_mul_self
    (V.points _ (mapPoint π x) a).1.isUnit (Matrix.ext fun i j ↦ ?_)
  rw [one_sub_coordinateProjector, coordinateProjector_mul_mul_apply]
  by_cases hi : i ∈ D a
  · simp [hi]
  by_cases hj : j ∈ D a
  · have : (V.points _ (mapPoint π x) a).1.1 i j = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, (i, j), hD a i j hi hj, rfl⟩)
    simp [this]
  · simp [hj]

variable [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (hE : V.IsBlockUnion E) (b : ℤ) (n : ℕ)

/-- If the columns in the sets have no other entries on a closed substack, then it lies in the open
substack where the minors are invertible. -/
theorem Web.IsCut.bijective_closedPull (hD : ∀ a i j, i ∉ D a → j ∈ D a → (i, j) ∈ E a) :
    Function.Bijective (closedPull F ℓ (φ := (h.entry k).openPart.inclusion)
      (U := openPreimage (h.entry k).openPart.inclusion (nonzeroPart hE k)) (V := nonzeroPart hE k)
        (OpenPart.isSmooth_inclusion _) (respectsClosed_openPreimage _ _) b n) :=
  (bijective_extPush_iff ..).2 (Equations.bijective_mapExactFunctor_comp_of_isUnit
    (E := entryEquations hE k) (fun _ _ _ ↦ h.isUnit_entry hD) b (isOpenQuotient_toClosedPart _ _)
      (isOpenQuotient_toClosedPart _ _) (map_toClosedTwist _ _) _ n)

variable {R : V.Vertex → Set (Fin N)} (hR : ∀ a, Disjoint (R a) (D a))
  (hER : ∀ a i j, (i, j) ∈ E a ↔ i ∈ R a ∧ j ∈ D a)

include hE hR hER

/-- The web after the elimination has the same classes as the closed substack of the cell where some
rows of the columns in the sets are zero. -/
theorem Web.IsCut.bijective_restrictPull {U : OpenPart (h.cell k)} (hU : ∀ (A : Type) [CommRing A]
      [Algebra k A] (x : (h.cell k).Points A), x ∈ U.1 A ↔ entryIdeal E x.1 = ⊤) :
    Function.Bijective
      (restrictPull F ℓ (h.isAffineBundle_elimination (k := k)).isSmooth U b n) := by
  obtain rfl : E = fun a ↦ {p | p.1 ∈ R a ∧ p.2 ∈ D a} :=
    funext fun a ↦ Set.ext fun p ↦ hER a p.1 p.2
  obtain rfl : U = openPreimage (h.entry k).openPart.inclusion (nonzeroPart hE k) :=
    Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext (hU A))
  exact (bijective_extPush_iff ..).2 (h.bijective_mapExactFunctor_comp hR hE b
    (isOpenQuotient_toClosedPart _ _) _ n)

end Cut

namespace Web

variable {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {I : ι → ℕ} {k : Type}

theorem kernelEntries_subset (h : ∀ t (j : Fin (m t)), (j : ℕ) < I t →
    (κ t).col j ∉ Set.range (κ t).row) (a : W.Vertex) :
    kernelEntries κ I a ⊆ crossingEntries κ I a := by
  rintro ⟨_, _⟩ ⟨t, rfl, ⟨i, rfl⟩, h'⟩
  exact ⟨t, rfl, h', fun ⟨j, hj, hj'⟩ ↦ h t j hj ⟨i, hj'.symm⟩⟩

section Vertex

variable (h : Function.Injective fun t ↦ (κ t).vertex) {a : W.Vertex} {i j : Fin N}

include h

theorem mem_crossingEntries_iff :
    (i, j) ∈ crossingEntries κ I a ↔ i ∈ (levelColumns κ I a)ᶜ ∧ j ∈ levelColumns κ I a := by
  constructor
  · rintro ⟨t, rfl, hj, hi⟩
    refine ⟨?_, t, rfl, hj⟩
    rintro ⟨s, hs, hi'⟩
    obtain rfl := h hs
    exact hi hi'
  · rintro ⟨hi, t, rfl, hj⟩
    exact ⟨t, rfl, hj, fun h ↦ hi ⟨t, rfl, h⟩⟩

theorem mem_kernelEntries_iff : (i, j) ∈ kernelEntries κ I a ↔
    (∃ t, (κ t).vertex = a ∧ i ∈ Set.range (κ t).row) ∧ j ∈ levelColumns κ I a := by
  constructor
  · rintro ⟨t, rfl, hi, hj⟩
    exact ⟨⟨t, rfl, hi⟩, t, rfl, hj⟩
  · rintro ⟨⟨t, rfl, hi⟩, s, hs, hj⟩
    obtain rfl := h hs
    exact ⟨s, rfl, hi, hj⟩

theorem disjoint_levelColumns (h' : ∀ t (j : Fin (m t)), (j : ℕ) < I t →
      (κ t).col j ∉ Set.range (κ t).row) (a : W.Vertex) :
    Disjoint {i | ∃ t, (κ t).vertex = a ∧ i ∈ Set.range (κ t).row} (levelColumns κ I a) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl, hi⟩ ⟨s, hs, j, hj, rfl⟩
  obtain rfl := h hs
  exact h' s j hj hi

end Vertex

/-- The ideal that entries of inverse images of matrices generate. -/
theorem entryIdeal_onPoints [CommRing k] {V : Web N} (f : V.Hom W)
    {E : W.Vertex → Set (Fin N × Fin N)} {E' : V.Vertex → Set (Fin N × Fin N)}
    (h : ∀ a p, p ∈ E' a ↔ ∃ a', f.vertex a' = a ∧ p ∈ E a') {A : Type} [CommRing A] [Algebra k A]
    (x : (V.stack k).Points A) : entryIdeal E ((f.map k).onPoints x) = entryIdeal E' x := by
  refine congrArg Ideal.span (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨a, p, hp, rfl⟩
    exact ⟨_, p, (h _ _).2 ⟨a, rfl, hp⟩, rfl⟩
  · rintro ⟨_, p, hp, rfl⟩
    obtain ⟨a, rfl, hp'⟩ := (h _ _).1 hp
    exact ⟨a, p, hp', rfl⟩

theorem isBlockUnion_flags (E : W.Vertex → Set (Fin N × Fin N)) : W.flags.IsBlockUnion E := by
  rintro _ _ _ _ _ h rfl rfl
  exact h

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

theorem levelOpen_one [CommRing k] :
    levelOpen k hκ 1 I 1 = nonzeroPart (isBlockUnion_kernelEntries I hκ) k := by
  have key (J : ι → ℕ) (hJ : J = I) (h : IsBlockUnion (kernelWeb κ I) (kernelEntries κ J)) :
      nonzeroPart h k = nonzeroPart (isBlockUnion_kernelEntries I hκ) k := by
    subst hJ
    rfl
  exact key _ (by simp) _

/-- The inverse image of the open part where some entries are not zero, for a map of cells. -/
theorem IsCut.mem_openPreimage_cellMap [CommRing k] {V V' : Web N} {D : V.Vertex → Set (Fin N)}
    {D' : V'.Vertex → Set (Fin N)} [Fintype V.Vertex] [Fintype V'.Vertex] {h : V.IsCut D}
    {h' : V'.IsCut D'} {f : V'.Hom V} {hD : ∀ a, D' (f.vertex a) = D a}
    {E : V.Vertex → Set (Fin N × Fin N)} {hE : V.IsBlockUnion E}
    {E' : V'.Vertex → Set (Fin N × Fin N)}
    (hE' : ∀ a p, p ∈ E' a ↔ ∃ a', f.vertex a' = a ∧ p ∈ E a') {A : Type} [CommRing A]
    [Algebra k A] (x : (h'.cell k).Points A) : x ∈ (openPreimage (h.cellMap h' f hD k)
      (openPreimage (h.entry k).openPart.inclusion (nonzeroPart hE k))).1 A ↔
        entryIdeal E' x.1 = ⊤ := by
  rw [← entryIdeal_onPoints f hE' x.1]
  rfl

section Inverse

variable [CommRing k] {V : Web N} {f : V.Hom (kernelWeb κ I)} {E : V.Vertex → Set (Fin N × Fin N)}
  {A : Type} [CommRing A] [Algebra k A]

/-- The inverse image of the open part where the first columns of the square blocks are not zero. -/
theorem mem_openPreimage_levelOpen {U : OpenPart (V.stack k)}
    (h : ∀ a p, p ∈ E a ↔ ∃ a', f.vertex a' = a ∧ p ∈ kernelEntries κ I a')
    (x : (Weil.openSubstack U).Points A) : x ∈ (openPreimage ((f.map k).comp U.inclusion)
      (levelOpen k hκ 1 I 1)).1 A ↔ entryIdeal E x.1 = ⊤ := by
  rw [levelOpen_one, ← entryIdeal_onPoints f h]
  rfl

end Inverse

section Cohomology

variable [Finite W.Edge] [Field k] [Fintype k] {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (hκ' : Function.Injective fun t ↦ W.left (κ t).vertex)
  (hlr : ∀ s t, W.left (κ s).vertex ≠ W.right (κ t).vertex)
  (h₁ : ∀ t (j : Fin (m t)), (j : ℕ) < I t → (κ t).col j ∉ Set.range (κ t).row)
  (h₂ : ∀ t (j : Fin (m t)), (j : ℕ) < I t → ∀ q,
    W.vertex (κ t).vertex q = W.vertex (κ t).vertex ((κ t).col j) ↔ q ∈ Set.range (κ t).row ∨
      W.edge (W.left (κ t).vertex) q = W.edge (W.left (κ t).vertex) ((κ t).col j))

include hlr h₁ h₂

/-- Where the first columns of the square blocks vanish, their image is split off on the left. -/
theorem bijective_closedPull_fromCrossing (h : ((fromCrossing κ I).map k).RespectsClosed
      (nonzeroPart (isBlockUnion_crossingEntries hκ hκ') k) (levelOpen k hκ 1 I 1)) (b : ℤ)
    (n : ℕ) : Function.Bijective (closedPull F ℓ (isSmooth_fromRefined _ _ k) h b n) := by
  revert h
  rw [levelOpen_one]
  exact fun h ↦ (bijective_extPush_iff ..).2 (bijective_mapExactFunctor_crossing hκ hκ' hlr h₁ h₂ b
    (isOpenQuotient_toClosedPart _ _) (isOpenQuotient_toClosedPart _ _) _ (map_toClosedTwist _ h)
      _ n)

end Cohomology

end Web

end WebsterWilliamson
