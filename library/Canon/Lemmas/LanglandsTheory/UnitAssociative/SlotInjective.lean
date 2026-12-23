import Canon.Lemmas.LanglandsTheory.UnitAssociative.InertEdges

/-!
# Maps of tuples that kill no tuple of non-zero classes

A map of tuples is slot injective at a position and at given degrees if a tuple of cycles there
with a boundary as value has a boundary among its members, and a pair of maps into one target is
jointly so if this holds of the differences of their values.  Both pass from the small square of a
move of the level and a restriction to the large one.  With two bracketings of one long edge they
leave no tuple of non-zero classes.

## Main definitions and results

* `LanglandsTheory.IsSlotInjective`, `LanglandsTheory.IsJointlyInjective`;
* `LanglandsTheory.isSlotInjective_of_square`, `LanglandsTheory.isJointlyInjective_of_squares`;
* `LanglandsTheory.exists_mem_boundaries_of_bracketings`: the contradiction from associativity.
-/

noncomputable section

universe u

open CategoryTheory Simplicial InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A A' B B' C : ModuleTuple.{u} k}

/-- The values on a tuple of cycles, as a tuple of cycles. -/
abbrev valueCycles (G : A ⟶ B) {e : Fin A.index.card → ℤ} (x : ∀ c, (A.obj c).cycles (e c)) :
    ∀ i, (B.obj i).cycles (∑ c ∈ fibre G.indexHom i, e c) :=
  fun i => ⟨_, toFun_mem_cycles G i x⟩

/-- A tuple of cycles whose value is a boundary has a boundary among its members. -/
def IsSlotInjective (G : A ⟶ B) (j : Fin B.index.card) (e : Fin A.index.card → ℤ) : Prop :=
  ∀ x : ∀ c, (A.obj c).cycles (e c),
    (G.maps j).toFun (cycleTuple x) ∈ (B.obj j).boundaries (∑ c ∈ fibre G.indexHom j, e c) →
      ∃ c ∈ fibre G.indexHom j, (x c).1 ∈ (A.obj c).boundaries (e c)

/-- If the values of two tuples of cycles under two maps followed by two maps to one position
differ by a boundary, the first tuple has a boundary among its members. -/
def IsJointlyInjective (G : A ⟶ B) (G' : A' ⟶ B') {R : B ⟶ C} {R' : B' ⟶ C}
    {l : Fin C.index.card} {j : Fin B.index.card} {j' : Fin B'.index.card}
    (hR : fibre R.indexHom l = {j}) (hR' : fibre R'.indexHom l = {j'})
    (e : Fin A.index.card → ℤ) (e' : Fin A'.index.card → ℤ) : Prop :=
  ∀ (x : ∀ c, (A.obj c).cycles (e c)) (x' : ∀ c, (A'.obj c).cycles (e' c)),
    ∑ c ∈ fibre G.indexHom j, e c = ∑ c ∈ fibre G'.indexHom j', e' c →
    positionHom R hR ((G.maps j).toFun (cycleTuple x)) -
        positionHom R' hR' ((G'.maps j').toFun (cycleTuple x')) ∈
      (C.obj l).boundaries (∑ c ∈ fibre G.indexHom j, e c) →
    ∃ c ∈ fibre G.indexHom j, (x c).1 ∈ (A.obj c).boundaries (e c)

/-- The sum over the fibres of a second map is the sum over the fibre of the composite. -/
theorem sum_values {F : A ⟶ B} {G : B ⟶ C} {H : A ⟶ C} (h : (F ≫ G).indexHom = H.indexHom)
    (e : Fin A.index.card → ℤ) (l : Fin C.index.card) :
    ∑ i ∈ fibre G.indexHom l, ∑ c ∈ fibre F.indexHom i, e c = ∑ c ∈ fibre H.indexHom l, e c :=
  h ▸ (isPreimage_fibre F.indexHom G.indexHom l).sum e

/-- An input of a composite is an input of one of the values. -/
theorem mem_fibre_of_values {F : A ⟶ B} {G : B ⟶ C} {H : A ⟶ C}
    (h : (F ≫ G).indexHom = H.indexHom) {i : Fin B.index.card} {l : Fin C.index.card}
    (hi : i ∈ fibre G.indexHom l) {c : Fin A.index.card} (hc : c ∈ fibre F.indexHom i) :
    c ∈ fibre H.indexHom l :=
  h ▸ (isPreimage_fibre F.indexHom G.indexHom l).mem hi (mem_fibre.1 hc)

/-- A cycle at a single input whose value is a boundary is one, for a quasi-isomorphism there. -/
theorem mem_boundaries_of_value {G : A ⟶ B} {j : Fin B.index.card} {a : Fin A.index.card}
    (ha : fibre G.indexHom j = {a}) (hG : (G.maps j).IsQuasiIsoAt a) {e : Fin A.index.card → ℤ}
    (x : ∀ c, (A.obj c).cycles (e c))
    (h : (G.maps j).toFun (cycleTuple x) ∈ (B.obj j).boundaries (∑ c ∈ fibre G.indexHom j, e c)) :
    (x a).1 ∈ (A.obj a).boundaries (e a) := by
  rw [positionHom_spec G ha, show ∑ c ∈ fibre G.indexHom j, e c = e a by
    rw [ha, Finset.sum_singleton]] at h
  refine (hG (e a)).2 _ (x a).2 ?_
  exact (congrArg (· ∈ _) (ModuleTuple.unaryPart_homog G rfl ha _ (x a).2.1)).mp h

variable [Algebra ℚ k] {a b a' b' c : (moduleFamily k) _⦋0⦌}

/-- **Slot injectivity passes from a small part to a large one.** In a square of edges, if the
restrictions are quasi-isomorphisms at single inputs and the small move is slot injective, so is
the large one. -/
theorem isSlotInjective_of_square {f : SSet.Edge a b} {g' : SSet.Edge b c} {g : SSet.Edge a a'}
    {f' : SSet.Edge a' c} {h : SSet.Edge a c} (T : SSet.Edge.CompStruct f g' h)
    (T' : SSet.Edge.CompStruct g f' h) {e : Fin (vertexTuple a).index.card → ℤ}
    {i : Fin (vertexTuple b).index.card} {j : Fin (vertexTuple c).index.card}
    (hi : fibre (levelEdgeMap g').indexHom j = {i})
    (hf₀ : crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g').indexHom j) e = 0)
    (hg₀ : crossing (levelEdgeMap g).indexHom
      (fibre (levelEdgeMap g ≫ levelEdgeMap f').indexHom j) e = 0)
    (hg : ∀ d ∈ fibre (levelEdgeMap f').indexHom j, ∃ p,
      fibre (levelEdgeMap g).indexHom d = {p} ∧ ((levelEdgeMap g).maps d).IsQuasiIsoAt p)
    (H : IsSlotInjective (levelEdgeMap f') j fun d => ∑ p ∈ fibre (levelEdgeMap g).indexHom d, e p) :
    IsSlotInjective (levelEdgeMap f) i e := by
  intro x hx
  have hT := levelEdgeMap_comp_indexHom T
  have hT' := levelEdgeMap_comp_indexHom T'
  have hsum : ∑ p ∈ fibre (levelEdgeMap h).indexHom j, e p =
      ∑ p ∈ fibre (levelEdgeMap f).indexHom i, e p := by
    rw [← sum_values hT e j, hi, Finset.sum_singleton]
  have key := values_sub_mem_boundaries T T' j hf₀ hg₀ x
  have hleft : ((levelEdgeMap g').maps j).toFun
      (MultilinearMap.values (levelEdgeMap f).maps (cycleTuple x)) ∈
        ((vertexTuple c).obj j).boundaries (∑ p ∈ fibre (levelEdgeMap h).indexHom j, e p) := by
    rw [positionHom_spec _ hi, hsum]
    exact positionHom_mem_boundaries _ hi hx
  have hright := sub_mem hleft key
  rw [sub_sub_cancel, ← sum_values hT' e j] at hright
  obtain ⟨d, hd, hdb⟩ := H (valueCycles (levelEdgeMap g) x) hright
  obtain ⟨p, hp, hq⟩ := hg d hd
  have hp' := mem_fibre_of_values hT' hd (hp.symm.subset (Finset.mem_singleton_self p))
  obtain ⟨i', hi', hpi⟩ := (isPreimage_fibre _ _ j p).1 (hT.symm ▸ hp')
  rw [hi, Finset.mem_singleton] at hi'
  exact ⟨p, mem_fibre.2 (hi' ▸ hpi), mem_boundaries_of_value hp hq x hdb⟩

/-- In a square with a further restriction, the restricted value of the large move and that of
the small one on the restricted tuple differ by a boundary. -/
theorem positionHom_sub_mem_boundaries {d : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b}
    {g' : SSet.Edge b c} {g : SSet.Edge a a'} {f' : SSet.Edge a' c} {h : SSet.Edge a c}
    {R : SSet.Edge b d} {R' : SSet.Edge c d}
    (T : SSet.Edge.CompStruct f g' h) (T' : SSet.Edge.CompStruct g f' h)
    (S : SSet.Edge.CompStruct g' R' R) {e : Fin (vertexTuple a).index.card → ℤ}
    {i : Fin (vertexTuple b).index.card} {j : Fin (vertexTuple c).index.card}
    {l : Fin (vertexTuple d).index.card} (hi : fibre (levelEdgeMap g').indexHom j = {i})
    (hR : fibre (levelEdgeMap R).indexHom l = {i}) (hR' : fibre (levelEdgeMap R').indexHom l = {j})
    (hf₀ : crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g').indexHom j) e = 0)
    (hg₀ : crossing (levelEdgeMap g).indexHom
      (fibre (levelEdgeMap g ≫ levelEdgeMap f').indexHom j) e = 0)
    (x : ∀ p, ((vertexTuple a).obj p).cycles (e p)) :
    positionHom (levelEdgeMap R) hR (((levelEdgeMap f).maps i).toFun (cycleTuple x)) -
        positionHom (levelEdgeMap R') hR'
          (((levelEdgeMap f').maps j).toFun (cycleTuple (valueCycles (levelEdgeMap g) x))) ∈
      ((vertexTuple d).obj l).boundaries (∑ p ∈ fibre (levelEdgeMap f).indexHom i, e p) := by
  have hsum : ∑ p ∈ fibre (levelEdgeMap h).indexHom j, e p =
      ∑ p ∈ fibre (levelEdgeMap f).indexHom i, e p := by
    rw [← sum_values (levelEdgeMap_comp_indexHom T) e j, hi, Finset.sum_singleton]
  have key := values_sub_mem_boundaries T T' j hf₀ hg₀ x
  rw [positionHom_spec _ hi, hsum] at key
  have k₁ := positionHom_mem_boundaries (levelEdgeMap R') hR' key
  rw [map_sub] at k₁
  have k₂ := unaryPart_sub_mem_boundaries S hi hR' hR (toFun_mem_cycles (levelEdgeMap f) i x)
  exact (congrArg (· ∈ _) (sub_sub_sub_cancel_left _ _ _)).mp (sub_mem k₁ k₂)

/-- **Joint injectivity passes from small parts to large ones.** -/
theorem isJointlyInjective_of_squares {d : (moduleFamily k) _⦋0⦌}
    {a₁ b₁ c₁ e₁ : (moduleFamily k) _⦋0⦌}
    {f : SSet.Edge a b} {g' : SSet.Edge b c} {g : SSet.Edge a a'} {f' : SSet.Edge a' c}
    {h : SSet.Edge a c} {R : SSet.Edge b d} {R' : SSet.Edge c d}
    (T : SSet.Edge.CompStruct f g' h) (T' : SSet.Edge.CompStruct g f' h)
    (S : SSet.Edge.CompStruct g' R' R)
    {f₁ : SSet.Edge a₁ b₁} {g₁' : SSet.Edge b₁ c₁} {g₁ : SSet.Edge a₁ e₁}
    {f₁' : SSet.Edge e₁ c₁} {h₁ : SSet.Edge a₁ c₁} {R₁ : SSet.Edge b₁ d} {R₁' : SSet.Edge c₁ d}
    (T₁ : SSet.Edge.CompStruct f₁ g₁' h₁) (T₁' : SSet.Edge.CompStruct g₁ f₁' h₁)
    (S₁ : SSet.Edge.CompStruct g₁' R₁' R₁)
    {e : Fin (vertexTuple a).index.card → ℤ} {e' : Fin (vertexTuple a₁).index.card → ℤ}
    {i : Fin (vertexTuple b).index.card} {j : Fin (vertexTuple c).index.card}
    {i₁ : Fin (vertexTuple b₁).index.card} {j₁ : Fin (vertexTuple c₁).index.card}
    {l : Fin (vertexTuple d).index.card} (hi : fibre (levelEdgeMap g').indexHom j = {i})
    (hR : fibre (levelEdgeMap R).indexHom l = {i}) (hR' : fibre (levelEdgeMap R').indexHom l = {j})
    (hi₁ : fibre (levelEdgeMap g₁').indexHom j₁ = {i₁})
    (hR₁ : fibre (levelEdgeMap R₁).indexHom l = {i₁})
    (hR₁' : fibre (levelEdgeMap R₁').indexHom l = {j₁})
    (hf₀ : crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g').indexHom j) e = 0)
    (hg₀ : crossing (levelEdgeMap g).indexHom
      (fibre (levelEdgeMap g ≫ levelEdgeMap f').indexHom j) e = 0)
    (hf₁ : crossing (levelEdgeMap f₁).indexHom
      (fibre (levelEdgeMap f₁ ≫ levelEdgeMap g₁').indexHom j₁) e' = 0)
    (hg₁ : crossing (levelEdgeMap g₁).indexHom
      (fibre (levelEdgeMap g₁ ≫ levelEdgeMap f₁').indexHom j₁) e' = 0)
    (hg : ∀ q ∈ fibre (levelEdgeMap f').indexHom j, ∃ p,
      fibre (levelEdgeMap g).indexHom q = {p} ∧ ((levelEdgeMap g).maps q).IsQuasiIsoAt p)
    (H : IsJointlyInjective (levelEdgeMap f') (levelEdgeMap f₁') hR' hR₁'
      (fun q => ∑ p ∈ fibre (levelEdgeMap g).indexHom q, e p)
      fun q => ∑ p ∈ fibre (levelEdgeMap g₁).indexHom q, e' p) :
    IsJointlyInjective (levelEdgeMap f) (levelEdgeMap f₁) hR hR₁ e e' := by
  intro x x' hn hx
  have hT := levelEdgeMap_comp_indexHom T
  have hT' := levelEdgeMap_comp_indexHom T'
  have d₀ : ∑ q ∈ fibre (levelEdgeMap f').indexHom j,
      ∑ p ∈ fibre (levelEdgeMap g).indexHom q, e p =
      ∑ p ∈ fibre (levelEdgeMap f).indexHom i, e p := by
    rw [sum_values hT' e j, ← sum_values hT e j, hi, Finset.sum_singleton]
  have d₁ : ∑ q ∈ fibre (levelEdgeMap f₁').indexHom j₁,
      ∑ p ∈ fibre (levelEdgeMap g₁).indexHom q, e' p =
      ∑ p ∈ fibre (levelEdgeMap f₁).indexHom i₁, e' p := by
    rw [sum_values (levelEdgeMap_comp_indexHom T₁') e' j₁,
      ← sum_values (levelEdgeMap_comp_indexHom T₁) e' j₁, hi₁, Finset.sum_singleton]
  have k₀ := positionHom_sub_mem_boundaries T T' S hi hR hR' hf₀ hg₀ x
  have k₁ := positionHom_sub_mem_boundaries T₁ T₁' S₁ hi₁ hR₁ hR₁' hf₁ hg₁ x'
  rw [← hn] at k₁
  have k := add_mem (sub_mem hx k₀) k₁
  rw [← d₀] at k
  obtain ⟨q, hq, hqb⟩ := H (valueCycles (levelEdgeMap g) x) (valueCycles (levelEdgeMap g₁) x')
    ((d₀.trans hn).trans d₁.symm) (by simpa using k)
  obtain ⟨p, hp, hqi⟩ := hg q hq
  have hp' := mem_fibre_of_values hT' hq (hp.symm.subset (Finset.mem_singleton_self p))
  obtain ⟨i', hi', hpi⟩ := (isPreimage_fibre _ _ j p).1 (hT.symm ▸ hp')
  rw [hi, Finset.mem_singleton] at hi'
  exact ⟨p, mem_fibre.2 (hi' ▸ hpi), mem_boundaries_of_value hp hqi x hqb⟩

/-- **Associativity leaves no tuple of non-zero classes** if the last steps of two bracketings
are jointly injective at their degrees and the first step of one is slot injective. -/
theorem exists_mem_boundaries_of_bracketings {f : SSet.Edge a b} {g : SSet.Edge b c}
    {f' : SSet.Edge a b'} {g' : SSet.Edge b' c} {h : SSet.Edge a c}
    (T : SSet.Edge.CompStruct f g h) (T' : SSet.Edge.CompStruct f' g' h)
    {e : Fin (vertexTuple a).index.card → ℤ} {j : Fin (vertexTuple c).index.card}
    {R : SSet.Edge c a'} {l : Fin (vertexTuple a').index.card}
    (hR : fibre (levelEdgeMap R).indexHom l = {j})
    (hf₀ : crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g).indexHom j) e = 0)
    (hf₀' : crossing (levelEdgeMap f').indexHom
      (fibre (levelEdgeMap f' ≫ levelEdgeMap g').indexHom j) e = 0)
    (Hg : IsJointlyInjective (levelEdgeMap g) (levelEdgeMap g') hR hR
      (fun i => ∑ p ∈ fibre (levelEdgeMap f).indexHom i, e p)
      fun i => ∑ p ∈ fibre (levelEdgeMap f').indexHom i, e p)
    (Hf : ∀ i ∈ fibre (levelEdgeMap g).indexHom j, IsSlotInjective (levelEdgeMap f) i e)
    (x : ∀ p, ((vertexTuple a).obj p).cycles (e p)) :
    ∃ p ∈ fibre (levelEdgeMap h).indexHom j, (x p).1 ∈ ((vertexTuple a).obj p).boundaries (e p) := by
  have hT := levelEdgeMap_comp_indexHom T
  have hT' := levelEdgeMap_comp_indexHom T'
  have key := values_sub_mem_boundaries T T' j hf₀ hf₀' x
  have hdiff := positionHom_mem_boundaries (levelEdgeMap R) hR key
  rw [map_sub, ← sum_values hT e j] at hdiff
  obtain ⟨i, hi, hib⟩ := Hg (valueCycles (levelEdgeMap f) x) (valueCycles (levelEdgeMap f') x)
    ((sum_values hT e j).trans (sum_values hT' e j).symm) hdiff
  obtain ⟨p, hp, hpb⟩ := Hf i hi x hib
  exact ⟨p, mem_fibre_of_values hT hi hp, hpb⟩

end LanglandsTheory

end
