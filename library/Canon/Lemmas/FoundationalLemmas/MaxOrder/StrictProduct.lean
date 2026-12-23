import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Detection

/-!
# A class of weak equivalences without identities

Let `W` be the class of the strict inequality `false ≤ true` in the symmetric monoidal category of
truth values under disjunction. A morphism of families lies in `W^⊗` only when each of its
members is this inequality, so `(false, true) ≤ (true, true)`, one of whose members is an
identity, does not, and it is in fact not inverted by any localization at `W^⊗`. The invariant
that sees this is the set of morphisms out of `(false, true)`, those that factor through a
constant family being identified to a base point.

## Main results

* `FoundationalLemmas.MaxOrder.not_isInvertibleEdge_loc_rises`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.MaxOrder

variable {M : Type} [SemilatticeSup M] [OrderBot M]

/-- The members of an edge in `W^⊗` over `id_⟨n⟩` are the end points of edges of `W`. -/
theorem exists_member_of_isTensorWeakEquivalence
    {W : (underlyingCategory (proj M)) _⦋1⦌ → Prop} {n : ℕ} {a b : Fin n → M} (h : a ≤ b)
    (he : IsTensorWeakEquivalence (proj M) W (edge (idHom h))) (i : Fin n) :
    ∃ w, W w ∧
      ((underlyingι (proj M)).app _ w).down.obj 0 = ⟨FinPointed.of 1, fun _ => a i⟩ ∧
      ((underlyingι (proj M)).app _ w).down.obj 1 = ⟨FinPointed.of 1, fun _ => b i⟩ := by
  have target : ∀ {v : Fin n → M} {c : (total M) _⦋1⦌}, IsCocartesianEdge (proj M) c →
      (proj M).app _ c = finStarEdge (FinPointed.proj n i) →
      c.down.obj 0 = ⟨FinPointed.of n, v⟩ →
      c.down.obj 1 = ⟨FinPointed.of 1, fun _ => v i⟩ := by
    intro v c hc hc' h0
    obtain ⟨a', b', f, hf, rfl⟩ := exists_edge_eq _ c hc'
    obtain rfl : a' = v := eq_of_heq (Family.mk.inj h0).2
    have hb : b' = push (FinPointed.proj n i) a' := hf ▸ (isCocartesianEdge_edge_iff f).1 hc
    exact congrArg (Family.mk _) (hb.trans (push_proj i a'))
  obtain ⟨m, hm, hall⟩ := he
  obtain rfl : n = m := congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => (z.down.obj 0 : ℕ))
    ((proj_edge (idHom h)).symm.trans hm)
  obtain ⟨c, c', w, σ, σ', hc, hc', hcp, hcp', hw, hσ2, hσ0, hσ2', hσ0', hσ1⟩ := hall i
  have v : ∀ (τ : (total M) _⦋2⦌), ((total M).δ 2 τ).down.obj 0 = τ.down.obj 0 ∧
      ((total M).δ 2 τ).down.obj 1 = τ.down.obj 1 ∧
      ((total M).δ 0 τ).down.obj 0 = τ.down.obj 1 ∧
      ((total M).δ 0 τ).down.obj 1 = τ.down.obj 2 ∧
      ((total M).δ 1 τ).down.obj 0 = τ.down.obj 0 ∧
      ((total M).δ 1 τ).down.obj 1 = τ.down.obj 2 :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := v σ
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := v σ'
  rw [hσ2] at p1 p2
  rw [hσ0] at p3 p4
  rw [hσ2'] at q1 q2
  rw [hσ0'] at q3 q4
  have ha := target (v := a) hc hcp (by rw [q1, ← q5, ← hσ1, p5, ← p1]; rfl)
  have hb := target (v := b) hc' hcp' (by rw [p3, ← p2]; rfl)
  exact ⟨w, hw, by rw [q3, ← q2]; exact ha, by rw [q4, ← q6, ← hσ1, p6, ← p4]; exact hb⟩

/-- A family all of whose members are equal. -/
def IsConstant (x : Family Bool) : Prop := ∀ i j, x.val i = x.val j

/-- The family `(false, true)`. -/
abbrev mixedPair : Family Bool := ⟨FinPointed.of 2, ![false, true]⟩

/-- A morphism out of `(false, true)` that factors through a constant family. -/
def ThroughConstant {x : Family Bool} (f : mixedPair ⟶ x) : Prop :=
  ∃ (c : Family Bool) (g : mixedPair ⟶ c) (h : c ⟶ x), IsConstant c ∧ g ≫ h = f

/-- Following a morphism through a constant family gives one. -/
theorem ThroughConstant.comp {x y : Family Bool} {f : mixedPair ⟶ x} (hf : ThroughConstant f)
    (k : x ⟶ y) : ThroughConstant (f ≫ k) := by
  obtain ⟨c, g, h, hc, rfl⟩ := hf
  exact ⟨c, g, h ≫ k, hc, (Category.assoc _ _ _).symm⟩

/-- The identity of `(false, true)` does not factor through a constant family. -/
theorem not_throughConstant_id : ¬ ThroughConstant (𝟙 mixedPair) := by
  rintro ⟨c, g, h, hc, hgh⟩
  have key : ∀ i : Fin 2, ∃ j, g.1.hom.toFun (some i) = some j ∧
      h.1.hom.toFun (some j) = some i := by
    intro i
    have e := congrArg (fun k => k.1.hom.toFun (some i)) hgh
    change h.1.hom.toFun (g.1.hom.toFun (some i)) = some i at e
    cases hi : g.1.hom.toFun (some i) with
    | none =>
      rw [hi, show h.1.hom.toFun none = none from h.1.hom.map_point] at e
      exact absurd e.symm (Option.some_ne_none _)
    | some j => exact ⟨j, rfl, by rwa [hi] at e⟩
  obtain ⟨j₀, -, h₀⟩ := key 0
  obtain ⟨j₁, g₁, -⟩ := key 1
  have h1 : (true : Bool) ≤ c.val j₁ := g.2 1 j₁ g₁
  have h2 : c.val j₀ ≤ false := h.2 j₀ 0 h₀
  rw [hc j₀ j₁] at h2
  exact absurd (h1.trans h2) (by decide)

open Classical in
/-- The morphisms out of `(false, true)`, those through constant families collapsed to a base
point, as a functor to sets. -/
def freshMaps : Family Bool ⥤ Type where
  obj x := Option {f : mixedPair ⟶ x // ¬ ThroughConstant f}
  map {x y} k := TypeCat.ofHom fun o => o.bind fun f =>
    if h : ThroughConstant (f.1 ≫ k) then none else some ⟨f.1 ≫ k, h⟩
  map_id x := ConcreteCategory.hom_ext _ _ fun o => by
    rcases o with _ | ⟨f, hf⟩
    · rfl
    · simp [hf]
  map_comp {x y z} k l := ConcreteCategory.hom_ext _ _ fun o => by
    rcases o with _ | ⟨f, hf⟩
    · rfl
    · by_cases h : ThroughConstant (f ≫ k)
      · have h' : ThroughConstant (f ≫ k ≫ l) := Category.assoc f k l ▸ h.comp l
        simp [h, h']
      · simp [h, Category.assoc]

/-- At a constant family the collapsed morphisms are the base point alone. -/
theorem subsingleton_freshMaps {x : Family Bool} (hx : IsConstant x) :
    Subsingleton (freshMaps.obj x) := by
  refine ⟨fun o o' => ?_⟩
  have h : ∀ o : Option {f : mixedPair ⟶ x // ¬ ThroughConstant f}, o = none := by
    rintro (_ | ⟨f, hf⟩)
    · rfl
    · exact absurd ⟨x, f, 𝟙 x, hx, Category.comp_id f⟩ hf
  exact (h o).trans (h o').symm

/-- The values of `freshMaps` as the objects of a small category of sets. -/
abbrev FreshValues : Type := InducedCategory Type fun x : Family Bool => freshMaps.obj x

/-- `freshMaps` with values in the small category of its values. -/
def freshFunctor : Family Bool ⥤ FreshValues where
  obj x := x
  map k := InducedCategory.homMk (freshMaps.map k)
  map_id x := InducedCategory.hom_ext (freshMaps.map_id x)
  map_comp k l := InducedCategory.hom_ext (freshMaps.map_comp k l)

/-- `freshFunctor` as a map to the nerve of a small category. -/
def freshMap : total Bool ⟶ nerve FreshValues := fromTotal Bool ≫ nerveMap freshFunctor

/-- The edge of a morphism goes to the edge of its value. -/
theorem freshMap_edge {x y : Family Bool} (f : x ⟶ y) :
    freshMap.app _ (edge f) = ComposableArrows.mk₁ (freshFunctor.map f) :=
  nerveMap_app_mk₁ _ f

/-- `freshMap` inverts `W^⊗`: the two ends of such an edge are constant families. -/
theorem isInvertibleEdge_freshMap {e : (total Bool) _⦋1⦌}
    (he : IsTensorWeakEquivalence (proj Bool) Rises e) :
    (nerve FreshValues).IsInvertibleEdge (freshMap.app _ e) := by
  obtain ⟨n, hn, -⟩ := id he
  obtain ⟨a, b, f, hf, rfl⟩ := exists_edge_eq _ e hn
  have h : a ≤ b := fun i => f.2 i i (by rw [hf]; rfl)
  obtain rfl : f = idHom h := Subtype.ext hf
  have hab : ∀ i, a i = false ∧ b i = true := by
    intro i
    obtain ⟨w, ⟨hw₀, hw₁⟩, e₀, e₁⟩ := exists_member_of_isTensorWeakEquivalence h he i
    rw [e₀] at hw₀
    rw [e₁] at hw₁
    exact ⟨hw₀ (0 : Fin 1), hw₁ (0 : Fin 1)⟩
  have ha : Subsingleton (freshMaps.obj (freshFunctor.obj ⟨FinPointed.of n, a⟩)) :=
    subsingleton_freshMaps fun i j => (hab i).1.trans (hab j).1.symm
  have hb : Subsingleton (freshMaps.obj (freshFunctor.obj ⟨FinPointed.of n, b⟩)) :=
    subsingleton_freshMaps fun i j => (hab i).2.trans (hab j).2.symm
  rw [freshMap_edge]
  have : IsIso (freshFunctor.map (idHom (n := n) h)) :=
    ⟨InducedCategory.homMk (TypeCat.ofHom fun _ => none),
      InducedCategory.hom_ext (ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _),
      InducedCategory.hom_ext (ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _)⟩
  exact isInvertibleEdge_nerve_mk₁ _

/-- No localization at `W^⊗` inverts `(false, true) ≤ (true, true)`: one member in `W` and one
identity do not make a product of edges in `W`. -/
theorem not_isInvertibleEdge_loc_rises (L : SymmetricMonoidalLocalization (proj Bool) Rises) :
    ¬ L.total.IsInvertibleEdge (L.loc.app _ (edge (idHom
      (show (![false, true] : Fin 2 → Bool) ≤ ![true, true] from
        fun i => by fin_cases i <;> simp)))) := by
  intro hinv
  have := quasicategory_of_innerFibrations_finPointedNerve _ (innerFibrations_proj Bool)
  have h := LocalizationFibre.isInvertibleEdge_app_of_loc L freshMap
    (fun _ => isInvertibleEdge_freshMap) hinv
  rw [freshMap_edge] at h
  have hiso := isIso_of_isInvertibleEdge_nerve_mk₁ _ h
  have hone : Subsingleton (freshMaps.obj ⟨FinPointed.of 2, ![true, true]⟩) :=
    subsingleton_freshMaps fun i j => by fin_cases i <;> fin_cases j <;> rfl
  have hle : (![false, true] : Fin 2 → Bool) ≤ ![true, true] := fun i => by
    fin_cases i <;> simp
  have : IsIso (freshFunctor.map (idHom hle)) := hiso
  have hmap : IsIso (freshMaps.map (idHom hle)) :=
    inferInstanceAs (IsIso ((inducedFunctor _).map (freshFunctor.map (idHom hle))))
  have hinj := ((isIso_iff_bijective _).1 hmap).1
  exact Option.some_ne_none _ (hinj (a₁ := (some ⟨𝟙 mixedPair, not_throughConstant_id⟩ :
      Option {f : mixedPair ⟶ mixedPair // ¬ ThroughConstant f}))
    (a₂ := (none : Option {f : mixedPair ⟶ mixedPair // ¬ ThroughConstant f}))
    (@Subsingleton.elim _ hone _ _))

end FoundationalLemmas.MaxOrder
