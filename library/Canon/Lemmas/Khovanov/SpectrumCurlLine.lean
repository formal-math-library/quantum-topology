/-
One-dimensional spatial refinements of the Khovanov functors of two circles with a curl.
-/
import Canon.Khovanov.LadybugLeft
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Burnside.CubeSameOrder
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Diagram.OverlapCurlCode
import Canon.Lemmas.Khovanov.BurnsideExistsLeft

/-!
# One dimension tells the two pairs apart

Take two overlapping round circles with a curl on one of them and the quantum grading `2`. A
one-dimensional spatial refinement orders the fibres of the correspondences compatibly with the
composition. For a functor made with the left pair such orders exist; for a functor made with
the right pair the two faces next to the ladybug face force an order that the ladybug face
forbids.

## Main results

* `KhovanovB.CurlLine.nonempty_spatialRefinement`: the left pair has a refinement of dimension
  `1` in the quantum grading `2`.
* `KhovanovB.CurlLine.isEmpty_spatialRefinement`: the right pair has none.
-/

namespace KhovanovB

namespace CurlLine

open CategoryTheory Diagram BoxMap BoxMap.Config Burnside

/-- Two overlapping round circles with a curl on one of them. -/
abbrev diagram : PD :=
  { numCrossings := 3
    edge := Example.overlapCurlEdge
    edge_edge := Example.overlapCurlEdge_edge
    edge_ne := Example.overlapCurlEdge_ne
    isOver := PD.overOfOdd fun c => decide (c = 1)
    isOver_rot := PD.overOfOdd_rot _
    loops := 0 }

/-- The orientation for which the crossing `0` alone is negative. -/
abbrev orientation : diagram.Orientation :=
  ⟨fun d => decide (d.2 = (![1, 3, 0] : Fin 3 → ZMod 4) d.1 ∨
      d.2 = (![1, 3, 0] : Fin 3 → ZMod 4) d.1 + 1), by decide, by decide, fun i => i.elim0⟩

/-- The generators over a state in the quantum grading `2`. -/
abbrev Gen (s : diagram.State) : Type :=
  {l : diagram.Circle s → Bool //
    (EnhancedState.mk s l).qDegree +
        (Finset.univ.filter fun c => diagram.sign orientation c = 1).card -
      2 * (Finset.univ.filter fun c => diagram.sign orientation c = -1).card ∈ ({2} : Set ℤ)}

theorem qDegree_eq_two {s : diagram.State} (l : Gen s) :
    (EnhancedState.mk s l.1).qDegree = 2 := by
  have h := l.2
  have hp : (Finset.univ.filter fun c => diagram.sign orientation c = 1).card = 2 := by decide
  have hn : (Finset.univ.filter fun c => diagram.sign orientation c = -1).card = 1 := by decide
  generalize (EnhancedState.mk s l.1).qDegree = q at h ⊢
  rw [Set.mem_singleton_iff, hp, hn] at h
  push_cast at h
  omega

/-- The bit that orders the elements of an edge by their targets: whether the circle through a
dart of the crossing `0` is labelled `x`, or is not, for the edges of the curl. -/
def key (u v : diagram.State) (l : diagram.Circle v → Bool) : Bool :=
  if u 2 = v 2 then l (diagram.dartCircle v (0, 0)) else !l (diagram.dartCircle v (0, 0))

/-- The elements of an edge over one generator are told apart by `key`. -/
theorem eq_of_key_eq :
    ∀ (s : diagram.State) (c : diagram.Crossing), s c = false →
      ∀ x : diagram.Circle (Function.update s c true) → Bool,
        (EnhancedState.mk (Function.update s c true) x).qDegree = 2 →
        ∀ m : diagram.Circle s → Bool,
          incidence diagram ⟨s, m⟩ ⟨Function.update s c true, x⟩ ≠ 0 →
          ∀ m' : diagram.Circle s → Bool,
            incidence diagram ⟨s, m'⟩ ⟨Function.update s c true, x⟩ ≠ 0 →
            key (Function.update s c true) s m = key (Function.update s c true) s m' → m = m' := by
  decide +kernel

set_option synthInstance.maxSize 512 in
/-- Around every square the two lexicographic orders of the left pair agree. -/
theorem lex_key_iff :
    ∀ (s : diagram.State) (a b : diagram.Crossing), a ≠ b → s a = false → s b = false →
      ∀ x : diagram.Circle (Function.update (Function.update s a true) b true) → Bool,
        (EnhancedState.mk _ x).qDegree = 2 →
        ∀ m : diagram.Circle (Function.update s a true) → Bool,
          incidence diagram ⟨_, m⟩ ⟨_, x⟩ ≠ 0 →
        ∀ z : diagram.Circle s → Bool,
          incidence diagram ⟨s, z⟩ ⟨Function.update s a true, m⟩ ≠ 0 →
        ∀ n : diagram.Circle (Function.update s b true) → Bool,
          incidence diagram ⟨_, n⟩ ⟨_, x⟩ ≠ 0 →
          incidence diagram ⟨s, z⟩ ⟨Function.update s b true, n⟩ ≠ 0 →
          (IsLadybug diagram s a b →
            ∀ Z₁ Z₂, LadybugMatchedLeft diagram s a b Z₁ Z₂ → m Z₁ = n Z₂) →
        ∀ m' : diagram.Circle (Function.update s a true) → Bool,
          incidence diagram ⟨_, m'⟩ ⟨_, x⟩ ≠ 0 →
        ∀ z' : diagram.Circle s → Bool,
          incidence diagram ⟨s, z'⟩ ⟨Function.update s a true, m'⟩ ≠ 0 →
        ∀ n' : diagram.Circle (Function.update s b true) → Bool,
          incidence diagram ⟨_, n'⟩ ⟨_, x⟩ ≠ 0 →
          incidence diagram ⟨s, z'⟩ ⟨Function.update s b true, n'⟩ ≠ 0 →
          (IsLadybug diagram s a b →
            ∀ Z₁ Z₂, LadybugMatchedLeft diagram s a b Z₁ Z₂ → m' Z₁ = n' Z₂) →
          (((key (Function.update (Function.update s a true) b true)
                  (Function.update s a true) m = false ∧
                key (Function.update (Function.update s a true) b true)
                  (Function.update s a true) m' = true) ∨
              (m = m' ∧ key (Function.update s a true) s z = false ∧
                key (Function.update s a true) s z' = true)) ↔
            ((key (Function.update (Function.update s a true) b true)
                  (Function.update s b true) n = false ∧
                key (Function.update (Function.update s a true) b true)
                  (Function.update s b true) n' = true) ∨
              (n = n' ∧ key (Function.update s b true) s z = false ∧
                key (Function.update s b true) s z' = true))) := by
  decide +kernel

/-- The four edges of a square, as changes at two crossings. -/
theorem square_eq :
    ∀ (w : diagram.State) (a b a' b' : diagram.Crossing), w a = false → w b = false →
      Function.update w a true b' = false → Function.update w b true a' = false →
      Function.update (Function.update w a true) b' true =
        Function.update (Function.update w b true) a' true →
      Function.update w a true ≠ Function.update w b true → b' = b ∧ a' = a := by
  decide +kernel

section

variable {A X : Type*} {s : A → X}

/-- The boxes of two labels over one interval: the left or the right quarter. -/
noncomputable def rankBox (r : A → Bool) (hr : ∀ a b, s a = s b → r a = r b → a = b) :
    Config 1 s :=
  ofCoord s (fun a _ => bif r a then 3 / 4 else 0) (fun a _ => bif r a then 1 else 1 / 4)
    (fun a _ => by cases r a <;> norm_num) (fun a _ => by cases r a <;> norm_num)
    (fun a _ => by cases r a <;> norm_num)
    fun a b hab hs => ⟨0, by
      have hne : r a ≠ r b := fun h => hab (hr a b hs h)
      revert hne
      cases r a <;> cases r b <;> norm_num⟩

theorem before_rankBox_iff (r : A → Bool) (hr : ∀ a b, s a = s b → r a = r b → a = b) (a b : A) :
    (rankBox r hr).Before a b ↔ r a = false ∧ r b = true := by
  simp only [Config.Before, rankBox, ofCoord]
  cases r a <;> cases r b <;> norm_num

end

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube diagram.numCrossings))
    Burnside.FiniteSet.{0}}

/-- **The left pair has a one-dimensional refinement.** -/
theorem nonempty_spatialRefinement (hF : IsBurnsideFunctorLeft diagram orientation {2} F) :
    Nonempty (SpatialRefinement F 1) := by
  obtain ⟨e, he, hf⟩ := hF
  have hr : ∀ ⦃u v : Cube diagram.numCrossings⦄ (f : u ⟶ v), Cube.IsEdge u v →
      ∀ a b : (F.map f.toLoc).carrier, (F.map f.toLoc).source a = (F.map f.toLoc).source b →
        key u.vertex v.vertex (e _ ((F.map f.toLoc).target a)).1 =
          key u.vertex v.vertex (e _ ((F.map f.toLoc).target b)).1 → a = b := by
    rintro u ⟨v⟩ f ⟨c, hc, rfl⟩ a b hs hk
    have ia := incidence_ne_zero_of_edges he hc rfl f.toLoc a
    have ib := incidence_ne_zero_of_edges he hc rfl f.toLoc b
    rw [← hs] at ib
    exact eq_of_edges he hc rfl f.toLoc hs ((e _).injective
      (Subtype.ext (eq_of_key_eq v c hc _ (qDegree_eq_two _) _ ia _ ib hk)))
  refine Cube.nonempty_spatialRefinement_one_of_edges
    (e₁ := fun u v f hf => rankBox _ (hr f hf)) ?_
  rintro u m m' ⟨w⟩ f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂ hne d rfl hg
  obtain ⟨a, ha, rfl⟩ := id hf₂
  obtain ⟨b, hb, rfl⟩ := id hg₂
  obtain ⟨b', hb', rfl⟩ := id hf₁
  obtain ⟨a', ha', hu⟩ := id hg₁
  obtain ⟨rfl, rfl⟩ := square_eq w a b a' b' ha hb hb' ha' (congrArg Cube.vertex hu)
    fun h => hne (congrArg Cube.mk h)
  have hab : a' ≠ b' := fun h => hne (by subst h; rfl)
  refine SameOrder.of_imp fun α β hs hlt => ?_
  obtain ⟨p, hp⟩ := (compHom F f₁ f₂ _ rfl).toEquiv.surjective α
  obtain ⟨q, hq⟩ := (compHom F f₁ f₂ _ rfl).toEquiv.surjective β
  obtain ⟨p', hp'⟩ := (compHom F g₁ g₂ _ hg).toEquiv.surjective α
  obtain ⟨q', hq'⟩ := (compHom F g₁ g₂ _ hg).toEquiv.surjective β
  have hsp : (F.map f₁.toLoc).source p.1.2 = (F.map f₁.toLoc).source q.1.2 := by
    rw [← source_compHom F f₁ f₂ _ rfl p, ← source_compHom F f₁ f₂ _ rfl q, hp, hq]
    exact hs
  have hsp' : (F.map g₁.toLoc).source p'.1.2 = (F.map g₁.toLoc).source q'.1.2 := by
    rw [← source_compHom F g₁ g₂ _ hg p', ← source_compHom F g₁ g₂ _ hg q', hp', hq']
    exact hs
  have k : ∀ (p : (F.map f₁.toLoc ≫ F.map f₂.toLoc).carrier)
      (p' : (F.map g₁.toLoc ≫ F.map g₂.toLoc).carrier),
      (compHom F f₁ f₂ _ rfl).toEquiv p = (compHom F g₁ g₂ _ hg).toEquiv p' →
      (F.map f₁.toLoc).source p.1.2 = (F.map g₁.toLoc).source p'.1.2 ∧
        (F.map f₂.toLoc).target p.1.1 = (F.map g₂.toLoc).target p'.1.1 ∧
        (IsLadybug diagram w a' b' → ∀ Z₁ Z₂, LadybugMatchedLeft diagram w a' b' Z₁ Z₂ →
          (e _ ((F.map f₁.toLoc).target p.1.2)).1 Z₁ =
            (e _ ((F.map g₁.toLoc).target p'.1.2)).1 Z₂) := fun p p' h =>
    (mapComp_eq_iff_of_clauses_left diagram.isPlanar he hf hab ha hb f₁.toLoc f₂.toLoc g₁.toLoc
      g₂.toLoc p p').1 h
  obtain ⟨s₁, t₁, l₁⟩ := k p p' (hp.trans hp'.symm)
  obtain ⟨s₂, t₂, l₂⟩ := k q q' (hq.trans hq'.symm)
  have i₁ := incidence_ne_zero_of_edges he hb' rfl f₁.toLoc p.1.2
  have i₂ := incidence_ne_zero_of_edges he ha rfl f₂.toLoc p.1.1
  have i₃ := incidence_ne_zero_of_edges he ha' (congrArg Cube.vertex hu) g₁.toLoc p'.1.2
  have i₄ := incidence_ne_zero_of_edges he hb rfl g₂.toLoc p'.1.1
  have j₁ := incidence_ne_zero_of_edges he hb' rfl f₁.toLoc q.1.2
  have j₂ := incidence_ne_zero_of_edges he ha rfl f₂.toLoc q.1.1
  have j₃ := incidence_ne_zero_of_edges he ha' (congrArg Cube.vertex hu) g₁.toLoc q'.1.2
  have j₄ := incidence_ne_zero_of_edges he hb rfl g₂.toLoc q'.1.1
  rw [← p.2] at i₂
  rw [← q.2] at j₂
  rw [← p'.2, ← t₁] at i₄
  rw [← q'.2, ← t₂] at j₄
  rw [← s₁] at i₃
  rw [← hsp] at j₁
  rw [← s₂, ← hsp] at j₃
  have key := lex_key_iff w a' b' hab ha hb _ (qDegree_eq_two _) _ i₁ _ i₂ _ i₃ i₄ l₁
    _ j₁ _ j₂ _ j₃ j₄ l₂
  have first : (F.map f₁.toLoc).target p.1.2 = (F.map f₁.toLoc).target q.1.2 ↔
      p.1.2 = q.1.2 := ⟨eq_of_edges he hb' rfl f₁.toLoc hsp, congrArg _⟩
  have first' : (F.map g₁.toLoc).target p'.1.2 = (F.map g₁.toLoc).target q'.1.2 ↔
      p'.1.2 = q'.1.2 := ⟨eq_of_edges he ha' (congrArg Cube.vertex hu) g₁.toLoc hsp', congrArg _⟩
  rw [← hp, ← hq] at hlt
  rw [← hp', ← hq']
  simp only [Config.Before, relabel_lower, relabel_upper] at hlt ⊢
  have A := before_boxComp_iff (rankBox _ (hr f₂ hf₂)) (rankBox _ (hr f₁ hf₁)) (p := p) (q := q) hsp
  have B := before_boxComp_iff (rankBox _ (hr g₂ hg₂)) (rankBox _ (hr g₁ hg₁)) (p := p') (q := q')
    hsp'
  rw [before_rankBox_iff, before_rankBox_iff, ← first, ← (e _).apply_eq_iff_eq,
    Subtype.ext_iff] at A
  rw [before_rankBox_iff, before_rankBox_iff, ← first', ← (e _).apply_eq_iff_eq,
    Subtype.ext_iff, ← t₁, ← t₂] at B
  exact B.2 (key.1 (A.1 hlt))

/-- An element of an edge with given generators at its ends. -/
theorem exists_elem {e : ∀ s : diagram.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ Gen s}
    (he : ∀ (s : diagram.State) (c : diagram.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube diagram.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence diagram ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    {u v : diagram.State} {c : diagram.Crossing} (hc : v c = false)
    (hu : u = Function.update v c true)
    (f : (⟨u⟩ : Cube diagram.numCrossings) ⟶ ⟨v⟩) (x : Gen u) (y : Gen v)
    (h : incidence diagram ⟨v, y.1⟩ ⟨u, x.1⟩ ≠ 0) :
    ∃ t : (F.map f.toLoc).carrier, e u ((F.map f.toLoc).source t) = x ∧
      e v ((F.map f.toLoc).target t) = y := by
  have k := card_fibre_of_edges he hc hu f.toLoc ((e u).symm x) ((e v).symm y)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, if_neg h] at k
  obtain ⟨⟨t, hs, ht⟩⟩ := (Nat.card_pos_iff.1 (k ▸ Nat.one_pos)).1
  exact ⟨t, by rw [hs, Equiv.apply_symm_apply], by rw [ht, Equiv.apply_symm_apply]⟩

/-- Two pairs through one square that are sent to the same two elements have the same order. -/
theorem before_boxComp_iff_of_eq (R : SpatialRefinement F 1) {u m m' w : Cube diagram.numCrossings}
    (f₁ : u ⟶ m) (f₂ : m ⟶ w) (g₁ : u ⟶ m') (g₂ : m' ⟶ w) (hc : g₁ ≫ g₂ = f₁ ≫ f₂)
    {p q : (F.map f₁.toLoc ≫ F.map f₂.toLoc).carrier}
    {p' q' : (F.map g₁.toLoc ≫ F.map g₂.toLoc).carrier}
    (hp : (compHom F f₁ f₂ _ rfl).toEquiv p = (compHom F g₁ g₂ _ hc).toEquiv p')
    (hq : (compHom F f₁ f₂ _ rfl).toEquiv q = (compHom F g₁ g₂ _ hc).toEquiv q')
    (hs : (F.map f₁.toLoc).source p.1.2 = (F.map f₁.toLoc).source q.1.2) :
    ((R.single f₁).Before p.1.2 q.1.2 ∨
        (p.1.2 = q.1.2 ∧ (R.single f₂).Before p.1.1 q.1.1)) ↔
      ((R.single g₁).Before p'.1.2 q'.1.2 ∨
        (p'.1.2 = q'.1.2 ∧ (R.single g₂).Before p'.1.1 q'.1.1)) := by
  have hs' : (F.map (f₁ ≫ f₂).toLoc).source ((compHom F f₁ f₂ _ rfl).toEquiv p) =
      (F.map (f₁ ≫ f₂).toLoc).source ((compHom F f₁ f₂ _ rfl).toEquiv q) := by
    rw [source_compHom, source_compHom, hs]
  have hs'' : (F.map g₁.toLoc).source p'.1.2 = (F.map g₁.toLoc).source q'.1.2 := by
    rw [← source_compHom F g₁ g₂ _ hc p', ← source_compHom F g₁ g₂ _ hc q', ← hp, ← hq, hs']
  have h₁ := R.sameOrder_boxes f₁ f₂ _ rfl _ _ hs'
  have h₂ := R.sameOrder_boxes g₁ g₂ _ hc _ _ hs'
  have key := h₁.trans h₂.symm
  rw [Config.Before, Config.Before, relabel_lower, relabel_upper, hp, hq, relabel_lower,
    relabel_upper] at key
  rw [← before_boxComp_iff _ _ (p := p) (q := q) hs,
    ← before_boxComp_iff _ _ (p := p') (q := q') hs'']
  exact key

/-- A square of edges with given vertices: which pairs the composition identifies. -/
theorem compHom_eq_iff {e : ∀ s : diagram.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ Gen s}
    (he : ∀ (s : diagram.State) (c : diagram.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Cube diagram.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if incidence diagram ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
          else 1)
    (hf : ∀ (s : diagram.State) (a b : diagram.Crossing), IsLadybug diagram s a b →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Cube diagram.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Cube diagram.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Cube diagram.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Cube diagram.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q →
        ∀ Z₁ Z₂, LadybugMatched diagram s a b Z₁ Z₂ →
          (e _ ((F.map f₁).target p.1.2)).1 Z₁ = (e _ ((F.map g₁).target q.1.2)).1 Z₂)
    {u m m' w : diagram.State} {a b : diagram.Crossing} (hab : a ≠ b) (ha : w a = false)
    (hb : w b = false) (hm : m = Function.update w a true) (hm' : m' = Function.update w b true)
    (hu : u = Function.update m b true)
    (f₁ : (⟨u⟩ : Cube diagram.numCrossings) ⟶ ⟨m⟩) (f₂ : (⟨m⟩ : Cube diagram.numCrossings) ⟶ ⟨w⟩)
    (g₁ : (⟨u⟩ : Cube diagram.numCrossings) ⟶ ⟨m'⟩)
    (g₂ : (⟨m'⟩ : Cube diagram.numCrossings) ⟶ ⟨w⟩) (hc : g₁ ≫ g₂ = f₁ ≫ f₂)
    {p : (F.map f₁.toLoc ≫ F.map f₂.toLoc).carrier}
    {q : (F.map g₁.toLoc ≫ F.map g₂.toLoc).carrier}
    (hs : e u ((F.map f₁.toLoc).source p.1.2) = e u ((F.map g₁.toLoc).source q.1.2))
    (ht : e w ((F.map f₂.toLoc).target p.1.1) = e w ((F.map g₂.toLoc).target q.1.1))
    (hl : IsLadybug diagram w a b → ∀ Z₁ Z₂, LadybugMatched diagram w a b Z₁ Z₂ →
      (e (Function.update w a true) (hm ▸ (F.map f₁.toLoc).target p.1.2)).1 Z₁ =
        (e (Function.update w b true) (hm' ▸ (F.map g₁.toLoc).target q.1.2)).1 Z₂) :
    (compHom F f₁ f₂ _ rfl).toEquiv p = (compHom F g₁ g₂ _ hc).toEquiv q := by
  subst hm hm' hu
  exact (mapComp_eq_iff_of_clauses diagram.isPlanar he hf hab ha hb f₁.toLoc f₂.toLoc g₁.toLoc
    g₂.toLoc p q).2 ⟨(e _).injective hs, (e _).injective ht, hl⟩

/-- A generator whose label is `x` exactly on the circle through the dart `d`. -/
def genAt (s : diagram.State) (d : diagram.Crossing × ZMod 4)
    (h : (EnhancedState.mk s fun Z => decide (Z = diagram.dartCircle s d)).qDegree = 2) : Gen s :=
  ⟨fun Z => decide (Z = diagram.dartCircle s d), by
    have hp : (Finset.univ.filter fun c => diagram.sign orientation c = 1).card = 2 := by decide
    have hn : (Finset.univ.filter fun c => diagram.sign orientation c = -1).card = 1 := by decide
    rw [Set.mem_singleton_iff, hp, hn, h]
    rfl⟩

/-- The morphism of the cube between two vertices. -/
def homOfLe (u v : diagram.State) (h : ∀ i, v i ≤ u i) :
    (⟨u⟩ : Cube diagram.numCrossings) ⟶ ⟨v⟩ :=
  ⟨⟨h⟩⟩

/-- **The right pair has no one-dimensional refinement.** -/
theorem isEmpty_spatialRefinement (hF : IsBurnsideFunctor diagram orientation {2} F) :
    IsEmpty (SpatialRefinement F 1) := by
  refine ⟨fun R => ?_⟩
  obtain ⟨e, he, hf⟩ := hF
  let s₀ : diagram.State := fun _ => false
  let sA : diagram.State := Function.update s₀ 0 true
  let sB : diagram.State := Function.update s₀ 1 true
  let sAB : diagram.State := Function.update sA 1 true
  let sBC : diagram.State := Function.update sB 2 true
  let sAC : diagram.State := Function.update sA 2 true
  let top : diagram.State := Function.update sAB 2 true
  let hTD := homOfLe top sAB (by decide)
  let hTB := homOfLe top sBC (by decide)
  let hTA := homOfLe top sAC (by decide)
  let hDB := homOfLe sAB sB (by decide)
  let hDA := homOfLe sAB sA (by decide)
  let hBB := homOfLe sBC sB (by decide)
  let hAA := homOfLe sAC sA (by decide)
  let hB0 := homOfLe sB s₀ (by decide)
  let hA0 := homOfLe sA s₀ (by decide)
  let T := genAt top (0, 0) (by decide +kernel)
  let y := genAt sAB (0, 0) (by decide +kernel)
  let y' := genAt sAB (2, 1) (by decide +kernel)
  let b₁ := genAt sB (0, 1) (by decide +kernel)
  let b₀ := genAt sB (0, 0) (by decide +kernel)
  let b₂ := genAt sB (2, 1) (by decide +kernel)
  let a₁ := genAt sA (0, 2) (by decide +kernel)
  let a₀ := genAt sA (0, 0) (by decide +kernel)
  let a₂ := genAt sA (2, 1) (by decide +kernel)
  let c₁ := genAt sBC (0, 1) (by decide +kernel)
  let c₀ := genAt sBC (0, 0) (by decide +kernel)
  let d₁ := genAt sAC (0, 2) (by decide +kernel)
  let d₀ := genAt sAC (0, 0) (by decide +kernel)
  let z : Gen s₀ := ⟨fun _ => false, by decide +kernel⟩
  obtain ⟨ty, ty₁, ty₂⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hTD T y (by decide +kernel)
  obtain ⟨ty', ty'₁, ty'₂⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hTD T y' (by decide +kernel)
  obtain ⟨yb₁, yb₁s, yb₁t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hDB y b₁ (by decide +kernel)
  obtain ⟨yb₀, yb₀s, yb₀t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hDB y b₀ (by decide +kernel)
  obtain ⟨yb₂, yb₂s, yb₂t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hDB y' b₂ (by decide +kernel)
  obtain ⟨ya₁, ya₁s, ya₁t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hDA y a₁ (by decide +kernel)
  obtain ⟨ya₀, ya₀s, ya₀t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hDA y a₀ (by decide +kernel)
  obtain ⟨ya₂, ya₂s, ya₂t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hDA y' a₂ (by decide +kernel)
  obtain ⟨tc₁, tc₁s, tc₁t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hTB T c₁ (by decide +kernel)
  obtain ⟨tc₀, tc₀s, tc₀t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hTB T c₀ (by decide +kernel)
  obtain ⟨td₁, td₁s, td₁t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hTA T d₁ (by decide +kernel)
  obtain ⟨td₀, td₀s, td₀t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hTA T d₀ (by decide +kernel)
  obtain ⟨cb₁, cb₁s, cb₁t⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hBB c₁ b₁ (by decide +kernel)
  obtain ⟨cb₀, cb₀s, cb₀t⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hBB c₀ b₀ (by decide +kernel)
  obtain ⟨cb₂, cb₂s, cb₂t⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hBB c₀ b₂ (by decide +kernel)
  obtain ⟨da₁, da₁s, da₁t⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hAA d₁ a₁ (by decide +kernel)
  obtain ⟨da₀, da₀s, da₀t⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hAA d₀ a₀ (by decide +kernel)
  obtain ⟨da₂, da₂s, da₂t⟩ :=
    exists_elem he (c := 2) (by decide) (by decide) hAA d₀ a₂ (by decide +kernel)
  obtain ⟨bz₁, bz₁s, bz₁t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hB0 b₁ z (by decide +kernel)
  obtain ⟨bz₀, bz₀s, bz₀t⟩ :=
    exists_elem he (c := 1) (by decide) (by decide) hB0 b₀ z (by decide +kernel)
  obtain ⟨az₁, az₁s, az₁t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hA0 a₁ z (by decide +kernel)
  obtain ⟨az₀, az₀s, az₀t⟩ :=
    exists_elem he (c := 0) (by decide) (by decide) hA0 a₀ z (by decide +kernel)
  -- composable pairs
  let mk : ∀ {u m w : diagram.State} {f : (⟨u⟩ : Cube diagram.numCrossings) ⟶ ⟨m⟩}
      {g : (⟨m⟩ : Cube diagram.numCrossings) ⟶ ⟨w⟩} {v : Gen m} (x : (F.map f.toLoc).carrier)
      (x' : (F.map g.toLoc).carrier), e m ((F.map f.toLoc).target x) = v →
      e m ((F.map g.toLoc).source x') = v → (F.map f.toLoc ≫ F.map g.toLoc).carrier :=
    fun x x' h h' => Correspondence.compMk x' x ((e _).injective (h.trans h'.symm))
  -- the face above `010`
  have hcB : hTB ≫ hBB = hTD ≫ hDB := Subsingleton.elim _ _
  have nlB : ¬ IsLadybug diagram sB 0 2 := by decide +kernel
  have P₁ := compHom_eq_iff he hf (u := top) (m := sAB) (m' := sBC) (w := sB) (a := 0) (b := 2)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hTD hDB hTB hBB hcB
    (p := mk ty yb₁ ty₂ yb₁s) (q := mk tc₁ cb₁ tc₁t cb₁s) (ty₁.trans tc₁s.symm)
    (yb₁t.trans cb₁t.symm) fun h => absurd h nlB
  have Q₁ := compHom_eq_iff he hf (u := top) (m := sAB) (m' := sBC) (w := sB) (a := 0) (b := 2)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hTD hDB hTB hBB hcB
    (p := mk ty yb₀ ty₂ yb₀s) (q := mk tc₀ cb₀ tc₀t cb₀s) (ty₁.trans tc₀s.symm)
    (yb₀t.trans cb₀t.symm) fun h => absurd h nlB
  have U₁ := compHom_eq_iff he hf (u := top) (m := sAB) (m' := sBC) (w := sB) (a := 0) (b := 2)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hTD hDB hTB hBB hcB
    (p := mk ty' yb₂ ty'₂ yb₂s) (q := mk tc₀ cb₂ tc₀t cb₂s) (ty'₁.trans tc₀s.symm)
    (yb₂t.trans cb₂t.symm) fun h => absurd h nlB
  -- the face above `100`
  have hcA : hTA ≫ hAA = hTD ≫ hDA := Subsingleton.elim _ _
  have nlA : ¬ IsLadybug diagram sA 1 2 := by decide +kernel
  have P₂ := compHom_eq_iff he hf (u := top) (m := sAB) (m' := sAC) (w := sA) (a := 1) (b := 2)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hTD hDA hTA hAA hcA
    (p := mk ty ya₁ ty₂ ya₁s) (q := mk td₁ da₁ td₁t da₁s) (ty₁.trans td₁s.symm)
    (ya₁t.trans da₁t.symm) fun h => absurd h nlA
  have Q₂ := compHom_eq_iff he hf (u := top) (m := sAB) (m' := sAC) (w := sA) (a := 1) (b := 2)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hTD hDA hTA hAA hcA
    (p := mk ty ya₀ ty₂ ya₀s) (q := mk td₀ da₀ td₀t da₀s) (ty₁.trans td₀s.symm)
    (ya₀t.trans da₀t.symm) fun h => absurd h nlA
  have U₂ := compHom_eq_iff he hf (u := top) (m := sAB) (m' := sAC) (w := sA) (a := 1) (b := 2)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hTD hDA hTA hAA hcA
    (p := mk ty' ya₂ ty'₂ ya₂s) (q := mk td₀ da₂ td₀t da₂s) (ty'₁.trans td₀s.symm)
    (ya₂t.trans da₂t.symm) fun h => absurd h nlA
  -- the ladybug face
  have hc0 : hDB ≫ hB0 = hDA ≫ hA0 := Subsingleton.elim _ _
  have L₁ : ∀ Z₁ Z₂, LadybugMatched diagram s₀ 0 1 Z₁ Z₂ → a₁.1 Z₁ = b₀.1 Z₂ := by
    decide +kernel
  have L₀ : ∀ Z₁ Z₂, LadybugMatched diagram s₀ 0 1 Z₁ Z₂ → a₀.1 Z₁ = b₁.1 Z₂ := by
    decide +kernel
  have P₀ := compHom_eq_iff he hf (u := sAB) (m := sA) (m' := sB) (w := s₀) (a := 0) (b := 1)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hDA hA0 hDB hB0 hc0
    (p := mk ya₁ az₁ ya₁t az₁s) (q := mk yb₀ bz₀ yb₀t bz₀s) (ya₁s.trans yb₀s.symm)
    (az₁t.trans bz₀t.symm) (fun _ Z₁ Z₂ h => by
      simp only [mk, Correspondence.compMk]
      exact ((congrArg (fun g : Gen sA => g.1 Z₁) ya₁t).trans (L₁ Z₁ Z₂ h)).trans
        (congrArg (fun g : Gen sB => g.1 Z₂) yb₀t).symm)
  have Q₀ := compHom_eq_iff he hf (u := sAB) (m := sA) (m' := sB) (w := s₀) (a := 0) (b := 1)
    (by decide) rfl rfl (by decide) (by decide) (by decide) hDA hA0 hDB hB0 hc0
    (p := mk ya₀ az₀ ya₀t az₀s) (q := mk yb₁ bz₁ yb₁t bz₁s) (ya₀s.trans yb₁s.symm)
    (az₀t.trans bz₁t.symm) (fun _ Z₁ Z₂ h => by
      simp only [mk, Correspondence.compMk]
      exact ((congrArg (fun g : Gen sA => g.1 Z₁) ya₀t).trans (L₀ Z₁ Z₂ h)).trans
        (congrArg (fun g : Gen sB => g.1 Z₂) yb₁t).symm)
  -- different elements
  have ne : ∀ {v : diagram.State} {c d : Gen v} {t t' : (F.obj ⟨⟨v⟩⟩).carrier},
      e v t = c → e v t' = d → c.1 ≠ d.1 → t ≠ t' := fun h h' hne he' =>
    hne (congrArg Subtype.val (h.symm.trans ((congrArg (e _) he').trans h')))
  have sameS : ∀ {v : diagram.State} {c : Gen v} {t t' : (F.obj ⟨⟨v⟩⟩).carrier},
      e v t = c → e v t' = c → t = t' := fun h h' => (e _).injective (h.trans h'.symm)
  have nyy : ty ≠ ty' := fun h => ne ty₂ ty'₂ (by decide +kernel) (congrArg _ h)
  have ncc : tc₁ ≠ tc₀ := fun h => ne tc₁t tc₀t (by decide +kernel) (congrArg _ h)
  have ndd : td₁ ≠ td₀ := fun h => ne td₁t td₀t (by decide +kernel) (congrArg _ h)
  have naa : ya₁ ≠ ya₀ := fun h => ne ya₁t ya₀t (by decide +kernel) (congrArg _ h)
  have nbb : yb₁ ≠ yb₀ := fun h => ne yb₁t yb₀t (by decide +kernel) (congrArg _ h)
  have α : (R.single hDB).Before yb₁ yb₀ ↔ (R.single hTD).Before ty ty' := by
    have k := before_boxComp_iff_of_eq R hTD hDB hTB hBB hcB P₁ Q₁ rfl
    have k' := before_boxComp_iff_of_eq R hTD hDB hTB hBB hcB P₁ U₁ (sameS ty₁ ty'₁)
    simp only [mk, Correspondence.compMk, ncc, nyy, not_before_self, false_and, or_false,
      false_or, true_and] at k k'
    exact k.trans k'.symm
  have β : (R.single hDA).Before ya₁ ya₀ ↔ (R.single hTD).Before ty ty' := by
    have k := before_boxComp_iff_of_eq R hTD hDA hTA hAA hcA P₂ Q₂ rfl
    have k' := before_boxComp_iff_of_eq R hTD hDA hTA hAA hcA P₂ U₂ (sameS ty₁ ty'₁)
    simp only [mk, Correspondence.compMk, ndd, nyy, not_before_self, false_and, or_false,
      false_or, true_and] at k k'
    exact k.trans k'.symm
  have γ : (R.single hDA).Before ya₁ ya₀ ↔ (R.single hDB).Before yb₀ yb₁ := by
    have k := before_boxComp_iff_of_eq R hDA hA0 hDB hB0 hc0 P₀ Q₀ (sameS ya₁s ya₀s)
    simp only [mk, Correspondence.compMk, naa, nbb.symm, false_and, or_false] at k
    exact k
  rcases (R.single hDB).before_or_before nbb (sameS yb₁s yb₀s) with h | h
  · exact Config.Before.asymm h (γ.1 (β.2 (α.1 h)))
  · exact Config.Before.asymm h (α.2 (β.1 (γ.2 h)))

end CurlLine

end KhovanovB
