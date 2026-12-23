/-
Maps of a collapsed space to a space with a contractible part.
-/
import Canon.Lemmas.KTheory.Collapse
import Canon.Lemmas.Topology.Cofibred

/-!
# Families over a collapsed space

Let `Q` be a property of the points of a space `Z` such that maps of compact spaces to the part of
`Z` with this property are homotopic to a constant.  For a cofibred subspace `Y` of a compact space
`X` the maps from `X` to `Z` with values in that part on `Y` are then, up to homotopy, the maps from
`X/Y`.

## Main results

* `KTheory.exists_homotopicWith_collapse`: maps come from the collapsed space.
* `KTheory.homotopicWith_of_collapse`: homotopies come from the collapsed space.
-/

open Set Topology unitInterval
open ContinuousMap (const)

namespace KTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {Y : Set X} {Z : Type*}
  [TopologicalSpace Z] {P Q : Z → Prop}

/-- A homotopy that is constant on the subspace at each time descends to the collapsed space. -/
theorem homotopicWith_collapse [T2Space X] (hY : IsClosed Y) {f g : C(Collapse X Y, Z)}
    (F : C(I × X, Z)) (c : C(I, Z)) (hF : ∀ t, ∀ x ∈ Y, F (t, x) = c t)
    (hf : ∀ x, F (0, x) = f (collapseIncl Y x)) (hg : ∀ x, F (1, x) = g (collapseIncl Y x))
    (hf' : c 0 = f (collapsePoint Y)) (hg' : c 1 = g (collapsePoint Y)) (hP : ∀ z, P (F z))
    (hQ : ∀ t, Q (c t)) (hQP : ∀ z, Q z → P z) :
    f.HomotopicWith g fun k => (∀ z, P (k z)) ∧ Q (k (collapsePoint Y)) :=
  ⟨⟨⟨⟨fun z => collapseLift (fun x => F (z.1, x)) (c z.1) (hF z.1) z.2,
    (continuous_collapseLift_prod hY (f := fun z => F (z.2, z.1)) hF (by fun_prop)
      c.continuous).comp continuous_swap⟩, collapse_cases hf hf', collapse_cases hg hg'⟩,
    fun t => ⟨collapse_cases (fun x => hP (t, x)) (hQP _ (hQ t)), hQ t⟩⟩⟩

variable (hY : Cofibred Y) (hQP : ∀ z, Q z → P z) {b : Z} (hb : Q b)
  (hQ : ∀ {W : Type} [TopologicalSpace W] [CompactSpace W] (f : C(W, Z)), (∀ w, Q (f w)) →
    f.HomotopicWith (const W b) fun k => ∀ w, Q (k w))

include hY hQP hb hQ

/-- **Maps come from the collapsed space.** -/
theorem exists_homotopicWith_collapse {T : C(X, Z)} (hT : ∀ x, P (T x) ∧ (x ∈ Y → Q (T x))) :
    ∃ T' : C(Collapse X Y, Z), (∀ z, P (T' z)) ∧ Q (T' (collapsePoint Y)) ∧
      T.HomotopicWith (T'.comp (collapseIncl Y)) fun f => ∀ x, P (f x) ∧ (x ∈ Y → Q (f x)) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isClosed.isCompact
  obtain ⟨K⟩ := hQ (T.restrict Y) fun y => (hT y).2 y.2
  obtain ⟨G, hG0, hG1, hG⟩ := hY.exists_extension T ⟨fun p => K (p.2, p.1), by fun_prop⟩
    K.apply_zero
  have hP (p) : P (G p) := (hG p).elim (fun ⟨z, h⟩ => h ▸ (hT z).1) fun ⟨a, t, h⟩ =>
    h ▸ hQP _ (K.prop t a)
  refine ⟨⟨collapseLift (fun z => G (z, 1)) b fun z hz => (hG1 ⟨z, hz⟩ 1).trans (K.apply_one _),
    continuous_collapseLift _ _ (by fun_prop)⟩, collapse_cases (fun _ => hP _) (hQP _ hb), hb,
    ⟨⟨⟨G.comp .prodSwap, hG0, fun _ => rfl⟩, fun t z => ⟨hP _, fun hz => ?_⟩⟩⟩⟩
  exact (hG1 ⟨z, hz⟩ t).symm ▸ K.prop t ⟨z, hz⟩

/-- **Homotopies come from the collapsed space.** -/
theorem homotopicWith_of_collapse [T2Space X] {T T' : C(Collapse X Y, Z)}
    (hT : Q (T (collapsePoint Y))) (hT' : Q (T' (collapsePoint Y)))
    (h : (T.comp (collapseIncl Y)).HomotopicWith (T'.comp (collapseIncl Y)) fun f =>
      ∀ x, P (f x) ∧ (x ∈ Y → Q (f x))) :
    T.HomotopicWith T' fun f => (∀ z, P (f z)) ∧ Q (f (collapsePoint Y)) := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isClosed.isCompact
  obtain ⟨H⟩ := h
  -- the homotopy on the subspace, whose ends are constant
  let A₀ : Set (I × Y) := {w | w.1 = 0}
  let A₁ : Set (Collapse (I × Y) A₀) := collapseIncl A₀ '' {w | w.1 = 1}
  let f₁ : C(Collapse (I × Y) A₀, Z) :=
    ⟨collapseLift (fun w => H (w.1, w.2)) (T (collapsePoint Y)) (by
      rintro ⟨_, z⟩ rfl
      exact (H.apply_zero z).trans (congrArg T (collapseIncl_of_mem z.2))),
      continuous_collapseLift _ _ (by fun_prop)⟩
  let f₂ : C(Collapse _ A₁, Z) := ⟨collapseLift f₁ (T' (collapsePoint Y)) (by
      rintro _ ⟨⟨_, z⟩, rfl, rfl⟩
      exact (H.apply_one z).trans (congrArg T' (collapseIncl_of_mem z.2))),
      continuous_collapseLift _ _ f₁.continuous⟩
  obtain ⟨K⟩ := hQ f₂ (collapse_cases (collapse_cases (fun w => (H.prop w.1 w.2).2 w.2.2) hT) hT')
  have hIY := (cofibred_empty (X := I)).prod hY
  rw [empty_prod, union_empty, univ_prod] at hIY
  obtain ⟨G, hG0, hG1, hG⟩ := hIY.exists_extension ⟨fun w => H w, by fun_prop⟩
    ⟨fun p => K (p.2, collapseIncl A₁ (collapseIncl A₀ (p.1.1.1, ⟨p.1.1.2, p.1.2⟩))), by fun_prop⟩
    fun a => K.apply_zero _
  have hP (p) : P (G p) := (hG p).elim (fun ⟨z, h⟩ => h ▸ (H.prop _ _).1) fun ⟨a, t, h⟩ =>
    h ▸ hQP _ (K.prop t _)
  have hG1' (s t : I) (x) (hx : x ∈ Y) :
      G ((t, x), s) = K (s, collapseIncl A₁ (collapseIncl A₀ (t, ⟨x, hx⟩))) := hG1 ⟨(t, x), hx⟩ s
  have hb' (t : I) (x) (hx : x ∈ Y) : G ((t, x), 1) = b := (hG1' 1 t x hx).trans (K.apply_one _)
  let m (t : I) : C(Collapse X Y, Z) := ⟨collapseLift (fun x => G ((t, x), 1)) b (hb' t),
    continuous_collapseLift _ _ (by fun_prop)⟩
  have h0 : T.HomotopicWith (m 0) fun f => (∀ z, P (f z)) ∧ Q (f (collapsePoint Y)) :=
    homotopicWith_collapse hY.isClosed ⟨fun p => G ((0, p.2), p.1), by fun_prop⟩
      ⟨fun s => K (s, collapseIncl A₁ (collapsePoint A₀)), by fun_prop⟩
      (fun s x hx => (hG1' s 0 x hx).trans
        (congrArg (fun y => K (s, collapseIncl A₁ y)) (collapseIncl_of_mem rfl)))
      (fun x => (hG0 _).trans (H.apply_zero x)) (fun _ => rfl) (K.apply_zero _) (K.apply_one _)
      (fun _ => hP _) (fun s => K.prop s _) hQP
  have h1 : T'.HomotopicWith (m 1) fun f => (∀ z, P (f z)) ∧ Q (f (collapsePoint Y)) :=
    homotopicWith_collapse hY.isClosed ⟨fun p => G ((1, p.2), p.1), by fun_prop⟩
      ⟨fun s => K (s, collapsePoint A₁), by fun_prop⟩
      (fun s x hx => (hG1' s 1 x hx).trans
        (congrArg (fun y => K (s, y)) (collapseIncl_of_mem (mem_image_of_mem _ rfl))))
      (fun x => (hG0 _).trans (H.apply_one x)) (fun _ => rfl) (K.apply_zero _) (K.apply_one _)
      (fun _ => hP _) (fun s => K.prop s _) hQP
  exact h0.trans ((homotopicWith_collapse hY.isClosed ⟨fun p => G (p, 1), by fun_prop⟩
    (const _ b) (fun t x hx => hb' t x hx) (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => hP _)
      (fun _ => hb) hQP).trans h1.symm)

end KTheory
