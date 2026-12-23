import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Edges of the simplicial set of maps out of an arbitrary simplicial set

For a simplicial set `K` and a quasicategory `D` a map `h : K ⊗ Δ[1] ⟶ D` is an edge of the
simplicial set of maps from `K` to `D`.  Its class in the homotopy category is studied here
without assuming that `K` is a quasicategory, as is needed for the shapes of diagrams.

## Main results

* `InfinityCat.MapEdge.cls`: the class of a homotopy in the homotopy category of the maps.
* `InfinityCat.MapEdge.cls_comp_cls_iff`: composites are witnessed by prisms.
* `InfinityCat.MapEdge.cls_square`: the two ways around a family of squares agree.
* `InfinityCat.MapEdge.isIso_cls`: a homotopy with invertible components has invertible class.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

namespace InfinityCat

namespace MapEdge

open TwoCells (funSimplex δ_funSimplex exists_funSimplex_eq funSimplex_injective)

variable {K D : SSet.{u}}

/-- The vertex of a map in the simplicial set of maps. -/
def mapVertex (f : K ⟶ D) : (sHom K D) _⦋0⦌ :=
  funSimplex (fst K Δ[0] ≫ f)

/-- A map is determined by its vertex in the simplicial set of maps. -/
theorem mapVertex_injective : Function.Injective (mapVertex : (K ⟶ D) → _) := fun f g h => by
  have e := congrArg (fun φ => lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ)
    (funSimplex_injective h)
  simpa using e

/-- The edge of the simplicial set of maps given by a homotopy. -/
def mapEdge {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    SSet.Edge (mapVertex f) (mapVertex g) :=
  SSet.Edge.mk (funSimplex h)
    ((δ_funSimplex 1 h).trans (congrArg funSimplex
      (show (K ◁ stdSimplex.δ 1) ≫ h = fst K Δ[0] ≫ f by
        rw [← h₀, ← Category.assoc]
        refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
        ext ⟨⟨d⟩⟩ p i
        exact congrArg (fun j => ((1 : Fin 2).succAbove j).val)
          (Subsingleton.elim (α := Fin 1) _ 0))))
    ((δ_funSimplex 0 h).trans (congrArg funSimplex
      (show (K ◁ stdSimplex.δ 0) ≫ h = fst K Δ[0] ≫ g by
        rw [← h₁, ← Category.assoc]
        refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
        ext ⟨⟨d⟩⟩ p i
        exact congrArg (fun j => ((0 : Fin 2).succAbove j).val)
          (Subsingleton.elim (α := Fin 1) _ 0))))

/-- The class of a homotopy in the homotopy category of the simplicial set of maps. -/
def cls {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K D)) (mapVertex f) ⟶
      Truncated.HomotopyCategory.mk (mapVertex g) :=
  Truncated.HomotopyCategory.homMk (mapEdge h h₀ h₁).toTruncated

/-- The simplicial set of maps into a quasicategory is a quasicategory. -/
instance quasicategory_sHom [Quasicategory D] : Quasicategory (sHom K D) :=
  inferInstanceAs (Quasicategory ((ihom K).obj D))

variable [Quasicategory D]

/-- Every morphism between vertices of maps is the class of a homotopy. -/
theorem exists_cls_eq {f g : K ⟶ D}
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom K D)) (mapVertex f) ⟶
      Truncated.HomotopyCategory.mk (mapVertex g)) :
    ∃ h h₀ h₁, cls (f := f) (g := g) h h₀ h₁ = m := by
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨h, hh⟩ := exists_funSimplex_eq e.edge
  have key : ∀ (i : Fin 2) (k : K ⟶ D), (sHom K D).δ i e.edge = mapVertex k →
      (K ◁ stdSimplex.δ i) ≫ h = fst K Δ[0] ≫ k := fun i k hk =>
    funSimplex_injective ((δ_funSimplex i h).symm.trans (by rw [hh]; exact hk))
  have h₀ : ι₀ ≫ h = f := by
    have e₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (K ◁ stdSimplex.δ (1 : Fin 2)) = ι₀ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨d⟩⟩ p i
      rfl
    rw [← e₀, Category.assoc, key 1 f e.src_eq, lift_fst_assoc, Category.id_comp]
  have h₁ : ι₁ ≫ h = g := by
    have e₁ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (K ◁ stdSimplex.δ (0 : Fin 2)) = ι₁ := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext ⟨⟨d⟩⟩ p i
      rfl
    rw [← e₁, Category.assoc, key 0 g e.tgt_eq, lift_fst_assoc, Category.id_comp]
  refine ⟨h, h₀, h₁, ?_⟩
  rw [← he]
  exact congrArg (fun d => Truncated.HomotopyCategory.homMk d)
    (Truncated.Edge.ext hh : (mapEdge h h₀ h₁).toTruncated = e.toTruncated)

/-- The composite of the classes of two homotopies is the class of a third exactly when a map
out of the prism has the three of them as faces. -/
theorem cls_comp_cls_iff {f g k : K ⟶ D} (a b c : K ⊗ Δ[1] ⟶ D)
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k)
    (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = k) :
    cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁ ↔
      ∃ σ : K ⊗ Δ[2] ⟶ D, (K ◁ stdSimplex.δ 2) ≫ σ = a ∧
        (K ◁ stdSimplex.δ 0) ≫ σ = b ∧ (K ◁ stdSimplex.δ 1) ≫ σ = c := by
  refine (TwoCells.nonempty_compStruct_iff (mapEdge a a₀ a₁) (mapEdge b b₀ b₁)
    (mapEdge c c₀ c₁)).symm.trans ⟨fun ⟨s⟩ => ?_, fun ⟨σ, h₂, h₀, h₁⟩ => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_funSimplex_eq s.simplex
    exact ⟨σ, funSimplex_injective ((δ_funSimplex 2 σ).symm.trans (hσ ▸ s.d₂)),
      funSimplex_injective ((δ_funSimplex 0 σ).symm.trans (hσ ▸ s.d₀)),
      funSimplex_injective ((δ_funSimplex 1 σ).symm.trans (hσ ▸ s.d₁))⟩
  · exact ⟨SSet.Edge.CompStruct.mk (funSimplex σ)
      ((δ_funSimplex 2 σ).trans (congrArg funSimplex h₂))
      ((δ_funSimplex 0 σ).trans (congrArg funSimplex h₀))
      ((δ_funSimplex 1 σ).trans (congrArg funSimplex h₁))⟩

omit [Quasicategory D] in
/-- The class of the constant homotopy is the identity. -/
theorem cls_fst (f : K ⟶ D) (h₀ : ι₀ ≫ fst K Δ[1] ≫ f = f) (h₁ : ι₁ ≫ fst K Δ[1] ≫ f = f) :
    cls (fst K Δ[1] ≫ f) h₀ h₁ = 𝟙 _ := by
  refine Eq.trans (congrArg (fun d => Truncated.HomotopyCategory.homMk d) ?_)
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj (sHom K D)) (mapVertex f))
  refine Truncated.Edge.ext ?_
  apply Functor.functorHom_ext
  intro d p
  rfl


omit [Quasicategory D] in
/-- The component of a homotopy at a vertex, as an edge between the values of its ends. -/
def component {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g)
    (k : K _⦋0⦌) : SSet.Edge (f.app _ k) (g.app _ k) :=
  SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))
    ((δ_one_component _ _).trans (by rw [h₀]))
    ((δ_zero_component _ _).trans (by rw [h₁]))

omit [Quasicategory D] in
/-- The component of the constant homotopy is the degenerate edge. -/
theorem component_fst (f : K ⟶ D) (k : K _⦋0⦌) (h₀ : ι₀ ≫ fst K Δ[1] ≫ f = f)
    (h₁ : ι₁ ≫ fst K Δ[1] ≫ f = f) :
    component (fst K Δ[1] ≫ f) h₀ h₁ k = SSet.Edge.id (f.app _ k) :=
  SSet.Edge.ext (component_fst_comp f k)

omit [Quasicategory D] in
/-- A prism restricts at a vertex to a `2`-simplex on the components of its sides. -/
theorem nonempty_compStruct_component {f g j : K ⟶ D} {a b c : K ⊗ Δ[1] ⟶ D}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j} {σ : K ⊗ Δ[2] ⟶ D}
    (h₂ : (K ◁ stdSimplex.δ 2) ≫ σ = a) (h₀ : (K ◁ stdSimplex.δ 0) ≫ σ = b)
    (h₁ : (K ◁ stdSimplex.δ 1) ≫ σ = c) (k : K _⦋0⦌) :
    Nonempty (SSet.Edge.CompStruct (component a a₀ a₁ k) (component b b₀ b₁ k)
      (component c c₀ c₁ k)) := by
  have face : ∀ (i : Fin 3) (d : K ⊗ Δ[1] ⟶ D), (K ◁ stdSimplex.δ i) ≫ σ = d →
      D.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ d) := fun i d hd => by
    refine (yonedaEquiv_δ_comp i _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    rw [← hd, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ σ) (lift_const_comp_whiskerLeft_δ k i).symm
  exact ⟨SSet.Edge.CompStruct.mk _ (face 2 a h₂) (face 0 b h₀) (face 1 c h₁)⟩

/-- The component at a vertex is invertible exactly when its class is an isomorphism. -/
theorem isInvertibleTransformation_iff_at {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) (k : K _⦋0⦌) :
    InfinityCat.IsInvertibleEdge
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) ↔
      IsIso (Truncated.HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated) := by
  refine ⟨fun hh => ?_, fun hh => ?_⟩
  · obtain ⟨g', l', ⟨s⟩, ⟨t⟩⟩ :=
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := component h h₀ h₁ k) rfl hh
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
      (SSet.isInvertibleEdge_of_left_right _ s t)
  · obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hh
    exact isInvertibleEdge_of_edge_eq (f := component h h₀ h₁ k) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A homotopy is an invertible transformation exactly when the classes of its components are
isomorphisms. -/
theorem isInvertibleTransformation_iff {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) : InfinityCat.IsInvertibleTransformation h ↔
      ∀ k, IsIso (Truncated.HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated) :=
  forall_congr' fun k => isInvertibleTransformation_iff_at h h₀ h₁ k

/-- In a family of squares the composites along the two ways from the first corner to the last
agree. -/
theorem cls_square (φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D) {f g g' k : K ⟶ D} (a b a' b' : K ⊗ Δ[1] ⟶ D)
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (b₀ : ι₀ ≫ b = g) (b₁ : ι₁ ≫ b = k)
    (a₀' : ι₀ ≫ a' = f) (a₁' : ι₁ ≫ a' = g') (b₀' : ι₀ ≫ b' = g') (b₁' : ι₁ ≫ b' = k)
    (ha : ι₀ ≫ φ = a) (hb : (ι₁ ▷ Δ[1]) ≫ φ = b) (ha' : (ι₀ ▷ Δ[1]) ≫ φ = a')
    (hb' : ι₁ ≫ φ = b') : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls a' a₀' a₁' ≫ cls b' b₀' b₁' := by
  let d : K ⊗ Δ[1] ⟶ D := lift (𝟙 _) (snd K Δ[1]) ≫ φ
  have d₀ : ι₀ ≫ d = f := by
    rw [← a₀, ← ha]
    simp only [d, ← Category.assoc]
    exact congrArg (· ≫ φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  have d₁ : ι₁ ≫ d = k := by
    rw [← b₁', ← hb']
    simp only [d, ← Category.assoc]
    exact congrArg (· ≫ φ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  let σ : Fin 2 → Fin 2 → (K ⊗ Δ[2] ⟶ D) := fun i j =>
    lift (lift (fst _ _) (snd _ _ ≫ stdSimplex.σ i)) (snd _ _ ≫ stdSimplex.σ j) ≫ φ
  have hσ : ∀ (i : Fin 3) (j v : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = v) → ∀ l,
        stdSimplex.asOrderHom ((stdSimplex.σ (n := 1) j).app m
          ((stdSimplex.δ (n := 1) i).app m t)) l = v := fun i j v m t hr l => hr _
  have hid : ∀ (i : Fin 3) (j : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = r) →
        (stdSimplex.σ (n := 1) j).app m ((stdSimplex.δ (n := 1) i).app m t) = t :=
    fun i j m t hr => stdSimplex.ext _ _ fun l => hr _
  have e₁ := (cls_comp_cls_iff a b d a₀ a₁ b₀ b₁ d₀ d₁).2 ⟨σ 1 0, by
      subst ha
      ext m q
      exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl (hid 2 1 q.2 (by decide)))
        (stdSimplex.ext _ _ fun l => hσ 2 0 0 q.2 (by decide) l)), by
      subst hb
      ext m q
      exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl
        (stdSimplex.ext _ _ fun l => hσ 0 1 1 q.2 (by decide) l)) (hid 0 0 q.2 (by decide))), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl (hid 1 1 q.2 (by decide)))
        (hid 1 0 q.2 (by decide)))⟩
  have e₂ := (cls_comp_cls_iff a' b' d a₀' a₁' b₀' b₁' d₀ d₁).2 ⟨σ 0 1, by
      subst ha'
      ext m q
      exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl
        (stdSimplex.ext _ _ fun l => hσ 2 0 0 q.2 (by decide) l)) (hid 2 1 q.2 (by decide))), by
      subst hb'
      ext m q
      exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl (hid 0 0 q.2 (by decide)))
        (stdSimplex.ext _ _ fun l => hσ 0 1 1 q.2 (by decide) l)), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (Prod.ext rfl (hid 1 0 q.2 (by decide)))
        (hid 1 1 q.2 (by decide)))⟩
  exact e₁.trans e₂.symm

/-- A homotopy with invertible components into a quasicategory has a left inverse up to a prism,
again with invertible components. -/
theorem exists_cls_comp_eq_id {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) (hh : InfinityCat.IsInvertibleTransformation h) :
    ∃ h' h'₀ h'₁, cls (f := g) (g := f) h' h'₀ h'₁ ≫ cls h h₀ h₁ = 𝟙 _ ∧
      InfinityCat.IsInvertibleTransformation h' := by
  have two : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
  let A : (K ⊗ Δ[1] : SSet.{u}).Subcomplex := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage
    (snd K Δ[1])
  have hmemA : ∀ {m} (q : (K ⊗ Δ[1] : SSet.{u}).obj m), q ∈ A.obj m ↔
      (∀ l, stdSimplex.asOrderHom q.2 l = 0) ∨ ∀ l, stdSimplex.asOrderHom q.2 l = 1 := by
    intro m q
    change ¬ Function.Surjective (stdSimplex.asOrderHom q.2) ↔ _
    constructor
    · intro hs
      by_contra hc
      push Not at hc
      obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
      refine hs fun y => ?_
      fin_cases y
      · exact ⟨b, (two _).resolve_right hb⟩
      · exact ⟨a, (two _).resolve_left ha⟩
    · rintro (hc | hc) hs
      · obtain ⟨a, ha⟩ := hs 1
        exact absurd ((hc a).symm.trans ha) (by decide)
      · obtain ⟨a, ha⟩ := hs 0
        exact absurd ((hc a).symm.trans ha) (by decide)
  let U := Subcomplex.unionProd Λ[1, 1] A
  have hmem : ∀ {m} (x : (Δ[1] ⊗ (K ⊗ Δ[1]) : SSet.{u}).obj m), x ∈ U.obj m ↔
      x.2 ∈ A.obj m ∨ ∀ l, stdSimplex.asOrderHom x.1 l = 1 := by
    intro m x
    refine (Subcomplex.mem_unionProd_iff _ _ x).trans (or_congr Iff.rfl ?_)
    rw [mem_horn_iff]
    refine ⟨fun hs l => ?_, fun hs hu => ?_⟩
    · by_contra hl
      refine hs (Set.eq_univ_of_forall fun y => ?_)
      by_cases hy : y = 1
      · exact Or.inr hy
      · exact Or.inl ⟨l, by omega⟩
    · rcases (hu ▸ Set.mem_univ 0 :
        (0 : Fin 2) ∈ Set.range (stdSimplex.asOrderHom x.1) ∪ {1}) with ⟨l, hl⟩ | h'
      · exact absurd ((hs l).symm.trans hl) (by decide)
      · exact absurd h' (by decide)
  have hone : ∀ {m} (c : K.obj m) (s : (Δ[1] : SSet.{u}).obj m),
      (∀ l, stdSimplex.asOrderHom s l = 1) → h.app m (c, s) = g.app m c := by
    intro m c s hs
    have e : (c, s) = (ι₁ (X := K)).app m c :=
      Prod.ext rfl (stdSimplex.ext _ _ fun l => (hs l).trans rfl)
    rw [e, ← h₁]
    rfl
  let G : (U : SSet.{u}) ⟶ D :=
    { app := fun m => ↾fun x => if ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1
        then h.app m (x.1.2.1, x.1.1) else g.app m x.1.2.1
      naturality := fun m m' θ => by
        ext x
        change (if ∀ l, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ x.1.2.2) l = 1
            then h.app m' (K.map θ x.1.2.1, (Δ[1] : SSet.{u}).map θ x.1.1)
            else g.app m' (K.map θ x.1.2.1)) =
          D.map θ (if ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1
            then h.app m (x.1.2.1, x.1.1) else g.app m x.1.2.1)
        by_cases ht : ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1
        · rw [if_pos ht]
          refine (if_pos fun l => ht _).trans ?_
          exact NatTrans.naturality_apply h θ
            ((x.1.2.1, x.1.1) : K.obj m × (Δ[1] : SSet.{u}).obj m)
        · rw [if_neg ht]
          refine Eq.trans ?_ (NatTrans.naturality_apply g θ x.1.2.1)
          split_ifs with ht'
          · refine hone _ _ ?_
            rcases (hmem x.1).1 x.2 with hA | hs
            · rcases (hmemA x.1.2).1 hA with h0 | h1
              · exact absurd ((h0 _).symm.trans (ht' 0)) (by decide)
              · exact absurd h1 ht
            · exact fun l => hs _
          · rfl }
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension (K := D) (A := A)
    (fun w => (hmemA w).2 (by
      have e : ∀ l, l = (0 : Fin 1) := fun l => Subsingleton.elim _ _
      by_cases hw : stdSimplex.asOrderHom w.2 0 = 0
      · exact Or.inl fun l => (congrArg _ (e l)).trans hw
      · exact Or.inr fun l => (congrArg _ (e l)).trans ((two _).resolve_left hw)))
    G (fun n b hb hbA x hx₀ hx₁ hx₂ => by
      have ht : ∀ l, stdSimplex.asOrderHom x.1.2.2 l = 1 := by
        intro l
        rw [hx₂]
        by_contra hl
        refine hbA ((hmemA b).2 (Or.inl fun i => ?_))
        have h₁ : stdSimplex.asOrderHom b.2 i ≤ stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) :=
          (stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)
        have h₂ : stdSimplex.asOrderHom b.2 (Fin.last (n + 1)) ≠ 1 := fun e => hl e
        rw [(two _).resolve_right h₂] at h₁
        exact le_antisymm h₁ (Fin.zero_le _)
      have hid : x.1.1 = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := stdSimplex.ext _ _ fun l => by
        fin_cases l
        exacts [hx₀, hx₁]
      let k : K _⦋0⦌ := K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b.1
      have hc : x.1.2.1 = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op k := by
        rw [hx₂, ← Functor.map_comp_apply, ← op_comp]
        rfl
      have hG : G.app _ x = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) :=
        (if_pos ht).trans
          ((congrArg (h.app _) (Prod.ext hc hid)).trans (TwoCells.component_eq_app h k).symm)
      obtain ⟨g', l', ⟨s⟩, ⟨t⟩⟩ := hh k
      rw [hG]
      exact SSet.isInvertibleEdge_of_left_right _ s t)
  have value : ∀ {m} (s : (Δ[1] : SSet.{u}).obj m) (q : (K ⊗ Δ[1] : SSet.{u}).obj m)
      (hx : (s, q) ∈ U.obj m), φ.app m (s, q) =
        if ∀ l, stdSimplex.asOrderHom q.2 l = 1 then h.app m (q.1, s) else g.app m q.1 :=
    fun s q hx => ConcreteCategory.congr_hom (NatTrans.congr_app hφ _) ⟨(s, q), hx⟩
  have side₀ : ∀ {m} (s t : (Δ[1] : SSet.{u}).obj m) (c : K.obj m),
      (∀ l, stdSimplex.asOrderHom t l = 0) → φ.app m (s, (c, t)) = g.app m c := by
    intro m s t c ht
    refine (value s (c, t) ((hmem (s, (c, t))).2 (Or.inl ((hmemA _).2 (Or.inl ht))))).trans ?_
    exact if_neg fun ht' => absurd ((ht 0).symm.trans (ht' 0)) (by decide)
  have side₁ : ∀ {m} (s t : (Δ[1] : SSet.{u}).obj m) (c : K.obj m),
      (∀ l, stdSimplex.asOrderHom t l = 1) → φ.app m (s, (c, t)) = h.app m (c, s) := by
    intro m s t c ht
    exact (value s (c, t) ((hmem (s, (c, t))).2 (Or.inl ((hmemA _).2 (Or.inr ht))))).trans
      (if_pos ht)
  have bottom : ∀ {m} (s t : (Δ[1] : SSet.{u}).obj m) (c : K.obj m),
      (∀ l, stdSimplex.asOrderHom s l = 1) → φ.app m (s, (c, t)) = g.app m c := by
    intro m s t c hs
    refine (value s (c, t) ((hmem (s, (c, t))).2 (Or.inr hs))).trans ?_
    split_ifs
    exacts [hone c s hs, rfl]
  let top : K ⊗ Δ[1] ⟶ D :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ
  let diag : K ⊗ Δ[1] ⟶ D := lift (snd K Δ[1]) (𝟙 _) ≫ φ
  have top₀ : ι₀ ≫ top = g := by
    ext m c
    exact side₀ _ _ c fun l => rfl
  have top₁ : ι₁ ≫ top = f := by
    rw [← h₀]
    ext m c
    exact side₁ _ _ c fun l => rfl
  have diag₀ : ι₀ ≫ diag = g := by
    ext m c
    exact side₀ _ _ c fun l => rfl
  have diag₁ : ι₁ ≫ diag = g := by
    ext m c
    exact bottom _ _ c fun l => rfl
  let prism : (Δ[2] ⟶ (Δ[1] : SSet.{u})) → (Δ[2] ⟶ (Δ[1] : SSet.{u})) →
      (K ⊗ Δ[2] ⟶ D) := fun a b =>
    lift (snd _ _ ≫ a) (lift (fst _ _) (snd _ _ ≫ b)) ≫ φ
  have hσ : ∀ (i : Fin 3) (j : Fin 2) (v : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = v) → ∀ l,
        stdSimplex.asOrderHom ((stdSimplex.σ (n := 1) j).app m
          ((stdSimplex.δ (n := 1) i).app m t)) l = v := fun i j v m t hr l => hr _
  have hid : ∀ (i : Fin 3) (j : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = r) →
        (stdSimplex.σ (n := 1) j).app m ((stdSimplex.δ (n := 1) i).app m t) = t :=
    fun i j m t hr => stdSimplex.ext _ _ fun l => hr _
  have e₁ := (cls_comp_cls_iff (f := g) (g := f) (k := g) top h diag top₀ top₁ h₀ h₁
    diag₀ diag₁).2 ⟨prism (stdSimplex.σ 0) (stdSimplex.σ 1), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (stdSimplex.ext _ _ fun l =>
        hσ 2 0 0 q.2 (by decide) l) (Prod.ext rfl (hid 2 1 q.2 (by decide)))), by
      ext m q
      refine (side₁ _ _ q.1 (hσ 0 1 1 q.2 (by decide))).trans ?_
      exact congrArg (fun t => h.app m (q.1, t)) (hid 0 0 q.2 (by decide)), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (hid 1 0 q.2 (by decide))
        (Prod.ext rfl (hid 1 1 q.2 (by decide))))⟩
  have e₂ := (cls_comp_cls_iff (f := g) (g := g) (k := g) (fst K Δ[1] ≫ g)
    (fst K Δ[1] ≫ g) diag (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) diag₀ diag₁).2 ⟨prism (stdSimplex.σ 1) (stdSimplex.σ 0), by
      ext m q
      exact side₀ _ _ q.1 (hσ 2 0 0 q.2 (by decide)), by
      ext m q
      exact bottom _ _ q.1 (hσ 0 1 1 q.2 (by decide)), by
      ext m q
      exact congrArg (φ.app m) (Prod.ext (hid 1 1 q.2 (by decide))
        (Prod.ext rfl (hid 1 0 q.2 (by decide))))⟩
  rw [cls_fst g, Category.id_comp] at e₂
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (cls_comp_cls_iff (f := g) (g := f) (k := g) top h
    (fst K Δ[1] ≫ g) top₀ top₁ h₀ h₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).1
      (e₁.trans (e₂.symm.trans (cls_fst g _ _).symm))
  refine ⟨top, top₀, top₁, e₁.trans e₂.symm, fun k => ?_⟩
  obtain ⟨s⟩ := nonempty_compStruct_component (a₀ := top₀) (a₁ := top₁) (b₀ := h₀) (b₁ := h₁)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) hσ₂ hσ₀ hσ₁ k
  have := (isInvertibleTransformation_iff h h₀ h₁).1 hh k
  have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  rw [component_fst] at e
  have := IsIso.of_isIso_fac_right (e.trans (Truncated.HomotopyCategory.homMk_id _))
  exact (isInvertibleTransformation_iff_at top top₀ top₁ k).2 this

/-- A homotopy into a quasicategory with invertible components has invertible class. -/
theorem isIso_cls {f g : K ⟶ D} (h : K ⊗ Δ[1] ⟶ D) (h₀ : ι₀ ≫ h = f)
    (h₁ : ι₁ ≫ h = g) (hh : InfinityCat.IsInvertibleTransformation h) :
    IsIso (cls h h₀ h₁) := by
  obtain ⟨h', h'₀, h'₁, e, hh'⟩ := exists_cls_comp_eq_id h h₀ h₁ hh
  obtain ⟨h'', h''₀, h''₁, e', -⟩ := exists_cls_comp_eq_id h' h'₀ h'₁ hh'
  have : cls h'' h''₀ h''₁ = cls h h₀ h₁ := by
    rw [← Category.comp_id (cls h'' h''₀ h''₁), ← e, ← Category.assoc, e', Category.id_comp]
  exact ⟨cls h' h'₀ h'₁, by rw [← this]; exact e', e⟩

end MapEdge

end InfinityCat
