import Canon.Lemmas.CategoryTheory.Enriched.DGCycles
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowCompact
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Triangle

/-!
# The homological criterion of compactness does not depend on the colimit cocone

Two colimit cocones on one diagram in a full simplicial subset of a differential graded nerve
have apexes related by cycles of degree `0` that carry the legs of each to those of the other and
compose to the identity, all up to boundaries.  So if homology out of an object is onto and
eventually injective for one of them, it is for the other.

## Main results

* `InfinityCat.DGNerve.Simplex.exists_d_eq_of_compStruct`: a triangle of edges gives a boundary.
* `InfinityCat.DGNerve.Simplex.HomologyOntoApex.of_isColimitCocone`,
  `InfinityCat.DGNerve.Simplex.HomologyEventuallyInjective.of_isColimitCocone`.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve.Simplex

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Composites on the right with a cycle of elements differing by a boundary differ by a
boundary. -/
theorem comp_sub_comp_mem_left {X Y Z : C} {d : ℕ} {g g' : (hom (k := k) Y Z).X ((0 : ℕ) : ℤ)}
    (hg : g - g' ∈ LinearMap.range ((hom (k := k) Y Z).d 1 0).hom)
    {f : (hom (k := k) X Y).X (d : ℤ)}
    (hf : ∀ p, ((hom (k := k) X Y).d (d : ℤ) p).hom f = 0) :
    comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) g f -
        comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) g' f ∈
      LinearMap.range ((hom (k := k) X Z).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom := by
  obtain ⟨w, hw⟩ := hg
  rw [← LinearMap.sub_apply, ← map_sub, ← hw]
  exact comp_d_mem_range (p := ((0 : ℕ) : ℤ)) (q := (d : ℤ)) (m := 1) (by omega) (by omega) w (hf _)

/-- Composites on the left with a cycle of degree `0` of elements differing by a boundary differ
by a boundary. -/
theorem comp_sub_comp_mem_right {X Y Z : C} {d : ℕ} {g : (hom (k := k) Y Z).X ((0 : ℕ) : ℤ)}
    (hg : ∀ p, ((hom (k := k) Y Z).d ((0 : ℕ) : ℤ) p).hom g = 0)
    {f f' : (hom (k := k) X Y).X (d : ℤ)}
    (hf : f - f' ∈ LinearMap.range ((hom (k := k) X Y).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom) :
    comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) g f -
        comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) g f' ∈
      LinearMap.range ((hom (k := k) X Z).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom := by
  obtain ⟨w, hw⟩ := hf
  rw [← map_sub, ← hw]
  exact comp_d_mem_range' _ (by omega) (hg _) w

/-- The composite of two cycles is a cycle. -/
theorem d_comp_cycle {X Y Z : C} {d : ℕ} {g : (hom (k := k) Y Z).X ((0 : ℕ) : ℤ)}
    (hg : ∀ p, ((hom (k := k) Y Z).d ((0 : ℕ) : ℤ) p).hom g = 0)
    {f : (hom (k := k) X Y).X (d : ℤ)}
    (hf : ∀ p, ((hom (k := k) X Y).d (d : ℤ) p).hom f = 0) (p : ℤ) :
    ((hom (k := k) X Z).d (d : ℤ) p).hom
      (comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) g f) = 0 := by
  by_cases hp : p + 1 = (d : ℤ)
  · obtain rfl : p = (d : ℤ) - 1 := by omega
    exact d_comp_eq_zero _ (hg _) (hf _)
  · rw [(hom (k := k) X Z).shape (d : ℤ) p hp]
    simp

variable {P : Set ((dgNerve k C) _⦋0⦌)}
  {x y z : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}

/-- The start of an edge. -/
theorem obj_zero_of_edge (e : SSet.Edge x y) : (under e.edge).obj 0 = (under x).obj 0 :=
  congrArg (fun b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌ => (under b).obj 0)
    e.src_eq

/-- The end of an edge. -/
theorem obj_one_of_edge (e : SSet.Edge x y) : (under e.edge).obj 1 = (under y).obj 0 :=
  congrArg (fun b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌ => (under b).obj 0)
    e.tgt_eq

/-- The morphism of degree `0` of an edge. -/
def edgeArrow (e : SSet.Edge x y) :
    (hom (k := k) ((under x).obj 0) ((under y).obj 0)).X ((0 : ℕ) : ℤ) :=
  (under e.edge).valueAt 0 (obj_zero_of_edge e) (obj_one_of_edge e) Fin.elim0

/-- Equal edges have one morphism. -/
theorem edgeArrow_eq_of_edge_eq (e : SSet.Edge x y) (f : Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P :
    SSet.{max u v})) (hf : SSet.yonedaEquiv f = e.edge) (hU : (under (SSet.yonedaEquiv f)).obj 0 =
      (under x).obj 0) (hV : (under (SSet.yonedaEquiv f)).obj 1 = (under y).obj 0) :
    edgeValue f hU hV = edgeArrow e := by
  refine eq_of_heq ((valueAt_heq _ _ _ _).trans (HEq.trans ?_ (valueAt_heq _ _ _ _).symm))
  rw [hf]

/-- The morphism of an edge is a cycle. -/
theorem d_edgeArrow (e : SSet.Edge x y) (p : ℤ) :
    ((hom (k := k) ((under x).obj 0) ((under y).obj 0)).d ((0 : ℕ) : ℤ) p).hom (edgeArrow e) =
      0 := by
  by_cases hp : p + 1 = ((0 : ℕ) : ℤ)
  · obtain rfl : p = -1 := by omega
    have h01 : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin 2) :=
      ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
    exact eq_of_heq ((d_heq (obj_zero_of_edge e).symm (obj_one_of_edge e).symm _ _
      ((valueAt_heq _ _ _ _).trans (heq_of_eq (rawValue_eq _ h01)))).trans
      ((heq_of_eq ((under e.edge).d_f_zero' 0 1 _ h01)).trans
        (zero_heq (obj_zero_of_edge e) (obj_one_of_edge e) rfl)))
  · rw [(hom (k := k) _ _).shape ((0 : ℕ) : ℤ) p hp]
    simp

/-- The morphism of a degenerate edge is the identity. -/
theorem edgeArrow_id (x : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌) :
    edgeArrow (SSet.Edge.id x) = EnrichedDGCategory.id (k := k) ((under x).obj 0) := by
  have h01 : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin 2) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  exact eq_of_heq (((valueAt_heq _ _ _ _).trans (heq_of_eq (rawValue_eq _ h01))).trans
    (heq_of_eq ((under x).f_self 0 _ _)))

/-- **A triangle of edges gives a boundary.** -/
theorem exists_d_eq_of_compStruct {f : SSet.Edge x y} {g : SSet.Edge y z} {h : SSet.Edge x z}
    (s : SSet.Edge.CompStruct f g h) :
    comp (k := k) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) (by omega) (edgeArrow g)
        (edgeArrow f) - edgeArrow h ∈
      LinearMap.range ((hom (k := k) ((under x).obj 0) ((under z).obj 0)).d 1 0).hom := by
  let t : Simplex k C 2 := under s.simplex
  have face : ∀ (j : Fin 3) {a b : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}
      (e : SSet.Edge a b), (fullSubcomplex (dgNerve k C) P : SSet.{max u v}).δ j s.simplex =
        e.edge → ∀ (U V : C) (i l : Fin 3), j.succAbove 0 = i → j.succAbove 1 = l →
          (under a).obj 0 = U → (under b).obj 0 = V → (t.obj i = U ∧ t.obj l = V ∧
            HEq (t.rawValue 0 i l Fin.elim0) (edgeArrow e)) := by
    intro j a b e he U V i l hi hl hU hV
    have e₀ : t.map (SimplexCategory.δ j).toOrderHom = under e.edge :=
      congrArg (fun w => under w) he
    have h01 : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin 2) :=
      ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hi, ← hU, ← obj_zero_of_edge e, ← e₀]
      rfl
    · rw [← hl, ← hV, ← obj_one_of_edge e, ← e₀]
      rfl
    · refine HEq.trans ?_ (valueAt_heq _ _ _ _).symm
      refine HEq.trans ?_ (rawValue_heq e₀ rfl rfl rfl (c := Fin.elim0) fun r => r.elim0)
      rw [rawValue_map _ _ h01]
      exact rawValue_heq rfl rfl hi.symm hl.symm fun r => r.elim0
  obtain ⟨h0, h1, ef⟩ := face 2 f s.d₂ _ _ 0 1 rfl rfl rfl rfl
  obtain ⟨-, h2, eg⟩ := face 0 g s.d₀ _ _ 1 2 rfl rfl rfl rfl
  obtain ⟨-, -, eh⟩ := face 1 h s.d₁ _ _ 0 2 rfl rfl rfl rfl
  obtain ⟨φ, ψ, χ, H, hφ, hψ, hχ, hH, ht⟩ := exists_eq_triangle t h0 h1 h2
  have h01 : IsChain (n := 2) 0 1 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h12 : IsChain (n := 2) 1 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  have h02 : IsChain (n := 2) 0 2 (Fin.elim0 : Fin 0 → Fin 3) :=
    ⟨by decide, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0⟩
  rw [ht] at ef eg eh
  rw [rawValue_eq _ h01] at ef
  rw [rawValue_eq _ h12] at eg
  rw [rawValue_eq _ h02] at eh
  rw [← eq_of_heq (a := φ) ef, ← eq_of_heq (a := ψ) eg, ← eq_of_heq (a := χ) eh]
  exact ⟨H, hH⟩

variable {K : SSet.{max u v}} {p : K ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})}

/-- Homology out of `A` is onto at an apex along given legs. -/
def IsOntoAlong (l : ∀ i : K _⦋0⦌, SSet.Edge (p.app _ i) y) (A : C) : Prop :=
  ∀ (d : ℕ) (t : (hom (k := k) A ((under y).obj 0)).X (d : ℤ)),
    (∀ q, ((hom (k := k) A ((under y).obj 0)).d (d : ℤ) q).hom t = 0) →
    ∃ (i : K _⦋0⦌) (z : (hom (k := k) A ((under (p.app _ i)).obj 0)).X (d : ℤ)),
      (∀ q, ((hom (k := k) A ((under (p.app _ i)).obj 0)).d (d : ℤ) q).hom z = 0) ∧
      t - comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (edgeArrow (l i)) z ∈
        LinearMap.range ((hom (k := k) A ((under y).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom

/-- A class out of `A` that vanishes at an apex along given legs vanishes along the diagram. -/
def IsEventuallyInjectiveAlong (l : ∀ i : K _⦋0⦌, SSet.Edge (p.app _ i) y) (A : C) : Prop :=
  ∀ (d : ℕ) (i : K _⦋0⦌) (z : (hom (k := k) A ((under (p.app _ i)).obj 0)).X (d : ℤ)),
    (∀ q, ((hom (k := k) A ((under (p.app _ i)).obj 0)).d (d : ℤ) q).hom z = 0) →
    comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (edgeArrow (l i)) z ∈
      LinearMap.range ((hom (k := k) A ((under y).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom →
    ∃ (j : K _⦋0⦌) (e : SSet.Edge i j),
      comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (edgeArrow (e.map p)) z ∈
        LinearMap.range ((hom (k := k) A ((under (p.app _ j)).obj 0)).d ((d + 1 : ℕ) : ℤ)
          (d : ℤ)).hom

variable {h : K ⊗ Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})} {A : C}

/-- The first condition of the criterion, along the components of a cocone. -/
theorem homologyOntoApex_iff (h₀ : ι₀ ≫ h = p) (hy : ι₁ ≫ h = const y) :
    HomologyOntoApex h hy A ↔
      IsOntoAlong (p := p) (fun i => (MapEdge.component h h₀ hy i).ofEq rfl
        (const_app_vertex y i)) A := by
  subst h₀
  have key : ∀ i, legValue h hy i = edgeArrow ((MapEdge.component h rfl hy i).ofEq rfl
      (const_app_vertex y i)) := fun i => rfl
  unfold HomologyOntoApex IsOntoAlong
  simp only [key]
  rfl

/-- The second condition of the criterion, along the components of a cocone. -/
theorem homologyEventuallyInjective_iff (h₀ : ι₀ ≫ h = p) (hy : ι₁ ≫ h = const y) :
    HomologyEventuallyInjective h hy A ↔
      IsEventuallyInjectiveAlong (p := p) (fun i => (MapEdge.component h h₀ hy i).ofEq rfl
        (const_app_vertex y i)) A := by
  subst h₀
  have key : ∀ i, legValue h hy i = edgeArrow ((MapEdge.component h rfl hy i).ofEq rfl
      (const_app_vertex y i)) := fun i => rfl
  have keye : ∀ {i j : K _⦋0⦌} (e : SSet.Edge i j),
      transitionValue h e = edgeArrow (e.map (ι₀ ≫ h)) := fun e =>
    edgeArrow_eq_of_edge_eq (e.map (ι₀ ≫ h)) _
      (by rw [SSet.yonedaEquiv_comp, Edge.toMap, Equiv.apply_symm_apply]; rfl) _ _
  unfold HomologyEventuallyInjective IsEventuallyInjectiveAlong
  simp only [key, keye]
  rfl

variable [Quasicategory (fullSubcomplex (dgNerve k C) P : SSet.{max u v})]
  {h' : K ⊗ Δ[1] ⟶ (fullSubcomplex (dgNerve k C) P : SSet.{max u v})}
  {y' : (fullSubcomplex (dgNerve k C) P : SSet.{max u v}) _⦋0⦌}

/-- The legs of a cocone are carried to those of another, up to boundaries, by the morphism of an
edge through which it factors. -/
theorem comp_component_sub_mem (h₀ : ι₀ ≫ h = p) (hy : ι₁ ≫ h = const y) (h₀' : ι₀ ≫ h' = p)
    (hy' : ι₁ ≫ h' = const y') (u : SSet.Edge y y')
    (hu : MapEdge.cls h h₀ hy ≫ constCls K u = MapEdge.cls h' h₀' hy') (i : K _⦋0⦌) :
    comp (k := k) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) (by omega) (edgeArrow u)
        (edgeArrow ((MapEdge.component h h₀ hy i).ofEq rfl (const_app_vertex y i))) -
        edgeArrow ((MapEdge.component h' h₀' hy' i).ofEq rfl (const_app_vertex y' i)) ∈
      LinearMap.range
        ((hom (k := k) ((under (p.app _ i)).obj 0) ((under y').obj 0)).d 1 0).hom := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu
  obtain ⟨c⟩ := MapEdge.nonempty_compStruct_component (a₀ := h₀) (a₁ := hy)
    (b₀ := ι₀_constEdge u) (b₁ := ι₁_constEdge u) (c₀ := h₀') (c₁ := hy') s₂ s₀ s₁ i
  refine exists_d_eq_of_compStruct (c.ofEq ?_ ?_ ?_)
  · rfl
  · show SSet.yonedaEquiv (lift (const i) (𝟙 Δ[1]) ≫ constEdge K u) = u.edge
    rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · rfl

/-- Two colimit cocones on one diagram have apexes related both ways, compatibly with the legs,
by morphisms composing to the identity up to a boundary. -/
theorem exists_comparison (hh : IsColimitCocone h y) (hh' : IsColimitCocone h' y')
    (h₀ : ι₀ ≫ h = p) (h₀' : ι₀ ≫ h' = p) :
    ∃ (a : SSet.Edge y y') (b : SSet.Edge y' y),
      MapEdge.cls h h₀ hh.1 ≫ constCls K a = MapEdge.cls h' h₀' hh'.1 ∧
      MapEdge.cls h' h₀' hh'.1 ≫ constCls K b = MapEdge.cls h h₀ hh.1 ∧
      comp (k := k) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) (by omega) (edgeArrow b)
          (edgeArrow a) - EnrichedDGCategory.id (k := k) ((under y).obj 0) ∈
        LinearMap.range ((hom (k := k) ((under y).obj 0) ((under y).obj 0)).d 1 0).hom := by
  obtain ⟨a, ha⟩ := hh.exists_cls_comp_constCls_eq h₀ hh.1 (MapEdge.cls h' h₀' hh'.1)
  obtain ⟨b, hb⟩ := hh'.exists_cls_comp_constCls_eq h₀' hh'.1 (MapEdge.cls h h₀ hh.1)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (E := (fullSubcomplex (dgNerve k C) P : SSet.{max u v})) (x := y) (y := y)
    (Truncated.HomotopyCategory.homMk a.toTruncated ≫
      Truncated.HomotopyCategory.homMk b.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm
  have hid := hh.homMk_eq_of_cls_comp_eq h₀ hh.1 c (SSet.Edge.id y) (by
    rw [← constCls_comp s, ← Category.assoc, ha, hb, constCls_id, Category.comp_id])
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff a b (SSet.Edge.id y)).2 (hc.symm.trans hid)
  refine ⟨a, b, ha, hb, ?_⟩
  have := exists_d_eq_of_compStruct s'
  rwa [edgeArrow_id] at this

/-- **Being onto at the apex does not depend on the colimit cocone.** -/
theorem HomologyOntoApex.of_isColimitCocone (hh : IsColimitCocone h y)
    (hh' : IsColimitCocone h' y') (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (H : HomologyOntoApex h' hh'.1 A) : HomologyOntoApex h hh.1 A := by
  rw [homologyOntoApex_iff rfl hh.1]
  rw [homologyOntoApex_iff h₀ hh'.1] at H
  obtain ⟨a, b, ha, hb, hab⟩ := exists_comparison hh hh' rfl h₀
  intro d t ht
  obtain ⟨i, z, hz, hw⟩ := H d (comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
    (edgeArrow a) t) (d_comp_cycle (d_edgeArrow a) ht)
  refine ⟨i, z, hz, ?_⟩
  have e₁ := comp_sub_comp_mem_left hab ht
  have e₂ := comp_sub_comp_mem_right (d_edgeArrow b) hw
  have e₃ := comp_sub_comp_mem_left (comp_component_sub_mem h₀ hh'.1 rfl hh.1 b hb i) hz
  have hid : comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
      (EnrichedDGCategory.id (k := k) ((under y).obj 0)) t = t :=
    EnrichedDGCategory.id_comp (d : ℤ) t
  rw [hid, assoc (k := k) _ _ _ _ (d : ℤ) _ _ _ (by omega) (by omega)] at e₁
  rw [assoc (k := k) _ _ _ _ (d : ℤ) _ _ _ (by omega) (by omega)] at e₃
  have key := add_mem (add_mem (neg_mem e₁) e₂) e₃
  convert key using 1
  abel

/-- **Being eventually injective does not depend on the colimit cocone.** -/
theorem HomologyEventuallyInjective.of_isColimitCocone (hh : IsColimitCocone h y)
    (hh' : IsColimitCocone h' y') (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (H : HomologyEventuallyInjective h' hh'.1 A) : HomologyEventuallyInjective h hh.1 A := by
  rw [homologyEventuallyInjective_iff rfl hh.1]
  rw [homologyEventuallyInjective_iff h₀ hh'.1] at H
  obtain ⟨a, b, ha, hb, -⟩ := exists_comparison hh hh' rfl h₀
  intro d i z hz hlz
  refine H d i z hz ?_
  have e₁ := comp_sub_comp_mem_left (comp_component_sub_mem rfl hh.1 h₀ hh'.1 a ha i) hz
  rw [assoc (k := k) _ _ _ _ (d : ℤ) _ _ _ (by omega) (by omega)] at e₁
  obtain ⟨w, hw⟩ := hlz
  have e₂ : comp (k := k) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega) (edgeArrow a)
      (((hom (k := k) A ((under y).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom w) ∈
        LinearMap.range ((hom (k := k) A ((under y').obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom :=
    comp_d_mem_range' _ (by omega) (d_edgeArrow a _) w
  rw [hw] at e₂
  have key := sub_mem e₂ e₁
  rwa [sub_sub_cancel] at key

end InfinityCat.DGNerve.Simplex

end
