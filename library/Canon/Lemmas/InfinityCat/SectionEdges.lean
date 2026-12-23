import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.StableSections.Values

/-!
# Morphisms of sections as transformations over the base

An edge between sections of `π : E ⟶ B` with a property is the same as a transformation over
the base between them.  Composition of sections on the outside with a map over the base, and
restriction along one, act on the transformations by composition, and a transformation composed
with one of functors gives a commutative square of morphisms of sections.

## Main definitions and results

* `InfinityCat.edgeFamily`: the transformation of an edge.
* `InfinityCat.exists_sectionEdge`, `InfinityCat.edgeFamily_ext`: edges are transformations.
* `InfinityCat.homMk_comp_eq_of_prism`, `InfinityCat.exists_prism`: composites are prisms over
  the base.
* `InfinityCat.edgeComponent`: the component of an edge at a vertex.
* `InfinityCat.sectionsPostcomposition`: composition of sections on the outside.
* `InfinityCat.homMk_comp_eq_of_transformation`: the square of a transformation of functors.
* `InfinityCat.isInvertibleEdge_of_edgeFamily`: invertibility is detected on components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory)

variable {M N E E' B S : SSet.{u}} {π : E ⟶ B} {π' : E' ⟶ B} {m : M ⟶ B}
  {P : (M ⟶ E) → Prop} {Q : (M ⟶ E') → Prop}

/-- A map over the base with the property, as a vertex of the sections with it. -/
noncomputable def sectionVertex (f : M ⟶ E) (hf : f ≫ π = m) (hP : P f) :
    (sectionsWith π m P : SSet.{u}) _⦋0⦌ :=
  ⟨homVertexEquiv M E f, (vertex_mem_fibre_iff _ _ _).2
      ((homVertexEquiv M B).symm.injective (by
        rw [homVertexEquiv_symm_ihom_map, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf])),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change P ((homVertexEquiv M E).symm _)
      rwa [Equiv.symm_apply_apply])⟩

/-- The map of a vertex of sections given by a map. -/
theorem homVertexEquiv_symm_sectionVertex (f : M ⟶ E) (hf : f ≫ π = m) (hP : P f) :
    (homVertexEquiv M E).symm (sectionVertex f hf hP).1 = f :=
  Equiv.symm_apply_apply _ _

variable {x y z : (sectionsWith π m P : SSet.{u}) _⦋0⦌}

/-- The transformation of an edge of sections. -/
noncomputable def edgeFamily (e : Edge x y) : M ⊗ Δ[1] ⟶ E :=
  uncurry (SSet.yonedaEquiv.symm e.edge ≫ (sectionsWith π m P).ι)

/-- The transformation of an edge of sections lies over the base. -/
theorem edgeFamily_comp (e : Edge x y) : edgeFamily e ≫ π = fst M Δ[1] ≫ m :=
  uncurry_sections_comp (SSet.yonedaEquiv.symm e.edge ≫
    Subcomplex.homOfLE (inf_le_left : sectionsWith π m P ≤ sections π m))

/-- An end of a family of two variables is the map of the value at that end. -/
theorem lift_const_uncurry_ι (g : S ⟶ (sectionsWith π m P : SSet.{u})) (v : S _⦋0⦌) :
    lift (𝟙 M) (SSet.const v) ≫ uncurry (g ≫ (sectionsWith π m P).ι) =
      (homVertexEquiv M E).symm (g.app _ v).1 :=
  (homVertexEquiv_symm_app_eq_lift_comp_uncurry (g ≫ (sectionsWith π m P).ι) v).symm

/-- The source of the transformation of an edge. -/
theorem ι₀_edgeFamily (e : Edge x y) :
    ι₀ ≫ edgeFamily e = (homVertexEquiv M E).symm x.1 := by
  refine (lift_const_uncurry_ι (SSet.yonedaEquiv.symm e.edge)
    (stdSimplex.obj₀Equiv.symm 0)).trans ?_
  rw [yonedaEquiv_symm_app_zero, e.src_eq]

/-- The target of the transformation of an edge. -/
theorem ι₁_edgeFamily (e : Edge x y) :
    ι₁ ≫ edgeFamily e = (homVertexEquiv M E).symm y.1 := by
  refine (lift_const_uncurry_ι (SSet.yonedaEquiv.symm e.edge)
    (stdSimplex.obj₀Equiv.symm 1)).trans ?_
  rw [yonedaEquiv_symm_app_one, e.tgt_eq]

/-- Edges of sections with the same transformation are equal. -/
theorem edgeFamily_ext {e e' : Edge x y} (h : edgeFamily e = edgeFamily e') : e = e' :=
  Edge.ext (SSet.yonedaEquiv.symm.injective
    ((cancel_mono (sectionsWith π m P).ι).1 (uncurry_injective h)))

/-- A transformation over the base between sections with the property is an edge. -/
theorem exists_sectionEdge (H : M ⊗ Δ[1] ⟶ E) (hH : H ≫ π = fst M Δ[1] ≫ m)
    (h₀ : ι₀ ≫ H = (homVertexEquiv M E).symm x.1) (h₁ : ι₁ ≫ H = (homVertexEquiv M E).symm y.1) :
    ∃ e : Edge x y, edgeFamily e = H := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (P := P) H hH (forall_lift_const_one H
    (by rw [h₀]; exact (sectionsWith_vertex x).2) (by rw [h₁]; exact (sectionsWith_vertex y).2))
  have hv : ∀ (i : Fin 2) (w : (sectionsWith π m P : SSet.{u}) _⦋0⦌),
      lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = (homVertexEquiv M E).symm w.1 →
      g.app _ (stdSimplex.obj₀Equiv.symm i) = w := fun i w hw => by
    rw [← hg, lift_const_uncurry_ι] at hw
    exact Subtype.ext ((homVertexEquiv M E).symm.injective hw)
  refine ⟨Edge.mk (SSet.yonedaEquiv g) ((yonedaEquiv_symm_app_zero _).symm.trans ?_)
    ((yonedaEquiv_symm_app_one _).symm.trans ?_), ?_⟩
  · rw [Equiv.symm_apply_apply]; exact hv 0 x h₀
  · rw [Equiv.symm_apply_apply]; exact hv 1 y h₁
  · rw [edgeFamily]
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv g) ≫ _) = H
    rw [Equiv.symm_apply_apply, hg]

/-- A prism over the base composes the edges of its faces. -/
theorem homMk_comp_eq_of_prism [InnerFibration π] {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (σ : M ⊗ Δ[2] ⟶ E) (hσ : σ ≫ π = fst M Δ[2] ≫ m)
    (h₂ : (M ◁ stdSimplex.δ 2) ≫ σ = edgeFamily a) (h₀ : (M ◁ stdSimplex.δ 0) ≫ σ = edgeFamily b)
    (h₁ : (M ◁ stdSimplex.δ 1) ≫ σ = edgeFamily c) :
    HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (P := P) σ hσ (forall_lift_const_two σ
    (by rw [h₁, ι₀_edgeFamily]; exact (sectionsWith_vertex x).2)
    (by rw [h₂, ι₁_edgeFamily]; exact (sectionsWith_vertex y).2)
    (by rw [h₁, ι₁_edgeFamily]; exact (sectionsWith_vertex z).2))
  have hf : ∀ (i : Fin 3) {v w : (sectionsWith π m P : SSet.{u}) _⦋0⦌} (e : Edge v w),
      (M ◁ stdSimplex.δ i) ≫ σ = edgeFamily e →
        (sectionsWith π m P : SSet.{u}).δ i (SSet.yonedaEquiv g) = e.edge := fun i v w e he => by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply]
    refine (cancel_mono (sectionsWith π m P).ι).1 (uncurry_injective ?_)
    rw [Category.assoc, uncurry_natural_left, hg]
    exact he
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv g)
    (hf 2 a h₂) (hf 0 b h₀) (hf 1 c h₁)).toTruncated

/-- A composite of edges of sections is witnessed by a prism over the base. -/
theorem exists_prism [InnerFibration π] {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated) :
    ∃ σ : M ⊗ Δ[2] ⟶ E, σ ≫ π = fst M Δ[2] ≫ m ∧
      (M ◁ stdSimplex.δ 2) ≫ σ = edgeFamily a ∧ (M ◁ stdSimplex.δ 0) ≫ σ = edgeFamily b ∧
        (M ◁ stdSimplex.δ 1) ≫ σ = edgeFamily c := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  have hf : ∀ (i : Fin 3), (M ◁ stdSimplex.δ i) ≫
      uncurry (SSet.yonedaEquiv.symm t.simplex ≫ (sectionsWith π m P).ι) =
      uncurry (SSet.yonedaEquiv.symm ((sectionsWith π m P : SSet.{u}).δ i t.simplex) ≫
        (sectionsWith π m P).ι) := fun i => by
    rw [← uncurry_natural_left, ← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
  refine ⟨uncurry (SSet.yonedaEquiv.symm t.simplex ≫ (sectionsWith π m P).ι),
    uncurry_sections_comp (SSet.yonedaEquiv.symm t.simplex ≫
      Subcomplex.homOfLE (inf_le_left : sectionsWith π m P ≤ sections π m)), ?_, ?_, ?_⟩
  · rw [hf, t.d₂]; rfl
  · rw [hf, t.d₀]; rfl
  · rw [hf, t.d₁]; rfl

/-- The transformation of an identity edge is constant. -/
theorem edgeFamily_id (x : (sectionsWith π m P : SSet.{u}) _⦋0⦌) :
    edgeFamily (Edge.id x) = fst M Δ[1] ≫ (homVertexEquiv M E).symm x.1 := by
  have h : SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (sectionsWith π m P : SSet.{u}).map φ.op x)
        (Subsingleton.elim _ _)))
  rw [edgeFamily, h, const_comp, uncurry_eq, homVertexEquiv_symm_eq_lift_ev,
    ← Category.assoc (fst M Δ[1])]
  refine congrArg (· ≫ (ihom.ev M).app E) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- The component of an edge of sections at a vertex. -/
noncomputable def edgeComponent (e : Edge x y) (k : M _⦋0⦌) :
    Edge (((homVertexEquiv M E).symm x.1).app _ k) (((homVertexEquiv M E).symm y.1).app _ k) :=
  Edge.mk (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeFamily e))
    ((yonedaEquiv_symm_app_zero _).symm.trans (by
      rw [Equiv.symm_apply_apply, ← ι₀_edgeFamily e, NatTrans.comp_app_apply,
        NatTrans.comp_app_apply]
      exact congrArg ((edgeFamily e).app _)
        (Prod.ext (const_app_vertex (X := (Δ[1] : SSet.{u})) k _) (by simp; rfl))))
    ((yonedaEquiv_symm_app_one _).symm.trans (by
      rw [Equiv.symm_apply_apply, ← ι₁_edgeFamily e, NatTrans.comp_app_apply,
        NatTrans.comp_app_apply]
      exact congrArg ((edgeFamily e).app _)
        (Prod.ext (const_app_vertex (X := (Δ[1] : SSet.{u})) k _) (by simp; rfl))))

/-- The components of a composite are composites. -/
theorem homMk_edgeComponent_comp [InnerFibration π] [Quasicategory E] {a : Edge x y}
    {b : Edge y z} {c : Edge x z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated) (k : M _⦋0⦌) :
    HomotopyCategory.homMk (edgeComponent a k).toTruncated ≫
        HomotopyCategory.homMk (edgeComponent b k).toTruncated =
      HomotopyCategory.homMk (edgeComponent c k).toTruncated := by
  obtain ⟨σ, -, h₂, h₀, h₁⟩ := exists_prism h
  have hf : ∀ (i : Fin 3) {v w : (sectionsWith π m P : SSet.{u}) _⦋0⦌} (e : Edge v w),
      (M ◁ stdSimplex.δ i) ≫ σ = edgeFamily e →
        E.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
          (edgeComponent e k).edge := fun i v w e he => by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc]
    change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
    rw [Equiv.symm_apply_apply, ← he, ← Category.assoc (lift (SSet.const k) (𝟙 Δ[1]))]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ))
    (hf 2 a h₂) (hf 0 b h₀) (hf 1 c h₁)).toTruncated

/-- An edge of sections with invertible components is invertible. -/
theorem isInvertibleEdge_of_edgeFamily [InnerFibration π] [Quasicategory B] (e : Edge x y)
    (he : IsInvertibleTransformation (edgeFamily e)) : IsInvertibleEdge e := by
  refine isInvertibleEdge_fullSections e fun k => ?_
  let v := e.map (fullSectionsValue π m {x | P ((homVertexEquiv M E).symm x)} k)
  refine isInvertibleEdge_subcomplex π (fibre π (m.app _ k)) v (s := m.app _ k) ?_
    (fun {n} a ha _ => ?_) ?_
  · exact (congrArg (fun φ : (fibre π (m.app _ k) : SSet.{u}) ⟶ B => φ.app (op ⦋1⦌) v.edge)
      (fibre_ι_comp _ _)).trans (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
        B.map ψ.op (m.app _ k)) (Subsingleton.elim _ _))
  · refine (range_le_fibre _ _ (SSet.yonedaEquiv.symm a) ?_) _
      ⟨SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv_symm_app_id a⟩
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ha]
    rfl
  · refine isInvertibleEdge_of_edge_eq ?_ (he k)
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ edgeFamily e) = _
    have hv : (fullSectionsValue π m {x | P ((homVertexEquiv M E).symm x)} k) ≫
        (fibre π (m.app _ k)).ι = (sectionsWith π m P).ι ≫ SSet.evalAt E k := by
      ext d a
      rfl
    refine Eq.trans ?_ (congrArg (fun φ : (sectionsWith π m P : SSet.{u}) ⟶ E =>
      φ.app (op ⦋1⦌) e.edge) hv).symm
    rw [edgeFamily, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp, SSet.evalAt]
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp]
    simp [← Category.assoc]

section Postcomposition

variable {G : E ⟶ E'}

/-- Composition on the outside with a map over the base carries sections to sections. -/
theorem range_sectionsPostcomposition_le (hG : G ≫ π' = π)
    (hPQ : ∀ f : M ⟶ E, f ≫ π = m → P f → Q (f ≫ G)) :
    Subcomplex.range ((sectionsWith π m P).ι ≫ (ihom M).map G) ≤ sectionsWith π' m Q := by
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (π := π') (m := m) (P := Q)
    (uncurry ((sectionsWith π m P).ι ≫ (ihom M).map G)) (by
      rw [uncurry_natural_right, Category.assoc, hG]
      exact uncurry_sections_comp
        (Subcomplex.homOfLE (inf_le_left : sectionsWith π m P ≤ sections π m)))
    (fun x => by
      rw [uncurry_natural_right, ← Category.assoc, ← Category.id_comp (sectionsWith π m P).ι,
        lift_const_uncurry_ι]
      exact hPQ _ (sectionsWith_vertex x).1 (sectionsWith_vertex x).2)
  rw [← uncurry_injective hg]
  rintro d _ ⟨x, rfl⟩
  exact (g.app d x).2

/-- Composition of sections on the outside with a map over the base. -/
noncomputable def sectionsPostcomposition (hG : G ≫ π' = π)
    (hPQ : ∀ f : M ⟶ E, f ≫ π = m → P f → Q (f ≫ G)) :
    (sectionsWith π m P : SSet.{u}) ⟶ (sectionsWith π' m Q : SSet.{u}) :=
  Subcomplex.lift _ (range_sectionsPostcomposition_le hG hPQ)

/-- Composition on the outside composes the map of a section. -/
theorem homVertexEquiv_symm_sectionsPostcomposition (hG : G ≫ π' = π)
    (hPQ : ∀ f : M ⟶ E, f ≫ π = m → P f → Q (f ≫ G))
    (x : (sectionsWith π m P : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv M E').symm ((sectionsPostcomposition hG hPQ).app _ x).1 =
      (homVertexEquiv M E).symm x.1 ≫ G :=
  homVertexEquiv_symm_map_app G x.1

/-- Composition on the outside composes the transformation of an edge. -/
theorem edgeFamily_map_sectionsPostcomposition (hG : G ≫ π' = π)
    (hPQ : ∀ f : M ⟶ E, f ≫ π = m → P f → Q (f ≫ G)) (e : Edge x y) :
    edgeFamily (e.map (sectionsPostcomposition hG hPQ)) = edgeFamily e ≫ G := by
  rw [edgeFamily, edgeFamily, ← uncurry_natural_right, Edge.map_edge, ← yonedaEquiv_symm_comp,
    Category.assoc, Category.assoc, sectionsPostcomposition, Subcomplex.lift_ι]

end Postcomposition

/-- Restriction along a map over the base restricts the transformation of an edge. -/
theorem edgeFamily_map_sectionsPrecomposition {n : N ⟶ B} {R : (N ⟶ E) → Prop} {F : M ⟶ N}
    (hF : F ≫ n = m) (hRP : ∀ G : N ⟶ E, G ≫ π = n → R G → P (F ≫ G))
    {u v : (sectionsWith π n R : SSet.{u}) _⦋0⦌} (e : Edge u v) :
    edgeFamily (e.map (sectionsPrecomposition (P := P) hF hRP)) = (F ▷ Δ[1]) ≫ edgeFamily e := by
  rw [edgeFamily, edgeFamily, Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc,
    sectionsPrecomposition_ι, ← Category.assoc, uncurry_pre_app]

/-- The two composites around the square of a transformation composed with a transformation of
maps over the base agree. -/
theorem homMk_comp_eq_of_transformation [InnerFibration π'] {η : E ⊗ Δ[1] ⟶ E'}
    (hη : η ≫ π' = fst E Δ[1] ≫ π) (e : Edge x y)
    {x₀ x₁ y₀ y₁ : (sectionsWith π' m Q : SSet.{u}) _⦋0⦌}
    {e₀ : Edge x₀ y₀} {e₁ : Edge x₁ y₁} {ηx : Edge x₀ x₁} {ηy : Edge y₀ y₁}
    (h₀ : edgeFamily e₀ = edgeFamily e ≫ ι₀ ≫ η) (h₁ : edgeFamily e₁ = edgeFamily e ≫ ι₁ ≫ η)
    (hx : edgeFamily ηx = ((homVertexEquiv M E).symm x.1 ▷ Δ[1]) ≫ η)
    (hy : edgeFamily ηy = ((homVertexEquiv M E).symm y.1 ▷ Δ[1]) ≫ η) :
    HomotopyCategory.homMk e₀.toTruncated ≫ HomotopyCategory.homMk ηy.toTruncated =
      HomotopyCategory.homMk ηx.toTruncated ≫ HomotopyCategory.homMk e₁.toTruncated := by
  let p₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let p₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let q : Edge p₀ p₁ := Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
    ((yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl))
    ((yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl))
  let G : M ⊗ (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ E' := (α_ _ _ _).inv ≫ (edgeFamily e ▷ Δ[1]) ≫ η
  have hG : G ≫ π' = fst _ _ ≫ m := by
    simp only [G, Category.assoc, hη, whiskerRight_fst_assoc, edgeFamily_comp]
    simp only [← Category.assoc]
    refine congrArg (· ≫ m) ?_
    simp
  -- the values of the square at its four corners
  have hend : ∀ (i j : Fin 2),
      lift (𝟙 M) (SSet.const ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) ≫ G =
      (lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ edgeFamily e) ≫
        lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ η := fun i j => by
    simp only [G, ← Category.assoc]
    refine congrArg (· ≫ η) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, whiskerRight_fst]
      simp only [← Category.assoc]
      refine congrArg (· ≫ edgeFamily e) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        (simp <;> rfl)
    · simp
      rfl
  have hval : ∀ v : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌, Q (lift (𝟙 M) (SSet.const v) ≫ G) := by
    rintro ⟨a, b⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    rw [hend]
    revert i j
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · have := (sectionsWith_vertex x₀).2
      rwa [← ι₀_edgeFamily e₀, h₀, ← Category.assoc] at this
    · have := (sectionsWith_vertex x₁).2
      rwa [← ι₀_edgeFamily e₁, h₁, ← Category.assoc] at this
    · have := (sectionsWith_vertex y₀).2
      rwa [← ι₁_edgeFamily e₀, h₀, ← Category.assoc] at this
    · have := (sectionsWith_vertex y₁).2
      rwa [← ι₁_edgeFamily e₁, h₁, ← Category.assoc] at this
  obtain ⟨g, hg⟩ := exists_hom_sectionsWith (P := Q) G hG hval
  have hvert : ∀ (i j : Fin 2) (w : (sectionsWith π' m Q : SSet.{u}) _⦋0⦌),
      (lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ edgeFamily e) ≫
          lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ η =
        (homVertexEquiv M E').symm w.1 →
      w = g.app _ (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) := fun i j w hw => by
    refine Subtype.ext ((homVertexEquiv M E').symm.injective ?_)
    rw [← hw, ← hend i j, ← hg]
    exact lift_const_uncurry_ι g _
  obtain rfl := hvert 0 0 x₀ (by rw [← ι₀_edgeFamily e₀, h₀, Category.assoc]; rfl)
  obtain rfl := hvert 0 1 x₁ (by rw [← ι₀_edgeFamily e₁, h₁, Category.assoc]; rfl)
  obtain rfl := hvert 1 0 y₀ (by rw [← ι₁_edgeFamily e₀, h₀, Category.assoc]; rfl)
  obtain rfl := hvert 1 1 y₁ (by rw [← ι₁_edgeFamily e₁, h₁, Category.assoc]; rfl)
  have hedge : ∀ {a b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌} (r : Edge a b),
      edgeFamily (r.map g) = (M ◁ SSet.yonedaEquiv.symm r.edge) ≫ G := fun r => by
    rw [edgeFamily, Edge.map_edge, ← yonedaEquiv_symm_comp, Category.assoc, uncurry_natural_left,
      hg]
  have hconst : ∀ i : Fin 2,
      SSet.yonedaEquiv.symm (Edge.id (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)).edge =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := fun i =>
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map φ.op _) (Subsingleton.elim _ _)))
  have hq : SSet.yonedaEquiv.symm q.edge = 𝟙 _ := SSet.yonedaEquiv.symm_apply_apply _
  have hpair : ∀ {a a' b b' : (Δ[1] : SSet.{u}) _⦋0⦌} (r : Edge a a') (r' : Edge b b'),
      SSet.yonedaEquiv.symm (LocalizationExistence.pairEdge r r').edge =
        lift (SSet.yonedaEquiv.symm r.edge) (SSet.yonedaEquiv.symm r'.edge) := fun r r' => by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact Prod.ext (SSet.yonedaEquiv.apply_symm_apply _).symm
      (SSet.yonedaEquiv.apply_symm_apply _).symm
  have hfirst : ∀ i : Fin 2,
      (M ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ G =
        edgeFamily e ≫ lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ η := fun i => by
    simp only [G, ← Category.assoc]
    refine congrArg (· ≫ η) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, whiskerRight_fst]
      simp only [← Category.assoc]
      refine (congrArg (· ≫ edgeFamily e) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · simp
  have hsecond : ∀ i : Fin 2,
      (M ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1])) ≫ G =
        ((lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ edgeFamily e) ▷ Δ[1]) ≫ η :=
    fun i => by
    simp only [G, ← Category.assoc]
    refine congrArg (· ≫ η) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, whiskerRight_fst]
      simp only [← Category.assoc]
      refine congrArg (· ≫ edgeFamily e) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    · simp
  have hsq := LocalizationExistence.homMk_square g q q
  have hK : ∀ {a a' b b' : (Δ[1] : SSet.{u}) _⦋0⦌} (r : Edge a a') (r' : Edge b b')
      (f f' : (Δ[1] : SSet.{u}) ⟶ Δ[1]), SSet.yonedaEquiv.symm r.edge = f →
      SSet.yonedaEquiv.symm r'.edge = f' →
      edgeFamily ((LocalizationExistence.pairEdge r r').map g) = (M ◁ lift f f') ≫ G :=
    fun r r' f f' hf hf' => by
      refine (hedge _).trans (congrArg (fun φ => (M ◁ φ) ≫ G) ?_)
      rw [hpair, hf, hf']
  convert hsq using 3 <;> refine congrArg Edge.toTruncated (edgeFamily_ext ?_)
  · exact (h₀.trans (hfirst 0).symm).trans (hK q (Edge.id p₀) _ _ hq (hconst 0)).symm
  · refine (hy.trans ?_).trans (hK (Edge.id p₁) q _ _ (hconst 1) hq).symm
    rw [← ι₁_edgeFamily e]
    exact (hsecond 1).symm
  · refine (hx.trans ?_).trans (hK (Edge.id p₀) q _ _ (hconst 0) hq).symm
    rw [← ι₀_edgeFamily e]
    exact (hsecond 0).symm
  · exact (h₁.trans (hfirst 1).symm).trans (hK q (Edge.id p₁) _ _ hq (hconst 1)).symm

/-- Composites of sections are carried to composites by composition with a map over the base. -/
theorem homMk_comp_eq_of_comp [InnerFibration π] [InnerFibration π'] {G : E ⟶ E'}
    (hG : G ≫ π' = π) {z : (sectionsWith π m P : SSet.{u}) _⦋0⦌} {a : Edge x y} {b : Edge y z}
    {c : Edge x z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated)
    {x' y' z' : (sectionsWith π' m Q : SSet.{u}) _⦋0⦌} {a' : Edge x' y'} {b' : Edge y' z'}
    {c' : Edge x' z'} (ha : edgeFamily a' = edgeFamily a ≫ G)
    (hb : edgeFamily b' = edgeFamily b ≫ G) (hc : edgeFamily c' = edgeFamily c ≫ G) :
    HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated =
      HomotopyCategory.homMk c'.toTruncated := by
  obtain ⟨σ, hσ, h₂, h₀, h₁⟩ := exists_prism h
  exact homMk_comp_eq_of_prism (σ ≫ G) (by rw [Category.assoc, hG, hσ])
    (by rw [ha, ← h₂, Category.assoc]) (by rw [hb, ← h₀, Category.assoc])
    (by rw [hc, ← h₁, Category.assoc])

/-- Composites of sections are carried to composites by restriction along a map over the base. -/
theorem homMk_comp_eq_of_whiskerRight [InnerFibration π] {n : N ⟶ B} {R : (N ⟶ E) → Prop}
    {F : M ⟶ N} (hF : F ≫ n = m) {x' y' z' : (sectionsWith π n R : SSet.{u}) _⦋0⦌}
    {a' : Edge x' y'} {b' : Edge y' z'} {c' : Edge x' z'}
    (h : HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated =
      HomotopyCategory.homMk c'.toTruncated)
    {z : (sectionsWith π m P : SSet.{u}) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
    (ha : edgeFamily a = (F ▷ Δ[1]) ≫ edgeFamily a')
    (hb : edgeFamily b = (F ▷ Δ[1]) ≫ edgeFamily b')
    (hc : edgeFamily c = (F ▷ Δ[1]) ≫ edgeFamily c') :
    HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated := by
  obtain ⟨σ, hσ, h₂, h₀, h₁⟩ := exists_prism h
  exact homMk_comp_eq_of_prism ((F ▷ Δ[2]) ≫ σ)
    (by rw [Category.assoc, hσ, whiskerRight_fst_assoc, hF])
    (by rw [ha, ← h₂, whisker_exchange_assoc]) (by rw [hb, ← h₀, whisker_exchange_assoc])
    (by rw [hc, ← h₁, whisker_exchange_assoc])

end InfinityCat
