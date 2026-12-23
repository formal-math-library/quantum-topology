import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents
import Canon.Lemmas.InfinityCat.GenerationDetects.InitialRetract
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Vertices of a left fibration with a strongly initial vertex

Let `π : T ⟶ C` be a left fibration over a quasicategory with a strongly initial vertex `c` over
`y`.  A vertex of `T` over `z` has a class, a morphism `y ⟶ z` of the homotopy category, given by
the image of an edge out of `c`.  Every morphism is a class, two vertices over `z` have the same
class exactly when an edge over the identity joins them, and maps over `C` multiply classes by
the class of the image of `c`.  For slices under diagrams these classes are the morphisms out of
the colimit that cocones give.

## Main definitions and results

* `InfinityCat.LeftClass.cls`: the class of a vertex.
* `InfinityCat.LeftClass.exists_cls_eq`: every morphism is a class.
* `InfinityCat.LeftClass.exists_edge_of_cls_eq`: equal classes are joined over the identity.
* `InfinityCat.LeftClass.cls_map`: maps over the base.
* `InfinityCat.LeftClass.exists_section`: sections through a vertex over an initial object.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.LeftClass

variable {C : SSet.{u}}

/-- A vertex as an object of the homotopy category. -/
abbrev hoObj (x : C _⦋0⦌) : ((truncation 2).obj C).HomotopyCategory :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x

variable [Quasicategory C] {T : SSet.{u}} {π : T ⟶ C} {c : T _⦋0⦌}

/-- The class of a vertex over `z`: the image of an edge to it out of the strongly initial
vertex. -/
noncomputable def cls (hc : IsStronglyInitial c) {t : T _⦋0⦌} {z : C _⦋0⦌}
    (ht : π.app _ t = z) : hoObj (π.app _ c) ⟶ hoObj z :=
  edgeClass (((hc.nonempty_edge t).some.map π).ofEq rfl ht)

omit [Quasicategory C] in
/-- Two edges out of a strongly initial vertex to one vertex are homotopic. -/
theorem nonempty_compStruct_id (hc : IsStronglyInitial c) {t : T _⦋0⦌} (e e' : Edge c t) :
    Nonempty (Edge.CompStruct e (Edge.id t) e') := by
  obtain ⟨σ, hσ, hext⟩ := exists_boundary_two e (Edge.id t) e'
  exact hext.1 (hc 1 σ hσ)

omit [Quasicategory C] in
/-- The class of a vertex is read off any edge to it out of the strongly initial vertex. -/
theorem cls_eq (hc : IsStronglyInitial c) {t : T _⦋0⦌} {z : C _⦋0⦌} (ht : π.app _ t = z)
    (e : Edge c t) : cls hc ht = edgeClass ((e.map π).ofEq rfl ht) := by
  subst ht
  obtain ⟨s⟩ := nonempty_compStruct_id hc (hc.nonempty_edge t).some e
  have h := Truncated.HomotopyCategory.homMk_comp_homMk (s.map π).toTruncated
  rw [Edge.map_id] at h
  refine Eq.trans ?_ h
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm

omit [Quasicategory C] in
/-- The class of the strongly initial vertex is the identity. -/
theorem cls_self (hc : IsStronglyInitial c) : cls (π := π) hc rfl = 𝟙 (hoObj (π.app _ c)) := by
  rw [cls_eq hc rfl (Edge.id c)]
  rw [Edge.map_id]
  exact Truncated.HomotopyCategory.homMk_id _

/-- Along an edge the class is composed with the image of the edge. -/
theorem cls_comp (hπ : leftFibrations π) (hc : IsStronglyInitial c) {t t' : T _⦋0⦌}
    {z z' : C _⦋0⦌} (ht : π.app _ t = z) (ht' : π.app _ t' = z') (e : Edge t t') (f : Edge z z')
    (he : π.app _ e.edge = f.edge) : cls hc ht' = cls hc ht ≫ edgeClass f := by
  have := hπ.innerFibration
  have : Quasicategory T := quasicategory_of_innerFibration π
  obtain ⟨e'', he''⟩ := TwoCells.exists_homMk_eq
    (edgeClass (hc.nonempty_edge t).some ≫ edgeClass e)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ e'').2 he''.symm
  subst ht ht'
  obtain rfl : e.map π = f := Edge.ext he
  rw [cls_eq hc rfl e'']
  exact (Truncated.HomotopyCategory.homMk_comp_homMk (s.map π).toTruncated).symm

omit [Quasicategory C] in
/-- A vertex moves along an edge of the base out of its image. -/
theorem exists_edge_from (hπ : leftFibrations π) {t : T _⦋0⦌} {z z' : C _⦋0⦌}
    (ht : π.app _ t = z) (f : Edge z z') :
    ∃ (t' : T _⦋0⦌) (_ : π.app _ t' = z') (e : Edge t t'), π.app _ e.edge = f.edge := by
  have := hπ _ (leftHornInclusions.intro (n := 0) (0 : Fin 2) (by decide))
  have sq : CommSq ((Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const t)
      (Λ[1, (0 : Fin 2)] : (Δ[1] : SSet.{u}).Subcomplex).ι π (yonedaEquiv.symm f.edge) :=
    ⟨horn.hom_ext' fun j hj ↦ by
      obtain rfl : j = 1 := by fin_cases j <;> simp_all
      rw [horn.ι_ι_assoc, Category.assoc, const_comp, comp_const, comp_const]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, f.src_eq, ht]⟩
  have hg : T.δ 1 (yonedaEquiv sq.lift) = t := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι (0 : Fin 2) 1 (by decide), Category.assoc,
      sq.fac_left, comp_const, comp_const, yonedaEquiv_const]
  have hg' : π.app _ (yonedaEquiv sq.lift) = f.edge := by
    rw [← yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  refine ⟨T.δ 0 (yonedaEquiv sq.lift), ?_, Edge.mk _ hg rfl, hg'⟩
  exact ((δ_naturality_apply π 0 _).trans (congrArg (C.δ 0) hg')).trans f.tgt_eq

/-- Every morphism out of the image of the strongly initial vertex is a class. -/
theorem exists_cls_eq (hπ : leftFibrations π) (hc : IsStronglyInitial c) {z : C _⦋0⦌}
    (f : hoObj (π.app _ c) ⟶ hoObj z) :
    ∃ (t : T _⦋0⦌) (ht : π.app _ t = z), cls hc ht = f := by
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨t, ht, e, he⟩ := exists_edge_from hπ rfl g
  exact ⟨t, ht, by rw [cls_comp hπ hc rfl ht e g he, cls_self, Category.id_comp]⟩

/-- Vertices over one point with the same class are joined by an edge over its identity. -/
theorem exists_edge_of_cls_eq (hπ : leftFibrations π) (hc : IsStronglyInitial c) {t t' : T _⦋0⦌}
    {z : C _⦋0⦌} (ht : π.app _ t = z) (ht' : π.app _ t' = z) (h : cls hc ht = cls hc ht') :
    ∃ e : Edge t t', π.app _ e.edge = (Edge.id z).edge := by
  let e₀ := (hc.nonempty_edge t).some
  let e₁ := (hc.nonempty_edge t').some
  rw [cls_eq hc ht e₀, cls_eq hc ht' e₁] at h
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff ((e₀.map π).ofEq rfl ht) (Edge.id z)
    ((e₁.map π).ofEq rfl ht')).2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans h))
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hπ.exists_triangle e₀.edge e₁.edge s.simplex
    (e₀.src_eq.trans e₁.src_eq.symm) s.d₂ s.d₁
  refine ⟨Edge.mk (T.δ 0 τ) ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (T.δ 0) hτ₂).trans e₀.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (T.δ 0) hτ₁).trans e₁.tgt_eq)
  · exact ((δ_naturality_apply π 0 τ).trans (congrArg (C.δ 0) hτ)).trans s.d₀

/-- An edge over an identity does not change the class. -/
theorem cls_eq_of_edge (hπ : leftFibrations π) (hc : IsStronglyInitial c) {t t' : T _⦋0⦌}
    {z : C _⦋0⦌} (ht : π.app _ t = z) (ht' : π.app _ t' = z) (e : Edge t t')
    (he : π.app _ e.edge = (Edge.id z).edge) : cls hc ht = cls hc ht' := by
  rw [cls_comp hπ hc ht ht' e (Edge.id z) he]
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm

/-- A map over the base composes classes with the class of the image of the strongly initial
vertex. -/
theorem cls_map {T' : SSet.{u}} {π' : T' ⟶ C} {c' : T' _⦋0⦌} (hπ' : leftFibrations π')
    (hc : IsStronglyInitial c) (hc' : IsStronglyInitial c') (φ : T ⟶ T') (hφ : φ ≫ π' = π)
    {t : T _⦋0⦌} {z : C _⦋0⦌} (ht : π.app _ t = z) (hφc : π'.app _ (φ.app _ c) = π.app _ c)
    (hφt : π'.app _ (φ.app _ t) = z) :
    cls hc' hφt = cls hc' hφc ≫ cls hc ht :=
  cls_comp hπ' hc' hφc hφt ((hc.nonempty_edge t).some.map φ) _
    (congrArg (fun ψ : T ⟶ C => ψ.app _ (hc.nonempty_edge t).some.edge) hφ)

omit [Quasicategory C] in
/-- A map over the base keeps the point below a vertex. -/
theorem app_map {T' : SSet.{u}} {π' : T' ⟶ C} (φ : T ⟶ T') (hφ : φ ≫ π' = π) (t : T _⦋0⦌) :
    π'.app _ (φ.app _ t) = π.app _ t :=
  congrArg (fun ψ : T ⟶ C => ψ.app _ t) hφ

/-- A section over a base with a zero object has zero classes. -/
theorem cls_section [Limits.HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]
    (hπ : leftFibrations π) (hc : IsStronglyInitial c) (σ : C ⟶ T) (hσ : σ ≫ π = 𝟙 C)
    {o : C _⦋0⦌} (ho : IsStronglyInitial o) (ho' : Limits.IsZero (hoObj o)) (z : C _⦋0⦌)
    (hz : π.app _ (σ.app _ z) = z) : cls hc hz = 0 := by
  have hσo : π.app _ (σ.app _ o) = o := congrArg (fun ψ : C ⟶ C => ψ.app _ o) hσ
  rw [cls_comp hπ hc hσo hz ((ho.nonempty_edge z).some.map σ) (ho.nonempty_edge z).some
    (congrArg (fun ψ : C ⟶ C => ψ.app _ (ho.nonempty_edge z).some.edge) hσ),
    ho'.eq_of_tgt (cls hc hσo) 0, Limits.zero_comp]

omit [Quasicategory C] in
/-- A left fibration has a section through each vertex over a strongly initial vertex of the
base. -/
theorem exists_section (hπ : leftFibrations π) {o : C _⦋0⦌} (ho : IsStronglyInitial o)
    {t : T _⦋0⦌} (ht : π.app _ t = o) : ∃ σ : C ⟶ T, σ ≫ π = 𝟙 C ∧ σ.app _ o = t := by
  obtain ⟨h, h₀, h₁, hs⟩ := ho.exists_contraction
  obtain ⟨L, -, -, hσ, hσo⟩ :=
    exists_map_of_contraction (π := 𝟙 C) hπ (s := o) (m := t) ht.symm h h₀ h₁ hs
  exact ⟨_, hσ, hσo⟩

end InfinityCat.LeftClass
