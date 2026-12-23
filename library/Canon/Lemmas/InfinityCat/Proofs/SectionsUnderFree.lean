import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.Proofs.SectionsUnderVertex
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Free sections from a section of coCartesian edges

Let `q : X ⟶ S` be an inner fibration of quasicategories and let `u` be a section of it that
sends every edge to a coCartesian one.  If `a` is an initial vertex of `S`, the values of `u`
receive a natural family of arrows from `u a` whose members are coCartesian, as `a` has an edge
to every vertex.  Pulled back along any `v : K ⟶ S` this is a section free on `u a`.

## Main results

* `InfinityCat.isCoCartesianEdge_component_end`: the component of a square at the end.
* `InfinityCat.altSlice.exists_section_of_isCoCartesianEdge`: the family of arrows.
* `InfinityCat.MarkedPair.sectionsUnder.exists_free`: free sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- If both ends of a homotopy carry an edge to coCartesian edges and the component at its source
is coCartesian, so is the component at its target. -/
theorem isCoCartesianEdge_component_end [Quasicategory S] (hq : InnerFibration q)
    (h : K ⊗ Δ[1] ⟶ X) (e : K _⦋1⦌) (h₀ : IsCoCartesianEdge q ((ι₀ ≫ h).app _ e))
    (h₁ : IsCoCartesianEdge q ((ι₁ ≫ h).app _ e))
    (hs : IsCoCartesianEdge q (homotopyEdge h (K.δ 1 e)).edge) :
    IsCoCartesianEdge q (homotopyEdge h (K.δ 0 e)).edge := by
  let i : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  let t₁ : X _⦋2⦌ := h.app _ (K.σ 1 e, (Δ[1] : SSet.{u}).σ 0 i)
  let t₂ : X _⦋2⦌ := h.app _ (K.σ 0 e, (Δ[1] : SSet.{u}).σ 1 i)
  have hδ : ∀ (j : Fin 3) (a : K _⦋2⦌) (b : (Δ[1] : SSet.{u}) _⦋2⦌),
      X.δ j (h.app _ (a, b)) = h.app _ (K.δ j a, (Δ[1] : SSet.{u}).δ j b) := fun j a b =>
    (δ_naturality_apply h j ((a, b) : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
  have hsame : X.δ 1 t₁ = X.δ 1 t₂ := by
    rw [hδ, hδ]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_self_apply (1 : Fin 2) e).trans (δ_comp_σ_succ_apply (0 : Fin 2) e).symm
    · exact (δ_comp_σ_succ_apply (0 : Fin 2) i).trans (δ_comp_σ_self_apply (1 : Fin 2) i).symm
  have d₂ : IsCoCartesianEdge q (X.δ 1 t₂) := by
    refine IsCoCartesianEdge.long_of_triangle hq t₂ ?_ ?_
    · refine cast (congrArg (IsCoCartesianEdge q) (Eq.symm ((hδ 2 _ _).trans ?_))) hs
      refine congrArg (h.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) e
      · exact δ_comp_σ_succ_apply (1 : Fin 2) i
    · refine cast (congrArg (IsCoCartesianEdge q) (Eq.symm ((hδ 0 _ _).trans ?_))) h₁
      refine congrArg (h.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_self_apply (0 : Fin 2) e
      · apply SSet.stdSimplex.ext
        intro l
        fin_cases l <;> rfl
  refine cast (congrArg (IsCoCartesianEdge q) ((hδ 0 _ _).trans ?_))
    (IsCoCartesianEdge.second_of_triangle hq t₁ ?_ (hsame ▸ d₂))
  · refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom
        (SimplicialObject.δ_comp_σ_of_le K (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) e
    · exact δ_comp_σ_self_apply (0 : Fin 2) i
  · refine cast (congrArg (IsCoCartesianEdge q) (Eq.symm ((hδ 2 _ _).trans ?_))) h₀
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact δ_comp_σ_succ_apply (1 : Fin 2) e
    · apply SSet.stdSimplex.ext
      intro l
      fin_cases l <;> rfl

variable [Quasicategory X] [Quasicategory S] [InnerFibration q]

/-- A section of coCartesian edges receives a family of coCartesian arrows from its value at an
initial vertex. -/
theorem altSlice.exists_section_of_isCoCartesianEdge (u : S ⟶ X)
    (hue : ∀ e : S _⦋1⦌, IsCoCartesianEdge q (u.app _ e)) {a : S _⦋0⦌}
    (ha : IsStronglyInitial a) {c : X _⦋0⦌} (hc : u.app _ a = c) :
    ∃ η : S ⟶ altSlice (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X),
      η ≫ altSlice.forget _ = u ∧
        ∀ x : S _⦋0⦌, IsCoCartesianEdge q
          (homotopyEdge (altSlice.pointCylinder c) (η.app _ x)).edge := by
  have hq : InnerFibration q := inferInstance
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨F, hF⟩ := altSlice.exists_map_of_cylinder c
    (SSet.const c : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) (comp_const _ _)
  have hFf : F ≫ altSlice.forget _ = SSet.const c := by
    have h := ι₁ ≫= hF
    rwa [ι₁_comp_assoc, altSlice.ι₁_pointCylinder, comp_const] at h
  obtain ⟨η, hη, hηa⟩ := leftFibrations.exists_map_of_isStronglyInitial
    (altSlice.leftFibrations_forget (SSet.const c : (Δ[0] : SSet.{u}) ⟶ X)) u ha (F.app _ pt)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hFf _) pt).trans
      ((InitialVertex.const_app_zero c pt).trans hc.symm))
  refine ⟨η, hη, fun x => ?_⟩
  obtain ⟨e⟩ := ha.nonempty_edge x
  let h : S ⊗ Δ[1] ⟶ X := η ▷ Δ[1] ≫ altSlice.pointCylinder c
  have hedge : ∀ y : S _⦋0⦌, (homotopyEdge h y).edge =
      (homotopyEdge (altSlice.pointCylinder c) (η.app _ y)).edge := fun y => by
    refine congrArg ((altSlice.pointCylinder c).app _) (Prod.ext ?_ rfl)
    exact σ_naturality_apply η 0 y
  have h₀ : ι₀ ≫ h = SSet.const c :=
    (ι₀_comp_assoc _ _).trans ((congrArg (η ≫ ·) (altSlice.ι₀_pointCylinder _)).trans
      (comp_const _ _))
  have h₁ : ι₁ ≫ h = u :=
    (ι₁_comp_assoc _ _).trans ((congrArg (η ≫ ·) (altSlice.ι₁_pointCylinder _)).trans hη)
  have key := isCoCartesianEdge_component_end hq h e.edge ?_ ?_ ?_
  · rwa [e.tgt_eq, hedge] at key
  · rw [h₀, const_app_one]
    exact isCoCartesianEdge_σ hq c
  · rw [h₁]
    exact hue _
  · rw [e.src_eq, hedge, hηa]
    have hp := ConcreteCategory.congr_hom (NatTrans.congr_app hF _)
      (((Δ[0] : SSet.{u}).σ 0 pt, SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((Δ[0] : SSet.{u}) ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    refine cast (congrArg (IsCoCartesianEdge q) ?_) (isCoCartesianEdge_σ hq c)
    refine ((const_app_one c _).symm.trans hp.symm).trans ?_
    exact congrArg ((altSlice.pointCylinder c).app _) (Prod.ext (σ_naturality_apply F 0 pt) rfl)

/-- **Free sections**: pulled back along `v`, a section of coCartesian edges is free on its value
at an initial vertex. -/
theorem MarkedPair.sectionsUnder.exists_free (u : S ⟶ X) (hu : u ≫ q = 𝟙 S)
    (hue : ∀ e : S _⦋1⦌, IsCoCartesianEdge q (u.app _ e)) {a : S _⦋0⦌}
    (ha : IsStronglyInitial a) {c : X _⦋0⦌} (hc : u.app _ a = c) (v : K ⟶ S) :
    ∃ y : (sectionsUnder q c v) _⦋0⦌, ∀ x : K _⦋0⦌, IsCoCartesianEdge q
      (homotopyEdge (altSlice.pointCylinder c) ((family q c v).app _ (x, y))).edge := by
  obtain ⟨η, hη, hηe⟩ := altSlice.exists_section_of_isCoCartesianEdge u hue ha hc
  obtain ⟨b, hb⟩ := exists_hom_sectionsAt (q := q) (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (fst K (Δ[0] : SSet.{u}) ≫ v ≫ u)
    (by rw [Category.assoc, Category.assoc, hu, Category.comp_id, baseAt_fst])
    (fun e _ => hue (v.app _ e))
  obtain ⟨g, -, hg⟩ := exists_lift (q := q) (c := c) b (fst K (Δ[0] : SSet.{u}) ≫ v ≫ η)
    (by rw [Category.assoc, Category.assoc, hη, hb])
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨g.app _ pt, fun x => ?_⟩
  have hgx : (family q c v).app _ ((x, g.app _ pt) : (K ⊗ sectionsUnder q c v : SSet.{u}) _⦋0⦌) =
      η.app _ (v.app _ x) := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌))
      ((x, pt) : (K ⊗ (Δ[0] : SSet.{u}) : SSet.{u}) _⦋0⦌)
    simp only [NatTrans.comp_app] at h
    exact h
  rw [hgx]
  exact hηe _

end InfinityCat

end
