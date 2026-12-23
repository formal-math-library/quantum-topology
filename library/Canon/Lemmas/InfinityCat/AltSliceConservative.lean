import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# An edge under a colimit cocone that is invertible at the apex is invertible

In the slice of a quasicategory under a diagram, squares over invertible edges of the ambient
quasicategory lift from one end.  It follows that an edge out of a strongly initial vertex of
the slice is invertible as soon as its apex is, so that its target is strongly initial too: a
cocone whose comparison with a colimit cocone is invertible is a colimit cocone.

## Main results

* `InfinityCat.altSlice.exists_extension_over`: lifting along the projection of the slice.
* `InfinityCat.IsStronglyInitial.of_invertible_forget`: the target of an edge with invertible
  apex out of a strongly initial vertex is strongly initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

/-- An invertible edge of a quasicategory has an inverse. -/
theorem IsInvertibleEdge.nonempty_invStruct [Quasicategory C] {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) : Nonempty e.InvStruct := by
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := he
  obtain ⟨I⟩ := SSet.isInvertibleEdge_of_left_right e s t
  exact ⟨I.ofEq rfl⟩

namespace altSlice

variable [Quasicategory C] {p : K ⟶ C} {Z : SSet.{u}}

/-- A map to the slice on `(Λ[1, 1] ⊗ Z) ∪ (Δ[1] ⊗ A)` extends over `Δ[1] ⊗ Z` above a given
map to `C` whose edges over the vertices of `Z` are invertible. -/
theorem exists_extension_over (A : Z.Subcomplex)
    (f : (Subcomplex.unionProd Λ[1, 1] A : SSet.{u}) ⟶ altSlice p) (v : Δ[1] ⊗ Z ⟶ C)
    (hfv : f ≫ forget p = (Subcomplex.unionProd Λ[1, 1] A).ι ≫ v)
    (hv : ∀ x : (Δ[1] ⊗ Z : SSet.{u}) _⦋1⦌, stdSimplex.asOrderHom x.1 0 = 0 →
      stdSimplex.asOrderHom x.1 1 = 1 → (∃ z, x.2 = Z.σ 0 z) →
        Nonempty (Edge.mk' (v.app _ x)).InvStruct) :
    ∃ F : Δ[1] ⊗ Z ⟶ altSlice p,
      (Subcomplex.unionProd Λ[1, 1] A).ι ≫ F = f ∧ F ≫ forget p = v := by
  obtain ⟨G, w, hG₀, hG₁, rfl⟩ := exists_lift_eq f
  let U : (Δ[1] ⊗ Z).Subcomplex := Subcomplex.unionProd Λ[1, 1] A
  have hw : w = U.ι ≫ v := by
    rw [← hfv]
    ext d y
    exact (congrArg (w.app d) ((yonedaEquiv (n := d.unop)).apply_symm_apply y)).symm.trans
      (SSet.yonedaEquiv_comp ((yonedaEquiv (n := d.unop)).symm y) w).symm
  let S : (K ⊗ (Δ[1] ⊗ Z)).Subcomplex := U.preimage (snd _ _)
  let e : (S : SSet.{u}) ⟶ K ⊗ (U : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  obtain ⟨g, hg₀, hg₁, hgG⟩ := exists_glueEnds S ((e ▷ Δ[1]) ≫ G) (fst _ _ ≫ p) (snd _ _ ≫ v)
    (by rw [ι₀_comp_assoc, hG₀]; rfl) (by rw [ι₁_comp_assoc, hG₁, hw]; rfl)
  let X : SSet.{u} := (K ⊗ Z) ⊗ Δ[1]
  let B : X.Subcomplex := (A.preimage (snd K Z)).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let r : Δ[1] ⊗ X ⟶ (K ⊗ (Δ[1] ⊗ Z)) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _ ≫ snd _ _)
  have hr : Subcomplex.range ((Subcomplex.unionProd Λ[1, 1] B).ι ≫ r) ≤
      S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨⟨s, ⟨k, z⟩, t⟩, hy⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
    · rcases (Subcomplex.mem_unionProd_iff _ _ _).1 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h'))
    · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  have hB : ∀ x : X _⦋0⦌, x ∈ B.obj (op ⦋0⦌) := fun x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension hB (Subcomplex.lift _ hr ≫ g)
    fun m b _ hb x hx₀ hx₁ hx => by
    have ht : b.2 (Fin.last (m + 1)) = 1 := by
      by_contra h
      have h0 : ∀ i, b.2 i = 0 := fun i => by
        have hle : (b.2 i).val ≤ (b.2 (Fin.last (m + 1))).val :=
          Fin.le_def.1 ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i))
        have h' : (b.2 (Fin.last (m + 1))).val = 0 := by
          have := (b.2 (Fin.last (m + 1))).isLt
          rw [Fin.ext_iff] at h
          simp at h
          omega
        exact Fin.ext (by simp; omega)
      refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
      rw [show b.2 = endSimplex _ 0 from stdSimplex.ext _ _ fun i => h0 i]
      exact hends _ 0
    have ht' : (r.app _ x.1).2 = endSimplex _ 1 := by
      change x.1.2.2 = _
      rw [hx]
      exact stdSimplex.ext _ _ fun _ => ht
    have key : (Subcomplex.lift _ hr ≫ g).app _ x = v.app _ (x.1.1, x.1.2.1.2) :=
      hg₁ _ _ ht'
    rw [key]
    refine hv _ hx₀ hx₁ ⟨Z.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1.2, ?_⟩
    rw [hx]
    change Z.map _ b.1.2 = Z.map _ (Z.map _ b.1.2)
    rw [← Functor.map_comp_apply, ← op_comp]
    rfl
  let R : (K ⊗ (Δ[1] ⊗ Z)) ⊗ Δ[1] ⟶ Δ[1] ⊗ X :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
        (fst _ _ ≫ snd _ _ ≫ snd _ _)) (snd _ _))
  have hφ' : ∀ d (y : ((K ⊗ (Δ[1] ⊗ Z)) ⊗ Δ[1] : SSet.{u}).obj d)
      (hy : R.app d y ∈ (Subcomplex.unionProd Λ[1, 1] B).obj d)
      (hy' : y ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      (R ≫ φ).app d y = g.app d ⟨y, hy'⟩ := fun d y hy _ =>
    congrArg (fun ψ => ψ.app d ⟨R.app d y, hy⟩) hφ
  have hend : ∀ d (q : (K ⊗ (Δ[1] ⊗ Z) : SSet.{u}).obj d) (j : Fin 2),
      R.app d (q, endSimplex d j) ∈ (Subcomplex.unionProd Λ[1, 1] B).obj d ∧
        (q, endSimplex d j) ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
    fun d q j => ⟨(Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d j)))),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d j))⟩
  refine ⟨altSlice.lift (R ≫ φ) v ?_ ?_, ?_, ?_⟩
  · ext d q
    exact (hφ' d _ (hend d q 0).1 (hend d q 0).2).trans (hg₀ d _ rfl)
  · ext d q
    exact (hφ' d _ (hend d q 1).1 (hend d q 1).2).trans (hg₁ d _ rfl)
  · rw [comp_lift]
    congr 1
    · ext d ⟨⟨k, z⟩, t⟩
      have hz : (k, z.1) ∈ S.obj d := z.2
      have hm : R.app d ((k, z.1), t) ∈ (Subcomplex.unionProd Λ[1, 1] B).obj d := by
        refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
        rcases (Subcomplex.mem_unionProd_iff _ _ _).1 z.2 with h | h
        · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
        · exact Or.inr h
      exact (hφ' d ((k, z.1), t) hm ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz))).trans
        (hgG d _ hz)
    · exact hw.symm
  · ext d y
    exact (SSet.yonedaEquiv_comp ((yonedaEquiv (n := d.unop)).symm y) v).trans
      (congrArg (v.app d) ((yonedaEquiv (n := d.unop)).apply_symm_apply y))

end altSlice

section Square

variable {X : SSet.{u}}

/-- A constant map sends every edge to the degenerate edge. -/
theorem const_app_edge {Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋1⦌) :
    (SSet.const x : Y ⟶ X).app _ y = X.σ 0 x := by
  change X.map _ x = X.map _ x
  rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]

/-- The vertex `(i, j)` of the square. -/
noncomputable def squareVertex (i j : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The edge of the square from `(i, j)` to `(i', j')`. -/
noncomputable def squareEdge (i j i' j' : Fin 2) (hi : i ≤ i') (hj : j ≤ j') :
    Edge (squareVertex.{u} i j) (squareVertex i' j') :=
  Edge.mk ((stdSimplex.edge.{u} 1 i i' hi, stdSimplex.edge 1 j j' hj) :
      (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
    (Prod.ext (stdSimplex.ext _ _ fun a => by fin_cases a; rfl)
      (stdSimplex.ext _ _ fun a => by fin_cases a; rfl))
    (Prod.ext (stdSimplex.ext _ _ fun a => by fin_cases a; rfl)
      (stdSimplex.ext _ _ fun a => by fin_cases a; rfl))

/-- The two sides of the square through each of the other two vertices compose to the
diagonal. -/
noncomputable def squareComp (i j : Fin 2) :
    Edge.CompStruct (squareEdge.{u} 0 0 i j (Fin.zero_le _) (Fin.zero_le _))
      (squareEdge i j 1 1 (Fin.le_last _) (Fin.le_last _))
      (squareEdge 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)) :=
  Edge.CompStruct.mk
    ((stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _),
      stdSimplex.triangle 0 j 1 (Fin.zero_le _) (Fin.le_last _)) :
        (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋2⦌)
    (Prod.ext (stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))
    (Prod.ext (stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))
    (Prod.ext (stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
      (stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl))

open Truncated in
/-- In a square with degenerate edges at the first vertex of one side and along the other end,
the two remaining edges compose to the identity in the homotopy category. -/
theorem homMk_comp_homMk_of_square [Quasicategory X] (φ : Δ[1] ⊗ Δ[1] ⟶ X) {x y : X _⦋0⦌}
    (e : Edge y x) (h₀₀ : φ.app _ (squareVertex 0 0) = x)
    (h₀₁ : φ.app _ (squareVertex 0 1) = y)
    (h₀ : φ.app _ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge = X.σ 0 x)
    (h₁ : φ.app _ (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).edge = X.σ 0 x)
    (he : φ.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge = e.edge) :
    ∃ l : Edge x y, HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      𝟙 _ := by
  let l : Edge x y := ((squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).map φ).ofEq h₀₀ h₀₁
  have h₁₁ : φ.app _ (squareVertex 1 1) = x := by
    have := congrArg (X.δ 0) he
    rw [e.tgt_eq, ← SSet.δ_naturality_apply, SSet.Edge.tgt_eq] at this
    exact this
  let d : Edge x x := ((squareEdge 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)).map φ).ofEq h₀₀ h₁₁
  have s : SSet.Edge.CompStruct (SSet.Edge.id x) (SSet.Edge.id x) d :=
    ((squareComp.{u} 1 0).map φ).ofEq h₀ h₁ rfl
  have t : SSet.Edge.CompStruct l e d := ((squareComp.{u} 0 1).map φ).ofEq rfl he rfl
  refine ⟨l, (HomotopyCategory.homMk_comp_homMk t.toTruncated).trans ?_⟩
  rw [← HomotopyCategory.homMk_comp_homMk s.toTruncated]
  have hid := HomotopyCategory.homMk_id (V := (truncation 2).obj X) x
  exact (congrArg (fun a => a ≫ _) hid).trans ((Category.id_comp _).trans hid)

end Square

open Truncated in
/-- In the slice of a quasicategory under a diagram an edge out of a strongly initial vertex
whose apex is invertible has a strongly initial target. -/
theorem IsStronglyInitial.of_invertible_forget [Quasicategory C] {p : K ⟶ C}
    {h c : (altSlice p) _⦋0⦌} (hh : IsStronglyInitial h) (e : Edge h c)
    (he : IsInvertibleEdge (e.map (altSlice.forget p))) : IsStronglyInitial c := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  let one : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have he₁ : (SSet.yonedaEquiv.symm e.edge).app _ one = c := by
    refine Eq.trans ?_ e.tgt_eq
    refine congrArg ((altSlice p).map · e.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j => ?_))))
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    rfl
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex)
    (SSet.const c) (SSet.const c) (SSet.yonedaEquiv.symm e.edge)
    ((comp_const _ _).trans (comp_const _ _).symm) (by
      rw [comp_const, horn_one_one_ι, const_comp]
      exact congrArg SSet.const he₁.symm)
  have hmem : ∀ (x : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌) (i : Fin 2), (∀ a, x.2 a = i) →
      x ∈ (Subcomplex.unionProd Λ[1, 1] ∂Δ[1]).obj (op ⦋1⦌) := fun x i hi =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by
      rw [show x.2 = endSimplex _ i from stdSimplex.ext _ _ hi]
      exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hid : ∀ x : (Δ[1] : SSet.{u}) _⦋1⦌, x 0 = 0 → x 1 = 1 →
      x = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := fun x h₀ h₁ =>
    stdSimplex.ext _ _ fun a => by fin_cases a <;> [exact h₀; exact h₁]
  have hedge : ∀ (x : (Subcomplex.unionProd Λ[1, 1] ∂Δ[1] : SSet.{u}) _⦋1⦌) (i : Fin 2),
      stdSimplex.asOrderHom x.1.1 0 = 0 → stdSimplex.asOrderHom x.1.1 1 = 1 →
      (∀ a, x.1.2 a = i) →
        Nonempty (Edge.mk' ((f ≫ altSlice.forget p).app _ x)).InvStruct := by
    intro x i hx₀ hx₁ hi
    have hend : x.1.2 = endSimplex _ i := stdSimplex.ext _ _ hi
    have hxid : x.1.1 = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := hid _ hx₀ hx₁
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · exact ⟨(SSet.Edge.InvStruct.invStructId ((altSlice.forget p).app _ c)).ofEq
        ((σ_naturality_apply (altSlice.forget p) 0 c).symm.trans (congrArg
          ((altSlice.forget p).app _) ((hf₀ _ _ hend).trans (const_app_edge c _)).symm))⟩
    · exact ⟨I.ofEq (congrArg ((altSlice.forget p).app _) (((hf₁ _ _ hend).trans
        (congrArg ((SSet.yonedaEquiv.symm e.edge).app _) hxid)).trans
          (SSet.yonedaEquiv.apply_symm_apply e.edge)).symm)⟩
  obtain ⟨v, hv⟩ := EdgeExtension.exists_extension (X := Δ[1]) (A := ∂Δ[1])
    (fun _ => by simp [boundary_obj_eq_univ]) (f ≫ altSlice.forget p)
    fun m b _ hb x hx₀ hx₁ hx => by
      refine hedge x 1 hx₀ hx₁ fun a => ?_
      have hlast : b (Fin.last (m + 1)) = 1 := by
        by_contra h
        refine hb ?_
        rw [show b = endSimplex _ 0 from stdSimplex.ext _ _ fun j => Fin.ext (by
          have hle := Fin.le_def.1 ((stdSimplex.asOrderHom b).monotone (Fin.le_last j))
          have := (b (Fin.last (m + 1))).isLt
          rw [Fin.ext_iff] at h
          change (b j).val = 0
          simp at h
          change (b j).val ≤ (b (Fin.last (m + 1))).val at hle
          omega)]
        exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
      rw [hx]
      exact hlast
  obtain ⟨φ, hφ, -⟩ := altSlice.exists_extension_over (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) f v
    hv.symm fun x hx₀ hx₁ ⟨z, hz⟩ => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      have hi : ∀ a, x.2 a = i := fun a => by rw [hz]; rfl
      have := hedge ⟨x, hmem x i hi⟩ i hx₀ hx₁ hi
      rwa [← hv] at this
  have hon : ∀ d (y : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj d)
      (hy : y ∈ (Subcomplex.unionProd Λ[1, 1] ∂Δ[1]).obj d), φ.app d y = f.app d ⟨y, hy⟩ :=
    fun d y hy => congrArg (fun ψ => ψ.app d ⟨y, hy⟩) hφ
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  have hbot : ∀ (d : SimplexCategoryᵒᵖ) (y : (Δ[1] : SSet.{u}).obj d),
      φ.app d (y, endSimplex d 0) = (SSet.const c : (Δ[1] : SSet.{u}) ⟶ _).app d y := fun d y =>
    (hon d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 0)))).trans (hf₀ d _ rfl)
  have htop : ∀ (d : SimplexCategoryᵒᵖ) (y : (Δ[1] : SSet.{u}).obj d),
      φ.app d (y, endSimplex d 1) = (SSet.yonedaEquiv.symm e.edge).app d y := fun d y =>
    (hon d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 1)))).trans (hf₁ d _ rfl)
  have hend : ∀ (i : Fin 2) (d : ℕ) (y : (Δ[1] : SSet.{u}) _⦋d⦌), (∀ a, y a = i) →
      y = endSimplex _ i := fun i d y hy => stdSimplex.ext _ _ hy
  obtain ⟨l, hl⟩ := homMk_comp_homMk_of_square φ e
    (by rw [squareVertex, hend 0 0 (stdSimplex.obj₀Equiv.symm 0) fun a => rfl, hbot]
        exact const_app_vertex _ _)
    (by rw [squareVertex, hend 1 0 (stdSimplex.obj₀Equiv.symm 1) fun a => rfl, htop]
        refine Eq.trans ?_ e.src_eq
        refine congrArg ((altSlice p).map · e.edge) (Quiver.Hom.unop_inj
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))))
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        rfl)
    ((congrArg (φ.app _) (Prod.ext rfl
        (hend 0 1 _ (fun a => by fin_cases a <;> rfl)) :
          (squareEdge.{u} 0 0 1 0 (Fin.zero_le _) le_rfl).edge =
            ((stdSimplex.edge 1 0 1 (Fin.zero_le _), endSimplex _ 0) :
              (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌))).trans ((hbot _ _).trans (const_app_edge c _)))
    (by
      have h' : stdSimplex.edge.{u} 1 1 1 le_rfl ∈
          (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
        rw [hend 1 1 (stdSimplex.edge 1 1 1 le_rfl) fun a => by fin_cases a <;> rfl]
        refine (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).map _ ?_
        rw [mem_horn_iff_notMem_range]
        exact ⟨0, by decide, fun ⟨j, hj⟩ => absurd hj (show (1 : Fin 2) ≠ 0 by decide)⟩
      exact ((hon _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h'))).trans
        (hfG _ _ h')).trans (const_app_edge c _))
    (by
      change φ.app _ (stdSimplex.edge.{u} 1 0 1 _, stdSimplex.edge 1 1 1 _) = _
      rw [hend 1 1 (stdSimplex.edge 1 1 1 le_rfl) (fun a => by fin_cases a <;> rfl), htop,
        hid (stdSimplex.edge 1 0 1 (Fin.zero_le _)) rfl rfl]
      exact SSet.yonedaEquiv.apply_symm_apply e.edge)
  obtain ⟨σ, hσ₀, hσ⟩ := exists_boundary_two e l (SSet.Edge.id h)
  obtain ⟨s⟩ := hσ.1 (hh 1 σ hσ₀)
  have hiso : IsIso (HomotopyCategory.homMk e.toTruncated) :=
    ⟨HomotopyCategory.homMk l.toTruncated,
      (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _), hl⟩
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk e hiso
  exact hh.of_invStruct J

/-- From a colimit cocone to any cocone on the same diagram there is an edge in the slice: the
map out of the colimit. -/
theorem IsColimitCocone.exists_edge_coconeVertexOf {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌}
    (hh : IsColimitCocone h a) (hc : ι₀ ≫ c = ι₀ ≫ h) (hb : ι₁ ≫ c = SSet.const b) :
    ∃ ha : ι₁ ≫ h = SSet.const a,
      Nonempty (Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb)) := by
  obtain ⟨ha, hs⟩ := hh
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one (altSlice.coconeVertex h a ha)
    (altSlice.coconeVertexOf c b hc hb)
  obtain ⟨e⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ σ₀)
  rw [σ₀, σ₁] at e
  exact ⟨ha, ⟨e⟩⟩

/-- **A cocone compared with a colimit cocone.**  In a quasicategory, a cocone on the diagram of
a colimit cocone is a colimit cocone exactly when a map out of the colimit to its vertex that
commutes with the cocones is invertible. -/
theorem IsColimitCocone.iff_isInvertibleEdge [Quasicategory C] {h c : K ⊗ Δ[1] ⟶ C}
    {a b : C _⦋0⦌} (hh : IsColimitCocone h a) (ha : ι₁ ≫ h = SSet.const a)
    (hc : ι₀ ≫ c = ι₀ ≫ h) (hb : ι₁ ≫ c = SSet.const b)
    (e : Edge (altSlice.coconeVertex h a ha) (altSlice.coconeVertexOf c b hc hb)) :
    IsColimitCocone c b ↔ IsInvertibleEdge (e.map (altSlice.forget (ι₀ ≫ h))) := by
  obtain ⟨_, hs⟩ := id hh
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf c b hc hb]
  exact ⟨fun hs' => (hs.isInvertibleEdge hs' e).map _, fun hi => hs.of_invertible_forget e hi⟩

end InfinityCat
