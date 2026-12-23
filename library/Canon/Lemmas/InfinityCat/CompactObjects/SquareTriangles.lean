import Canon.Lemmas.InfinityCat.OverSliceSquare

/-!
# Families of squares and tetrahedra

A family of squares in a simplicial set is the same as two families of triangles with the same
diagonal.  In a quasicategory a family of tetrahedra, two of whose faces are degenerate on one
edge, extends from either of the other faces, relative to a simplicial subset.

## Main results

* `InfinityCat.exists_square`, `InfinityCat.square_hom_ext`: squares and pairs of triangles.
* `InfinityCat.exists_tetrahedron`: the tetrahedra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {T C : SSet.{u}}

/-- The triangle of the square on the side where the first coordinate is the greater one. -/
noncomputable def lowerTriangle (T : SSet.{u}) : T ⊗ Δ[2] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1)))
    (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 0))

/-- The triangle of the square on the side where the second coordinate is the greater one. -/
noncomputable def upperTriangle (T : SSet.{u}) : T ⊗ Δ[2] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 1)))
    (snd _ _ ≫ stdSimplex.map (SimplexCategory.σ 0)) ≫
    CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The retraction of the square on a triangle, by `(x, z) ↦ x + x z`. -/
def squareRetraction : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.1 = 0 then 0 else if x.2 = 0 then 1 else 2, by decide⟩

/-- Every simplex of a square lies in one of the two triangles. -/
theorem forall_le_or_forall_le {d : SimplexCategoryᵒᵖ} (x z : (Δ[1] : SSet.{u}).obj d) :
    (∀ i, SSet.stdSimplex.asOrderHom z i ≤ SSet.stdSimplex.asOrderHom x i) ∨
      ∀ i, SSet.stdSimplex.asOrderHom x i ≤ SSet.stdSimplex.asOrderHom z i := by
  by_contra h
  push Not at h
  obtain ⟨⟨i, hi⟩, j, hj⟩ := h
  obtain hij | hij := le_total i j
  · exact absurd ((SSet.stdSimplex.asOrderHom z).monotone hij) (by
      revert hi hj
      generalize SSet.stdSimplex.asOrderHom z i = a, SSet.stdSimplex.asOrderHom z j = b,
        SSet.stdSimplex.asOrderHom x i = c, SSet.stdSimplex.asOrderHom x j = e
      revert a b c e
      decide)
  · exact absurd ((SSet.stdSimplex.asOrderHom x).monotone hij) (by
      revert hi hj
      generalize SSet.stdSimplex.asOrderHom z i = a, SSet.stdSimplex.asOrderHom z j = b,
        SSet.stdSimplex.asOrderHom x i = c, SSet.stdSimplex.asOrderHom x j = e
      revert a b c e
      decide)

/-- A simplex of the square below the diagonal comes from the lower triangle. -/
theorem lowerTriangle_retraction {d : SimplexCategoryᵒᵖ} (t : T.obj d)
    (x z : (Δ[1] : SSet.{u}).obj d)
    (h : ∀ i, SSet.stdSimplex.asOrderHom z i ≤ SSet.stdSimplex.asOrderHom x i) :
    (lowerTriangle T).app d (t, squareRetraction.app d (x, z)) = ((t, x), z) := by
  refine Prod.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    (SSet.stdSimplex.ext _ _ fun i => ?_)
  · change Fin.predAbove 1 (ite _ _ _) = SSet.stdSimplex.asOrderHom x i
    have := h i
    revert this
    change SSet.stdSimplex.asOrderHom z i ≤ SSet.stdSimplex.asOrderHom x i → Fin.predAbove 1
      (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom z i = 0 then 1 else 2) = _
    generalize SSet.stdSimplex.asOrderHom x i = a, SSet.stdSimplex.asOrderHom z i = b
    revert a b
    decide
  · change Fin.predAbove 0 (ite _ _ _) = SSet.stdSimplex.asOrderHom z i
    have := h i
    revert this
    change SSet.stdSimplex.asOrderHom z i ≤ SSet.stdSimplex.asOrderHom x i → Fin.predAbove 0
      (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
        if SSet.stdSimplex.asOrderHom z i = 0 then 1 else 2) = _
    generalize SSet.stdSimplex.asOrderHom x i = a, SSet.stdSimplex.asOrderHom z i = b
    revert a b
    decide

/-- A simplex of the square above the diagonal comes from the upper triangle. -/
theorem upperTriangle_retraction {d : SimplexCategoryᵒᵖ} (t : T.obj d)
    (x z : (Δ[1] : SSet.{u}).obj d)
    (h : ∀ i, SSet.stdSimplex.asOrderHom x i ≤ SSet.stdSimplex.asOrderHom z i) :
    (upperTriangle T).app d (t, squareRetraction.app d (z, x)) = ((t, x), z) := by
  have e := congrArg (fun w : ((T ⊗ Δ[1]) ⊗ Δ[1]).obj d => ((w.1.1, w.2), w.1.2))
    (lowerTriangle_retraction t z x h)
  exact e

/-- Families of squares are determined by their two triangles. -/
theorem square_hom_ext {Q Q' : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C}
    (hl : lowerTriangle T ≫ Q = lowerTriangle T ≫ Q')
    (hu : upperTriangle T ≫ Q = upperTriangle T ≫ Q') : Q = Q' := by
  ext d ⟨⟨t, x⟩, z⟩
  obtain h | h := forall_le_or_forall_le x z
  · have e := lowerTriangle_retraction t x z h
    exact ((congrArg (Q.app d) e).symm.trans (congrArg (fun φ : T ⊗ Δ[2] ⟶ C =>
      φ.app d (t, squareRetraction.app d (x, z))) hl)).trans (congrArg (Q'.app d) e)
  · have e := upperTriangle_retraction t x z h
    exact ((congrArg (Q.app d) e).symm.trans (congrArg (fun φ : T ⊗ Δ[2] ⟶ C =>
      φ.app d (t, squareRetraction.app d (z, x))) hu)).trans (congrArg (Q'.app d) e)

/-- Two families of triangles with the same diagonal make a family of squares. -/
theorem exists_square (U V : T ⊗ Δ[2] ⟶ C)
    (h : T ◁ stdSimplex.δ 1 ≫ U = T ◁ stdSimplex.δ 1 ≫ V) :
    ∃ Q : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, lowerTriangle T ≫ Q = U ∧ upperTriangle T ≫ Q = V := by
  classical
  let sec : ∀ {d : SimplexCategoryᵒᵖ}, T.obj d → (Δ[1] : SSet.{u}).obj d →
      (Δ[1] : SSet.{u}).obj d → C.obj d := fun {d} t x z =>
    if ∀ i, SSet.stdSimplex.asOrderHom z i ≤ SSet.stdSimplex.asOrderHom x i then
      U.app d (t, squareRetraction.app d (x, z))
    else V.app d (t, squareRetraction.app d (z, x))
  have hV : ∀ {d} (t : T.obj d) x z,
      (∀ i, SSet.stdSimplex.asOrderHom x i ≤ SSet.stdSimplex.asOrderHom z i) →
        sec t x z = V.app d (t, squareRetraction.app d (z, x)) := fun {d} t x z hxz => by
    by_cases hzx : ∀ i, SSet.stdSimplex.asOrderHom z i ≤ SSet.stdSimplex.asOrderHom x i
    · obtain rfl : x = z := SSet.stdSimplex.ext _ _ fun i => le_antisymm (hxz i) (hzx i)
      refine (if_pos hzx).trans ?_
      have e : squareRetraction.app d (x, x) = (stdSimplex.δ (1 : Fin 3)).app d x :=
        SSet.stdSimplex.ext _ _ fun i => by
          change (if SSet.stdSimplex.asOrderHom x i = 0 then (0 : Fin 3) else
            if SSet.stdSimplex.asOrderHom x i = 0 then 1 else 2) =
              Fin.succAbove 1 (SSet.stdSimplex.asOrderHom x i)
          generalize SSet.stdSimplex.asOrderHom x i = a
          revert a
          decide
      rw [e]
      exact congrArg (fun φ : T ⊗ Δ[1] ⟶ C => φ.app d (t, x)) h
    · exact if_neg hzx
  refine ⟨{ app := fun d => ↾fun w => sec w.1.1 w.1.2 w.2
            naturality := fun d d' φ => ?_ }, ?_, ?_⟩
  · ext ⟨⟨t, x⟩, z⟩
    change sec (T.map φ t) ((Δ[1] : SSet.{u}).map φ x) ((Δ[1] : SSet.{u}).map φ z) =
      C.map φ (sec t x z)
    obtain hzx | hxz := forall_le_or_forall_le x z
    · refine (if_pos fun i => hzx (φ.unop.toOrderHom i)).trans ?_
      refine Eq.trans ?_ (congrArg (C.map φ) (if_pos hzx)).symm
      exact Eq.trans (by rfl) (NatTrans.naturality_apply U φ
        ((t, squareRetraction.app d (x, z)) : (T ⊗ Δ[2]).obj d))
    · refine (hV _ _ _ fun i => hxz (φ.unop.toOrderHom i)).trans ?_
      refine Eq.trans ?_ (congrArg (C.map φ) (hV t x z hxz)).symm
      exact Eq.trans (by rfl) (NatTrans.naturality_apply V φ
        ((t, squareRetraction.app d (z, x)) : (T ⊗ Δ[2]).obj d))
  · ext d ⟨t, w⟩
    change sec t _ _ = _
    refine (if_pos fun i => ?_).trans (congrArg (fun a => U.app d (t, a))
      (SSet.stdSimplex.ext _ _ fun i => ?_))
    · change Fin.predAbove 0 (SSet.stdSimplex.asOrderHom w i) ≤
        Fin.predAbove 1 (SSet.stdSimplex.asOrderHom w i)
      generalize SSet.stdSimplex.asOrderHom w i = a
      revert a
      decide
    · change (if Fin.predAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom w i) = 0 then (0 : Fin 3) else
        if Fin.predAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom w i) = 0 then 1 else 2) =
          SSet.stdSimplex.asOrderHom w i
      generalize SSet.stdSimplex.asOrderHom w i = a
      revert a
      decide
  · ext d ⟨t, w⟩
    change sec t _ _ = _
    refine (hV _ _ _ fun i => ?_).trans (congrArg (fun a => V.app d (t, a))
      (SSet.stdSimplex.ext _ _ fun i => ?_))
    · change Fin.predAbove 0 (SSet.stdSimplex.asOrderHom w i) ≤
        Fin.predAbove 1 (SSet.stdSimplex.asOrderHom w i)
      generalize SSet.stdSimplex.asOrderHom w i = a
      revert a
      decide
    · change (if Fin.predAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom w i) = 0 then (0 : Fin 3) else
        if Fin.predAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom w i) = 0 then 1 else 2) =
          SSet.stdSimplex.asOrderHom w i
      generalize SSet.stdSimplex.asOrderHom w i = a
      revert a
      decide

/-- The two faces of a tetrahedron that are to be degenerate on one edge. -/
noncomputable abbrev tetrahedronSides : (Δ[3] : SSet.{u}).Subcomplex :=
  stdSimplex.face {0, 1, 2} ⊔ stdSimplex.face {1, 2, 3}

/-- The degeneracy of a tetrahedron on an edge, `0, 1 ↦ 0` and `2, 3 ↦ 1`. -/
noncomputable abbrev tetrahedronEdge : (Δ[3] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.map (SimplexCategory.σ 2 ≫ SimplexCategory.σ 0)

/-- The degeneracy of a tetrahedron on a triangle that repeats the middle vertex. -/
noncomputable abbrev tetrahedronTriangle : (Δ[3] : SSet.{u}) ⟶ Δ[2] :=
  stdSimplex.map (SimplexCategory.σ 1)

/-- A family of tetrahedra with two faces degenerate on `φ` extends from the face opposite to an
inner vertex `j`, relative to a simplicial subset. -/
theorem exists_tetrahedron [Quasicategory C] (φ : Δ[1] ⟶ C) (j : Fin 4) (hj : j = 1 ∨ j = 2)
    (U : T ⊗ Δ[2] ⟶ C) (A : T.Subcomplex) (τA : (A : SSet.{u}) ⊗ Δ[3] ⟶ C)
    (hU : ∀ d t (w : (Δ[3] : SSet.{u}).obj d), w ∈ tetrahedronSides.obj d →
      (∀ i, SSet.stdSimplex.asOrderHom w i ≠ j) →
        U.app d (t, tetrahedronTriangle.app d w) = φ.app d (tetrahedronEdge.app d w))
    (hA : ∀ d a (w : (Δ[3] : SSet.{u}).obj d), w ∈ tetrahedronSides.obj d →
      τA.app d (a, w) = φ.app d (tetrahedronEdge.app d w))
    (hAU : (A : SSet.{u}) ◁ stdSimplex.δ j ≫ τA = A.ι ▷ Δ[2] ≫ U) :
    ∃ τ : T ⊗ Δ[3] ⟶ C, A.ι ▷ Δ[3] ≫ τ = τA ∧ T ◁ stdSimplex.δ j ≫ τ = U ∧
      ∀ d t (w : (Δ[3] : SSet.{u}).obj d), w ∈ tetrahedronSides.obj d →
        τ.app d (t, w) = φ.app d (tetrahedronEdge.app d w) := by
  let i : Fin 4 := if j = 1 then 2 else 1
  have hi : 0 < i ∧ i < Fin.last 3 := by
    obtain rfl | rfl := hj <;> decide
  have hcases : ∀ a : Fin 4, a ≠ i → a = j ∨ a = 0 ∨ a = 3 := by
    obtain rfl | rfl := hj <;> decide
  have hδ : ∀ a : Fin 3, Fin.predAbove 1 (j.succAbove a) = a := by
    obtain rfl | rfl := hj <;> decide
  have hδ' : ∀ a : Fin 4, a ≠ j → j.succAbove (Fin.predAbove 1 a) = a := by
    obtain rfl | rfl := hj <;> decide
  have hin : ∀ (d) (w : (Δ[3] : SSet.{u}).obj d) (l : Fin 4) (S : Finset (Fin 4)),
      (∀ i, SSet.stdSimplex.asOrderHom w i ≠ l) → (∀ a, a ≠ l → a ∈ S) →
        w ∈ (stdSimplex.face S : (Δ[3] : SSet.{u}).Subcomplex).obj d := fun d w l S hl hS =>
    (SSet.stdSimplex.mem_face_iff _ w).2 fun k => hS _ (hl k)
  let R : (T ⊗ Δ[3]).Subcomplex :=
    (stdSimplex.face {j}ᶜ : (Δ[3] : SSet.{u}).Subcomplex).preimage (snd T Δ[3])
  let S : (T ⊗ Δ[3]).Subcomplex := tetrahedronSides.preimage (snd T Δ[3])
  obtain ⟨G, hGR, hGS⟩ := exists_glue R S (R ⊔ S) le_rfl
    (R.ι ≫ T ◁ tetrahedronTriangle ≫ U) (S.ι ≫ snd _ _ ≫ tetrahedronEdge ≫ φ)
    fun d x hR hS => hU d x.1 x.2 hS fun k => Finset.notMem_singleton.1
      (Finset.mem_compl.1 ((SSet.stdSimplex.mem_face_iff _ x.2).1 hR k))
  let PA : (T ⊗ Δ[3]).Subcomplex := A.preimage (fst T Δ[3])
  let πA : (PA : SSet.{u}) ⟶ (A : SSet.{u}) ⊗ Δ[3] :=
    CartesianMonoidalCategory.lift (Subcomplex.lift (PA.ι ≫ fst _ _) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2)) (PA.ι ≫ snd _ _)
  have hAR : ∀ d (a : (A : SSet.{u}).obj d) (w : (Δ[3] : SSet.{u}).obj d),
      (∀ k, SSet.stdSimplex.asOrderHom w k ≠ j) →
        τA.app d (a, w) = U.app d (a.1, tetrahedronTriangle.app d w) := fun d a w hw => by
    have e : (stdSimplex.δ j).app d (tetrahedronTriangle.app d w) = w :=
      SSet.stdSimplex.ext _ _ fun k => hδ' _ (hw k)
    conv_lhs => rw [← e]
    exact congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[2] ⟶ C =>
      ψ.app d (a, tetrahedronTriangle.app d w)) hAU
  obtain ⟨F, hFA, hFRS⟩ := exists_glue PA (R ⊔ S) (A.unionProd Λ[3, i]) (fun d x hx => by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · obtain ⟨l, hl, hlw⟩ := (mem_horn_iff_notMem_range x.2 i).1 h
        refine Or.inr ?_
        obtain rfl | rfl | rfl := hcases l hl
        · exact Or.inl (hin d x.2 _ _ (fun k e => hlw ⟨k, e⟩) (by simp))
        · exact Or.inr (Or.inr (hin d x.2 _ _ (fun k e => hlw ⟨k, e⟩) (by decide)))
        · exact Or.inr (Or.inl (hin d x.2 _ _ (fun k e => hlw ⟨k, e⟩) (by decide)))
      · exact Or.inl h) (πA ≫ τA) G fun d x hx hRS => by
    obtain hR | hS := id hRS
    · exact (hAR d ⟨x.1, hx⟩ x.2 fun k => Finset.notMem_singleton.1
      (Finset.mem_compl.1 ((SSet.stdSimplex.mem_face_iff _ x.2).1 hR k))).trans (hGR d x hRS hR).symm
    · exact (hA d ⟨x.1, hx⟩ x.2 hS).trans (hGS d x hRS hS).symm
  obtain ⟨τ, hτ⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι A
    (Λ[3, i] : (Δ[3] : SSet.{u}).Subcomplex)
    (innerAnodyneExtensions.horn_ι hi.1 hi.2)) F
  have hmem : ∀ d x (hx : x ∈ (A.unionProd Λ[3, i]).obj d), τ.app d x = F.app d ⟨x, hx⟩ :=
    fun d x hx => congrArg (fun ψ => ψ.app d ⟨x, hx⟩) hτ
  have hhorn : ∀ (d) (w : (Δ[3] : SSet.{u}).obj d) (l : Fin 4), l ≠ i →
      (∀ k, SSet.stdSimplex.asOrderHom w k ≠ l) →
        w ∈ (Λ[3, i] : (Δ[3] : SSet.{u}).Subcomplex).obj d := fun d w l hl h =>
    (mem_horn_iff_notMem_range w i).2 ⟨l, hl, fun ⟨k, e⟩ => h k e⟩
  refine ⟨τ, ?_, ?_, fun d t w hw => ?_⟩
  · ext d ⟨a, w⟩
    exact (hmem d _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2))).trans
      (hFA d _ _ a.2)
  · ext d ⟨t, w⟩
    have hjw : ∀ k, SSet.stdSimplex.asOrderHom ((stdSimplex.δ j).app d w) k ≠ j := fun k =>
      Fin.succAbove_ne j (SSet.stdSimplex.asOrderHom w k)
    have hji : j ≠ i := by obtain rfl | rfl := hj <;> decide
    have hR : (t, (stdSimplex.δ j).app d w) ∈ R.obj d :=
      (SSet.stdSimplex.mem_face_iff _ _).2 fun k =>
        Finset.mem_compl.2 (Finset.notMem_singleton.2 (hjw k))
    refine ((hmem d (t, (stdSimplex.δ j).app d w) ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (hhorn d _ j hji hjw)))).trans ((hFRS d _ _ (Or.inl hR)).trans
        (hGR d _ (Or.inl hR) hR))).trans ?_
    exact congrArg (fun a => U.app d (t, a)) (SSet.stdSimplex.ext _ _ fun k => hδ _)
  · have hΛ : w ∈ (Λ[3, i] : (Δ[3] : SSet.{u}).Subcomplex).obj d := by
      obtain h | h := id hw
      · refine hhorn d w 3 hi.2.ne' fun k e => ?_
        have := (SSet.stdSimplex.mem_face_iff _ w).1 h k
        change SSet.stdSimplex.asOrderHom w k = 3 at e
        change SSet.stdSimplex.asOrderHom w k ∈ _ at this
        rw [e] at this
        exact absurd this (by decide)
      · refine hhorn d w 0 hi.1.ne fun k e => ?_
        have := (SSet.stdSimplex.mem_face_iff _ w).1 h k
        change SSet.stdSimplex.asOrderHom w k ∈ _ at this
        rw [e] at this
        exact absurd this (by decide)
    have hx : (t, w) ∈ (A.unionProd Λ[3, i]).obj d :=
      (Subcomplex.mem_unionProd_iff A Λ[3, i] _).2 (Or.inl hΛ)
    have hS : (t, w) ∈ S.obj d := hw
    have hRS : (t, w) ∈ (R ⊔ S).obj d := Or.inr hS
    exact (hmem d _ hx).trans ((hFRS d _ hx hRS).trans (hGS d _ hRS hS))

end InfinityCat
