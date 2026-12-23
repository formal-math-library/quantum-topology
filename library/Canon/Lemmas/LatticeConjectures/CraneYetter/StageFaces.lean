/-
The symbols of a stage as functions of the pairs of coupons at the upright tetrahedra.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.SideProduct
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageIdentity
import Canon.Lemmas.LatticeConjectures.CraneYetter.TheorySymbol

/-!
# The upright tetrahedra of a stage, one triangle at a time

In the split basis the symbol over each tetrahedron at a vertex `v` is a function of pairs of a
coupon and a reversed coupon at the triangles at `v` on it. A triangle at `v` is on two tetrahedra,
one where it comes in and one where it goes out; the first reads the coupon and the second the
reversed one when `v` is first or last in the triangle, and conversely when `v` is in the middle.
So the sum over the indices of the upright tetrahedra may be taken over any family with the same
contraction at each triangle.

## Main definitions

* `LatticeConjectures.UprightTriangle`, `LatticeConjectures.StarTetrahedron`: the triangles and
  the tetrahedra at a vertex, by the place of the vertex.
* `LatticeConjectures.sideBundle`, `LatticeConjectures.UprightJunction`: the two loops at a
  triangle at a vertex and the junctions over it.
* `LatticeConjectures.stageFactor`: the symbol over a tetrahedron on pairs at its triangles.

## Main results

* `LatticeConjectures.finsum_stageSymbols_eq_sum`: the sum over the upright indices contracted
  triangle by triangle.
-/

open CategoryTheory MonoidalCategory FusionTheory PreAbstractSimplicialComplex TriangulationB
  TensorCat

universe u v w w'

namespace LatticeConjectures

variable {X : Type w'} [TopologicalSpace X] {τ : TriangulationB X}

/-- The triangles at a vertex, by its place in them: first, middle or last. -/
abbrev UprightTriangle (v : Fin τ.numVertices) : Type :=
  {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.1 = v} ⊕
    {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.1 = v} ⊕
    {t : τ.complex.toPreAbstractSimplicialComplex.OrdTriangle // t.1.2.2 = v}

/-- The tetrahedra at a vertex, by its place in them. -/
abbrev StarTetrahedron (v : Fin τ.numVertices) : Type :=
  {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v} ⊕
    {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v} ⊕
    {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v} ⊕
    {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v}

variable {v : Fin τ.numVertices}

/-- The triangle of a place. -/
def UprightTriangle.triangle :
    UprightTriangle v → τ.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  Sum.elim (·.1) (Sum.elim (·.1) (·.1))

/-- Whether the vertex is in the middle of the triangle. -/
def UprightTriangle.isMiddle : UprightTriangle v → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)

/-- The tetrahedron of a place. -/
def StarTetrahedron.tetrahedron :
    StarTetrahedron v → τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
  Sum.elim (·.1) (Sum.elim (·.1) (Sum.elim (·.1) (·.1)))

/-- The place of a vertex in a triangle is unique. -/
theorem UprightTriangle.triangle_injective :
    Function.Injective (UprightTriangle.triangle : UprightTriangle v → _) := by
  rintro (⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩) (⟨t', ht'⟩ | ⟨t', ht'⟩ | ⟨t', ht'⟩) (rfl : t = t') <;>
    first | rfl | (obtain ⟨h₁, h₂, -⟩ := t.2; exfalso; subst ht; omega)

variable (v) in
/-- The triangles at a vertex by place. -/
noncomputable def uprightTriangleEquiv : UprightTriangle v ≃ TriangleAt v :=
  Equiv.ofBijective
    (fun q => ⟨q.triangle, by rcases q with t | t | t <;> simp [UprightTriangle.triangle, t.2]⟩)
    ⟨fun _ _ h => UprightTriangle.triangle_injective (congrArg Subtype.val h), fun ⟨t, ht⟩ => by
      rcases ht with h | h | h
      exacts [⟨.inl ⟨t, h⟩, rfl⟩, ⟨.inr (.inl ⟨t, h⟩), rfl⟩, ⟨.inr (.inr ⟨t, h⟩), rfl⟩]⟩

/-- The place of a vertex in a tetrahedron is unique. -/
theorem StarTetrahedron.tetrahedron_injective :
    Function.Injective (StarTetrahedron.tetrahedron : StarTetrahedron v → _) := by
  rintro (⟨σ, hσ⟩ | ⟨σ, hσ⟩ | ⟨σ, hσ⟩ | ⟨σ, hσ⟩) (⟨σ', hσ'⟩ | ⟨σ', hσ'⟩ | ⟨σ', hσ'⟩ | ⟨σ', hσ'⟩)
    (rfl : σ = σ') <;>
    first | rfl | (obtain ⟨h₁, h₂, h₃, -⟩ := σ.2; exfalso; subst hσ; omega)

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {γ β : CraneYetter.State τ (splitIndex T)} {j : EdgeAt v → M}

variable (γ β j) in
/-- The labels of the upright tetrahedron over a triangle at `v`. -/
abbrev uprightLabels : UprightTriangle v → M × M × M × M :=
  Sum.elim (fun t => (j ⟨t.1.edge2, Or.inl t.2⟩, β.1 t.1, j ⟨t.1.edge1, Or.inl t.2⟩, γ.1 t.1))
    (Sum.elim
      (fun t => (j ⟨t.1.edge2, Or.inr t.2⟩, γ.1 t.1, β.1 t.1, j ⟨t.1.edge0, Or.inl t.2⟩))
      (fun t => (β.1 t.1, j ⟨t.1.edge1, Or.inr t.2⟩, γ.1 t.1, j ⟨t.1.edge0, Or.inr t.2⟩)))

variable (j) in
/-- The two loops at a triangle at `v`, in the directions of the stage. -/
noncomputable def sideBundle : UprightTriangle v → T.Obj :=
  Sum.elim (fun t => simpleObj T (T.dual (j ⟨t.1.edge2, Or.inl t.2⟩)) ⊗
      simpleObj T (j ⟨t.1.edge1, Or.inl t.2⟩))
    (Sum.elim (fun t => simpleObj T (j ⟨t.1.edge2, Or.inr t.2⟩) ⊗
        simpleObj T (T.dual (j ⟨t.1.edge0, Or.inl t.2⟩)))
      fun t => simpleObj T (T.dual (j ⟨t.1.edge1, Or.inr t.2⟩)) ⊗
        simpleObj T (j ⟨t.1.edge0, Or.inr t.2⟩))

variable (γ β j) in
/-- The junctions of one triangle at `v`. -/
abbrev UprightJunction (t : UprightTriangle v) : Type u :=
  (sideBundle j t ⊗ simpleObj T (γ.1 t.triangle)).carrier (β.1 t.triangle)

variable (γ β j) in
/-- The junctions over the triangles at `v`, one triangle at a time. -/
def uprightJunctionEquiv : (∀ t, UprightJunction γ β j t) ≃ StageJunctions v γ β j :=
  (Equiv.sumPiEquivProdPi _).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _))

variable (γ β j) in
/-- A pair of a coupon and a reversed coupon at each triangle at `v`. -/
abbrev UprightPairs : Type _ :=
  ∀ t : UprightTriangle v, CouponPair T (uprightLabels γ β j t).1 (uprightLabels γ β j t).2.1
    (uprightLabels γ β j t).2.2.1 (uprightLabels γ β j t).2.2.2

variable (B : T.Braiding) (o : τ.Orientation 3)

open Classical in
/-- The symbol over a tetrahedron at `v` on pairs at its triangles at `v`. -/
noncomputable def stageFactor (h : AgreeOff v γ β) (x : UprightPairs γ β j) :
    StarTetrahedron v → ℂ
  | .inl σ =>
    theorySymbol B (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (x (.inl ⟨σ.1.face3, σ.2⟩))
      (x (.inl ⟨σ.1.face1, σ.2⟩)) (couponPair (γ.2 σ.1)) (x (.inl ⟨σ.1.face2, σ.2⟩))
      (couponPair (castIndex (ι := splitIndex T) rfl rfl rfl
      (h.label σ.1.face0 (σ.2.symm.trans_lt σ.1.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans σ.1.2.2.1)).ne'
        (σ.2.symm.trans_lt (σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1))).ne').symm (β.2 σ.1)))
  | .inr (.inl σ) =>
    theorySymbol B (-o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (x (.inr (.inl ⟨σ.1.face3, σ.2⟩)))
      (couponPair (castIndex (ι := splitIndex T) rfl
      (h.label σ.1.face1 (σ.1.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.1).ne'
        (σ.2.symm.trans_lt (σ.1.2.2.1.trans σ.1.2.2.2.1)).ne').symm rfl rfl (β.2 σ.1)))
      (x (.inl ⟨σ.1.face0, σ.2⟩)) (x (.inr (.inl ⟨σ.1.face2, σ.2⟩))) (couponPair (γ.2 σ.1))
  | .inr (.inr (.inl σ)) =>
    theorySymbol B (o.sign (τ.ordTetrahedronEquiv σ.1) = 1) (x (.inr (.inr ⟨σ.1.face3, σ.2⟩)))
      (couponPair (γ.2 σ.1)) (x (.inr (.inl ⟨σ.1.face0, σ.2⟩)))
      (couponPair (castIndex (ι := splitIndex T) rfl rfl
      (h.label σ.1.face2 ((σ.1.2.1.trans σ.1.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.1.trans_eq σ.2).ne (σ.2.symm.trans_lt σ.1.2.2.2.1).ne').symm rfl (β.2 σ.1)))
      (x (.inr (.inl ⟨σ.1.face1, σ.2⟩)))
  | .inr (.inr (.inr σ)) =>
    theorySymbol B (-o.sign (τ.ordTetrahedronEquiv σ.1) = 1)
      (couponPair (castIndex (ι := splitIndex T)
      (h.label σ.1.face3 ((σ.1.2.1.trans (σ.1.2.2.1.trans σ.1.2.2.2.1)).trans_eq σ.2).ne
        ((σ.1.2.2.1.trans σ.1.2.2.2.1).trans_eq σ.2).ne
        (σ.1.2.2.2.1.trans_eq σ.2).ne).symm rfl rfl rfl (β.2 σ.1)))
      (x (.inr (.inr ⟨σ.1.face2, σ.2⟩))) (x (.inr (.inr ⟨σ.1.face0, σ.2⟩)))
      (couponPair (γ.2 σ.1)) (x (.inr (.inr ⟨σ.1.face1, σ.2⟩)))

variable {B o} (G : DualCellulation.Gluing (Tet.{u} τ) (Tri τ) (Edg τ))
  (hG : IsGluingOf τ o G)

include hG

omit hG in
/-- Linearity in one of two entries, by either of two equivalent conditions. -/
theorem sides_of_iff {U W : Type*} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]
    {F : U × W → ℂ} {P P' : Prop} {b c : Bool}
    (h : (P → ∃ f : U →ₗ[ℂ] ℂ, ∀ p, F p = f p.1) ∧ (P' → ∃ g : W →ₗ[ℂ] ℂ, ∀ p, F p = g p.2))
    (hP' : ¬P → P') (hP : P ↔ b = c) :
    (b = c → ∃ f : U →ₗ[ℂ] ℂ, ∀ p, F p = f p.1) ∧ (b ≠ c → ∃ g : W →ₗ[ℂ] ℂ, ∀ p, F p = g p.2) :=
  ⟨fun e => h.1 (hP.2 e), fun e => h.2 (hP' fun hp => e (hP.1 hp))⟩

omit hG in
/-- The four faces of an ordered tetrahedron differ. -/
theorem ordFaces_injective (σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    Function.Injective ![σ.face0, σ.face1, σ.face2, σ.face3] := by
  obtain ⟨h₁, h₂, h₃, -⟩ := σ.2
  intro a b h
  have h' := congrArg (fun t : Tri τ => t.1) h
  fin_cases a <;> fin_cases b <;> first
    | rfl
    | (simp [OrdTetrahedron.face0, OrdTetrahedron.face1, OrdTetrahedron.face2,
        OrdTetrahedron.face3, Prod.ext_iff] at h'; omega)

section Update

variable [DecidableEq (UprightTriangle v)]

/-- Away from its two tetrahedra a pair is not seen. -/
theorem stageFactor_update_of_ne (h : AgreeOff v γ β) (a : StarTetrahedron v)
    (t : UprightTriangle v) (ha : ∀ i, G.face ⟨a.tetrahedron⟩ i ≠ t.triangle)
    (x : UprightPairs γ β j) (p) :
    stageFactor B o h (Function.update x t p) a = stageFactor B o h x a := by
  simp only [hG.1] at ha
  have key : ∀ (s : UprightTriangle v) (i : Fin 4),
      ![a.tetrahedron.face0, a.tetrahedron.face1, a.tetrahedron.face2, a.tetrahedron.face3] i =
        s.triangle → Function.update x t p s = x s :=
    fun s i hs => Function.update_of_ne (fun e => ha i (hs.trans (congrArg _ e))) _ _
  rcases a with ⟨σ, hσ⟩ | ⟨σ, hσ⟩ | ⟨σ, hσ⟩ | ⟨σ, hσ⟩ <;> simp only [stageFactor]
  · rw [key (.inl ⟨σ.face3, hσ⟩) 3 rfl, key (.inl ⟨σ.face1, hσ⟩) 1 rfl,
      key (.inl ⟨σ.face2, hσ⟩) 2 rfl]
  · rw [key (.inr (.inl ⟨σ.face3, hσ⟩)) 3 rfl, key (.inl ⟨σ.face0, hσ⟩) 0 rfl,
      key (.inr (.inl ⟨σ.face2, hσ⟩)) 2 rfl]
  · rw [key (.inr (.inr ⟨σ.face3, hσ⟩)) 3 rfl, key (.inr (.inl ⟨σ.face0, hσ⟩)) 0 rfl,
      key (.inr (.inl ⟨σ.face1, hσ⟩)) 1 rfl]
  · rw [key (.inr (.inr ⟨σ.face2, hσ⟩)) 2 rfl, key (.inr (.inr ⟨σ.face0, hσ⟩)) 0 rfl,
      key (.inr (.inr ⟨σ.face1, hσ⟩)) 1 rfl]

/-- Off the triangle of the changed pair the pairs at the faces are unchanged. -/
theorem update_apply_of_face (a : StarTetrahedron v) {t : UprightTriangle v} {i : Fin 4}
    (hi : G.face ⟨a.tetrahedron⟩ i = t.triangle) (x : UprightPairs γ β j)
    (s : UprightTriangle v) (k : Fin 4) (hk : k ≠ i)
    (hs : ![a.tetrahedron.face0, a.tetrahedron.face1, a.tetrahedron.face2, a.tetrahedron.face3] k =
      s.triangle) (p) : Function.update x t p s = x s :=
  Function.update_of_ne (fun e => hk (ordFaces_injective a.tetrahedron
    ((hs.trans (congrArg _ e)).trans (hi.symm.trans (congrFun (hG.1 _) i))))) _ _

omit hG [DecidableEq (UprightTriangle v)] in
/-- The sign opposite to a sign is positive when it is not. -/
theorem neg_eq_one_iff_ne (e : ℤˣ) : -e = 1 ↔ ¬e = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> decide

/-- The linearity of a tetrahedron with `v` as its first vertex in the pair at one triangle. -/
theorem exists_linearMap_firstFactor (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.1 = v})
    (t : UprightTriangle v) (i : Fin 4) (hi : G.face ⟨σ.1⟩ i = t.triangle)
    (x : UprightPairs γ β j) :
    (DualCellulation.isOut (G.pos ⟨σ.1⟩) i = t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p, stageFactor B o h (Function.update x t p) (.inl σ) = f p.1) ∧
      (DualCellulation.isOut (G.pos ⟨σ.1⟩) i ≠ t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p, stageFactor B o h (Function.update x t p) (.inl σ) = f p.2) := by
  have hpos := hG.pos_eq_true_iff ⟨σ.1⟩
  have key := update_apply_of_face G hG (.inl σ) hi x
  rw [hG.1] at hi
  generalize G.pos ⟨σ.1⟩ = q at hpos ⊢
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨h₁, h₂, h₃, -⟩ := id σ.2
  fin_cases i
  · exfalso
    rcases t with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> obtain rfl : σ.face0 = t := hi <;>
      simp [OrdTetrahedron.face0] at ht <;> omega
  · obtain rfl : t = .inl ⟨σ.face1, hσ⟩ :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inl ⟨σ.face3, hσ⟩) 3 (by decide) rfl,
      key (.inl ⟨σ.face2, hσ⟩) 2 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₂ B _ _ _ _ _) id
      (hpos.symm.trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · obtain rfl : t = .inl ⟨σ.face2, hσ⟩ :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inl ⟨σ.face3, hσ⟩) 3 (by decide) rfl,
      key (.inl ⟨σ.face1, hσ⟩) 1 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₃ B _ _ _ _ _).symm not_not.1
      ((not_congr (hpos.symm)).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · obtain rfl : t = .inl ⟨σ.face3, hσ⟩ :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inl ⟨σ.face1, hσ⟩) 1 (by decide) rfl,
      key (.inl ⟨σ.face2, hσ⟩) 2 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₄ B _ _ _ _ _) id
      (hpos.symm.trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]

/-- The linearity of a tetrahedron with `v` as its second vertex in the pair at one triangle. -/
theorem exists_linearMap_secondFactor (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.1 = v})
    (t : UprightTriangle v) (i : Fin 4) (hi : G.face ⟨σ.1⟩ i = t.triangle)
    (x : UprightPairs γ β j) :
    (DualCellulation.isOut (G.pos ⟨σ.1⟩) i = t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p, stageFactor B o h (Function.update x t p) (.inr (.inl σ)) = f p.1) ∧
      (DualCellulation.isOut (G.pos ⟨σ.1⟩) i ≠ t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p,
          stageFactor B o h (Function.update x t p) (.inr (.inl σ)) = f p.2) := by
  have hpos := hG.pos_eq_true_iff ⟨σ.1⟩
  have key := update_apply_of_face G hG (.inr (.inl σ)) hi x
  rw [hG.1] at hi
  generalize G.pos ⟨σ.1⟩ = q at hpos ⊢
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨h₁, h₂, h₃, -⟩ := id σ.2
  fin_cases i
  · obtain rfl : t = .inl ⟨σ.face0, hσ⟩ :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inl ⟨σ.face3, hσ⟩)) 3 (by decide) rfl,
      key (.inr (.inl ⟨σ.face2, hσ⟩)) 2 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₀ B _ _ _ _ _) id
      (((neg_eq_one_iff_ne _).trans (not_congr hpos.symm)).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · exfalso
    rcases t with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> obtain rfl : σ.face1 = t := hi <;>
      simp [OrdTetrahedron.face1] at ht <;> omega
  · obtain rfl : t = .inr (.inl ⟨σ.face2, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inl ⟨σ.face3, hσ⟩)) 3 (by decide) rfl,
      key (.inl ⟨σ.face0, hσ⟩) 0 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₃ B _ _ _ _ _).symm not_not.1
      ((not_congr ((neg_eq_one_iff_ne _).trans (not_congr hpos.symm))).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · obtain rfl : t = .inr (.inl ⟨σ.face3, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inl ⟨σ.face0, hσ⟩) 0 (by decide) rfl,
      key (.inr (.inl ⟨σ.face2, hσ⟩)) 2 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₄ B _ _ _ _ _) id
      (((neg_eq_one_iff_ne _).trans (not_congr hpos.symm)).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]

/-- The linearity of a tetrahedron with `v` as its third vertex in the pair at one triangle. -/
theorem exists_linearMap_thirdFactor (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.1 = v})
    (t : UprightTriangle v) (i : Fin 4) (hi : G.face ⟨σ.1⟩ i = t.triangle)
    (x : UprightPairs γ β j) :
    (DualCellulation.isOut (G.pos ⟨σ.1⟩) i = t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p,
          stageFactor B o h (Function.update x t p) (.inr (.inr (.inl σ))) = f p.1) ∧
      (DualCellulation.isOut (G.pos ⟨σ.1⟩) i ≠ t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p,
          stageFactor B o h (Function.update x t p) (.inr (.inr (.inl σ))) = f p.2) := by
  have hpos := hG.pos_eq_true_iff ⟨σ.1⟩
  have key := update_apply_of_face G hG (.inr (.inr (.inl σ))) hi x
  rw [hG.1] at hi
  generalize G.pos ⟨σ.1⟩ = q at hpos ⊢
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨h₁, h₂, h₃, -⟩ := id σ.2
  fin_cases i
  · obtain rfl : t = .inr (.inl ⟨σ.face0, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inr ⟨σ.face3, hσ⟩)) 3 (by decide) rfl,
      key (.inr (.inl ⟨σ.face1, hσ⟩)) 1 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₀ B _ _ _ _ _) id
      (hpos.symm.trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · obtain rfl : t = .inr (.inl ⟨σ.face1, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inr ⟨σ.face3, hσ⟩)) 3 (by decide) rfl,
      key (.inr (.inl ⟨σ.face0, hσ⟩)) 0 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₁ B _ _ _ _ _).symm not_not.1
      ((not_congr (hpos.symm)).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · exfalso
    rcases t with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> obtain rfl : σ.face2 = t := hi <;>
      simp [OrdTetrahedron.face2] at ht <;> omega
  · obtain rfl : t = .inr (.inr ⟨σ.face3, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inl ⟨σ.face0, hσ⟩)) 0 (by decide) rfl,
      key (.inr (.inl ⟨σ.face1, hσ⟩)) 1 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₄ B _ _ _ _ _) id
      (hpos.symm.trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]

/-- The linearity of a tetrahedron with `v` as its fourth vertex in the pair at one triangle. -/
theorem exists_linearMap_fourthFactor (h : AgreeOff v γ β)
    (σ : {σ : τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron // σ.1.2.2.2 = v})
    (t : UprightTriangle v) (i : Fin 4) (hi : G.face ⟨σ.1⟩ i = t.triangle)
    (x : UprightPairs γ β j) :
    (DualCellulation.isOut (G.pos ⟨σ.1⟩) i = t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p,
          stageFactor B o h (Function.update x t p) (.inr (.inr (.inr σ))) = f p.1) ∧
      (DualCellulation.isOut (G.pos ⟨σ.1⟩) i ≠ t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p,
          stageFactor B o h (Function.update x t p) (.inr (.inr (.inr σ))) = f p.2) := by
  have hpos := hG.pos_eq_true_iff ⟨σ.1⟩
  have key := update_apply_of_face G hG (.inr (.inr (.inr σ))) hi x
  rw [hG.1] at hi
  generalize G.pos ⟨σ.1⟩ = q at hpos ⊢
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨h₁, h₂, h₃, -⟩ := id σ.2
  fin_cases i
  · obtain rfl : t = .inr (.inr ⟨σ.face0, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inr ⟨σ.face2, hσ⟩)) 2 (by decide) rfl,
      key (.inr (.inr ⟨σ.face1, hσ⟩)) 1 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₀ B _ _ _ _ _) id
      (((neg_eq_one_iff_ne _).trans (not_congr hpos.symm)).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · obtain rfl : t = .inr (.inr ⟨σ.face1, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inr ⟨σ.face2, hσ⟩)) 2 (by decide) rfl,
      key (.inr (.inr ⟨σ.face0, hσ⟩)) 0 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₁ B _ _ _ _ _).symm not_not.1
      ((not_congr ((neg_eq_one_iff_ne _).trans (not_congr hpos.symm))).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · obtain rfl : t = .inr (.inr ⟨σ.face2, hσ⟩) :=
      UprightTriangle.triangle_injective hi.symm
    simp only [stageFactor, key (.inr (.inr ⟨σ.face0, hσ⟩)) 0 (by decide) rfl,
      key (.inr (.inr ⟨σ.face1, hσ⟩)) 1 (by decide) rfl, Function.update_self]
    refine sides_of_iff (exists_linearMap_theorySymbol₂ B _ _ _ _ _) id
      (((neg_eq_one_iff_ne _).trans (not_congr hpos.symm)).trans ?_)
    cases q <;> simp [DualCellulation.isOut, UprightTriangle.isMiddle]
  · exfalso
    rcases t with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> obtain rfl : σ.face3 = t := hi <;>
      simp [OrdTetrahedron.face3] at ht <;> omega

/-- A tetrahedron is linear in the coupon or the reversed coupon of the pair at a triangle at `v`
on it: in the coupon where the triangle goes out and `v` is in the middle or comes in and `v` is
at an end. -/
theorem exists_linearMap_stageFactor (h : AgreeOff v γ β) (a : StarTetrahedron v)
    (t : UprightTriangle v) (i : Fin 4) (hi : G.face ⟨a.tetrahedron⟩ i = t.triangle)
    (x : UprightPairs γ β j) :
    (DualCellulation.isOut (G.pos ⟨a.tetrahedron⟩) i = t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p, stageFactor B o h (Function.update x t p) a = f p.1) ∧
      (DualCellulation.isOut (G.pos ⟨a.tetrahedron⟩) i ≠ t.isMiddle →
        ∃ f : _ →ₗ[ℂ] ℂ, ∀ p, stageFactor B o h (Function.update x t p) a = f p.2) := by
  rcases a with σ | σ | σ | σ
  · exact exists_linearMap_firstFactor G hG h σ t i hi x
  · exact exists_linearMap_secondFactor G hG h σ t i hi x
  · exact exists_linearMap_thirdFactor G hG h σ t i hi x
  · exact exists_linearMap_fourthFactor G hG h σ t i hi x

end Update

/-- A triangle at `v` comes in at one tetrahedron at `v` and goes out at one. -/
theorem exists_starTetrahedron_face (t : UprightTriangle v) (q : Bool) :
    ∃ (a : StarTetrahedron v) (i : Fin 4), G.face ⟨a.tetrahedron⟩ i = t.triangle ∧
      DualCellulation.isOut (G.pos ⟨a.tetrahedron⟩) i = q := by
  obtain ⟨⟨⟨σ⟩, i⟩, hi⟩ := G.bijective_face.2 (t.triangle, q)
  simp only [Prod.mk.injEq] at hi
  suffices ∃ a : StarTetrahedron v, a.tetrahedron = σ from
    this.elim fun a ha => ⟨a, i, ha ▸ hi.1, ha ▸ hi.2⟩
  have hv : v = t.triangle.1.1 ∨ v = t.triangle.1.2.1 ∨ v = t.triangle.1.2.2 := by
    rcases t with t | t | t <;> simp [UprightTriangle.triangle, t.2]
  rw [← hi.1, hG.1] at hv
  fin_cases i <;> rcases hv with hv | hv | hv <;>
    first
    | exact ⟨.inl ⟨σ, hv.symm⟩, rfl⟩
    | exact ⟨.inr (.inl ⟨σ, hv.symm⟩), rfl⟩
    | exact ⟨.inr (.inr (.inl ⟨σ, hv.symm⟩)), rfl⟩
    | exact ⟨.inr (.inr (.inr ⟨σ, hv.symm⟩)), rfl⟩

section Split

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (σ : Skein.Splittings B θ S)

open Classical in
/-- **The upright indices contracted triangle by triangle.** Any families of pairs with the
contraction of the split basis at each triangle at `v` may replace its indices. -/
theorem finsum_stageSymbols_eq_sum (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (hend : ∀ (A : C) [Simple A], Module.finrank ℂ (A ⟶ A) = 1) (h : AgreeOff v γ β)
    {J : UprightTriangle v → Type*} [∀ t, Fintype (J t)] (c : ∀ t, J t → ℂ)
    (x : ∀ t, J t → CouponPair T (uprightLabels γ β j t).1 (uprightLabels γ β j t).2.1
      (uprightLabels γ β j t).2.2.1 (uprightLabels γ β j t).2.2.2)
    (hx : ∀ t (f : _ →ₗ[ℂ] ℂ) (g : _ →ₗ[ℂ] ℂ),
      ∑ i : splitIndex T (uprightLabels γ β j t).1 (uprightLabels γ β j t).2.1
          (uprightLabels γ β j t).2.2.1 (uprightLabels γ β j t).2.2.2,
        f (couponPair i).1 * g (couponPair i).2 = ∑ i, c t i * (f (x t i).1 * g (x t i).2)) :
    ∑ᶠ w : UprightIndices v γ β j, stageSymbols ℂ θ S σ.couponBasis o h w =
      ∑ᶠ i : ∀ t, J t, (∏ᶠ t, c t (i t)) * ∏ᶠ a, stageFactor B o h (fun t => x t (i t)) a := by
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have := Fintype.ofFinite τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have := Fintype.ofFinite τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  let e : (∀ t : UprightTriangle v, splitIndex T (uprightLabels γ β j t).1
      (uprightLabels γ β j t).2.1 (uprightLabels γ β j t).2.2.1 (uprightLabels γ β j t).2.2.2) ≃
      UprightIndices v γ β j :=
    (Equiv.sumPiEquivProdPi _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _))
  have hw : ∀ i, stageSymbols ℂ θ S σ.couponBasis o h (e i) =
      (∏ _t : UprightTriangle v, (1 : ℂ)) *
        ∏ a, stageFactor B o h (fun t => couponPair (i t)) a := fun i => by
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_sum_type, Finset.prod_const_one, Finset.prod_const_one, Finset.prod_const_one,
      one_mul, one_mul, one_mul, ← mul_assoc, ← mul_assoc]
    simp only [stageSymbols, finprod_eq_prod_of_fintype, firstStageSymbol, secondStageSymbol,
      thirdStageSymbol, fourthStageSymbol]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_ <;>
      exact Finset.prod_congr rfl fun a _ => simplexSymbol_couponBasis _ σ hC hS hend _ _ _ _ _
  simp only [← finsum_comp_equiv e, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  rw [Finset.sum_congr rfl fun i _ => hw i]
  choose a k hk hq using exists_starTetrahedron_face G hG (v := v)
  have hface : ∀ (t : UprightTriangle v) q b i, G.face ⟨StarTetrahedron.tetrahedron b⟩ i =
      t.triangle → DualCellulation.isOut (G.pos ⟨b.tetrahedron⟩) i = q → b = a t q :=
    fun t q b i hb hb' => StarTetrahedron.tetrahedron_injective (congrArg ULift.down
      (Prod.ext_iff.1 (@G.bijective_face.1 (⟨b.tetrahedron⟩, i) (⟨(a t q).tetrahedron⟩, k t q)
        (Prod.ext (hb.trans (hk t q).symm) (hb'.trans (hq t q).symm)))).1)
  refine sum_prod_mul_prod_eq_of_contraction (fun b y => stageFactor B o h y b)
    (fun t => a t t.isMiddle) (fun t => a t (!t.isMiddle)) (fun t e' => ?_) (fun t y => ?_)
    (fun t y => ?_) (fun t b y p h1 h2 => ?_) (fun _ _ => 1) (fun _ i => couponPair i) c x ?_
  · have hk' := hk t (!t.isMiddle)
    have hq' := hq t (!t.isMiddle)
    rw [← e'] at hk' hq'
    have hinj : ∀ σ', Function.Injective (G.face σ') := fun σ' => by
      rw [hG.1 σ']
      exact ordFaces_injective σ'.down
    rw [hinj _ (hk'.trans (hk t t.isMiddle).symm), hq] at hq'
    cases t.isMiddle <;> simp at hq'
  · exact (exists_linearMap_stageFactor G hG h _ t _ (hk t _) y).1 (hq t _)
  · exact (exists_linearMap_stageFactor G hG h _ t _ (hk t _) y).2
      (by rw [hq]; cases t.isMiddle <;> decide)
  · refine stageFactor_update_of_ne G hG h b t (fun i hi => ?_) y p
    rcases Bool.eq_or_eq_not (DualCellulation.isOut (G.pos ⟨b.tetrahedron⟩) i) t.isMiddle with
      hb | hb
    · exact h1 (hface t _ b i hi hb)
    · exact h2 (hface t _ b i hi hb)
  · intro t f g
    simpa using hx t f g

end Split

end LatticeConjectures
