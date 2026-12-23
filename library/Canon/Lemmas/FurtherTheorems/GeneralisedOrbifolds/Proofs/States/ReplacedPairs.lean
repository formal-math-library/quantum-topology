/-
Pairs of bordisms with one part replaced.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Transport
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.GluedPairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Independence
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.UnionPairs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualUnion

/-!
# Replacing a part of a bordism

A bordism contains a second one next to a cylinder.  Every pair of linear maps of the whole comes
from one of the part by linear maps that depend on the rest only.  So they give pairs of the whole
also when the part is replaced.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.LagrangianTriangulation.sum`: a disjoint union.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_replace_bordismPairs`: the linear maps of the rest.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
  DefectTQFT.TetraSystem FieldTheoryResults.Orbifold DGGPR
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Surfaces

variable {X : Type u}

/-- The marked point with half the vector. -/
def halve {F : BordismB.ClosedOrientedManifold 2} (p : MarkedPoint X F) : MarkedPoint X F where
  __ := p
  vec := (2⁻¹ : ℝ) • p.vec
  vec_ne_zero := smul_ne_zero (by norm_num) p.vec_ne_zero

/-- **The marked points of the triangles of a union** are those of the two parts. -/
theorem union_halfMark {M N : BordismB.ClosedOrientedManifold 2} {τ : OrderedTriangulation M}
    {τ' : OrderedTriangulation N} {τ'' : OrderedTriangulation (M ⊗ N)}
    {a : Fin τ.toTriangulation.numVertices → Fin τ''.toTriangulation.numVertices}
    {b : Fin τ'.toTriangulation.numVertices → Fin τ''.toTriangulation.numVertices}
    (h : τ''.IsSum τ τ' a b) {m : τ.toTriangulation.Simplex 2 → X}
    {m' : τ'.toTriangulation.Simplex 2 → X} {m'' : τ''.toTriangulation.Simplex 2 → X}
    (hl : ∀ s s', s'.1 = s.1.image a → m'' s' = m s)
    (hr : ∀ s s', s'.1 = s.1.image b → m'' s' = m' s) :
    MarkedPoint.inl '' range (halfMark τ m) ∪ MarkedPoint.inr '' range (halfMark τ' m') =
      range (halfMark (F := M.sum N) τ'' m'') := by
  have key : ∀ {F : BordismB.ClosedOrientedManifold 2} (σ : OrderedTriangulation F)
      (m : σ.toTriangulation.Simplex 2 → X), range (halfMark σ m) =
        halve '' {p | ∃ s, ∃ A ∈ ({m s} : Set X), p = dualPuncture σ s A} := fun σ m =>
    Set.ext fun p => ⟨fun ⟨s, hs⟩ => ⟨_, ⟨s, _, rfl, rfl⟩, hs⟩, fun ⟨_, ⟨s, _, hA, hq⟩, hp⟩ =>
      ⟨s, by subst hq hp; rw [mem_singleton_iff.1 hA]; rfl⟩⟩
  have h := union_dualPuncture h (c := fun s => {m s}) (c' := fun s => {m' s})
    (c'' := fun s => {m'' s}) (fun s s' hs => by rw [hl s s' hs]) fun s s' hs => by rw [hr s s' hs]
  rw [key, key, key (F := M.sum N) τ'' m'', ← h, image_union, image_image, image_image, image_image,
    image_image]
  rfl

variable {M N : BordismB.ClosedOrientedManifold 2}

/-- Lagrangians and triangulations of two surfaces give one of their disjoint union. -/
def LagrangianTriangulation.sum (τ : LagrangianTriangulation.{u} M)
    (τ' : LagrangianTriangulation.{u} N) : LagrangianTriangulation.{u} (M ⊗ N) where
  lagrangian := (τ.surface.sum τ'.surface).lagrangian
  isLagrangian := (τ.surface.sum τ'.surface).isLagrangian
  triangulation := τ.triangulation.sum τ'.triangulation

variable (τ : LagrangianTriangulation.{u} M) (τ' : LagrangianTriangulation.{u} N)
  (m : (τ.sum τ').triangulation.toTriangulation.Simplex 2 → X)

/-- The first part of a union with colours. -/
def leftPart : ColouredSurface X M where
  toLagrangianTriangulation := τ
  colour s := m ⟨s.1.image inlV, image_inlV_mem.2 s.2.1,
    (Finset.card_image_of_injective _ strictMono_inlV.injective).trans s.2.2⟩

/-- The second part of a union with colours. -/
def rightPart : ColouredSurface X N where
  toLagrangianTriangulation := τ'
  colour s := m ⟨s.1.image inrV, image_inrV_mem.2 s.2.1,
    (Finset.card_image_of_injective _ strictMono_inrV.injective).trans s.2.2⟩

/-- A union with colours is made of its parts. -/
theorem sum_parts : (leftPart τ τ' m).marked.sum (rightPart τ τ' m).marked =
    (⟨τ.sum τ', m⟩ : ColouredSurface X (M ⊗ N)).marked := by
  have key : ∀ {S : DecoratedSurface X} {A : Set (MarkedPoint X S.surface)} (hA : A.Finite)
      (hi : InjOn MarkedPoint.pt A), S.marks = A → S = ⟨S.toExtendedSurface, A, hA, hi⟩ := by
    rintro S _ _ _ rfl
    rfl
  exact key _ _ (union_halfMark OrderedTriangulation.isSum_sum
    (fun _ _ h => congrArg m (Subtype.ext h)) fun _ _ h => congrArg m (Subtype.ext h))

end Surfaces

/-! ### Pairs of a union -/

section Union

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- The space of a surface that is made of two parts. -/
def partsIso (Z : RTTheory k θ r) {R₁ R₂ Q : DecoratedSurface C} (h : R₁.sum R₂ = Q) :
    Z.obj R₁ ⊗ Z.obj R₂ ≅ Z.obj Q :=
  Z.μ R₁ R₂ ≪≫ eqToIso (congrArg Z.obj h)

/-- **The linear map of the rest**: the product with `e`, between `x` and `x'`. -/
def replaceMap {P Q R R' Y Y' E E' : ModuleCat.{v} k} (x : P ⟶ R) (i : R ⟶ Y ⊗ E) (e : E ⟶ E')
    (j : Y' ⊗ E' ⟶ R') (x' : R' ⟶ Q) : (Y ⟶ Y') →ₗ[k] (P ⟶ Q) where
  toFun y := x ≫ (i ≫ (y ⊗ₘ e) ≫ j) ≫ x'
  map_add' y y' := by
    simp only [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c y := by
    simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, RingHom.id_apply]

end Union

section Parts

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')

/-- The space of a surface with strands that is made of two parts. -/
abbrev strandPartsIso {R₁ R₂ Q : DecoratedSurface D.CrossingObject} (h : R₁.sum R₂ = Q) :
    Z.obj (strandSurface D R₁) ⊗ Z.obj (strandSurface D R₂) ≅ Z.obj (strandSurface D Q) :=
  partsIso Z ((strandSurface_sum R₁ R₂).trans (congrArg (strandSurface D) h))

variable {R₁ R₁' R₂ R₂' : DecoratedSurface D.CrossingObject}
  {M : Set (MarkedPoint D.CrossingObject (R₁.sum R₂).surface)} {hM : M.Finite}
  {hi : InjOn MarkedPoint.pt M} {M' : Set (MarkedPoint D.CrossingObject (R₁'.sum R₂').surface)}
  {hM' : M'.Finite} {hi' : InjOn MarkedPoint.pt M'}
  (h : R₁.sum R₂ = ⟨(R₁.sum R₂).toExtendedSurface, M, hM, hi⟩)
  (h' : R₁'.sum R₂' = ⟨(R₁'.sum R₂').toExtendedSurface, M', hM', hi'⟩)
  {W₁ : BordismB R₁.surface R₁'.surface} {W₂ : BordismB R₂.surface R₂'.surface}
  {W : BordismB (R₁.sum R₂).surface (R₁'.sum R₂').surface}
  {ψ : (W₁.sum W₂).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier}
  {τ₁ : OrderedTriangulation R₁.surface} {τ₁' : OrderedTriangulation R₁'.surface}
  {τ₂ : OrderedTriangulation R₂.surface} {τ₂' : OrderedTriangulation R₂'.surface}
  {τ : OrderedTriangulation (R₁.surface.sum R₂.surface)}
  {τ' : OrderedTriangulation (R₁'.surface.sum R₂'.surface)}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation W τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (hψ : CGP.IsBordismEquiv (W₁.sum W₂) W ψ) (hP₁ : IsPart t₁ t α (unionLeft ψ))
  (hP₂ : IsPart t₂ t β (unionRight ψ)) (hv : Bijective (Sum.elim α β))

include hψ hP₁ hP₂ hv

/-- The products of pairs of two parts, for marked points that are those of the parts. -/
theorem mem_strandPairs_parts {n₁ n₂ : ℤ} {p₁ p₂}
    (h₁ : p₁ ∈ strandPairs Z Z' (S := R₁) (S' := R₁') (V := W₁) n₁ (orbifoldSystem t₁))
    (h₂ : p₂ ∈ strandPairs Z Z' (S := R₂) (S' := R₂') (V := W₂) n₂ (orbifoldSystem t₂)) :
    ((strandPartsIso Z h).inv ≫ (p₁.1 ⊗ₘ p₂.1) ≫ (strandPartsIso Z h').hom,
      (partsIso Z' h).inv ≫ (p₁.2 ⊗ₘ p₂.2) ≫ (partsIso Z' h').hom) ∈
        strandPairs Z Z' (S := ⟨(R₁.sum R₂).toExtendedSurface, M, hM, hi⟩)
          (S' := ⟨(R₁'.sum R₂').toExtendedSurface, M', hM', hi'⟩) (V := W) (n₁ + n₂)
          (orbifoldSystem t) := by
  obtain rfl : (R₁.sum R₂).marks = M := by injection h
  obtain rfl : (R₁'.sum R₂').marks = M' := by injection h'
  obtain ⟨p, hp, e, e'⟩ := exists_mem_strandPairs_union Z Z' hψ hP₁ hP₂ hv h₁ h₂
  convert hp using 1
  exact Prod.ext ((Iso.inv_comp_eq _).2 (e.trans (Category.assoc _ _ _).symm))
    ((Iso.inv_comp_eq _).2 (by simpa [partsIso] using e'))

/-- Every pair of a union is the product of pairs of both parts. -/
theorem exists_strandPairs_parts {n : ℤ} {p}
    (hp : p ∈ strandPairs Z Z' (S := ⟨(R₁.sum R₂).toExtendedSurface, M, hM, hi⟩)
      (S' := ⟨(R₁'.sum R₂').toExtendedSurface, M', hM', hi'⟩) (V := W) n (orbifoldSystem t)) :
    ∃ p₁ ∈ strandPairs Z Z' (S := R₁) (S' := R₁') (V := W₁) n (orbifoldSystem t₁),
      ∃ p₂ ∈ strandPairs Z Z' (S := R₂) (S' := R₂') (V := W₂) 0 (orbifoldSystem t₂),
        p = ((strandPartsIso Z h).inv ≫ (p₁.1 ⊗ₘ p₂.1) ≫ (strandPartsIso Z h').hom,
          (partsIso Z' h).inv ≫ (p₁.2 ⊗ₘ p₂.2) ≫ (partsIso Z' h').hom) := by
  obtain rfl : (R₁.sum R₂).marks = M := by injection h
  obtain rfl : (R₁'.sum R₂').marks = M' := by injection h'
  obtain ⟨p₁, h₁, p₂, h₂, e, e'⟩ := exists_strandPairs_of_union Z Z' hψ hP₁ hP₂ hv (add_zero n) hp
  exact ⟨p₁, h₁, p₂, h₂, Prod.ext ((Iso.eq_inv_comp _).2 ((Category.assoc _ _ _).trans e.symm))
    ((Iso.eq_inv_comp _).2 (by simpa [partsIso] using e'.symm))⟩

end Parts

section Pairs

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ) (hD : D.IsSimple)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')

include hθ hr hD hθ' hr'

/-- **A part of a bordism can be replaced**: the rest gives linear maps. -/
theorem exists_replace_bordismPairs {M N A A' X : BordismB.ClosedOrientedManifold 2}
    (w : M ⟶ A ⊗ X) (h : A ⟶ A') (w' : A' ⊗ X ⟶ N) {a : ColouredSurface D.CrossingObject M}
    {b : ColouredSurface D.CrossingObject N} (τ : LagrangianTriangulation.{max u v} A)
    (τ' : LagrangianTriangulation.{max u v} A') : ∀ p ∈ bordismPairs Z Z' (w ≫ (h ▷ X) ≫ w') a b,
      ∃ (c : ColouredSurface D.CrossingObject A) (c' : ColouredSurface D.CrossingObject A'),
        c.toLagrangianTriangulation = τ ∧ c'.toLagrangianTriangulation = τ' ∧
        ∃ (l : (Z.obj (strandSurface D c.marked) ⟶ Z.obj (strandSurface D c'.marked)) →ₗ[k]
              (Z.obj (strandSurface D a.marked) ⟶ Z.obj (strandSurface D b.marked)))
            (l' : (Z'.obj c.marked ⟶ Z'.obj c'.marked) →ₗ[k] (Z'.obj a.marked ⟶ Z'.obj b.marked)),
          (∃ q ∈ bordismPairs Z Z' h c c', p = (l q.1, l' q.2)) ∧
          ∀ h' : A ⟶ A', ∀ q ∈ bordismPairs Z Z' h' c c',
            (l q.1, l' q.2) ∈ bordismPairs Z Z' (w ≫ (h' ▷ X) ≫ w') a b := by
  intro p hp
  obtain ⟨L, hL⟩ := SkeinStructure.GraphBasis.exists_isLagrangianB X
  obtain ⟨T⟩ := nonempty_orderedTriangulation X
  let ρ : LagrangianTriangulation.{max u v} X := ⟨L, hL, T⟩
  obtain ⟨⟨σ, m⟩, hσ, p₁, hp₁, p₂, hp₂, rfl⟩ :=
    exists_cut_bordismPairs hθ hr hD hθ' hr' Z Z' (τ.sum ρ) hp
  obtain rfl : σ = τ.sum ρ := hσ
  obtain ⟨⟨σ, m'⟩, hσ, s, hs, p₃, hp₃, rfl⟩ :=
    exists_cut_bordismPairs hθ hr hD hθ' hr' Z Z' (τ'.sum ρ) hp₂
  obtain rfl : σ = τ'.sum ρ := hσ
  obtain ⟨V, t, n, hV, -, hs⟩ := hs
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep h
  obtain ⟨U, hU⟩ := BordismB.Hom.exists_rep (𝟙 X)
  have hx : ∀ W : BordismB A A', BordismB.Hom.mk (W.sum U) = BordismB.Hom.mk W ▷ X := fun W =>
    (BordismB.ClosedOrientedManifold.mk_tensorHom_mk W U).symm.trans
      (by rw [hU, tensorHom_id])
  have hI := sum_parts τ ρ m
  have hI' := sum_parts τ' ρ m'
  have hsum {P Q : BordismB.ClosedOrientedManifold 2} (σ : LagrangianTriangulation.{max u v} P)
      (σ' : LagrangianTriangulation.{max u v} Q) :
      ∃ a b, OrderedTriangulation.IsSum (X := P) (Y := Q) (σ.sum σ').triangulation σ.triangulation
        σ'.triangulation a b := ⟨_, _, OrderedTriangulation.isSum_sum⟩
  obtain ⟨ψ, hψ⟩ := BordismB.Hom.mk_eq_mk_iff.1 ((hx W).trans hV.symm)
  obtain ⟨t₁, t₂, t', α, β, h₁, h₂, -, hP₁, hP₂, hv⟩ :=
    exists_union_triangulation ψ hψ (hsum τ ρ) (hsum τ' ρ)
  have hs' := (strandPairs_orbifoldSystem_eq hθ hr hD hθ' hr' Z Z'
    (S := (⟨τ.sum ρ, m⟩ : ColouredSurface D.CrossingObject (A ⊗ X)).marked)
    (S' := (⟨τ'.sum ρ, m'⟩ : ColouredSurface D.CrossingObject (A' ⊗ X)).marked) (V := V)
    t t' n).subset hs
  obtain ⟨q, hq, e, he, rfl⟩ := exists_strandPairs_parts Z Z' hI hI' hψ hP₁ hP₂ hv hs'
  refine ⟨leftPart τ ρ m, leftPart τ' ρ m', rfl, rfl,
    replaceMap p₁.1 (strandPartsIso Z hI).inv e.1 (strandPartsIso Z hI').hom p₃.1,
    replaceMap p₁.2 (partsIso Z' hI).inv e.2 (partsIso Z' hI').hom p₃.2,
    ⟨q, ⟨W, t₁, n, rfl, h₁, hq⟩, rfl⟩, ?_⟩
  rintro _ q ⟨W', u, n', rfl, -, hq⟩
  have hid := CGP.isBordismEquiv_refl (W'.sum U)
  obtain ⟨u₁, u₂, u', α', β', -, -, hu', hQ₁, hQ₂, hv'⟩ :=
    exists_union_triangulation _ hid (hsum τ ρ) (hsum τ' ρ)
  have hm := mem_strandPairs_parts Z Z' hI hI' hid hQ₁ hQ₂ hv'
    ((strandPairs_orbifoldSystem_eq hθ hr hD hθ' hr' Z Z' (S := (leftPart τ ρ m).marked)
      (S' := (leftPart τ' ρ m').marked) (V := W') u u₁ n').subset hq)
    ((strandPairs_orbifoldSystem_eq hθ hr hD hθ' hr' Z Z' (S := (rightPart τ ρ m).marked)
      (S' := (rightPart τ' ρ m').marked) (V := U) t₂ u₂ 0).subset he)
  have hm' : ((strandPartsIso Z hI).inv ≫ (q.1 ⊗ₘ e.1) ≫ (strandPartsIso Z hI').hom,
      (partsIso Z' hI).inv ≫ (q.2 ⊗ₘ e.2) ≫ (partsIso Z' hI').hom) ∈
      bordismPairs Z Z' (BordismB.Hom.mk W' ▷ X) ⟨τ.sum ρ, m⟩ ⟨τ'.sum ρ, m'⟩ :=
    ⟨W'.sum U, u', _, hx W', hu', hm⟩
  exact comp_mem_bordismPairs hp₁ (comp_mem_bordismPairs hm' hp₃)

end Pairs

end FurtherTheorems.GeneralisedOrbifolds

end
