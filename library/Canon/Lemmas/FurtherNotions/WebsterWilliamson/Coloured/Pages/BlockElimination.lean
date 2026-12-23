import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.SchurComplement
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.CoordinateEquations
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.EntryEquations

/-!
# Block elimination for webs

Let every vertex of a web have a set of indices that is a union of strands on both sides. The minors
of the matrices for the rows and columns in these sets give a semi-invariant function. Where it is
invertible, the entries between the parts of the blocks inside and outside the sets can be
eliminated. The result is a point of the web in which the vertices are cut into these parts.

## Main definitions

* `WebsterWilliamson.Web.IsCut V D`: the sets are unions of strands.
* `WebsterWilliamson.Web.IsCut.web`: the web in which the vertices are cut.
* `WebsterWilliamson.Web.IsCut.cell`: the open substack where the minors are invertible.
* `WebsterWilliamson.Web.IsCut.elimination`: the map between them.
* `WebsterWilliamson.Web.IsCut.fill`: the point of the cell with given entries.

## Main results

* `WebsterWilliamson.Web.IsCut.isAffineBundle_elimination`: the eliminated entries are coordinates
  of the fibres.
* `WebsterWilliamson.Web.IsCut.bijective_mapExactFunctor_comp`: the cohomology of the closed
  substack of the cell where some rows are zero.
-/

open CategoryTheory Matrix Abelian
open scoped Ring

noncomputable section

universe w w'

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace Web

variable {V : Web N} {D : V.Vertex → Set (Fin N)}

variable (V D) in
/-- The strands on both sides of every vertex lie inside or outside a set. -/
structure IsCut : Prop where
  left {a i j} : V.edge (V.left a) i = V.edge (V.left a) j → (i ∈ D a ↔ j ∈ D a)
  right {a i j} : V.edge (V.right a) i = V.edge (V.right a) j → (i ∈ D a ↔ j ∈ D a)

namespace IsCut

variable (h : V.IsCut D)

/-- The web in which the vertices are cut into the parts inside and outside the sets. -/
def web : Web N where
  Vertex := V.Vertex
  Edge := V.Edge
  left := V.left
  right := V.right
  vertex a := refinedBlocks (V.vertex a) (D a)
  edge := V.edge
  vertex_eq_of_left a i j e := (refinedBlocks_eq_iff _ _).2 ⟨V.vertex_eq_of_left a i j e, h.left e⟩
  vertex_eq_of_right a i j e :=
    (refinedBlocks_eq_iff _ _).2 ⟨V.vertex_eq_of_right a i j e, h.right e⟩

section

variable {A : Type*} [CommRing A] (t : V.EdgeMatrices A) (a : V.Vertex)

include h

theorem commute_leftMatrix :
    Commute (coordinateProjector (D a) A) (V.leftMatrix A a t).1.1 :=
  commute_coordinateProjector_iff.2 fun i j hij ↦ (t _).2 i j fun e ↦ hij (h.left e)

theorem commute_rightMatrix :
    Commute (coordinateProjector (D a) A) (V.rightMatrix A a t)⁻¹.1.1 :=
  commute_coordinateProjector_iff.2 fun i j hij ↦ (t _)⁻¹.2 i j fun e ↦ hij (h.right e)

end

variable (V D) in
/-- The entries between the parts of the blocks. -/
abbrev Rest : Type :=
  {p : V.Vertex × Fin N × Fin N // V.vertex p.1 p.2.1 = V.vertex p.1 p.2.2 ∧
    ¬ (p.2.1 ∈ D p.1 ↔ p.2.2 ∈ D p.1)}

/-- The matrix with given entries between the parts of the blocks. -/
def restMatrix {A : Type*} [CommRing A] (v : Rest V D → A) (a : V.Vertex) :
    Matrix (Fin N) (Fin N) A :=
  .of fun i j ↦ Function.extend Subtype.val v 0 (a, i, j)

section

variable {A : Type*} [CommRing A] (v : Rest V D → A)

theorem restMatrix_apply (p : Rest V D) : restMatrix v p.1.1 p.1.2.1 p.1.2.2 = v p :=
  Subtype.val_injective.extend_apply v 0 p

theorem restMatrix_apply_eq_zero (a : V.Vertex) {i j : Fin N}
    (hij : ¬ (V.vertex a i = V.vertex a j ∧ ¬ (i ∈ D a ↔ j ∈ D a))) : restMatrix v a i j = 0 :=
  Function.extend_apply' _ _ _ fun ⟨⟨_, hb⟩, hb'⟩ ↦ by
    subst hb'
    exact hij hb

theorem map_restMatrix {B : Type*} [CommRing B] (f : A →+* B) (a : V.Vertex) :
    (restMatrix v a).map f = restMatrix (f ∘ v) a :=
  Matrix.ext fun i j ↦ (Function.apply_extend f Subtype.val
    (0 : V.Vertex × Fin N × Fin N → A) (a, i, j)).trans
      (congrArg (Function.extend _ (f ∘ v) · (a, i, j)) (funext fun _ ↦ map_zero f))

end

variable (k : Type)

section

variable [CommRing k] [Fintype V.Vertex]

/-- The product of the minors of the matrices of the vertices, for the rows and columns in the
sets. -/
def entry (_h : V.IsCut D) : SemiInvariant (V.stack k) :=
  ⟨fun A _ _ x ↦ ∏ a, (corner (coordinateProjector (D a) A) (V.points A x a).1.1).det,
    fun A B _ _ _ _ f x ↦ by
      rw [map_prod]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      refine (f.toRingHom.map_det _).trans (congrArg det ?_)
      rw [map_corner, RingHom.mapMatrix_apply, map_coordinateProjector]
      rfl,
    fun A _ _ t x ↦ Associated.prod _ _ _ fun a _ ↦ by
      let t' := V.group A t
      change Associated (corner _ ((V.leftMatrix A a t').1.1 * (V.points A x a).1.1 *
        (V.rightMatrix A a t')⁻¹.1.1)).det _
      rw [corner_mul_mul coordinateProjector_mul_self (_h.commute_leftMatrix t' a)
        (_h.commute_rightMatrix t' a), det_mul, det_mul, mul_right_comm]
      exact associated_unit_mul_left _ _ (((isUnit_iff_isUnit_det _).1 (isUnit_corner
        coordinateProjector_mul_self (_h.commute_leftMatrix t' a))).mul ((isUnit_iff_isUnit_det _).1
          (isUnit_corner coordinateProjector_mul_self (_h.commute_rightMatrix t' a))))⟩

/-- The open substack where the minors are invertible. -/
abbrev cell : QuotientStack k :=
  Weil.openSubstack (h.entry k).openPart

section

variable {k} {A : Type} [CommRing A] [Algebra k A] (x : (h.cell k).Points A) (a : V.Vertex)

theorem isUnit_corner :
    IsUnit (corner (coordinateProjector (D a) A) (V.points A x.1 a).1.1) :=
  (isUnit_iff_isUnit_det _).2 (IsUnit.prod_univ_iff.1 x.2 a)

/-- The matrix of a vertex after the elimination. -/
def eliminated : GL (Fin N) A :=
  (isUnit_eliminateBlock coordinateProjector_mul_self (h.isUnit_corner x a)
    (V.points A x.1 a).1.isUnit).unit

theorem eliminated_mem : h.eliminated x a ∈ blockSubgroup (h.web.vertex a) A := by
  refine mem_blockSubgroup_refinedBlocks_iff.2 ⟨forall_apply_eq_zero_iff.2 fun c ↦ ?_,
    commute_eliminateBlock_self coordinateProjector_mul_self⟩
  exact (commute_eliminateBlock (commute_coordinateProjector_self _ _)
    (forall_apply_eq_zero_iff.1 (V.points A x.1 a).2 c)).1

end

/-- The elimination of the entries between the parts of the blocks. -/
def elimination : Map (h.cell k) (h.web.stack k) where
  onGroup A _ _ := .id _
  onPoints {A} _ _ x := (h.web.points A).symm fun a ↦ ⟨h.eliminated x a, h.eliminated_mem x a⟩
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint {A B} _ _ _ _ f x := (h.web.points B).injective <| funext fun a ↦
    Subtype.ext <| Units.ext <| by
      have key := map_eliminateBlock f.toRingHom.mapMatrix (h.isUnit_corner x a)
      rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_coordinateProjector] at key
      exact key.symm
  onPoints_smul {A} _ _ t x := (h.web.points A).injective <| funext fun a ↦
    Subtype.ext <| Units.ext <| by
      let t' := V.group A t
      exact eliminateBlock_mul_mul coordinateProjector_mul_self (h.commute_leftMatrix t' a)
        (h.commute_rightMatrix t' a) (h.isUnit_corner x a) (V.points A x.1 a).1.isUnit

section

variable {k} {A : Type} [CommRing A] [Algebra k A] (y : (h.web.stack k).Points A)
  (v : Rest V D → A) (a : V.Vertex)

omit [Fintype V.Vertex] in
theorem commute_points :
    Commute (coordinateProjector (D a) A) (h.web.points A y a).1.1 :=
  (mem_blockSubgroup_refinedBlocks_iff.1 (h.web.points A y a).2).2

/-- The matrix of a vertex with given entries between the parts of the blocks. -/
def filled : GL (Fin N) A :=
  ((isUnit_insertBlock_iff coordinateProjector_mul_self (p := coordinateProjector (D a) A)
    (m := restMatrix v a)).2 (h.web.points A y a).1.isUnit).unit

omit [Fintype V.Vertex] in
theorem coe_filled : (h.filled y v a).1 =
    insertBlock (coordinateProjector (D a) A) (h.web.points A y a).1.1 (restMatrix v a) :=
  IsUnit.unit_spec _

omit [Fintype V.Vertex] in
theorem filled_mem : h.filled y v a ∈ blockSubgroup (V.vertex a) A := by
  refine forall_apply_eq_zero_iff.2 fun c ↦ ?_
  have hy := (mem_blockSubgroup_refinedBlocks_iff.1 (h.web.points A y a).2).1
  have hv (i j : Fin N) (hij : V.vertex a i ≠ V.vertex a j) : restMatrix v a i j = 0 :=
    restMatrix_apply_eq_zero v a fun h ↦ hij h.1
  rw [coe_filled]
  exact commute_insertBlock (commute_coordinateProjector_self _ _) (forall_apply_eq_zero_iff.1 hy c)
    (forall_apply_eq_zero_iff.1 hv c)

/-- The point of the cell with the block diagonal part `y` and given entries: the matrix of a vertex
is `(1 + x) * y * (1 + x')`. The entries of `x` have rows outside `D a` and columns in `D a`. -/
def fill : (h.cell k).Points A :=
  ⟨(V.points A).symm fun a ↦ ⟨h.filled y v a, h.filled_mem y v a⟩,
    IsUnit.prod_univ_iff.2 fun a ↦ (isUnit_iff_isUnit_det _).1 <| by
      change IsUnit (corner _ (h.filled y v a).1)
      rw [coe_filled]
      exact (eliminateBlock_insertBlock coordinateProjector_mul_self (h.web.points A y a).1.isUnit
        (h.commute_points y a) _).1⟩

theorem elimination_fill : (h.elimination k).onPoints (h.fill y v) = y := by
  refine (h.web.points A).injective <| funext fun a : V.Vertex ↦ Subtype.ext <| Units.ext ?_
  exact (congrArg (eliminateBlock _) (h.coe_filled y v a)).trans (eliminateBlock_insertBlock
    coordinateProjector_mul_self (h.web.points A y a).1.isUnit (h.commute_points y a) _).2

theorem injective_fill : Function.Injective (h.fill y) := by
  intro v v' hv
  funext p
  have key : (h.filled y v p.1.1).1 = (h.filled y v' p.1.1).1 :=
    congr((V.points A ($hv).1 p.1.1).1.1)
  rw [coe_filled, coe_filled, insertBlock_coordinateProjector_inj
    (h.web.points A y p.1.1).1.isUnit (h.commute_points y p.1.1)] at key
  rw [← restMatrix_apply v p, ← restMatrix_apply v' p, key _ _ p.2.2]

theorem exists_fill_eq (x : (h.cell k).Points A) :
    ∃ v, h.fill ((h.elimination k).onPoints x) v = x := by
  let p (a : V.Vertex) := coordinateProjector (D a) A
  let g (a : V.Vertex) := (V.points A x.1 a).1.1
  let m (a : V.Vertex) :=
    g a * p a * (corner (p a) (g a))⁻¹ʳ * p a + p a * (corner (p a) (g a))⁻¹ʳ * p a * g a
  let v (q : Rest V D) : A := m q.1.1 q.1.2.1 q.1.2.2
  have hm (a : V.Vertex) (i j : Fin N) (hb : V.vertex a i ≠ V.vertex a j) : m a i j = 0 :=
    forall_apply_eq_zero_iff.2 (fun c ↦ (commute_eliminateBlock
      (commute_coordinateProjector_self _ _)
        (forall_apply_eq_zero_iff.1 (V.points A x.1 a).2 c)).2) i j hb
  refine ⟨v, Subtype.ext ((V.points A).injective <| funext fun a ↦ Subtype.ext <| Units.ext ?_)⟩
  refine (h.coe_filled _ _ a).trans (.trans ?_
    (insertBlock_eliminateBlock coordinateProjector_mul_self (h.isUnit_corner x a)))
  refine (insertBlock_coordinateProjector_inj (h.eliminated x a).isUnit
    (commute_eliminateBlock_self coordinateProjector_mul_self)).2 fun i j hij ↦ ?_
  by_cases hb : V.vertex a i = V.vertex a j
  · exact restMatrix_apply v ⟨(a, i, j), hb, hij⟩
  · exact (restMatrix_apply_eq_zero v a fun h ↦ hb h.1).trans (hm a i j hb).symm

theorem mapPoint_fill {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) :
    mapPoint f (h.fill y v) = h.fill (mapPoint f y) (f ∘ v) := by
  refine Subtype.ext ((V.points B).injective <| funext fun a ↦ Subtype.ext <| Units.ext ?_)
  have h₁ : (h.filled y v a).1.map f.toRingHom =
      insertBlock (coordinateProjector (D a) B) ((h.web.points A y a).1.1.map f.toRingHom)
        ((restMatrix v a).map f.toRingHom) := by
    rw [coe_filled]
    exact insertBlock_map f.toRingHom
  change (h.filled y v a).1.map f.toRingHom = (h.filled (mapPoint f y) (f ∘ v) a).1
  rw [h₁, map_restMatrix, coe_filled]
  rfl

/-- The fibres are affine spaces. -/
theorem isUniversal_elimination : (h.elimination k).IsUniversal y
    (h.fill (mapPoint (IsScalarTower.toAlgHom k A (MvPolynomial (Rest V D) A)) y) .X) 1 :=
  .of_bijective (x := fun f v ↦ h.fill (mapPoint f y) v) (fun _ _ _ ↦ Function.bijective_id)
    (fun g f v ↦ (h.mapPoint_fill _ v g).trans (by rw [mapPoint_comp]))
    (fun _ _ ↦ h.elimination_fill _ _) fun f x' hx' ↦ by
      obtain ⟨v, hv⟩ := h.exists_fill_eq x'
      rw [hx'] at hv
      exact ⟨v, hv, fun v' hv' ↦ h.injective_fill _ (hv'.trans hv.symm)⟩

/-- The equations of rows of the columns in the sets, on the fibres. -/
theorem entryIdeal_fill {R : V.Vertex → Set (Fin N)} (hR : ∀ a, Disjoint (R a) (D a)) :
    entryIdeal (W := V) (fun a ↦ {p | p.1 ∈ R a ∧ p.2 ∈ D a}) (h.fill y v).1 =
      Ideal.span (v '' {p | p.1.2.1 ∈ R p.1.1 ∧ p.1.2.2 ∈ D p.1.1}) := by
  have key (a : V.Vertex) (I : Ideal A) {i : Fin N} (hi : i ∈ R a) :
      (∀ j ∈ D a, (h.filled y v a).1 i j ∈ I) ↔ ∀ j ∈ D a, restMatrix v a i j ∈ I := by
    rw [coe_filled]
    exact insertBlock_apply_mem_iff (h.web.points A y a).1.isUnit (h.commute_points y a) I
      ((hR a).notMem_of_mem_left hi)
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨a, ⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    refine (key a _ hi).2 (fun l hl ↦ ?_) j hj
    by_cases hb : V.vertex a i = V.vertex a l
    · have hil : ¬ (i ∈ D a ↔ l ∈ D a) := fun h ↦ (hR a).notMem_of_mem_left hi (h.2 hl)
      exact Ideal.subset_span ⟨⟨(a, i, l), hb, hil⟩, ⟨hi, hl⟩, (restMatrix_apply v _).symm⟩
    · exact restMatrix_apply_eq_zero v a (fun h ↦ hb h.1) ▸ zero_mem _
  · rintro _ ⟨p, ⟨hi, hj⟩, rfl⟩
    rw [← restMatrix_apply v p]
    refine (key p.1.1 _ hi).1 (fun l hl ↦ ?_) _ hj
    exact Ideal.subset_span ⟨p.1.1, (p.1.2.1, l), ⟨hi, hl⟩, rfl⟩

theorem isAffineBundle_elimination : (h.elimination k).IsAffineBundle (Rest V D) :=
  fun _ _ _ y ↦ ⟨_, _, h.isUniversal_elimination y⟩

end

end

section Cohomology

variable {k} [Field k] [Fintype k] [Fintype V.Vertex] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

open Charts FurtherNotions.WebsterWilliamson

/-- The web after the elimination has the same cohomology as the closed substack of the cell where
some rows of the columns in the sets are zero. -/
theorem bijective_mapExactFunctor_comp
    [HasExt.{w} (Sheaf (etaleTopology (h.cell k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    [HasExt.{w'} (Sheaf (etaleTopology (h.web.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))]
    {R : V.Vertex → Set (Fin N)} (hR : ∀ a, Disjoint (R a) (D a))
    (hE : V.IsBlockUnion fun a ↦ {p | p.1 ∈ R a ∧ p.2 ∈ D a}) (b : ℤ)
    {Y : Sheaf (etaleTopology (h.cell k) F) (ModuleCat.{0} ℤ_[ℓ])}
    {s : constantSheaf F ℓ ∅ b ⟶ Y} (hs : IsOpenQuotient (openSubstack_of_hom F
      (openPreimage (h.entry k).openPart.inclusion (nonzeroPart hE k))) s)
    (X : Sheaf (etaleTopology (h.web.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    Function.Bijective fun x : Ext X (constantSheaf F ℓ ∅ b) n ↦
      (x.mapExactFunctor (inverseImage h.isAffineBundle_elimination.isSmooth ℤ_[ℓ])).comp
        (Ext.mk₀ ((constantIso F h.isAffineBundle_elimination.isSmooth ℓ b).hom ≫ s))
          (add_zero n) := by
  let E : Equations (h.web.stack k) := ⟨fun _ ↦ ⊥, fun _ _ ↦ Ideal.map_bot, fun _ _ ↦ le_rfl⟩
  let E' := (entryEquations hE k).comap (h.entry k).openPart.inclusion
  let Z : Set (Rest V D) := {p | p.1.2.1 ∈ R p.1.1 ∧ p.1.2.2 ∈ D p.1.1}
  have h₀ (q : Chart (h.web.stack k) F) (hq : openSubstack F E.openPart q) :
      ⊥ ∈ etaleTopology (h.web.stack k) F q :=
    fun P ↦ (P.2.ne_top (top_le_iff.1 ((show ⊥ = ⊤ from hq).ge.trans bot_le))).elim
  refine Equations.bijective_mapExactFunctor_comp_of_coordinates _ (E := E) (E' := E') b
    (s := 𝟙 _) (.of_isIso h₀ _) hs (Z := Z) ?_ (fun A _ _ y ↦ ⟨_, _, h.isUniversal_elimination y,
      (h.entryIdeal_fill _ _ hR).trans ?_⟩) X n
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  · rw [Ideal.map_bot, bot_sup_eq]

end Cohomology

end IsCut

end Web

end WebsterWilliamson
