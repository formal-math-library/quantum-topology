import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ColumnWebs
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ProjectorStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality

/-!
# Maps of the stacks of projectors

A projector that is block diagonal for a partition is one for every coarser partition. So a map of
webs gives a map of the stacks of the projectors on their edges.

## Main definitions

* `WebsterWilliamson.BlockProjector.coarsen`: projectors for a coarser partition.
* `WebsterWilliamson.Web.Hom.mapProjectors`: the map of the stacks of projectors.

## Main results

* `WebsterWilliamson.Web.Hom.isSmooth_mapProjectors`: the map is smooth, if the target has no
  vertices.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {N : ℕ}

namespace BlockProjector

variable {b b' : Fin N → Fin N} {D D' : Set (Fin N)} {A B : Type*} [CommRing A] [CommRing B]
  (h : ∀ i j, b' i = b' j → b i = b j) (hD : D' = D)

/-- A projector for a partition, as one for a coarser partition. -/
@[simps]
def coarsen (p : BlockProjector b' D' A) : BlockProjector b D A where
  matrix := p.matrix
  mul_self := p.mul_self
  apply_eq_zero i j hij := p.apply_eq_zero i j fun h' ↦ hij (h i j h')
  charpoly_eq := charpoly_eq_of_forall_isMaximal p.mul_self
    (fun i j hij ↦ p.apply_eq_zero i j fun h' ↦ hij (h i j h')) fun P _ c ↦ by
      subst hD
      let : Field (A ⧸ P) := Ideal.Quotient.field P
      let q := p.map (Ideal.Quotient.mk P)
      obtain ⟨s, hs⟩ : ∃ s, (mixedRows q.matrix s).det ≠ 0 := by
        by_contra! h
        exact one_ne_zero
          ((sum_det_mixedRows q.matrix).symm.trans (Finset.sum_eq_zero fun s _ ↦ h s))
      obtain ⟨g, hg⟩ := exists_smul_eq (isUnit_iff_ne_zero.2 hs)
      let g' : blockSubgroup b (A ⧸ P) := blockSubgroup.inclusion _ h g
      have hq : q.matrix = (g'⁻¹ • coordinate b D' (A ⧸ P)).matrix :=
        (congrArg matrix (inv_smul_eq_iff.2 hg.symm)).symm
      rw [← charpoly_map, Matrix.map_mul, map_coordinateProjector]
      exact (congrArg (fun M ↦ (M * coordinateProjector (b ⁻¹' {c}) _).charpoly) hq).trans
        ((g'⁻¹ • coordinate b D' (A ⧸ P)).charpoly_eq c)

theorem map_coarsen (f : A →+* B) (p : BlockProjector b' D' A) :
    (p.coarsen h hD).map f = (p.map f).coarsen h hD :=
  BlockProjector.ext rfl

theorem coarsen_smul (g : blockSubgroup b' A) (p : BlockProjector b' D' A) :
    (g • p).coarsen h hD = blockSubgroup.inclusion A h g • p.coarsen h hD :=
  BlockProjector.ext rfl

/-- Projectors that agree modulo an ideal with square zero are conjugate under a matrix that is one
modulo the ideal. -/
theorem exists_smul_eq_of_map_eq_map {I : Ideal A} (hI : I ^ 2 = ⊥) {p q : BlockProjector b D A}
    (hpq : p.map (Ideal.Quotient.mk I) = q.map (Ideal.Quotient.mk I)) :
    ∃ g : blockSubgroup b A, blockSubgroup.map b (Ideal.Quotient.mk I) g = 1 ∧ g • p = q := by
  let f := (Ideal.Quotient.mk I).mapMatrix (m := Fin N)
  have hm : f p.matrix = f q.matrix := congrArg matrix hpq
  have hq : f q.matrix * f q.matrix = f q.matrix := (map_mul f _ _).symm.trans (by rw [q.mul_self])
  have h₁ (p : BlockProjector b D A) (i j) (hij : b i ≠ b j) :
      (1 - p.matrix : Matrix _ _ A) i j = 0 := by
    rw [Matrix.sub_apply, p.apply_eq_zero i j hij, one_apply_ne fun h ↦ hij (congrArg b h),
      sub_zero]
  obtain ⟨g, hg, hg'⟩ := blockSubgroup.exists_map_eq (b := b) hI (g := 1)
    (M := q.matrix * p.matrix + (1 - q.matrix) * (1 - p.matrix)) (by
      change f _ = 1
      rw [map_add, map_mul, map_mul, map_sub, map_sub, map_one, hm, sub_mul, mul_sub, mul_sub, hq]
      simp) fun i j hij ↦ by
        rw [Matrix.add_apply, mul_apply_eq_zero q.apply_eq_zero p.apply_eq_zero i j hij,
          mul_apply_eq_zero (h₁ q) (h₁ p) i j hij, add_zero]
  refine ⟨g, hg', smul_eq_iff.2 ?_⟩
  rw [hg]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, p.mul_self]
  simp only [← mul_assoc, q.mul_self]
  abel

end BlockProjector

namespace Web.Hom

variable {W W' : Web N} (f : W'.Hom W) {D : W.Edge → Set (Fin N)} {D' : W'.Edge → Set (Fin N)}
  (hD : ∀ x, D' (f.edge x) = D x) (k : Type) [CommRing k]

/-- The map of the stacks of projectors. -/
def mapProjectors : QuotientStack.Map (W'.projectors D' k) (W.projectors D k) where
  onGroup := (f.map k).onGroup
  onPoints x := ((f.map k).onPoints x.1, fun y ↦ (x.2 (f.edge y)).coarsen (f.edge_eq y) (hD y))
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul g x := Prod.ext ((f.map k).onPoints_smul g x.1) rfl

/-- The map of the webs in which the strands are cut. -/
def mapRefined : (W'.refined D').Hom (W.refined D) :=
  (f.comp (W'.fromRefined D')).toRefined fun x _ _ h ↦ hD x ▸ ((refinedBlocks_eq_iff _ _).1 h).2

theorem toProjectors_comp_mapRefined : (W.toProjectors D k).comp ((f.mapRefined hD).map k) =
    (f.mapProjectors hD k).comp (W'.toProjectors D' k) :=
  QuotientStack.Map.ext (fun A _ _ _ ↦ (W.group A).injective (funext fun _ ↦
    Subtype.ext (Units.ext rfl))) fun A _ _ _ ↦ Prod.ext ((W.points A).injective (funext fun _ ↦
      Subtype.ext (Units.ext rfl))) (funext fun x ↦ BlockProjector.ext
        (congrArg (coordinateProjector · A) (hD x).symm))

/-- The map is smooth, if the target has no vertices. -/
theorem isSmooth_mapProjectors [IsEmpty W.Vertex] : (f.mapProjectors hD k).IsSmooth := by
  intro A _ _ x hx B _ _ I hI y g t ht
  let θ := f.mapProjectors hD k
  obtain ⟨t, rfl⟩ : ∃ t' : (W.projectors D k).Group B, mapGroup (Ideal.Quotient.mkₐ k I) t' = t :=
    W.surjective_mapGroup hI t
  -- lift the point
  let x' := mapPoint g x
  choose z hz using fun a ↦ blockSubgroup.surjective_map (W'.vertex a) hI (W'.points _ x'.1 a)
  choose p hp using fun e ↦ BlockProjector.exists_map_eq hI (x'.2 e)
  let z' : (W'.projectors D' k).Points B := ((W'.points B).symm z, p)
  have hz' : mapPoint (Ideal.Quotient.mkₐ k I) z' = x' :=
    Prod.ext ((W'.points _).injective (funext hz)) (funext hp)
  -- the projectors of the image are conjugate
  have h : mapPoint (Ideal.Quotient.mkₐ k I) (θ.onPoints z') =
      mapPoint (Ideal.Quotient.mkₐ k I) (t⁻¹ • y) := by
    rw [← θ.onPoints_mapPoint, hz', mapPoint_smul, ← ht, map_inv, inv_smul_smul]
    exact θ.onPoints_mapPoint g x
  choose u hu hu' using fun e ↦ BlockProjector.exists_smul_eq_of_map_eq_map hI congr(($h).2 e)
  let u' : (W.projectors D k).Group B := (W.group B).symm u
  have h₁ : mapGroup (Ideal.Quotient.mkₐ k I) u' = 1 := (W.group _).injective (funext hu)
  have h₂ : u' • θ.onPoints z' = t⁻¹ • y :=
    Prod.ext ((W.points B).injective (funext isEmptyElim)) (funext hu')
  obtain ⟨g', s, h₃, h₄, h₅⟩ := hx B I hI z' g 1 (by rw [one_smul, hz'])
  refine ⟨g', t * (u' * θ.onGroup B s), h₃, ?_, ?_⟩
  · rw [map_mul, map_mul, h₁, ← θ.onGroup_mapGroup, h₄, map_one, mul_one, mul_one]
  · rw [mul_smul, mul_smul, ← θ.onPoints_mapPoint, ← θ.onPoints_smul, h₅, h₂, smul_inv_smul]

end Web.Hom

end WebsterWilliamson
