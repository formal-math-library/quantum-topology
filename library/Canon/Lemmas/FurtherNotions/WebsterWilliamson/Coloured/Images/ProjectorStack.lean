import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.BlockProjectors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence

/-!
# The stack of the projectors on the edges of a web

Let the strands of the edges of a web be cut into two parts. The vector bundles of the strands are
the sums of those of the parts, and the projectors to the first summands determine the parts
locally. The projectors form an affine scheme over every chart of the quotient stack of the web.

## Main definitions

* `WebsterWilliamson.Web.projectors W D k`: the stack of the projectors.
* `WebsterWilliamson.Web.toProjectors`: the map from the web in which the strands are cut.
* `WebsterWilliamson.Web.projectorAdjunction`: the fibre products with charts of the web.

## Main results

* `WebsterWilliamson.Web.isLocalEquivalence_toProjectors`
* `WebsterWilliamson.Web.isUniversal_ofProjectors`: the fibre over a point.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace Web

variable {N : ℕ} (W : Web N) (D : W.Edge → Set (Fin N)) (k : Type) [CommRing k]

/-- The stack of the projectors on the edges of a web. -/
def projectors : QuotientStack k :=
  QuotientStack.mk (W.stack k).group
    { obj A := (W.stack k).space.obj A × ∀ x, BlockProjector (W.edge x) (D x) A
      map f := ↾Prod.map ((W.stack k).space.map f) fun p x ↦ (p x).map f.hom.toRingHom }
    (fun A ↦
      letI := (W.stack k).2.2.2.1 A
      { smul g x := (g • x.1, fun e ↦ W.group A g e • x.2 e)
        one_smul x := Prod.ext (one_smul _ _) (funext fun e ↦ one_smul _ _)
        mul_smul g h x := Prod.ext (mul_smul _ _ _) (funext fun e ↦ mul_smul _ _ _) })
    (fun f g x ↦ Prod.ext ((W.stack k).space_map_smul f g x.1)
      (funext fun e ↦ BlockProjector.map_smul f.hom.toRingHom _ _))

variable {W D} in
/-- An invertible block diagonal matrix commutes with a coordinate projector, if and only if it is
block diagonal for the finer partition. -/
theorem smul_coordinate_eq_iff {A : Type*} [CommRing A] {x : W.Edge}
    {g : blockSubgroup (W.edge x) A} :
    g • BlockProjector.coordinate (W.edge x) (D x) A = .coordinate _ _ _ ↔
      g.1 ∈ blockSubgroup ((W.refined D).edge x) A := by
  rw [BlockProjector.smul_eq_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [BlockProjector.coordinate_matrix, coordinateProjector, mul_diagonal, diagonal_mul]
  change _ ↔ (refinedBlocks (W.edge x) (D x) i ≠ refinedBlocks (W.edge x) (D x) j → _)
  rw [Ne, refinedBlocks_eq_iff, not_and]
  by_cases hi : i ∈ D x <;> by_cases hj : j ∈ D x
  · simp [hi, hj]
    exact g.2 i j
  · simp [hi, hj, eq_comm]
  · simp [hi, hj, eq_comm]
  · simp [hi, hj]
    exact g.2 i j

/-- The projectors to the first parts of the strands. -/
def toProjectors : QuotientStack.Map ((W.refined D).stack k) (W.projectors D k) where
  onGroup := ((W.fromRefined D).map k).onGroup
  onPoints x := (((W.fromRefined D).map k).onPoints x, fun _ ↦ .coordinate _ _ _)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint f _ := Prod.ext rfl (funext fun e ↦
    BlockProjector.ext (map_coordinateProjector (D e) f.toRingHom).symm)
  onPoints_smul {A} _ _ g x := Prod.ext (((W.fromRefined D).map k).onPoints_smul g x)
    (funext fun e ↦ (smul_coordinate_eq_iff.2 ((W.refined D).group A g e).2).symm)

section

variable {W D k} {A : Type} [CommRing A] [Algebra k A]

theorem bijective_onPoints_fromRefined :
    Function.Bijective (((W.fromRefined D).map k).onPoints (A := A)) :=
  Hom.bijective_onPoints (fun _ _ _ ↦ id) Function.bijective_id A

/-- A point is in the image, if its projectors are conjugate to coordinate projectors. -/
theorem exists_smul_onPoints_eq (y : (W.stack k).Points A)
    {P : ∀ x, BlockProjector (W.edge x) (D x) A}
    (h : ∀ x, ∃ g : blockSubgroup (W.edge x) A, g • P x = .coordinate _ _ _) :
    ∃ (x : ((W.refined D).stack k).Points A) (g : (W.projectors D k).Group A),
      g • (W.toProjectors D k).onPoints x = ((y, P) : (W.stack k).Points A × _) := by
  choose g hg using h
  let g' : (W.stack k).Group A := (W.group A).symm g
  obtain ⟨x, hx⟩ := bijective_onPoints_fromRefined (W := W) (D := D).2 (g' • y)
  refine ⟨x, g'⁻¹, Prod.ext ?_ (funext fun e ↦ ?_)⟩
  · exact (congrArg (g'⁻¹ • ·) hx).trans (inv_smul_smul g' y)
  · exact (congrArg ((g e)⁻¹ • ·) (hg e).symm).trans (inv_smul_smul (g e) (P e))

end

variable {W D k} in
theorem onGroup_toProjectors_injective {A : Type} [CommRing A] [Algebra k A] :
    Function.Injective ((W.toProjectors D k).onGroup A) := fun _ _ hgh ↦
  ((W.refined D).group A).injective <| funext fun x ↦ Subtype.ext congr((W.group A $hgh x).1)

/-- Projectors with the ranks of the first parts come locally from a decomposition. -/
theorem isLocalEquivalence_toProjectors [Finite W.Edge] :
    (W.toProjectors D k).IsLocalEquivalence where
  existsUnique {A} _ _ x y h hxy := by
    let h' : (W.stack k).Group A := h
    have hg (e) := smul_coordinate_eq_iff.1 congr(($hxy).2 e)
    let g : ((W.refined D).stack k).Group A :=
      ((W.refined D).group A).symm fun e ↦ ⟨(W.group A h' e).1, hg e⟩
    refine ⟨g, ⟨bijective_onPoints_fromRefined.1 ?_, rfl⟩,
      fun g' hg' ↦ onGroup_toProjectors_injective hg'.2⟩
    exact (((W.fromRefined D).map k).onPoints_smul g x).trans congr(($hxy).1)
  exists_lift {A} _ _ I hI y x h hxy := by
    obtain ⟨y, P⟩ : (W.stack k).Points A × ∀ x, BlockProjector (W.edge x) (D x) A := y
    obtain ⟨h, rfl⟩ := W.surjective_mapGroup (k := k) hI h
    obtain ⟨x', g, hg⟩ := exists_smul_onPoints_eq y (P := P) fun e ↦ by
      have h₁ : blockSubgroup.map _ (Ideal.Quotient.mk I) (W.group A h e) •
        BlockProjector.coordinate (W.edge e) (D e) (A ⧸ I) = (P e).map (Ideal.Quotient.mk I) :=
          congr(($hxy).2 e)
      obtain ⟨g, hg⟩ := BlockProjector.exists_smul_eq_of_map_eq hI
        (p := (W.group A h e)⁻¹ • P e) (by
          rw [BlockProjector.map_smul, ← h₁, map_inv, inv_smul_smul])
      exact ⟨g * (W.group A h e)⁻¹, by rw [mul_smul, hg]⟩
    exact ⟨x', g, hg⟩
  exists_etale {A} _ _ y 𝔭 := by
    obtain ⟨y, P⟩ : (W.stack k).Points A × ∀ x, BlockProjector (W.edge x) (D x) A := y
    have := Fintype.ofFinite W.Edge
    have hs (e) : ∃ s, (mixedRows (P e).matrix s).det ∉ 𝔭.asIdeal := by
      by_contra! h
      exact 𝔭.2.ne_top ((Ideal.eq_top_iff_one _).2
        (sum_det_mixedRows (P e).matrix ▸ Ideal.sum_mem _ fun s _ ↦ h s))
    choose s hs using hs
    let a := ∏ e, (mixedRows (P e).matrix (s e)).det
    let B := Localization.Away a
    obtain ⟨x, g, hg⟩ := exists_smul_onPoints_eq (mapPoint (IsScalarTower.toAlgHom k A B) y)
      (P := fun e ↦ (P e).map (algebraMap A B)) fun e ↦
        BlockProjector.exists_smul_eq (s := s e) (by
          rw [BlockProjector.map_matrix, ← map_mixedRows, ← RingHom.mapMatrix_apply,
            ← RingHom.map_det]
          exact isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem
            (fun e ↦ (mixedRows (P e).matrix (s e)).det) (Finset.mem_univ e)))
              (IsLocalization.Away.algebraMap_isUnit a))
    refine ⟨B, _, inferInstance, inferInstance, inferInstance, x, g, .of_isLocalizationAway a, ?_,
      hg⟩
    rw [PrimeSpectrum.localization_away_comap_range B a]
    exact fun h ↦ ((𝔭.2.prod_mem_iff).1 h).elim fun e he ↦ hs e he.2

/-- The projection of the stack of the projectors. -/
def ofProjectors : QuotientStack.Map (W.projectors D k) (W.stack k) where
  onGroup _ _ _ := .id _
  onPoints x := x.1
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul _ _ := rfl

variable {k} in
/-- The fibre over a point is the variety of the projectors. -/
theorem isUniversal_ofProjectors {A : Type} [CommRing A] [Algebra k A] (y : (W.stack k).Points A) :
    (W.ofProjectors D k).IsUniversal y ((mapPoint (IsScalarTower.toAlgHom k A _) y,
      BlockProjector.universal W.edge D A) :
        (W.stack k).Points (BlockProjector.UniversalRing W.edge D A) × _) 1 where
  smul_onPoints := one_smul _ _
  existsUnique {C} _ _ f x' h' hx' := by
    obtain ⟨x', P⟩ : (W.stack k).Points C × ∀ x, BlockProjector (W.edge x) (D x) C := x'
    let h' : (W.stack k).Group C := h'
    have hx' : h' • x' = mapPoint f y := hx'
    let : Algebra A C := f.toRingHom.toAlgebra
    have : IsScalarTower k A C := .of_algHom f
    let Q (e) : BlockProjector (W.edge e) (D e) C := W.group C h' e • P e
    let l : BlockProjector.UniversalRing W.edge D A →ₐ[k] C :=
      (BlockProjector.lift A Q).restrictScalars k
    have hl : l.comp (IsScalarTower.toAlgHom k A _) = f :=
      AlgHom.ext (BlockProjector.lift A Q).commutes
    refine ⟨(l, h'), ⟨hl, Prod.ext ?_ (funext fun e ↦
      (BlockProjector.map_lift_universal Q e).symm), ?_⟩, ?_⟩
    · exact hx'.trans ((congrArg (mapPoint · y) hl.symm).trans (mapPoint_comp _ _ _))
    · exact (congrArg (· * h') (map_one _)).trans (one_mul _)
    · rintro ⟨σ, g⟩ ⟨h₁, h₂, h₃⟩
      obtain rfl : g = h' := ((congrArg (· * g) (map_one _)).trans (one_mul _)).symm.trans h₃
      let τ : BlockProjector.UniversalRing W.edge D A →ₐ[A] C := ⟨σ.toRingHom, fun a ↦ congr($h₁ a)⟩
      have hτ : τ = BlockProjector.lift A Q := BlockProjector.hom_ext fun e ↦
        congr($h₂.2 e).symm.trans (BlockProjector.map_lift_universal Q e).symm
      exact Prod.ext (AlgHom.ext fun b ↦ congr($hτ b)) rfl

theorem isSmooth_ofProjectors : (W.ofProjectors D k).IsSmooth :=
  QuotientStack.Map.IsSmooth.of_isUniversal fun A _ _ y ↦
    ⟨BlockProjector.UniversalRing W.edge D A, _, _, _, inferInstance, _, _,
      BlockProjector.formallySmooth_universalRing W.edge D A, W.isUniversal_ofProjectors D y⟩

section Charts

variable {W D} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [Finite W.Edge]

instance finiteType_universalRing (q : Chart (W.stack k) F) :
    Algebra.FiniteType F (BlockProjector.UniversalRing W.edge D q.ring) :=
  .trans (S := q.ring) inferInstance inferInstance

variable (D) in
/-- The projectors over a chart. -/
def projectorChart (q : Chart (W.stack k) F) : Chart (W.projectors D k) F :=
  (W.isUniversal_ofProjectors D q.point).chart

variable (D) in
/-- The projection of the projectors over a chart. -/
def projectorProjection (q : Chart (W.stack k) F) :
    (chartMap (W.isSmooth_ofProjectors D k)).obj (projectorChart D q) ⟶ q :=
  (W.isUniversal_ofProjectors D q.point).projection (W.isSmooth_ofProjectors D k)

theorem bijective_projectorProjection (q : Chart (W.stack k) F)
    (p : Chart (W.projectors D k) F) : Function.Bijective fun f : p ⟶ projectorChart D q ↦
      (chartMap (W.isSmooth_ofProjectors D k)).map f ≫ projectorProjection D q :=
  (W.isUniversal_ofProjectors D q.point).bijective_projection (W.isSmooth_ofProjectors D k) p

variable (W D k F) in
/-- The projectors over the charts are adjoint to the projection. -/
def projectorAdjunction : chartMap (F := F) (W.isSmooth_ofProjectors D k) ⊣
    chartPullback (W.isSmooth_ofProjectors D k) (projectorProjection D)
      bijective_projectorProjection :=
  chartAdjunction _ _ _

theorem counit_projectorAdjunction (q : Chart (W.stack k) F) :
    (W.projectorAdjunction D k F).counit.app q = projectorProjection D q :=
  (congrArg (· ≫ projectorProjection D q)
    ((chartMap (W.isSmooth_ofProjectors D k)).map_id _)).trans (Category.id_comp _)

end Charts

end Web

end WebsterWilliamson
