import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SliceTriples
import Canon.Lemmas.InfinityCat.CoherentSlicePushout
import Canon.Lemmas.InfinityCat.CoherentStrictSquare
import Canon.Lemmas.InfinityCat.CoherentStrictPushout

/-!
# A strict pushout square is a pushout square of the coherent nerve

Let a commutative square in a simplicial category with Kan mapping objects be a pushout on the
simplices of the mapping objects out of it, precomposition with the two maps out of the first
corner being Kan fibrations.  Then the square of the coherent nerve given by it is a pushout
square, not just some square with the same corners: it lifts to the slice under the first corner,
and its two ends are initial triples there (Lurie, *Higher topos theory*, Theorem 4.2.4.1).

## Main results

* `FoundationalLemmas.SigmaInfinity.isPushoutSquare_of_square_in_slice`
* `FoundationalLemmas.SigmaInfinity.isPushoutSquare_strictSquare_of_strictPushout`
-/

universe w v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat Limits HomotopicalAlgebra SSet.modelCategoryQuillen SSet.ArrowRetraction

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- **A square over a left fibration with initial triples at both ends is a pushout square below
any left fibration.** -/
theorem isPushoutSquare_of_square_in_slice {K Z N : SSet.{u}} [Quasicategory K] [Quasicategory N]
    {v : K ⟶ N} (hv : leftFibrations v) {z : Z ⟶ K} (hz : leftFibrations z)
    (φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K) (ψ : (Δ[1] : SSet.{u}) ⟶ Z) (hψ : ψ ≫ z = ι₁ ≫ φ)
    (h : ∀ (i : Fin 2) (t : (arrowTriples (SSet.const
        (φ.app _ (unitSquareVertex i 0)) : (Δ[0] : SSet.{u}) ⟶ K) z) _⦋0⦌),
      lift (SSet.const t) (𝟙 Δ[1]) ≫ toHomotopy (tripleArrow _ z) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ φ →
        (tripleEnd _ z).app _ t = ψ.app _ (stdSimplex.obj₀Equiv.symm i) → IsStronglyInitial t) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (φ ≫ v))
      ((unitSquareTriangle 1 0).map (φ ≫ v)) := by
  let σ : (Δ[1] : SSet.{u}) ⟶ K := ι₀ ≫ φ
  let e : Δ[1] ⟶ arrowTriples σ z := triplesLift σ z (𝟙 _) (toArrows φ) ψ
    (by rw [Category.id_comp, comp_source, toHomotopy_toArrows])
    (by rw [comp_target, toHomotopy_toArrows, hψ])
  let k : Fin 2 → ((Δ[0] : SSet.{u}) ⟶ Δ[1]) := fun i =>
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hk : ∀ i : Fin 2, k i ≫ σ = SSet.const (φ.app _ (unitSquareVertex i 0)) := fun i => by
    rw [SSet.const_comp]
    exact congrArg SSet.const (congrArg (φ.app _)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  let T : ∀ i : Fin 2, (Δ[0] : SSet.{u}) ⟶ arrowTriples
      (SSet.const (φ.app _ (unitSquareVertex i 0)) : (Δ[0] : SSet.{u}) ⟶ K) z := fun i =>
    triplesLift _ z (𝟙 _) (k i ≫ toArrows φ) (k i ≫ ψ)
      (by rw [Category.id_comp, Category.assoc, comp_source, toHomotopy_toArrows, hk i])
      (by rw [Category.assoc, comp_target, toHomotopy_toArrows, Category.assoc, hψ])
  let t := fun i => SSet.yonedaEquiv (T i)
  have hTe : ∀ i, T i ≫ arrowTriplesMap (k i) (hk i) z = k i ≫ e := fun i => by
    refine triples_ext ?_ ?_ ?_ <;> simp only [e, T, Category.assoc, arrowTriplesMap_point,
      arrowTriplesMap_arrow, arrowTriplesMap_end, triplesLift_point, triplesLift_point_assoc,
      triplesLift_arrow, triplesLift_end, Category.id_comp, Category.comp_id]
  have ht : ∀ i, e.app _ (stdSimplex.obj₀Equiv.symm i) =
      (arrowTriplesMap (k i) (hk i) z).app _ (t i) := fun i => by
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp (T i) _)
    rw [hTe]
    exact ((congrArg SSet.yonedaEquiv (SSet.const_comp _ e)).trans
      (SSet.yonedaEquiv_const _)).symm
  have hti : ∀ i, IsStronglyInitial (t i) := fun i => by
    refine h i (t i) ?_ ?_
    · have e' : lift (SSet.const (t i)) (𝟙 Δ[1]) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Δ[1]) ≫ T i ▷ Δ[1] := by
        have hT : T i = SSet.const (t i) :=
          (SSet.yonedaEquiv.symm_apply_apply (T i)).symm.trans (SSet.yonedaEquiv_symm_zero _)
        rw [lift_whiskerRight, hT, SSet.comp_const]
      rw [e', Category.assoc, ← toHomotopy_comp, triplesLift_arrow, toHomotopy_comp,
        toHomotopy_toArrows, ← Category.assoc, lift_whiskerRight]
      exact congrArg (fun a => lift a (𝟙 Δ[1]) ≫ φ) (SSet.comp_const _ _)
    · refine (SSet.yonedaEquiv_comp (T i) _).symm.trans ?_
      rw [triplesLift_end]
      exact (congrArg SSet.yonedaEquiv (SSet.const_comp _ ψ)).trans (SSet.yonedaEquiv_const _)
  have hx₀ : IsStronglyInitial ((arrowTriplesMap (k 0) (hk 0) z).app _ (t 0)) :=
    isStronglyInitial_arrowTriplesMap_start hz (hk 0) (hti 0)
  have hp := isPushoutSquare_toHomotopy_of_initial_triples hv hz (hk 1) hx₀ (hti 1) e (ht 0)
    (ht 1) (triplesLift_point _ _ _ _ _ _ _)
  have he : e ▷ Δ[1] ≫ toHomotopy (tripleArrow σ z) ≫ v = φ ≫ v := by
    rw [← Category.assoc, ← toHomotopy_comp, triplesLift_arrow, toHomotopy_toArrows]
  rwa [he] at hp

section Coherent

open CoherentNerve (sPrecomp sComp constSimplex)

attribute [local instance 2000] Preorder.smallCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of an identity in the slice under its source is strongly initial. -/
theorem isStronglyInitial_edgeVertex_id [∀ X Y : C, SSet.KanComplex (sHom X Y)] {a : C}
    {g : a ⟶ a} (hg : g = 𝟙 a) : IsStronglyInitial
      (altSlice.edgeVertex (CoherentNerve.vertexOf a) (CoherentNerve.morphismEdge g)) := by
  subst hg
  let A := AsSmall.{max u v} (Discrete PUnit.{1})
  let o : A := AsSmall.up.obj ⟨PUnit.unit⟩
  have := CoherentNerve.isStronglyInitial_underFamily (G := (Functor.const A).obj a) o
  rwa [CoherentNerve.toUnderSlice_underFamily_app] at this

variable (S : Fin 2 × Fin 2 ⥤ C)

/-- A map of corners of a commutative square. -/
abbrev cornerMap (c c' : Fin 2 × Fin 2) (h : c ≤ c' := by decide) : S.obj c ⟶ S.obj c' :=
  S.map (homOfLE h)

/-- The square as a diagram on a small category. -/
abbrev smallSquare : AsSmall.{max u v} (Fin 2 × Fin 2) ⥤ C :=
  AsSmall.down ⋙ S

/-- The maps out of the first corner of the square. -/
def squareFamily : (Functor.const (AsSmall.{max u v} (Fin 2 × Fin 2))).obj (S.obj (0, 0)) ⟶
    smallSquare S where
  app x := S.map (homOfLE ⟨Fin.zero_le _, Fin.zero_le _⟩)
  naturality x y g := by
    exact (Category.id_comp _).trans ((congrArg S.map (Subsingleton.elim _ _)).trans
      (S.map_comp _ _))

/-- A side of the square, given by a monotone map of the interval into its corners. -/
abbrev sideFunctor (l : Fin 2 →o Fin 2 × Fin 2) :
    AsSmall.{w} (Fin 2) ⥤ AsSmall.{w} (Fin 2 × Fin 2) :=
  AsSmall.down ⋙ l.monotone.functor ⋙ AsSmall.up

/-- The maps out of the start of a side of the square. -/
def sideFamily (l : Fin 2 →o Fin 2 × Fin 2) :
    (Functor.const (AsSmall.{max u v} (Fin 2))).obj (S.obj (l 0)) ⟶
      sideFunctor.{max u v} l ⋙ smallSquare S where
  app x := S.map (homOfLE (l.monotone (Fin.zero_le _)))
  naturality x y g := by
    exact (Category.id_comp _).trans ((congrArg S.map (Subsingleton.elim _ _)).trans
      (S.map_comp _ _))

/-- The interval as the nerve of a small category. -/
def intervalToNerve : (Δ[1] : SSet.{w}) ⟶ nerve (AsSmall.{w} (Fin 2)) where
  app _ := ↾fun x => (stdSimplex.asOrderHom x).monotone.functor ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The unit square as the nerve of a small category. -/
def squareToNerve : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ nerve (AsSmall.{w} (Fin 2 × Fin 2)) where
  app _ := ↾fun x => (CoherentNerve.squareVertices x).monotone.functor ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- The square in the slice under its first corner. -/
def sliceSquare : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ CoherentNerve.underSlice (S.obj (0, 0)) :=
  squareToNerve.{max u v} ≫ CoherentNerve.toUnderSlice (squareFamily S)

/-- A side of the square in the slice under its start. -/
def sliceSide (l : Fin 2 →o Fin 2 × Fin 2) :
    (Δ[1] : SSet.{max u v}) ⟶ CoherentNerve.underSlice (S.obj (l 0)) :=
  intervalToNerve.{max u v} ≫ CoherentNerve.toUnderSlice (sideFamily S l)

/-- The square in the slice lies over the square of the coherent nerve. -/
theorem sliceSquare_forget :
    sliceSquare S ≫ altSlice.forget _ = CoherentNerve.strictSquare S := by
  rw [sliceSquare, Category.assoc, CoherentNerve.toUnderSlice, altSlice.lift_forget']
  rfl

/-- The corners of the square in the slice. -/
theorem sliceSquare_app_vertex (i j : Fin 2) :
    (sliceSquare S).app _ (unitSquareVertex i j) =
      altSlice.edgeVertex (CoherentNerve.vertexOf (S.obj (0, 0)))
        (CoherentNerve.morphismEdge (cornerMap S (0, 0)
            (i, j) ⟨Fin.zero_le _, Fin.zero_le _⟩)) := by
  refine Eq.trans ?_
    (CoherentNerve.toUnderSlice_app_vertex (squareFamily S) (AsSmall.up.{0, 0, max u v}.obj (i, j)))
  exact congrArg ((CoherentNerve.toUnderSlice (squareFamily S)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- The ends of a side in the slice. -/
theorem sliceSide_app_vertex (l : Fin 2 →o Fin 2 × Fin 2) (i : Fin 2) :
    (sliceSide S l).app _ (stdSimplex.obj₀Equiv.symm i) =
      altSlice.edgeVertex (CoherentNerve.vertexOf (S.obj (l 0)))
        (CoherentNerve.morphismEdge (cornerMap S (l 0) (l i) (l.monotone (Fin.zero_le _)))) := by
  refine Eq.trans ?_
    (CoherentNerve.toUnderSlice_app_vertex (sideFamily S l) (AsSmall.up.{0, 0, max u v}.obj i))
  exact congrArg ((CoherentNerve.toUnderSlice (sideFamily S l)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- Restricting a side to the first corner gives that side of the square in the slice. -/
theorem sliceSide_restrictSlice (l : Fin 2 →o Fin 2 × Fin 2) (h : (0, 0) ≤ l 0)
    (j : (Δ[1] : SSet.{max u v}) ⟶ Δ[1] ⊗ Δ[1])
    (hj : ∀ {d : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{max u v}).obj d) (k : Fin (d.unop.len + 1)),
      CoherentNerve.squareVertices (j.app d x) k = l (stdSimplex.asOrderHom x k)) :
    sliceSide S l ≫ CoherentNerve.restrictSlice (cornerMap S (0, 0) (l 0) h) =
      j ≫ sliceSquare S := by
  have hfam : CoherentNerve.precompFamily (sideFamily S l) (cornerMap S (0, 0) (l 0) h) =
      Functor.whiskerLeft (sideFunctor.{max u v} l) (squareFamily S) := by
    ext x
    exact ((S.map_comp _ _).symm.trans (congrArg S.map (Subsingleton.elim _ _)))
  rw [sliceSide, Category.assoc, CoherentNerve.toUnderSlice_restrictSlice, hfam,
    ← CoherentNerve.nerveMap_toUnderSlice, sliceSquare, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext d x
  exact ComposableArrows.ext (fun k => congrArg AsSmall.up.obj (hj x k).symm)
    fun k hk => ULift.ext _ _ (Subsingleton.elim _ _)

/-- **A strict pushout square with fibrations is a pushout square of the coherent nerve.** -/
theorem isPushoutSquare_strictSquare_of_strictPushout [∀ X Y : C, SSet.KanComplex (sHom X Y)]
    [∀ y : C, Fibration (sPrecomp (cornerMap S (0, 0) (0, 1)) y)]
    [∀ y : C, Fibration (sPrecomp (cornerMap S (0, 0) (1, 0)) y)]
    (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (wa : (sHom (S.obj (0, 1)) y).obj d)
      (wb : (sHom (S.obj (1, 0)) y).obj d),
      sComp (constSimplex (cornerMap S (0, 0) (0, 1)) d) wa =
          sComp (constSimplex (cornerMap S (0, 0) (1, 0)) d) wb →
        ∃! x : (sHom (S.obj (1, 1)) y).obj d,
          sComp (constSimplex (cornerMap S (0, 1) (1, 1)) d) x = wa ∧
            sComp (constSimplex (cornerMap S (1, 0) (1, 1)) d) x = wb) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (CoherentNerve.strictSquare S))
      ((unitSquareTriangle 1 0).map (CoherentNerve.strictSquare S)) := by
  let r := S.obj (0, 0)
  let K := CoherentNerve.underSlice r
  let v := altSlice.forget
    (SSet.const (CoherentNerve.vertexOf r) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
  have hv : leftFibrations v := altSlice.leftFibrations_forget _
  have : SSet.InnerFibration v := hv.innerFibration
  have : Quasicategory K := quasicategory_of_innerFibration v
  let fa := cornerMap S (0, 0) (0, 1)
  let fb := cornerMap S (0, 0) (1, 0)
  let z := CoherentNerve.restrictSlice fa
  have hz : leftFibrations z := CoherentNerve.leftFibrations_restrictSlice fa
  let row : Fin 2 →o Fin 2 × Fin 2 := ⟨fun x => (x, 1), fun _ _ h => ⟨h, le_rfl⟩⟩
  let col : Fin 2 →o Fin 2 × Fin 2 := ⟨fun x => (1, x), fun _ _ h => ⟨le_rfl, h⟩⟩
  let ψ : (Δ[1] : SSet.{max u v}) ⟶ CoherentNerve.underSlice (S.obj (0, 1)) := sliceSide S row
  have hψ : ψ ≫ z = ι₁ ≫ sliceSquare S :=
    sliceSide_restrictSlice S row (by decide) _ fun x k => rfl
  have hz₀ : IsStronglyInitial (ψ.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [sliceSide_app_vertex]
    exact isStronglyInitial_edgeVertex_id (S.map_id _)
  rw [← sliceSquare_forget S]
  refine isPushoutSquare_of_square_in_slice hv hz (sliceSquare S) ψ hψ fun i t hta htz => ?_
  have hw' : cornerMap S (0, 0) (0, 1) ≫ cornerMap S (0, 1) (1, 1) =
      cornerMap S (0, 0) (1, 0) ≫ cornerMap S (1, 0) (1, 1) := by
    rw [← S.map_comp, ← S.map_comp]
    rfl
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · have ha₀ : IsStronglyInitial ((sliceSquare S).app _ (unitSquareVertex 0 0)) := by
      rw [sliceSquare_app_vertex]
      exact isStronglyInitial_edgeVertex_id (S.map_id _)
    let w : (pullback z (𝟙 K)) _⦋0⦌ :=
      (inv (pullback.fst z (𝟙 K))).app _ (ψ.app _ (stdSimplex.obj₀Equiv.symm 0))
    have hw : IsStronglyInitial w := (isStronglyInitial_app_iff_of_isIso _ _).2 hz₀
    have hw₁ : (pullback.fst z (𝟙 K)).app _ w = ψ.app _ (stdSimplex.obj₀Equiv.symm 0) :=
      congrArg (fun φ : CoherentNerve.underSlice (S.obj (0, 1)) ⟶ _ =>
        φ.app _ (ψ.app _ (stdSimplex.obj₀Equiv.symm 0))) (IsIso.inv_hom_id (pullback.fst z (𝟙 K)))
    refine isStronglyInitial_triple hz ((leftHornInclusions.{max u v}.rlp).id_mem K) hz₀ ha₀ hw
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ sliceSquare S) ?_ ?_ rfl t
      (hta.trans (Category.comp_id _).symm) (htz.trans hw₁.symm)
    · exact congrArg ((sliceSquare S).app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
    · refine Eq.trans ?_ (congrArg (fun φ : pullback z (𝟙 K) ⟶ K => φ.app _ w)
        (pullback.condition.trans (Category.comp_id _)))
      refine Eq.trans ?_ (congrArg (z.app _) hw₁).symm
      refine Eq.trans ?_ (congrArg (fun φ : (Δ[1] : SSet.{max u v}) ⟶ K =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hψ).symm
      exact congrArg ((sliceSquare S).app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
  · obtain ⟨w, hw, hwa, hwb⟩ :=
      CoherentNerve.exists_isStronglyInitial_pullback_restrictSlice
        (fa := fa) (fb := fb) (cornerMap S (0, 1) (1, 1)) (cornerMap S (1, 0) (1, 1)) hw' hp
    let ρ : (Δ[1] : SSet.{max u v}) ⟶ CoherentNerve.underSlice (S.obj (1, 0)) := sliceSide S col
    have hρ : ρ ≫ CoherentNerve.restrictSlice fb =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ sliceSquare S :=
      sliceSide_restrictSlice S col (by decide) _ fun x k => rfl
    have ha₀ : IsStronglyInitial (ρ.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [sliceSide_app_vertex]
      exact isStronglyInitial_edgeVertex_id (S.map_id _)
    refine isStronglyInitial_triple hz (CoherentNerve.leftFibrations_restrictSlice fb) hz₀ ha₀ hw
      ρ rfl ((sliceSide_app_vertex S col 1).trans hwb.symm) ?_ t (hta.trans hρ.symm) ?_
    · refine (congrArg (fun φ : (Δ[1] : SSet.{max u v}) ⟶ K =>
        φ.app _ (stdSimplex.obj₀Equiv.symm 0)) hρ).trans ?_
      exact congrArg ((sliceSquare S).app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
        (SSet.stdSimplex.ext _ _ fun _ => rfl))
    · exact htz.trans ((sliceSide_app_vertex S row 1).trans hwa.symm)

end Coherent

end FoundationalLemmas.SigmaInfinity
