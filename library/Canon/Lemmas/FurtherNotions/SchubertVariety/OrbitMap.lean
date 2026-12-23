import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.LanglandsTheory.LoopPosition.Spreading
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.LanglandsStatement.Satake.JetActionPoints
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# The orbit map of a cocharacter onto its cell

The jets of arcs of a group move the point of a loop in the lattice model of the affine
Grassmannian. For a dominant cocharacter `l` of a connected reductive group, the orbit map of `t^l`
has the cell of `l` for image. So the points of the cell, closed or not, are the points of the
loops `a t^l`, for the arcs `a` over all fields.

## Main results

* `FurtherNotions.SchubertVariety.exists_orbitMap`: the orbit map, on points with values in fields.
* `FurtherNotions.SchubertVariety.exists_jetPoint_eq`: the jets of a smooth group lift to arcs.
* `FurtherNotions.SchubertVariety.mem_schubertCell_iff`: the points of the cell of `l`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open LanglandsTheory (loopTranslation cocharacterUnitPoint)
open LanglandsStatement LanglandsStatement.MatrixRealisation

namespace FurtherNotions.SchubertVariety

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (N : ℕ)

section Frames

variable {L : Type u} [Field L] [Algebra k L]

/-- The point of a loop is that of any frames of its windows. -/
theorem loopPoint_left_eq_ambientPoint (g : LoopGroup k H L) {d : ρ.AmbientDim N}
    (hd : ∀ j, Module.finrank L (ρ.window N g j) = d j)
    (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) L) (J : ∀ j, Fin (d j) → ρ.Slots j N)
    (hJ : ∀ j, IsUnit ((M j).submatrix id (J j)).det)
    (hM : ∀ j, Submodule.span L (Set.range (M j).row) = ρ.window N g j) :
    (ρ.loopPoint N g).left = ρ.ambientPoint (K := k) N M J hJ := by
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [ambientPoint_hom]
    exact Over.w (ρ.loopPoint N g)
  · rw [ambientPoint_factor]
    exact (over_pi_lift_left _ j).trans
      (subspacePoint_left_eq _ (ρ.finrank_window_lt N g j) (hd j) (M j) (J j) (hJ j) (hM j))

/-- The matrix of a loop over `k`, read over `L`. -/
theorem matrix_map (g : LoopGroup k H k) (j : Fin ρ.count) (a b : Fin (ρ.size j)) (n : ℤ) :
    (ρ.matrix (LoopGroup.map k H (Algebra.ofId k L) g) j a b).coeff n =
      algebraMap k L ((ρ.matrix g j a b).coeff n) :=
  rfl

/-- A matrix over `k` whose rows span the window of a loop does so over `L`. -/
theorem span_map_eq_window (g : LoopGroup k H k) (j : Fin ρ.count) {d : ℕ}
    {M : Matrix (Fin d) (ρ.Slots j N) k}
    (hM : Submodule.span k (Set.range M.row) = ρ.window N g j) :
    Submodule.span L (Set.range (M.map (algebraMap k L)).row) =
      ρ.window N (LoopGroup.map k H (Algebra.ofId k L) g) j := by
  let f : (ρ.Slots j N → k) →ₗ[k] (ρ.Slots j N → L) :=
    LinearMap.compLeft (Algebra.linearMap k L) _
  have hspan : ∀ S : Set (ρ.Slots j N → k),
      Submodule.span L (f '' (Submodule.span k S : Set _)) = Submodule.span L (f '' S) := by
    intro S
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono
      (Set.image_mono Submodule.subset_span))
    rintro _ ⟨v, hv, rfl⟩
    have hle : Submodule.span k S ≤ ((Submodule.span L (f '' S)).restrictScalars k).comap f :=
      Submodule.span_le.2 fun w hw => Submodule.subset_span ⟨w, hw, rfl⟩
    exact hle hv
  have h1 : Set.range (M.map (algebraMap k L)).row = f '' Set.range M.row := by
    rw [← Set.range_comp]
    rfl
  rw [h1, ← hspan, hM, MatrixRealisation.window, MatrixRealisation.window, hspan, ← Set.range_comp]
  rfl

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- The loop `t^l` over `k`. -/
theorem loopTranslation_self (l : X →+ ℤ) : loopTranslation P l k = P.loopPoint l := by
  refine Points.toAlgHom_injective ?_
  rw [HopfAlgebra.BorelTorus.loopPoint, AffineGrassmannian.tPow, loopTranslation,
    cocharacterUnitPoint, torusPoint, Points.toAlgHom_ofAlgHom, Points.toAlgHom_ofAlgHom]
  refine congrArg (fun f : LaurentPolynomial k →ₐ[k] LaurentSeries k =>
    f.comp (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)) ?_
  refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, AddMonoidAlgebra.lift_single,
    AddMonoidAlgebra.lift_single]
  have h : ((LanglandsTheory.variableUnit k ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.single n 1 := by
    rw [Units.val_zpow_eq_zpow_val]
    exact (RatFunc.single_zpow n).symm
  rw [Algebra.smul_def, Algebra.smul_def]
  exact congrArg (algebraMap k (LaurentSeries k) 1 * ·) h

/-- The loop `t^l` over `L` is that over `k`. -/
theorem loopTranslation_eq_map (l : X →+ ℤ) :
    loopTranslation P l L = LoopGroup.map k H (Algebra.ofId k L) (P.loopPoint l) := by
  rw [← loopTranslation_self, LoopGroup.map, loopTranslation, loopTranslation,
    LanglandsTheory.pointsMap_cocharacterUnitPoint]
  congr 1
  refine Units.ext ((HahnSeries.map_single (Algebra.ofId k L : k →+* L).toAddMonoidHom.toZeroHom
    (a := (1 : ℤ)) (r := 1)).trans ?_).symm
  exact congrArg _ (map_one (Algebra.ofId k L))

end Frames

/-- **The orbit map.** The jets move the point of a loop `x` over `k`: there is a morphism from the
scheme of jets to the ambient that takes the jet of an arc `a` over a field to the point of
`a x`. -/
theorem exists_orbitMap {x : LoopGroup k H k} (hx : ∀ j, ρ.HasNoPolesBelow N j x) :
    ∃ f : Spec (CommRingCat.of (JetAlgebra k H (2 * N))) ⟶ (ρ.latticeAmbient N k).left,
      f ≫ (ρ.latticeAmbient N k).hom =
          Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * N)))) ∧
        ∀ (L : Type u) [Field L] [Algebra k L] (a : ArcGroup k H L),
          Spec.map (CommRingCat.ofHom (ArcGroup.jetPoint a (2 * N)).toRingHom) ≫ f =
            (ρ.loopPoint N (ArcGroup.toLoopGroup k H L a *
              LoopGroup.map k H (Algebra.ofId k L) x)).left := by
  obtain ⟨d, M, I, hI, hM⟩ : ∃ (d : ρ.AmbientDim N) (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) k)
      (I : ∀ j, Fin (d j) → ρ.Slots j N), (∀ j, IsUnit ((M j).submatrix id (I j)).det) ∧
        ∀ j, Submodule.span k (Set.range (M j).row) = ρ.window N x j := by
    choose M I hI hM using fun j => Grassmannian.exists_frame (ρ.window N x j)
    exact ⟨fun j => ⟨_, ρ.finrank_window_lt N x j⟩, M, I, hI, hM⟩
  let A := JetAlgebra k H (2 * N)
  have hmap : ∀ (B : Type u) [CommRing B] [Algebra k B] (j : Fin ρ.count),
      IsUnit (((M j).map (algebraMap k B)).submatrix id (I j)).det := fun B _ _ j => by
    have := (hI j).map (algebraMap k B)
    rwa [RingHom.map_det] at this
  refine ⟨ρ.ambientPoint (K := A) N (fun j => (M j).map (algebraMap k A)) I (hmap A) ≫
    ρ.ambientMap N (algebraMap k A) (fun j => ρ.jetMatrix j N)
      (fun j => ρ.jetMatrix_rightInverse j N), ?_, fun L _ _ a => ?_⟩
  · rw [Category.assoc, ambientMap_hom, ← Category.assoc, ambientPoint_hom, Algebra.algebraMap_self,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  · let φ := ArcGroup.jetPoint a (2 * N)
    let : Algebra A L := φ.toRingHom.toAlgebra
    have hφ : (algebraMap A L).comp (algebraMap k A) = algebraMap k L := φ.comp_algebraMap
    let y := LoopGroup.map k H (Algebra.ofId k L) x
    have hy : ∀ j, ρ.HasNoPolesBelow N j y := fun j b c e he =>
      (matrix_map ρ x j b c e).trans (by rw [hx j b c e he, map_zero])
    let Q : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) L := fun j =>
      (M j).map (algebraMap k L) * (ρ.jetMatrix j N).map (algebraMap A L)
    have hspan : ∀ j, Submodule.span L (Set.range (Q j).row) =
        ρ.window N (ArcGroup.toLoopGroup k H L a * y) j := fun j => by
      rw [ρ.window_arc_mul N j (hy j) a, ← span_map_eq_window ρ N x j (hM j), Submodule.map_span,
        ← Set.range_comp]
      rfl
    have hli : ∀ j, LinearIndependent L (Q j).row := fun j => by
      obtain ⟨D, hD⟩ := ρ.jetMatrix_rightInverse j N
      refine LinearIndependent.of_comp
        ((LinearMap.funLeft L L (I j)) ∘ₗ (D.map (algebraMap A L)).vecMulLinear) ?_
      have h := Matrix.linearIndependent_rows_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (hmap L j))
      convert h using 1
      funext i
      have hCD : (ρ.jetMatrix j N).map (algebraMap A L) * D.map (algebraMap A L) = 1 := by
        rw [← Matrix.map_mul, hD, Matrix.map_one _ (map_zero _) (map_one _)]
      have hrow : Matrix.vecMul (Q j i) (D.map (algebraMap A L)) =
          (M j).map (algebraMap k L) i := by
        rw [← Matrix.mul_apply_eq_vecMul, Matrix.mul_assoc, hCD, Matrix.mul_one]
      exact congrArg (fun v => v ∘ I j) hrow
    choose I' hI' using fun j => Grassmannian.exists_minor_isUnit (hli j)
    rw [loopPoint_left_eq_ambientPoint ρ N _ (d := d) (fun j => ?_) Q I' hI' hspan]
    · have hM' : ∀ j, ((M j).map (algebraMap k A)).map (Algebra.ofId A L) =
          (M j).map (algebraMap k L) := fun j => Matrix.ext fun i c => congr($hφ (M j i c))
      have h₁ : ∀ j, IsUnit ((((M j).map (algebraMap k A)).map (Algebra.ofId A L)).submatrix id
          (I j)).det := fun j => hM' j ▸ hmap L j
      have h₂ : ∀ j, IsUnit ((((M j).map (algebraMap k A)).map (Algebra.ofId A L) *
          (ρ.jetMatrix j N).map (algebraMap A L)).submatrix id (I' j)).det := fun j =>
        hM' j ▸ hI' j
      have e₁ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ ρ.ambientPoint (K := A) N
          (fun j => (M j).map (algebraMap k A)) I (hmap A) = ρ.ambientPoint (K := A) N
            (fun j => ((M j).map (algebraMap k A)).map (Algebra.ofId A L)) I h₁ :=
        ρ.map_ambientPoint (K := A) N _ I (hmap A) (Algebra.ofId A L) h₁
      have e₂ := ρ.ambientPoint_ambientMap N (algebraMap k A) (fun j => ρ.jetMatrix j N)
        (fun j => ρ.jetMatrix_rightInverse j N) hφ _ I I' h₁ h₂
      rw [← Category.assoc, e₁, e₂]
      congr 1
      exact funext fun j => congrArg (· * _) (hM' j)
    · rw [← hspan, finrank_span_eq_card (hli j), Fintype.card_fin]

/-- Every jet of a smooth group with values in a field is the jet of an arc. -/
theorem exists_jetPoint_eq {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {L : Type u} [Field L] [Algebra k L] {m : ℕ}
    (φ : JetAlgebra k H m →ₐ[k] L) : ∃ a : ArcGroup k H L, ArcGroup.jetPoint a m = φ := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨1, JetAlgebra.algHom_ext fun _ n hn => absurd hn n.not_lt_zero⟩
  let J : Ideal (PowerSeries L) := Ideal.span {PowerSeries.X} ^ m
  have hJ : ∀ p q : PowerSeries L, Ideal.Quotient.mk J p = Ideal.Quotient.mk J q ↔
      ∀ i < m, PowerSeries.coeff i p = PowerSeries.coeff i q := fun p q => by
    rw [Ideal.Quotient.eq, show J = _ from Ideal.span_singleton_pow PowerSeries.X m,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    exact forall₂_congr fun i _ => by rw [map_sub, sub_eq_zero]
  let s : H →ₗ[k] PowerSeries L :=
    { toFun := fun h => PowerSeries.mk fun i => φ (JetAlgebra.coordinate h i)
      map_add' := fun x y => PowerSeries.ext fun i => by simp [JetAlgebra.coordinate_add]
      map_smul' := fun c x => PowerSeries.ext fun i => by simp [JetAlgebra.coordinate_smul] }
  have hs : ∀ h i, PowerSeries.coeff i (s h) = φ (JetAlgebra.coordinate h i) := fun h i => by
    simp [s]
  let f : H →ₐ[k] PowerSeries L ⧸ J :=
    AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k J).toLinearMap ∘ₗ s)
      ((hJ _ 1).2 fun i hi => by
        simp [hs, JetAlgebra.coordinate_one hi, PowerSeries.coeff_one, apply_ite φ])
      fun x y => (hJ _ _).2 fun i hi => by
        simp [hs, JetAlgebra.coordinate_mul x y hi, PowerSeries.coeff_mul]
  have : IsAdicComplete J (PowerSeries L) := LanglandsTheory.isAdicComplete_pow _ hm.ne'
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨Points.ofAlgHom k H g, JetAlgebra.algHom_ext fun h n hn => ?_⟩
  rw [ArcGroup.jetPoint_coordinate _ hn]
  exact ((hJ (g h) (s h)).1 congr($hg h) n hn).trans (hs h n)

section Topology

variable {α : Type*} [TopologicalSpace α]

/-- A constructible set is a union of locally closed sets, and so is its complement. -/
theorem exists_isLocallyClosed_of_isConstructible {s : Set α} (hs : Topology.IsConstructible s) :
    (∀ x ∈ s, ∃ Z, IsLocallyClosed Z ∧ x ∈ Z ∧ Z ⊆ s) ∧
      ∀ x ∉ s, ∃ Z, IsLocallyClosed Z ∧ x ∈ Z ∧ Disjoint Z s := by
  induction hs using Topology.IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    exact ⟨fun x hx => ⟨U, hU.isLocallyClosed, hx, subset_rfl⟩,
      fun x hx => ⟨Uᶜ, hU.isClosed_compl.isLocallyClosed, hx, disjoint_compl_left⟩⟩
  | union s _ t _ hs ht =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases hx with hx | hx
      · obtain ⟨Z, hZ, hxZ, h⟩ := hs.1 x hx
        exact ⟨Z, hZ, hxZ, h.trans Set.subset_union_left⟩
      · obtain ⟨Z, hZ, hxZ, h⟩ := ht.1 x hx
        exact ⟨Z, hZ, hxZ, h.trans Set.subset_union_right⟩
    · obtain ⟨Z, hZ, hxZ, h⟩ := hs.2 x fun h => hx (Or.inl h)
      obtain ⟨Z', hZ', hxZ', h'⟩ := ht.2 x fun h => hx (Or.inr h)
      exact ⟨Z ∩ Z', hZ.inter hZ', ⟨hxZ, hxZ'⟩, Set.disjoint_union_right.2
        (And.intro (h.mono_left Set.inter_subset_left) (h'.mono_left Set.inter_subset_right))⟩
  | compl s _ hs =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨Z, hZ, hxZ, h⟩ := hs.2 x hx
      exact ⟨Z, hZ, hxZ, h.subset_compl_right⟩
    · obtain ⟨Z, hZ, hxZ, h⟩ := hs.1 x (not_not.1 hx)
      exact ⟨Z, hZ, hxZ, Set.disjoint_compl_right_iff_subset.2 h⟩

/-- **A locally closed set with closed points in a constructible set lies in it.** -/
theorem subset_of_inter_closedPoints_subset [JacobsonSpace α] {A s : Set α}
    (hA : IsLocallyClosed A) (hs : Topology.IsConstructible s) (h : A ∩ closedPoints α ⊆ s) :
    A ⊆ s := by
  by_contra hne
  obtain ⟨x, hxA, hxs⟩ := Set.not_subset.1 hne
  obtain ⟨Z, hZ, hxZ, hdis⟩ := (exists_isLocallyClosed_of_isConstructible hs).2 x hxs
  obtain ⟨y, ⟨hyA, hyZ⟩, hy⟩ :=
    nonempty_inter_closedPoints (Z := A ∩ Z) ⟨x, hxA, hxZ⟩ (hA.inter hZ)
  exact Set.disjoint_left.1 hdis hyZ (h ⟨hyA, hy⟩)

end Topology

section Cells

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {l : X →+ ℤ}
include hG

attribute [local instance] zariskiTopologyPoints

/-- **The points of the cell of `l`**, closed or not, are those of the loops `a t^l` over
fields. -/
theorem mem_schubertCell_iff (hl : P.IsDominant l) (hb : ρ.IsBounded N (P.loopPoint l))
    {x : (ρ.latticeAmbient N k).left} :
    x ∈ ρ.schubertCell P N l ↔ ∃ (L : Type u) (_ : Field L) (_ : Algebra k L)
      (a : ArcGroup k H L), (ρ.loopPoint N (ArcGroup.toLoopGroup k H L a *
        loopTranslation P l L)).left (IsLocalRing.closedPoint L) = x := by
  have := hG.1
  have hx : ∀ j, ρ.HasNoPolesBelow N j (P.loopPoint l) := fun j => ((ρ.isBounded_iff N).1 hb j).1
  obtain ⟨f, hf, hfa⟩ := exists_orbitMap ρ N hx
  have : Algebra.FiniteType k (JetAlgebra k H (2 * N)) := JetAlgebra.finiteType
  have hfk : ∀ (L : Type u) [Field L] [Algebra k L] (a : ArcGroup k H L),
      f ⟨RingHom.ker (ArcGroup.jetPoint a (2 * N)), RingHom.ker_isPrime _⟩ =
        (ρ.loopPoint N (ArcGroup.toLoopGroup k H L a *
          loopTranslation P l L)).left (IsLocalRing.closedPoint L) := fun L _ _ a => by
    rw [loopTranslation_eq_map, ← hfa L a]
    refine congrArg f (PrimeSpectrum.ext (Ideal.ext fun y => ?_))
    change ArcGroup.jetPoint a (2 * N) y = 0 ↔ ArcGroup.jetPoint a (2 * N) y ∈
      IsLocalRing.maximalIdeal L
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  have := ρ.isProper_latticeAmbient N k
  have : LocallyOfFiniteType (f ≫ (ρ.latticeAmbient N k).hom) := by
    rw [hf]
    exact HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (ρ.latticeAmbient N k).hom
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsJacobsonRing (JetAlgebra k H (2 * N)) := isJacobsonRing_of_finiteType (A := k)
  have hrat : ∀ a : ArcGroup k H k,
      f ⟨RingHom.ker (ArcGroup.jetPoint a (2 * N)), RingHom.ker_isPrime _⟩ =
        ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k a * P.loopPoint l) := fun a => by
    rw [hfk k a, loopTranslation_self]
    rfl
  have hclosed : ∀ q ∈ closedPoints (PrimeSpectrum (JetAlgebra k H (2 * N))),
      f q ∈ ρ.schubertCell P N l := fun q hq => by
    have : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hq
    obtain ⟨φ, hφ⟩ := OpenOrbit.exists_ker_eq (k := k) q.asIdeal
    obtain ⟨a, rfl⟩ := exists_jetPoint_eq φ
    obtain rfl : ⟨RingHom.ker (ArcGroup.jetPoint a (2 * N)), RingHom.ker_isPrime _⟩ = q :=
      PrimeSpectrum.ext hφ
    rw [hrat]
    exact ((ρ.schubertCell_inter_closedPoints hG P hl).superset
      ⟨_, ⟨ρ.isBounded_toLoopGroup_mul hb a, a, rfl⟩, rfl⟩).1
  have hcl : ∀ p : PrimeSpectrum (JetAlgebra k H (2 * N)), f p ∈ ρ.schubertCell P N l := fun p => by
    have hS : IsLocallyClosed (f ⁻¹' ρ.schubertCell P N l) :=
      (ρ.isLocallyClosed_schubertCell P l).preimage f.continuous
    obtain ⟨-, -, h⟩ := Set.mem_iUnion₂.1 (IsLocallyClosed.subset_biUnion_of_closedPoints
      (s := {()}) (f := fun _ => f ⁻¹' ρ.schubertCell P N l) (fun _ _ => hS)
      isClosed_univ.isLocallyClosed
      (fun q hq => Set.mem_iUnion₂.2 ⟨(), Finset.mem_singleton_self _, hclosed q hq.2⟩)
      (Set.mem_univ p))
    exact h
  have hsurj : ρ.schubertCell P N l ⊆ Set.range f := by
    have := jacobsonSpace_latticeAmbient ρ (N := N)
    refine subset_of_inter_closedPoints_subset (ρ.isLocallyClosed_schubertCell P l) ?_ ?_
    · rw [← Set.image_univ]
      exact f.isConstructible_image .univ
    · rw [ρ.schubertCell_inter_closedPoints hG P hl]
      rintro _ ⟨g, ⟨hg, a, ha⟩, rfl⟩
      exact ⟨_, (hrat a).trans ((ρ.loopClosedPoint_eq_iff_class hG P
        (ρ.isBounded_toLoopGroup_mul hb a) hg).2 ha)⟩
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ := hsurj hx
    have : p.asIdeal.IsPrime := p.isPrime
    obtain ⟨a, ha⟩ := exists_jetPoint_eq (L := p.asIdeal.ResidueField)
      (IsScalarTower.toAlgHom k (JetAlgebra k H (2 * N)) p.asIdeal.ResidueField)
    refine ⟨_, _, _, a, (hfk _ a).symm.trans (congrArg f (PrimeSpectrum.ext ?_))⟩
    simp only
    rw [ha]
    exact Ideal.ker_algebraMap_residueField _
  · rintro ⟨L, _, _, a, rfl⟩
    rw [← hfk L a]
    exact hcl _

end Cells

end FurtherNotions.SchubertVariety
