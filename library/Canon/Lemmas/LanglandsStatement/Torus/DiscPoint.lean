/-
The rational point of the formal disc and the complement of its graph.
-/
import Canon.ClassicalLanglands.BeilinsonDrinfeld
import Canon.LanglandsStatement.TorusDivisor
import Canon.Lemmas.ClassicalLanglands.Curve.PowerSeriesDisc
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Basic

/-!
# The rational point of the formal disc

The disc `Spec k⟦T⟧` has the rational point `T = 0`.  Off its graph the disc is the punctured
disc.

## Main definitions

* `LanglandsStatement.DiscPoint.disc`, `LanglandsStatement.DiscPoint.origin`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace LanglandsStatement.DiscPoint

open AlgebraicGeometry.BeilinsonDrinfeld PowerSeriesSpec

variable (k : Type u) [Field k]

/-- The formal disc over `k`. -/
abbrev disc : Over (Spec (CommRingCat.of k)) :=
  Over.mk (discToBase k k)

instance : IsSeparated (disc k).hom :=
  inferInstanceAs (IsSeparated (Spec.map _))

instance : AlgebraicGeometry.IsIntegral (disc k).left :=
  inferInstanceAs (AlgebraicGeometry.IsIntegral (PowerSeriesSpec.disc k))

instance : IsLocallyNoetherian (disc k).left :=
  inferInstanceAs (IsLocallyNoetherian (PowerSeriesSpec.disc k))

/-- The point `T = 0`. -/
def origin : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ disc k :=
  Over.homMk (Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (PowerSeries.constantCoeff (R := k)).comp (algebraMap k (PowerSeries k)) = RingHom.id k
        from RingHom.ext fun c => by simp]
    exact Spec.map_id _)

/-- The origin lies at the closed point. -/
theorem origin_left (z : Spec (CommRingCat.of k)) : (origin k).left z = closedPt k := by
  have hz : z.asIdeal = ⊥ := (Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top
  refine PrimeSpectrum.ext ?_
  change Ideal.comap (PowerSeries.constantCoeff (R := k)) z.asIdeal =
    IsLocalRing.maximalIdeal (PowerSeries k)
  rw [hz, PowerSeries.maximalIdeal_eq_span_X, ← RingHom.ker_eq_comap_bot]
  refine le_antisymm (fun f hf => ?_) ?_
  · exact Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 hf)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact PowerSeries.constantCoeff_X

/-- The origin is the only rational point. -/
theorem eq_origin (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ disc k) : p = origin k := by
  obtain ⟨φ, hφ⟩ : ∃ φ : CommRingCat.of (PowerSeries k) ⟶ CommRingCat.of k, Spec.map φ = p.left :=
    ⟨Spec.preimage p.left, Spec.map_preimage _⟩
  have hc : ∀ c : k, φ.hom (PowerSeries.C c) = c := fun c => by
    have hw : Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (PowerSeries k))) =
        𝟙 (Spec (CommRingCat.of k)) := hφ ▸ Over.w p
    rw [← Spec.map_comp, ← Spec.map_id] at hw
    simpa [PowerSeries.C_eq_algebraMap] using
      congrArg (fun g => g.hom c) (Spec.map_injective hw)
  have hX : φ.hom PowerSeries.X = 0 := by
    by_contra h
    have hu : IsUnit (PowerSeries.X - PowerSeries.C (φ.hom PowerSeries.X) : PowerSeries k) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa using h
    have := hu.map φ.hom
    rw [map_sub, hc, sub_self] at this
    exact this.ne_zero rfl
  have : φ = CommRingCat.ofHom PowerSeries.constantCoeff :=
    CommRingCat.hom_ext (RingHom.ext fun f => by
      conv_lhs => rw [PowerSeries.sub_const_eq_X_mul_shift f |> sub_eq_iff_eq_add.1]
      rw [map_add, map_mul, hX, zero_mul, zero_add, hc]
      rfl)
  exact Over.OverMorphism.ext (hφ ▸ this ▸ rfl)

/-- The coordinate vanishes only at the closed point. -/
theorem mem_basicOpen_coord_iff (y : (PowerSeriesSpec.disc k)) :
    y ∈ (PowerSeriesSpec.disc k).basicOpen (coord k) ↔ y ≠ closedPt k := by
  unfold PowerSeriesSpec.coord
  rw [basicOpen_eq_of_affine]
  change (PowerSeries.X : PowerSeries k) ∉ y.asIdeal ↔ _
  refine ⟨fun h e => h ?_, fun h hX => h ?_⟩
  · rw [e]
    change PowerSeries.X ∈ IsLocalRing.maximalIdeal (PowerSeries k)
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  · have hne : y.asIdeal ≠ ⊥ := fun e =>
      PowerSeries.X_ne_zero (R := k) (Ideal.mem_bot.1 (e ▸ hX))
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (y.isPrime.isMaximal hne))

/-- Seen on the disc, the complement of the graph of the origin is the punctured disc. -/
theorem preimage_offGraphs :
    (lift (𝟙 (disc k)) (toUnit (disc k))).left ⁻¹ᵁ
        offGraphs (tuple (X := disc k) fun _ : PUnit.{u + 1} => origin k) =
      (PowerSeriesSpec.disc k).basicOpen (coord k) := by
  ext y
  refine Iff.trans ?_ (mem_basicOpen_coord_iff k y).symm
  change (lift (𝟙 (disc k)) (toUnit (disc k))).left y ∈ offGraphs _ ↔ _
  rw [mem_offGraphs]
  refine ⟨fun h e => h PUnit.unit ⟨IsLocalRing.closedPoint k, ?_⟩, fun h i ⟨z, hz⟩ => h ?_⟩
  · have hg : graph (coord (tuple (X := disc k) fun _ : PUnit.{u + 1} => origin k) PUnit.unit) =
        origin k ≫ lift (𝟙 (disc k)) (toUnit (disc k)) := by
      apply CartesianMonoidalCategory.hom_ext
      · refine (lift_fst _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        rw [coord_tuple]
        exact ((congrArg (origin k ≫ ·) (lift_fst _ _)).trans (Category.comp_id _)).symm
      · exact toUnit_unique _ _
    rw [hg, e]
    exact congrArg (lift (𝟙 (disc k)) (toUnit (disc k))).left (origin_left k _)
  · have h1 := congrArg (fst (disc k) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left hz
    have e1 : (lift (𝟙 (disc k)) (toUnit (disc k)) ≫
        fst (disc k) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left y = y :=
      congrArg (fun f : disc k ⟶ disc k => f.left y) (lift_fst _ _)
    refine e1.symm.trans (h1.symm.trans ?_)
    refine (congrArg (fun f : _ ⟶ disc k => f.left z) (lift_fst _ _)).trans ?_
    rw [coord_tuple]
    exact origin_left k z

/-- With no entries the complement of the graphs is everything. -/
theorem offGraphs_pempty
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power (disc k) PEmpty.{u + 1}) :
    offGraphs x = ⊤ :=
  top_le_iff.1 fun _ _ => mem_offGraphs.2 fun i => i.elim

variable {k} {M : Type u} [AddCommGroup M]

/-- A torus is locally of finite presentation. -/
theorem locallyOfFinitePresentation_torusScheme [AddGroup.FG M] :
    LocallyOfFinitePresentation (torusScheme k M).hom := by
  have : LocallyOfFiniteType (torusScheme k M).hom := by
    change LocallyOfFiniteType (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  infer_instance

/-- A torus is flat over the base. -/
theorem flat_torusScheme : Flat (torusScheme k M).hom := by
  change Flat (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Flat), CommRingCat.hom_ofHom,
    RingHom.flat_algebraMap_iff]
  infer_instance

end LanglandsStatement.DiscPoint

end
