/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Realisation
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatHoms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Covered
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts

/-!
# Families of bundles on a finer cover

Flat bundles do not depend on the two charts of the curve: the restriction of a flat bundle to the
charts of a finer cover is the flat bundle of the same representation.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.Restriction`: functions on a finer cover.
* `ClassicalLanglands.BunG.TwoChartTorsor.Restriction`: families of torsors on a finer cover.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.restrict`: restrictions of flat bundles.
* `UnitaryBundles.exists_family_of_finer`: families on a finer cover come from the given cover.
-/

noncomputable section

universe u

open TensorProduct UpperHalfPlane CategoryTheory MonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands.CurveBridge
open CurveField.Complex LaszloLoops QuantumRep.SUn StackVerlinde.Bridge
open FlatConnection LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open HopfAlgebra (AffineTorsor IsComplexification)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open ClassicalLanglands.BunG (TwoChartTorsor IsRealisation exists_isRealisation_family
  exists_isRealisation_torsor)
open scoped MatrixGroups

/-- Restriction of functions from the charts of one cover to those of a finer one. -/
structure ClassicalLanglands.Picard.TwoChartCurve.Restriction {k : Type u} [Field k]
    (C C' : TwoChartCurve k) where
  /-- Restriction from the first chart. -/
  map₀ : C.A₀ →ₐ[k] C'.A₀
  /-- Restriction from the second chart. -/
  map₁ : C.A₁ →ₐ[k] C'.A₁
  /-- Restriction from the overlap. -/
  map : C.A →ₐ[k] C'.A
  map_i₀ : ∀ a, map (C.i₀ a) = C'.i₀ (map₀ a)
  map_i₁ : ∀ a, map (C.i₁ a) = C'.i₁ (map₁ a)

/-- The family `T'` of torsors is the restriction of `T` to the charts of a finer cover. -/
structure ClassicalLanglands.BunG.TwoChartTorsor.Restriction {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {C C' : TwoChartCurve k} (r : C.Restriction C') {R : Type u} [CommRing R]
    [Algebra k R] (T : TwoChartTorsor H C R) (T' : TwoChartTorsor H C' R) where
  /-- Restriction from the first chart. -/
  hom₀ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) r.map₀) T.P₀ T'.P₀
  /-- Restriction from the second chart. -/
  hom₁ : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) r.map₁) T.P₁ T'.P₁
  /-- Restriction from the overlap. -/
  hom : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) r.map) T.P T'.P
  comm₀ : hom.toAlgHom.comp T.ι₀.toAlgHom = T'.ι₀.toAlgHom.comp hom₀.toAlgHom
  comm₁ : hom.toAlgHom.comp T.ι₁.toAlgHom = T'.ι₁.toAlgHom.comp hom₁.toAlgHom

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {D D' : Set ℍ}

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}

/-- Frames with poles in a larger set. -/
theorem IsFlatFrame.restrict (h : D ⊆ D') {B : Type} [CommRing B] [Algebra ℂ B]
    {v : {z // z ∉ D} → B →ₐ[ℂ] ℂ} {P : AffineTorsor ℂ A B} {σ : {z // z ∉ D} → P →ₐ[ℂ] ℂ}
    (hσ : IsFlatFrame j ι ρ v P σ) :
    IsFlatFrame j ι ρ (fun z : {z // z ∉ D'} => v ⟨z, fun hz => z.2 (h hz)⟩) P
      fun z => σ ⟨z, fun hz => z.2 (h hz)⟩ where
  apply_algebraMap _ b := hσ.apply_algebraMap _ b
  exists_hasPoles x := (hσ.exists_hasPoles x).imp fun _ hn => hn.restrict h
  apply_smul γ _ _ hz := hσ.apply_smul γ _ _ hz

variable {C C' : TwoChartCurve ℂ} {U : Cover j C} {U' : Cover j C'}

/-- The charts of `U'` are smaller than those of `U`, and the values of functions on them agree. -/
structure Cover.IsFiner (U' : Cover j C') (U : Cover j C) (r : C.Restriction C') : Prop where
  subset₀ : U.D₀ ⊆ U'.D₀
  subset₁ : U.D₁ ⊆ U'.D₁
  apply₀ : ∀ z a, U'.v₀ z (r.map₀ a) = U.v₀ ⟨z, fun hz => z.2 (subset₀ hz)⟩ a
  apply₁ : ∀ z a, U'.v₁ z (r.map₁ a) = U.v₁ ⟨z, fun hz => z.2 (subset₁ hz)⟩ a

variable {r : C.Restriction C'}

/-- The values of functions on the overlap agree. -/
theorem Cover.IsFiner.apply (h : U'.IsFiner U r) (z : {z // z ∉ U'.D₀ ∪ U'.D₁}) (a : C.A) :
    U'.v z (r.map a) =
      U.v ⟨z, fun hz => z.2 (Set.union_subset_union h.subset₀ h.subset₁ hz)⟩ a := by
  obtain ⟨n, b, hb⟩ := C.exists_pow₀ a
  set w : {z // z ∉ U.D₀ ∪ U.D₁} := ⟨z, _⟩ with hw
  have h1 (b) : U'.v z (r.map (C.i₀ b)) = U.v w (C.i₀ b) := by
    rw [r.map_i₀, U'.apply_i₀, h.apply₀, U.apply_i₀]
  have h2 : U.v w (C.i₀ C.t) ≠ 0 := left_ne_zero_of_mul_eq_one (b := U.v w (C.i₁ C.s)) (by
    rw [← map_mul, C.mul_eq_one, map_one])
  refine mul_left_cancel₀ (pow_ne_zero n h2) ?_
  have h3 := h1 b
  rw [show C.i₀ b = _ from hb, map_mul, map_mul, map_pow, map_pow, h1, map_mul, map_pow] at h3
  exact h3

variable {R : Type} [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R}
  {T' : TwoChartTorsor A C' R} {χ : R →ₐ[ℂ] ℂ}

/-- **The restriction of a flat bundle to a finer cover** is the flat bundle of the same
representation. -/
theorem Cover.IsFlatAt.restrict (hU : U'.IsFiner U r) (f : T.Restriction r T')
    (h : U.IsFlatAt ι ρ T χ) : U'.IsFlatAt ι ρ T' χ := by
  obtain ⟨σ₀, σ₁, σ, h₀, h₁, h, hσ₀, hσ₁⟩ := h
  have key {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B'] (s : B →ₐ[ℂ] B')
      (v : B →ₐ[ℂ] ℂ) (v' : B' →ₐ[ℂ] ℂ) (hv : ∀ b, v' (s b) = v b) :
      Algebra.TensorProduct.lift χ v (fun _ _ => .all _ _) =
        (Algebra.TensorProduct.lift χ v' fun _ _ => .all _ _).comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ R) s) :=
    Algebra.TensorProduct.ext' fun a b => by simp [hv]
  replace h₀ := h₀.restrict hU.subset₀
  replace h₁ := h₁.restrict hU.subset₁
  replace h := h.restrict (Set.union_subset_union hU.subset₀ hU.subset₁)
  simp only [key _ _ _ (hU.apply₀ _)] at h₀
  simp only [key _ _ _ (hU.apply₁ _)] at h₁
  simp only [key _ _ _ (hU.apply _)] at h
  obtain ⟨σ₀', h₀', e₀⟩ := h₀.exists_comp_eq f.hom₀ (U'.isChart₀.exists_hasPoles_lift χ)
    fun γ z z' hz => by rw [U'.isChart₀.apply_smul γ z z' hz]
  obtain ⟨σ₁', h₁', e₁⟩ := h₁.exists_comp_eq f.hom₁ (U'.isChart₁.exists_hasPoles_lift χ)
    fun γ z z' hz => by rw [U'.isChart₁.apply_smul γ z z' hz]
  obtain ⟨σ', h', e⟩ := h.exists_comp_eq f.hom (U'.isChart.exists_hasPoles_lift χ)
    fun γ z z' hz => by rw [U'.isChart.apply_smul γ z z' hz]
  refine ⟨σ₀', σ₁', σ', h₀', h₁', h', fun z => DFunLike.congr_fun
    (f := (σ' z).comp T'.ι₀.toAlgHom) (f.hom₀.algHom_ext (fun a => ?_) fun b => ?_),
    fun z => DFunLike.congr_fun
    (f := (σ' z).comp T'.ι₁.toAlgHom) (f.hom₁.algHom_ext (fun a => ?_) fun b => ?_)⟩
  · exact (congrArg (σ' z) (DFunLike.congr_fun f.comm₀ a)).symm.trans
      ((DFunLike.congr_fun (e z) _).trans ((hσ₀ _ a).trans
        (DFunLike.congr_fun (e₀ ⟨z, fun hz => z.2 (.inl hz)⟩) a).symm))
  · rw [h₀'.apply_algebraMap]
    refine (congrArg (σ' z) (T'.ι₀.map_algebraMap b)).trans ((h'.apply_algebraMap z _).trans ?_)
    induction b using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r b => simp [U'.apply_i₀]
  · exact (congrArg (σ' z) (DFunLike.congr_fun f.comm₁ a)).symm.trans
      ((DFunLike.congr_fun (e z) _).trans ((hσ₁ _ a).trans
        (DFunLike.congr_fun (e₁ ⟨z, fun hz => z.2 (.inr hz)⟩) a).symm))
  · rw [h₁'.apply_algebraMap]
    refine (congrArg (σ' z) (T'.ι₁.map_algebraMap b)).trans ((h'.apply_algebraMap z _).trans ?_)
    induction b using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul r b => simp [U'.apply_i₁]

end UnitaryBundles

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C C' : TwoChartCover X.hom}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Restriction to a smaller open subset in two ways. -/
theorem map_map_eq {U V V' W : X.left.Opens} (h : V ≤ U) (h' : W ≤ V) (i : V' ≤ U) (i' : W ≤ V')
    (a : Γ(X.left, U)) :
    X.left.presheaf.map (homOfLE h').op (X.left.presheaf.map (homOfLE h).op a) =
      X.left.presheaf.map (homOfLE i').op (X.left.presheaf.map (homOfLE i).op a) := by
  have e : X.left.presheaf.map (homOfLE h).op ≫ X.left.presheaf.map (homOfLE h').op =
      X.left.presheaf.map (homOfLE i).op ≫ X.left.presheaf.map (homOfLE i').op := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  exact congr($e a)

/-- Restriction of functions to a finer cover of the curve. -/
def restriction (h₀ : C'.U₀ ≤ C.U₀) (h₁ : C'.U₁ ≤ C.U₁) :
    C.toTwoChartCurve.Restriction C'.toTwoChartCurve where
  map₀ := { (X.left.presheaf.map (homOfLE h₀).op).hom with commutes' := map_constants X.hom h₀ }
  map₁ := { (X.left.presheaf.map (homOfLE h₁).op).hom with commutes' := map_constants X.hom h₁ }
  map := { (X.left.presheaf.map (homOfLE (inf_le_inf h₀ h₁)).op).hom with
    commutes' := map_constants X.hom (inf_le_inf h₀ h₁) }
  map_i₀ a := map_map_eq inf_le_left (inf_le_inf h₀ h₁) h₀ inf_le_left a
  map_i₁ a := map_map_eq inf_le_right (inf_le_inf h₀ h₁) h₁ inf_le_right a

/-- The first chart of a finer cover. -/
theorem restriction_ι₀ (h₀ : C'.U₀ ≤ C.U₀) (h₁ : C'.U₁ ≤ C.U₁) :
    algHomEquivSpec (restriction h₀ h₁).map₀ ≫ C.ι₀ = C'.ι₀ :=
  Over.OverMorphism.ext (C.isAffineOpen₀.map_fromSpec C'.isAffineOpen₀ (homOfLE h₀).op)

/-- The second chart of a finer cover. -/
theorem restriction_ι₁ (h₀ : C'.U₀ ≤ C.U₀) (h₁ : C'.U₁ ≤ C.U₁) :
    algHomEquivSpec (restriction h₀ h₁).map₁ ≫ C.ι₁ = C'.ι₁ :=
  Over.OverMorphism.ext (C.isAffineOpen₁.map_fromSpec C'.isAffineOpen₁ (homOfLE h₁).op)

end ClassicalLanglands.Picard.TwoChartCover

namespace ClassicalLanglands.BunG.IsRealisation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C C' : TwoChartCover X.hom}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {T : TwoChartTorsor H C.toTwoChartCurve R} {q₀ : T.P₀.torsor.tot ⟶ E.tot}
  {q₁ : T.P₁.torsor.tot ⟶ E.tot} {T' : TwoChartTorsor H C'.toTwoChartCurve R}
  {q₀' : T'.P₀.torsor.tot ⟶ E.tot} {q₁' : T'.P₁.torsor.tot ⟶ E.tot}

/-- The families of one torsor on a cover and on a finer one. -/
theorem nonempty_restriction (h : IsRealisation E T q₀ q₁) (h' : IsRealisation E T' q₀' q₁')
    (h₀ : C'.U₀ ≤ C.U₀) (h₁ : C'.U₁ ≤ C.U₁) :
    Nonempty (T.Restriction (TwoChartCover.restriction h₀ h₁) T') := by
  have e₀ := algHomEquivSpec_map_prodChart (AlgHom.id k R) (TwoChartCover.restriction_ι₀ h₀ h₁)
  have e₁ := algHomEquivSpec_map_prodChart (AlgHom.id k R) (TwoChartCover.restriction_ι₁ h₀ h₁)
  rw [algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at e₀ e₁
  obtain ⟨a₀, ha₀, w₀⟩ := h.isBaseChange₀.exists_lift h'.isBaseChange₀ _ e₀
  obtain ⟨a₁, ha₁, w₁⟩ := h.isBaseChange₁.exists_lift h'.isBaseChange₁ _ e₁
  obtain ⟨f₀, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha₀
  obtain ⟨f₁, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha₁
  let r := TwoChartCover.restriction h₀ h₁
  have m₀ : (Algebra.TensorProduct.map (AlgHom.id k R) r.map).comp
      ((C.toTwoChartCurve.res₀ R).restrictScalars k) =
        ((C'.toTwoChartCurve.res₀ R).restrictScalars k).comp
          (Algebra.TensorProduct.map (AlgHom.id k R) r.map₀) :=
    Algebra.TensorProduct.ext' fun x a ↦ by simp [r.map_i₀]
  have m₁ : (Algebra.TensorProduct.map (AlgHom.id k R) r.map).comp
      ((C.toTwoChartCurve.res₁ R).restrictScalars k) =
        ((C'.toTwoChartCurve.res₁ R).restrictScalars k).comp
          (Algebra.TensorProduct.map (AlgHom.id k R) r.map₁) :=
    Algebra.TensorProduct.ext' fun x a ↦ by simp [r.map_i₁]
  obtain ⟨a, ha, w⟩ := T.ι₀.isBaseChange.exists_lift (T'.ι₀.isBaseChange.comp f₀.isBaseChange)
    (algHomEquivSpec (Algebra.TensorProduct.map (AlgHom.id k R) r.map))
    (by rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, m₀])
  obtain ⟨f, rfl⟩ := AffineTorsor.exists_hom_of_isBaseChange ha
  refine ⟨f₀, f₁, f, (AffineTorsor.Hom.specMap_comm_iff _ _ _ _).2 w,
    (AffineTorsor.Hom.specMap_comm_iff _ _ _ _).2 ?_⟩
  refine h.isBaseChange₁.eq_of_comp_eq (f.isBaseChange.comp T.ι₁.isBaseChange) ?_ ?_
  · rw [← algHomEquivSpec_comp, m₁, algHomEquivSpec_comp]
    exact T'.ι₁.isBaseChange.comp f₁.isBaseChange
  · rw [Category.assoc, ← h.comm, reassoc_of% w, w₀, Category.assoc, w₁, h'.comm]

/-- Maps of torsors give maps of their families on every cover. -/
theorem nonempty_hom (h : IsRealisation E T q₀ q₁) (h' : IsRealisation E T' q₀' q₁')
    {E₁ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R')).asOver (Spec (.of k)))}
    {T₁ : TwoChartTorsor H C.toTwoChartCurve R'} {p₀ : T₁.P₀.torsor.tot ⟶ E₁.tot}
    {p₁ : T₁.P₁.torsor.tot ⟶ E₁.tot} {T₁' : TwoChartTorsor H C'.toTwoChartCurve R'}
    {p₀' : T₁'.P₀.torsor.tot ⟶ E₁.tot} {p₁' : T₁'.P₁.torsor.tot ⟶ E₁.tot}
    (hT₁ : IsRealisation E₁ T₁ p₀ p₁) (hT₁' : IsRealisation E₁ T₁' p₀' p₁') {f : R →ₐ[k] R'}
    (φ : TwoChartTorsor.Hom f T T₁) : Nonempty (TwoChartTorsor.Hom f T' T₁') := by
  obtain ⟨u, hu, -⟩ := (h.existsUnique_map hT₁ φ).exists
  obtain ⟨φ', -⟩ := (h'.existsUnique_hom hT₁' hu).exists
  exact ⟨φ'⟩

end ClassicalLanglands.BunG.IsRealisation

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C C' : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {U' : Cover (mirrorHom h) C'.toTwoChartCurve}
  {P : ℂ → Surface (RationalFunctions X)}

/-- The covers that one map from the half-plane gives for two covers of the curve. -/
theorem Cover.IsInduced.isFiner (hU : U.IsInduced P) (hU' : U'.IsInduced P) (h₀ : C'.U₀ ≤ C.U₀)
    (h₁ : C'.U₁ ≤ C.U₁) : U'.IsFiner U (TwoChartCover.restriction h₀ h₁) where
  subset₀ z hz := (hU'.mem_iff₀ z).2 fun h => (hU.mem_iff₀ z).1 hz (h₀ h)
  subset₁ z hz := (hU'.mem_iff₁ z).2 fun h => (hU.mem_iff₁ z).1 hz (h₁ h)
  apply₀ z a := by
    have : Nonempty C'.U₀ := C'.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
    have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
    rw [hU'.apply₀, hU.apply₀]
    exact congrArg _ (toRational_map h₀ a)
  apply₁ z a := by
    have : Nonempty C'.U₁ := C'.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
    have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
    rw [hU'.apply₁, hU.apply₁]
    exact congrArg _ (toRational_map h₁ a)

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FinitePresentation ℂ A]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {R : Type} [CommRing R] [Algebra ℂ R]

/-- **Families on a finer cover come from the given cover**, with the same flat members and the same
isomorphisms between members. -/
theorem exists_family_of_finer (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hι : IsComplexification ι)
    (hU : U.IsInduced P) (hU' : U'.IsInduced P) (h₀ : C'.U₀ ≤ C.U₀) (h₁ : C'.U₁ ≤ C.U₁)
    (T' : TwoChartTorsor A C'.toTwoChartCurve R) :
    ∃ T : TwoChartTorsor A C.toTwoChartCurve R,
      (∀ χ ρ, U.IsFlatAt ι ρ T χ ↔ U'.IsFlatAt ι ρ T' χ) ∧
      ∀ T₀' : TwoChartTorsor A C'.toTwoChartCurve ℂ, ∃ T₀ : TwoChartTorsor A C.toTwoChartCurve ℂ,
        ∀ χ : R →ₐ[ℂ] ℂ, Nonempty (TwoChartTorsor.Hom χ T' T₀') →
          Nonempty (TwoChartTorsor.Hom χ T T₀) := by
  obtain ⟨E, q₀', q₁', hT'⟩ := exists_isRealisation_torsor T'
  obtain ⟨T, q₀, q₁, hT⟩ := exists_isRealisation_family C E
  have hfin := hU.isFiner hU' h₀ h₁
  refine ⟨T, fun χ ρ => ⟨fun h => ?_, fun h => ?_⟩, fun T₀' => ?_⟩
  · obtain ⟨f⟩ := hT.nonempty_restriction hT' h₀ h₁
    exact h.restrict hfin f
  · obtain ⟨T₀, hT₀⟩ := exists_isFlatAt U hg hh hι ρ
    obtain ⟨E₀, p₀, p₁, hE₀⟩ := exists_isRealisation_torsor T₀
    obtain ⟨T₀', p₀', p₁', hE₀'⟩ := exists_isRealisation_family C' E₀
    obtain ⟨f⟩ := hE₀.nonempty_restriction hE₀' h₀ h₁
    obtain ⟨φ'⟩ := h.nonempty_hom (hT₀.restrict hfin f)
    obtain ⟨φ⟩ := hT'.nonempty_hom hT hE₀' hE₀ φ'
    exact (AlgHom.id_comp χ) ▸ (Cover.isFlatAt_comp_iff φ (AlgHom.id ℂ ℂ)).2 hT₀
  · obtain ⟨E₀, p₀', p₁', hE₀'⟩ := exists_isRealisation_torsor T₀'
    obtain ⟨T₀, p₀, p₁, hE₀⟩ := exists_isRealisation_family C E₀
    exact ⟨T₀, fun χ ⟨φ'⟩ => hT'.nonempty_hom hT hE₀' hE₀ φ'⟩

end UnitaryBundles
