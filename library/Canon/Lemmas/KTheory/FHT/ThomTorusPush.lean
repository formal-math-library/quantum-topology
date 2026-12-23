/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CoordinatePush
import Canon.Lemmas.KTheory.FHT.PushforwardTorus
import Canon.Lemmas.KTheory.FHT.TorusExtend

/-!
# The push-forward of a representation through the classes of the coordinates

An extension by zero along a squeeze that keeps the signs of linear coordinates of a lattice
quotient, onto a bounded convex open set on which the quotient is an open embedding, goes to the
extension along the composite under the map from the classes of the coordinates to those of the
quotient.  So the push-forward of a representation, restricted to the maximal torus, is the image
under this map of the field of the line of an eigenvector times its class of scalar functions,
extended along the squeeze and transported to the coordinates of the torus.

## Main results

* `KTheory.CompactOperatorBundle.toTorus_pushK_signPush`: the comparison of the extensions.
* `LieStrata.IsCompactFrame.HasToTorusValue`: the shape of the value.
* `LieStrata.IsCompactFrame.exists_pullK_torus_eq_toTorus`: the push-forward in the coordinates.
-/

open Topology Set Function InnerProductSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P ι Q Q₁ Q₂ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [LocallyCompactSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q₁] [MulAction G Q₁]
  [TopologicalSpace Q₂] [MulAction G Q₂] [Fintype ι] [DecidableEq ι]
  {τ : CompactOperatorBundle G X H P}
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}
  {σ₁ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q₁}
  {σ₂ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q₂}
  {p : WithTrivialAction G (ι → ℝ) → X} {K : ι → SubMulAction G X} {Fπ : Q → P}
  (hπ : IsBundleMap σ τ p Fπ) (hp : IsLatticeQuotient p K)
  {T : ι → WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Ft : ι → Q → Q}
  (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
  (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
  (hTπ : ∀ c, Fπ ∘ Ft c = Fπ) (hσ : σ.HalfBoxesVanish)

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace G] [ContinuousSMul G X] in
/-- An open embedding restricted to a part that is the whole space. -/
theorem isOpenEmbedding_restrict_of_forall_mem {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    {f : Y → X} (hf : IsOpenEmbedding f) {S' : SubMulAction G Y} (hS' : ∀ x, x ∈ S')
    {S : SubMulAction G X} (h : MapsTo f S' S) : IsOpenEmbedding (h.restrict f S' S) := by
  have hS : IsOpen (S' : Set Y) := by
    rw [Set.eq_univ_of_forall hS']
    exact isOpen_univ
  have ho := hf.comp hS.isOpenEmbedding_subtypeVal
  refine ⟨ho.isEmbedding.codRestrict _ fun y => h y.2, ?_⟩
  rw [show range (h.restrict f S' S) = Subtype.val ⁻¹' range f from Set.ext fun z => ?_]
  · exact hf.isOpen_range.preimage continuous_subtype_val
  exact ⟨fun ⟨y, hy⟩ => ⟨y.1, congrArg Subtype.val hy⟩,
    fun ⟨y, hy⟩ => ⟨⟨y, hS' y⟩, Subtype.ext hy⟩⟩

include hT hTc hTπ in
/-- **An extension along a squeeze in changed coordinates goes to the extension along the
composite.** -/
theorem toTorus_pushK_signPush
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
      (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)
    {j : ℕ} (hj : Fintype.card ι ≤ j)
    {h : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Fh : Q₂ → Q₁}
    (hb : IsBundleMap σ₂ σ₁ h Fh) (ho : IsOpenEmbedding h)
    (hsign : ∀ y i, SignType.sign ((h y).out i) = SignType.sign (y.out i))
    {l : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Fl : Q₁ → Q}
    (hl : IsBundleMap σ₁ σ l Fl) (hlo : IsOpenEmbedding l)
    {U : Set (ι → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUn : U.Nonempty) (hrange : range (fun y => (l (h y)).out) = U)
    (hpo : IsOpenEmbedding (p ∘ l ∘ h))
    (hlm : MapsTo l (coordBox (G := G) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ))))
    (hlmo : IsOpenEmbedding (hlm.restrict l
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ)))))
    (hm : MapsTo (p ∘ l ∘ h) (coordBox (G := G) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction G (ι → ℝ))) ((⊤ : SubMulAction G X) : Set X))
    (hmo : IsOpenEmbedding (hm.restrict (p ∘ l ∘ h) _ _))
    (x : σ₂.PartK (coordBox (axisBox (∅ : Finset ι) univ)) j) :
    toTorus hπ hp hσ j (hl.pushK hlm hlmo j (hb.signPush ho hsign (isSignSet_axisBox ∅) j x)) =
      (hπ.comp (hl.comp hb)).pushK hm hmo j x := by
  have hwhole : ∀ y, y ∈ (coordBox (G := G) (axisBox (∅ : Finset ι) univ) :
      SubMulAction G (WithTrivialAction G (ι → ℝ))) := fun y i => by simp [axisBox]
  let S : SubMulAction G (WithTrivialAction G (ι → ℝ)) :=
    { carrier := {y | y.out ∈ U}
      smul_mem' := fun _ _ hy => hy }
  have hSr : ∀ y, y ∈ S ↔ y ∈ range (l ∘ h) := fun y =>
    (iff_of_eq (congrArg (y.out ∈ ·) hrange.symm)).trans
      ⟨fun ⟨z, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, hz⟩⟩
  have hW : (S : Set (WithTrivialAction G (ι → ℝ))) ⊆
      coordBox (G := G) (axisBox (∅ : Finset ι) univ) := fun y _ => hwhole y
  have hSo : IsOpen (S : Set (WithTrivialAction G (ι → ℝ))) :=
    (hUo.preimage continuous_id :)
  have hWo : IsOpenEmbedding (Set.inclusion hW) :=
    IsOpenEmbedding.inclusion hW (hSo.preimage continuous_subtype_val)
  have hS : MapsTo (l ∘ h) (coordBox (G := G) (axisBox (∅ : Finset ι) univ) :
      Set (WithTrivialAction G (ι → ℝ))) S := fun y _ => (hSr _).2 ⟨y, rfl⟩
  have hS' := isOpenEmbedding_restrict_of_forall_mem (hlo.comp ho) hwhole hS
  have hpS : MapsTo p (S : Set (WithTrivialAction G (ι → ℝ)))
      ((⊤ : SubMulAction G X) : Set X) := fun _ _ => trivial
  have hpSo : IsOpenEmbedding (hpS.restrict p _ ((⊤ : SubMulAction G X) : Set X)) := by
    let e := (Equiv.ofBijective _ ⟨hS'.injective, fun (z : S) =>
      ((hSr z.1).1 z.2).elim fun y hy => ⟨⟨y, hwhole y⟩, Subtype.ext hy⟩⟩).toHomeomorphOfIsInducing
        hS'.isInducing
    have hq := (isOpenEmbedding_restrict_of_forall_mem hpo hwhole hm).comp e.symm.isOpenEmbedding
    refine cast (congrArg IsOpenEmbedding (funext fun z => Subtype.ext ?_)) hq
    show p ((l ∘ h) (e.symm z).1) = p z.1
    exact congrArg p (congrArg Subtype.val (e.apply_symm_apply z))
  have ho₁ := isOpenEmbedding_restrict_of_forall_mem (hlo.comp ho) hwhole
    (S := coordBox (G := G) (axisBox (∅ : Finset ι) univ)) fun y _ => hwhole _
  have e₁ : hl.pushK hlm hlmo j (hb.signPush ho hsign (isSignSet_axisBox ∅) j x) =
      (hl.comp hb).pushK (fun y _ => hwhole _) ho₁ j x :=
    hl.pushK_pushK hb hlm hlmo _ _ ho₁ j x
  have e₂ : σ.isBundleMap_id.pushK hW hWo j ((hl.comp hb).pushK hS hS' j x) =
      (hl.comp hb).pushK (fun y _ => hwhole _) ho₁ j x :=
    (σ.isBundleMap_id.pushK_pushK (hl.comp hb) hW hWo hS hS' ho₁ j x).trans
      ((σ.isBundleMap_id.comp (hl.comp hb)).pushK_congr (hl.comp hb) rfl rfl _ _ _ _ j x)
  rw [e₁, ← e₂, toTorus_pushK hπ hp hT hTc hTπ hσ hinj hex hj hUc hUo hUb hUn (fun y => Iff.rfl)
    hW hWo hpS hpSo]
  exact hπ.pushK_pushK (hl.comp hb) hpS hpSo hS hS' hmo j x

end KTheory.CompactOperatorBundle

namespace LieStrata.IsCompactFrame

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting

attribute [local instance high] KTheory.CompactOperatorBundle.pullbackFramesAction

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The squeeze of the coordinates reaches the whole ball. -/
theorem range_torusRadial {ε : ℝ} (hε : 0 < ε) :
    range (hF.torusRadial ε) = hF.torusLie ⁻¹' Metric.ball 0 ε := by
  refine Subset.antisymm (range_subset_iff.2 fun y => ?_) fun y hy => ?_
  · rw [mem_preimage, mem_ball_zero_iff, hF.torusLie_torusRadial]
    exact norm_squeeze_lt hε _
  · have hd : 0 < ε - ‖hF.torusLie y‖ := sub_pos.2 (mem_ball_zero_iff.1 hy)
    refine ⟨(1 / (ε - ‖hF.torusLie y‖)) • y, ?_⟩
    rw [torusRadial, smul_smul, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.2 hd)]
    convert one_smul ℝ y using 2
    field_simp
    ring

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- The linear change of the coordinates of the torus. -/
def coordChange (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    EquivariantMap hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ))
      (WithTrivialAction hF.torusGroup (ι → ℝ)) :=
  ⟨⟨fun y => WithTrivialAction.mk (A y.out), A.continuous⟩, fun _ _ => rfl⟩

/-- The squeeze as an equivariant map. -/
def coordSqueezeMap (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    EquivariantMap hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ))
      (WithTrivialAction hF.torusGroup (ι → ℝ)) :=
  ⟨⟨hF.coordSqueeze A ε, (hF.isOpenEmbedding_coordSqueeze A hε).continuous⟩, fun _ _ => rfl⟩

omit [CompactSpace G] [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The change of coordinates is an open embedding. -/
theorem isOpenEmbedding_coordChange (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    IsOpenEmbedding (hF.coordChange A).1 :=
  A.toHomeomorph.isOpenEmbedding

variable {d : ℕ} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {r : ℝ} {p : P}
  {π : G →* unitary (K →L[ℂ] K)} {s : lieSubmodule G → P}

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- The value on the torus through the classes of the coordinates: the image of the extension
along the squeeze, in linear coordinates `A`, of the line of `x₀` times the class of the cell
whose functions are the symbol of the spinors times `ν⁻¹ V`.  As a definition, the statements
using it keep small types. -/
def HasToTorusValue (p : P) (x₀ : K) {ν : hF.torusGroup →* ℂ} (hνc : Continuous ν)
    (S : SpinOrientation G d) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {ε : ℝ} (hε : 0 < ε)
    {Kp : ι → SubMulAction hF.torusGroup hF.torusPart}
    (hp : IsLatticeQuotient (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))).1 Kp)
    (hσ : ((hF.torusTwisting τ).pullback
      (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))).HalfBoxesVanish)
    {SG : SubMulAction G (Conjugation G)} (hSG : (SG : Set (Conjugation G)) = univ)
    (h : MapsTo (Subtype.val : hF.torusPart → Conjugation G)
      ((⊤ : SubMulAction hF.torusGroup hF.torusPart) : Set hF.torusPart) SG)
    (hpr : IsProperMap (h.restrict (Subtype.val : hF.torusPart → Conjugation G) _ _))
    (hlm : MapsTo (hF.coordChange A).1 (coordBox (G := hF.torusGroup)
        (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction hF.torusGroup (ι → ℝ)))
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction hF.torusGroup (ι → ℝ))))
    (hlmo : IsOpenEmbedding (hlm.restrict (hF.coordChange A).1
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction hF.torusGroup (ι → ℝ)))
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction hF.torusGroup (ι → ℝ)))))
    (x : τ.TwistedKDegree d) : Prop :=
    ∃ (E : (hF.torusTwisting τ).PullbackFrames (hF.coordChart A hε) → K →L[ℂ] K)
      (hE : ((hF.torusTwisting τ).pullback (hF.coordChart A hε)).IsInvariantProjection E)
      (w : (trivialTwisting hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) ℂ).PartK
        (coordBox (axisBox (∅ : Finset ι) univ)) d),
      (∀ q, q.1.1.out = 0 → q.1.2.1 = p → E q = rankOne ℂ x₀ x₀) ∧
      cellK hF.torusGroup _ (coordBox (axisBox (∅ : Finset ι) univ))
          (fun _ i => by simp [axisBox]) d w = exteriorMul
        (WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d)))
        (1 : hF.torusGroup →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        ((hF.isProperSymbol_torusVector A S.lie).symbolClass
          (S.lie.continuous_evenRep.comp continuous_subtype_val)
          (S.lie.continuous_oddRep.comp continuous_subtype_val))
        (repClass (invTwistRep (V.comp hF.torusGroup.subtype) ν)
          (continuous_invTwistRep (hV.comp continuous_subtype_val) hνc)) ∧
      (hF.isBundleMapAlong_torus τ).pullK continuous_subtype_val h hpr d
          (τ.suspendedK0EquivRestrict hSG _ (τ.twistedKDegreeEquiv d x)) =
        toTorus ((hF.torusTwisting τ).isBundleMap_pullback
            (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))) hp hσ d
          (((hF.torusTwisting τ).isBundleMap_frameMap (hF.torusCoord A)
              (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))) (hF.coordChange A)
              fun _ => rfl).pushK hlm hlmo d
            (((hF.torusTwisting τ).isBundleMap_frameMap (hF.coordChart A hε) (hF.torusCoord A)
                (hF.coordSqueezeMap A hε) fun _ => rfl).signPush
              (hF.isOpenEmbedding_coordSqueeze A hε) (hF.sign_coordSqueeze A hε)
              (isSignSet_axisBox ∅) d
              (hE.lineK (trivialTwisting hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) ℂ)
                (coordBox (axisBox (∅ : Finset ι) univ)) d w)))

-- The frames of the pull-backs carry their actions through several layers of products.
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **The push-forward of a representation on the torus, through the classes of the
coordinates.**  It is the image of the extension along the squeeze, in linear coordinates `A`, of
the line of an eigenvector `x₀` of weight `ν` times the class of the cell whose functions are the
symbol of the spinors times `ν⁻¹ V`. -/
theorem exists_pullK_torus_eq_toTorus (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v : K, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r)) {ε : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r) (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) {x₀ : K} (hx₀ : ‖x₀‖ = 1)
    {ν : hF.torusGroup →* ℂ} (hνc : Continuous ν)
    (heig : ∀ g : hF.torusGroup, (π g : K →L[ℂ] K) x₀ = ν g • x₀)
    (S : SpinOrientation G d) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ} (hV : Continuous V)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) {x : τ.TwistedKDegree d} (hx : IsPushforwardOfSplitClass τ S V x)
    {Kp : ι → SubMulAction hF.torusGroup hF.torusPart}
    (hp : IsLatticeQuotient (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))).1 Kp)
    {T : ι → WithTrivialAction hF.torusGroup (ι → ℝ) → WithTrivialAction hF.torusGroup (ι → ℝ)}
    {Ft : ι → (hF.torusTwisting τ).PullbackFrames
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))) →
      (hF.torusTwisting τ).PullbackFrames (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))}
    (hT : ∀ c, IsBundleMap
      ((hF.torusTwisting τ).pullback (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))))
      ((hF.torusTwisting τ).pullback (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))))
      (T c) (Ft c))
    (hTc : ∀ c y i, (T c y).out i = y.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
    (hTπ : ∀ c q, (Ft c q).1.2 = q.1.2)
    (hσ : ((hF.torusTwisting τ).pullback
      (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))).HalfBoxesVanish)
    (hinjT : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ y,
      y - unitShift hT hTc ∅ j i y ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        y ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap
      ((hF.torusTwisting τ).pullback (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))))
      ((hF.torusTwisting τ).pullback (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))) f F ∧
      (∀ y i, (f y).out i = y.out i + (m i : ℝ)) ∧ ∀ q, (F q).1.2 = q.1.2)
    (hd : Fintype.card ι ≤ d)
    {SG : SubMulAction G (Conjugation G)} (hSG : (SG : Set (Conjugation G)) = univ)
    (h : MapsTo (Subtype.val : hF.torusPart → Conjugation G)
      ((⊤ : SubMulAction hF.torusGroup hF.torusPart) : Set hF.torusPart) SG)
    (hpr : IsProperMap (h.restrict (Subtype.val : hF.torusPart → Conjugation G) _ _))
    (hlm : MapsTo (hF.coordChange A).1 (coordBox (G := hF.torusGroup)
        (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction hF.torusGroup (ι → ℝ)))
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction hF.torusGroup (ι → ℝ))))
    (hlmo : IsOpenEmbedding (hlm.restrict (hF.coordChange A).1
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction hF.torusGroup (ι → ℝ)))
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction hF.torusGroup (ι → ℝ))))) :
    hF.HasToTorusValue p x₀ hνc S hV A hε hp hσ hSG h hpr hlm hlmo x := by
  have hwhole : ∀ y, y ∈ (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset ι) univ) :
      SubMulAction hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ))) := fun y i => by
    simp [axisBox]
  have hεinj := hinj.mono (Metric.ball_subset_ball hεr)
  have hc : MapsTo (hF.coordChart A hε).1 (coordBox (G := hF.torusGroup)
      (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction hF.torusGroup (ι → ℝ)))
      ((⊤ : SubMulAction hF.torusGroup hF.torusPart) : Set hF.torusPart) := fun _ _ => trivial
  have hco := isOpenEmbedding_restrict_of_forall_mem (hF.isOpenEmbedding_coordChart A hε hεinj)
    hwhole hc
  refine Exists.elim (hs.exists_pullK_torus_eq_pushK hF hr hπc hinj hε hεr hchar hx₀ hνc heig S hV
    A hx hSG (ST := ⊤) (fun _ => trivial) h hpr hwhole hc hco) fun E h₁ => ?_
  refine h₁.elim fun hE h₂ => h₂.elim fun w h₃ => ?_
  delta HasToTorusValue
  refine ⟨E, hE, w, fun q hq0 hqp => ?_, h₃.2.1, ?_⟩
  · have h1 : q.1.2.1 =
        τ.act (s (squeeze ε (hF.torusLie (A q.1.1.out)))) (1 : unitary (K →L[ℂ] K)) := by
      rw [τ.act_one, hq0, map_zero, map_zero, squeeze, smul_zero, hs.map_zero, hqp]
    exact (h₃.1 q 1 h1).trans (by simp)
  · refine h₃.2.2.trans ?_
    have hπ := (hF.torusTwisting τ).isBundleMap_pullback
      (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ)))
    have hTπ' : ∀ c, (fun q : (hF.torusTwisting τ).PullbackFrames
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))) => q.1.2) ∘ Ft c =
        fun q => q.1.2 := fun c => funext (hTπ c)
    have hb := (hF.torusTwisting τ).isBundleMap_frameMap (hF.coordChart A hε) (hF.torusCoord A)
      (hF.coordSqueezeMap A hε) fun _ => rfl
    have hl := (hF.torusTwisting τ).isBundleMap_frameMap (hF.torusCoord A)
      (hF.torusCoord (ContinuousLinearEquiv.refl ℝ (ι → ℝ))) (hF.coordChange A) fun _ => rfl
    have hUb : Bornology.IsBounded (hF.torusLie ⁻¹' Metric.ball 0 ε) := by
      obtain ⟨C, -, hC⟩ := hF.torusLie.exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 hF.injective_torusLie)
      exact hC.isBounded_preimage Metric.isBounded_ball
    have hrange : range (fun y => ((hF.coordChange A).1 ((hF.coordSqueezeMap A hε).1 y)).out) =
        hF.torusLie ⁻¹' Metric.ball 0 ε := by
      rw [← hF.range_torusRadial hε,
        show (fun y => ((hF.coordChange A).1 ((hF.coordSqueezeMap A hε).1 y)).out) =
            hF.torusRadial ε ∘ fun y => A y.out from funext fun y => hF.map_coordSqueeze A ε y]
      exact Function.Surjective.range_comp A.surjective _
    have key := toTorus_pushK_signPush hπ hp hT hTc hTπ' hσ hinjT
      (fun m => (hex m).elim fun f hf => hf.elim fun F hF' =>
        ⟨f, F, hF'.1, hF'.2.1, funext hF'.2.2⟩) hd
      hb (hF.isOpenEmbedding_coordSqueeze A hε) (hF.sign_coordSqueeze A hε) hl
      (hF.isOpenEmbedding_coordChange A) ((convex_ball _ _).linear_preimage hF.torusLie)
      (Metric.isOpen_ball.preimage hF.torusLie.continuous_of_finiteDimensional) hUb
      ⟨0, by simpa using hε⟩ hrange (hF.isOpenEmbedding_coordChart A hε hεinj) hlm hlmo hc hco
      (hE.lineK (trivialTwisting hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) ℂ)
        (coordBox (axisBox (∅ : Finset ι) univ)) d w)
    refine Eq.trans ?_ key.symm
    exact IsBundleMap.pushK_congr _ _ rfl rfl _ _ _ _ d _

end LieStrata.IsCompactFrame

end
