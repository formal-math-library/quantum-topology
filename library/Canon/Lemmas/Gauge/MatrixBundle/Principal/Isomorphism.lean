/-
Isomorphisms by local maps are isomorphisms of principal bundles.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Lemmas.Gauge.EquivariantMap
import Canon.Lemmas.Gauge.MatrixBundle.Principal.Basic

/-!
# Isomorphisms of bundles by transition functions

Let `P` and `P'` present the smooth principal bundles `B` and `B'`.  The isomorphisms of `P'` with
`P` over an open set, given by local maps, are the smooth equivariant maps from `B'` to `B` over
this set.

## Main definition

* `Gauge.MatrixBundle.IsomorphismOn.Reads`: the local maps are the coordinates of the map.

## Main results

* `Gauge.MatrixBundle.Presents.existsUnique_map`: the presented principal bundle is unique.
* `Gauge.MatrixBundle.IsomorphismOn.exists_isMapOver`: an isomorphism by local maps is exactly one
  isomorphism of principal bundles.
* `Gauge.MatrixBundle.exists_isomorphismOn_of_isMapOver`: every isomorphism of principal bundles
  has local maps.
-/

open Bundle MulOpposite Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u u' w w' uM uK

namespace Gauge.MatrixBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace F K] [Group K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [CompactSpace K] [T2Space K]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {ι : K →* 𝔸}
  {B : PrincipalBundle.{u} K M} [ChartedSpace H₁ B.E] [IsManifold I₁ ∞ B.E]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  {B' : PrincipalBundle.{u'} K M} [ChartedSpace H₂ B'.E] [IsManifold I₂ ∞ B'.E]
  {P : MatrixBundle.{w} I M (MonoidHom.mrange ι)} {P' : MatrixBundle.{w'} I M (MonoidHom.mrange ι)}
  {s : P.ι → M → B.E}

omit [FiniteDimensional ℝ F] [CompactSpace K] [T2Space K] [FiniteDimensional ℝ 𝔸] in
/-- **The presented principal bundle is unique** up to a unique isomorphism. -/
theorem Presents.existsUnique_map (hB : B.IsSmooth I 𝓘(ℝ, F) I₁) (hB' : B'.IsSmooth I 𝓘(ℝ, F) I₂)
    {t : P.ι → M → B'.E} (hs : P.Presents I₁ ι B s) (ht : P.Presents I₂ ι B' t) :
    ∃! φ : B.E → B'.E, PrincipalBundle.IsMapOver I₁ I₂ φ univ ∧
      ∀ i, ∀ x ∈ P.baseSet i, φ (s i x) = t i x := by
  have hU : ⋃ i, P.baseSet i = univ := iUnion_eq_univ_iff.2 P.exists_mem
  obtain ⟨φ, h1, h2⟩ := PrincipalBundle.exists_isMapOver hB hB' P.isOpen_baseSet
    hs.contMDiffOn hs.proj_eq ht.contMDiffOn ht.proj_eq fun i j x hx g hg => by
      have h := hs.eq_smul i j x hx _ (map_groupTransition hx)
      rw [h, PrincipalBundle.op_smul_eq_op_smul_iff] at hg
      rw [ht.eq_smul i j x hx _ (map_groupTransition hx), hg]
  rw [hU] at h1
  refine ⟨φ, ⟨h1, h2⟩, fun ψ hψ => ?_⟩
  have h3 := hψ.1.eqOn h1 fun x _ => by
    obtain ⟨i, hi⟩ := P.exists_mem x
    exact ⟨s i x, hs.proj_eq i x hi, (hψ.2 i x hi).trans (h2 i x hi).symm⟩
  rwa [preimage_univ, eqOn_univ] at h3

/-- The local maps of the isomorphism `Φ` are the coordinates of the map `φ` of principal bundles:
`φ (s' a) = s i · h i a`. -/
def IsomorphismOn.Reads {U : Set M} (Φ : IsomorphismOn P' P U) (s : P.ι → M → B.E)
    (s' : P'.ι → M → B'.E) (φ : B'.E → B.E) : Prop :=
  ∀ i a, ∀ x ∈ P.baseSet i ∩ P'.baseSet a ∩ U, ∀ g : K, ι g = Φ.toFun i a x →
    φ (s' a x) = op g • s i x

variable {s' : P'.ι → M → B'.E} {U : Set M}

/-- **An isomorphism by local maps is an isomorphism of principal bundles.** -/
theorem IsomorphismOn.exists_isMapOver (hB : B.IsSmooth I 𝓘(ℝ, F) I₁)
    (hB' : B'.IsSmooth I 𝓘(ℝ, F) I₂) (hι : Continuous ι) (hinj : Injective ι)
    (hs : P.Presents I₁ ι B s) (hs' : P'.Presents I₂ ι B' s') (hU : IsOpen U)
    (Φ : IsomorphismOn P' P U) :
    ∃ φ : B'.E → B.E, PrincipalBundle.IsMapOver I₂ I₁ φ U ∧ Φ.Reads s s' φ ∧
      ∀ ψ : B'.E → B.E, PrincipalBundle.IsMapOver I₂ I₁ ψ U → Φ.Reads s s' ψ →
        EqOn ψ φ (B'.proj ⁻¹' U) := by
  have hh (k : P.ι × P'.ι) (x : M) : ∃ g : K, x ∈ P.baseSet k.1 ∩ P'.baseSet k.2 ∩ U →
      ι g = Φ.toFun k.1 k.2 x := by
    by_cases hx : x ∈ P.baseSet k.1 ∩ P'.baseSet k.2 ∩ U
    · obtain ⟨g, hg⟩ := Φ.mem k.1 k.2 x hx
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => (hx h).elim⟩
  choose h hh using hh
  have hV (k : P.ι × P'.ι) : IsOpen (P.baseSet k.1 ∩ P'.baseSet k.2 ∩ U) :=
    ((P.isOpen_baseSet k.1).inter (P'.isOpen_baseSet k.2)).inter hU
  have hUe : ⋃ k : P.ι × P'.ι, P.baseSet k.1 ∩ P'.baseSet k.2 ∩ U = U := by
    refine Subset.antisymm (iUnion_subset fun k => inter_subset_right) fun x hx => ?_
    obtain ⟨i, hi⟩ := P.exists_mem x
    obtain ⟨a, ha⟩ := P'.exists_mem x
    exact mem_iUnion.2 ⟨(i, a), ⟨hi, ha⟩, hx⟩
  have ht (k : P.ι × P'.ι) : ContMDiffOn I I₁ ∞ (fun x => op (h k x) • s k.1 x)
      (P.baseSet k.1 ∩ P'.baseSet k.2 ∩ U) := by
    intro x hx
    have h1 : ContMDiffAt I 𝓘(ℝ, F) ∞ (h k) x := by
      refine contMDiffAt_of_rep_comp hι hinj
        (((Φ.smoothOn k.1 k.2).contMDiffAt ((hV k).mem_nhds hx)).congr_of_eventuallyEq ?_)
      filter_upwards [(hV k).mem_nhds hx] with y hy
      exact hh k y hy
    exact (hB.contMDiff_smul.contMDiffAt.comp x (((hs.contMDiffOn k.1).contMDiffAt
      ((P.isOpen_baseSet k.1).mem_nhds hx.1.1)).prodMk h1)).contMDiffWithinAt
  obtain ⟨φ, h1, h2⟩ := PrincipalBundle.exists_isMapOver hB' hB hV (s := fun k => s' k.2)
    (t := fun k x => op (h k x) • s k.1 x)
    (fun k => (hs'.contMDiffOn k.2).mono fun x hx => hx.1.2)
    (fun k x hx => hs'.proj_eq k.2 x hx.1.2) ht
    (fun k x hx => by rw [B.proj_smul, hs.proj_eq k.1 x hx.1.1]) fun k l x hx g hg => by
      have hx' : x ∈ P'.baseSet k.2 ∩ P'.baseSet l.2 := ⟨hx.1.1.2, hx.2.1.2⟩
      have hx'' : x ∈ P.baseSet k.1 ∩ P.baseSet l.1 := ⟨hx.1.1.1, hx.2.1.1⟩
      rw [hs'.eq_smul k.2 l.2 x hx' _ (map_groupTransition hx'),
        PrincipalBundle.op_smul_eq_op_smul_iff] at hg
      rw [← hg, hs.eq_smul k.1 l.1 x hx'' _ (map_groupTransition hx''), smul_smul, smul_smul,
        ← op_mul, ← op_mul]
      refine congrArg (fun a => op a • s k.1 x) (hinj ?_)
      rw [map_mul, map_mul, hh l x hx.2, hh k x hx.1, map_groupTransition hx',
        map_groupTransition hx'', Φ.compatible k.1 l.1 k.2 l.2 x ⟨⟨hx'', hx'⟩, hx.1.2⟩, ← mul_assoc,
        ← mul_assoc, P.transition_mul k.1 l.1 k.1 x ⟨hx'', hx''.1⟩,
        P.transition_self k.1 x hx''.1, one_mul]
  rw [hUe] at h1
  have h3 : Φ.Reads s s' φ := fun i a x hx g hg => by
    rw [h2 (i, a) x hx]
    exact congrArg (fun b => op b • s i x) (hinj ((hh (i, a) x hx).trans hg.symm))
  refine ⟨φ, h1, h3, fun ψ hψ hψr => hψ.eqOn h1 fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := P.exists_mem x
  obtain ⟨a, ha⟩ := P'.exists_mem x
  refine ⟨s' a x, hs'.proj_eq a x ha, ?_⟩
  have hg := hh (i, a) x ⟨⟨hi, ha⟩, hx⟩
  rw [h3 i a x ⟨⟨hi, ha⟩, hx⟩ _ hg, hψr i a x ⟨⟨hi, ha⟩, hx⟩ _ hg]

omit [IsManifold I₂ ∞ B'.E] in
/-- **An isomorphism of principal bundles is an isomorphism by local maps.** -/
theorem exists_isomorphismOn_of_isMapOver (hB : B.IsSmooth I 𝓘(ℝ, F) I₁) (hι : Continuous ι)
    (hinj : Injective ι) (hs : P.Presents I₁ ι B s) (hs' : P'.Presents I₂ ι B' s')
    {φ : B'.E → B.E} (hφ : PrincipalBundle.IsMapOver I₂ I₁ φ U) :
    ∃ Φ : IsomorphismOn P' P U, Φ.Reads s s' φ := by
  choose τ hτ hτs using fun i => PrincipalBundle.exists_contMDiffOn_coord hB (P.isOpen_baseSet i)
    (hs.contMDiffOn i) (hs.proj_eq i)
  have hp (i : P.ι) (a : P'.ι) (x : M) (hx : x ∈ P.baseSet i ∩ P'.baseSet a ∩ U) :
      B.proj (φ (s' a x)) = x := by
    have h := hs'.proj_eq a x hx.1.2
    rw [hφ.proj_eq _ (h.symm ▸ hx.2), h]
  have hc (i : P.ι) (a : P'.ι) (x : M) (hx : x ∈ P.baseSet i ∩ P'.baseSet a ∩ U) :
      op (τ i (φ (s' a x))) • s i x = φ (s' a x) := by
    have h := (hτs i (φ (s' a x)) ((hp i a x hx).symm ▸ hx.1.1) _).2 rfl
    rwa [hp i a x hx] at h
  refine ⟨⟨fun i a x => ι (τ i (φ (s' a x))), fun i a => ?_, fun i a x _ => ⟨_, rfl⟩,
    fun i a x _ => (Group.isUnit _).map ι, fun i a x _ => ⟨(τ i (φ (s' a x)))⁻¹,
      (Ring.inverse_unit (Units.map ι (toUnits (τ i (φ (s' a x)))))).symm⟩,
    fun i j a b x hx => ?_⟩, fun i a x hx g hg => ?_⟩
  · refine (contMDiff_rep (E := F) hι).comp_contMDiffOn ((hτ i).comp (hφ.contMDiffOn.comp
      ((hs'.contMDiffOn a).mono fun x hx => hx.1.2) fun x hx => ?_) fun x hx => ?_)
    · exact (congrArg (· ∈ U) (hs'.proj_eq a x hx.1.2)).mpr hx.2
    · exact (congrArg (· ∈ P.baseSet i) (hp i a x hx)).mpr hx.1.1
  · have hij : x ∈ P.baseSet j ∩ P.baseSet i := ⟨hx.1.1.2, hx.1.1.1⟩
    have hab : x ∈ P'.baseSet a ∩ P'.baseSet b := hx.1.2
    rw [← map_groupTransition hij, ← map_groupTransition hab, ← map_mul, ← map_mul]
    refine congrArg ι ((PrincipalBundle.op_smul_eq_op_smul_iff (p := s j x)).1 ?_)
    rw [hc j b x ⟨⟨hx.1.1.2, hx.1.2.2⟩, hx.2⟩, hs'.eq_smul a b x hab _ (map_groupTransition hab),
      hφ.map_smul _ ((hs'.proj_eq a x hx.1.2.1).symm ▸ hx.2), op_mul, mul_smul, op_mul, mul_smul,
      ← hs.eq_smul j i x hij _ (map_groupTransition hij), hc i a x ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2⟩]
  · rw [hinj hg, hc i a x hx]

end Gauge.MatrixBundle
