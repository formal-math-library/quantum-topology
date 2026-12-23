/-
The pinched cylinder as a homology cylinder.
-/
import Canon.Lemmas.HomologyCylinder.CylinderModel
import Canon.Lemmas.HomologyCylinder.OrientationClass
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.Topology.Maps.Basic

/-!
# The pinched cylinder with a twisted top

For a homeomorphism `φ` of `Σ` fixed on the boundary the pinched cylinder over `Σ`, with the
bottom embedded by the identity and the top by `φ`, is a homology cylinder.

## Main results

* `exists_homeomorph_of_eq_iff`: surjections of a compact space with the same fibres.
* `HomologyCylinder.exists_pinchedCylinder`: it exists.
* `HomologyCylinder.exists_pinchedProjection`: it projects onto the surface.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped unitInterval

noncomputable section

/-- Two continuous surjections of a compact space onto Hausdorff spaces with the same fibres
differ by a homeomorphism of the targets. -/
theorem exists_homeomorph_of_eq_iff {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Z] [T2Space X] [T2Space Y] {q : Z → X} {q' : Z → Y}
    (hq : Continuous q) (hq' : Continuous q') (hs : Function.Surjective q)
    (hs' : Function.Surjective q') (h : ∀ a b, q a = q b ↔ q' a = q' b) :
    ∃ e : X ≃ₜ Y, ∀ a, e (q a) = q' a := by
  have hquot : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hs
  let f : X → Y := fun x => q' (hs x).choose
  have hf : ∀ a, f (q a) = q' a := fun a => (h _ _).1 (hs (q a)).choose_spec
  have hfc : Continuous f := hquot.continuous_iff.2 (hq'.congr fun a => (hf a).symm)
  have hbij : Function.Bijective f := by
    refine ⟨fun x x' hxx => ?_, fun y => ?_⟩
    · obtain ⟨a, rfl⟩ := hs x
      obtain ⟨b, rfl⟩ := hs x'
      rw [hf, hf] at hxx
      exact (h a b).2 hxx
    · obtain ⟨a, rfl⟩ := hs' y
      exact ⟨q a, hf a⟩
  have : CompactSpace X := ⟨by
    rw [← hs.range_eq]
    exact isCompact_range hq⟩
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hf⟩

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- A homeomorphism fixed on the boundary circle maps only boundary points to the boundary
circle. -/
theorem apply_mem_boundary_iff {φ : S.carrier ≃ₜ S.carrier} (hφ : φ ∈ Homeomorph.fixing S.boundary)
    {x : S.carrier} : φ x ∈ S.boundary ↔ x ∈ S.boundary := by
  refine ⟨fun h => ?_, fun h => by rw [hφ x h]; exact h⟩
  exact φ.injective (hφ _ h) ▸ h

/-- The pinched cylinder, twisted by `φ` at the top, is a homology cylinder. -/
theorem exists_pinchedCylinder (φ : S.homeoGroup) :
    ∃ (M : HomologyCylinder S) (q : C(S.carrier × I, M.carrier)),
      Function.Surjective q ∧
      (∀ x y s t, q (x, s) = q (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary)) ∧
      (∀ x, M.plus x = q ((φ : S.carrier ≃ₜ S.carrier) x, 1)) ∧ ∀ x, M.minus x = q (x, 0) := by
  obtain ⟨k, d, hk, hk0, hop, hdk, hd01, hd0⟩ := S.exists_depth
  obtain ⟨hM, hbd⟩ := Surface.OneBoundary.isTopologicalManifold_pinched hk hk0 hop hdk hd0
  set ψ : S.carrier ≃ₜ S.carrier := (φ : S.carrier ≃ₜ S.carrier) with hψ
  have hfix : ψ ∈ Homeomorph.fixing S.boundary := φ.2.1
  have hdφ : ∀ x, x ∈ S.boundary → d (ψ x) = 0 := fun x hx => by rw [hfix x hx]; exact (hd0 x).2 hx
  have : CompactSpace (S.pinched d) :=
    isCompact_iff_compactSpace.1 Surface.OneBoundary.isCompact_pinched
  let q : C(S.carrier × I, S.pinched d) :=
    ⟨fun p => ⟨(p.1, (p.2 : ℝ) * d p.1), mul_nonneg p.2.2.1 (hd01 _).1,
      mul_le_of_le_one_left (hd01 _).1 p.2.2.2⟩,
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul
        (d.continuous.comp continuous_fst))).subtype_mk _⟩
  let plus : C(S.carrier, S.pinched d) :=
    ⟨fun x => ⟨(ψ x, d (ψ x)), (hd01 _).1, le_rfl⟩,
      (ψ.continuous.prodMk (d.continuous.comp ψ.continuous)).subtype_mk _⟩
  let minus : C(S.carrier, S.pinched d) :=
    ⟨fun x => ⟨(x, 0), le_rfl, (hd01 _).1⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let pr : C(S.pinched d, S.carrier) :=
    ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  have hqs : Function.Surjective q := by
    rintro ⟨⟨x, t⟩, ht⟩
    by_cases h : d x = 0
    · exact ⟨(x, 0), Subtype.ext (Prod.ext rfl (by
        show ((0 : I) : ℝ) * d x = t
        rw [h, mul_zero]; exact le_antisymm ht.1 (h ▸ ht.2)))⟩
    · have hpos : 0 < d x := (hd01 x).1.lt_of_ne (Ne.symm h)
      exact ⟨(x, ⟨t / d x, div_nonneg ht.1 hpos.le, (div_le_one hpos).2 ht.2⟩),
        Subtype.ext (Prod.ext rfl (div_mul_cancel₀ t h))⟩
  have hqeq : ∀ x y s t, q (x, s) = q (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary) := by
    intro x y s t
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 (Subtype.ext_iff.1 h)
      have h1' : x = y := h1
      subst h1'
      refine ⟨rfl, ?_⟩
      by_cases hd : d x = 0
      · exact Or.inr ((hd0 x).1 hd)
      · exact Or.inl (Subtype.ext (mul_right_cancel₀ hd h2))
    · rintro ⟨rfl, rfl | hx⟩
      · rfl
      · exact Subtype.ext (Prod.ext rfl (by simp [q, (hd0 x).2 hx]))
  have : ConnectedSpace (S.pinched d) := hqs.connectedSpace q.continuous
  have hp : IsEmbedding plus :=
    (plus.continuous.isClosedEmbedding fun x y h =>
      ψ.injective (congrArg (fun z : S.pinched d => z.1.1) h)).isEmbedding
  have hm : IsEmbedding minus :=
    (minus.continuous.isClosedEmbedding fun x y h =>
      congrArg (fun z : S.pinched d => z.1.1) h).isEmbedding
  have hu : range plus ∪ range minus = manifoldBoundary 3 (S.pinched d) := by
    rw [hbd]
    ext z
    constructor
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (h | h)
      · exact Or.inr ⟨z.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      · refine Or.inl ⟨ψ.symm z.1.1, Subtype.ext (Prod.ext (ψ.apply_symm_apply _) ?_)⟩
        show d (ψ (ψ.symm z.1.1)) = z.1.2
        rw [ψ.apply_symm_apply]; exact h.symm
  have he : ∀ x ∈ S.boundary, plus x = minus x := fun x hx =>
    Subtype.ext (Prod.ext (hfix x hx) (hdφ x hx))
  have hi : range plus ∩ range minus = plus '' S.boundary := by
    ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      refine ⟨x, (apply_mem_boundary_iff hfix).1 ((hd0 _).1 ?_), rfl⟩
      exact (congrArg (fun w : S.pinched d => w.1.2) hy).symm
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, (he x hx).symm⟩
  let ep : ContinuousMap.HomotopyEquiv S.carrier (S.pinched d) :=
    { toFun := plus
      invFun := (ψ.symm : C(S.carrier, S.carrier)).comp pr
      left_inv := by
        rw [show ((ψ.symm : C(S.carrier, S.carrier)).comp pr).comp plus = ContinuousMap.id _ from
          ContinuousMap.ext fun x => ψ.symm_apply_apply x]
      right_inv := ⟨{
        toFun := fun p => ⟨(p.2.1.1, (1 - (p.1 : ℝ)) * d p.2.1.1 + (p.1 : ℝ) * p.2.1.2),
          add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (hd01 _).1) (mul_nonneg p.1.2.1 p.2.2.1),
          by nlinarith [p.1.2.1, p.2.2.2]⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (Prod.ext (ψ.apply_symm_apply _).symm (by
          show (1 - ((0 : I) : ℝ)) * d z.1.1 + ((0 : I) : ℝ) * z.1.2 = d (ψ (ψ.symm z.1.1))
          rw [ψ.apply_symm_apply]; simp))
        map_one_left := fun z => Subtype.ext (Prod.ext rfl (by simp)) }⟩ }
  let em : ContinuousMap.HomotopyEquiv S.carrier (S.pinched d) :=
    { toFun := minus
      invFun := pr
      left_inv := ContinuousMap.Homotopic.refl _
      right_inv := ⟨{
        toFun := fun p => ⟨(p.2.1.1, (p.1 : ℝ) * p.2.1.2), mul_nonneg p.1.2.1 p.2.2.1,
          (mul_le_of_le_one_left p.2.2.1 p.1.2.2).trans p.2.2.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (Prod.ext rfl (by simp [minus, pr]))
        map_one_left := fun z => Subtype.ext (Prod.ext rfl (by simp)) }⟩ }
  have hiso : ∀ n, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom plus)) :=
    fun n => (singularHomologyIsoOfHomotopyEquiv _ n ep).isIso_hom
  obtain ⟨z, hμ, hz₁, hz₂⟩ := exists_orientationClass S hM plus minus hu he hp hi
    (subsingleton_homology_of_isIso S plus hiso).1
  exact ⟨{
    carrier := S.pinched d
    isTopologicalManifold := hM
    compactSpace := inferInstance
    fundamentalClass := z
    exists_orientation := hμ
    plus := plus
    minus := minus
    isEmbedding_plus := hp
    isEmbedding_minus := hm
    range_union_range := hu
    range_inter_range := hi
    eq_on_boundary := he
    orientation_plus := hz₁
    orientation_minus := hz₂
    isIso_plus := hiso
    isIso_minus := fun n => (singularHomologyIsoOfHomotopyEquiv _ n em).isIso_hom },
    q, hqs, hqeq, fun x => Subtype.ext (Prod.ext rfl (by simp [plus, q, hψ])),
    fun x => Subtype.ext (Prod.ext rfl (by simp [minus, q]))⟩

/-- A space with such a quotient map from `Σ × [0, 1]` projects onto the surface. -/
theorem exists_pinchedProjection {M : Type} [TopologicalSpace M] [T2Space M]
    {q : C(S.carrier × I, M)} (hs : Function.Surjective q)
    (hq : ∀ x y s t, q (x, s) = q (y, t) ↔ x = y ∧ (s = t ∨ x ∈ S.boundary)) :
    ∃ r : C(M, S.carrier), ∀ x s, r (q (x, s)) = x := by
  have := S.isOfType.compactSpace
  let f : M → S.carrier := fun m => (hs m).choose.1
  have hf : ∀ a, f (q a) = a.1 := fun a => ((hq _ _ _ _).1 (hs (q a)).choose_spec).1
  exact ⟨⟨f, (q.continuous.isClosedMap.isQuotientMap q.continuous hs).continuous_iff.2
    (continuous_fst.congr fun a => (hf a).symm)⟩, fun x s => hf (x, s)⟩

end HomologyCylinder

end
