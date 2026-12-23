/-
Homeomorphisms of an open and closed part of a surface, extended by the identity.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.HomeoDehnTwist

/-!
# Extension by the identity

A self-homeomorphism of an open and closed part `K` of a space extends by the identity to the whole
space.  For an oriented manifold this carries the homeomorphisms which preserve the orientation and
fix the boundary to such homeomorphisms, isotopies to isotopies and Dehn twists to Dehn twists.

## Main definitions

* `FurtherTheorems.MaximalMarkings.extend hK`: the extension, a homomorphism of groups.
* `FurtherTheorems.MaximalMarkings.extendMod hK o`: the extension of mapping classes.

## Main results

* `FurtherTheorems.MaximalMarkings.isotopicThrough_extend`: isotopies extend.
* `FurtherTheorems.MaximalMarkings.isLeftDehnTwist_extend`: Dehn twists extend.
-/

open scoped Manifold ContDiff Topology
open Set Surface TopologicalSpace

noncomputable section

namespace FurtherTheorems.MaximalMarkings

section Topology

variable {S : Type*} [TopologicalSpace S] {K : Opens S}

open Classical in
/-- A family of permutations of an open and closed part which is continuous in all variables stays
so after extension by the identity. -/
theorem continuous_ofSubtype (hK : IsClosed (K : Set S)) {T : Type*} [TopologicalSpace T]
    {σ : T → Equiv.Perm K} (hσ : Continuous fun p : T × K => σ p.1 p.2) :
    Continuous fun p : T × S => Equiv.Perm.ofSubtype (σ p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ K
  · refine ((Topology.IsOpenEmbedding.id.prodMap K.isOpenEmbedding').continuousAt_iff
      (x := (t, (⟨x, hx⟩ : K)))).1 (Continuous.continuousAt ?_)
    exact (continuous_subtype_val.comp hσ).congr fun p =>
      (Equiv.Perm.ofSubtype_apply_coe (σ p.1) p.2).symm
  · refine continuousAt_snd.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds (show (t, x).2 ∉ K from hx)]
      with p hp
    exact (Equiv.Perm.ofSubtype_apply_of_not_mem (σ p.1) hp).symm

open Classical in
/-- **Extension by the identity** of the self-homeomorphisms of an open and closed part. -/
def extend (hK : IsClosed (K : Set S)) : (K ≃ₜ K) →* (S ≃ₜ S) where
  toFun g :=
    { toEquiv := Equiv.Perm.ofSubtype g.toEquiv
      continuous_toFun := (continuous_ofSubtype hK (T := Unit) (σ := fun _ => g.toEquiv)
        (g.continuous.comp continuous_snd)).comp (Continuous.prodMk_right ())
      continuous_invFun := (continuous_ofSubtype hK (T := Unit) (σ := fun _ => g.toEquiv⁻¹)
        (g.symm.continuous.comp continuous_snd)).comp (Continuous.prodMk_right ()) }
  map_one' := by
    ext x
    exact congrArg (fun σ : Equiv.Perm S => σ x) (map_one Equiv.Perm.ofSubtype)
  map_mul' g h := by
    ext x
    exact congrArg (fun σ : Equiv.Perm S => σ x)
      (map_mul Equiv.Perm.ofSubtype g.toEquiv h.toEquiv)

variable (hK : IsClosed (K : Set S)) (g : K ≃ₜ K)

/-- The extension in the part. -/
theorem extend_val (x : K) : extend hK g x = g x := by
  classical exact Equiv.Perm.ofSubtype_apply_coe _ x

/-- The extension outside the part. -/
theorem extend_of_notMem {x : S} (hx : x ∉ K) : extend hK g x = x := by
  classical exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

/-- Images of subsets of the part under the extension. -/
theorem extend_image (A : Set K) : extend hK g '' (Subtype.val '' A) = Subtype.val '' (g '' A) := by
  rw [image_image, image_image]
  exact image_congr fun x _ => extend_val hK g x

/-- The extension keeps the subsets outside the part. -/
theorem extend_image_of_disjoint {A : Set S} (hA : Disjoint A K) : extend hK g '' A = A :=
  (image_congr fun _ hx => extend_of_notMem hK g (disjoint_left.1 hA hx)).trans (image_id A)

variable {hK g}

/-- Isotopies extend by the identity. -/
theorem isotopicThrough_extend {G : Subgroup (K ≃ₜ K)} {G' : Subgroup (S ≃ₜ S)}
    (hG : ∀ k ∈ G, extend hK k ∈ G') {f : K ≃ₜ K} (h : Homeomorph.IsotopicThrough G f g) :
    Homeomorph.IsotopicThrough G' (extend hK f) (extend hK g) := by
  classical
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
  choose k hk hkF using hF
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨_, continuous_ofSubtype hK
    (σ := fun t => (k t).toEquiv) (F.continuous.congr fun p => (hkF p.1 p.2).symm)⟩, ?_, ?_,
    fun t => ⟨extend hK (k t), hG _ (hk t), fun x => rfl⟩⟩
  · have : k 0 = f := Homeomorph.ext fun x => (hkF 0 x).trans (h0 x)
    exact fun x => this ▸ rfl
  · have : k 1 = g := Homeomorph.ext fun x => (hkF 1 x).trans (h1 x)
    exact fun x => this ▸ rfl

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {K : Opens S} (hK : IsClosed (K : Set S))
  {g : K ≃ₜ K}

/-- The extension fixes the boundary if the homeomorphism does. -/
theorem extend_mem_fixing (hg : g ∈ Homeomorph.fixing (I.boundary K)) :
    extend hK g ∈ Homeomorph.fixing (I.boundary S) := fun x hx => by
  by_cases hxK : x ∈ K
  · have : (⟨x, hxK⟩ : K) ∈ I.boundary K := by
      rw [ModelWithCorners.boundary_open]
      exact hx
    exact (extend_val hK g ⟨x, hxK⟩).trans (congrArg _ (hg _ this))
  · exact extend_of_notMem hK g hxK

/-- The extension of a smooth map is smooth. -/
theorem contMDiff_extend (hg : ContMDiff I I ∞ g) : ContMDiff I I ∞ (extend hK g) := fun x => by
  by_cases hx : x ∈ K
  · exact contMDiffAt_subtype_iff.1 ((contMDiff_subtype_val.comp hg).congr (extend_val hK g)
      ⟨x, hx⟩)
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact extend_of_notMem hK g hy

section Orientation

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S}

/-- The extension of a diffeomorphism which preserves the orientation and fixes the boundary. -/
theorem extend_mem_diffeoGroup (hg : g ∈ diffeoGroup (o.restrictOpens K) ∅) :
    extend hK g ∈ diffeoGroup o ∅ := by
  obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, -⟩ := hg
  have h1' := contMDiff_extend hK h1
  refine ⟨⟨⟨h1', contMDiff_extend hK (g := g⁻¹) h2, fun x => ?_⟩, extend_mem_fixing hK h4⟩,
    image_empty _⟩
  by_cases hx : x ∈ K
  · exact (o.restrictOpens_preserves K ⟨x, hx⟩).of_comp_right
      (Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
        ((o.restrictOpens_preserves K _).comp (h3 ⟨x, hx⟩)
          ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
          (h1.mdifferentiableAt (by simp)))
        (.of_forall fun y => (extend_val hK g y).symm)) (h1'.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · refine (o.preservesAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact (extend_of_notMem hK g hy).symm

variable [FiniteDimensional ℝ E]

omit [IsManifold I ∞ S] in
/-- The extension preserves the orientation if the homeomorphism does. -/
theorem homeomorphPreserves_extend [IsManifold I 1 S] {o : Manifold.Orientation I S}
    (hg : (o.restrictOpens K).HomeomorphPreserves (o.restrictOpens K) g) :
    o.HomeomorphPreserves o (extend hK g) := by
  classical
  intro x hx
  by_cases hxK : x ∈ K
  · lift x to K using hxK
    have hx' : x ∈ I.interior K := by
      rw [ModelWithCorners.interior_open]
      exact hx
    obtain ⟨A, U, G, hA, hU, hUs, hUm, hG, hGU⟩ := hg x hx'
    let r : S → K := fun y => if h : y ∈ K then ⟨y, h⟩ else x
    have hr : ∀ y : K, r y = y := fun y => dif_pos y.2
    have hrc : ContinuousOn r K := continuousOn_iff_continuous_domRestrict.2
      (continuous_id.congr fun y => (hr y).symm)
    have hs : ∀ y z : K, z ∈ (extChartAt I y).source → (z : S) ∈ (extChartAt I (y : S)).source := by
      intro y z hz
      rw [extChartAt_source] at hz ⊢
      exact hz.2
    have he := extend_val hK g x
    have h' := extend_val hK g
    generalize extend hK g x = z at he ⊢
    subst he
    refine ⟨A, Subtype.val '' U, G ∘ Prod.map r id, hA,
      K.isOpenEmbedding'.isOpenMap.image_mem_nhds hU, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hs x y (hUs hy)
    · rintro _ ⟨y, hy, rfl⟩
      rw [h']
      exact hs _ _ (hUm hy)
    · refine hG.comp ((hrc.mono ?_).prodMap continuousOn_id) ?_
      · rintro _ ⟨y, -, rfl⟩
        exact y.2
      · rintro ⟨_, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
        exact ⟨by simpa [hr] using hy, ht⟩
    · rintro _ ⟨y, hy, rfl⟩
      rw [h', ← Subtype.ext_iff]
      simp only [Function.comp_apply, Prod.map_apply, hr, id]
      exact hGU y hy
  · have he := extend_of_notMem hK g hxK
    have h' : ∀ y ∉ K, extend hK g y = y := fun y hy => extend_of_notMem hK g hy
    obtain ⟨A, U, G, hA, hU, hUs, hUm, hG, hGU⟩ := o.homeomorphPreserves_id x hx
    generalize extend hK g x = z at he ⊢
    subst he
    refine ⟨A, U ∩ (K : Set S)ᶜ, G, hA, Filter.inter_mem hU (hK.isOpen_compl.mem_nhds hxK),
      inter_subset_left.trans hUs, ?_, hG.mono (prod_mono_left inter_subset_left), ?_⟩
    · rintro y hy
      rw [h' y hy.2]
      exact hUm hy.1
    · intro y hy
      rw [h' y hy.2]
      exact hGU y hy.1

/-- The extension of a homeomorphism which preserves the orientation and fixes the boundary. -/
theorem extend_mem_homeoGroup (hg : g ∈ homeoGroup (o.restrictOpens K) ∅) :
    extend hK g ∈ homeoGroup o ∅ :=
  ⟨homeomorphPreserves_extend hK hg.1, extend_mem_fixing hK hg.2.1, image_empty _⟩

variable (o) in
/-- **Extension by the identity** of mapping classes. -/
def extendMod : HomeoMod (o.restrictOpens K) ∅ →* HomeoMod o ∅ :=
  QuotientGroup.map _ _ (((extend hK).comp (Subgroup.subtype _)).codRestrict _ fun g =>
    extend_mem_homeoGroup hK g.2) fun _ hg =>
      Homeomorph.mem_isotopicToOne.2 (map_one (extend hK) ▸
        isotopicThrough_extend (fun _ hk => extend_mem_homeoGroup hK hk)
          (Homeomorph.mem_isotopicToOne.1 hg))

/-- **Dehn twists extend by the identity** to Dehn twists. -/
theorem isLeftDehnTwist_extend [T2Space S] {c : Set K} {φ : HomeoMod (o.restrictOpens K) ∅}
    (h : IsLeftDehnTwist (o.restrictOpens K) c φ) :
    IsLeftDehnTwist o (Subtype.val '' c) (extendMod hK o φ) := by
  obtain ⟨h, f, f', c₀, hf, ⟨e, k, he, hsm, hor, -, hcore, hke, hko, hk⟩, rfl, rfl⟩ := h
  let i : diffeoGroup (o.restrictOpens K) ∅ → homeoGroup (o.restrictOpens K) ∅ :=
    fun q => ⟨q, diffeoGroup_le_homeoGroup ∅ q.2⟩
  have hfk : (HomeoMod.mk f : HomeoMod (o.restrictOpens K) ∅) = HomeoMod.mk (i k⁻¹) := by
    have hm : (QuotientGroup.mk f' : Mod (o.restrictOpens K) ∅) = QuotientGroup.mk k⁻¹ := by
      rw [QuotientGroup.mk_inv, hk, inv_inv]
    refine HomeoMod.mk_eq_mk_iff.2 (hf ▸ ?_)
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
      (Mod.mk_eq_mk_iff.1 hm).isotopicThrough
    exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
      ⟨diffeoGroup_le_homeoGroup ∅ hk.1, hk.2⟩⟩
  let k' : diffeoGroup o ∅ := ⟨extend hK k, extend_mem_diffeoGroup hK k.2⟩
  refine ⟨⟨extend hK h, extend_mem_homeoGroup hK h.2⟩,
    ⟨extend hK (i k⁻¹), extend_mem_homeoGroup hK (i k⁻¹).2⟩, k'⁻¹, Subtype.val '' c₀,
    (map_inv (extend hK) (k : K ≃ₜ K)).symm, ⟨Subtype.val ∘ e, k',
      Topology.IsEmbedding.subtypeVal.comp he, contMDiff_subtype_val.comp hsm, ?_, disjoint_empty _,
      ?_, fun p => (extend_val hK _ _).trans (congrArg _ (hke p)), ?_, ?_⟩, extend_image hK _ _, ?_⟩
  · exact fun p => (o.restrictOpens_preserves K _).comp (hor p)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hsm.mdifferentiableAt (by simp))
  · rw [image_comp, hcore]
  · intro x hx
    by_cases hxK : x ∈ K
    · refine (extend_val hK _ ⟨x, hxK⟩).trans (congrArg Subtype.val (hko ⟨x, hxK⟩ ?_))
      rintro ⟨p, hp⟩
      exact hx ⟨p, congrArg Subtype.val hp⟩
    · exact extend_of_notMem hK _ hxK
  · rw [QuotientGroup.mk_inv, inv_inv]
  · show _ = extendMod hK o (HomeoMod.mk h * HomeoMod.mk f * (HomeoMod.mk h)⁻¹)
    rw [hfk, map_mul, map_mul, map_inv]
    rfl

end Orientation

end FurtherTheorems.MaximalMarkings
