/-
The decomposed diagram of a surface diagram is unique.
-/
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Sutured.Floer.DecomposedDiagram

/-!
# Uniqueness of the decomposed diagram

The surface of a decomposed diagram is covered by two open parts, the complements of the two copies
of the region.  The projection is one to one on each of them, onto the surface without the edges `B`
and onto the surface without the edges `A`.  So the surface is glued from these two, and a region
with its edges has exactly one decomposed diagram, up to biholomorphism over the surface.

## Main results

* `FurtherNotions.DecomposedDiagram.bijOn_compl_copyB`: the part without the edges `B`.
* `FurtherNotions.DecomposedDiagram.bijOn_compl_copyA`: the part without the edges `A`.
* `FurtherNotions.DecomposedDiagram.exists_iff_exists_diffeomorph`: the surfaces with a projection and
  curves that are the decomposed diagram of a region are those biholomorphic to a given one.
-/

open scoped Manifold ContDiff
open Set Topology

namespace FurtherNotions

namespace DecomposedDiagram

section Sets

variable {X X' S : Type*} {p : X → S} {p' : X' → S}

/-- A map which is one to one over the complement of `R` and from `C` to `R` without `E`, where `C`
and `D` are disjoint and make up the preimage of `R`, is one to one from the complement of `D` to
that of `E`. -/
theorem bijOn_compl {R E : Set S} {C D : Set X} (hE : E ⊆ R) (hR : p ⁻¹' R = C ∪ D)
    (hCD : Disjoint C D) (hO : BijOn p (p ⁻¹' R)ᶜ Rᶜ) (hC : BijOn p C (R \ E)) :
    BijOn p Dᶜ Eᶜ := by
  have h₁ : Dᶜ = (p ⁻¹' R)ᶜ ∪ C := Set.ext fun x => by
    have : x ∈ C → x ∉ D := fun h => disjoint_left.1 hCD h
    rw [hR, mem_union, mem_compl_iff, mem_compl_iff, mem_union]
    tauto
  have h₂ : Eᶜ = Rᶜ ∪ R \ E := Set.ext fun x => by
    have := @hE x
    rw [mem_union, mem_compl_iff, mem_compl_iff, mem_sdiff]
    tauto
  rw [h₁, h₂]
  refine hO.union hC ?_
  rintro x (hx | hx) y (hy | hy) h
  · exact hO.injOn hx hy h
  · exact absurd (show p x ∈ R from h ▸ (hC.mapsTo hy).1) hx
  · exact absurd (show p y ∈ R from h ▸ (hC.mapsTo hx).1) hy
  · exact hC.injOn hx hy h

/-- Two maps to one set that are one to one from `D` and `D'` to the same subset, and from their
complements to the same subset, differ by a bijection which carries `D` to `D'`. -/
theorem exists_equiv_of_bijOn {D : Set X} {D' : Set X'} {T U : Set S} (h₁ : BijOn p D T)
    (h₁' : BijOn p' D' T) (h₂ : BijOn p Dᶜ U) (h₂' : BijOn p' D'ᶜ U) :
    ∃ e : X ≃ X', p' ∘ e = p ∧ e ⁻¹' D' = D := by
  classical
  let a : D ≃ D' := (h₁.equiv p).trans (h₁'.equiv p').symm
  let b : (Dᶜ : Set X) ≃ (D'ᶜ : Set X') := (h₂.equiv p).trans (h₂'.equiv p').symm
  have ha (x : D) : p' (a x) = p x :=
    congrArg Subtype.val ((h₁'.equiv p').apply_symm_apply (h₁.equiv p x))
  have hb (x : (Dᶜ : Set X)) : p' (b x) = p x :=
    congrArg Subtype.val ((h₂'.equiv p').apply_symm_apply (h₂.equiv p x))
  let e : X ≃ X' := (Equiv.Set.sumCompl D).symm.trans ((a.sumCongr b).trans (Equiv.Set.sumCompl D'))
  have h (x : X) (hx : x ∈ D) : e x = a ⟨x, hx⟩ := by
    simp [e, Equiv.Set.sumCompl_symm_apply_of_mem hx]
  have h' (x : X) (hx : x ∉ D) : e x = b ⟨x, hx⟩ := by
    simp [e, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
  refine ⟨e, funext fun x => ?_, Set.ext fun x => ?_⟩
  · by_cases hx : x ∈ D
    · exact (congrArg p' (h x hx)).trans (ha _)
    · exact (congrArg p' (h' x hx)).trans (hb _)
  · by_cases hx : x ∈ D
    · exact iff_of_true (by rw [mem_preimage, h x hx]; exact (a ⟨x, hx⟩).2) hx
    · exact iff_of_false (by rw [mem_preimage, h' x hx]; exact (b ⟨x, hx⟩).2) hx

end Sets

/-- A map to the source of a local homeomorphism `p` is continuous on a set which it sends to an
open set where `p` is one to one, if its composite with `p` is. -/
theorem continuousOn_of_injOn {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] {p : Y → S} (hp : IsLocalHomeomorph p) {V : Set Y} (hV : IsOpen V)
    (hi : InjOn p V) {U : Set X} {f : X → Y} (hf : MapsTo f U V) (hc : Continuous (p ∘ f)) :
    ContinuousOn f U := by
  have h : IsOpenEmbedding (V.domRestrict p) :=
    (hp.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      hi.injective
  have h' : Continuous (hf.restrict f U V) :=
    h.isInducing.continuous_iff.2 (hc.comp continuous_subtype_val)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h')

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [TopologicalSpace S'']
  [ChartedSpace ℂ S''] [RiemannSurface S''] {ι ι' ι'' : Type*} {α β : ι → Set S}
  {α' β' : ι' → Set S'} {α'' β'' : ι'' → Set S''} (Q : DecomposedDiagram α β α' β')

/-- The edges lie in the region. -/
theorem union_edges_subset_region : Q.edgeA ∪ Q.edgeB ⊆ Q.region :=
  Q.frontier_region ▸ Q.isSubsurface.1.frontier_subset

/-- **The first part.** Off the second copy the projection is one to one onto the surface without
the edges `B`. -/
theorem bijOn_compl_copyB : BijOn Q.proj Q.copyBᶜ Q.edgeBᶜ :=
  bijOn_compl (subset_union_right.trans Q.union_edges_subset_region) Q.preimage_region
    Q.disjoint_copies Q.bijOn_outside Q.bijOn_copyA

/-- **The second part.** Off the first copy the projection is one to one onto the surface without
the edges `A`. -/
theorem bijOn_compl_copyA : BijOn Q.proj Q.copyAᶜ Q.edgeAᶜ :=
  bijOn_compl (subset_union_left.trans Q.union_edges_subset_region)
    (Q.preimage_region.trans (union_comm _ _)) Q.disjoint_copies.symm Q.bijOn_outside Q.bijOn_copyB

variable {Q} in
/-- A map over the surface between two decomposed diagrams which respects the complements of the
copies of the region is holomorphic. -/
theorem contMDiff_of_mapsTo {Q' : DecomposedDiagram α β α'' β''} {f : S' → S''}
    (hf : Q'.proj ∘ f = Q.proj) (hA : MapsTo f Q.copyAᶜ Q'.copyAᶜ)
    (hB : MapsTo f Q.copyBᶜ Q'.copyBᶜ) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  have hp := Q'.isLocalDiffeomorph.isLocalHomeomorph
  have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Q'.proj ∘ f) := hf ▸ Q.isLocalDiffeomorph.contMDiff
  have hU : Q.copyAᶜ ∪ Q.copyBᶜ = univ := by
    rw [← compl_inter, Q.disjoint_copies.inter_eq, compl_empty]
  refine (Q'.isLocalDiffeomorph.contMDiff_comp_iff_left ?_).1 hs
  rw [← continuousOn_univ, ← hU]
  exact (continuousOn_of_injOn hp Q'.isClosed_copies.1.isOpen_compl Q'.bijOn_compl_copyA.injOn hA
    hs.continuous).union_of_isOpen
      (continuousOn_of_injOn hp Q'.isClosed_copies.2.isOpen_compl Q'.bijOn_compl_copyB.injOn hB
        hs.continuous) Q.isClosed_copies.1.isOpen_compl Q.isClosed_copies.2.isOpen_compl

/-- **A region has one decomposed diagram.** A surface with a map `q` to the surface of `P` and with
curves is the decomposed diagram of `P` exactly if it is biholomorphic to a given one over the
surface of `P`, and the biholomorphism carries the curves to each other. -/
theorem exists_iff_exists_diffeomorph {q : S'' → S} :
    (∃ Q' : DecomposedDiagram α β α'' β'', Q'.region = Q.region ∧ Q'.edgeA = Q.edgeA ∧
      Q'.edgeB = Q.edgeB ∧ Q'.proj = q) ↔
    ∃ e : S' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'', q ∘ e = Q.proj ∧ range α'' = image e '' range α' ∧
      range β'' = image e '' range β' := by
  constructor
  · rintro ⟨Q', hP, hA, hB, rfl⟩
    obtain ⟨e, he, heB⟩ := exists_equiv_of_bijOn Q.bijOn_copyB (hP ▸ hA ▸ Q'.bijOn_copyB)
      Q.bijOn_compl_copyB (hB ▸ Q'.bijOn_compl_copyB)
    have heA : e ⁻¹' Q'.copyA = Q.copyA := by
      have h (x) : e x ∈ Q'.copyA ∪ Q'.copyB ↔ x ∈ Q.copyA ∪ Q.copyB := by
        rw [← Q.preimage_region, ← Q'.preimage_region, hP, ← he]
        rfl
      ext x
      have h₁ := h x
      have h₂ : e x ∈ Q'.copyB ↔ x ∈ Q.copyB := heB ▸ Iff.rfl
      have h₃ : e x ∈ Q'.copyA → e x ∉ Q'.copyB := fun h => disjoint_left.1 Q'.disjoint_copies h
      have h₄ : x ∈ Q.copyA → x ∉ Q.copyB := fun h => disjoint_left.1 Q.disjoint_copies h
      rw [mem_union, mem_union] at h₁
      rw [mem_preimage]
      tauto
    have hs : Q.proj ∘ e.symm = Q'.proj :=
      funext fun y => (congrFun he (e.symm y)).symm.trans (congrArg Q'.proj (e.apply_symm_apply y))
    have hm {C : Set S'} {C' : Set S''} (h : e ⁻¹' C' = C) :
        MapsTo e Cᶜ C'ᶜ ∧ MapsTo e.symm C'ᶜ Cᶜ :=
      ⟨fun x hx h' => hx (h ▸ h'), fun y hy h' => hy <| by
        rw [← h, mem_preimage, e.apply_symm_apply] at h'
        exact h'⟩
    let E : S' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'' :=
      { toEquiv := e
        contMDiff_toFun := contMDiff_of_mapsTo he (hm heA).1 (hm heB).1
        contMDiff_invFun := contMDiff_of_mapsTo hs (hm heA).2 (hm heB).2 }
    have hc {C : Set S'} {C' : Set S''} (h : e ⁻¹' C' = C) (U : Set S) :
        image e (Q.proj ⁻¹' U \ C) = Q'.proj ⁻¹' U \ C' := by
      rw [← h, ← he, preimage_comp, ← preimage_sdiff, image_preimage_eq _ e.surjective]
    refine ⟨E, he, ?_, ?_⟩
    · rw [Q.range_lower, Q'.range_lower, ← range_comp]
      exact congrArg range (funext fun i => (hc heB (α i)).symm)
    · rw [Q.range_upper, Q'.range_upper, ← range_comp]
      exact congrArg range (funext fun i => (hc heA (β i)).symm)
  · rintro ⟨e, he, hα, hβ⟩
    have he' : Function.Bijective e := e.bijective
    have hi (U : Set S) : e '' (Q.proj ⁻¹' U) = q ⁻¹' U := by
      rw [← he, preimage_comp, image_preimage_eq _ he'.surjective]
    have hb {C : Set S'} {T : Set S} (h : BijOn Q.proj C T) : BijOn q (e '' C) T :=
      (bijOn_comp_iff he'.injective.injOn).1 (he ▸ h)
    refine ⟨{
      region := Q.region
      edgeA := Q.edgeA
      edgeB := Q.edgeB
      copyA := e '' Q.copyA
      copyB := e '' Q.copyB
      proj := q
      isSubsurface := Q.isSubsurface
      frontier_region := Q.frontier_region
      isClosed_edges := Q.isClosed_edges
      disjoint_edges := Q.disjoint_edges
      hasCorners := Q.hasCorners
      disjoint_lower := Q.disjoint_lower
      disjoint_upper := Q.disjoint_upper
      isLocalDiffeomorph :=
        (Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff e).1 (he ▸ Q.isLocalDiffeomorph)
      bijOn_outside := by
        rw [← hi, ← image_compl_eq he']
        exact hb Q.bijOn_outside
      preimage_region := by rw [← hi, Q.preimage_region, image_union]
      isClosed_copies := ⟨e.toHomeomorph.isClosed_image.2 Q.isClosed_copies.1,
        e.toHomeomorph.isClosed_image.2 Q.isClosed_copies.2⟩
      disjoint_copies := (disjoint_image_iff he'.injective).2 Q.disjoint_copies
      bijOn_copyA := hb Q.bijOn_copyA
      bijOn_copyB := hb Q.bijOn_copyB
      range_lower := ?_
      range_upper := ?_ }, rfl, rfl, rfl, rfl⟩
    · rw [hα, Q.range_lower, ← range_comp]
      exact congrArg range (funext fun i => (image_sdiff he'.injective _ _).trans (by rw [hi]))
    · rw [hβ, Q.range_upper, ← range_comp]
      exact congrArg range (funext fun i => (image_sdiff he'.injective _ _).trans (by rw [hi]))

end DecomposedDiagram

end FurtherNotions
