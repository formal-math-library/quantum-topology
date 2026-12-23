/-
A solid cylinder with its two ends glued, inside an oriented three-manifold.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.TopManifold.BoundaryNotKlein
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.Topology.MappingTorus.Restrict

/-!
# A glued cylinder in an oriented three-manifold

The image of a solid cylinder `D² × [0, 1]`, injective but for the gluing of its two ends by a
homeomorphism of the disc, is a solid torus: the homeomorphism is isotopic to the identity or to
the conjugation, and a solid Klein bottle does not lie in an oriented manifold of its dimension.

## Main results

* `FloerLinks.Greene.exists_solidTorus_of_glued_cylinder`: the solid torus.
-/

open Set Metric Topology TopManifold
open scoped unitInterval ComplexConjugate

noncomputable section

namespace FloerLinks.Greene

/-- The closed unit disc. -/
private abbrev D : Type := closedBall (0 : ℂ) 1

variable {X : Type} [TopologicalSpace X]

/-- A map of the cylinder is injective but for the gluing of the bottom to the top by `φ`. -/
def IsGluedBy (Ψ : D × I → X) (φ : D → D) : Prop :=
  ∀ a b : D × I, Ψ a = Ψ b ↔
    a = b ∨ ((a.2 : ℝ) = 0 ∧ (b.2 : ℝ) = 1 ∧ b.1 = φ a.1) ∨
      ((a.2 : ℝ) = 1 ∧ (b.2 : ℝ) = 0 ∧ a.1 = φ b.1)

/-- A glued cylinder descends to the mapping torus of its gluing. -/
theorem exists_isClosedEmbedding_of_isGluedBy [T2Space X] {Ψ : D × I → X} (hΨ : Continuous Ψ)
    {φ : D ≃ₜ D} (hg : IsGluedBy Ψ φ) {M : Type*} [TopologicalSpace M] {q : D × ℝ → M}
    (hq : MappingTorusB.IsPresentation φ q) :
    ∃ g : M → X, IsClosedEmbedding g ∧ ∀ a : D × I, g (q (a.1, (a.2 : ℝ))) = Ψ a := by
  have : CompactSpace M := hq.compactSpace
  have hcq : IsQuotientMap fun a : D × I => q (a.1, (a.2 : ℝ)) := hq.isQuotientMap_restrict_Icc
  have hfib : ∀ a b : D × I, q (a.1, (a.2 : ℝ)) = q (b.1, (b.2 : ℝ)) ↔ Ψ a = Ψ b := fun a b => by
    rw [hq.apply_eq_iff_of_mem_Icc a.2.2 b.2.2, hg]
    simp only [Prod.ext_iff, Subtype.ext_iff]
  let g : M → X := fun m => Ψ (Function.surjInv hcq.surjective m)
  have hval : ∀ a : D × I, g (q (a.1, (a.2 : ℝ))) = Ψ a := fun a =>
    (hfib _ _).1 (Function.surjInv_eq hcq.surjective _)
  have hgc : Continuous g := hcq.continuous_iff.2 (hΨ.congr fun a => (hval a).symm)
  refine ⟨g, hgc.isClosedEmbedding fun m m' h => ?_, hval⟩
  obtain ⟨a, rfl⟩ := hcq.surjective m
  obtain ⟨b, rfl⟩ := hcq.surjective m'
  rw [hval, hval] at h
  exact (hfib a b).2 h

/-- A glued cylinder may be rebuilt with any isotopic involution as gluing, without a change of
its image or of the image of its side. -/
theorem exists_isGluedBy_of_isotopicB {Ψ : D × I → X} (hΨ : Continuous Ψ) {φ ρ : D ≃ₜ D}
    (hg : IsGluedBy Ψ φ) (hρ : ∀ z, ρ (ρ z) = z) (hiso : φ.IsotopicB ρ) :
    ∃ χ : D × I → X, Continuous χ ∧ IsGluedBy χ ρ ∧ range χ = range Ψ ∧
      χ '' {a | ‖(a.1 : ℂ)‖ = 1} = Ψ '' {a | ‖(a.1 : ℂ)‖ = 1} := by
  obtain ⟨F⟩ := hiso.symm
  let G : D × I → D := fun a => F (a.2, ρ a.1)
  have hGc : Continuous G := by fun_prop
  have hbij : ∀ t, Function.Bijective fun x : D => G (x, t) := fun t =>
    (F.prop t).bijective.comp ρ.bijective
  have h0 : ∀ x, G (x, 0) = x := fun x => (F.apply_zero _).trans (hρ x)
  have h1 : ∀ x, G (x, 1) = φ (ρ x) := fun x => F.apply_one _
  have hrim : ∀ x t, ‖(G (x, t) : ℂ)‖ = 1 ↔ ‖(x : ℂ)‖ = 1 := fun x t => by
    let e : D ≃ₜ D := ρ.trans (F.prop t).homeomorph
    refine ⟨fun h => ?_, fun h => Homeomorph.norm_apply_closedBall_eq_one e x h⟩
    rw [← e.symm_apply_apply x]
    exact Homeomorph.norm_apply_closedBall_eq_one e.symm _ h
  refine ⟨fun a => Ψ (G a, a.2), hΨ.comp (hGc.prodMk continuous_snd), fun a b => ?_, ?_, ?_⟩
  · show Ψ (G a, a.2) = Ψ (G b, b.2) ↔ _
    rw [hg]
    obtain ⟨x, s⟩ := a
    obtain ⟨y, t⟩ := b
    refine or_congr ?_ (or_congr ?_ ?_)
    · simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩
        exact ⟨(hbij s).1 h, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    · refine and_congr_right fun hs => and_congr_right fun ht => ?_
      obtain rfl : s = 0 := Subtype.ext hs
      obtain rfl : t = 1 := Subtype.ext ht
      rw [h0, h1, φ.injective.eq_iff]
      exact ⟨fun h : ρ y = x => (hρ y).symm.trans (congrArg ρ h),
        fun h : y = ρ x => (congrArg ρ h).trans (hρ x)⟩
    · refine and_congr_right fun hs => and_congr_right fun ht => ?_
      obtain rfl : s = 1 := Subtype.ext hs
      obtain rfl : t = 0 := Subtype.ext ht
      rw [h0, h1, φ.injective.eq_iff]
      exact ⟨fun h : ρ x = y => (hρ x).symm.trans (congrArg ρ h),
        fun h : x = ρ y => (congrArg ρ h).trans (hρ y)⟩
  · refine Subset.antisymm (range_subset_iff.2 fun a => mem_range_self _) ?_
    rintro _ ⟨⟨y, t⟩, rfl⟩
    obtain ⟨x, rfl⟩ := (hbij t).2 y
    exact ⟨(x, t), rfl⟩
  · ext p
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(G a, a.2), (hrim a.1 a.2).2 ha, rfl⟩
    · rintro ⟨⟨y, t⟩, hy, rfl⟩
      obtain ⟨x, rfl⟩ := (hbij t).2 y
      exact ⟨(x, t), (hrim x t).1 hy, rfl⟩

variable [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]

/-- **No solid Klein bottle in an oriented three-manifold.** -/
theorem not_isGluedBy_conj (μ : ROrientation ℤ 3 X) {Ψ : D × I → X} (hΨ : Continuous Ψ)
    {ρ : D ≃ₜ D} (hρ : ∀ z, (ρ z : ℂ) = conj (z : ℂ)) : ¬ IsGluedBy Ψ ρ := by
  intro hg
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) X
  let M := MappingTorusB ρ
  let q : D × ℝ → M := MappingTorusB.mk ρ
  have hq : MappingTorusB.IsPresentation ρ q := MappingTorusB.isPresentation_mk ρ
  obtain ⟨g, hgE, -⟩ := exists_isClosedEmbedding_of_isGluedBy hΨ hg hq
  -- the mapping torus is a manifold
  have hprod : IsTopologicalManifold 3 (D × ℝ) :=
    isTopologicalManifold_complexClosedBall.prod_one isTopologicalManifold_real
  have hM : IsTopologicalManifold 3 M := by
    refine ⟨hq.secondCountableTopology, hq.t2Space, fun m => ?_⟩
    obtain ⟨a, rfl⟩ := hq.surjective m
    obtain ⟨f, hf, hqf⟩ := hq.isLocalHomeomorph a
    have hfa : f.symm (q a) = a := by rw [hqf]; exact f.left_inv hf
    have hs : q a ∈ f.symm.source := by rw [hqf]; exact f.map_source hf
    rcases hprod.2.2 a with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, hΦ0⟩
    · exact Or.inl ⟨f.symm.trans Φ, hs, show f.symm (q a) ∈ Φ.source by rwa [hfa]⟩
    · exact Or.inr ⟨inferInstance, f.symm.trans Φ,
        ⟨hs, show f.symm (q a) ∈ Φ.source by rwa [hfa]⟩,
        by rw [OpenPartialHomeomorph.trans_apply, hfa]; exact hΦ0⟩
  -- its interior is oriented
  have hB : IsClosed (TopManifold.boundary 3 M) :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  let N : Set M := (manifoldBoundary 3 M)ᶜ
  have hN : IsOpen N := hB.isOpen_compl
  have hcharts : ∀ x : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)),
      x ∈ φ.source := fun x => by
    obtain ⟨e, he⟩ := not_not.1 (mt (hM.mem_boundary_iff _).2 x.2)
    have : Nonempty N := ⟨x⟩
    exact ⟨(hN.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, mem_univ x, he⟩
  have hinj : Function.Injective fun x : N => g x := hgE.injective.comp Subtype.val_injective
  have hc : Continuous fun x : N => g x := hgE.continuous.comp continuous_subtype_val
  obtain ⟨ν, -⟩ := ROrientation.exists_map_eq (fun x : N => g x)
    (.of_continuous_injective_isOpenMap hc hinj (isOpenMap_of_injective_of_euclidean_charts
      hcharts (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩) hc hinj)) μ
  -- its boundary is a Klein bottle
  let ι : Circle → D := fun u => ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : IsEmbedding ι :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  have hconj : ∀ u : Circle, ρ (ι u) = ι (Homeomorph.inv Circle u) := fun u =>
    Subtype.ext ((hρ (ι u)).trans (Circle.coe_inv_eq_conj u).symm)
  have hK : ∀ a : D × ℝ, q a ∈ TopManifold.boundary 3 M ↔ a.1 ∈ range ι := fun a => by
    rw [hq.apply_mem_boundary_iff 3,
        MappingTorusB.IsPresentation.mem_boundary_closedBall_prod_real_iff]
    exact ⟨fun h => ⟨⟨(a.1 : ℂ), mem_sphere_zero_iff_norm.2 h⟩, rfl⟩,
      fun ⟨u, hu⟩ => hu ▸ Circle.norm_coe u⟩
  refine not_isPresentation_inv_boundary hM ν (Y := TopManifold.boundary 3 M) hB
    ⟨q (ι 1, 0), (hK _).2 (mem_range_self 1)⟩ Subset.rfl ?_ _ (hq.restrict hι hconj hK)
  simp

/-- **A glued cylinder in an oriented three-manifold is a solid torus.** -/
theorem exists_solidTorus_of_glued_cylinder (μ : ROrientation ℤ 3 X) {Ψ : D × I → X}
    (hΨ : Continuous Ψ) {φ : D ≃ₜ D} (hg : IsGluedBy Ψ φ) :
    ∃ j : D × Circle → X, IsClosedEmbedding j ∧ range j = range Ψ ∧
      j '' {p | ‖(p.1 : ℂ)‖ = 1} = Ψ '' {a | ‖(a.1 : ℂ)‖ = 1} := by
  have hmem : ∀ z : D, conj (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, RCLike.norm_conj, ← mem_closedBall_zero_iff]
    exact z.2
  let κ : D ≃ₜ D :=
    { toFun := fun z => ⟨conj (z : ℂ), hmem z⟩
      invFun := fun z => ⟨conj (z : ℂ), hmem z⟩
      left_inv := fun z => Subtype.ext (Complex.conj_conj _)
      right_inv := fun z => Subtype.ext (Complex.conj_conj _)
      continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _ }
  rcases Homeomorph.isotopicB_refl_or_conj_closedBall φ κ fun _ => rfl with h | h
  · obtain ⟨χ, hχ, hχg, hr, hs⟩ := exists_isGluedBy_of_isotopicB hΨ hg (fun _ => rfl) h
    obtain ⟨j, hj, hval⟩ :=
      exists_isClosedEmbedding_of_isGluedBy hχ hχg (MappingTorusB.isPresentation_prod_circle D)
    have hlift : ∀ p : D × Circle, ∃ a : D × I, a.1 = p.1 ∧
        (a.1, Circle.exp (2 * Real.pi * (a.2 : ℝ))) = p := fun p => by
      obtain ⟨x, t, ht, hxt⟩ := (MappingTorusB.isPresentation_prod_circle D).exists_mem_Icc p
      exact ⟨(x, ⟨t, ht⟩), congrArg Prod.fst hxt, hxt⟩
    refine ⟨j, hj, hr ▸ ?_, hs ▸ ?_⟩
    · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) (range_subset_iff.2 fun a => ?_)
      · obtain ⟨a, -, rfl⟩ := hlift p
        exact ⟨a, (hval a).symm⟩
      · exact ⟨_, hval a⟩
    · ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨a, -, rfl⟩ := hlift p
        exact ⟨a, hp, (hval a).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ha, hval a⟩
  · obtain ⟨χ, hχ, hχg, -, -⟩ :=
      exists_isGluedBy_of_isotopicB hΨ hg (fun _ => Subtype.ext (Complex.conj_conj _)) h
    exact absurd hχg (not_isGluedBy_conj μ hχ fun _ => rfl)

end FloerLinks.Greene

end
