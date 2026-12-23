/-
The homology of two 4-manifolds glued along solid tori in their boundaries.
-/
import Canon.Lemmas.SingularHomology.TorusTwoCyclic
import Canon.Lemmas.SingularHomology.TwoPieces
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The homology of a splice

Two compact 4-manifolds are glued along solid tori in their boundaries, which are bijective on
first homology into the boundaries, as these are into the manifolds.  The glued space is
connected, the boundary of the splice is bijective on first homology into it, and its second
homology is the sum of those of the two pieces.

Route: the collars thicken the solid tori and annuli thicken their tori, and Mayer–Vietoris
applies to the two collared pieces.

## Main results

* `TopManifold.homology_of_splice`.
-/

open CategoryTheory AlgebraicTopology Function Set Metric Topology
open scoped unitInterval

noncomputable section

namespace TopManifold

open SingularHomology

/-- The inclusion of a circle in its product with a convex set of the plane is bijective on
homology. -/
theorem bijective_homology_circle_prod {D : Set ℂ} (hD : Convex ℝ D) (d : D) (n : ℕ) :
    Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0}
        ℤ))).map (TopCat.ofHom (⟨fun u => (u, d), by fun_prop⟩ : C(Circle, Circle × D))))) := by
  let e : ContinuousMap.HomotopyEquiv Circle (Circle × D) :=
    { toFun := ⟨fun u => (u, d), by fun_prop⟩
      invFun := ⟨Prod.fst, continuous_fst⟩
      left_inv := ContinuousMap.Homotopic.refl _
      right_inv := ⟨{
        toFun := fun p => (p.2.1, ⟨(1 - (p.1 : ℝ)) • (d : ℂ) + (p.1 : ℝ) • (p.2.2 : ℂ),
          hD d.2 p.2.2.2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel _ _)⟩)
        continuous_toFun := by fun_prop
        map_zero_left := fun x => Prod.ext rfl (Subtype.ext (by simp))
        map_one_left := fun x => Prod.ext rfl (Subtype.ext (by simp)) }⟩ }
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) n e).bijective

/-- A torus in the plane direction, bijective on homology from the circle through `1`. -/
theorem bijective_homology_circle_prod_one (n : ℕ) :
    Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0}
        ℤ))).map (TopCat.ofHom (⟨fun u => (u, 1), by fun_prop⟩ : C(Circle, Circle × ℂ))))) := by
  let h : Circle × (univ : Set ℂ) ≃ₜ Circle × ℂ :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.Set.univ ℂ)
  rw [show TopCat.ofHom (⟨fun u => (u, 1), by fun_prop⟩ : C(Circle, Circle × ℂ)) =
    TopCat.ofHom (⟨fun u => (u, ⟨1, mem_univ _⟩), by fun_prop⟩ : C(Circle, Circle × (univ : Set ℂ)))
      ≫ TopCat.ofHom (h : C(Circle × (univ : Set ℂ), Circle × ℂ)) from rfl, Functor.map_comp,
    ConcreteCategory.coe_comp]
  exact (singularHomologyLinearEquivOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) n
    h.toHomotopyEquiv).bijective.comp (bijective_homology_circle_prod convex_univ ⟨1, mem_univ _⟩ n)

/-- The solid torus in a boundary has an open neighbourhood in the manifold which deforms into
it. -/
theorem exists_seamNhd {M W : Type} [TopologicalSpace M] [TopologicalSpace W] [CompactSpace W]
    (hW : IsTopologicalManifold 4 W) {i : C(M, W)} (hi : IsEmbedding i)
    (hb : range i = boundary 4 W) {z : C(Circle × ℂ, M)} (hz : IsOpenEmbedding z) :
    ∃ Q : Set W, IsOpen Q ∧ i '' (z '' {u | ‖u.2‖ ≤ 1}) ⊆ Q ∧
      Q.DeformsInto (i '' (z '' {u | ‖u.2‖ ≤ 1})) := by
  obtain ⟨κ, hκ, hκ0, -, hκo⟩ := exists_boundaryCollar hW
  let ei : M ≃ₜ boundary 4 W := hi.toHomeomorph.trans (Homeomorph.setCongr hb)
  have hei : IsOpenEmbedding (ei ∘ z) := ei.isOpenEmbedding.comp hz
  let φ : (Circle × ℂ) × I → W := κ ∘ Prod.map (ei ∘ z) id
  have hφ : IsEmbedding φ := hκ.isEmbedding.comp (hei.isEmbedding.prodMap IsEmbedding.id)
  have hS : φ '' (((univ : Set Circle) ×ˢ {v : ℂ | ‖v‖ ≤ 1}) ×ˢ ({0} : Set I)) =
      i '' (z '' {u | ‖u.2‖ ≤ 1}) := by
    rw [image_image]
    ext x
    constructor
    · rintro ⟨⟨u, t⟩, ⟨⟨-, hu⟩, ht⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨u, hu, (hκ0 (ei (z u))).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u, 0), ⟨⟨mem_univ _, hu⟩, rfl⟩, hκ0 (ei (z u))⟩
  let V : Set ((Circle × ℂ) × I) :=
    ((univ : Set Circle) ×ˢ {v : ℂ | ‖v‖ < 2}) ×ˢ {t : I | (t : ℝ) < 1}
  have hd : (φ '' V).DeformsInto (i '' (z '' {u | ‖u.2‖ ≤ 1})) :=
    hS ▸ (((deformsInto_of_subset (subset_refl _)).prod deformsInto_ball_two).prod
      deformsInto_Iio_zero).image hφ
  refine ⟨φ '' V, ?_, hS ▸ image_mono (prod_mono (prod_mono_right fun v (hv : ‖v‖ ≤ 1) => ?_)
    (fun t ht => ?_)), hd⟩
  · have hV : IsOpen V := (isOpen_univ.prod (isOpen_lt continuous_norm continuous_const)).prod
      (isOpen_lt continuous_subtype_val continuous_const)
    rw [image_comp]
    have hV' : IsOpen (Prod.map (ei ∘ z) id '' V) :=
      (hei.prodMap IsOpenEmbedding.id).isOpenMap _ hV
    obtain ⟨U, hU, hUe⟩ := hκ.isInducing.isOpen_iff.1 hV'
    have : κ '' (Prod.map (ei ∘ z) id '' V) = U ∩ κ '' {p | (p.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(hUe.symm ▸ hp : p ∈ κ ⁻¹' U),
          mem_image_of_mem κ (by obtain ⟨q, hq, rfl⟩ := hp; exact hq.2)⟩
      · rintro ⟨hx, p, -, rfl⟩
        exact mem_image_of_mem κ (hUe ▸ hx)
    exact this ▸ hU.inter hκo
  · exact lt_of_le_of_lt hv one_lt_two
  · rw [mem_singleton_iff.1 ht]
    show ((0 : I) : ℝ) < 1
    simp

/-- The torus in the boundary of a solid torus has an open neighbourhood in the outside which
deforms into it. -/
theorem exists_annulusNhd {M : Type} [TopologicalSpace M] {z : C(Circle × ℂ, M)}
    (hz : IsOpenEmbedding z) : ∃ Q : Set ↥(z '' {u | ‖u.2‖ < 1})ᶜ, IsOpen Q ∧
      Subtype.val ⁻¹' (z '' {u | ‖u.2‖ = 1}) ⊆ Q ∧
      Q.DeformsInto (Subtype.val ⁻¹' (z '' {u | ‖u.2‖ = 1})) := by
  set P := (z '' {u | ‖u.2‖ < 1})ᶜ
  let A : Set M := z '' ((univ : Set Circle) ×ˢ {v : ℂ | 1 ≤ ‖v‖ ∧ ‖v‖ < 2})
  have hsub : A ⊆ P := by
    rintro _ ⟨u, ⟨-, hu, -⟩, rfl⟩ ⟨u', hu', e⟩
    exact (not_lt.2 hu) (hz.injective e ▸ hu')
  have hd : A.DeformsInto (z '' ((univ : Set Circle) ×ˢ {v : ℂ | ‖v‖ = 1})) :=
    ((deformsInto_of_subset (subset_refl _)).prod deformsInto_outer).image hz.isEmbedding
  have hT : z '' ((univ : Set Circle) ×ˢ {v : ℂ | ‖v‖ = 1}) = z '' {u | ‖u.2‖ = 1} := by
    congr 1
    ext u
    simp
  obtain ⟨H, h0, hQ, hfix, h1⟩ := hT ▸ hd
  have hA : (Subtype.val ⁻¹' A : Set P) = Subtype.val ⁻¹' (z '' {u | ‖u.2‖ < 2}) := by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨u, ⟨-, -, hu⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨mem_univ _, not_lt.1 fun h => hx (mem_image_of_mem z h), hu⟩, rfl⟩
  refine ⟨Subtype.val ⁻¹' A, hA ▸ (hz.isOpenMap _ (isOpen_lt continuous_snd.norm
    continuous_const)).preimage continuous_subtype_val, fun x ⟨u, hu, e⟩ => ⟨u, ⟨mem_univ _,
      le_of_eq hu.symm, hu.trans_lt one_lt_two⟩, e⟩, ?_⟩
  refine ⟨⟨fun p => ⟨H (p.1, ⟨p.2.1.1, p.2.2⟩), hsub (hQ _)⟩, by fun_prop⟩,
    fun x => Subtype.ext (h0 _), fun p => hQ _, fun t x hx => Subtype.ext (hfix t _ hx),
    fun x => h1 _⟩

/-- **The homology of a splice.** -/
theorem homology_of_splice {M₁ M₂ M W₁ W₂ W : Type} [TopologicalSpace M₁]
    [TopologicalSpace M₂] [TopologicalSpace M] [TopologicalSpace W₁] [TopologicalSpace W₂]
    [TopologicalSpace W] [CompactSpace W₁] [CompactSpace W₂] [ConnectedSpace W₁]
    [ConnectedSpace W₂]
    (hW₁ : IsTopologicalManifold 4 W₁) (hW₂ : IsTopologicalManifold 4 W₂)
    {i₁ : C(M₁, W₁)} {i₂ : C(M₂, W₂)} (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hb₁ : range i₁ = boundary 4 W₁) (hb₂ : range i₂ = boundary 4 W₂)
    (hiH₁ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map
        (TopCat.ofHom i₁)))) (hiH₂ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i₂))))
    {z₁ : C(Circle × ℂ, M₁)} {z₂ : C(Circle × ℂ, M₂)} (hz₁ : IsOpenEmbedding z₁)
    (hz₂ : IsOpenEmbedding z₂) (hH₁ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ)
        1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom z₁)))) (hH₂ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂))))
    {a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)} {a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)}
    (ha₁ : IsClosedEmbedding a₁) (ha₂ : IsClosedEmbedding a₂)
    {c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ)} {c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ)}
    (hc₁ : ∀ u, (c₁ u : M₁) = z₁ (u, 1)) (hc₂ : ∀ u, (c₂ u : M₂) = z₂ (u, 1))
    (hC₁ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map
        (TopCat.ofHom c₁)))) (hC₂ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂))))
    (hcov : range a₁ ∪ range a₂ = univ)
    (hmeet : ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1)
    {e₁ : C(W₁, W)} {e₂ : C(W₂, W)} (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
    (hecov : range e₁ ∪ range e₂ = univ)
    (hemeet : ∀ x y, e₁ x = e₂ y ↔
      ∃ u : Circle × ℂ, ‖u.2‖ ≤ 1 ∧ i₁ (z₁ u) = x ∧ i₂ (z₂ u) = y)
    {i : C(M, W)} (hia₁ : ∀ x, i (a₁ x) = e₁ (i₁ x.1)) :
    ConnectedSpace W ∧ Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of
        ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom i))) ∧ Surjective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₁))) ∧
      Bijective fun p : _ × _ => ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of
          ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom e₁))).hom p.1 + ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom e₂))).hom p.2 := by
  set M₀ := ModuleCat.of ℤ (ULift.{0} ℤ) with hM₀
  have hball : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have : PathConnectedSpace ↥(closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    (hball.isPathConnected ⟨0, by simp⟩)
  -- the seams
  let κ : C(Circle × ↥(closedBall (0 : ℂ) 1), Circle × ℂ) := ⟨fun p => (p.1, p.2.1), by fun_prop⟩
  have hκ : IsEmbedding κ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hκr : range κ = {u | ‖u.2‖ ≤ 1} := by
    ext u
    exact ⟨fun ⟨p, hp⟩ => hp ▸ mem_closedBall_zero_iff.1 p.2.2,
      fun hu => ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl⟩⟩
  let s₁ := i₁.comp (z₁.comp κ)
  let s₂ := i₂.comp (z₂.comp κ)
  have hr₁ : range s₁ = i₁ '' (z₁ '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← hκr, ← range_comp, ← range_comp]
    rfl
  have hr₂ : range s₂ = i₂ '' (z₂ '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← hκr, ← range_comp, ← range_comp]
    rfl
  obtain ⟨Q₁, hQ₁, hsQ₁, hd₁⟩ := exists_seamNhd hW₁ hi₁ hb₁ hz₁
  obtain ⟨Q₂, hQ₂, hsQ₂, hd₂⟩ := exists_seamNhd hW₂ hi₂ hb₂ hz₂
  obtain ⟨-, hWone, hWtwo⟩ := homology_of_pieces M₀ he₁ he₂ hecov (s₁ := s₁) (s₂ := s₂)
    (hi₁.comp (hz₁.isEmbedding.comp hκ))
    (fun p => (hemeet _ _).2 ⟨κ p, hκr.subset (mem_range_self p), rfl, rfl⟩)
    (fun x y h => by
      obtain ⟨u, hu, rfl, rfl⟩ := (hemeet x y).1 h
      obtain ⟨p, rfl⟩ := hκr.symm.subset hu
      exact ⟨p, rfl, rfl⟩)
    hQ₁ hQ₂ (hr₁ ▸ hsQ₁) (hr₂ ▸ hsQ₂) (hr₁ ▸ hd₁) (hr₂ ▸ hd₂)
  let one : ↥(closedBall (0 : ℂ) 1) := ⟨1, by simp⟩
  let o : C(Circle, Circle × ↥(closedBall (0 : ℂ) 1)) := ⟨fun u => (u, one), by fun_prop⟩
  let o' : C(Circle, Circle × ℂ) := ⟨fun u => (u, 1), by fun_prop⟩
  have hseamH : ∀ {N V : Type} [TopologicalSpace N] [TopologicalSpace V] (j : C(N, V))
      (z : C(Circle × ℂ, N)), Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom j))) → Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z))) →
      Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0}
          ℤ))).map
          (TopCat.ofHom (j.comp (z.comp κ))))) ∧ Bijective ((((singularHomologyFunctor
          (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom (j.comp (z.comp o'))))) := by
    intro N V _ _ j z hj hz
    have hz' : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
        (ULift.{0} ℤ))).map (TopCat.ofHom (j.comp (z.comp o'))))) := by
      rw [show TopCat.ofHom (j.comp (z.comp o')) =
        TopCat.ofHom o' ≫ TopCat.ofHom z ≫ TopCat.ofHom j from rfl, Functor.map_comp,
        Functor.map_comp, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
      exact (hj.comp hz).comp (bijective_homology_circle_prod_one 1)
    refine ⟨?_, hz'⟩
    rw [show TopCat.ofHom (j.comp (z.comp o')) =
      TopCat.ofHom o ≫ TopCat.ofHom (j.comp (z.comp κ)) from rfl, Functor.map_comp,
      ConcreteCategory.coe_comp, Bijective.of_comp_iff _
        (bijective_homology_circle_prod hball one 1)] at hz'
    exact hz'
  have hE₁ : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
      (ULift.{0} ℤ))).map (TopCat.ofHom e₁))) := hWone (hseamH i₂ z₂ hiH₂ hH₂).1
  have hP₂ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M₀).obj
      (TopCat.of (Circle × ↥(closedBall (0 : ℂ) 1)))) := by
    have := subsingleton_singularHomology_circle (n := 2) le_rfl
    exact (bijective_homology_circle_prod hball one 2).2.subsingleton
  have hE₂ := hWtwo (hseamH i₁ z₁ hiH₁ hH₁).1.1 hP₂
  -- connectedness
  have hconn : ConnectedSpace W := by
    rw [connectedSpace_iff_univ, ← hecov]
    exact (isConnected_range e₁.continuous).union
      ⟨e₁ (i₁ (z₁ (1, 0))), mem_range_self _, _, ((hemeet _ _).2 ⟨(1, 0), by simp, rfl, rfl⟩).symm⟩
      (isConnected_range e₂.continuous)
  -- the boundary
  let τ : C(Circle × Circle, Circle × ℂ) := ⟨fun p => (p.1, p.2), by fun_prop⟩
  have hτ : IsEmbedding τ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have hτr : range τ = {u | ‖u.2‖ = 1} := by
    ext u
    exact ⟨fun ⟨p, hp⟩ => hp ▸ Circle.norm_coe p.2,
      fun hu => ⟨(u.1, ⟨u.2, mem_sphere_zero_iff_norm.2 hu⟩), rfl⟩⟩
  have hout : ∀ {N : Type} [TopologicalSpace N] {z : C(Circle × ℂ, N)} (_ : IsOpenEmbedding z)
      (p : Circle × Circle), z (τ p) ∈ (z '' {u | ‖u.2‖ < 1})ᶜ := by
    intro N _ z hz p ⟨u, hu, e⟩
    obtain rfl := hz.injective e
    exact ne_of_lt (show ‖(p.2 : ℂ)‖ < 1 from hu) (Circle.norm_coe p.2)
  let t₁ : C(Circle × Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ) :=
    ⟨fun p => ⟨z₁ (τ p), hout hz₁ p⟩, (z₁.comp τ).continuous.subtype_mk _⟩
  let t₂ : C(Circle × Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ) :=
    ⟨fun p => ⟨z₂ (τ p), hout hz₂ p⟩, (z₂.comp τ).continuous.subtype_mk _⟩
  have hq₁ : range t₁ = Subtype.val ⁻¹' (z₁ '' {u | ‖u.2‖ = 1}) := by
    ext x
    rw [mem_preimage, ← hτr, ← range_comp]
    exact exists_congr fun p => Subtype.ext_iff
  have hq₂ : range t₂ = Subtype.val ⁻¹' (z₂ '' {u | ‖u.2‖ = 1}) := by
    ext x
    rw [mem_preimage, ← hτr, ← range_comp]
    exact exists_congr fun p => Subtype.ext_iff
  obtain ⟨R₁, hR₁, htR₁, hf₁⟩ := exists_annulusNhd hz₁
  obtain ⟨R₂, hR₂, htR₂, hf₂⟩ := exists_annulusNhd hz₂
  obtain ⟨hgen, -, -⟩ := homology_of_pieces M₀ ha₁ ha₂ hcov (s₁ := t₁) (s₂ := t₂)
    ((hz₁.isEmbedding.comp hτ).codRestrict _ (hout hz₁))
    (fun p => (hmeet _ _).2 ⟨τ p, Circle.norm_coe p.2, rfl, rfl⟩)
    (fun x y h => by
      obtain ⟨u, hu, hx, hy⟩ := (hmeet x y).1 h
      obtain ⟨p, rfl⟩ := hτr.symm.subset hu
      exact ⟨p, Subtype.ext hx, Subtype.ext hy⟩)
    hR₁ hR₂ (hq₁ ▸ htR₁) (hq₂ ▸ htR₂) (hq₁ ▸ hf₁) (hq₂ ▸ hf₂)
  have hcc : a₂.comp c₂ = a₁.comp c₁ := ContinuousMap.ext fun u =>
    ((hmeet _ _).2 ⟨(u, 1), norm_one, (hc₁ u).symm, (hc₂ u).symm⟩).symm
  have hsurj : Surjective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
      (ULift.{0} ℤ))).map (TopCat.ofHom (a₁.comp c₁)))) := fun y => by
    obtain ⟨u, v, rfl⟩ := hgen y
    obtain ⟨p, rfl⟩ := hC₁.2 u
    obtain ⟨q, rfl⟩ := hC₂.2 v
    refine ⟨p + q, ?_⟩
    rw [map_add, ← homology_map_comp_apply, ← homology_map_comp_apply, hcc]
  have hbij : Bijective ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ
      (ULift.{0} ℤ))).map
      (TopCat.ofHom i)) ∘
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (a₁.comp c₁)))) := by
    have e : TopCat.ofHom (a₁.comp c₁) ≫ TopCat.ofHom i =
        TopCat.ofHom (i₁.comp (z₁.comp o')) ≫ TopCat.ofHom e₁ := by
      ext u
      exact (hia₁ (c₁ u)).trans (congrArg (fun x => e₁ (i₁ x)) (hc₁ u))
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp, e, Functor.map_comp,
      ConcreteCategory.coe_comp]
    exact hE₁.comp (hseamH i₁ z₁ hiH₁ hH₁).2
  refine ⟨hconn, ⟨fun x y h => ?_, Surjective.of_comp hbij.2⟩, hE₁.2, hE₂⟩
  obtain ⟨p, rfl⟩ := hsurj x
  obtain ⟨q, rfl⟩ := hsurj y
  exact congrArg _ (hbij.1 h)

end TopManifold

end
