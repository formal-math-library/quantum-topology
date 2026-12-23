/-
The homology of the complement of a smooth string link.
-/
import Canon.AlgebraicTopology.SingularCohomology.HomComplex
import Canon.Lemmas.LinkHomotopy.Parallel.Meridians
import Canon.Lemmas.FundamentalGroup.StallingsTheorem
import Canon.Lemmas.SingularHomology.ConvexArc

/-!
# The homology of the complement of a string link

The complement of a smooth string link of `n` strings in the cylinder has first homology `ℤⁿ` and no
second homology.  So by Stallings' theorem the bottom meridians are free modulo every term of the
lower central series.

## Main results

* `LinkHomotopy.subsingleton_homology_two_complement`: the second homology vanishes.
* `LinkHomotopy.nonempty_abelianization_complement`: the abelianised group is `ℤⁿ`.
* `LinkHomotopy.bijective_quotient_complement`: the quotients by the terms are free nilpotent.
-/

universe v t

open CategoryTheory AlgebraicTopology Set Metric SingularHomology
open scoped unitInterval
open DiscStringLink (cylinder complement IsSmoothStringLink puncturedDisc IsArcSystem IsMeridianHom)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ}

/-- The interior of the cylinder. -/
theorem interior_cylinder : interior cylinder = ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [cylinder, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]

/-- In positive degrees the homology of the complement of a smooth string link is that of a family
of spheres, one for each string. -/
theorem nonempty_linearEquiv_homology_complement {R : Type v} [CommRing R] (M : ModuleCat.{t} R)
    [Nontrivial M] (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) {k : ℕ} (hk : k ≠ 0) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{t} R) k).obj M).obj
        (TopCat.of (complement L)) ≃ₗ[R]
      (Fin n → ((singularHomologyFunctor (ModuleCat.{t} R) (k + 1)).obj M).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))) := by
  have hin : ∀ j (s : I), s ≠ 0 → s ≠ 1 → L j s ∈ interior cylinder := fun j s h0 h1 =>
    interior_cylinder ▸ hL.2.2.2.1 j s
      ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
  let g : Fin n → C(I, cylinder) := fun j => ⟨fun s => ⟨L j s, strand_mem_cylinder hL hp j s⟩,
    ((hL.1 j).continuousOn.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _⟩
  have hinj : ∀ i j s s', g i s = g j s' → i = j ∧ s = s' := fun i j s s' e =>
    (hL.2.2.2.2 i j s s.2 s' s'.2 (congrArg Subtype.val e)).imp_right Subtype.ext
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_compl_arcs M convex_cylinder
    ⟨(0, 0), by simp [cylinder]⟩ (g := g) (d := 3) (by simp [Complex.finrank_real_complex])
    (fun j s s' h => (hinj j j s s' h).2)
    (fun j => by
      rw [interior_cylinder]
      exact fun h => lt_irrefl (0 : ℝ) (by
        have := h.2.1
        rwa [show (g j 0 : ℂ × ℝ) = (p j, 0) from (hL.2.2.1 j).1] at this))
    (fun j => by
      rw [interior_cylinder]
      exact fun h => lt_irrefl (1 : ℝ) (by
        have := h.2.2
        rwa [show (g j 1 : ℂ × ℝ) = (p j, 1) from (hL.2.2.1 j).2] at this))
    hin (fun i j hij => disjoint_left.2 fun x ⟨s, hs⟩ ⟨s', hs'⟩ =>
      hij (hinj i j s s' (hs.trans hs'.symm)).1) hk
  have hmem : ∀ x : cylinder, x ∈ (⋃ j, range (g j))ᶜ ↔ (x : ℂ × ℝ) ∈ complement L := fun x => by
    refine (not_congr ?_).trans (and_iff_right x.2).symm
    simp only [mem_iUnion]
    exact exists_congr fun j => ⟨fun ⟨s, hs⟩ => ⟨s, s.2, congrArg Subtype.val hs⟩,
      fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, Subtype.ext h⟩⟩
  let h : complement L ≃ₜ ↥(⋃ j, range (g j))ᶜ :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, (hmem _).2 x.2⟩
      invFun := fun x => ⟨x.1, (hmem _).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(singularHomologyIsoOfHomeomorph M k h).toLinearEquiv.trans e⟩

/-- The complement of a smooth string link has no second homology. -/
theorem subsingleton_homology_two_complement (hL : IsSmoothStringLink p L)
    (hp : ∀ i, ‖p i‖ < 1) : Subsingleton ((singularChainsOver ℤ (complement L)).homology 2) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_complement (ModuleCat.of ℤ (ULift.{0} ℤ)) hL hp
    two_ne_zero
  have := ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomologyFunctor_sphere
    (A := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 3) (d := 2) (by norm_num) (by norm_num))
  exact e.injective.subsingleton

/-- The complement of a smooth string link is path connected. -/
theorem pathConnectedSpace_complement (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1)
    (x : complement L) : PathConnectedSpace (complement L) :=
  isPathConnected_iff_pathConnectedSpace.1 ⟨x, x.2, fun _ hy =>
    (isLocallyJoined_complement hL hp).exists_path isCompact_cylinder convex_cylinder x.2 hy⟩

/-- The abelianised group of a smooth string link of `n` strings is free abelian of rank `n`. -/
theorem nonempty_abelianization_complement (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1)
    (x : complement L) :
    Nonempty (Additive (Abelianization (FundamentalGroup (complement L) x)) ≃+ (Fin n → ℤ)) := by
  have := pathConnectedSpace_complement hL hp x
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_complement (ModuleCat.of ℤ ℤ) hL hp one_ne_zero
  obtain ⟨i⟩ := nonempty_singularHomologyFunctor_sphere_iso (ModuleCat.of ℤ ℤ) two_ne_zero
  exact ⟨(Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) x).trans
    (e.trans (LinearEquiv.piCongrRight fun _ => i.toLinearEquiv)).toAddEquiv⟩

/-- A homomorphism from a free group of rank `n` onto the abelianisation of a group is bijective on
abelianisations when that of the group is free of rank `n`. -/
theorem bijective_abelianization_of_surjective {G : Type*} [Group G]
    (i : Additive (Abelianization G) ≃+ (Fin n → ℤ)) (f : FreeGroup (Fin n) →* G)
    (hf : Function.Surjective (Abelianization.map f)) :
    Function.Bijective (Abelianization.map f) := by
  refine ⟨?_, hf⟩
  let j : Additive (Abelianization (FreeGroup (Fin n))) ≃+ (Fin n → ℤ) :=
    (FreeAbelianGroup.equivFinsupp (Fin n)).trans (Finsupp.linearEquivFunOnFinite ℤ ℤ _).toAddEquiv
  let φ : (Fin n → ℤ) →+ (Fin n → ℤ) :=
    i.toAddMonoidHom.comp ((Abelianization.map f).toAdditive.comp j.symm.toAddMonoidHom)
  have hφ : Function.Surjective φ.toIntLinearMap :=
    i.surjective.comp (hf.comp j.symm.surjective)
  have h := OrzechProperty.injective_of_surjective_endomorphism _ hφ
  intro x y hxy
  have := @h (j (Additive.ofMul x)) (j (Additive.ofMul y)) (by
    show i _ = i _
    refine congrArg i ?_
    show Abelianization.map f (j.symm (j _)) = Abelianization.map f (j.symm (j _))
    rw [j.symm_apply_apply, j.symm_apply_apply]
    exact hxy)
  exact j.injective this

/-- **The bottom meridians of a smooth string link are free modulo the lower central series**: a
word in them lies in a term of the lower central series of the group of the link exactly when it
lies in that of the free group. -/
theorem comap_lowerCentralSeries_complement (hL : IsSmoothStringLink p L)
    {b : puncturedDisc p} {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    (ι : C(puncturedDisc p, complement L)) (hι : ∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0)) (q : ℕ) :
    ((⊤ : Subgroup (FundamentalGroup (complement L) (ι b))ᵐᵒᵖ).lowerCentralSeries q).comap
      (((FundamentalGroup.map ι b).op).comp e) =
        (⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries q := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  have := pathConnectedSpace_complement hL hp (ι b)
  let c := (MulEquiv.inv' (FundamentalGroup (complement L) (ι b))).symm
  have hc : ∀ m, ((⊤ : Subgroup (FundamentalGroup (complement L) (ι b))).lowerCentralSeries m).comap
      c.toMonoidHom = (⊤ : Subgroup _).lowerCentralSeries m := fun m => by
    rw [← Subgroup.map_top_of_surjective c.toMonoidHom c.surjective,
      ← Subgroup.map_lowerCentralSeries, Subgroup.comap_map_eq_self_of_injective c.injective]
  let f := c.toMonoidHom.comp (((FundamentalGroup.map ι b).op).comp e)
  obtain ⟨i⟩ := nonempty_abelianization_complement hL hp (ι b)
  have hab := bijective_abelianization_of_surjective i f fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w, hw⟩ := exists_inv_mul_mem_lowerCentralSeries_complement hL ha he ι hι 1 (c.symm g)
    rw [← hc, Subgroup.top_lowerCentralSeries_one] at hw
    refine ⟨Abelianization.of w, QuotientGroup.eq.2 ?_⟩
    have := Subgroup.mem_comap.1 hw
    rwa [map_mul, map_inv, show c.toMonoidHom (c.symm g) = g from c.apply_symm_apply g] at this
  have := FundamentalGroup.comap_lowerCentralSeries_of_homology_two (ι b) f hab
    (subsingleton_homology_two_complement hL hp) q
  rw [← this, ← hc, Subgroup.comap_comap]

/-- **The group of a string link modulo a term of its lower central series is the free nilpotent
group on the bottom meridians.** -/
theorem bijective_quotient_complement (hL : IsSmoothStringLink p L)
    {b : puncturedDisc p} {a : Fin n → C(I, ℂ)} (ha : IsArcSystem p b a)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ} (he : IsMeridianHom a e)
    (ι : C(puncturedDisc p, complement L)) (hι : ∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0)) (q : ℕ) :
    Function.Bijective (QuotientGroup.map ((⊤ : Subgroup (FreeGroup (Fin n))).lowerCentralSeries q)
      ((⊤ : Subgroup (FundamentalGroup (complement L) (ι b))ᵐᵒᵖ).lowerCentralSeries q)
      (((FundamentalGroup.map ι b).op).comp e)
      (comap_lowerCentralSeries_complement hL ha he ι hι q).ge) := by
  refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    refine (QuotientGroup.eq_one_iff w).2 ?_
    rw [← comap_lowerCentralSeries_complement hL ha he ι hι q]
    exact (QuotientGroup.eq_one_iff (((FundamentalGroup.map ι b).op).comp e w)).1 hx
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w, hw⟩ := exists_inv_mul_mem_lowerCentralSeries_complement hL ha he ι hι q g
    exact ⟨w, QuotientGroup.eq.2 hw⟩

end LinkHomotopy

end
