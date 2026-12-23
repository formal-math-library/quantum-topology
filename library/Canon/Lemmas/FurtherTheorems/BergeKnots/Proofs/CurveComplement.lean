/-
A surface off a curve carries the group onto which the surface maps.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SurfaceClass
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SurfaceBand
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideTransport
import Canon.Lemmas.FurtherTheorems.BergeKnots.BoundaryPair
import Canon.Lemmas.FurtherTheorems.BergeKnots.PrimitiveCoset
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.PlanarSubset.Basic

/-!
# A surface off a curve with primitive image

Let a closed oriented surface map onto the fundamental group of a space, and let a two-sided curve
that does not separate the surface go to a primitive element of a free group.  Then the surface
off the curve still maps onto the group: the two sides of the curve are conjugate in the group, and
no homomorphism to the integers tells them apart on the surface off the curve.

## Main results

* `FurtherTheorems.BergeKnots.exists_loopDegree_eq`: homomorphisms to the integers on a surface.
* `FurtherTheorems.BergeKnots.exists_surjective_map_compl_core`: the surface off the curve.
-/

open Set Function Topology Bruschlinsky Surface VanKampen FundamentalGroup

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- On a compact orientable surface every homomorphism of the fundamental group to the integers
counts the turns of a map to the circle. -/
theorem exists_loopDegree_eq {Q : Type*} [TopologicalSpace Q] {g n : ℕ} (hQ : IsOfType Q g n 0)
    (x : Q) (F : FundamentalGroup Q x →* Multiplicative ℤ) :
    ∃ u : C(Q, Circle), loopDegree x u = F := by
  have := hQ.pathConnectedSpace
  have := hQ.locallyPathConnectedSpace
  obtain ⟨hfin, hpos, hzero⟩ := hQ.finrank_H1
  obtain ⟨r, ⟨e⟩, hr, hr0⟩ := hQ.exists_addEquiv_abelianization x
  obtain ⟨b, hb⟩ := exists_loopPairing_eq_of_rank x e (by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [hr0 h, hzero h]
    · have := hpos h
      have := hr h
      omega) (MonoidHom.toAdditiveLeft (Abelianization.lift F))
  obtain ⟨u, rfl⟩ := cls_surjective b
  refine ⟨u, MonoidHom.ext fun γ => Multiplicative.toAdd.injective ?_⟩
  have h := DFunLike.congr_fun hb (Additive.ofMul (Abelianization.of γ))
  rw [loopPairing_cls] at h
  exact h

/-- The complement of an open collar of a curve that does not separate a closed surface is a
surface whose boundary is the two sides of the collar. -/
theorem exists_isOfType_compl_collar {g : ℕ} {Φ : Circle × ℝ → standard g}
    (hΦ : IsOpenEmbedding Φ) (hc : IsPathConnected (Φ '' {z | z.2 = 0})ᶜ) :
    ∃ g' n, IsOfType ↥(Φ '' {z | |z.2| < 1})ᶜ g' n 0 ∧
      ∀ y : ↥(Φ '' {z | |z.2| < 1})ᶜ, ¬ IsPlanarAt y ↔
        ∃ z, Φ (z, 1) = y ∨ Φ (z, -1) = y := by
  have hcore : Φ '' {z | z.2 = 0} = range fun u => Φ (u, 0) := by
    ext x
    simp
  have hband : {z : Circle × ℝ | |z.2| < 1} = univ ×ˢ Ioo (-1 : ℝ) 1 := by
    ext z
    simp [abs_lt]
  obtain ⟨k, -, hk⟩ := FloerTheory.BorderedUniqueness.isOfType_compl_band_standard hΦ
    (hcore ▸ hc.isConnected)
  have hopen : IsOpen (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (Circle × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hcl : closure (Φ '' (univ ×ˢ Ioo (-1 : ℝ) 1)) = Φ '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
    have h : closure (univ ×ˢ Ioo (-1 : ℝ) 1 : Set (Circle × ℝ)) = univ ×ˢ Icc (-1 : ℝ) 1 := by
      rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    rw [← h]
    refine (closure_minimal (image_mono subset_closure) ?_).antisymm
      (image_closure_subset_closure_image hΦ.continuous)
    rw [h]
    exact ((isCompact_univ.prod isCompact_Icc).image hΦ.continuous).isClosed
  rw [hband]
  refine ⟨k, 2, hk, fun y => ?_⟩
  have hy : ¬ IsPlanarAt y ↔ (y : standard g) ∈ frontier (Φ '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ := by
    rw [← image_not_isPlanarAt_eq_frontier (hΦ.isOpenMap _ hopen).isClosed_compl fun x _ =>
      StandardModel.exists_chart g x]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, e⟩ => Subtype.val_injective e ▸ h⟩
  rw [hy, frontier_compl, (hΦ.isOpenMap _ hopen).frontier_eq, hcl, ← image_sdiff hΦ.injective]
  constructor
  · rintro ⟨⟨z, s⟩, ⟨⟨-, h⟩, h'⟩, hz⟩
    rcases h.2.eq_or_lt with rfl | h1
    · exact ⟨z, Or.inl hz⟩
    · rcases h.1.eq_or_lt with rfl | h2
      · exact ⟨z, Or.inr hz⟩
      · exact absurd ⟨mem_univ _, h2, h1⟩ h'
  · rintro ⟨z, h | h⟩
    · exact ⟨_, by simp, h⟩
    · exact ⟨_, by simp, h⟩

/-- **The surface off a curve with primitive image.** A closed surface maps onto the fundamental
group of a space, and a collared curve which does not separate the surface goes to a primitive
element.  Then the surface off the curve maps onto the fundamental group. -/
theorem exists_surjective_map_compl_core {g : ℕ} {Φ : Circle × ℝ → standard g}
    (hΦ : IsOpenEmbedding Φ) (hc : IsPathConnected (Φ '' {z | z.2 = 0})ᶜ) {X : Type*}
    [TopologicalSpace X] (ι : C(standard g, X)) (hι : ∀ x, Surjective (FundamentalGroup.map ι x))
    {k : C(Circle, standard g)} (hk : ∀ z, k z = Φ (z, 0))
    (hprim : ∀ (x : X) (a : FundamentalGroup X x), RepresentsLoop a (ι.comp k) →
      IsFreeGroup.IsPrimitiveElement a) :
    ∃ x : ↥(Φ '' {z | z.2 = 0})ᶜ, Surjective (FundamentalGroup.map
      (ι.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Φ '' {z | z.2 = 0})ᶜ, X)) x) := by
  set U := (Φ '' {z | z.2 = 0})ᶜ with hU
  set Q := (Φ '' {z | |z.2| < 1})ᶜ
  have hUo : IsOpen U := by
    have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
    have h : {z : Circle × ℝ | z.2 = 0} = univ ×ˢ {0} := by ext; simp
    rw [hU, h]
    exact ((isCompact_univ.prod isCompact_singleton).image hΦ.continuous).isClosed.isOpen_compl
  obtain ⟨g', n, hQ, hpl⟩ := exists_isOfType_compl_collar hΦ hc
  have := hQ.pathConnectedSpace
  -- the two sides of the curve
  have hside : ∀ r : ℝ, |r| = 1 → ∀ z, Φ (z, r) ∈ Q := fun r hr z ⟨p, hp, h⟩ => by
    rw [mem_ofPred_eq, hΦ.injective h, hr] at hp
    exact lt_irrefl _ hp
  have hQU : Q ⊆ U := compl_subset_compl.2 (image_mono fun p (hp : p.2 = 0) => by
    rw [mem_ofPred_eq, hp, abs_zero]
    exact one_pos)
  let a : ∀ r : ℝ, |r| = 1 → C(Circle, Q) := fun r hr =>
    ⟨fun z => ⟨Φ (z, r), hside r hr z⟩, by have := hΦ.continuous; fun_prop⟩
  let j : C(Q, U) := ⟨Set.inclusion hQU, continuous_inclusion hQU⟩
  have hm : |(-1 : ℝ)| = 1 := by simp
  let ap := a 1 abs_one
  let am := a (-1) hm
  let δ : Path (ap 1) (am 1) := PathConnectedSpace.somePath _ _
  let e : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
  have hrep : ∀ r hr (γ : Path (ap 1) (a r hr 1)),
      RepresentsLoop (pushHom (a r hr) γ e) (a r hr) := fun r hr γ =>
    (representsLoop_mulEquivOfPath_iff γ.symm).2
      ((representsLoop_circleClass (ContinuousMap.id Circle)).map (a r hr))
  have hj : ∀ r hr (γ : Path (ap 1) (a r hr 1)), FundamentalGroup.map j (ap 1)
      (pushHom (a r hr) γ e) = pushHom (j.comp (a r hr)) (γ.map j.continuous) e := fun r hr γ =>
    (map_fundamentalGroupMulEquivOfPath j γ.symm _).trans
      (congrArg _ (map_comp_apply j (a r hr) 1 e).symm)
  -- the group of the surface is generated by the surface off the curve and a crossing
  set y : standard g := (j (ap 1)).1
  let M : FundamentalGroup (standard g) y →* FundamentalGroup X (ι y) := FundamentalGroup.map ι y
  let v : FundamentalGroup U (j (ap 1)) →* FundamentalGroup (standard g) y :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (j (ap 1))
  let Ψ : FundamentalGroup U (j (ap 1)) →* FundamentalGroup X (ι y) :=
    FundamentalGroup.map (ι.comp ⟨Subtype.val, continuous_subtype_val⟩) (j (ap 1))
  have hΨ : ∀ b, Ψ b = M (v b) := fun b =>
    map_comp_apply ι (⟨Subtype.val, continuous_subtype_val⟩ : C(U, standard g)) (j (ap 1)) b
  obtain ⟨t, ht, hgen⟩ : ∃ t : FundamentalGroup (standard g) y,
      t * v (FundamentalGroup.map j (ap 1) (pushHom (a 1 abs_one) (Path.refl (ap 1)) e)) * t⁻¹ =
        v (FundamentalGroup.map j (ap 1) (pushHom am δ e)) ∧
      ∀ S : Subgroup (FundamentalGroup (standard g) y), v.range ≤ S → t ∈ S → S = ⊤ := by
    refine ⟨fromPath (Path.Homotopic.Quotient.mk
      (crossLoop hΦ.continuous (j.comp ap) (j.comp am) (fun _ => rfl) (fun _ => rfl) (Path.refl _)
      (δ.map j.continuous))), ?_, fun S hS ht => ?_⟩
    · rw [hj 1 abs_one, hj (-1) hm]
      exact crossLoop_mul_map_pushHom hΦ hc (by rw [hU, compl_compl]) (j.comp ap) (j.comp am)
        (fun _ => rfl) (fun _ => rfl) (Path.refl (j (ap 1))) (δ.map j.continuous) e
    · exact Manifold3.eq_top_of_forall_monoidHom S fun K _ f f' hf =>
        monoidHom_ext_of_collar hΦ hUo hc (by rw [hU, compl_compl]) (j.comp ap) (j.comp am)
          (fun _ => rfl) (fun _ => rfl) (Path.refl (j (ap 1))) (δ.map j.continuous)
          (MonoidHom.ext fun b => hf _ (hS ⟨b, rfl⟩)) (hf _ ht)
  refine ⟨j (ap 1), MonoidHom.range_eq_top.1 (show Ψ.range = ⊤ from ?_)⟩
  have hT : M t ∈ Ψ.range := by
    have hκ : M t * Ψ (FundamentalGroup.map j (ap 1)
        (pushHom (a 1 abs_one) (Path.refl (ap 1)) e)) * (M t)⁻¹ =
          Ψ (FundamentalGroup.map j (ap 1) (pushHom am δ e)) := by
      rw [hΨ, hΨ, ← map_inv, ← map_mul, ← map_mul, ht]
    refine inv_mem_iff.1 (mem_of_conj_mem ?_ ⟨_, rfl⟩
      (by rw [inv_inv, hκ]; exact ⟨_, rfl⟩) fun f hf => ?_)
    · refine hprim _ _ ((((hrep 1 abs_one (Path.refl _)).map j).map
        (ι.comp ⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).of_homotopic
          ⟨⟨⟨fun q => ι (Φ (q.2, 1 - (q.1 : ℝ))), ?_⟩, fun z => ?_, fun z => ?_⟩⟩)
      · exact ι.continuous.comp (hΦ.continuous.comp (by fun_prop))
      · simp [a, j]
      · simp [hk]
    · obtain ⟨u, hu⟩ := exists_loopDegree_eq hQ (ap 1)
        ((f.comp Ψ.rangeRestrict).comp (FundamentalGroup.map j (ap 1)))
      have hdeg : ∀ r hr (γ : Path (ap 1) (a r hr 1)),
          f (Ψ.rangeRestrict (FundamentalGroup.map j (ap 1) (pushHom (a r hr) γ e))) =
            Multiplicative.ofAdd (Circle.degree (u.comp (a r hr))) :=
        fun r hr γ => (DFunLike.congr_fun hu _).symm.trans
          ((Circle.representsLoop_iff _ _).1 ((hrep r hr γ).map u))
      have hinj : ∀ r hr, Injective (a r hr) := fun r hr z w h =>
        (Prod.ext_iff.1 (hΦ.injective (congrArg Subtype.val h))).1
      have h0 : Circle.degree (u.comp ap) = 0 := by
        refine degree_eq_zero_of_boundary_pair hQ (hinj 1 abs_one) (hinj (-1) hm) ?_ ?_ u ?_
        · refine disjoint_left.2 ?_
          rintro _ ⟨z, rfl⟩ ⟨w, h⟩
          have := (Prod.ext_iff.1 (hΦ.injective (congrArg Subtype.val h))).2
          norm_num at this
        · refine fun y => (hpl y).trans ⟨?_, ?_⟩
          · rintro ⟨z, h | h⟩
            · exact Or.inl ⟨z, Subtype.ext h⟩
            · exact Or.inr ⟨z, Subtype.ext h⟩
          · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
            · exact ⟨z, Or.inl rfl⟩
            · exact ⟨z, Or.inr rfl⟩
        · refine Multiplicative.ofAdd.injective ((hdeg (-1) hm δ).symm.trans (Eq.trans ?_ hf))
          exact congrArg f (Subtype.ext (hκ.symm.trans (by simp only [inv_inv])))
      exact (hdeg 1 abs_one (Path.refl _)).trans (congrArg Multiplicative.ofAdd h0)
  refine eq_top_iff.2 fun b _ => ?_
  obtain ⟨b, rfl⟩ := hι y b
  have h := hgen (Ψ.range.comap M) (fun c ⟨d, hd⟩ => ⟨d, by rw [hΨ, hd]⟩) hT
  exact (h ▸ Subgroup.mem_top b : b ∈ Ψ.range.comap M)

end FurtherTheorems.BergeKnots
