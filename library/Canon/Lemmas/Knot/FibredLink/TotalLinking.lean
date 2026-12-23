/-
The total linking number of a fibred link has finitely generated kernel.
-/
import Canon.Lemmas.CharacterVariety.SurfaceTypeReduced
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.FibredLink.Fibre
import Canon.Lemmas.Knot.GordonLitherland.SeifertFraming
import Canon.Lemmas.Links3.Knot.LinkingVector

/-!
# The total linking number of a fibred link

The total linking number of a loop in the complement of an oriented link is the sum of its linking
numbers with the components.  It is the intersection number of the loop with an oriented surface
bounded by the link, so it vanishes on the loops of a fibre of a fibred link, and the exact sequence
of the bundle gives the other inclusion: the loops with total linking number zero are those of a
fibre, and they form a finitely generated group.

## Main results

* `Knot.prod_componentLinkingHom_eq_one_of_notMem`: curves off an oriented surface.
* `Knot.Link.fg_ker_of_isFibred_toSphere`: the kernel for a fibred link.
-/

open scoped Manifold ContDiff Topology
open Metric Set FundamentalGroup

noncomputable section

namespace Knot

variable {n : ℕ}

/-- **Curves off an oriented surface have total linking number zero with its boundary.** -/
theorem prod_componentLinkingHom_eq_one_of_notMem {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface L S ν) {v : L.complement}
    {g : FundamentalGroup L.complement v} {c : C(Circle, L.complement)} (hg : RepresentsLoop g c)
    (hc : ∀ z, (c z : EuclideanSpace ℝ (Fin 3)) ∉ S) :
    (∏ i, L.componentLinkingHom i v : FundamentalGroup L.complement v →* Multiplicative ℤ) g =
      1 := by
  obtain ⟨⟨g₀, hT⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hS : IsCompact S := isCompact_iff_compactSpace.2 hT.compactSpace
  have hLS : ∀ i t, L i t ∈ S := fun i t =>
    (hedge _ (L.apply_mem_carrier i t)).mem (L.apply_mem_carrier i t)
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨Sᶜ, hS.isClosed.isOpen_compl⟩
  let b : C(Circle, V) :=
    ⟨fun z => ⟨c z, hc z⟩, (continuous_subtype_val.comp c.continuous).subtype_mk _⟩
  obtain ⟨γ, ℓ, hγ, hp, hℓ, hwℓ⟩ := Published3.LinkingVector.exists_closedCurve V (b 1)
    (fromPath (Path.Homotopic.Quotient.mk (circleLoop b)))
  have hγS : ∀ u, γ u ∉ S := fun u => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos u
    have h1 : γ (2 * Real.pi * (s / (2 * Real.pi))) ∉ S :=
      hℓ ⟨s / (2 * Real.pi), div_nonneg hs0 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).2 hs1.le⟩ ▸ (ℓ _).2
    rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne', ← hs] at h1
  let f : ∀ i, C(V, ↥(range (L i))ᶜ) := fun i =>
    ⟨fun y => ⟨y, fun ⟨t, ht⟩ => y.2 (ht ▸ hLS i t)⟩, by fun_prop⟩
  have key : ∀ i, ((L.componentLinkingHom i v g).toAdd : ℝ) * (4 * Real.pi) =
      linkingIntegral γ (L i) := fun i => by
    have hL : ContDiff ℝ 1 (L i) := (L.contDiff i).of_le ENat.LEInfty.out
    have hne : ∀ u t, L i u ≠ γ t := fun u t e => hγS t (e ▸ hLS i u)
    rw [linkingIntegral_symm (hγ.of_le ENat.LEInfty.out) hL fun s t e => hne t s e.symm,
      ← toAdd_linkingHom_mul hL (L.periodic i) (hγ.of_le ENat.LEInfty.out) hne
        (ℓ.map (f i).continuous) hℓ]
    let c' : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => c z, by fun_prop⟩
    have hc' : ∀ z, c' z ∉ range (L i) := fun z ⟨t, ht⟩ =>
      hc z ((show L i t = c z from ht) ▸ hLS i t)
    have h1 : L.componentLinkingHom i v g = _ := linkingHom_eq_linkingWith hL (L.periodic i)
      (L.complementInclusion i) hg c' hc' fun z => rfl
    have h2 := linkingHom_eq_linkingWith hL (L.periodic i) (f i)
      (representsLoop_fromPath (circleLoop b) b fun t => rfl) c' hc' fun z => rfl
    rw [h1, ← h2, ← hwℓ]
    rfl
  have h0 := sum_linkingIntegral_eq_zero_of_forall_notMem hS hint hedge hν hunit ho hγ hp hγS
  rw [← Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_mul] at h0
  have h1 := (mul_eq_zero.1 h0).resolve_right (by positivity)
  rw [MonoidHom.finsetProd_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod, toAdd_one]
  exact_mod_cast h1

/-- **The total linking number of a fibred link has finitely generated kernel.** -/
theorem Link.fg_ker_of_isFibred_toSphere {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.toSphere.IsFibred) (u : L.complement) :
    (∏ i, L.componentLinkingHom i u :
      FundamentalGroup L.complement u →* Multiplicative ℤ).ker.FG := by
  have hn := h.pos
  obtain ⟨p, hp, hsurf⟩ := h
  have hpc := Bundle.continuous_of_trivialization hp
  have hpole : spherePole ∉ L.toSphere.carrier := fun hm =>
    L.apply_three_ne_one_of_mem_carrier_toSphere hm (by simp [spherePole])
  set z₀ := p ⟨spherePole, hpole⟩ with hz₀
  -- two fibres that miss the pole
  have : Infinite Circle := Circle.argEquiv.infinite_iff.2
    (Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
  obtain ⟨z₁, h10⟩ := exists_ne z₀
  obtain ⟨z₂, hz₂⟩ := (Set.toFinite {z₀, z₁}).infinite_compl.nonempty
  obtain ⟨h20, h21⟩ : z₂ ≠ z₀ ∧ z₂ ≠ z₁ := by simpa using hz₂
  have hoff : spherePole ∉ closure (Subtype.val '' (p ⁻¹' {z₁})) := fun hm => by
    obtain ⟨x, hx, hxp⟩ := (closure_fibre_diff_carrier hpc z₁).subset ⟨hm, hpole⟩
    exact h10 (hx.symm.trans (congrArg p (Subtype.ext hxp)))
  obtain ⟨ν, hS⟩ := exists_isOrientedSurface_preimage_stereoInv (hsurf z₁) hoff
  -- the complement in space
  have hcar : ∀ x, stereoInv x ∈ L.toSphere.carrier ↔ x ∈ L.carrier := fun x => by
    rw [Link.carrier_toSphere]
    exact stereoInv_injective.mem_set_image
  let ι : C(L.complement, ↥(L.toSphere.carrier)ᶜ) :=
    ⟨fun x => ⟨stereoInv x, fun hm => x.2 ((hcar _).1 hm)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  have hιe : Topology.IsEmbedding ι := Topology.IsEmbedding.of_comp ι.continuous
    continuous_subtype_val (isEmbedding_stereoInv.comp Topology.IsEmbedding.subtypeVal)
  have hlift : ∀ w : ↥(p ⁻¹' {z₂}), ∃ x : L.complement, ι x = w := fun w => by
    have hne : (w.1.1 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      exact fun he => h20 (w.2.symm.trans (congrArg p (Subtype.ext he)))
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨x, fun hm => w.1.2 (hx ▸ (hcar x).2 hm)⟩, Subtype.ext hx⟩
  have : PathConnectedSpace ↥(L.toSphere.carrier)ᶜ := by
    rw [← isPathConnected_iff_pathConnectedSpace, Link.carrier_toSphere]
    exact isPathConnected_compl_image_stereoInv
      (isCompact_iUnion fun i =>
        (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff i).continuous)
      L.isPathConnected_carrier_compl
  have hι : ∀ v, Function.Bijective (FundamentalGroup.map ι v) :=
    map_bijective_of_coe_eq_stereoInv L.toSphere.isClosed_carrier hpole hcar ι fun _ => rfl
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_carrier_compl
  -- the fibre
  obtain ⟨g, hT⟩ := Link.IsFibred.exists_isOfType_fibre hpc (hsurf z₂)
  have := hT.pathConnectedSpace
  obtain ⟨v, hv⟩ : ∃ v, p (ι v) = z₂ := by
    obtain ⟨v, hv⟩ := hlift (Classical.arbitrary _)
    exact ⟨v, hv ▸ (Classical.arbitrary ↥(p ⁻¹' {z₂})).2⟩
  let a : ↥(p ⁻¹' {z₂}) := ⟨ι v, hv⟩
  let E : FundamentalGroup L.complement v ≃* FundamentalGroup ↥(L.toSphere.carrier)ᶜ (ι v) :=
    MulEquiv.ofBijective (FundamentalGroup.map ι v) (hι v)
  set lam : ∀ u, FundamentalGroup L.complement u →* Multiplicative ℤ :=
    fun u => ∏ i, L.componentLinkingHom i u with hlam
  let ψ := (lam v).comp E.symm.toMonoidHom
  let j : C(↥(p ⁻¹' {z₂}), ↥(L.toSphere.carrier)ᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
  -- it is trivial on the loops of the fibre
  have htriv : ∀ β, ψ (FundamentalGroup.map j a β) = 1 := fun β => by
    obtain ⟨b, hb⟩ := exists_representsLoop_self β
    choose c hc using fun z => hlift (b z)
    let c' : C(Circle, L.complement) :=
      ⟨c, hιe.continuous_iff.2
        ((continuous_subtype_val.comp b.continuous).congr fun z => (hc z).symm)⟩
    have hcS : ∀ z, (c' z : EuclideanSpace ℝ (Fin 3)) ∉
        stereoInv ⁻¹' closure (Subtype.val '' (p ⁻¹' {z₁})) := fun z hm => by
      obtain ⟨x, hx, hxe⟩ := (closure_fibre_diff_carrier hpc z₁).subset ⟨hm, (ι (c z)).2⟩
      exact h21 ((b z).2.symm.trans
        ((congrArg p ((hc z).symm.trans (Subtype.ext hxe.symm))).trans hx))
    obtain ⟨g', hg'⟩ := exists_representsLoop v c'
    have h1 : RepresentsLoop (FundamentalGroup.map ι v g') (j.comp b) :=
      (show ι.comp c' = j.comp b from ContinuousMap.ext hc) ▸ hg'.map ι
    obtain ⟨w, hw⟩ := isConj_iff.1 (h1.isConj (hb.map j))
    show lam v (E.symm _) = 1
    rw [← hw, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm,
      show E.symm (FundamentalGroup.map ι v g') = g' from E.symm_apply_apply g']
    exact prod_componentLinkingHom_eq_one_of_notMem hS hg' hcS
  have hsurj : Function.Surjective (lam v) := by
    obtain ⟨μ, hμ, hμ'⟩ := L.exists_forall_componentLinkingHom_eq v
    have h1 : lam v (μ ⟨0, hn⟩) = L.componentLinkingHom ⟨0, hn⟩ v (μ ⟨0, hn⟩) := by
      rw [hlam, MonoidHom.finsetProd_apply]
      exact Finset.prod_eq_single _ (fun k _ hk => hμ' _ k hk.symm)
        fun h => (h (Finset.mem_univ _)).elim
    intro z
    rcases hμ ⟨0, hn⟩ with h2 | h2
    · exact ⟨μ ⟨0, hn⟩ ^ z.toAdd, by
        rw [map_zpow, h1, h2]; exact Multiplicative.toAdd.injective (by simp)⟩
    · exact ⟨μ ⟨0, hn⟩ ^ (-z.toAdd), by
        rw [map_zpow, h1, h2]; exact Multiplicative.toAdd.injective (by simp)⟩
  have hker : ψ.ker = (FundamentalGroup.map j a).range := by
    refine le_antisymm (fun α hα => mem_range_of_mem_ker hp z₂
      (isPathConnected_iff_pathConnectedSpace.2 inferInstance) a ψ
      (hsurj.comp E.symm.surjective) htriv hα) ?_
    rintro _ ⟨β, rfl⟩
    exact htriv β
  have : Group.FG ψ.ker := by
    have := (hT.fundamentalGroup_fg_and_isReduced a).1
    rw [hker]
    exact Group.fg_range _
  -- the base point
  let e := fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath v u)
  have he : ∀ x, lam u (e x) = lam v x := fun x => by
    rw [hlam, MonoidHom.finsetProd_apply, MonoidHom.finsetProd_apply]
    exact Finset.prod_congr rfl fun i _ => L.componentLinkingHom_mulEquivOfPath i _ x
  have hu : (lam u).ker = ψ.ker.map (e.toMonoidHom.comp E.symm.toMonoidHom) := by
    ext g
    refine ⟨fun hg => ⟨E (e.symm g), ?_, ?_⟩, ?_⟩
    · show lam v (E.symm (E (e.symm g))) = 1
      rw [E.symm_apply_apply, ← he, e.apply_symm_apply]
      exact hg
    · show e (E.symm (E (e.symm g))) = g
      rw [E.symm_apply_apply, e.apply_symm_apply]
    · rintro ⟨α, hα, rfl⟩
      exact (he _).trans hα
  rw [hu, ← Group.fg_iff_subgroup_fg]
  exact Group.fg_of_surjective (MonoidHom.subgroupMap_surjective _ _)

end Knot

end
