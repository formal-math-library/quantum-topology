import Canon.Lemmas.HigherFusion.Ribbon.Bun.LocalIsomorphisms

/-!
# The condition on the link maps is local

Fibre bundles are local on the base.  So the link maps of a resolved bundle are constructible
bundles if its total space consists of open parts of total spaces of bundles with this property.

## Main results

* `HigherFusion.FramedFamily.isFibreBundle_of_nhdsWithin`: fibre bundles are local on the base.
* `HigherFusion.WalledBundle.hasConstructibleLinks_of_models`: the condition on the link maps.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube isSmooth_fst isSmooth_snd isSmoothOn_fst)
open Region (face lower)

/-- Fibre bundles are local on the base. -/
theorem FramedFamily.isFibreBundle_of_nhdsWithin {Q : ParameterSpace} {W : FramedFamily Q}
    {B : Set Q.Point} (h : ∀ b ∈ B, ∃ U ∈ 𝓝[B] b, W.IsFibreBundle U) : W.IsFibreBundle B := by
  intro b hb
  obtain ⟨U, hU, hW⟩ := h b hb
  obtain ⟨O, hO, τ, σ, hτ, hσ, hτ', hσ'⟩ := hW b (mem_of_mem_nhdsWithin hb hU)
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  have hs {c} (hc : c ∈ O ∩ V ∩ B) : c ∈ O ∩ U := ⟨hc.1.1, hVU ⟨hc.1.2, hc.2⟩⟩
  exact ⟨O ∩ V, inter_mem hO hV, τ, σ, hτ.mono fun w hw => ⟨hw.1, hs hw.2⟩,
    hσ.mono fun w hw => ⟨hw.1, hs hw.2⟩, fun w hw h => hτ' w hw (hs h),
      fun w hw h => hσ' w hw (hs h)⟩

namespace WalledBundle

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n}

/-- A point of an unzip lies over a set if its image in a lower unzip does. -/
theorem mem_partOver_of_link {O : Set (P.Places n)} {i j : Fin (n + 1)} {h : i ≤ j}
    {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).space)
    (hi : w.2.2 ∈ face i j)
    (ho : (B.link i j h w, w.2.1, lower h w.2.2) ∈ B.partOver O i) : w ∈ B.partOver O j :=
  have e := toTotal_toUnzip (x := ⟨w, hw⟩) ⟨h, hi⟩
  ⟨hw, (congrArg (fun z => toPlaces z ∈ O) e).mp ho.2⟩

variable [FiniteDimensional ℝ P.Vec]

/-- **A resolved bundle that is locally isomorphic to bundles with constructible links has
constructible links.** -/
theorem hasConstructibleLinks_of_models (h : ∀ x : B.TotalSpace, ∃ O, B.smoothSpace.IsOpen O ∧
    toPlaces x ∈ O ∧ ∃ B' : WalledBundle P n, B'.HasConstructibleLinks ∧ ∃ O',
      B'.smoothSpace.IsOpen O' ∧ (B.smoothSpace.inter O).IsIsomorphic (B'.smoothSpace.inter O')) :
    B.HasConstructibleLinks := by
  intro i j hij p Z
  let C : Set (P.prod (cube j)).Point := {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z}
  have key (S : ∀ B : WalledBundle P n, Set ((P.prod (cube i)).Points (B.unzip i).dim))
      (hS : ∀ B, S B ⊆ (B.unzip i).space)
      (hS' : ∀ {B B' : WalledBundle P n} {O O' G G'}, IsLift B B' O O' G → IsLift B' B O' O G' →
        (∀ w ∈ B.partOver O i, G' i (G i w, w.2) = w.1) → ∀ w ∈ S B, w ∈ B.partOver O i →
          (G i w, w.2) ∈ S B')
      (H : ∀ B' : WalledBundle P n, B'.HasConstructibleLinks →
        (((B'.unzip j).withFrame 0).fibres (B'.link i j hij)).IsFibreBundle
          {z | (z.1, Prod.map id (lower hij) z.2) ∈ S B' ∧ z.2 ∈ C}) :
      (((B.unzip j).withFrame 0).fibres (B.link i j hij)).IsFibreBundle
        {z | (z.1, Prod.map id (lower hij) z.2) ∈ S B ∧ z.2 ∈ C} := by
    refine FramedFamily.isFibreBundle_of_nhdsWithin fun b hb => ?_
    obtain ⟨O, hO, hbO, B', hB', O', hO', hI⟩ := h (toTotal ⟨_, hS B hb.1⟩)
    obtain ⟨G, G', hG, hG', h1, h2⟩ := exists_isLift_of_isIsomorphic hO hO' hI
    let Q := (cube (B.unzip i).dim).prod (P.prod (cube j))
    let U : Set Q.Point := {z | ((z.1, Prod.map id (lower hij) z.2) ∈ S B ∧ z.2 ∈ C) ∧
      (z.1, Prod.map id (lower hij) z.2) ∈ B.partOver O i}
    have hU : U ∈ 𝓝[{z | (z.1, Prod.map id (lower hij) z.2) ∈ S B ∧ z.2 ∈ C}] b := by
      let r (z : {z : Q.Point | (z.1, Prod.map id (lower hij) z.2) ∈ S B ∧ z.2 ∈ C}) :
          (B.unzip i).space := ⟨_, hS B z.2.1⟩
      have hl : Continuous (Prod.map id (lower hij) : (P.prod (cube j)).Point → _) :=
        (Region.isSmooth_lower hij).continuous
      have hr : Continuous r := by
        exact Continuous.subtype_mk ((continuous_fst.comp' continuous_subtype_val).prodMk
          (hl.comp' (continuous_snd.comp' continuous_subtype_val))) _
      have h3 := ((isOpen_smoothSpace_iff.1 hO).preimage
        (continuous_toTotal.comp hr)).mem_nhds (x := ⟨b, hb⟩) hbO
      refine mem_of_superset (mem_nhds_subtype_iff_nhdsWithin.1 h3) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.2, (r z).2, hz⟩
    have hm {w : Q.Points (B.unzip j).dim} (hw : w ∈ (((B.unzip j).withFrame 0).fibres
        (B.link i j hij)).space) (hwU : w.2 ∈ U) : (w.1, w.2.2) ∈ B.partOver O j := by
      refine mem_partOver_of_link (h := hij) hw.1 hwU.1.2.2.1 ?_
      rw [hw.2]
      exact hwU.2
    have hm' {w : Q.Points (B'.unzip j).dim} (hw : (w.1, w.2.2) ∈ (B'.unzip j).space)
        (hl : B'.link i j hij (w.1, w.2.2) = G i (w.2.1, Prod.map id (lower hij) w.2.2))
        (hwU : w.2 ∈ U) : (w.1, w.2.2) ∈ B'.partOver O' j := by
      refine mem_partOver_of_link (h := hij) hw hwU.1.2.2.1 ?_
      rw [hl]
      exact hG.mapsTo i _ hwU.2
    refine ⟨U, hU, (H B' hB').transport
      (g := fun z => (G i (z.1, Prod.map id (lower hij) z.2), z.2))
      (φ := fun w => G j (w.1, w.2.2)) (χ := fun w => G' j (w.1, w.2.2)) ?_
      (fun z hz => ⟨hS' hG hG' (h1 i) _ hz.1.1 hz.2, hz.1.2⟩) ?_ ?_ ?_ ?_⟩
    · intro N
      have h := (hG.isSmoothOn i).comp (Q' := Q) (S := {w : Q.Points N | w.2 ∈ U})
        (a := fun w => w.2.1) (g := fun w => Prod.map id (lower hij) w.2.2)
        (isSmooth_fst.isSmoothOn _) (((Region.isSmooth_lower hij).comp isSmooth_snd).isSmoothOn _)
        fun w hw => hw.2
      exact h.prodMk (isSmooth_snd.isSmoothOn _)
    · exact (hG.isSmoothOn j).comp (isSmoothOn_fst _) (isSmooth_snd.isSmoothOn _)
        fun w hw => hm hw.1 hw.2
    · exact (hG'.isSmoothOn j).comp (isSmoothOn_fst _) (isSmooth_snd.isSmoothOn _)
        fun w hw => hm' hw.1.1 hw.1.2 hw.2
    · intro w hw hwU
      have hl := hG.link i j hij _ (hm hw hwU) hwU.1.2.2.1
      rw [hw.2] at hl
      refine ⟨⟨(hG.mapsTo j _ (hm hw hwU)).1, hl⟩, h1 j _ (hm hw hwU), (and_iff_left hl).trans
        (Iff.trans ⟨fun hw' => ?_, hG.mem_wall j _ (hm hw hwU)⟩ (and_iff_left hw.2).symm)⟩
      exact (congrArg (fun y => (y, w.2.2) ∈ (B.unzip j).wall) (h1 j _ (hm hw hwU))).mp
        (hG'.mem_wall j _ (hG.mapsTo j _ (hm hw hwU)) hw')
    · intro w hw hwU
      have hm := hm' hw.1 hw.2 hwU
      have hl := hG'.link i j hij _ hm hwU.1.2.2.1
      rw [hw.2] at hl
      exact ⟨⟨(hG'.mapsTo j _ hm).1, hl.trans (h1 i _ hwU.2)⟩, h2 j _ hm⟩
  exact ⟨key (fun B => (B.unzip i).wall) (fun B => (B.isManifold i).subset)
    (fun hG _ _ w hw hwO => hG.mem_wall i w hwO hw) fun B' hB' => (hB' i j hij p Z).1,
    key (fun B => (B.unzip i).space \ (B.unzip i).wall) (fun B => sdiff_subset)
      (fun hG hG' h1 w hw hwO => ⟨(hG.mapsTo i w hwO).1, fun hw' => hw.2
        ((congrArg (fun y => (y, w.2) ∈ _) (h1 w hwO)).mp
          (hG'.mem_wall i _ (hG.mapsTo i w hwO) hw'))⟩) fun B' hB' => (hB' i j hij p Z).2⟩

end WalledBundle

end HigherFusion

end
