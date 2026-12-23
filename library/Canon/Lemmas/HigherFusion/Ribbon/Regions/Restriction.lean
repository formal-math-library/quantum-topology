import Canon.Lemmas.HigherFusion.Ribbon.Regions.Composition

/-!
# Restrictions of framed maps

Framed maps of regions restrict to closed sets of parameters and to the preimages of open parts of
their targets.

## Main definitions

* `HigherFusion.Region.inter`: the part of a region in a set.

## Main results

* `HigherFusion.Region.IsFramedMap.restrictTo`
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace}

/-- The part of a family of regions in a set. -/
def inter (R : Region P) (S : Set P.Space) : Region P where
  space := R.space ∩ S
  wall := R.wall
  box := R.box

variable {R K N R' K' : Region P} {U V U' O : Set P.Space} {ψ φ : P.Space → Fin 3 → ℝ}
  {F G : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} {S : Set P.Point}

/-- The composite of two framed maps, if the first one takes its open part to that of the second. -/
theorem IsFramedMap.comp (hf : IsFramedMap R K U ψ F) (hg : IsFramedMap K N V φ G)
    (h : ∀ x ∈ U, (ψ x, x.2) ∈ V) : IsFramedMap R N U (U.indicator fun x => φ (ψ x, x.2))
      (U.indicator fun x t => G (ψ x, x.2) t * F x t) := by
  have e : Map.compSet ⟨U, ψ, F, hf⟩ ⟨V, φ, G, hg⟩ = U := Set.ext fun x =>
    ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩
  have := Map.isFramedMap_comp ⟨U, ψ, F, hf⟩ ⟨V, φ, G, hg⟩
  rwa [e] at this

/-- Framed maps restrict to closed sets of parameters in their source and to open parts of their
target. -/
theorem IsFramedMap.restrictTo (h : IsFramedMap R K U ψ F) (hS : IsClosed S) (hO : IsOpen O)
    (hU : ∀ x, x ∈ U' ↔ x.2 ∈ S ∧ x ∈ U ∧ (ψ x, x.2) ∈ O)
    (hR : ∀ x, x ∈ R'.space ↔ x.2 ∈ S ∧ x ∈ R.space) (hK : K'.space ⊆ K.space ∩ O)
    (hK' : ∀ x ∈ K.space ∩ O, x.2 ∈ S → x ∈ K'.space) (hRw : R'.wall = R.wall)
    (hRb : R'.box = R.box) (hKw : K'.wall = K.wall) (hKb : K'.box = K.box) :
    IsFramedMap R' K' U' (U'.indicator ψ) (U'.indicator F) := by
  have hψ : ∀ x ∈ U', U'.indicator ψ x = ψ x := fun x hx => indicator_of_mem hx ψ
  have hF : ∀ x ∈ U', U'.indicator F x = F x := fun x hx => indicator_of_mem hx F
  have hUU : ∀ x ∈ U', x ∈ U := fun x hx => ((hU x).1 hx).2.1
  obtain ⟨O₁, hO₁, hUO⟩ := h.exists_isOpen
  obtain ⟨O₂, hO₂, hc⟩ := continuousOn_iff'.1
    ((Map.continuousOn_ψ ⟨_, _, _, h⟩).prodMk continuous_snd.continuousOn) O hO
  have hU' : ∀ x, x ∈ U' ↔ x ∈ O₂ ∩ O₁ ∧ x ∈ R'.space := fun x => by
    have h₁ : (ψ x, x.2) ∈ O ∧ x ∈ U ↔ x ∈ O₂ ∧ x ∈ U := iff_of_eq (congrArg (x ∈ ·) hc)
    rw [hU, hR, and_comm (a := x ∈ U), h₁, hUO, mem_inter_iff, mem_inter_iff, and_assoc]
    tauto
  constructor
  · exact ⟨O₂ ∩ O₁, hO₂.inter hO₁, Set.ext hU'⟩
  · exact fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩
  · exact fun x hx => (hψ x hx).symm ▸ hK' _ ⟨h.mapsTo x (hUU x hx), ((hU x).1 hx).2.2⟩
      ((hU x).1 hx).1
  · exact (h.contDiffOn.mono fun v hv => hUU _ hv).congr fun v hv => hψ _ hv
  · exact (h.continuousOn.mono fun z hz => ⟨hUU _ hz.1, hz.2⟩).congr
      fun z hz => congrFun (hF _ hz.1) z.2
  · intro x hx
    rw [hF x hx]
    have ht : {y | (y, x.2) ∈ O₂ ∩ O₁} ∈ nhds x.1 :=
      ((hO₂.inter hO₁).preimage (continuous_id.prodMk continuous_const)).mem_nhds ((hU' x).1 hx).1
    rw [← hasFDerivWithinAt_inter ht]
    exact ((h.hasFDerivWithinAt x (hUU x hx)).mono fun y hy => ((hR _).1 hy.1).2).congr
      (fun y hy => hψ _ ((hU' _).2 hy.symm)) (hψ x hx)
  · exact fun x hx => (hF x hx).symm ▸ h.det_pos x (hUU x hx)
  · exact fun x hx => (hF x hx).symm ▸ h.frame_one x (hUU x hx)
  · exact fun x hx => (hF x hx).symm ▸ h.submersion x (hUU x hx)
  · exact fun x hx => (hF x hx).symm ▸ (hψ x hx).symm ▸ hKw.symm ▸ h.singular x (hUU x hx)
  · exact fun x hx hxR => (hF x hx).symm ▸ (hψ x hx).symm ▸ hKw.symm ▸
      h.cut x (hUU x hx) (hRw.le hxR)
  · intro L hL hLc
    obtain ⟨L', hL', hLc', h'⟩ := h.bounded L (hL.trans_eq hRb) hLc
    exact ⟨L', hL'.trans_eq hKb.symm, hLc', fun x hx hxL => (hψ x hx).symm ▸ h' x (hUU x hx) hxL⟩
  · intro L hL hLc W hW hWc
    have hc := (h.proper L (hL.trans_eq hRb) hLc W (fun y hy => (hK (hW hy)).1) hWc).inter_right
      (hS.preimage continuous_snd)
    refine (congrArg IsCompact (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)).mp hc
    · have hx' := (hU x).2 ⟨hx.2, hx.1.1, (hK (hW hx.1.2.2)).2⟩
      exact ⟨hx', hx.1.2.1, (hψ x hx').symm ▸ hx.1.2.2⟩
    · exact ⟨⟨hUU x hx.1, hx.2.1, hψ x hx.1 ▸ hx.2.2⟩, ((hU x).1 hx.1).1⟩

/-- Framed maps restrict to closed sets of parameters. -/
theorem IsFramedMap.restrictParam (h : IsFramedMap R K U ψ F) (hS : IsClosed S)
    (hU : ∀ x, x ∈ U' ↔ x.2 ∈ S ∧ x ∈ U) (hR : ∀ x, x ∈ R'.space ↔ x.2 ∈ S ∧ x ∈ R.space)
    (hK : K'.space ⊆ K.space) (hK' : ∀ x ∈ K.space, x.2 ∈ S → x ∈ K'.space)
    (hRw : R'.wall = R.wall) (hRb : R'.box = R.box) (hKw : K'.wall = K.wall)
    (hKb : K'.box = K.box) : IsFramedMap R' K' U' (U'.indicator ψ) (U'.indicator F) :=
  h.restrictTo hS isOpen_univ (fun x => (hU x).trans (and_congr_right fun _ =>
    (and_iff_left (mem_univ _)).symm)) hR (fun _ hx => ⟨hK hx, mem_univ _⟩)
      (fun x hx => hK' x hx.1) hRw hRb hKw hKb

/-- The identity of an open part of a region. -/
theorem isFramedMap_id_inter (D : Region P) (hO : IsOpen O) :
    IsFramedMap D (D.inter O) (D.space ∩ O) ((D.space ∩ O).indicator Prod.fst)
      ((D.space ∩ O).indicator fun _ _ => 1) := by
  have h := (Map.isFramedMap_id D).restrictTo (U' := D.space ∩ O) (R' := D) (K' := D.inter O)
    isClosed_univ hO (fun x => ?_) (fun x => (and_iff_right (mem_univ _)).symm) subset_rfl
      (fun x hx _ => hx) rfl rfl rfl rfl
  · have e : D.space ∩ O ∩ D.space = D.space ∩ O := inter_eq_left.2 inter_subset_left
    simp only [indicator_indicator, e] at h
    exact h
  · refine Iff.trans (and_congr_right fun hx => ?_) (and_iff_right (mem_univ _)).symm
    exact iff_of_eq (congrArg (· ∈ O) (Prod.ext (indicator_of_mem hx Prod.fst).symm rfl))

end HigherFusion.Region

end
