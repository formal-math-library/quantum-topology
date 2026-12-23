/-
Longitude words of a last string that winds around straight strings.
-/
import Canon.Lemmas.GroupTheory.ReducedFree.Kernel
import Canon.Lemmas.LinkHomotopy.LastString
import Canon.Lemmas.LinkHomotopy.Plane.Deletion
import Canon.Lemmas.LinkHomotopy.Plane.Motion
import Canon.Lemmas.LinkHomotopy.Plane.Straight

/-!
# Longitude words of a string over straight strings

When all strings but the last are straight, the projection to the disc carries every parallel of
the last string to the string itself.  So a word congruent to a longitude has, at the sequences
that avoid the last letter, the Magnus coefficients of the projected string.

## Main results

* `DiscStringLink.magnusSubwordCoeff_eq_of_lastString`: those coefficients.
-/

open Set unitInterval LinkHomotopy

noncomputable section

namespace DiscStringLink

variable {m : ℕ} {p : Fin (m + 1) ↪ openDisc} {b : puncturedDisc (centres p)}
  {a : Fin (m + 1) → C(I, ℂ)} {bq cq : puncturedDisc fun j : Fin m => (p j.castSucc : ℂ)}

/-- The arc to the last point avoids the other points. -/
theorem lastArc_mem (ha : IsArcSystem (centres p) b a) (hc : (cq : ℂ) = p (Fin.last m)) (t : I) :
    a (Fin.last m) t ∈ puncturedDisc fun j : Fin m => (p j.castSucc : ℂ) := by
  by_cases ht : t = 1
  · rw [ht, (ha.2.1 _).2, show centres p (Fin.last m) = (cq : ℂ) from hc.symm]
    exact cq.2
  · exact Plane.puncturedDisc_subset (centres p) Fin.castSucc
      (Plane.arc_mem_puncturedDisc ha _ ht)

/-- The arc to the last point, in the disc without the other points. -/
def lastArc (ha : IsArcSystem (centres p) b a) (hb : (bq : ℂ) = b)
    (hc : (cq : ℂ) = p (Fin.last m)) : Path bq cq where
  toFun t := ⟨a (Fin.last m) t, lastArc_mem ha hc t⟩
  continuous_toFun := (a _).continuous.subtype_mk _
  source' := Subtype.ext ((ha.2.1 _).1.trans hb.symm)
  target' := Subtype.ext ((ha.2.1 _).2.trans hc.symm)

/-- Filling in the last point deletes the last letter. -/
theorem exists_isMeridianHom_deleteLast (ha : IsArcSystem (centres p) b a) (hb : (bq : ℂ) = b)
    {e : FreeGroup (Fin (m + 1)) →* (FundamentalGroup (puncturedDisc (centres p)) b)ᵐᵒᵖ}
    (he : IsMeridianHom a e) :
    ∃ e₁ : FreeGroup (Fin m) →*
        (FundamentalGroup (puncturedDisc fun j : Fin m => (p j.castSucc : ℂ)) bq)ᵐᵒᵖ,
      IsMeridianHom (fun j => a j.castSucc) e₁ ∧
      ∀ (v : FreeGroup (Fin (m + 1))) (δ : Path (b : ℂ) b)
        (hδ : ∀ t, δ t ∈ puncturedDisc (centres p)), e v = Plane.loopClass δ hδ →
        e₁ (ReducedFreeGroup.deleteWord (Fin.last m) v) =
          Plane.loopClass (δ.cast hb hb) fun t =>
            Plane.puncturedDisc_subset (centres p) Fin.castSucc (hδ t) := by
  suffices h : ∀ c : Fin m → Fin (m + 1), (Fin.last m).succAbove = c →
      ∀ (bc : puncturedDisc fun i => centres p (c i)) (hbc : (bc : ℂ) = b),
      ∃ e₁ : FreeGroup (Fin m) →*
          (FundamentalGroup (puncturedDisc fun i => centres p (c i)) bc)ᵐᵒᵖ,
        IsMeridianHom (fun j => a (c j)) e₁ ∧
        ∀ (v : FreeGroup (Fin (m + 1))) (δ : Path (b : ℂ) b)
          (hδ : ∀ t, δ t ∈ puncturedDisc (centres p)), e v = Plane.loopClass δ hδ →
          e₁ (ReducedFreeGroup.deleteWord (Fin.last m) v) =
            Plane.loopClass (δ.cast hbc hbc) fun t =>
              Plane.puncturedDisc_subset (centres p) c (hδ t) from
    h _ Fin.succAbove_last bq hb
  rintro c rfl bc hbc
  exact Plane.exists_isMeridianHom_delete ha he (Fin.last m) hbc

/-- **The coefficients of a longitude word of a winding last string.** -/
theorem magnusSubwordCoeff_eq_of_lastString {γ : DiscStringLink p}
    (hγ : ∀ j : Fin m, γ.IsStraight j.castSucc) (ha : IsArcSystem (centres p) b a)
    (hb : (bq : ℂ) = b) (hc : (cq : ℂ) = p (Fin.last m))
    {e : FreeGroup (Fin (m + 1)) →* (FundamentalGroup (puncturedDisc (centres p)) b)ᵐᵒᵖ}
    (he : IsMeridianHom a e)
    {e' : FreeGroup (Fin m) →*
      (FundamentalGroup (puncturedDisc fun j : Fin m => (p j.castSucc : ℂ)) bq)ᵐᵒᵖ}
    (he' : IsMeridianHom (fun j => a j.castSucc) e') {g : FreeGroup (Fin (m + 1))}
    {δ₀ : Path bq bq}
    (hg : e' (ReducedFreeGroup.deleteWord (Fin.last m) g) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ₀)))
    (hlast : IsLastStringClass γ (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        (((lastArc ha hb hc).symm.trans δ₀).trans (lastArc ha hb hc))))))
    (ι : C(puncturedDisc (centres p),
      ↥(Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 \ ⋃ i, γ.curve i '' Icc 0 1)))
    (hι : ∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0)) {τ : I} {K : C(I × I, ℂ × ℝ)}
    (hK0 : ∀ s : I, K (0, s) = γ.curve (Fin.last m) s)
    (hKe : ∀ u : I, ∃ v : I, (v : ℝ) = 1 - u * (1 - τ) ∧
      K (u, 0) = (a (Fin.last m) v, 0) ∧ K (u, 1) = (a (Fin.last m) v, 1))
    (hKm : ∀ u s : I, u ≠ 0 → K (u, s) ∈
      Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 \ ⋃ i, γ.curve i '' Icc 0 1)
    {l : Path (ι b) (ι b)}
    (hl : ∀ t : I, (l t : ℂ × ℝ) =
      if (t : ℝ) ≤ 1 / 4 then (a (Fin.last m) (projIcc 0 1 zero_le_one (4 * t * τ)), 0)
      else if (t : ℝ) ≤ 1 / 2 then K (1, projIcc 0 1 zero_le_one (4 * t - 1))
      else if (t : ℝ) ≤ 3 / 4 then
        (a (Fin.last m) (projIcc 0 1 zero_le_one ((3 - 4 * t) * τ)), 1)
      else ((b : ℂ), 4 * (1 - t)))
    {w : FreeGroup (Fin (m + 1))}
    (hw : ((FundamentalGroup.map ι b).op (e w))⁻¹ *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
      (⊤ : Subgroup _).lowerCentralSeries m)
    {J : List (Fin (m + 1))} (hJ : J.Nodup) (hJm : Fin.last m ∉ J) :
    FreeGroup.magnusSubwordCoeff J w = FreeGroup.magnusSubwordCoeff J g := by
  let S := Metric.closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1 \ ⋃ i, γ.curve i '' Icc 0 1
  let D := puncturedDisc fun j : Fin m => (p j.castSucc : ℂ)
  -- the projection of the complement
  have hseg : ∀ (j : Fin m) (h : ℝ), h ∈ Icc (0 : ℝ) 1 →
      ((p j.castSucc : ℂ), h) ∈ γ.curve j.castSucc '' Icc 0 1 := fun j h hh => by
    obtain ⟨t, ht⟩ := (Config.ofDisc γ).exists_height_eq j.castSucc hh
    exact ⟨t, t.2, Prod.ext (hγ j t) ht⟩
  have hS : ∀ x ∈ S, x.1 ∈ D := fun x hx => ⟨hx.1.1, fun ⟨j, hj⟩ => hx.2 (mem_iUnion.2
    ⟨j.castSucc, (show ((p j.castSucc : ℂ), x.2) = x from Prod.ext hj rfl) ▸ hseg j _ hx.1.2⟩)⟩
  let f : C(S, D) := ⟨fun x => ⟨x.1.1, hS _ x.2⟩, by fun_prop⟩
  have hfb : f (ι b) = bq := Subtype.ext ((congrArg Prod.fst (hι b)).trans hb.symm)
  let φ := (FundamentalGroup.mapOfEq f hfb).op
  -- bottom loops
  obtain ⟨e₁, he₁, hdel⟩ := exists_isMeridianHom_deleteLast (bq := bq) ha hb he
  have ha' : IsArcSystem (fun j : Fin m => (p j.castSucc : ℂ)) bq fun j => a j.castSucc :=
    hb.symm ▸ Plane.isArcSystem_comp ha (Fin.castSucc_injective m)
  obtain rfl := Plane.isMeridianHom_unique ha' he₁ he'
  have hφw : φ ((FundamentalGroup.map ι b).op (e w)) =
      e₁ (ReducedFreeGroup.deleteWord (Fin.last m) w) := by
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (MulOpposite.unop (e w)))
    have hew : e w = Plane.loopClass (δ.map continuous_subtype_val) fun t => (δ t).2 :=
      (congrArg MulOpposite.op hδ.symm :)
    rw [hdel w _ _ hew, show e w = MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk δ)) from congrArg MulOpposite.op hδ.symm]
    refine congrArg MulOpposite.op ?_
    show FundamentalGroup.mapOfEq f hfb (FundamentalGroup.map ι b _) = _
    rw [FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => Subtype.ext (congrArg Prod.fst (hι (δ t)))))
  -- the longitude
  choose v hv hv0 hv1 using hKe
  have hvc : Continuous v := continuous_induced_rng.2
    ((by fun_prop : Continuous fun u : I => 1 - (u : ℝ) * (1 - τ)).congr fun u => (hv u).symm)
  obtain ⟨-, γl, hγl, hcl⟩ := hlast
  let A := lastArc ha hb hc
  have hAapp : ∀ t : I, (A t : ℂ) = a (Fin.last m) t := fun _ => rfl
  let H : I × I → ℂ := fun q =>
    if (q.2 : ℝ) ≤ 1 / 4 then a (Fin.last m) (projIcc 0 1 zero_le_one (4 * q.2 * v q.1))
    else if (q.2 : ℝ) ≤ 1 / 2 then (K (q.1, projIcc 0 1 zero_le_one (4 * q.2 - 1))).1
    else if (q.2 : ℝ) ≤ 3 / 4 then
      a (Fin.last m) (projIcc 0 1 zero_le_one ((3 - 4 * q.2) * v q.1))
    else b
  have hHc : Continuous H := by
    refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun q h => ?_
    · refine Continuous.if_le (by fun_prop) ?_ (by fun_prop) continuous_const fun q h => ?_
      · refine Continuous.if_le (by fun_prop) continuous_const (by fun_prop) continuous_const
          fun q h => ?_
        rw [h, show (3 - 4 * (3 / 4 : ℝ)) * (v q.1 : ℝ) = 0 by ring,
          projIcc_of_le_left _ le_rfl]
        exact (ha.2.1 _).1
      · rw [h, if_pos (by norm_num), show (3 - 4 * (1 / 2 : ℝ)) * (v q.1 : ℝ) = (v q.1 : ℝ) by ring,
          projIcc_val, show (4 * (1 / 2 : ℝ) - 1) = 1 by norm_num,
          projIcc_of_right_le _ le_rfl]
        exact congrArg Prod.fst (hv1 q.1)
    · rw [h, if_pos (by norm_num), show 4 * (1 / 4 : ℝ) * (v q.1 : ℝ) = (v q.1 : ℝ) by ring,
        projIcc_val, show (4 * (1 / 4 : ℝ) - 1) = 0 by norm_num, projIcc_of_le_left _ le_rfl]
      exact (congrArg Prod.fst (hv0 q.1)).symm
  have harc : ∀ t, a (Fin.last m) t ∈ D := fun t => (A t).2
  have hKD : ∀ u s, (K (u, s)).1 ∈ D := fun u s => by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [hK0]
      exact lastString_mem hγ s
    · exact hS _ (hKm u s hu)
  have hHD : ∀ q, H q ∈ D := fun q => by
    simp only [H]
    split_ifs
    exacts [harc _, hKD _ _, harc _, hb ▸ bq.2]
  have hv_one : v 1 = τ := Subtype.ext (by simpa using hv 1)
  have hv_zero : v 0 = 1 := Subtype.ext (by simpa using hv 0)
  let l₀ : Path bq bq := (A.trans (γl.cast rfl rfl)).trans (A.symm.trans (Path.refl bq))
  let l₁ : Path bq bq := (l.map f.continuous).cast hfb.symm hfb.symm
  have hl₀ : ∀ t, (l₀ t : ℂ) = H (0, t) := fun t => by
    simp only [l₀, H, hv_zero, Icc.coe_one, mul_one, Path.trans_apply]
    split_ifs <;>
      first
        | linarith
        | rfl
        | (refine congrArg (a (Fin.last m)) (Subtype.ext ?_)
           rw [projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩]
           simp [coe_symm_eq]
           ring)
        | (rw [hK0, Path.cast_coe, hγl]
           refine congrArg (fun s : ℝ => (γ.strand (Fin.last m) s : ℂ)) ?_
           rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
           simp
           ring)
        | exact hb
  have hl₁ : ∀ t, (l₁ t : ℂ) = H (1, t) := fun t => by
    show ((l t : ℂ × ℝ)).1 = _
    rw [hl]
    simp only [H, hv_one]
    split_ifs <;> rfl
  have hhom : l₀.Homotopic l₁ := ⟨
    { toFun := fun q => ⟨H q, hHD q⟩
      continuous_toFun := hHc.subtype_mk _
      map_zero_left := fun t => Subtype.ext (hl₀ t).symm
      map_one_left := fun t => Subtype.ext (hl₁ t).symm
      prop' := fun u t ht => by
        refine Subtype.ext ?_
        rcases ht with rfl | rfl
        · show H (u, 0) = (l₀ 0 : ℂ)
          rw [l₀.source]
          simp [H, (ha.2.1 _).1, hb]
        · show H (u, 1) = (l₀ 1 : ℂ)
          rw [l₀.target]
          norm_num [H, hb] }⟩
  have hγl' : Path.Homotopic.Quotient.mk γl =
      Path.Homotopic.Quotient.mk ((A.symm.trans δ₀).trans A) :=
    (MulOpposite.op_injective hcl).symm
  have hφl : φ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) =
      e₁ (ReducedFreeGroup.deleteWord (Fin.last m) g) := by
    rw [hg]
    refine congrArg MulOpposite.op ?_
    show FundamentalGroup.mapOfEq f hfb _ = _
    rw [FundamentalGroup.mapOfEq_apply]
    refine (show Path.Homotopic.Quotient.mk l₁ = _ from ?_)
    rw [← Path.Homotopic.Quotient.eq.2 hhom]
    simp only [l₀, Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans, hγl',
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  -- the free group
  have hmem := Subgroup.mem_map_of_mem φ hw
  rw [Subgroup.map_lowerCentralSeries] at hmem
  have hmem' := Subgroup.lowerCentralSeries_mono m (le_top : Subgroup.map φ _ ≤ ⊤) hmem
  rw [map_mul, map_inv, hφw, hφl, ← map_inv, ← map_mul] at hmem'
  have hbij := Plane.bijective_of_isMeridianHom ha' he₁
  have hmem'' : (ReducedFreeGroup.deleteWord (Fin.last m) w)⁻¹ *
      ReducedFreeGroup.deleteWord (Fin.last m) g ∈
        (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries m := by
    have htop : Subgroup.map e₁ ((⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries m) =
        (⊤ : Subgroup _).lowerCentralSeries m := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective e₁ hbij.2]
    obtain ⟨x, hx, hxe⟩ : e₁ ((ReducedFreeGroup.deleteWord (Fin.last m) w)⁻¹ *
        ReducedFreeGroup.deleteWord (Fin.last m) g) ∈
          Subgroup.map e₁ ((⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries m) := by
      rw [htop]
      exact hmem'
    rwa [← hbij.1 hxe]
  have hmk : ReducedFreeGroup.mk _ (ReducedFreeGroup.deleteWord (Fin.last m) w) =
      ReducedFreeGroup.mk _ (ReducedFreeGroup.deleteWord (Fin.last m) g) := by
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).2
      (FreeGroup.lowerCentralSeries_le_reducedRelators (Fintype.card_fin m).le hmem'')
  exact (ReducedFreeGroup.mk_deleteWord_eq_iff (Fin.last m)).1 hmk J hJ hJm

end DiscStringLink

end
