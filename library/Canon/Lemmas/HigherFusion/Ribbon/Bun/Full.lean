import Canon.Lemmas.HigherFusion.Ribbon.Bun.Lifts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalChains

/-!
# Isomorphisms of total spaces are isomorphisms of the resolutions

The unzips of a resolved bundle are subsets of spaces `ℝ^k`, and they map smoothly to the total
space.  So a smooth map of two total spaces lifts to smooth maps of the unzips.

## Main results

* `HigherFusion.WalledBundle.exists_isSmoothMap_lift`: the lifts.
* `HigherFusion.WalledBundle.Chain.existsUnique_total_eq`: the isomorphisms of the total spaces are
  those of the resolutions.
-/

open Set

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube simplex)

variable {P : ParameterSpace} {l n q : ℕ} {X Y : WalledBundle P n}

/-- **Smooth maps of total spaces are given by smooth maps of the unzips.** -/
theorem exists_isSmoothMap_lift [FiniteDimensional ℝ P.Vec] {f : P.Places n → Place}
    (hf : X.smoothSpace.IsSmoothMap Y.smoothSpace f) :
    ∃ (h : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (X.unzip j).dim → Fin (Y.unzip j).dim → ℝ)
      (hh : ∀ j, (X.unzip j).IsSmoothMap (Y.unzip j) id (overCube P j) (h j)),
      Continuous (totalMap hh) ∧
        ∀ z, toPlaces (totalMap hh z) = ((toPlaces z).1, f (toPlaces z)) := by
  have e : X.smoothSpace.inter univ = X.smoothSpace :=
    SmoothSpace.ext (inter_univ _) (inter_univ _) (funext₂ fun _ _ =>
      Set.ext fun _ => and_iff_left fun _ _ => mem_univ _)
  rw [← e] at hf
  choose g hg hgf using exists_isSmoothOn_lift (fun _ _ _ _ _ _ _ => Filter.univ_mem) hf
  classical
  let h (j : Fin (n + 1)) : (P.prod (cube j)).Points (X.unzip j).dim → Fin (Y.unzip j).dim → ℝ :=
    (X.unzip j).space.indicator (g j)
  have hw {j : Fin (n + 1)} (x : (X.unzip j).space) : h j x = g j x := indicator_of_mem x.2 _
  have hh (j : Fin (n + 1)) : (X.unzip j).IsSmoothMap (Y.unzip j) id (overCube P j) (h j) := by
    refine ⟨fun w hw => indicator_of_notMem (fun h => hw ⟨h, mem_overCube h⟩) _, fun w hw' _ => ?_,
      fun w hw' _ => ?_, ?_⟩
    · obtain ⟨h₁, -, -⟩ := hgf j ⟨w, hw'⟩ (mem_univ _)
      exact (congrArg (fun y => (y, w.2) ∈ (Y.unzip j).space) (hw ⟨w, hw'⟩)).mpr h₁
    · have hs := (X.isManifold j).subset hw'
      obtain ⟨h₁, -, h₂⟩ := hgf j ⟨w, hs⟩ (mem_univ _)
      exact (congrArg (fun y => (y, w.2) ∈ (Y.unzip j).wall) (hw ⟨w, hs⟩)).mpr (h₂ hw')
    · exact ((hg j).contDiffOn.mono fun v hv => ⟨hv.1, mem_univ _⟩).congr fun v hv => hw ⟨_, hv.1⟩
  have key (j : Fin (n + 1)) (x : (X.unzip j).space) : toPlaces (toTotal (unzipMap hh j x)) =
      ((toPlaces (toTotal x)).1, f (toPlaces (toTotal x))) := by
    obtain ⟨h₁, h₂, -⟩ := hgf j x (mem_univ _)
    rw [← h₂]
    exact congrArg (fun y => toPlaces (toTotal y)) (Subtype.ext (Prod.ext (hw x) rfl))
  have ht (z : X.TotalSpace) : toPlaces (totalMap hh z) = ((toPlaces z).1, f (toPlaces z)) := by
    let x : (X.unzip z.1).space := ⟨z.2, z.2.2.1⟩
    have h₁ : toTotal x = z := toTotal_eq_totalPoint z.2.2.2
    have h₂ : toTotal (unzipMap hh z.1 x) = totalMap hh z := toTotal_eq_totalPoint z.2.2.2
    rw [← h₂, key, h₁]
  refine ⟨h, hh, continuous_totalSpace_iff.2 fun j => ?_, ht⟩
  simp only [toPlaces_injective ((ht _).trans (key j _).symm)]
  exact continuous_toTotal.comp' (continuous_unzipMap hh j)

namespace Chain

/-- A chain of isomorphisms is determined by its bundles and the maps of their total spaces. -/
theorem eq_of_placeMap_eq {c c' : Chain P q n} (hb : c.bundle = c'.bundle)
    (h : c.placeMap = c'.placeMap) : c = c' := by
  have h₁ := c.placeMap_toPlaces
  have h₂ := c'.placeMap_toPlaces
  rw [h] at h₁
  obtain ⟨bundle, iso, hc, hr, ht, hl⟩ := c
  obtain ⟨bundle', iso', hc', hr', ht', hl'⟩ := c'
  obtain rfl : bundle = bundle' := hb
  refine Chain.ext rfl (heq_of_eq (funext₂ fun a b => funext₂ fun j w => ?_))
  have := P.t2Space
  by_cases hw : w ∈ ((bundle a).unzip j).space
  · exact congrArg (fun y => y.1.1) (eq_of_stratum (continuous_unzipMap (hc a b) j)
      (continuous_unzipMap (hc' a b) j) (fun x hx => Subtype.ext (congrArg (fun z => z.1)
        (eq_of_heq (Sigma.mk.inj (toPlaces_injective ((h₁ a b (totalPoint x hx)).symm.trans
          (h₂ a b (totalPoint x hx))))).2))) ⟨w, hw⟩)
  · exact ((hc a b j).eq_zero w fun h => hw h.1).trans ((hc' a b j).eq_zero w fun h => hw h.1).symm

/-- **The isomorphisms of the total spaces are those of the resolutions.** -/
theorem existsUnique_total_eq (B : Fin (q + 1) → WalledBundle (simplex l) n)
    (h : ∀ a, (B a).HasConstructibleLinks) (c : SmoothSpace.Chain (simplex l) q n)
    (hc : ∀ a, c.bundle a = (B a).smoothSpace) :
    ∃! d : {d : Chain (simplex l) q n // d.bundle = B},
      d.1.total (fun a => (congrFun d.2 a).symm ▸ h a) = c := by
  have hf (a b) : (B a).smoothSpace.IsSmoothMap (B b).smoothSpace (c.iso a b) :=
    hc a ▸ hc b ▸ c.isSmoothMap a b
  choose g hg hgc hgt using fun a b => exists_isSmoothMap_lift (hf a b)
  have hs {a} (z : (B a).TotalSpace) : toPlaces z ∈ (c.bundle a).space := hc a ▸ ⟨z, rfl⟩
  have hr (a) (z : (B a).TotalSpace) : totalMap (hg a a) z = z :=
    toPlaces_injective ((hgt a a z).trans (Prod.ext rfl (c.refl a _ (hs z))))
  have ht (a b d) (z : (B a).TotalSpace) :
      totalMap (hg b d) (totalMap (hg a b) z) = totalMap (hg a d) z := by
    refine toPlaces_injective ?_
    rw [hgt, hgt, hgt]
    exact Prod.ext rfl (c.trans a b d _ (hs z))
  obtain ⟨h₁, h₂, h₃⟩ := (laws_iff_exists_homeomorph hg).2 ⟨fun a b =>
    ⟨⟨totalMap (hg a b), totalMap (hg b a), fun z => (ht a b a z).trans (hr a z),
      fun z => (ht b a b z).trans (hr b z)⟩, hgc a b, hgc b a⟩, hr, ht, fun _ _ _ => ⟨rfl, rfl⟩⟩
  let d : Chain (simplex l) q n := ⟨B, g, hg, h₁, h₂, h₃⟩
  have hd : d.total h = c := by
    refine SmoothSpace.Chain.ext (funext fun a => (hc a).symm) ?_
    refine funext fun a => funext fun b => funext fun x => ?_
    by_cases hx : ∃ z : (B a).TotalSpace, toPlaces z = x
    · obtain ⟨z, rfl⟩ := hx
      exact (Prod.mk.inj ((d.placeMap_toPlaces a b z).trans (hgt a b z))).2
    · exact (dif_neg hx).trans ((hf a b).eq_default x hx).symm
  exact ⟨⟨d, rfl⟩, hd, fun d' hd' => Subtype.ext (eq_of_placeMap_eq d'.2
    (congrArg SmoothSpace.Chain.iso (hd'.trans hd.symm)))⟩

end Chain

end HigherFusion.WalledBundle

end
