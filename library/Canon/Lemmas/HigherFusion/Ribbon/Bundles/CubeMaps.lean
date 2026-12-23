import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified

/-!
# Constructible bundles along maps of the unzipped simplices

Over the strata the simplex is unzipped to cubes.  A constructible bundle over the simplex pulls
back along smooth maps of these cubes that fit together on the faces and may depend on parameters.
The total space of the pull-back is the pull-back of the total space.

## Main definitions

* `HigherFusion.WalledBundle.IsCubeMap`: such maps of the cubes.
* `HigherFusion.WalledBundle.along`: the pull-back.
* `HigherFusion.WalledBundle.totalAlong`: the map of the total spaces.

## Main results

* `HigherFusion.WalledBundle.isClosedEmbedding_totalAlong`,
  `HigherFusion.WalledBundle.range_totalAlong`: the total space of a pull-back.
-/

open Set Topology

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube IsSmooth)
open Region (face lower_mem_face)

variable {P Q : ParameterSpace} {m n : ℕ}

/-- Smooth maps of the products of the parameters with the cubes over the strata, over the map `θ`
of the strata.  They preserve the faces and the parts over the strata, and over a face they are
given by the map over the lower stratum. -/
structure IsCubeMap (θ : Fin (m + 1) →o Fin (n + 1))
    (g : ∀ j : Fin (m + 1), (Q.prod (cube j)).Point → (P.prod (cube (θ j))).Point) : Prop where
  isSmooth : ∀ j, IsSmooth (g j)
  mapsTo_stratum : ∀ j, MapsTo (g j) (overStratum Q j) (overStratum P (θ j))
  mem_face : ∀ {i j : Fin (m + 1)} (_ : i ≤ j) {b : (Q.prod (cube j)).Point}, b.2 ∈ face i j →
    (g j b).2 ∈ face (θ i) (θ j)
  map_lower : ∀ {i j : Fin (m + 1)} (h : i ≤ j) {b : (Q.prod (cube j)).Point}, b.2 ∈ face i j →
    g i (b.1, Region.lower h b.2) = ((g j b).1, Region.lower (θ.monotone h) (g j b).2)

variable {θ : Fin (m + 1) →o Fin (n + 1)}
  {g : ∀ j : Fin (m + 1), (Q.prod (cube j)).Point → (P.prod (cube (θ j))).Point}

/-- They preserve the cubes. -/
theorem IsCubeMap.mapsTo (hg : IsCubeMap θ g) (j : Fin (m + 1)) :
    MapsTo (g j) (overCube Q j) (overCube P (θ j)) :=
  fun _ hb => (hg.mem_face le_rfl ⟨hb, fun h => absurd h (lt_irrefl _)⟩).1

/-- The points over a face of the pull-back of an unzip. -/
def alongSet (X : WalledBundle P n) (θ : Fin (m + 1) →o Fin (n + 1))
    (g : ∀ j : Fin (m + 1), (Q.prod (cube j)).Point → (P.prod (cube (θ j))).Point)
    (i j : Fin (m + 1)) : Set ((Q.prod (cube j)).Points (X.unzip (θ j)).dim) :=
  {w ∈ ((X.unzip (θ j)).pull (g j)).space | w.2 ∈ {b | b.2 ∈ face i j}}

/-- The pull-back of a constructible bundle along smooth maps of the cubes. -/
abbrev along (X : WalledBundle P n) (hg : IsCubeMap θ g) : WalledBundle Q m where
  unzip j := ((X.unzip (θ j)).pull (g j)).inter {w | w.2 ∈ overCube Q j}
  link i j h := (X.alongSet θ g i j).indicator fun w =>
    X.link (θ i) (θ j) (θ.monotone h) (w.1, g j w.2)
  isManifold j := by
    have h := ((X.isManifold (θ j)).pull (hg.isSmooth j)).over (overCube Q j)
    exact (congrArg _ (inter_eq_right.2 (hg.mapsTo j))).mp h
  isFibreBundle j := ((X.isFibreBundle (θ j)).pull (hg.isSmooth j)).inter
    (hg.mapsTo_stratum j) fun w _ hw k => Ioc_subset_Icc_self (hw k)
  isLinkMap i j h := ((X.isLinkMap (θ i) (θ j) (θ.monotone h)).pullOn
    (R := Q.prod (cube j)) (R' := Q.prod (cube i)) (g' := g i) (σ := Prod.map id (Region.lower h))
    (hg.isSmooth j) (fun b hb => ⟨hg.mem_face h hb, hg.map_lower h hb⟩)
      (X.isManifold (θ j)).subset).over (fun _ hb => hb.1) fun _ hb => (lower_mem_face h hb).1
  refl j w hw := by
    have hw' : w ∈ X.alongSet θ g j j := ⟨hw.1, hw.2, fun h => absurd h (lt_irrefl _)⟩
    exact (indicator_of_mem hw' _).trans (X.refl (θ j) _ hw.1)
  trans i j k h h' w hw hi hj := by
    have hjk : w ∈ X.alongSet θ g j k := ⟨hw.1, hj⟩
    have hik : w ∈ X.alongSet θ g i k := ⟨hw.1, hi⟩
    have e := hg.map_lower h' (b := w.2) hj
    have hl := (X.isLinkMap (θ j) (θ k) (θ.monotone h')).mapsTo (w.1, g k w.2) hw.1
      (hg.mem_face h' hj)
    have hij : (X.link (θ j) (θ k) (θ.monotone h') (w.1, g k w.2), w.2.1, Region.lower h' w.2.2) ∈
        X.alongSet θ g i j := ⟨(congrArg (fun b => (_, b) ∈ (X.unzip (θ j)).space) e).mpr hl,
      lower_mem_face h' hi⟩
    have H := X.trans _ _ _ (θ.monotone h) (θ.monotone h') (w.1, g k w.2) hw.1
      (hg.mem_face (h.trans h') hi) (hg.mem_face h' hj)
    simp only [indicator_of_mem hjk, indicator_of_mem hik, indicator_of_mem hij, e]
    exact H

variable (X : WalledBundle P n) (hg : IsCubeMap θ g) {i j : Fin (m + 1)}

/-- The link maps of a pull-back. -/
theorem along_of_mem (h : i ≤ j) {w : (Q.prod (cube j)).Points (X.unzip (θ j)).dim}
    (hw : w ∈ X.alongSet θ g i j) :
    (X.along hg).link i j h w = X.link (θ i) (θ j) (θ.monotone h) (w.1, g j w.2) :=
  indicator_of_mem hw fun w => X.link (θ i) (θ j) (θ.monotone h) (w.1, g j w.2)

/-- The point of an unzip under a point of the unzip of a pull-back. -/
def pointAlong (x : ((X.along hg).unzip j).space) : (X.unzip (θ j)).space :=
  ⟨(x.1.1, g j x.1.2), x.2.1⟩

/-- The map of the total space of a pull-back. -/
def totalAlong (z : (X.along hg).TotalSpace) : X.TotalSpace :=
  totalPoint (X.pointAlong hg (j := z.1) ⟨z.2.1, z.2.2.1⟩)
    (hg.mapsTo_stratum z.1 (x := z.2.1.2) z.2.2.2)

/-- The map of the total space on the unzips. -/
theorem totalAlong_toTotal (x : ((X.along hg).unzip j).space) :
    X.totalAlong hg (toTotal x) = toTotal (X.pointAlong hg x) := by
  obtain ⟨i, h, hu⟩ := exists_toUnzip x
  have h' : X.pointAlong hg x ∈ X.overFace (θ i) (θ j) := ⟨θ.monotone h.1, hg.mem_face h.1 h.2⟩
  have e : X.toUnzip (θ i) (θ j) ⟨X.pointAlong hg x, h'⟩ =
      X.pointAlong hg ((X.along hg).toUnzip i j ⟨x, h⟩) :=
    Subtype.ext (Prod.ext (X.along_of_mem hg h.1 ⟨x.2.1, h.2⟩).symm (hg.map_lower h.1 h.2).symm)
  have H : ∀ (y : (X.unzip (θ i)).space) (hy : ∀ k, y.1.2.2 k ∈ Ioc 0 1),
      y = X.pointAlong hg ((X.along hg).toUnzip i j ⟨x, h⟩) →
        X.totalAlong hg (totalPoint _ hu) = totalPoint y hy := by
    rintro _ _ rfl
    rfl
  rw [toTotal_eq h hu, toTotal_eq h' (e ▸ hg.mapsTo_stratum i hu)]
  exact H _ _ e

/-- The point of an unzip depends continuously on that of the pull-back. -/
theorem continuous_pointAlong : Continuous (X.pointAlong hg (j := j)) :=
  Continuous.subtype_mk (Continuous.prodMk (by fun_prop)
    ((hg.isSmooth j).continuous.comp' (by fun_prop))) _

/-- The map of the total space is continuous. -/
theorem continuous_totalAlong : Continuous (X.totalAlong hg) := by
  refine continuous_totalSpace_iff.2 fun j => ?_
  simp only [totalAlong_toTotal]
  exact continuous_toTotal.comp' (X.continuous_pointAlong hg)

/-- The total space of a pull-back is closed in the product of the total space with the parameters
and the simplex. -/
theorem isClosedEmbedding_totalAlong :
    IsClosedEmbedding fun z => (X.totalAlong hg z, base z) := by
  have hc := (X.continuous_totalAlong hg).prodMk continuous_base
  have hu (j : Fin (m + 1)) : CompactSpace {u : Fin j → ℝ // ∀ i, u i ∈ Icc 0 1} :=
    isCompact_iff_compactSpace.1 (isCompact_pi_infinite fun _ => isCompact_Icc)
  have := P.t2Space
  have hp : IsProperMap fun z => (X.totalAlong hg z, base z) := by
    refine isProperMap_of_comp_of_surj (continuous_sigma fun j => continuous_toTotal) hc
      (f := fun z : Σ j, ((X.along hg).unzip j).space => toTotal z.2)
        ((isProperMap_sigma_iff (q := fun _ x => (X.totalAlong hg (toTotal x),
          base (toTotal x)))).2 fun j => ?_) fun z => ?_
    · simp only [totalAlong_toTotal, base_toTotal]
      let r (x : ((X.along hg).unzip j).space) : (X.unzip (θ j)).space ×
          Q.Point × {u : Fin j → ℝ // ∀ i, u i ∈ Icc 0 1} :=
        (X.pointAlong hg x, x.1.2.1, ⟨x.1.2.2, x.2.2⟩)
      have hr : IsClosedEmbedding r := by
        refine ⟨.of_comp ((X.continuous_pointAlong hg).prodMk ?_)
          (g := fun p => (p.1.1.1, p.2.1, p.2.2.1)) (by fun_prop) IsEmbedding.subtypeVal,
            ?_⟩
        · exact Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)
        · have h : range r = {p | p.1.1.2 = g j (p.2.1, p.2.2.1)} := by
            refine Set.ext fun p => ⟨?_, fun h => ?_⟩
            · rintro ⟨x, rfl⟩
              rfl
            · have hp : (p.1.1.1, g j (p.2.1, p.2.2.1)) ∈ (X.unzip (θ j)).space :=
                (congrArg (fun b => (p.1.1.1, b) ∈ (X.unzip (θ j)).space) h).mp p.1.2
              exact ⟨⟨(p.1.1.1, p.2.1, p.2.2.1), hp, p.2.2.2⟩,
                Prod.ext (Subtype.ext (Prod.ext rfl h.symm)) rfl⟩
          rw [h]
          exact isClosed_eq (by fun_prop) ((hg.isSmooth j).continuous.comp' (by fun_prop))
      exact ((X.isProperMap_toTotal (θ j)).prodMap (isProperMap_id.prodMap
        (Region.continuous_simplexPoint j).isProperMap)).comp hr.isProperMap
    · obtain ⟨j, x, h⟩ := exists_toTotal_eq z
      exact ⟨⟨j, x⟩, h⟩
  refine .of_continuous_injective_isClosedMap hc (fun ⟨j, w, hw⟩ ⟨j', w', hw'⟩ h => ?_)
    hp.isClosedMap
  have hb := congrArg Prod.snd h
  obtain rfl : j = j' := Region.eq_of_mem_stratum (Region.cubeStratum j ⟨w.2.2, hw.2⟩).2
    ((congrArg (fun b => b.2 ∈ Region.stratum j') hb).mpr
      (Region.cubeStratum j' ⟨w'.2.2, hw'.2⟩).2)
  have h2 := (Region.cubeStratum j).injective (a₁ := ⟨w.2.2, hw.2⟩) (a₂ := ⟨w'.2.2, hw'.2⟩)
    (Subtype.ext (congrArg Prod.snd hb))
  have h1 := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
  exact congrArg (Sigma.mk j) (Subtype.ext (Prod.ext (congrArg (fun y => y.1.1) h1)
    (Prod.ext (congrArg Prod.fst hb :) (congrArg Subtype.val h2))))

/-- The total space of a pull-back consists of the points over the image of the simplex under the
map `f` of the simplices that is given by the maps of the cubes. -/
theorem range_totalAlong {f : Q.Point × stdSimplex ℝ (Fin (m + 1)) →
      P.Point × stdSimplex ℝ (Fin (n + 1))}
    (hf : ∀ (j : Fin (m + 1)) (q : Q.Point) (u : {u : Fin j → ℝ // ∀ k, u k ∈ Ioc 0 1}),
      f (q, (Region.cubeStratum j u).1) = ((g j (q, u)).1,
        (Region.cubeStratum (θ j) ⟨(g j (q, u)).2, hg.mapsTo_stratum j (x := (q, u)) u.2⟩).1)) :
    range (fun z => (X.totalAlong hg z, base z)) = {p | base p.1 = f p.2} := by
  refine Set.ext fun p => ⟨?_, fun h => ?_⟩
  · rintro ⟨z, rfl⟩
    exact (hf z.1 z.2.1.2.1 ⟨z.2.1.2.2, z.2.2.2⟩).symm
  · obtain ⟨x, q, s⟩ := p
    obtain ⟨j, hj⟩ : ∃ j, s ∈ Region.stratum j := ⟨_, last_eq_iff.1 rfl⟩
    obtain ⟨u, hu⟩ := (Region.cubeStratum j).surjective ⟨s, hj⟩
    obtain rfl := congrArg Subtype.val hu
    have h := h.trans (hf j q u)
    obtain ⟨w, rfl⟩ := range_ofStratum.ge ((congrArg (fun b => b.2 ∈ Region.stratum (θ j)) h).mpr
      (Subtype.prop _))
    have h1 : w.1.2.1 = (g j (q, u)).1 := (congrArg Prod.fst h :)
    have hw : w.1.2 = g j (q, u) := Prod.ext h1 (congrArg Subtype.val
      ((Region.cubeStratum (θ j)).injective (Subtype.ext (congrArg Prod.snd h))))
    have hw' : (w.1.1, g j (q, u)) ∈ (X.unzip (θ j)).space := hw ▸ w.2.1
    exact ⟨⟨j, (w.1.1, q, u.1), ⟨hw', fun k => Ioc_subset_Icc_self (u.2 k)⟩, u.2⟩, Prod.ext
      (congrArg (Sigma.mk (θ j)) (Subtype.ext (Prod.ext rfl hw.symm))) rfl⟩

end HigherFusion.WalledBundle

end
