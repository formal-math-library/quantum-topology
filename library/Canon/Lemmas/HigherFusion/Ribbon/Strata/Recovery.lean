import Canon.Lemmas.HigherFusion.Ribbon.Strata.Isomorphisms

/-!
# The total space determines the resolutions and the link maps

The total space of a bundle over the simplex contains the product of every stratum with its fibre.
The resolution of the stratum consists of the points over the closed cube at which this product has
a limit in the total space, and the link maps give the limits.  So bundles with the same fibres and
the same homotopies of frames are equal if their total spaces are homeomorphic by the identity.

## Main definitions

* `HigherFusion.Region.SimplexBundle.openPoint`: the points of the total space over a stratum.

## Main results

* `HigherFusion.Region.SimplexBundle.mem_iff_exists_tendsto`: the points of the resolutions.
* `HigherFusion.Region.SimplexBundle.eq_of_homeomorph`: the total space determines the bundle.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.Region.SimplexBundle

open ParameterSpace (cube)

variable {P : ParameterSpace} {n : ℕ} {B C : SimplexBundle P n} {j : Fin (n + 1)}

variable (B) in
/-- The product of a fibre with the open part of the cube over its stratum. -/
abbrev OpenPart (j : Fin (n + 1)) : Type :=
  {x : (P.prod (cube j)).Space // (x.1, x.2.1) ∈ (B.fibre j).space ∧ ∀ k, x.2.2 k ∈ Ioc 0 1}

/-- A point over the stratum `j` as a point of the total space. -/
def openPoint (x : B.OpenPart j) : B.TotalSpace := ⟨j, x⟩

/-- A point over the stratum `j` as a point of the resolution. -/
def openResolution (x : B.OpenPart j) : B.U j := ⟨x, B.generic j x x.2.1 x.2.2⟩

/-- The resolution leads to the total space. -/
theorem toTotal_openResolution (x : B.OpenPart j) : toTotal (openResolution x) = openPoint x :=
  toTotal_eq_totalPoint (x := openResolution x) x.2.2

/-- Every point over the closed cube is near points over the open part. -/
theorem neBot_comap_openPart {x : (P.prod (cube j)).Space} (hx : (x.1, x.2.1) ∈ (B.fibre j).space)
    (hu : ∀ k, x.2.2 k ∈ Icc 0 1) : (comap (Subtype.val : B.OpenPart j → _) (𝓝 x)).NeBot := by
  let y : ℝ → (P.prod (cube j)).Space := fun ε => (x.1, x.2.1, fun k => max (x.2.2 k) ε)
  have hy : Continuous y := continuous_const.prodMk (continuous_const.prodMk
    (continuous_pi fun k => continuous_const.max continuous_id))
  have h0 : Tendsto y (𝓝[>] 0) (𝓝 x) := (hy.tendsto' 0 x (Prod.ext rfl (Prod.ext rfl
    (funext fun k => max_eq_left (hu k).1)))).mono_left nhdsWithin_le_nhds
  refine comap_neBot fun t ht => ?_
  have ht' : ∀ᶠ ε in 𝓝[>] 0, y ε ∈ t := h0 ht
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨ε, h, h'⟩ := (ht'.and h1).exists
  exact ⟨⟨y ε, hx, fun k => ⟨h'.1.trans_le (le_max_right _ _), max_le (hu k).2 h'.2⟩⟩, h⟩

/-- **The resolution of a stratum consists of the points at which the stratum has a limit in the
total space.** -/
theorem mem_iff_exists_tendsto (hB : IsProperMap (toTotal : B.U j → B.TotalSpace))
    {x : (P.prod (cube j)).Space} (hx : (x.1, x.2.1) ∈ (B.fibre j).space)
    (hu : ∀ k, x.2.2 k ∈ Icc 0 1) :
    x ∈ B.U j ↔ ∃ z, Tendsto (openPoint : B.OpenPart j → _) (comap Subtype.val (𝓝 x)) (𝓝 z) := by
  refine ⟨fun h => ⟨toTotal ⟨x, h⟩, ?_⟩, fun ⟨z, hz⟩ => ?_⟩
  · have hι : Tendsto (openResolution : B.OpenPart j → _) (comap Subtype.val (𝓝 x)) (𝓝 ⟨x, h⟩) :=
      tendsto_subtype_rng.2 tendsto_comap
    exact ((continuous_toTotal.tendsto _).comp hι).congr toTotal_openResolution
  · have := neBot_comap_openPart (B := B) hx hu
    have := P.t2Space
    let 𝒰 : Ultrafilter (B.OpenPart j) := .of (comap Subtype.val (𝓝 x))
    have h𝒰 : (𝒰 : Filter (B.OpenPart j)) ≤ comap Subtype.val (𝓝 x) := Ultrafilter.of_le _
    obtain ⟨y, -, hy⟩ := (isProperMap_iff_ultrafilter.1 hB).2 (𝒰 := 𝒰.map openResolution) (y := z)
      (tendsto_map'_iff.2 ((hz.mono_left h𝒰).congr fun y => (toTotal_openResolution y).symm))
    have hy : Tendsto openResolution 𝒰 (𝓝 y) := hy
    exact tendsto_nhds_unique ((continuous_subtype_val.tendsto y).comp hy)
      (tendsto_comap.mono_left h𝒰) ▸ y.2

/-- A continuous map of total spaces that is the identity over the strata takes resolutions to
resolutions. -/
theorem subset_of_continuous (hF : B.fibre = C.fibre)
    (hC : IsProperMap (toTotal : C.U j → C.TotalSpace)) {φ : B.TotalSpace → C.TotalSpace}
    (hφ : Continuous φ)
    (h : ∀ j x hx hx', φ (openPoint (j := j) ⟨x, hx⟩) = openPoint (j := j) ⟨x, hx'⟩) :
    B.U j ⊆ C.U j := by
  intro x hx
  have hx' := B.subset j x hx
  refine (mem_iff_exists_tendsto hC (hF ▸ hx'.1) hx'.2).2 ⟨φ (toTotal ⟨x, hx⟩), ?_⟩
  have hy : ∀ y : C.OpenPart j, (y.1.1, y.1.2.1) ∈ (B.fibre j).space := fun y =>
    (congrFun hF j).symm ▸ y.2.1
  let ι : C.OpenPart j → B.U j := fun y => openResolution ⟨y, hy y, y.2.2⟩
  have hι : Tendsto ι (comap Subtype.val (𝓝 x)) (𝓝 ⟨x, hx⟩) := tendsto_subtype_rng.2 tendsto_comap
  refine (((hφ.comp' continuous_toTotal).tendsto _).comp hι).congr fun y => ?_
  exact (congrArg φ (toTotal_openResolution _)).trans (h j y _ y.2)

/-- **The total space determines the bundle**: bundles with the same fibres and the same homotopies
of frames are equal if their total spaces are homeomorphic by the identity over the strata. -/
theorem eq_of_homeomorph (hB : ∀ j, IsProperMap (toTotal : B.U j → B.TotalSpace))
    (hC : ∀ j, IsProperMap (toTotal : C.U j → C.TotalSpace)) (hF : B.fibre = C.fibre)
    (hH : B.frame = C.frame) (φ : B.TotalSpace ≃ₜ C.TotalSpace)
    (h : ∀ j x hx hx', φ (openPoint (j := j) ⟨x, hx⟩) = openPoint (j := j) ⟨x, hx'⟩) : B = C := by
  have := P.t2Space
  have := t2Space_of_isProperMap hC exists_toTotal_eq
  have hU : B.U = C.U := funext fun j => Subset.antisymm
    (subset_of_continuous hF (hC j) φ.continuous h)
    (subset_of_continuous hF.symm (hB j) φ.symm.continuous
      fun j x hx hx' => φ.symm_apply_eq.2 (h j x hx' hx).symm)
  have hf : ∀ j, IsFramedMap (resolved (B.fibre j) (B.U j)) (resolved (C.fibre j) (C.U j)) (B.U j)
      ((B.U j).indicator Prod.fst) ((B.U j).indicator fun _ _ => 1) := fun j => by
    rw [← hF, ← hU]
    have e : (resolved (B.fibre j) (B.U j)).space = B.U j :=
      inter_eq_right.2 fun x hx => (B.subset j x hx).1
    have H := Map.isFramedMap_id (resolved (B.fibre j) (B.U j))
    rwa [e] at H
  refine ext_of_mem hF hU fun i j hij x hx hi => ⟨?_, by rw [hH]⟩
  have hφ : Continuous (totalMap hf) := φ.continuous.congr fun ⟨j, x, hx⟩ => by
    have hx' := B.generic j x hx.1 hx.2
    refine (h j x hx (hF ▸ hx)).trans (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
    exact Prod.ext (indicator_of_mem hx' Prod.fst).symm rfl
  have key := (continuous_totalMap_iff hf).1 hφ i j hij x hx hi
  rw [show ((B.U j).indicator Prod.fst x, x.2) = x from
    Prod.ext (indicator_of_mem hx Prod.fst) rfl] at key
  exact (key.trans (indicator_of_mem (B.toLower_mem hij hx hi) Prod.fst)).symm

end HigherFusion.Region.SimplexBundle

end
