import Canon.Lemmas.HigherFusion.Ribbon.Regions.Proper
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators
import Canon.Lemmas.Topology.ProperPieces

/-!
# The total space of a bundle over the simplex

The total space of a bundle over the simplex consists of the fibres over the points of the strata.
Every resolution maps to it, a point to its image in the resolution of the stratum over which it
lies.  There is exactly one topology for which these maps are proper, the quotient topology.

## Main definitions

* `HigherFusion.Region.SimplexBundle.TotalSpace`: the total space.
* `HigherFusion.Region.SimplexBundle.toTotal`: the maps of the resolutions.

## Main results

* `HigherFusion.Region.SimplexBundle.isProperMap_toTotal`: they are proper.
* `HigherFusion.Region.SimplexBundle.eq_of_isProperMap`: they are so for no other topology.
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.Region.SimplexBundle

open ParameterSpace (cube)

variable {P : ParameterSpace} {n : ℕ} {B : SimplexBundle P n} {i j k : Fin (n + 1)}

variable (B) in
/-- The total space of a bundle over the simplex: over the stratum `j`, the part of the cube where
no coordinate is zero, it consists of the points of the fibre `j`. -/
def TotalSpace : Type :=
  Σ j : Fin (n + 1), {x : (P.prod (cube j)).Space // (x.1, x.2.1) ∈ (B.fibre j).space ∧
    ∀ k, x.2.2 k ∈ Ioc 0 1}

variable (B) in
/-- The part of the resolution `j` over the face towards the stratum `i`. -/
def overFace (i j : Fin (n + 1)) : Set (B.U j) := {x | i ≤ j ∧ x.1.2.2 ∈ face i j}

variable (B) in
/-- The image in the resolution `i` of a point over the face towards the stratum `i`. -/
def toResolution (i j : Fin (n + 1)) (x : B.overFace i j) : B.U i :=
  ⟨toLower x.2.1 x.1.1 (B.link i j x.2.1 x.1), B.toLower_mem x.2.1 x.1.2 x.2.2⟩

/-- The point of the total space of a point of a resolution that lies over the open cube. -/
def totalPoint (y : B.U i) (hy : ∀ k, y.1.2.2 k ∈ Ioc 0 1) : B.TotalSpace :=
  ⟨i, y.1, (B.subset i y y.2).1, hy⟩

/-- A point of a resolution has its image in the resolution of the stratum over which it lies. -/
theorem exists_toResolution (x : B.U j) :
    ∃ i, ∃ h : x ∈ B.overFace i j, ∀ k, (B.toResolution i j ⟨x, h⟩).1.2.2 k ∈ Ioc 0 1 := by
  have hx := (B.subset j x x.2).2
  obtain ⟨i, hi, hm⟩ := WellFounded.has_min (r := ((· < ·) : Fin (n + 1) → Fin (n + 1) → Prop))
    wellFounded_lt {i | x ∈ B.overFace i j} ⟨j, le_rfl, hx, fun h => absurd h (lt_irrefl _)⟩
  refine ⟨i, hi, fun k => ⟨lt_of_le_of_ne (hx _).1 fun h => ?_, (hx _).2⟩⟩
  refine hm ⟨k, k.2.trans i.2⟩ ⟨(Fin.mk_le_of_le_val k.2.le).trans hi.1, hx, fun _ => h.symm⟩ k.2

/-- The stratum over which a point lies is unique. -/
theorem eq_of_toResolution_mem {x : B.U j} {i i' : Fin (n + 1)} (h : x ∈ B.overFace i j)
    (h' : x ∈ B.overFace i' j) (hg : ∀ k, (B.toResolution i j ⟨x, h⟩).1.2.2 k ∈ Ioc 0 1)
    (hg' : ∀ k, (B.toResolution i' j ⟨x, h'⟩).1.2.2 k ∈ Ioc 0 1) : i = i' := by
  rcases lt_trichotomy i i' with hi | hi | hi
  · exact absurd (h.2.2 (lt_of_lt_of_le hi h'.1)) (ne_of_gt (hg' ⟨i, hi⟩).1)
  · exact hi
  · exact absurd (h'.2.2 (lt_of_lt_of_le hi h.1)) (ne_of_gt (hg ⟨i', hi⟩).1)

/-- The point of the total space under a point of a resolution. -/
def toTotal (x : B.U j) : B.TotalSpace :=
  totalPoint (B.toResolution _ j ⟨x, (exists_toResolution x).choose_spec.choose⟩)
    (exists_toResolution x).choose_spec.choose_spec

/-- The point of the total space under a point that lies over the stratum `i`. -/
theorem toTotal_eq {x : B.U j} {i : Fin (n + 1)} (h : x ∈ B.overFace i j)
    (hg : ∀ k, (B.toResolution i j ⟨x, h⟩).1.2.2 k ∈ Ioc 0 1) : toTotal x = totalPoint _ hg := by
  have H : ∀ (i' : Fin (n + 1)) (h' : x ∈ B.overFace i' j)
      (hg' : ∀ k, (B.toResolution i' j ⟨x, h'⟩).1.2.2 k ∈ Ioc 0 1),
        totalPoint _ hg' = totalPoint _ hg := by
    intro i' h' hg'
    obtain rfl := eq_of_toResolution_mem h' h hg' hg
    rfl
  exact H _ _ (exists_toResolution x).choose_spec.choose_spec

/-- Points of the resolutions and their images have the same point in the total space. -/
theorem toTotal_toResolution {x : B.U j} (h : x ∈ B.overFace i j) :
    toTotal (B.toResolution i j ⟨x, h⟩) = toTotal x := by
  obtain ⟨i', h', hg⟩ := exists_toResolution (B.toResolution i j ⟨x, h⟩)
  have hx : x ∈ B.overFace i' j := by
    refine ⟨h'.1.trans h.1, h.2.1, fun hi => ?_⟩
    rcases h'.1.lt_or_eq with hlt | rfl
    · exact h'.2.2 hlt
    · exact h.2.2 hi
  have e : B.toResolution i' i ⟨B.toResolution i j ⟨x, h⟩, h'⟩ = B.toResolution i' j ⟨x, hx⟩ :=
    Subtype.ext (Prod.ext (B.trans i' i j h'.1 h.1 x x.2 hx.2 h.2).1 rfl)
  rw [toTotal_eq h' hg]
  generalize B.toResolution i' i ⟨B.toResolution i j ⟨x, h⟩, h'⟩ = y at hg e
  subst e
  exact (toTotal_eq hx hg).symm

/-- Points of two resolutions have the same point in the total space if and only if they have the
same image in a third one. -/
theorem toTotal_eq_toTotal_iff {x : B.U j} {y : B.U k} : toTotal x = toTotal y ↔
    ∃ i, ∃ (hx : x ∈ B.overFace i j) (hy : y ∈ B.overFace i k),
      B.toResolution i j ⟨x, hx⟩ = B.toResolution i k ⟨y, hy⟩ := by
  refine ⟨fun h => ?_, fun ⟨i, hx, hy, h⟩ => ?_⟩
  · obtain ⟨i, hx, hgx⟩ := exists_toResolution x
    obtain ⟨i', hy, hgy⟩ := exists_toResolution y
    rw [toTotal_eq hx hgx, toTotal_eq hy hgy] at h
    obtain rfl : i = i' := congrArg Sigma.fst h
    exact ⟨i, hx, hy, Subtype.ext (Subtype.mk.inj (eq_of_heq (Sigma.mk.inj h).2))⟩
  · rw [← toTotal_toResolution hx, h, toTotal_toResolution hy]

/-- A point of a resolution over the open cube is a point of the total space. -/
theorem toTotal_eq_totalPoint {x : B.U j} (hx : ∀ k, x.1.2.2 k ∈ Ioc 0 1) :
    toTotal x = totalPoint x hx := by
  have h : x ∈ B.overFace j j := ⟨le_rfl, (B.subset j x x.2).2, fun h => absurd h (lt_irrefl _)⟩
  have e : B.toResolution j j ⟨x, h⟩ = x := Subtype.ext (Prod.ext (B.refl j x x.2).1 rfl)
  have H : ∀ (y : B.U j) (hy : ∀ k, y.1.2.2 k ∈ Ioc 0 1), y = x →
      totalPoint y hy = totalPoint x hx := by
    rintro _ _ rfl
    rfl
  exact (toTotal_eq h (e.symm ▸ hx)).trans (H _ _ e)

/-- Every point of the total space lies under a point of a resolution. -/
theorem exists_toTotal_eq (z : B.TotalSpace) : ∃ j, ∃ x : B.U j, toTotal x = z :=
  ⟨z.1, ⟨z.2, B.generic z.1 z.2 z.2.2.1 z.2.2.2⟩, toTotal_eq_totalPoint z.2.2.2⟩

/-- The faces of a resolution are closed. -/
theorem isClosed_overFace (i j : Fin (n + 1)) : IsClosed (B.overFace i j) := by
  by_cases h : i ≤ j
  · have hu : Continuous fun x : B.U j => x.1.2.2 := by fun_prop
    refine Eq.mpr (congrArg IsClosed (Set.ext fun x => ?_)) ((isClosed_face i j).preimage hu)
    exact and_iff_right h
  · exact Eq.mpr (congrArg IsClosed (Set.eq_empty_of_forall_notMem fun x hx => h hx.1))
      isClosed_empty

/-- The resolutions are locally compact if the fibres are. -/
theorem locallyCompactSpace_resolution [LocallyCompactSpace (B.fibre i).space] :
    LocallyCompactSpace (B.U i) := by
  obtain ⟨O, hO, h⟩ := (B.isFramedMap i i le_rfl).exists_isOpen
  let e : B.U i → (B.fibre i).space × (Fin i → ℝ) := fun x =>
    (⟨(x.1.1, x.1.2.1), (B.subset i x x.2).1⟩, x.1.2.2)
  let v : (B.fibre i).space × (Fin i → ℝ) → (P.prod (cube i)).Space := fun z =>
    (z.1.1.1, z.1.1.2, z.2)
  have he : Continuous e := by fun_prop
  have hv : Continuous v := by fun_prop
  have hC : IsClosed {z : (B.fibre i).space × (Fin i → ℝ) | ∀ k, z.2 k ∈ Icc (0 : ℝ) 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_Icc.preimage ((continuous_apply k).comp' continuous_snd)
  refine (IsInducing.of_comp he hv IsInducing.subtypeVal).locallyCompactSpace
    ⟨v ⁻¹' O, _, hO.preimage hv, hC, Set.ext fun z => ⟨?_, fun hz => ?_⟩⟩
  · rintro ⟨x, rfl⟩
    have hx := (B.subset i x x.2).2
    exact ⟨(h.le ⟨x.2, hx, fun h => absurd h (lt_irrefl _)⟩).1, hx⟩
  · have hz' := h.ge ⟨hz.1, z.1.2, hz.2, fun h => absurd h (lt_irrefl _)⟩
    exact ⟨⟨v z, hz'.1⟩, rfl⟩

/-- The map of a face of a resolution to a lower resolution is proper. -/
theorem isProperMap_toResolution [LocallyCompactSpace (B.fibre i).space]
    (hD : ∀ s : P.Point, ∃ V ∈ 𝓝 s, ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧
      ∀ x ∈ (B.fibre j).space, x.2 ∈ V → x.1 ∈ K) (hbox : (B.fibre j).box = univ) :
    IsProperMap (B.toResolution i j) := by
  by_cases h : i ≤ j
  swap
  · have : IsEmpty (B.overFace i j) := ⟨fun x => h x.2.1⟩
    exact isProperMap_iff_ultrafilter.2 ⟨continuous_of_const fun x => isEmptyElim x,
      fun 𝒰 => isEmptyElim (𝒰 : Filter (B.overFace i j)).nonempty_of_neBot.some⟩
  have := P.t2Space
  have := locallyCompactSpace_resolution (B := B) (i := i)
  let M : Region (P.prod (cube j)) := (resolved (B.fibre i) (B.U i)).pull (Prod.map id (lower h))
  let f : Map (resolved (B.fibre j) {x | x.2.2 ∈ face i j}) M := ⟨_, _, _, B.isFramedMap i j h⟩
  have hl : Continuous (lower h : (Fin j → ℝ) → _) := by
    exact continuous_pi fun k => continuous_apply _
  have hM : LocallyCompactSpace M.space := by
    let e : M.space → B.U i × (Fin j → ℝ) := fun x => (⟨toLower h x.1 x.1.1, x.2.2⟩, x.1.2.2)
    let v : B.U i × (Fin j → ℝ) → (P.prod (cube j)).Space := fun z => (z.1.1.1, z.1.1.2.1, z.2)
    have he : Continuous e := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
      exact (by fun_prop : Continuous fun x : M.space => x.1.1).prodMk
        ((by fun_prop : Continuous fun x : M.space => x.1.2.1).prodMk (hl.comp' (by fun_prop)))
    have hv : Continuous v := by fun_prop
    refine (IsInducing.of_comp he hv IsInducing.subtypeVal).locallyCompactSpace
      (IsClosed.isLocallyClosed (Eq.mpr (congrArg IsClosed (Set.ext fun z => ⟨?_, fun hz => ?_⟩))
        (isClosed_eq (f := fun z : B.U i × (Fin j → ℝ) => z.1.1.2.2) (g := fun z => lower h z.2)
          (by fun_prop) (by fun_prop))))
    · rintro ⟨x, rfl⟩
      rfl
    · have hz' : z.1.1 = toLower h (v z) z.1.1.1 := Prod.ext rfl (Prod.ext rfl hz)
      have hU : toLower h (v z) z.1.1.1 ∈ B.U i := (congrArg (· ∈ B.U i) hz').mp z.1.2
      exact ⟨⟨v z, (B.subset i z.1 z.1.2).1, hU⟩, Prod.ext (Subtype.ext hz'.symm) rfl⟩
  have hf := f.isProperMap_toTarget (fun s => by
    obtain ⟨V, hV, K, hK, hx⟩ := hD s.1
    exact ⟨Prod.fst ⁻¹' V, continuous_fst.continuousAt.preimage_mem_nhds hV, K, hK,
      fun x hxD hxV => hx _ hxD.1 hxV⟩) (eq_univ_of_forall fun x => hbox.ge (mem_univ (x.1, x.2.1)))
  let a : B.overFace i j → f.U := fun x => ⟨x.1.1, x.1.2, x.2.2⟩
  have ha : Continuous a := by fun_prop
  have hu : Continuous fun x : B.overFace i j => x.1.1.2.2 := by fun_prop
  have hr : Continuous (B.toResolution i j) := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_fst.comp' (continuous_subtype_val.comp' (hf.continuous.comp' ha))).prodMk
      ((by fun_prop : Continuous fun x : B.overFace i j => x.1.1.2.1).prodMk (hl.comp' hu))
  refine isProperMap_iff_ultrafilter.2 ⟨hr, fun 𝒰 y hy => ?_⟩
  obtain ⟨u, -, hu𝒰⟩ := (isCompact_univ_pi fun _ : Fin j =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds'
      (𝒰.map fun x : B.overFace i j => x.1.1.2.2) (mem_map.2 (univ_mem' fun x k _ => x.2.2.1 k))
  have hu𝒰 : Tendsto (fun x : B.overFace i j => x.1.1.2.2) 𝒰 (𝓝 u) := hu𝒰
  have hy := tendsto_subtype_rng.1 hy
  have e : (y.1.1, y.1.2.1, lower h u) = y.1 := Prod.ext rfl (Prod.ext rfl (tendsto_nhds_unique
    ((hl.tendsto u).comp hu𝒰) (((continuous_snd.comp' continuous_snd).tendsto _).comp hy)))
  let m : M.space := ⟨(y.1.1, y.1.2.1, u), (B.subset i y y.2).1, (congrArg (· ∈ B.U i) e).mpr y.2⟩
  obtain ⟨x, hx, hx𝒰⟩ := (isProperMap_iff_ultrafilter.1 hf).2 (𝒰 := 𝒰.map a) (y := m)
    (tendsto_map'_iff.2 (tendsto_subtype_rng.2 (((continuous_fst.tendsto _).comp hy).prodMk_nhds
      ((((continuous_fst.comp' continuous_snd).tendsto _).comp hy).prodMk_nhds hu𝒰))))
  have hx𝒰 : Tendsto a 𝒰 (𝓝 x) := hx𝒰
  refine ⟨⟨⟨x, x.2.1⟩, h, x.2.2⟩, Subtype.ext ?_, ?_⟩
  · exact (congrArg (fun z : M.space => toLower h z.1 z.1.1) hx).trans e
  · exact tendsto_id'.1 (tendsto_subtype_rng.2 (tendsto_subtype_rng.2
      ((continuous_subtype_val.tendsto x).comp hx𝒰)))

/-- The total space has the quotient topology of the resolutions. -/
instance : TopologicalSpace B.TotalSpace :=
  .coinduced (fun z : Σ j, B.U j => toTotal z.2) inferInstance

/-- A map of the total space is continuous if it is so on every resolution. -/
theorem continuous_totalSpace_iff {Y : Type*} [TopologicalSpace Y] {f : B.TotalSpace → Y} :
    Continuous f ↔ ∀ j, Continuous fun x : B.U j => f (toTotal x) :=
  continuous_coinduced_dom.trans continuous_sigma_iff

/-- A set of points of the total space is open if its part in every resolution is. -/
theorem isOpen_totalSpace_iff {S : Set B.TotalSpace} :
    IsOpen S ↔ ∀ j, IsOpen {x : B.U j | toTotal x ∈ S} :=
  isOpen_coinduced.trans isOpen_sigma_iff

/-- The resolutions map continuously to the total space. -/
theorem continuous_toTotal : Continuous (toTotal : B.U j → B.TotalSpace) :=
  continuous_totalSpace_iff.1 continuous_id j

/-- There is no other topology for which the resolutions map properly to the total space. -/
theorem eq_of_isProperMap {τ : TopologicalSpace B.TotalSpace}
    (h : ∀ j, @IsProperMap (B.U j) B.TotalSpace _ τ toTotal) :
    τ = instTopologicalSpaceTotalSpace :=
  eq_coinduced_of_isProperMap h exists_toTotal_eq

section

variable [∀ j, LocallyCompactSpace (B.fibre j).space]
  (hD : ∀ (j) (s : P.Point), ∃ V ∈ 𝓝 s, ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧
    ∀ x ∈ (B.fibre j).space, x.2 ∈ V → x.1 ∈ K) (hbox : ∀ j, (B.fibre j).box = univ)

include hD hbox

/-- **The resolutions map properly to the total space.** -/
theorem isProperMap_toTotal (j : Fin (n + 1)) : IsProperMap (toTotal : B.U j → B.TotalSpace) :=
  isProperMap_coinduced exists_toTotal_eq isClosed_overFace
    (fun _ j => isProperMap_toResolution (hD j) (hbox j)) (fun _ _ _ _ => toTotal_eq_toTotal_iff) j

/-- The total space is separated. -/
theorem t2Space_totalSpace : T2Space B.TotalSpace := by
  have := P.t2Space
  exact t2Space_of_isProperMap (isProperMap_toTotal hD hbox) exists_toTotal_eq

/-- The total space is locally compact. -/
theorem locallyCompactSpace_totalSpace : LocallyCompactSpace B.TotalSpace := by
  have := fun i => locallyCompactSpace_resolution (B := B) (i := i)
  exact locallyCompactSpace_of_isProperMap (isProperMap_toTotal hD hbox) exists_toTotal_eq

end

end HigherFusion.Region.SimplexBundle

end
