/-
The clusters of a limit configuration and their coordinates.
-/
import Canon.Lemmas.Jacobi.Compactification.Conversion
import Canon.Lemmas.Jacobi.Compactification.Tree

/-!
# The clusters of a limit

The vertices at one place form a cluster with an anchor in the smallest coordinate subspace.  The
coordinates are those of the anchors about their places and, for each cluster of several vertices,
one scale and the coordinates of its relative directions.

## Main definitions

* `Jacobi.Compactification.Clusters`: the clusters, anchors and local coordinates.
* `Jacobi.Compactification.Clusters.read`: the coordinates of blow-up coordinates.
* `Jacobi.Compactification.Clusters.param`: the blow-up coordinates of coordinates.

## Main results

* `Jacobi.Compactification.nonempty_clusters`
* `Jacobi.Compactification.Clusters.card_coord`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Topology ContDiff Classical

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {t s : ℕ} {γ : ℝ → Space} {z₀ : BlowupSpace t s}

attribute [local instance] ConeChart.fintype

/-- The vertices with a given anchor. -/
def clusterSet (anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s))
    (r : Option (Fin t ⊕ Fin s)) : Finset (Option (Fin t ⊕ Fin s)) :=
  Finset.univ.filter fun i => anc i = r

theorem mem_clusterSet {anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s)}
    {r i : Option (Fin t ⊕ Fin s)} : i ∈ clusterSet anc r ↔ anc i = r := by
  simp [clusterSet]

/-- The anchors. -/
def anchorSet (anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s)) :
    Finset (Option (Fin t ⊕ Fin s)) :=
  Finset.univ.image anc

/-- The anchors of the clusters of several vertices. -/
def bigSet (anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s)) :
    Finset (Option (Fin t ⊕ Fin s)) :=
  (anchorSet anc).filter fun r => 2 ≤ (clusterSet anc r).card

/-- The clusters of a limit with coordinates about their places and of their directions. -/
structure Clusters (γ : ℝ → Space) (z₀ : BlowupSpace t s) where
  /-- The anchor of a vertex. -/
  anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s)
  place_anc : ∀ i, z₀.1 (anc i) = z₀.1 i
  anc_congr : ∀ i j, z₀.1 i = z₀.1 j → anc i = anc j
  axes_anc : ∀ i j, z₀.1 j = z₀.1 i → axes (anc i) ⊆ axes j
  /-- The coordinates about the places. -/
  coord : ∀ i, LocalCoord γ (clusterSet anc i) (z₀.1 i)
  /-- The coordinates of the directions. -/
  cone : ∀ r : {r // r ∈ bigSet anc},
    ConeChart axes (clusterSet anc r.1) r.1 ((coord r.1).pullBack z₀)

theorem bigSet_subset (anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s)) :
    bigSet anc ⊆ anchorSet anc :=
  Finset.filter_subset _ _

/-- Clusters exist. -/
theorem nonempty_clusters (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (hz₀ : z₀ ∈ knotCompactification t s γ) : Nonempty (Clusters γ z₀) := by
  obtain ⟨hall, -, -, -⟩ := closure_facts hγ hper hz₀
  have hrep : ∀ i, ∃ r, z₀.1 r = z₀.1 i ∧ ∀ j, z₀.1 j = z₀.1 i → axes r ⊆ axes j := by
    intro i
    obtain ⟨r, hr, hr'⟩ := (Finset.univ.filter fun j => z₀.1 j = z₀.1 i).exists_min_image
      (fun j => (axes j).card) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    refine ⟨r, (Finset.mem_filter.1 hr).2, fun j hj => ?_⟩
    rcases axes_total r j with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h
        (hr' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))).ge
  let anc : Option (Fin t ⊕ Fin s) → Option (Fin t ⊕ Fin s) := fun i => (hrep i).choose
  have hplace : ∀ i, z₀.1 (anc i) = z₀.1 i := fun i => (hrep i).choose_spec.1
  have haxes : ∀ i j, z₀.1 j = z₀.1 i → axes (anc i) ⊆ axes j := fun i => (hrep i).choose_spec.2
  have hcongr : ∀ i j, z₀.1 i = z₀.1 j → anc i = anc j := fun i j h => by
    simp only [anc]
    congr 1
    funext r
    rw [h]
  have hloc : ∀ i, Nonempty (LocalCoord γ (clusterSet anc i) (z₀.1 i)) := fun i =>
    nonempty_localCoord hγ hper hγ' hinj (norm_eq_one_of_allowed (hall i)) _ fun v hv => by
      rw [← mem_clusterSet.1 hv, hplace]
      exact hall v
  have hcone : ∀ r : {r // r ∈ bigSet anc},
      Nonempty (ConeChart axes (clusterSet anc r.1) r.1 ((hloc r.1).some.pullBack z₀)) := by
    intro r
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (bigSet_subset anc r.2)
    have hfix : anc r.1 = r.1 := by rw [← hi]; exact hcongr _ _ (hplace i)
    have hq : ∀ v ∈ clusterSet anc r.1, z₀.1 v = z₀.1 r.1 := fun v hv => by
      rw [← hplace v, mem_clusterSet.1 hv]
    have hmin : ∀ v ∈ clusterSet anc r.1, axes r.1 ⊆ axes v := fun v hv => by
      have h := haxes r.1 v (hq v hv)
      rwa [hfix] at h
    exact nonempty_coneChart _ _ (mem_clusterSet.2 hfix) (Finset.mem_filter.1 r.2).2 hmin
      (fun i _ j _ => axes_total i j) _
      ((hloc r.1).some.pullBack_mem_closure hγ hper hz₀ hq (mem_clusterSet.2 hfix) hmin)
  exact ⟨⟨anc, hplace, hcongr, haxes, fun i => (hloc i).some, fun r => (hcone r).some⟩⟩

namespace Clusters

variable (K : Clusters γ z₀)

theorem anc_anc (i : Option (Fin t ⊕ Fin s)) : K.anc (K.anc i) = K.anc i :=
  K.anc_congr _ _ (K.place_anc i)

theorem anc_of_mem {r : Option (Fin t ⊕ Fin s)} (hr : r ∈ anchorSet K.anc) : K.anc r = r := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
  exact K.anc_anc i

theorem anc_mem (i : Option (Fin t ⊕ Fin s)) : K.anc i ∈ anchorSet K.anc :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem self_mem {r : Option (Fin t ⊕ Fin s)} (hr : r ∈ anchorSet K.anc) :
    r ∈ clusterSet K.anc r :=
  mem_clusterSet.2 (K.anc_of_mem hr)

theorem place_eq {r v : Option (Fin t ⊕ Fin s)} (hv : v ∈ clusterSet K.anc r) :
    z₀.1 v = z₀.1 r := by
  rw [← K.place_anc v, mem_clusterSet.1 hv]

theorem axes_subset {r : Option (Fin t ⊕ Fin s)} (hr : r ∈ anchorSet K.anc)
    {v : Option (Fin t ⊕ Fin s)} (hv : v ∈ clusterSet K.anc r) : axes r ⊆ axes v := by
  have h := K.axes_anc r v (K.place_eq hv)
  rwa [K.anc_of_mem hr] at h

/-- A cluster of at least two vertices has its anchor among the big ones. -/
theorem anc_mem_bigSet {i j : Option (Fin t ⊕ Fin s)} (hne : i ≠ j) (h : K.anc i = K.anc j) :
    K.anc i ∈ bigSet K.anc :=
  Finset.mem_filter.2 ⟨K.anc_mem i, Finset.one_lt_card.2
    ⟨i, mem_clusterSet.2 rfl, j, mem_clusterSet.2 h.symm, hne⟩⟩

/-- The free coordinates of the anchors. -/
def free : Finset (Σ _ : Option (Fin t ⊕ Fin s), Fin 3) := (anchorSet K.anc).sigma axes

/-- The names of the coordinates. -/
abbrev Coord : Type :=
  {p // p ∈ K.free} ⊕ (Σ r : {r // r ∈ bigSet K.anc}, Option (K.cone r).J)

/-- The number of coordinates is the dimension of the configurations. -/
theorem card_coord : Fintype.card K.Coord = t * 3 + s := by
  have hbig : ∑ r : {r // r ∈ bigSet K.anc}, (Fintype.card (K.cone r).J + 1) =
      ∑ r ∈ anchorSet K.anc, ∑ i ∈ (clusterSet K.anc r).erase r, (axes i).card := by
    rw [Finset.sum_congr rfl fun r _ => (K.cone r).card_add_one]
    refine Eq.trans (by convert (Finset.sum_subtype (bigSet K.anc) (fun _ => Iff.rfl) fun r =>
        ∑ i ∈ (clusterSet K.anc r).erase r, (axes i).card).symm) ?_
    refine Finset.sum_subset (bigSet_subset _) fun r hr hnB => ?_
    rw [Finset.sum_eq_zero]
    intro i hi
    exact absurd (Finset.mem_filter.2 ⟨hr, Finset.one_lt_card.2 ⟨i, Finset.mem_of_mem_erase hi, r,
      K.self_mem hr, (Finset.mem_erase.1 hi).1⟩⟩) hnB
  calc Fintype.card K.Coord
      = ∑ r ∈ anchorSet K.anc, (axes r).card +
          ∑ r ∈ anchorSet K.anc, ∑ i ∈ (clusterSet K.anc r).erase r, (axes i).card := by
        rw [← hbig, Fintype.card_sum, Fintype.card_sigma,
          Fintype.card_of_subtype K.free fun _ => Iff.rfl]
        simp only [Fintype.card_option, free, Finset.card_sigma]
    _ = ∑ r ∈ anchorSet K.anc, ∑ i ∈ clusterSet K.anc r, (axes i).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r hr =>
          Finset.add_sum_erase _ (fun i => (axes i).card) (K.self_mem hr)
    _ = ∑ i, (axes i).card := Finset.sum_fiberwise_of_maps_to (fun i _ => K.anc_mem i) _
    _ = t * 3 + s := sum_card_axes

/-- The coordinates that are scales. -/
def boundary : Set K.Coord := {j | match j with
  | Sum.inl _ => False
  | Sum.inr ⟨_, none⟩ => True
  | Sum.inr ⟨r, some j⟩ => j ∈ (K.cone r).boundary}

/-- The coordinates of the relative directions of a cluster. -/
def restrict (r : {r // r ∈ bigSet K.anc}) (u : K.Coord → ℝ) : (K.cone r).J → ℝ :=
  fun j => u (Sum.inr ⟨r, some j⟩)

/-- The anchor points of given coordinates. -/
def base (u : K.Coord → ℝ) (r : Option (Fin t ⊕ Fin s)) : Space :=
  (WithLp.equiv 2 _).symm fun k =>
    if h : (⟨r, k⟩ : Σ _ : Option (Fin t ⊕ Fin s), Fin 3) ∈ K.free then u (Sum.inl ⟨_, h⟩)
    else 0

/-- The points, in the coordinates about their places, of given coordinates. -/
def local' (u : K.Coord → ℝ) (i : Option (Fin t ⊕ Fin s)) : Space :=
  K.base u (K.anc i) + if h : K.anc i ∈ bigSet K.anc then
    (if i = K.anc i then 0 else
      u (Sum.inr ⟨⟨K.anc i, h⟩, none⟩) • (K.cone ⟨K.anc i, h⟩).v (K.restrict _ u) i) else 0

/-- The places of given coordinates. -/
def place (u : K.Coord → ℝ) (i : Option (Fin t ⊕ Fin s)) : Ambient :=
  (K.coord (K.anc i)).φ (K.local' u i)

/-- The differences in space of the directions of a set inside a cluster. -/
def pushed (u : K.Coord → ℝ) (r : {r // r ∈ bigSet K.anc})
    (C : Finset (Option (Fin t ⊕ Fin s))) : Option (Fin t ⊕ Fin s) → Ambient :=
  (K.coord r.1).pushDiff (K.local' u) ((K.cone r).e (K.restrict r u) C) C

/-- The blow-up coordinates of given coordinates. -/
def param (u : K.Coord → ℝ) : BlowupSpace t s :=
  (K.place u, fun C => if C.card ≤ 1 then 0
    else if ∃ i ∈ C, ∃ j ∈ C, K.anc i ≠ K.anc j then direction C (K.place u)
    else if h : ∃ r : {r // r ∈ bigSet K.anc}, C ⊆ clusterSet K.anc r.1 then
      direction C (K.pushed u h.choose C) else 0)

/-- A set of several vertices in one cluster. -/
theorem exists_cluster {C : Finset (Option (Fin t ⊕ Fin s))} (h2 : 2 ≤ C.card)
    (hx : ¬∃ i ∈ C, ∃ j ∈ C, K.anc i ≠ K.anc j) :
    ∃ r : {r // r ∈ bigSet K.anc}, C ⊆ clusterSet K.anc r.1 := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
  have hsub : C ⊆ clusterSet K.anc (K.anc c) := fun i hi =>
    mem_clusterSet.2 (by_contra fun h => hx ⟨i, hi, c, hc, h⟩)
  exact ⟨⟨K.anc c, Finset.mem_filter.2 ⟨K.anc_mem c, h2.trans (Finset.card_le_card hsub)⟩⟩, hsub⟩

/-- The coordinates of blow-up coordinates. -/
def read (z : BlowupSpace t s) (j : K.Coord) : ℝ := match j with
  | Sum.inl p => (K.coord p.1.1).ψ (z.1 p.1.1) p.1.2
  | Sum.inr ⟨r, none⟩ => (K.cone r).σ *
      ((K.coord r.1).ψ (z.1 (K.cone r).top) - (K.coord r.1).ψ (z.1 r.1)) (K.cone r).face
  | Sum.inr ⟨r, some j⟩ => (K.cone r).g ((K.coord r.1).pullBack z) j

/-- The coordinates of the limit. -/
def center : K.Coord → ℝ := K.read z₀

theorem center_inl (p : {p // p ∈ K.free}) : K.center (Sum.inl p) = 0 := by
  simp [center, read, LocalCoord.ψ_center]

theorem center_scale (r : {r // r ∈ bigSet K.anc}) : K.center (Sum.inr ⟨r, none⟩) = 0 := by
  simp [center, read, K.place_eq (K.cone r).top_mem]

theorem local'_center (i : Option (Fin t ⊕ Fin s)) : K.local' K.center i = 0 := by
  have hb : K.base K.center (K.anc i) = 0 := PiLp.ext fun k => by
    simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply, PiLp.zero_apply]
    split
    · exact K.center_inl _
    · rfl
  simp only [local', hb, zero_add]
  split
  · split
    · rfl
    · rw [K.center_scale, zero_smul]
  · rfl

theorem place_center (i : Option (Fin t ⊕ Fin s)) : K.place K.center i = z₀.1 i := by
  rw [place, local'_center]
  exact (K.coord _).φ_center.trans (K.place_anc i)

/-- Where the coordinates of the relative directions are allowed. -/
def subDomain : Set (K.Coord → ℝ) := ⋂ r, {u | K.restrict r u ∈ (K.cone r).U}

theorem isOpen_subDomain : IsOpen K.subDomain :=
  isOpen_iInter_of_finite fun r => (K.cone r).isOpen_U.preimage
    (continuous_pi fun _ => continuous_apply _)

theorem restrict_mem {u : K.Coord → ℝ} (hu : u ∈ K.subDomain) (r : {r // r ∈ bigSet K.anc}) :
    K.restrict r u ∈ (K.cone r).U :=
  mem_iInter.1 hu r

theorem contDiff_restrict (r : {r // r ∈ bigSet K.anc}) : ContDiff ℝ ∞ (K.restrict r) :=
  contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _

theorem contDiffOn_local' (i : Option (Fin t ⊕ Fin s)) :
    ContDiffOn ℝ ∞ (fun u => K.local' u i) K.subDomain := by
  refine (ContDiff.contDiffOn (contDiff_euclidean.2 fun k => ?_)).add ?_
  · simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    split
    · exact contDiff_apply ℝ ℝ _
    · exact contDiff_const
  · by_cases h : K.anc i ∈ bigSet K.anc
    · simp only [dif_pos h]
      by_cases hi : i = K.anc i
      · simp only [if_pos hi]
        exact contDiffOn_const
      · simp only [if_neg hi]
        exact (contDiff_apply ℝ ℝ _).contDiffOn.smul
          (((contDiff_apply ℝ Space i).comp_contDiffOn (K.cone _).contDiffOn_v).comp
            (K.contDiff_restrict _).contDiffOn fun u hu => K.restrict_mem hu _)
    · simp only [dif_neg h]
      exact contDiffOn_const

theorem contDiffOn_place : ContDiffOn ℝ ∞ K.place K.subDomain :=
  contDiffOn_pi.2 fun i => (K.coord _).contDiff_φ.comp_contDiffOn (K.contDiffOn_local' i)

theorem contDiffOn_pushed (r : {r // r ∈ bigSet K.anc}) (C : Finset (Option (Fin t ⊕ Fin s))) :
    ContDiffOn ℝ ∞ (fun u => K.pushed u r C) K.subDomain := by
  refine contDiffOn_pi.2 fun i => ?_
  have he : ∀ l, ContDiffOn ℝ ∞ (fun u => (K.cone r).e (K.restrict r u) C l) K.subDomain :=
    fun l => (((contDiff_apply ℝ Space l).comp
      (contDiff_apply ℝ (Option (Fin t ⊕ Fin s) → Space) C)).comp_contDiffOn
        (K.cone r).contDiffOn_e).comp (K.contDiff_restrict r).contDiffOn
          fun u hu => K.restrict_mem hu r
  exact ((K.coord r.1).contDiff_dφ.comp_contDiffOn
    ((K.contDiffOn_local' i).prodMk (K.contDiffOn_local' (pick C)))).clm_apply
      ((he i).sub (he (pick C)))

/-- The coordinates used: those of the relative directions allowed, the points in the coordinate
charts, different clusters apart, the directions read, and the other coordinates near those of
the limit. -/
def domain : Set (K.Coord → ℝ) :=
  (⋂ i, K.subDomain ∩ (fun u => K.local' u i) ⁻¹' (K.coord (K.anc i)).X) ∩
    (⋂ i, ⋂ j, K.subDomain ∩ K.place ⁻¹' {p | K.anc i ≠ K.anc j → p i ≠ p j}) ∩
    (⋂ r : {r // r ∈ bigSet K.anc}, ⋂ C : Finset (Option (Fin t ⊕ Fin s)),
      K.subDomain ∩ (fun u => K.pushed u r C) ⁻¹'
        {x | C ⊆ clusterSet K.anc r.1 → 2 ≤ C.card → ∃ l ∈ C, x l ≠ 0}) ∩
    ⋂ j, {u | j ∉ K.boundary → K.center j - 1 < u j}

theorem isOpen_domain : IsOpen K.domain := by
  refine (((isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun i =>
    isOpen_iInter_of_finite fun j => ?_)).inter (isOpen_iInter_of_finite fun r =>
    isOpen_iInter_of_finite fun C => ?_)).inter (isOpen_iInter_of_finite fun j => ?_)
  · exact (K.contDiffOn_local' i).continuousOn.isOpen_inter_preimage K.isOpen_subDomain
      (K.coord _).isOpen_X
  · refine K.contDiffOn_place.continuousOn.isOpen_inter_preimage K.isOpen_subDomain ?_
    by_cases hij : K.anc i = K.anc j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, true_implies]
      exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  · refine (K.contDiffOn_pushed r C).continuousOn.isOpen_inter_preimage K.isOpen_subDomain ?_
    by_cases hC : C ⊆ clusterSet K.anc r.1 ∧ 2 ≤ C.card
    · simp only [hC.1, hC.2, true_implies, ofPred_exists, ofPred_and]
      exact isOpen_iUnion fun l => isOpen_const.inter
        (isOpen_ne_fun (continuous_apply l) continuous_const)
    · have : {x : Option (Fin t ⊕ Fin s) → Ambient |
          C ⊆ clusterSet K.anc r.1 → 2 ≤ C.card → ∃ l ∈ C, x l ≠ 0} = univ :=
        eq_univ_of_forall fun x h1 h2 => absurd ⟨h1, h2⟩ hC
      rw [this]
      exact isOpen_univ
  · by_cases hj : j ∈ K.boundary
    · simp [hj]
    · simp only [hj, not_false_eq_true, true_implies]
      exact isOpen_lt continuous_const (continuous_apply j)

theorem domain_subDomain {u : K.Coord → ℝ} (hu : u ∈ K.domain) : u ∈ K.subDomain :=
  (mem_iInter.1 hu.1.1.1 none).1

theorem local'_mem {u : K.Coord → ℝ} (hu : u ∈ K.domain) (i : Option (Fin t ⊕ Fin s)) :
    K.local' u i ∈ (K.coord (K.anc i)).X :=
  (mem_iInter.1 hu.1.1.1 i).2

theorem place_ne {u : K.Coord → ℝ} (hu : u ∈ K.domain) {i j : Option (Fin t ⊕ Fin s)}
    (h : K.anc i ≠ K.anc j) : K.place u i ≠ K.place u j :=
  (mem_iInter.1 (mem_iInter.1 hu.1.1.2 i) j).2 h

theorem pushed_ne {u : K.Coord → ℝ} (hu : u ∈ K.domain) (r : {r // r ∈ bigSet K.anc})
    {C : Finset (Option (Fin t ⊕ Fin s))} (hC : C ⊆ clusterSet K.anc r.1) (h2 : 2 ≤ C.card) :
    ∃ l ∈ C, K.pushed u r C l ≠ 0 :=
  (mem_iInter.1 (mem_iInter.1 hu.1.2 r) C).2 hC h2

theorem lt_of_notMem_boundary {u : K.Coord → ℝ} (hu : u ∈ K.domain) {j : K.Coord}
    (hj : j ∉ K.boundary) : K.center j - 1 < u j :=
  mem_iInter.1 hu.2 j hj

theorem contDiffOn_param : ContDiffOn ℝ ∞ K.param K.domain := by
  have hP : ContDiffOn ℝ ∞ K.place K.domain :=
    K.contDiffOn_place.mono fun u hu => K.domain_subDomain hu
  refine hP.prodMk (contDiffOn_pi.2 fun C => ?_)
  by_cases hC : C.card ≤ 1
  · simp only [if_pos hC]
    exact contDiffOn_const
  simp only [if_neg hC]
  by_cases hx : ∃ i ∈ C, ∃ j ∈ C, K.anc i ≠ K.anc j
  · simp only [if_pos hx]
    intro u hu
    obtain ⟨i, hi, j, hj, hij⟩ := hx
    exact (contDiffAt_direction ⟨i, hi, j, hj, K.place_ne hu hij⟩).comp_contDiffWithinAt u
      (hP u hu)
  · have hr := K.exists_cluster (by omega) hx
    simp only [if_neg hx, dif_pos hr]
    intro u hu
    obtain ⟨l, hl, hne⟩ := K.pushed_ne hu hr.choose hr.choose_spec (by omega)
    exact (contDiffAt_direction ⟨l, hl, pick C, pick_mem (by omega), by
      rwa [show K.pushed u hr.choose C (pick C) = 0 from
        LocalCoord.pushDiff_pick _ _ _ _]⟩).comp_contDiffWithinAt u
        ((K.contDiffOn_pushed hr.choose C).mono (fun u hu => K.domain_subDomain hu) u hu)

/-- The blow-up coordinates described. -/
def source : Set (BlowupSpace t s) :=
  (⋂ i, {z | z.1 i ∈ (K.coord (K.anc i)).W}) ∩
    ⋂ r : {r // r ∈ bigSet K.anc},
      (K.coord r.1).readable ∩ (K.coord r.1).pullBack ⁻¹' (K.cone r).O

theorem isOpen_source : IsOpen K.source :=
  (isOpen_iInter_of_finite fun i => (K.coord _).isOpen_W.preimage
      ((continuous_apply i).comp continuous_fst)).inter
    (isOpen_iInter_of_finite fun r => (K.coord r.1).contDiffOn_pullBack.continuousOn
      |>.isOpen_inter_preimage (K.coord r.1).isOpen_readable (K.cone r).isOpen_O)

theorem mem_W {z : BlowupSpace t s} (hz : z ∈ K.source) {r v : Option (Fin t ⊕ Fin s)}
    (hv : v ∈ clusterSet K.anc r) : z.1 v ∈ (K.coord r).W := by
  have h := mem_iInter.1 hz.1 v
  rw [mem_clusterSet.1 hv] at h
  exact h

theorem contDiffOn_read : ContDiffOn ℝ ∞ K.read K.source := by
  have hψ : ∀ r v, ContDiff ℝ ∞ fun z : BlowupSpace t s => (K.coord r).ψ (z.1 v) := fun r v =>
    (K.coord r).contDiff_ψ.comp ((contDiff_apply ℝ Ambient v).comp contDiff_fst)
  refine contDiffOn_pi.2 fun j => ?_
  rcases j with p | ⟨r, _ | j⟩
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) p.1.2).contDiff.comp (hψ _ p.1.1)).contDiffOn
  · exact contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (K.cone r).face).contDiff.comp
      ((hψ r.1 (K.cone r).top).sub (hψ r.1 r.1))).contDiffOn
  · exact (((contDiff_apply ℝ ℝ j).comp_contDiffOn (K.cone r).contDiffOn_g).comp
      ((K.coord r.1).contDiffOn_pullBack.mono fun z hz => (mem_iInter.1 hz.2 r).1)
      fun z hz => (mem_iInter.1 hz.2 r).2)

theorem mem_source (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hz₀ : z₀ ∈ knotCompactification t s γ) : z₀ ∈ K.source :=
  ⟨mem_iInter.2 fun i => by
      change z₀.1 i ∈ (K.coord (K.anc i)).W
      rw [← K.place_anc i]
      exact (K.coord _).mem_W,
    mem_iInter.2 fun r =>
      ⟨(K.coord r.1).mem_readable hγ hper hz₀ fun v hv => K.place_eq hv, (K.cone r).mem_O⟩⟩

theorem center_mem_domain : K.center ∈ K.domain := by
  have hsub : K.center ∈ K.subDomain :=
    mem_iInter.2 fun r => (K.cone r).g_mem_U _ (K.cone r).mem_O
  refine ⟨⟨⟨mem_iInter.2 fun i => ⟨hsub, ?_⟩,
    mem_iInter.2 fun i => mem_iInter.2 fun j => ⟨hsub, fun hij => ?_⟩⟩,
    mem_iInter.2 fun r => mem_iInter.2 fun C => ⟨hsub, fun hC h2 => ?_⟩⟩,
    mem_iInter.2 fun j _ => by simp⟩
  · rw [mem_preimage, local'_center]
    exact (K.coord _).zero_mem
  · rw [place_center, place_center]
    exact fun h => hij (K.anc_congr _ _ h)
  · obtain ⟨i, hi, j, hj, hij⟩ :=
      (K.cone r).nondegenerate _ (K.restrict_mem hsub r) C hC h2
    obtain ⟨l, hl, hne⟩ : ∃ l ∈ C, (K.cone r).e (K.restrict r K.center) C l ≠
        (K.cone r).e (K.restrict r K.center) C (pick C) := by
      by_contra! h
      exact hij ((h i hi).trans (h j hj).symm)
    refine ⟨l, hl, fun h0 => hne (sub_eq_zero.1 ?_)⟩
    have h1 := congrArg ((K.coord r.1).dψ (z₀.1 r.1, z₀.1 r.1)) h0
    simp only [Clusters.pushed, LocalCoord.pushDiff] at h1
    rw [local'_center, local'_center, (K.coord r.1).dψ_comp_dφ,
      map_zero] at h1
    exact h1

end Clusters

end Jacobi.Compactification
