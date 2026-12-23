/-
The star of a vertex in a thickened ribbon graph drawn in space.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape

/-!
# The star of a vertex

The chart of a vertex continues along each leg as the chart of the edge of the leg, in the affine
coordinates of their overlap, up to the middle of the edge. The stars of the vertices are
disjoint.

## Main definitions

* `LatticeConjectures.Skein.starDom`: the domain of a star.
* `LatticeConjectures.Skein.starColumn`, `LatticeConjectures.Skein.legBand`: the column of a leg
  and its coordinates in the band of the leg.
* `LatticeConjectures.Skein.ThickGraph.starDart`, `LatticeConjectures.Skein.ThickGraph.starBand`:
  the nearest leg and the coordinates in its band.
* `LatticeConjectures.Skein.ThickGraph.starMap`: the star of a vertex.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isPositiveMap_starMap`: a star is a positive map.
* `LatticeConjectures.Skein.ThickGraph.starMap_inj`: the stars are disjoint.
-/

open CombinatorialMapB Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The column of the leg at `L` in the coordinates of a star. -/
def starColumn (L : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (L - 1 / 4) (L + 1 / 4) ×ˢ Ioo 1 3 ×ˢ Ioo (-1) 1

/-- The domain of a star: the chart of the vertex and the columns of its three legs. -/
def starDom : Set (ℝ × ℝ × ℝ) :=
  vertexDom ∪ (starColumn (-1) ∪ starColumn 0 ∪ starColumn 1)

/-- The domain of a star is open. -/
theorem isOpen_starDom : IsOpen starDom :=
  isOpen_vertexDom.union
    (((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).union
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))).union
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)))

/-- The coordinates of a star in the chart of the band that starts at its leg at `L`
(`head = false`) or ends there (`head = true`). -/
def legBand (head : Bool) (L : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  bif head then (1 - (p.2.1 - 1) / 4, 4 * (p.1 - L), p.2.2)
  else ((p.2.1 - 1) / 4, 4 * (L - p.1), p.2.2)

/-- The change to the coordinates of a band is affine with Jacobian one. -/
theorem hasFDerivAt_legBand (head : Bool) (L : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (legBand head L) A p ∧
      det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1)) = 1 ∧ ∀ w, A (0, 0, w) = (0, 0, w) := by
  have hy : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) _ p :=
    hasFDerivAt_fst.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p))
  have hz : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) _ p :=
    hasFDerivAt_snd.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p))
  have hx : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) _ p := hasFDerivAt_fst (𝕜 := ℝ)
  cases head
  · refine ⟨_, (((hy.sub_const 1).mul_const (4⁻¹ : ℝ)).prodMk
      (((hx.const_sub L).const_mul 4).prodMk hz)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [legBand, div_eq_mul_inv]), ?_, fun w => ?_⟩ <;>
      simp [det3]
  · refine ⟨_, ((((hy.sub_const 1).mul_const (4⁻¹ : ℝ)).const_sub 1).prodMk
      (((hx.sub_const L).const_mul 4).prodMk hz)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => by simp [legBand, div_eq_mul_inv]), ?_, fun w => ?_⟩ <;>
      simp [det3]

/-- A column lands in the half of the band next to its leg. -/
theorem legBand_mem {head : Bool} {L : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ starColumn L) :
    legBand head L p ∈ bandDom ∧ (bif head then 1 / 2 < (legBand head L p).1
      else (legBand head L p).1 < 1 / 2) := by
  obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, hz⟩ := hp
  cases head <;> simp only [legBand, cond_true, cond_false, bandDom, mem_prod, mem_Ioo] <;>
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hz.1, hz.2⟩, ?_⟩ <;> linarith

/-- The change to the coordinates of a band is injective. -/
theorem legBand_injective (head : Bool) (L : ℝ) : Function.Injective (legBand head L) := by
  intro p q h
  cases head <;> simp only [legBand, cond_true, cond_false, Prod.mk.injEq] at h <;>
    exact Prod.ext (by linarith [h.2.1]) (Prod.ext (by linarith [h.1]) h.2.2)

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ)

/-- The dart whose leg is the nearest to the first coordinate `x` in the chart of `v`. -/
def starDart (v : V) (x : ℝ) : D :=
  if x < -(1 / 2) then Γ.rot (Γ.rot (G.base v))
  else if x < 1 / 2 then Γ.rot (G.base v) else G.base v

/-- A point of a star in the chart of the band of its nearest leg. -/
def starBand (v : V) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  legBand (G.isHead (G.starDart v p.1)) (legPosition Γ G.base (G.starDart v p.1)) p

/-- The star of a vertex. -/
def starMap (v : V) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p.2.1 < 2 then G.vertexMap v p else G.bandMap (Γ.edge (G.starDart v p.1)) (G.starBand v p)

variable {G}

/-- Inside a column the nearest leg is that of the column. -/
theorem starDart_eq (hΓ : Γ.IsTrivalent) {d : D} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ starColumn (legPosition Γ G.base d)) : G.starDart (Γ.vert d) p.1 = d := by
  obtain ⟨⟨hx, hx'⟩, -⟩ := hp
  obtain ⟨h1, h0, h2⟩ := G.legPosition_values hΓ (Γ.vert d)
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (r := G.base (Γ.vert d)) (d := d)
    (G.vert_base _).symm with e | e | e
  all_goals
    have hL := congrArg (legPosition Γ G.base) e
    rw [starDart]
    split_ifs <;> first | exact e.symm | linarith

/-- The vertex of the nearest leg. -/
theorem vert_starDart (v : V) (x : ℝ) : Γ.vert (G.starDart v x) = v := by
  rw [starDart]
  split_ifs <;> simp [Γ.vert_rot_apply, G.vert_base]

/-- A point of a star lies in the chart of the vertex or in the column of its nearest leg. -/
theorem starDom_cases (hΓ : Γ.IsTrivalent) (v : V) {p : ℝ × ℝ × ℝ} (hp : p ∈ starDom) :
    p ∈ vertexDom ∨ p ∈ starColumn (legPosition Γ G.base (G.starDart v p.1)) := by
  obtain ⟨h1, h0, h2⟩ := G.legPosition_values hΓ v
  rcases hp with hp | (hp | hp) | hp
  · exact Or.inl hp
  all_goals
    refine Or.inr ?_
    obtain ⟨⟨hx, hx'⟩, -⟩ := id hp
    rw [starDart]
    split_ifs <;> first | (exfalso; linarith) | (rw [h2]; exact hp) | (rw [h0]; exact hp) |
      (rw [h1]; exact hp)

/-- Near a point of the column of a leg a star is the chart of the band of the leg. -/
theorem starMap_eventuallyEq (hΓ : Γ.IsTrivalent) (d : D) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ starColumn (legPosition Γ G.base d)) :
    G.starMap (Γ.vert d) =ᶠ[𝓝 p]
      G.bandMap (Γ.edge d) ∘ legBand (G.isHead d) (legPosition Γ G.base d) := by
  filter_upwards [(isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hp] with q hq
  change q ∈ starColumn (legPosition Γ G.base d) at hq
  rw [starMap, starBand, starDart_eq hΓ hq, Function.comp_apply]
  split_ifs with hy
  · obtain ⟨hb, hlt⟩ := legBand_mem (head := G.isHead d) hq
    have hd := G.endDart_isHead d
    cases hh : G.isHead d <;> simp only [hh, endDart, cond_true, cond_false] at hd hb hlt ⊢
    · rw [G.bandMap_start _ _ hb (by simp only [legBand, cond_false]; linarith), hd]
      simp only [legBand, cond_false]
      congr 1
      ext <;> simp
      ring
    · rw [G.bandMap_end _ _ hb (by simp only [legBand, cond_true]; linarith), hd]
      simp only [legBand, cond_true]
      congr 1
      ext <;> simp
      ring
  · rfl

/-- In the chart of its vertex a star is that chart. -/
theorem starMap_of_mem {v : V} {p : ℝ × ℝ × ℝ} (hp : p ∈ vertexDom) :
    G.starMap v p = G.vertexMap v p :=
  if_pos hp.2.1.2

/-- Stars meet only in equal points of one vertex. -/
theorem starMap_inj (hΓ : Γ.IsTrivalent) {v w : V} {p q : ℝ × ℝ × ℝ} (hp : p ∈ starDom)
    (hq : q ∈ starDom) (h : G.starMap v p = G.starMap w q) : v = w ∧ p = q := by
  have key : ∀ {v w : V} {p q : ℝ × ℝ × ℝ}, p ∈ vertexDom → q ∈ starDom → ¬ q.2.1 < 2 →
      G.starMap v p ≠ G.starMap w q := by
    intro v w p q hp hq hqy h
    have hc := (starDom_cases (G := G) hΓ w hq).resolve_left fun h' => hqy h'.2.1.2
    obtain ⟨hb, hlt⟩ := legBand_mem (head := G.isHead (G.starDart w q.1)) hc
    rw [starMap_of_mem hp, starMap, if_neg hqy, starBand] at h
    have hy := not_lt.1 hqy
    rcases G.overlap _ _ hb _ _ hp h.symm with ⟨ht, -⟩ | ⟨ht, -⟩ <;>
      cases hh : G.isHead (G.starDart w q.1) <;> simp [hh, legBand] at ht hlt <;> linarith
  rcases lt_or_ge p.2.1 2 with hpy | hpy <;> rcases lt_or_ge q.2.1 2 with hqy | hqy
  · have hv : ∀ {r : ℝ × ℝ × ℝ}, r ∈ starDom → r.2.1 < 2 → r ∈ vertexDom := by
      rintro r (hr | (hr | hr) | hr) hy
      · exact hr
      all_goals exact ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩,
        ⟨by linarith [hr.2.1.1], hy⟩, hr.2.2⟩
    rw [starMap, if_pos hpy, starMap, if_pos hqy] at h
    exact G.vertexMap_inj (hv hp hpy) (hv hq hqy) h
  · rcases starDom_cases (G := G) hΓ v hp with hp' | hp'
    · exact absurd h (key hp' hq (not_lt.2 hqy))
    · refine absurd h (key ⟨⟨?_, ?_⟩, ⟨?_, hpy⟩, hp'.2.2⟩ hq (not_lt.2 hqy)) <;>
        obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base (G.starDart v p.1) <;>
        linarith [hp'.1.1, hp'.1.2, hp'.2.1.1]
  · rcases starDom_cases (G := G) hΓ w hq with hq' | hq'
    · exact absurd h.symm (key hq' hp (not_lt.2 hpy))
    · refine absurd h.symm (key ⟨⟨?_, ?_⟩, ⟨?_, hqy⟩, hq'.2.2⟩ hp (not_lt.2 hpy)) <;>
        obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base (G.starDart w q.1) <;>
        linarith [hq'.1.1, hq'.1.2, hq'.2.1.1]
  · have hc := (starDom_cases (G := G) hΓ v hp).resolve_left fun h' => by linarith [h'.2.1.2]
    have hc' := (starDom_cases (G := G) hΓ w hq).resolve_left fun h' => by linarith [h'.2.1.2]
    obtain ⟨hb, hlt⟩ := legBand_mem (head := G.isHead (G.starDart v p.1)) hc
    obtain ⟨hb', hlt'⟩ := legBand_mem (head := G.isHead (G.starDart w q.1)) hc'
    rw [starMap, if_neg (not_lt.2 hpy), starMap, if_neg (not_lt.2 hqy)] at h
    obtain ⟨he, heq⟩ : Γ.edge (G.starDart v p.1) = Γ.edge (G.starDart w q.1) ∧
        G.starBand v p = G.starBand w q := by
      by_contra hcon
      by_cases he : Γ.edge (G.starDart v p.1) = Γ.edge (G.starDart w q.1)
      · rw [he] at h
        exact hcon ⟨he, (G.bandMap_positive _).injOn hb hb' h⟩
      · exact Set.disjoint_left.1 (G.bandMap_disjoint he) (mem_image_of_mem _ hb)
          (h ▸ mem_image_of_mem _ hb')
    have hh : G.isHead (G.starDart v p.1) = G.isHead (G.starDart w q.1) := by
      have h1 := congrArg Prod.fst heq
      simp only [starBand] at h1
      cases hv : G.isHead (G.starDart v p.1) <;> cases hw : G.isHead (G.starDart w q.1) <;>
        first | rfl | (simp [hv, hw] at h1 hlt hlt'; linarith)
    have hd : G.starDart v p.1 = G.starDart w q.1 := by
      rw [← G.endDart_isHead (G.starDart v p.1), ← G.endDart_isHead (G.starDart w q.1), he, hh]
    have hvw : v = w := by
      rw [← vert_starDart (G := G) v p.1, ← vert_starDart (G := G) w q.1, hd]
    simp only [starBand, ← hd] at heq
    exact ⟨hvw, legBand_injective _ _ heq⟩

/-- A star is a positive map. -/
theorem isPositiveMap_starMap (hΓ : Γ.IsTrivalent) (v : V) :
    IsPositiveMap (G.starMap v) starDom := by
  have hloc : ∀ p ∈ starDom, ContDiffAt ℝ ∞ (G.starMap v) p ∧
      0 < det3 (fderiv ℝ (G.starMap v) p (1, 0, 0)) (fderiv ℝ (G.starMap v) p (0, 1, 0))
        (fderiv ℝ (G.starMap v) p (0, 0, 1)) := by
    intro p hp
    rcases starDom_cases (G := G) hΓ v hp with hp' | hp'
    · have hev : G.starMap v =ᶠ[𝓝 p] G.vertexMap v :=
        eventually_of_mem (isOpen_vertexDom.mem_nhds hp') fun _ h => starMap_of_mem h
      rw [hev.fderiv_eq]
      exact ⟨((G.vertexMap_positive v).contDiffOn.contDiffAt
        (isOpen_vertexDom.mem_nhds hp')).congr_of_eventuallyEq hev,
        (G.vertexMap_positive v).det_pos p hp'⟩
    · set d := G.starDart v p.1
      have hev := starMap_eventuallyEq hΓ d hp'
      rw [vert_starDart] at hev
      obtain ⟨hb, -⟩ := legBand_mem (head := G.isHead d) hp'
      obtain ⟨A, hA, hdet, -⟩ := hasFDerivAt_legBand (G.isHead d) (legPosition Γ G.base d) p
      have hB := (G.bandMap_positive (Γ.edge d)).contDiffOn.contDiffAt (isOpen_bandDom.mem_nhds hb)
      have hl : ContDiff ℝ ∞ (legBand (G.isHead d) (legPosition Γ G.base d)) := by
        unfold legBand
        cases G.isHead d <;> simp only [cond_true, cond_false] <;> fun_prop
      refine ⟨(hB.comp p hl.contDiffAt).congr_of_eventuallyEq hev, ?_⟩
      rw [hev.fderiv_eq, ((hB.differentiableAt (by simp)).hasFDerivAt.comp p hA).fderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rw [det3_map, hdet, mul_one]
      exact (G.bandMap_positive _).det_pos _ hb
  exact ⟨fun p hp => (hloc p hp).1.contDiffWithinAt,
    fun p hp q hq h => (starMap_inj hΓ hp hq h).2, fun p hp => (hloc p hp).2⟩

end ThickGraph

end LatticeConjectures.Skein
