/-
The standard cobordism from an orbifold to its crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnPart
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CoveredCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Halves
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Neck

/-!
# Standard cobordisms exist

A closed orbifold `Y` contains two copies of `S` with collars, over which a given bundle comes from
`S`.  It is cut along these copies and glued again crosswise, which gives the orbifold `Y'`.  The
standard cobordism from `Y` to `Y'` is the part of the join at negative times.

## Main definition

* `FurtherProofs.Orbifold.Join.IsStandardCobordism`: standard cobordisms with their ends.

## Main results

* `FurtherProofs.Orbifold.Join.IsPair.exists_isStandardCobordism`
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_reverse`: the cobordism back.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (fold fold_mem_slit_iff)
open OrbifoldSpace (proj)
open MetricBundle (AgreesAlong exists_agreesAlong_of_agreesAt)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type} [TopologicalSpace Y]
  [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  {N : Type} [TopologicalSpace N] [OrbifoldSpace I₄ N] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n} {TN : MetricFrame I₄ N (n + 2)}

/-- The closed orbifold `Y'` is `Y`, cut along the middles of the collars `u` of two copies of `S`
and glued again crosswise, by the bijection `Ψ`.  The orbifold `N` is the standard cobordism between
them: the part `j` which does not depend on the time, the part `k` which is glued in, the incoming
end `a` and the outgoing end `d`.  On the collars the bundles are that over `S`, by the isometries
`m`. -/
structure IsStandardCobordism (G : QuaternionBundle TS) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (F₄ : QuaternionBundle TN)
    (u : Bool → OpenPartialHomeomorph (ℝ × S) Y) (v : Bool → OpenPartialHomeomorph (ℝ × S) Y')
    (Ψ : Y ≃ Y') (m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (j : OpenPartialHomeomorph (ℝ × Y) N)
    (k : OpenPartialHomeomorph (ℝ × ℝ × S) N) (a : OpenPartialHomeomorph (ℝ × Y) N)
    (d : OpenPartialHomeomorph (ℝ × Y') N) : Prop extends IsFrameCrossing TS T T' u v Ψ where
  exists_isCoveredCrossing : ∃ r r', IsCoveredCrossing G F F' u v Ψ r r' ∧
    ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => r (u b p)) (m b) univ
  isCobordism : IsCobordism u j k
  agreesAlong : F.cylinder.AgreesAlong F₄.toMetricBundle j
  isPositive_glued : TS.cylinder.cylinder.IsPositive TN k
  exists_isCovered_glued : ∃ l : ℝ × ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, l x (p * q) = l x p * l x q) ∧ G.cylinder.cylinder.IsCovered F₄.toMetricBundle k l ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) l
        (fun p => m (decide (0 < (toPlane p).re)) ((square (toPlane p)).re, p.2.2))
        {p | (square (toPlane p)).re ≠ 0}
  source_incoming : a.source = Iio 0 ×ˢ univ
  agreesAlong_incoming : F.cylinder.AgreesAlong F₄.toMetricBundle a
  source_outgoing : d.source = Ioi 0 ×ˢ univ
  agreesAlong_outgoing : F'.cylinder.AgreesAlong F₄.toMetricBundle d
  incoming_apply {t : ℝ} {y : Y} : t < 0 → (∀ b s, u b (0, s) ≠ y) → a (t, y) = j (t - 1, y)
  outgoing_apply {t : ℝ} {y : Y} : 0 < t → (∀ b s, u b (0, s) ≠ y) → d (t, Ψ y) = j (t + 1, y)
  disjoint : Disjoint a.target d.target
  notMem {t : ℝ} {y : Y} : |t| ≤ 1 → (∀ b s, u b (0, s) ≠ y) → j (t, y) ∉ a.target ∪ d.target
  isClosed_incoming : IsClosed (a '' {p | p.1 ≤ -1})
  isClosed_outgoing : IsClosed (d '' {p | 1 ≤ p.1})
  isCompact {r : ℝ} : 0 ≤ r → IsCompact (a '' {p | p.1 < -r} ∪ d '' {p | r < p.1})ᶜ

namespace IsStandardCobordism

variable {G : QuaternionBundle TS} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F₄ : QuaternionBundle TN} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'}
  {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) N}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} {a : OpenPartialHomeomorph (ℝ × Y) N}
  {d : OpenPartialHomeomorph (ℝ × Y') N} (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
include h

/-- Off the middles of the collars the bundles agree. -/
theorem agreesAt [CompactSpace S] [T2Space Y] (y : Y) (hy : ∀ b s, u b (0, s) ≠ y) :
    F.AgreesAt F'.toMetricBundle Ψ y := by
  obtain ⟨r, r', hc, -⟩ := h.exists_isCoveredCrossing
  have : Nonempty Y := ⟨y⟩
  exact hc.agreesAt hy

/-- On the collars of the crossing the bundle is that over `S`, by the isomorphisms of the given
collars. -/
theorem exists_isCovered (b : Bool) : ∃ m' : ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ],
    (∀ x p q, m' x (p * q) = m' x p * m' x q) ∧ G.cylinder.IsCovered F'.toMetricBundle (v b) m' ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod I') m' (fun p => m (if p.1 < 0 then b else !b) p)
        {p | p.1 ≠ 0} := by
  obtain ⟨r, r', hc, hm⟩ := h.exists_isCoveredCrossing
  exact ⟨_, fun x => hc.map_mul' (v b x), hc.symm.isCovered b, fun z hz hz' =>
    (hc.apply_collar b hz' _).trans (hm _ z hz trivial)⟩

end IsStandardCobordism

/-- Maps into an open part. -/
private theorem exists_agreesAlong_onPart [I₄.Boundaryless] {Z : Type*} [TopologicalSpace Z]
    [OrbifoldSpace I₄ Z] {T₀ : MetricFrame I₄ Z (n + 1)} {F₀ : QuaternionBundle T₀} {O : Opens Z}
    [Nonempty O] {F : QuaternionBundle T} {e : OpenPartialHomeomorph Y Z}
    (he : F.AgreesAlong F₀.toMetricBundle e) (hO : e.target ⊆ O) :
    ∃ e' : OpenPartialHomeomorph Y O, e'.source = e.source ∧ (∀ y ∈ e.source, (e' y).1 = e y) ∧
      F.AgreesAlong (F₀.onPart O).toMetricBundle e' := by
  let ι := O.openPartialHomeomorphSubtypeCoe ‹_›
  have hι : ι.target = O := O.openPartialHomeomorphSubtypeCoe_target _
  have h1 (y) (hy : y ∈ e.source) : e y ∈ ι.target := hι.ge (hO (e.map_source hy))
  exact ⟨e.trans ι.symm, inter_eq_left.2 h1, fun y hy => ι.right_inv (h1 y hy),
    he.trans (F₀.isIdentification_onPart (O := O) (j := ι) fun _ _ => rfl).agreesAlong.symm⟩

variable [I.Boundaryless] [CompactSpace Y] [T2Space Y] [CompactSpace S] [T2Space S] [Nonempty S]
  {G : QuaternionBundle TS} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'}

/-- The standard cobordism if the bundle over the collars is the same as over `S`. -/
private theorem IsCrossing.exists_isStandardCobordism (hΨ : IsCrossing G F F' u v Ψ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod I) N) (_ : T2Space N)
      (TN : MetricFrame (𝓘(ℝ, ℝ).prod I) N (n + 2)) (F₄ : QuaternionBundle TN)
      (j : OpenPartialHomeomorph (ℝ × Y) N) (k : OpenPartialHomeomorph (ℝ × ℝ × S) N)
      (a : OpenPartialHomeomorph (ℝ × Y) N) (d : OpenPartialHomeomorph (ℝ × Y') N),
      IsStandardCobordism G F F' F₄ u v Ψ (fun _ _ => .refl ℝ ℍ[ℝ]) j k a d := by
  have hu := hΨ.isPair
  obtain ⟨Z, _, _, _, T₀, F₀, i, r, t, hJ, hi, hr⟩ := hu.exists_isJoin (G := G) hΨ.agreesAlong
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  have : Nonempty Y' := ⟨Ψ (u true (0, s₀))⟩
  obtain ⟨c, hcs, hct, hcF, hc, hci⟩ := hJ.exists_neck hΨ hi hr
  obtain ⟨τ, hτ, hτ0, hτ1⟩ := exists_isClock le_rfl
  obtain ⟨L, hL, hL', hLr, hLf, hL1, hL2⟩ := hτ.exists_planeLift
  obtain ⟨σ, hσ, rfl, hσt, hσ'⟩ :=
    exists_openPartialHomeomorph_of_deriv_pos hτ.contDiff hτ.deriv_pos
  have hσn (s : ℝ) : σ s < 0 := hτ.range_eq.le ⟨s, rfl⟩
  have hU : IsOpen {y | ∀ b s, u b (0, s) ≠ y} := hu.isOpen_compl_middles
  have his {s : ℝ} {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) : (s, y) ∈ i.source :=
    hJ.source_left.ge fun ⟨_, b, s, h1⟩ => hy b s h1
  have hit {q : ℝ × Y} (hq : q ∈ i.source) : t (i q) = q.1 := hJ.time_left q hq
  -- changes of the time
  let φ (ε : ℝ) : OpenPartialHomeomorph ℝ ℝ := (Homeomorph.addRight ε).transOpenPartialHomeomorph σ
  have hφs (ε : ℝ) : (φ ε).source = univ := by simp [φ, hσ]
  have hφc (ε : ℝ) : ContDiff ℝ ∞ (φ ε) := hτ.contDiff.comp (contDiff_id.add contDiff_const)
  have hφc' (ε : ℝ) : ContDiffOn ℝ ∞ (φ ε).symm (φ ε).target := by
    have h1 : ⇑(φ ε).symm = fun s => σ.symm s - ε := funext fun s => by
      simp [φ, sub_eq_add_neg, Homeomorph.addRight_symm]
    rw [h1]
    exact (hσ'.mono (by simp [φ])).sub contDiffOn_const
  have hφd (ε s : ℝ) : 0 < deriv (φ ε) s := by
    have h1 : ⇑(φ ε) = fun s => σ (s + ε) := rfl
    rw [h1, deriv_comp_add_const]
    exact hτ.deriv_pos _
  have hφF {X : Type} [TopologicalSpace X] [OrbifoldSpace I X] {TX : MetricFrame I X (n + 1)}
      (FX : QuaternionBundle TX) (ε : ℝ) :
      FX.cylinder.AgreesAlong FX.cylinder.toMetricBundle ((φ ε).prod (.refl X)) :=
    (AgreesAlong.refl FX.toMetricBundle).prod (hφc ε).contDiffOn (hφc' ε) fun s _ => hφd ε s
  -- the time of the join
  have hout {z : Z} (hz : z ∉ i.target) : |t z| ≤ 1 := by
    obtain ⟨p, hp, rfl⟩ := hJ.compl_target.le hz
    have hp : ‖toPlane p‖ = 1 := hp
    have h0 : toPlane p ≠ 0 := norm_pos_iff.1 (hp ▸ one_pos)
    rw [hJ.time_right p h0]
    exact ((fold_mem_slit_iff h0).2 hp).2
  -- the open part
  let O : Opens Z := ⟨{z | t z < 0}, isOpen_lt hJ.continuous_time continuous_const⟩
  have hO {z : Z} : z ∈ O ↔ t z < 0 := .rfl
  have hi2 {s : ℝ} (hs : s < -1) (y : Y) : (s, y) ∈ i.source :=
    hJ.source_left.ge fun h1 => by
      have h2 := neg_le_of_abs_le h1.1
      linarith
  have : Nonempty O := ⟨i (-2, u true (0, s₀)), by
    rw [hO, hit (hi2 (by norm_num) _)]
    norm_num⟩
  -- the four parts
  obtain ⟨j, hjs, hj, hjF⟩ := exists_agreesAlong_onPart (O := O) (F := F.cylinder)
    (e := (((φ 0).prod (.refl Y)).trans i).restrOpen (univ ×ˢ {y | ∀ b s, u b (0, s) ≠ y})
      (isOpen_univ.prod hU)) (((hφF F 0).trans hi).of_eqOn inter_subset_left fun _ _ => rfl)
    fun z hz => by
      obtain ⟨q, hq, rfl⟩ := (OpenPartialHomeomorph.image_source_eq_target _).ge hz
      exact hO.2 ((hit hq.1.2).trans_lt (hσn _))
  obtain ⟨a, has, ha, haF⟩ := exists_agreesAlong_onPart (O := O) (F := F.cylinder)
    (e := (((φ (-1)).prod (.refl Y)).trans i).restrOpen (Iio 0 ×ˢ univ)
      (isOpen_Iio.prod isOpen_univ)) (((hφF F (-1)).trans hi).of_eqOn inter_subset_left
        fun _ _ => rfl) fun z hz => by
      obtain ⟨q, hq, rfl⟩ := (OpenPartialHomeomorph.image_source_eq_target _).ge hz
      exact hO.2 ((hit hq.1.2).trans_lt (hσn _))
  obtain ⟨d, hds, hd, hdF⟩ := exists_agreesAlong_onPart (O := O) (F := F'.cylinder)
    (e := (((φ 1).prod (.refl Y')).trans c).restrOpen (Ioi 0 ×ˢ univ)
      (isOpen_Ioi.prod isOpen_univ)) (((hφF F' 1).trans hcF).of_eqOn inter_subset_left
        fun _ _ => rfl) fun z hz => by
      obtain ⟨q, hq, rfl⟩ := (OpenPartialHomeomorph.image_source_eq_target _).ge hz
      exact hO.2 ((hc _ hq.1.2).trans_lt (hσn _))
  obtain ⟨k₀, hks₀, hk₀, hkF₀⟩ := exists_agreesAlong_of_agreesAt
    (F' := G.cylinder.cylinder.toMetricBundle) (F := F₀.toMetricBundle) isOpen_univ
    (f := fun p => r (planeMap L p)) (fun p _ p' _ h1 => by
      have h2 := r.injOn (hJ.source_right.ge (hL' _).1) (hJ.source_right.ge (hL' _).1) h1
      have h3 : toPlane p = toPlane p' := hL (congrArg toPlane h2)
      exact Prod.ext (congrArg Complex.im h3) (Prod.ext (congrArg Complex.re h3)
        (congrArg (fun p => p.2.2) h2))) fun p _ =>
      (hr.agreesAt (x := planeMap L p) (hJ.source_right.ge (hL' _).1)).comp
        (G.toMetricBundle.agreesAt_planeMap (hL' _).2.1 (hL' _).2.2)
  have hkt (p : ℝ × ℝ × S) : t (k₀ p) = σ (square (toPlane p)).im := by
    rw [hk₀, hJ.time_right (planeMap L p) (hL' _).1]
    exact congrArg Complex.im (hLf _)
  obtain ⟨k, hks, hk, hkF⟩ := exists_agreesAlong_onPart (O := O) (F := G.cylinder.cylinder) hkF₀
    fun z hz => by
      obtain ⟨p, -, rfl⟩ := k₀.image_source_eq_target.ge hz
      exact hO.2 ((hkt p).trans_lt (hσn _))
  have hjs' {q : ℝ × Y} : q ∈ j.source ↔ ∀ b s, u b (0, s) ≠ q.2 := by
    rw [hjs]
    exact ⟨fun hq => hq.2.2, fun hq => ⟨⟨⟨(hφs 0).ge trivial, mem_univ _⟩, his hq⟩, mem_univ _, hq⟩⟩
  have hj' {s : ℝ} {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) : (j (s, y)).1 = i (σ s, y) :=
    (hj (s, y) (hjs ▸ hjs'.2 hy)).trans (congrArg (fun s => i (σ s, y)) (add_zero s))
  have has' {q : ℝ × Y} : q ∈ a.source ↔ q.1 < 0 := by
    rw [has]
    refine ⟨fun hq => hq.2.1, fun hq => ⟨⟨⟨(hφs (-1)).ge trivial, mem_univ _⟩, hi2 ?_ _⟩, hq,
      mem_univ _⟩⟩
    show σ (q.1 + -1) < -1
    rw [hτ0 _ (by linarith)]
    linarith
  have ha' {s : ℝ} (hs : s < 0) (y : Y) : (a (s, y)).1 = i (s - 2, y) := by
    refine (ha (s, y) (has ▸ has'.2 hs)).trans (congrArg (fun s => i (s, y)) ?_)
    show σ (s + -1) = s - 2
    rw [hτ0 _ (by linarith)]
    ring
  have hσ1 {s : ℝ} (hs : 0 < s) : σ (s + 1) = -(s + 2)⁻¹ := by
    rw [hτ1 _ (by linarith)]
    ring_nf
  have hinv {s : ℝ} (hs : 0 < s) : -(s + 2)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 : 0 < (s + 2)⁻¹ := by positivity
    have h2 : (s + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hds' {q : ℝ × Y'} : q ∈ d.source ↔ 0 < q.1 := by
    rw [hds]
    refine ⟨fun hq => hq.2.1, fun hq => ⟨⟨⟨(hφs 1).ge trivial, mem_univ _⟩,
      hcs.ge ⟨?_, mem_univ _⟩⟩, hq, mem_univ _⟩⟩
    show σ (q.1 + 1) ∈ Ioo (-1) 1
    rw [hσ1 hq]
    exact hinv hq
  have hd' {s : ℝ} (hs : 0 < s) (y : Y') : (d (s, y)).1 = c (-(s + 2)⁻¹, y) :=
    (hd (s, y) (hds ▸ hds'.2 hs)).trans (congrArg (fun s => c (s, y)) (hσ1 hs))
  have hat {s : ℝ} (hs : s < 0) (y : Y) : t (a (s, y)).1 = s - 2 := by
    rw [ha' hs, hit (hi2 (by linarith) _)]
  have hdt {s : ℝ} (hs : 0 < s) (y : Y') : t (d (s, y)).1 = -(s + 2)⁻¹ := by
    rw [hd' hs]
    exact hc _ (hcs.ge ⟨hinv hs, mem_univ _⟩)
  have hat' {z : O} (hz : t z.1 < -2) : ∃ y, a (t z.1 + 2, y) = z := by
    have h1 : z.1 ∈ i.target := by_contra fun h1 => by
      have h2 := neg_le_of_abs_le (hout h1)
      linarith
    have h2 := i.map_target h1
    have h3 := hit h2
    rw [i.right_inv h1] at h3
    refine ⟨(i.symm z.1).2, Subtype.ext ((ha' (by linarith) _).trans ?_)⟩
    rw [add_sub_cancel_right, h3]
    exact i.right_inv h1
  have hdt' {z : O} (hz : -2⁻¹ < t z.1) : ∃ y, d (-(t z.1)⁻¹ - 2, y) = z := by
    have h0 : t z.1 < 0 := z.2
    have h1 : |t z.1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    replace h1 : z.1 ∈ c.target := hct.ge h1
    have h2 := hc _ (c.map_target h1)
    rw [c.right_inv h1] at h2
    have h3 : 0 < -(t z.1)⁻¹ - 2 := by
      rw [← inv_neg, sub_pos, lt_inv_comm₀ two_pos (neg_pos.2 h0)]
      linarith
    refine ⟨(c.symm z.1).2, Subtype.ext ((hd' h3 _).trans ?_)⟩
    rw [sub_add_cancel, inv_neg, inv_inv, neg_neg, h2]
    exact c.right_inv h1
  have hσm := strictMono_of_deriv_pos hτ.deriv_pos
  have hjt {s : ℝ} {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) : t (j (s, y)).1 = σ s := by
    rw [hj' hy, hit (his hy)]
  have hal {z : O} (hz : z ∈ a.target) : t z.1 < -2 := by
    obtain ⟨p, hp, rfl⟩ := a.image_source_eq_target.ge hz
    have h1 := has'.1 hp
    refine (hat h1 p.2).trans_lt ?_
    linarith
  have hdl {z : O} (hz : z ∈ d.target) : -2⁻¹ < t z.1 := by
    obtain ⟨p, hp, rfl⟩ := d.image_source_eq_target.ge hz
    have h1 := hds'.1 hp
    refine lt_of_lt_of_eq ?_ (hdt h1 p.2).symm
    rw [neg_lt_neg_iff, inv_lt_inv₀ (by linarith) two_pos]
    linarith
  have hto : Continuous fun z : O => t z.1 := hJ.continuous_time.comp continuous_subtype_val
  have hk' (p : ℝ × ℝ × S) : (k p).1 = r (planeMap L p) :=
    (hk p (hks₀.ge trivial)).trans (hk₀ p)
  have hcross (p : ℝ × ℝ × S) (h1 : ‖L (toPlane p)‖ ≠ 1) : ∃ q ∈ i.source, r (planeMap L p) = i q ∧
      q = (σ (square (toPlane p)).im, u (decide (1 < ‖L (toPlane p)‖))
        ((square (toPlane p)).re, p.2.2)) :=
    ⟨_, hJ.source_left.ge (hu.cross_notMem (p := planeMap L p) (hL' _).1 h1),
      hJ.apply_right (planeMap L p) (hL' _).1 h1, Prod.ext (congrArg Complex.im (hLf _))
        (congrArg (fun x : ℝ => u _ (x, p.2.2)) (congrArg Complex.re (hLf (toPlane p)) :))⟩
  refine ⟨O, inferInstance, inferInstance, inferInstance, _, _, j, k, a, d,
    { hΨ.isFrameCrossing with
      exists_isCoveredCrossing := ⟨fun _ => .refl ℝ ℍ[ℝ], fun _ => .refl ℝ ℍ[ℝ], ⟨⟨F, F',
        (AgreesAlong.refl _).isCovered, (AgreesAlong.refl _).isCovered, hΨ⟩,
        fun _ => @measurable_const _ _ (borel _) (borel _) _,
        fun _ => @measurable_const _ _ (borel _) (borel _) _, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
      isCobordism := ⟨Set.ext fun q => hjs', hks.trans hks₀, fun p hp => ?_, ?_⟩
      agreesAlong := hjF
      isPositive_glued := hkF.isPositive
      exists_isCovered_glued := ⟨_, fun _ _ _ => rfl, hkF.isCovered, fun _ _ _ => rfl⟩
      source_incoming := Set.ext fun q => has'.trans (by simp)
      agreesAlong_incoming := haF
      source_outgoing := Set.ext fun q => hds'.trans (by simp)
      agreesAlong_outgoing := hdF
      incoming_apply := fun {s y} hs hy => Subtype.ext ?_
      outgoing_apply := fun {s y} hs hy => Subtype.ext ?_
      disjoint := disjoint_left.2 fun z hz hz' => ?_
      notMem := fun {s y} hs hy => ?_
      isClosed_incoming := ?_
      isClosed_outgoing := ?_
      isCompact := fun {r'} hr => ?_ }⟩
  · have h1 : (toPlane p).re ≠ 0 := fun h1 => hp (by rw [re_square, h1, zero_mul, mul_zero])
    have h2 : ‖L (toPlane p)‖ ≠ 1 ∧
        decide (1 < ‖L (toPlane p)‖) = decide (0 < (toPlane p).re) := by
      rcases h1.lt_or_gt with h1 | h1
      · exact ⟨(hL2 _ h1).ne, by rw [decide_eq_false (hL2 _ h1).not_gt, decide_eq_false h1.not_gt]⟩
      · exact ⟨(hL1 _ h1).ne', by rw [decide_eq_true (hL1 _ h1), decide_eq_true h1]⟩
    obtain ⟨q, -, h3, rfl⟩ := hcross p h2.1
    refine Subtype.ext ((hk' p).trans (h3.trans ?_))
    rw [h2.2]
    exact (hj' fun b s h4 => hp (congrArg Prod.fst (hu.apply_eq_iff.1 h4).2).symm).symm
  · ext z
    constructor
    · intro hz
      obtain ⟨q, h0, h1, h2⟩ : ∃ q : ℝ × ℝ × S, toPlane q ≠ 0 ∧ r q = z.1 ∧
          (fold (toPlane q)).re = 0 := by
        by_cases hz' : z.1 ∈ i.target
        · have h1 := i.map_target hz'
          have h2 := hit h1
          rw [i.right_inv hz'] at h2
          by_cases h3 : ∀ b s, u b (0, s) ≠ (i.symm z.1).2
          · obtain ⟨s, hs⟩ := hτ.range_eq.ge (show t z.1 ∈ Iio 0 from z.2)
            refine absurd ?_ hz
            have h4 : j (s, (i.symm z.1).2) = z := Subtype.ext ((hj' h3).trans (by
              rw [hs, h2]
              exact i.right_inv hz'))
            exact h4 ▸ j.map_source (hjs'.2 h3)
          · push Not at h3
            obtain ⟨b, x, h3⟩ := h3
            have h4 : tube (u b) ((i.symm z.1).1, 0, x) = i.symm z.1 := Prod.ext rfl h3
            obtain ⟨q, h5, h6, h7⟩ := hu.exists_cross_eq (h4.symm ▸ hJ.source_left.le h1)
            refine ⟨q, h5, (hJ.apply_right q h5 h6).trans ?_, ?_⟩
            · rw [h7, h4, i.right_inv hz']
            · exact congrArg (fun p => p.2.1) (hu.tube_eq_iff.1 h7).2
        · obtain ⟨q, hq, hqz⟩ := hJ.compl_target.le hz'
          have hq : ‖toPlane q‖ = 1 := hq
          have h0 : toPlane q ≠ 0 := norm_pos_iff.1 (hq ▸ one_pos)
          exact ⟨q, h0, hqz, ((fold_mem_slit_iff h0).2 hq).1⟩
      obtain ⟨w, hw⟩ := hLr _ h0 (by
        rw [← hJ.time_right q h0, h1]
        exact z.2)
      have h3 : planeMap L (w.im, w.re, q.2.2) = q := Prod.ext (congrArg Complex.im hw)
        (Prod.ext (congrArg Complex.re hw) rfl)
      refine ⟨(w.im, w.re, q.2.2), ?_, Subtype.ext ((hk' _).trans ((congrArg r h3).trans h1))⟩
      have h4 := congrArg Complex.re (hLf w)
      rw [hw, h2] at h4
      exact h4.symm
    · rintro ⟨p, hp, rfl⟩ hz
      have hp : (square (toPlane p)).re = 0 := hp
      obtain ⟨q, hq, h1⟩ := j.image_source_eq_target.ge hz
      have h2 : i (σ q.1, q.2) = r (planeMap L p) :=
        (hj' (hjs'.1 hq)).symm.trans ((congrArg Subtype.val h1).trans (hk' p))
      by_cases h3 : ‖L (toPlane p)‖ = 1
      · exact hJ.compl_target.ge ⟨planeMap L p, h3, rfl⟩ (h2 ▸ i.map_source (his (hjs'.1 hq)))
      · obtain ⟨q', h4, h5, rfl⟩ := hcross p h3
        have h6 := congrArg Prod.snd (i.injOn (his (hjs'.1 hq)) h4 (h2.trans h5))
        rw [hp] at h6
        exact hjs'.1 hq _ _ h6.symm
  · rw [ha' hs, hj' hy, hτ0 _ (by linarith)]
    ring_nf
  · rw [hd' hs, hj' hy, hσ1 hs]
    exact hci _ _ (abs_lt.2 (hinv hs)) hy
  · linarith [hal hz, hdl hz']
  · rintro (hz | hz)
    · have h1 := hal hz
      rw [hjt hy] at h1
      have h2 := hσm.monotone (neg_le_of_abs_le hs)
      rw [hτ0 (-1) (by norm_num)] at h2
      linarith
    · have h1 := hdl hz
      rw [hjt hy] at h1
      have h2 := hσm.monotone (le_of_abs_le hs)
      rw [hτ1 1 le_rfl] at h2
      norm_num at h1 h2
      linarith
  · convert isClosed_le hto (continuous_const (y := (-3 : ℝ))) using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : p.1 ≤ -1 := hp
      show t (a p).1 ≤ -3
      rw [hat (by linarith) p.2]
      linarith
    · intro hz
      have hz : t z.1 ≤ -3 := hz
      obtain ⟨y, hy⟩ := hat' (z := z) (by linarith)
      exact ⟨_, show t z.1 + 2 ≤ -1 by linarith, hy⟩
  · convert isClosed_le (continuous_const (y := (-3⁻¹ : ℝ))) hto using 1
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : 1 ≤ p.1 := hp
      show -3⁻¹ ≤ t (d p).1
      rw [hdt (by linarith) p.2, neg_le_neg_iff]
      exact inv_anti₀ (by norm_num) (by linarith)
    · intro hz
      have hz : -3⁻¹ ≤ t z.1 := hz
      have h0 : t z.1 < 0 := z.2
      obtain ⟨y, hy⟩ := hdt' (z := z) (lt_of_lt_of_le (by norm_num) hz)
      refine ⟨_, ?_, hy⟩
      show 1 ≤ -(t z.1)⁻¹ - 2
      rw [← inv_neg, le_sub_iff_add_le, le_inv_comm₀ (by norm_num) (neg_pos.2 h0)]
      norm_num
      linarith
  · have h1 : (a '' {p | p.1 < -r'} ∪ d '' {p | r' < p.1})ᶜ =
        {z : O | t z.1 ∈ Icc (-r' - 2) (-(r' + 2)⁻¹)} := by
      ext z
      rw [mem_compl_iff, mem_ofPred_eq, ← not_iff_comm, mem_union, mem_Icc, not_and_or, not_le,
        not_le]
      refine or_congr ⟨fun hz => ?_, ?_⟩ ⟨fun hz => ?_, ?_⟩
      · obtain ⟨y, hy⟩ := hat' (z := z) (by linarith)
        exact ⟨_, show t z.1 + 2 < -r' by linarith, hy⟩
      · rintro ⟨p, hp, rfl⟩
        have hp : p.1 < -r' := hp
        rw [hat (by linarith) p.2]
        linarith
      · have h0 : t z.1 < 0 := z.2
        obtain ⟨y, hy⟩ := hdt' (z := z) (lt_of_le_of_lt
          (neg_le_neg (inv_anti₀ two_pos (by linarith))) hz)
        refine ⟨_, ?_, hy⟩
        show r' < -(t z.1)⁻¹ - 2
        rw [← inv_neg, lt_sub_iff_add_lt, lt_inv_comm₀ (by linarith) (neg_pos.2 h0)]
        linarith
      · rintro ⟨p, hp, rfl⟩
        have hp : r' < p.1 := hp
        rw [hdt (by linarith) p.2, neg_lt_neg_iff]
        exact inv_strictAnti₀ (by linarith) (by linarith)
    rw [h1, Subtype.isCompact_iff]
    convert hJ.isCompact_time (-r' - 2) (-(r' + 2)⁻¹) using 1
    refine Subset.antisymm (image_subset_iff.2 fun z hz => hz) fun z hz => ⟨⟨z, ?_⟩, hz, rfl⟩
    have h2 : 0 < (r' + 2)⁻¹ := by positivity
    exact hz.2.trans_lt (neg_neg_iff_pos.2 h2)

/-- **The standard cobordism** of a given crossing. -/
theorem IsCoveredCrossing.exists_isStandardCobordism {r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {r' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hc : IsCoveredCrossing G F F' u v Ψ r r')
    {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hm : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => r (u b p)) (m b) univ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod I) N) (_ : T2Space N)
      (TN : MetricFrame (𝓘(ℝ, ℝ).prod I) N (n + 2)) (F₄ : QuaternionBundle TN)
      (j : OpenPartialHomeomorph (ℝ × Y) N) (k : OpenPartialHomeomorph (ℝ × ℝ × S) N)
      (a : OpenPartialHomeomorph (ℝ × Y) N) (d : OpenPartialHomeomorph (ℝ × Y') N),
      IsStandardCobordism G F F' F₄ u v Ψ m j k a d := by
  classical
  obtain ⟨F₁, F₁', h1, h2, hΨ⟩ := hc.exists_isCrossing
  obtain ⟨N, _, _, _, TN, F₂, j, k, a, d, h⟩ := hΨ.exists_isStandardCobordism
  have hu := hΨ.isPair
  have hsymm {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q) (p q : ℍ[ℝ]) :
      U.symm (p * q) = U.symm p * U.symm q := U.injective (by simp [hU])
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  have : Nonempty Y' := ⟨Ψ (u true (0, s₀))⟩
  -- the isomorphisms over the cobordism
  let U (z : N) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if z ∈ a.target then (r (a.symm z).2).symm else
    if z ∈ d.target then (r' (d.symm z).2).symm else
    if z ∈ j.target then (r (j.symm z).2).symm else .refl ℝ ℍ[ℝ]
  have hUm (z : N) (p q : ℍ[ℝ]) : U z (p * q) = U z p * U z q := by
    simp only [U]
    split_ifs
    · exact hsymm (hc.map_mul _) p q
    · exact hsymm (hc.map_mul' _) p q
    · exact hsymm (hc.map_mul _) p q
    · rfl
  have hr (p : ℍ[ℝ]) : @Measurable (ℝ × Y) ℍ[ℝ] (borel _) (borel _) fun q => (r q.2).symm p :=
    (measurable_symm_apply hc.measurable p).comp continuous_snd.borel_measurable
  have hr' (p : ℍ[ℝ]) : @Measurable (ℝ × Y') ℍ[ℝ] (borel _) (borel _) fun q => (r' q.2).symm p :=
    (measurable_symm_apply hc.measurable' p).comp continuous_snd.borel_measurable
  obtain ⟨F₄, hF₄⟩ := F₂.exists_isCovered_refl (R := U) (fun p => by
    borelize ℍ[ℝ]
    have h3 : (fun z => U z p) = fun z => if z ∈ a.target then (r (a.symm z).2).symm p else
        if z ∈ d.target then (r' (d.symm z).2).symm p else
        if z ∈ j.target then (r (j.symm z).2).symm p else p := funext fun z => by
      simp only [U]
      split_ifs <;> rfl
    rw [h3]
    exact a.measurable_ite_symm (hr p) (d.measurable_ite_symm (hr' p)
      (j.measurable_ite_symm (hr p) measurable_const))) hUm
  have hUa {q : ℝ × Y} (hq : q ∈ a.source) : U (a q) = (r q.2).symm := by
    simp only [U, if_pos (a.map_source hq), a.left_inv hq]
  have hUd {q : ℝ × Y'} (hq : q ∈ d.source) : U (d q) = (r' q.2).symm := by
    have h3 := d.map_source hq
    simp only [U, if_neg (disjoint_right.1 h.disjoint h3), if_pos h3, d.left_inv hq]
  have hUj {q : ℝ × Y} (hq : q ∈ j.source) : U (j q) = (r q.2).symm := by
    have hq' := h.isCobordism.source_left.le hq
    rcases le_or_gt |q.1| 1 with h3 | h3
    · have h4 := h.notMem h3 hq'
      simp only [U, if_neg fun h5 => h4 (.inl h5), if_neg fun h5 => h4 (.inr h5),
        if_pos (j.map_source hq), j.left_inv hq]
    rcases lt_abs.1 h3 with h3 | h3
    · have h4 : j q = d (q.1 - 1, Ψ q.2) :=
        ((h.outgoing_apply (by linarith) hq').trans (by rw [sub_add_cancel])).symm
      have h5 : (q.1 - 1, Ψ q.2) ∈ d.source := h.source_outgoing.ge ⟨sub_pos.2 h3, trivial⟩
      rw [h4, hUd h5]
      exact congrArg _ (hc.apply_eq _ hq')
    · have h4 : j q = a (q.1 + 1, q.2) :=
        ((h.incoming_apply (by linarith) hq').trans (by rw [add_sub_cancel_right])).symm
      have h5 : (q.1 + 1, q.2) ∈ a.source :=
        h.source_incoming.ge ⟨show q.1 + 1 < 0 by linarith, trivial⟩
      rw [h4, hUa h5]
  have h1' : F.cylinder.IsCovered F₁.cylinder.toMetricBundle (.refl (ℝ × Y))
      fun q => (r q.2).symm := by
    have h3 := h1.symm.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_prod_refl] at h3
  have h2' : F'.cylinder.IsCovered F₁'.cylinder.toMetricBundle (.refl (ℝ × Y'))
      fun q => (r' q.2).symm := by
    have h3 := h2.symm.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_prod_refl] at h3
  refine ⟨N, _, _, ‹_›, TN, F₄, j, k, a, d, { h with
    exists_isCoveredCrossing := ⟨r, r', hc, hm⟩
    agreesAlong := h.agreesAlong.of_isCovered hF₄ h1' fun q hq => hUj hq
    exists_isCovered_glued := ?_
    agreesAlong_incoming := h.agreesAlong_incoming.of_isCovered hF₄ h1' fun q hq => hUa hq
    agreesAlong_outgoing := h.agreesAlong_outgoing.of_isCovered hF₄ h2' fun q hq => hUd hq }⟩
  obtain ⟨l, hl, h3, hlr⟩ := h.exists_isCovered_glued
  have h4 := h3.trans hF₄.symm
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h4
  refine ⟨_, fun x p q => ?_, h4, fun z hz hz' => ?_⟩
  · show (U (k x)).symm (l x (p * q)) = _
    rw [hl, hsymm (hUm _)]
    rfl
  · set b := decide (0 < (toPlane (proj z)).re)
    set p : ℝ × S := ((square (toPlane (proj z))).re, (proj z).2.2)
    have h5 : U (k (proj z)) = (r (u b p)).symm := by
      rw [h.isCobordism.apply_right _ hz']
      refine hUj (h.isCobordism.source_left.ge fun b' s h5 => hz' ?_)
      exact (congrArg Prod.fst (hu.apply_eq_iff.1 h5).2).symm
    let w : OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod I') (ℝ × S) := (p.1, z.2.2)
    have h6 : r (u b p) = m b p := hm b w ⟨trivial, hz.2.2⟩ trivial
    rw [hlr z hz hz']
    show (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans (U (k (proj z))).symm = m b p
    rw [h5, ← h6]
    rfl

omit [CompactSpace Y] [T2Space Y] in
/-- **The cobordism back** from the crossing, with the same bundles over the ends. -/
theorem IsStandardCobordism.exists_reverse [CompactSpace Y'] [T2Space Y'] {F₄ : QuaternionBundle TN}
    {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) N}
    {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} {a : OpenPartialHomeomorph (ℝ × Y) N}
    {d : OpenPartialHomeomorph (ℝ × Y') N} (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod I) M) (_ : T2Space M)
      (TM : MetricFrame (𝓘(ℝ, ℝ).prod I) M (n + 2)) (F₅ : QuaternionBundle TM)
      (m' : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (j' : OpenPartialHomeomorph (ℝ × Y') M)
      (k' : OpenPartialHomeomorph (ℝ × ℝ × S) M) (a' : OpenPartialHomeomorph (ℝ × Y') M)
      (d' : OpenPartialHomeomorph (ℝ × Y) M),
      IsStandardCobordism G F' F F₅ v u Ψ.symm m' j' k' a' d' ∧
        ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (m' b) (fun p => m (if p.1 < 0 then b else !b) p)
          {p | p.1 ≠ 0} := by
  obtain ⟨r, r', hc, hm⟩ := h.exists_isCoveredCrossing
  obtain ⟨M, _, _, _, TM, F₅, j', k', a', d', h'⟩ :=
    hc.symm.exists_isStandardCobordism (m := fun b p => r' (v b p)) fun _ _ _ _ => rfl
  exact ⟨M, _, _, ‹_›, TM, F₅, _, j', k', a', d', h', fun b z hz hz' =>
    (hc.apply_collar b hz' _).trans (hm _ z hz trivial)⟩

/-- **The standard cobordism exists** if the bundle comes from `S` on both collars. -/
theorem IsPair.exists_isStandardCobordism [I'.Boundaryless] (hu : IsPair u)
    (hp : ∀ b, TS.cylinder.IsPositive T (u b)) {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hm : ∀ b x p q, m b x (p * q) = m b x p * m b x q)
    (hG : ∀ b, G.cylinder.IsCovered F.toMetricBundle (u b) (m b)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : OrbifoldSpace I Y') (T' : MetricFrame I Y' (n + 1))
      (F' : QuaternionBundle T') (v : Bool → OpenPartialHomeomorph (ℝ × S) Y') (Ψ : Y ≃ Y')
      (N : Type) (_ : TopologicalSpace N) (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod I) N)
      (TN : MetricFrame (𝓘(ℝ, ℝ).prod I) N (n + 2)) (F₄ : QuaternionBundle TN)
      (j : OpenPartialHomeomorph (ℝ × Y) N) (k : OpenPartialHomeomorph (ℝ × ℝ × S) N)
      (a : OpenPartialHomeomorph (ℝ × Y) N) (d : OpenPartialHomeomorph (ℝ × Y') N),
      CompactSpace Y' ∧ T2Space Y' ∧ T2Space N ∧ IsStandardCobordism G F F' F₄ u v Ψ m j k a d := by
  obtain ⟨Y', _, _, T', F', v, Ψ, r, r', _, _, h, h1⟩ := hu.exists_isCoveredCrossing hp hm hG
  obtain ⟨N, _, _, _, TN, F₄, j, k, a, d, h2⟩ := h.exists_isStandardCobordism h1
  exact ⟨Y', _, _, T', F', v, Ψ, N, _, _, TN, F₄, j, k, a, d, ‹_›, ‹_›, ‹_›, h2⟩

end FurtherProofs.Orbifold.Join
