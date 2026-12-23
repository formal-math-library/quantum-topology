/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CollarHomotopy
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.Inner
import Canon.Lemmas.FurtherTheory.GraphHQFT.MapChange
import Canon.Lemmas.HQFT.CollarEmbedding
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# Maps of the surfaces in which a `G`-graph ends

The homotopy class of a `G`-graph restricts to one on the two surfaces of its manifold, without the
marked points in which the graph ends.  Every map in the restricted class is the restriction of a
map in the class of the `G`-graph.

## Main results

* `FurtherTheory.GraphHQFT.exists_collar_off`: a surface has a collar off a closed set.
* `FurtherTheory.GraphHQFT.exists_homotopyRel_collar`: homotopies extend from a collared subspace.
* `FurtherTheory.GraphHQFT.GGraph.exists_homotopyRel_outgoing`,
  `FurtherTheory.GraphHQFT.GGraph.exists_homotopyRel_incoming`: the maps of the surfaces.
-/

open Set Topology HQFT Manifold
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

section Collar

variable {M W : Type*} [TopologicalSpace M] [CompactSpace M]
  [TopologicalSpace.MetrizableSpace M] [TopologicalSpace W] [T2Space W] {c : M × I → W}

/-- A compact collar of a subspace contains one of the part that lies off a closed set. -/
theorem exists_collar_off (hc : Continuous c) (hi : Function.Injective c)
    (ho : ∀ U ⊆ {p : M × I | p.2 < 1}, IsOpen U → IsOpen (c '' U)) {K : Set W} (hK : IsClosed K) :
    ∃ c' : {m // c (m, 0) ∉ K} × I → ↥Kᶜ, IsClosedEmbedding c' ∧ IsOpen (c' '' {p | p.2 < 1}) ∧
      (∀ m, (c' (m, 0) : W) = c (m, 0)) ∧ ∀ p, ∃ r, (c' p : W) = c (p.1, r) := by
  let := TopologicalSpace.metrizableSpaceMetric M
  -- the height below which the collar misses the set
  let Z : Set (M × I) := c ⁻¹' K ∪ {p | p.2 = 1}
  have hZ : IsClosed Z := (hK.preimage hc).union (isClosed_eq continuous_snd continuous_const)
  have hZ₁ : ∀ m, (m, 1) ∈ Z := fun m => .inr rfl
  have hd : ∀ m (r : I), dist ((m, 0) : M × I) (m, r) = r := fun m r => by
    rw [Prod.dist_eq, dist_self, Subtype.dist_eq, Real.dist_eq]
    simp [abs_of_nonneg r.2.1, r.2.1]
  let ε : M → ℝ := fun m => Metric.infDist (m, (0 : I)) Z / 2
  have hεc : Continuous ε := by
    have := Metric.continuous_infDist_pt Z
    fun_prop
  have hε₁ : ∀ m, ε m ≤ 1 / 2 := fun m => by
    have := Metric.infDist_le_dist_of_mem (x := (m, (0 : I))) (hZ₁ m)
    rw [hd] at this
    simp only [ε]
    have h1 : ((1 : I) : ℝ) = 1 := rfl
    linarith
  have hε₀ : ∀ m, 0 ≤ ε m := fun m => div_nonneg Metric.infDist_nonneg zero_le_two
  have hεK : ∀ m, ε m = 0 → c (m, 0) ∈ K := fun m h => by
    have h' : Metric.infDist (m, (0 : I)) Z = 0 := by simpa [ε] using h
    rcases (hZ.mem_iff_infDist_zero ⟨_, hZ₁ m⟩).2 h' with h | h
    · exact h
    · exact (zero_ne_one h).elim
  have hεr : ∀ m, c (m, 0) ∉ K → ∀ r : I, (r : ℝ) ≤ ε m → c (m, r) ∉ K := fun m hm r hr h => by
    have h₁ := Metric.infDist_le_dist_of_mem (x := (m, (0 : I))) (s := Z) (y := (m, r)) (.inl h)
    rw [hd] at h₁
    have h₂ : ε m ≠ 0 := fun h => hm (hεK m h)
    have h₃ := (hε₀ m).lt_of_ne' h₂
    simp only [ε] at hr h₃
    linarith
  have hpos : ∀ m : {m // c (m, 0) ∉ K}, 0 < ε m := fun m =>
    (hε₀ m).lt_of_ne' fun h => m.2 (hεK m h)
  let s : {m // c (m, 0) ∉ K} × I → I := fun p => ⟨p.2 * ε p.1, mul_nonneg p.2.2.1 (hε₀ _),
    mul_le_one₀ p.2.2.2 (hε₀ _) ((hε₁ _).trans (by norm_num))⟩
  have hs : Continuous s := Continuous.subtype_mk (by fun_prop) _
  have hsε : ∀ p, (s p : ℝ) ≤ ε p.1 := fun p => mul_le_of_le_one_left (hε₀ _) p.2.2.2
  let c' : {m // c (m, 0) ∉ K} × I → ↥Kᶜ := fun p =>
    ⟨c (p.1, s p), hεr _ p.1.2 _ (hsε p)⟩
  have hc' : Continuous c' := Continuous.subtype_mk (by fun_prop) _
  have hi' : Function.Injective c' := fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hi (congrArg Subtype.val h))
    have h₁ : p.1 = q.1 := Subtype.ext h₁
    refine Prod.ext h₁ (Subtype.ext ?_)
    have h₂ : (p.2 : ℝ) * ε p.1 = q.2 * ε q.1 := congrArg Subtype.val h₂
    rw [← h₁] at h₂
    exact mul_right_cancel₀ (hpos _).ne' h₂
  refine ⟨c', .of_continuous_injective_isClosedMap hc' hi' (IsProperMap.isClosedMap
    (isProperMap_iff_ultrafilter.2 ⟨hc', fun u y hu => ?_⟩)), ?_, fun m => ?_, fun p => ⟨_, rfl⟩⟩
  · obtain ⟨⟨m, t⟩, -, hm⟩ := isCompact_univ.ultrafilter_le_nhds
      (u.map fun p => ((p.1 : M), s p)) (by simp)
    have hm : Filter.Tendsto (fun p => ((p.1 : M), s p)) u (𝓝 (m, t)) := hm
    have hm₁ : Filter.Tendsto (fun p : {m // c (m, 0) ∉ K} × I => (p.1 : M)) u (𝓝 m) :=
      (continuous_fst.tendsto _).comp hm
    have hm₂ : Filter.Tendsto (fun p => (s p : ℝ)) u (𝓝 t) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hm
    have hy : c (m, t) = y := tendsto_nhds_unique ((hc.tendsto _).comp hm)
      ((continuous_subtype_val.tendsto _).comp hu)
    have ht : (t : ℝ) ≤ ε m := le_of_tendsto_of_tendsto' hm₂ ((hεc.tendsto _).comp hm₁) hsε
    have hmK : c (m, 0) ∉ K := fun h => by
      have h' : ε m = 0 := by
        simp only [ε, (hZ.mem_iff_infDist_zero ⟨_, hZ₁ m⟩).1 (.inl h), zero_div]
      obtain rfl : t = 0 := Subtype.ext (le_antisymm (ht.trans h'.le) t.2.1)
      exact y.2 (hy ▸ h)
    have hp := hpos ⟨m, hmK⟩
    let r : I := ⟨t / ε m, div_nonneg t.2.1 hp.le, (div_le_one hp).2 ht⟩
    have hr : s (⟨m, hmK⟩, r) = t := Subtype.ext (div_mul_cancel₀ _ hp.ne')
    refine ⟨(⟨m, hmK⟩, r), Subtype.ext ((congrArg (fun t => c (m, t)) hr).trans hy), ?_⟩
    have h₁ : Filter.Tendsto (fun p : {m // c (m, 0) ∉ K} × I => p.1) u (𝓝 ⟨m, hmK⟩) :=
      tendsto_subtype_rng.2 hm₁
    have h₂ : Filter.Tendsto (fun p : {m // c (m, 0) ∉ K} × I => p.2) u (𝓝 r) :=
      tendsto_subtype_rng.2 ((hm₂.div ((hεc.tendsto _).comp hm₁) hp.ne').congr fun p =>
        mul_div_cancel_right₀ _ (hpos _).ne')
    exact h₁.prodMk_nhds h₂
  · have hU : IsOpen {p : M × I | c (p.1, 0) ∉ K ∧ (p.2 : ℝ) < ε p.1} :=
      (hK.isOpen_compl.preimage (by fun_prop)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) (hεc.comp continuous_fst))
    convert (ho _ (fun p hp => Subtype.coe_lt_coe.1 (hp.2.trans_le
      ((hε₁ _).trans (by norm_num)))) hU).preimage continuous_subtype_val (X := ↥Kᶜ) using 1
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨_, ⟨p.1.2, mul_lt_of_lt_one_left (hpos _) hp⟩, congrArg Subtype.val h⟩
    · rintro ⟨⟨m, t⟩, ⟨hm, ht⟩, rfl⟩
      have hp := hpos ⟨m, hm⟩
      let r : I := ⟨t / ε m, div_nonneg t.2.1 hp.le, (div_le_one hp).2 ht.le⟩
      have hr : s (⟨m, hm⟩, r) = t := Subtype.ext (div_mul_cancel₀ _ hp.ne')
      exact ⟨(⟨m, hm⟩, r), (div_lt_one hp).2 ht,
        Subtype.ext (congrArg (fun t => c (m, t)) hr)⟩
  · exact congrArg c (Prod.ext rfl (Subtype.ext (zero_mul _)))

end Collar

/-- **Homotopies extend** from a collared subspace: a homotopy of the restriction of `g` is the
restriction of a homotopy of `g` that is constant off the collar. -/
theorem exists_homotopyRel_collar {N Y X : Type*} [TopologicalSpace N] [TopologicalSpace Y]
    [TopologicalSpace X] {c : N × I → Y} (hc : IsClosedEmbedding c)
    (ho : IsOpen (c '' {p | p.2 < 1})) {g : C(Y, X)} {f g₀ : C(N, X)} (hf : ∀ m, g (c (m, 0)) = f m)
    {B : Set N} (H : f.HomotopyRel g₀ B) : ∃ (g' : C(Y, X))
      (L : g.HomotopyRel g' ((fun m => c (m, 0)) '' B ∪ (c '' {p | p.2 < 1})ᶜ)),
        ∀ t m, L (t, c (m, 0)) = H (t, m) := by
  have hcc := hc.continuous
  have hp := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
  have h0 : ∀ t : I, 2 - (t : ℝ) ≠ 0 := fun t => by linarith [t.2.2]
  -- the homotopy next to the subspace, and the map on the rest of the collar
  let F : C(I × (N × I), X) :=
    { toFun := fun p =>
        if (p.2.2 : ℝ) ≤ p.1 / 2 then H (projIcc 0 1 zero_le_one (p.1 - 2 * p.2.2), p.2.1)
        else g (c (p.2.1, projIcc 0 1 zero_le_one ((2 * p.2.2 - p.1) / (2 - p.1))))
      continuous_toFun := by
        have hd : Continuous fun p : I × (N × I) => (2 * (p.2.2 : ℝ) - p.1) / (2 - p.1) :=
          Continuous.div (by fun_prop) (by fun_prop) fun p => h0 p.1
        refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
        rintro ⟨t, m, r⟩ hr
        have hr : (r : ℝ) = t / 2 := hr
        have h₁ : projIcc (0 : ℝ) 1 zero_le_one (t - 2 * r) = 0 :=
          projIcc_of_le_left _ (by rw [hr]; linarith)
        have h₂ : projIcc (0 : ℝ) 1 zero_le_one ((2 * r - t) / (2 - t)) = 0 :=
          projIcc_of_le_left _ (by rw [hr]; simp [mul_div_cancel₀])
        show H (projIcc 0 1 zero_le_one (t - 2 * r), m) =
          g (c (m, projIcc 0 1 zero_le_one ((2 * r - t) / (2 - t))))
        rw [h₁, h₂, H.apply_zero, hf] }
  have hF₀ : ∀ t m, F (t, m, 0) = H (t, m) := fun t m => by
    show (if ((0 : I) : ℝ) ≤ t / 2 then H (projIcc 0 1 zero_le_one (t - 2 * (0 : I)), m)
      else _) = _
    rw [if_pos (show ((0 : I) : ℝ) ≤ t / 2 from div_nonneg t.2.1 zero_le_two)]
    exact congrArg (fun t => H (t, m)) (by simp)
  have hF₁ : ∀ t m, F (t, m, 1) = g (c (m, 1)) := fun t m => by
    show (if ((1 : I) : ℝ) ≤ t / 2 then _ else g (c (m, projIcc 0 1 zero_le_one
      ((2 * ((1 : I) : ℝ) - t) / (2 - t))))) = _
    have ht := t.2.2
    rw [if_neg (by rw [Icc.coe_one]; linarith), Icc.coe_one, mul_one, div_self (h0 t),
      projIcc_right]
    rfl
  have hF : ∀ m r, F (0, m, r) = g (c (m, r)) := fun m r => by
    by_cases hr : r = 0
    · rw [hr, hF₀, H.apply_zero, hf]
    show (if (r : ℝ) ≤ (0 : I) / 2 then _ else g (c (m, projIcc 0 1 zero_le_one
      ((2 * (r : ℝ) - (0 : I)) / (2 - (0 : I)))))) = _
    have hr' : 0 < (r : ℝ) := r.2.1.lt_of_ne' fun h => hr (Subtype.ext h)
    rw [if_neg (by rw [Icc.coe_zero]; linarith)]
    exact congrArg (fun r => g (c (m, r))) (by simp)
  obtain ⟨L, hL, hL'⟩ := exists_continuousMap_collar hc ho F (g.comp ⟨Prod.snd, continuous_snd⟩) hF₁
  have cases : ∀ y, (∃ p, c p = y) ∨ y ∉ c '' {p | p.2 < 1} := fun y => by
    by_cases hy : y ∈ c '' {p | p.2 < 1}
    · exact Or.inl (hy.imp fun _ h => h.2)
    · exact Or.inr hy
  refine ⟨L.comp ⟨fun y => (1, y), by fun_prop⟩,
    { toFun := L
      continuous_toFun := L.continuous
      map_zero_left := fun y => ?_
      map_one_left := fun y => rfl
      prop' := ?_ }, fun t m => (hL t (m, 0)).trans (hF₀ t m)⟩
  · obtain ⟨⟨m, r⟩, rfl⟩ | hy := cases y
    exacts [(hL 0 _).trans (hF m r), hL' 0 y hy]
  · rintro t y (⟨m, hm, rfl⟩ | hy)
    exacts [(hL t _).trans ((hF₀ t m).trans ((H.eq_fst t hm).trans (hf m).symm)), hL' t y hy]

/-- Let `c` be a collar of an end of a 3-manifold with a graph `K`.  A homotopy of the restriction
to the end of a map off `K` extends to one of the map. -/
theorem exists_homotopyRel_end {N X : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace.MetrizableSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    [TopologicalSpace X] (W : HQFT.Cobordism.{0} 2)
    {c : EuclideanHalfSpace 1 × N → W.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Function.Injective c)
    {i : N → W.W} (hi : ∀ m, c (halfLineMk 0, m) = i m) {K : Set W.W} (hK : IsClosed K)
    {g : C(↥Kᶜ, X)} {f g₀ : C({m // i m ∉ K}, X)} (hf : ∀ m : {m // i m ∉ K}, g ⟨i m, m.2⟩ = f m)
    {B : Set {m // i m ∉ K}} (H : f.HomotopyRel g₀ B) {A : Set W.W}
    (hA : ∀ a ∈ A, a ∉ range i ∧
      (a ∈ (𝓡∂ (2 + 1)).boundary W.W ∨ Disjoint (connectedComponent a) (range i))) :
    ∃ (g' : C(↥Kᶜ, X)) (L : g.HomotopyRel g' {w | (w : W.W) ∈ (fun m => i m.1) '' B ∪ A}),
      ∀ t (m : {m // i m ∉ K}), L (t, ⟨i m, m.2⟩) = H (t, m) := by
  obtain rfl : i = fun m => c (halfLineMk 0, m) := funext fun m => (hi m).symm
  have hcc : Continuous c := hc.contMDiff.continuous
  have := continuous_halfLineMk
  have hmk : ∀ r r' : I, halfLineMk r = halfLineMk r' → r = r' := fun r r' h => by
    have h := congrArg halfLineCoord h
    rw [halfLineCoord_mk_of_nonneg r.2.1, halfLineCoord_mk_of_nonneg r'.2.1] at h
    exact Subtype.ext h
  -- the points of the collar on the boundary are those of the end
  have hb : ∀ (r : I) m, c (halfLineMk r, m) ∈ (𝓡∂ (2 + 1)).boundary W.W → r = 0 := fun r m h => by
    have h : (halfLineMk r, m) ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary (EuclideanHalfSpace 1 × N) :=
      (hc.preimage_boundary (by simp)).subset h
    rw [ModelWithCorners.boundary_of_boundaryless_right] at h
    have h := (mem_boundary_euclideanHalfSpace_iff _).1 h.1
    exact hmk r 0 (halfLine_ext (h.trans (by simp)))
  let c₀ : N × I → W.W := fun p => c (halfLineMk p.2, p.1)
  have hc₀ : Continuous c₀ := by fun_prop
  obtain ⟨c', hc', ho', hc'₀, hc'r⟩ := exists_collar_off (c := c₀) hc₀ (fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hci h)
    exact Prod.ext h₂ (hmk _ _ h₁)) (fun U hU hUo => by
    have hV : IsOpen {p : EuclideanHalfSpace 1 × N | halfLineCoord p.1 < 1 ∧
        (p.2, projIcc 0 1 zero_le_one (halfLineCoord p.1)) ∈ U} := by
      have hf := continuous_halfLineCoord.comp (continuous_fst (Y := N))
      exact (isOpen_lt hf continuous_const).inter
        (hUo.preimage (continuous_snd.prodMk (continuous_projIcc.comp hf)))
    convert hc.isOpenMap _ hV using 1
    ext w
    constructor
    · rintro ⟨⟨m, r⟩, hp, rfl⟩
      have hr := halfLineCoord_mk_of_nonneg r.2.1
      refine ⟨_, ⟨hr.trans_lt (hU hp), ?_⟩, rfl⟩
      show (m, projIcc 0 1 zero_le_one (halfLineCoord (halfLineMk r))) ∈ U
      rwa [hr, projIcc_val]
    · rintro ⟨⟨h, m⟩, ⟨hh, hp⟩, rfl⟩
      refine ⟨_, hp, congrArg (fun h => c (h, m)) ?_⟩
      show halfLineMk (projIcc 0 1 zero_le_one (halfLineCoord h)) = h
      rw [projIcc_of_mem _ ⟨halfLineCoord_nonneg h, hh.le⟩, halfLineMk_coord]) hK
  have hc'i : ∀ m, c' (m, 0) = ⟨c (halfLineMk 0, m), m.2⟩ := fun m => Subtype.ext (hc'₀ m)
  obtain ⟨g', L, hL⟩ := exists_homotopyRel_collar hc' ho' (g := g)
    (fun m => (congrArg g (hc'i m)).trans (hf m)) H
  refine ⟨g', ⟨L.toHomotopy, fun t w hw => L.eq_fst t (hw.imp ?_ ?_)⟩, fun t m =>
    (congrArg (fun w => L (t, w)) (hc'i m)).symm.trans (hL t m)⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, Subtype.ext ((hc'₀ m).trans h)⟩
  · rintro hw ⟨⟨m, r'⟩, -, rfl⟩
    obtain ⟨r, hr⟩ := hc'r (m, r')
    obtain ⟨h₁, h₂ | h₂⟩ := hA _ hw
    · rw [hr] at h₁ h₂
      obtain rfl := hb r m h₂
      exact h₁ ⟨m, rfl⟩
    · refine disjoint_left.1 h₂ (IsPreconnected.subset_connectedComponent
        (isPreconnected_range (f := fun s : I => c₀ (m, s * r)) (by fun_prop)) ⟨1, ?_⟩ ⟨0, rfl⟩)
        ⟨m, ?_⟩
      · rw [hr]
        exact congrArg (fun r => c₀ (m, r)) (one_mul r)
      · exact congrArg (fun r => c₀ (m, r)) (zero_mul r).symm

namespace GGraph

variable {X : Type*} [TopologicalSpace X] {x : X} {P : GGraph X x} (hP : P.IsInner)

/-- The incoming surface of a graph in the interior lies off the graph. -/
def surfaceIncl₀ : C(P.space.base₀.M, ↥P.graph.supportᶜ) :=
  ⟨fun m => ⟨P.space.incl₀ m, incl₀_mem hP m⟩, P.space.isClosedEmbedding₀.continuous.subtype_mk _⟩

/-- The outgoing surface of a graph in the interior lies off the graph. -/
def surfaceIncl₁ : C(P.space.base₁.M, ↥P.graph.supportᶜ) :=
  ⟨fun m => ⟨P.space.incl₁ m, incl₁_mem hP m⟩, P.space.isClosedEmbedding₁.continuous.subtype_mk _⟩

/-- The outgoing surface of a graph in the interior, with the restriction of the homotopy class. -/
def outgoing : HomotopyXManifold.{0} X x 2 :=
  { P.space.base₁ with
    charClass := P.mapClass.comap (surfaceIncl₁ hP) fun p hp => .inl (.inr ⟨p, hp, rfl⟩) }

theorem disjoint_points {p : P.space.W} (hp : p ∈ P.points) {A : Set P.space.W}
    (hA : A ⊆ (𝓡∂ (2 + 1)).boundary P.space.W) :
    p ∉ A ∧ Disjoint (connectedComponent p) A :=
  have h := (P.point_mem p hp).2.1.mono_right hA
  ⟨disjoint_left.1 h mem_connectedComponent, h⟩

/-- A homotopy of the map of the outgoing surface extends to one of the map of the graph that is
constant on the incoming surface and in the base points. -/
theorem exists_homotopyRel_outgoing (g : P.mapClass.Rep) {f : C(P.space.base₁.M, X)}
    (H : (g.1.1.comp (surfaceIncl₁ hP)).HomotopyRel f P.space.base₁.basepoints) :
    ∃ (g' : P.mapClass.Rep) (L : g.1.1.HomotopyRel g'.1.1
      (Subtype.val ⁻¹' (range P.space.incl₀ ∪ (boundaryPoints P.space ∪ P.points)))),
      ∀ t m, L (t, surfaceIncl₁ hP m) = H (t, m) := by
  have := Manifold.metrizableSpace (𝓡 2) P.space.base₁.M
  have hb := P.space.range_union
  obtain ⟨c, hc, hi, hz⟩ : ∃ c : EuclideanHalfSpace 1 × P.space.base₁.M → P.space.W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c ∧ Function.Injective c ∧
        ∀ m, c (halfLineMk 0, m) = P.space.incl₁ m := P.bare.exists_baseCollar₁
  obtain ⟨g', L, hL⟩ := exists_homotopyRel_end P.space hc hi hz P.graph.isClosed_support
    (g := g.1.1) (f := (g.1.1.comp (surfaceIncl₁ hP)).comp ⟨Subtype.val, continuous_subtype_val⟩)
    (g₀ := f.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl)
    (B := Subtype.val ⁻¹' P.space.base₁.basepoints)
    ⟨H.toHomotopy.compContinuousMap _, fun t m hm => H.eq_fst t hm⟩
    (A := range P.space.incl₀ ∪ P.points) (by
      rintro _ (⟨m, rfl⟩ | ha)
      · exact ⟨disjoint_left.1 P.space.disjoint_range ⟨m, rfl⟩, .inl (hb.subset (.inl ⟨m, rfl⟩))⟩
      · exact (disjoint_points ha (subset_union_right.trans hb.subset)).imp id .inr)
  let L' : g.1.1.HomotopyRel g'
      (Subtype.val ⁻¹' (range P.space.incl₀ ∪ (boundaryPoints P.space ∪ P.points))) :=
    ⟨L.toHomotopy, fun t w hw => L.eq_fst t (by
      rcases hw with h | (⟨m, -, h⟩ | ⟨m, hm, h⟩) | h
      exacts [.inr (.inl h), .inr (.inl ⟨m, h⟩), .inl ⟨⟨m, h ▸ w.2⟩, hm, h⟩, .inr (.inr h)])⟩
  exact ⟨movedRep g L' fun w hw => .inr hw, L', fun t m => hL t ⟨m, incl₁_mem hP m⟩⟩

/-- A homotopy of the map of the incoming surface extends to one of the map of the graph that is
constant on the outgoing surface and in the base points. -/
theorem exists_homotopyRel_incoming (g : P.mapClass.Rep) {f : C(P.space.base₀.M, X)}
    (H : (g.1.1.comp (surfaceIncl₀ hP)).HomotopyRel f P.space.base₀.basepoints) :
    ∃ (g' : P.mapClass.Rep) (L : g.1.1.HomotopyRel g'.1.1
      (Subtype.val ⁻¹' (range P.space.incl₁ ∪ (boundaryPoints P.space ∪ P.points)))),
      ∀ t m, L (t, surfaceIncl₀ hP m) = H (t, m) := by
  have := Manifold.metrizableSpace (𝓡 2) P.space.base₀.M
  have hb := P.space.range_union
  obtain ⟨c, hc, hi, hz⟩ : ∃ c : EuclideanHalfSpace 1 × P.space.base₀.M → P.space.W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c ∧ Function.Injective c ∧
        ∀ m, c (halfLineMk 0, m) = P.space.incl₀ m := P.bare.exists_baseCollar₀
  obtain ⟨g', L, hL⟩ := exists_homotopyRel_end P.space hc hi hz P.graph.isClosed_support
    (g := g.1.1) (f := (g.1.1.comp (surfaceIncl₀ hP)).comp ⟨Subtype.val, continuous_subtype_val⟩)
    (g₀ := f.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun _ => rfl)
    (B := Subtype.val ⁻¹' P.space.base₀.basepoints)
    ⟨H.toHomotopy.compContinuousMap _, fun t m hm => H.eq_fst t hm⟩
    (A := range P.space.incl₁ ∪ P.points) (by
      rintro _ (⟨m, rfl⟩ | ha)
      · exact ⟨disjoint_right.1 P.space.disjoint_range ⟨m, rfl⟩, .inl (hb.subset (.inr ⟨m, rfl⟩))⟩
      · exact (disjoint_points ha (subset_union_left.trans hb.subset)).imp id .inr)
  let L' : g.1.1.HomotopyRel g'
      (Subtype.val ⁻¹' (range P.space.incl₁ ∪ (boundaryPoints P.space ∪ P.points))) :=
    ⟨L.toHomotopy, fun t w hw => L.eq_fst t (by
      rcases hw with h | (⟨m, hm, h⟩ | ⟨m, -, h⟩) | h
      exacts [.inr (.inl h), .inl ⟨⟨m, h ▸ w.2⟩, hm, h⟩, .inr (.inl ⟨m, h⟩), .inr (.inr h)])⟩
  exact ⟨movedRep g L' fun w hw => .inr hw, L', fun t m => hL t ⟨m, incl₀_mem hP m⟩⟩

/-- A map in the class of an X-manifold that is identified with a homotopy X-manifold is homotopic
to the map of the X-manifold. -/
theorem exists_homotopyRel_xHomeomorph {n : ℕ} {N : XManifold.{0} X x n}
    {M : HomotopyXManifold.{0} X x n} (e : N.toHomotopy.XHomeomorph M) (g : M.charClass.Rep) :
    Nonempty (g.1.1.HomotopyRel
      (N.charMap.comp ⟨e.toDiffeomorph.symm, e.toDiffeomorph.symm.continuous⟩) M.basepoints) := by
  have h := e.charClass_comp
  rw [← g.2] at h
  obtain ⟨H⟩ : (g.1.1.comp ⟨e.toDiffeomorph, _⟩).HomotopicRel N.charMap N.basepoints :=
    Quotient.exact h
  refine ⟨⟨((H.toHomotopy.compContinuousMap
    ⟨e.toDiffeomorph.symm, e.toDiffeomorph.symm.continuous⟩).cast
      (ContinuousMap.ext fun m => congrArg g.1.1 (e.toDiffeomorph.apply_symm_apply m)) rfl), ?_⟩⟩
  rintro t m hm
  obtain ⟨m, hm', rfl⟩ := e.image_basepoints.symm.subset hm
  exact (congrArg (fun m => H.toFun (t, m)) (e.toDiffeomorph.symm_apply_apply m)).trans
    (H.eq_fst t hm')

/-- **The map of a filled surface** extends to a map in the class of the graph. -/
theorem exists_exact₁ {N : XManifold.{0} X x 2} (e : N.toHomotopy.XHomeomorph (P.outgoing hP))
    (g : P.mapClass.Rep) : ∃ (g' : P.mapClass.Rep) (_ : g.1.1.HomotopyRel g'.1.1
      (Subtype.val ⁻¹' (range P.space.incl₀ ∪ (boundaryPoints P.space ∪ P.points)))),
      ∀ m, g'.1.1 (surfaceIncl₁ hP (e.toDiffeomorph m)) = N.charMap m := by
  obtain ⟨H⟩ := exists_homotopyRel_xHomeomorph e
    (g.comap (surfaceIncl₁ hP) fun p hp => .inl (.inr ⟨p, hp, rfl⟩))
  obtain ⟨g', L, hL⟩ := exists_homotopyRel_outgoing hP g H
  refine ⟨g', L, fun m => ?_⟩
  have h := (L.apply_one _).symm.trans ((hL 1 (e.toDiffeomorph m)).trans (H.apply_one _))
  exact h.trans (congrArg N.charMap (e.toDiffeomorph.symm_apply_apply m))

end GGraph

end FurtherTheory.GraphHQFT

end
