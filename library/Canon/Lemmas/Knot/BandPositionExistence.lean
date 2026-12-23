/-
A Seifert surface can be moved into band position.
-/
import Canon.Lemmas.Knot.FlatEdgeBasic
import Canon.Lemmas.Knot.BandPosition
import Canon.Lemmas.Knot.RigidFamily
import Canon.Lemmas.Knot.FlatEdgeFrame
import Canon.Lemmas.Knot.FlattenFamily
import Canon.Lemmas.Knot.FreePolygon
import Canon.Lemmas.Knot.FlatEdgeJourney
import Canon.Lemmas.Knot.FlatEdgeDock
import Canon.Lemmas.Knot.BandScale
import Canon.Lemmas.Knot.AffineReparam
import Canon.Lemmas.Knot.ArfBoundaryClass

/-!
# A Seifert surface can be moved into band position

Let `S` be a Seifert matrix of a link `L` with at least two components, for a Seifert surface
`F`.  Diffeomorphisms of `ℝ³` that are the ends of smooth families carry `L` and `F` to a link
and a surface in band position for two different components, with the same matrix `S`.

The surface is flattened near a point of each of two components, the two flat edges are brought
to standard frames, the second edge travels along a free simple polygon to the front of the
first one, and the docked position is scaled to the standard window; an affine
reparametrisation of the two components gives the constant speeds.

## Main results

* `Knot.IsSeifertMatrix.exists_isSeifertState`: the coordinates of the boundary classes of a
  Seifert surface form a Seifert state.
* `Knot.IsSeifertState.exists_isBandPosition`: a Seifert state is carried to band position for
  any two different components.
-/

open Set Metric
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Knot

variable {n : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} {x : Fin n → Fin r → ℤ}

/-- The complement of the surface of a Seifert state is path connected. -/
theorem IsSeifertState.isPathConnected_compl {x : Fin (n + 1) → Fin r → ℤ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {F : Set (EuclideanSpace ℝ (Fin 3))}
        (h : IsSeifertState L₀ S x L F) :
    IsPathConnected Fᶜ := by
  have hF : IsCompact F := h.isCompact
  obtain ⟨-, ν, ⟨⟨g, hType⟩, hint, hedge, -⟩, -⟩ := h
  have hCne : L.carrier.Nonempty := ⟨L 0 0, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩
  have hconn : IsPreconnected (F \ L.carrier) :=
    isPreconnected_diff_of_isSurfaceWithEdgeAt
      (isConnected_iff_connectedSpace.2 hType.connectedSpace).isPreconnected hedge
  have hpre : IsPreconnected Fᶜ :=
    isPreconnected_compl_of_isSurfaceWithEdgeAt hF.isClosed hint hedge hCne hconn
  have hne : (Fᶜ).Nonempty := nonempty_compl.2 hF.ne_univ
  exact (hF.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨hne, hpre⟩

/-- From two flat edges in standard frames to the docked position. -/
theorem IsSeifertState.exists_docked {x : Fin (n + 1) → Fin r → ℤ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {i j : Fin (n + 1)} {q m : EuclideanSpace ℝ (Fin 3)}
        {ρ₁ ρ₂ R : ℝ}
    (st : IsSeifertState L₀ S x L F)
        (h1 : IsFlatEdge L F i 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ρ₁)
    (h2 : IsFlatEdge L F j q (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (-(EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) ρ₂) (hR : ρ₂ ≤ R) (hm : ‖m‖ = 1)
    (hhalf : F ∩ ball q R ⊆ {x | 0 ≤ inner ℝ m (x - q)})
        (hq : ρ₁ + R ≤ dist (0 : EuclideanSpace ℝ (Fin 3)) q) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)) (F' : Set (EuclideanSpace ℝ (Fin 3)))
        (s : ℝ), IsSeifertState L₀ S x L' F' ∧ 0 < s ∧
      F' ∩ {x | ∀ k, |x k| ≤ 9 * s} =
        {x | x 2 = 0 ∧ (0 ≤ x 1 ∨ x 1 ≤ -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s} ∧
      L'.carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} =
        {x | x 2 = 0 ∧ (x 1 = 0 ∨ x 1 = -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s} ∧
      (∃ t₁ κ₁ : ℝ, 0 < κ₁ ∧ L' i t₁ = 0 ∧ deriv (L' i) t₁ = κ₁ •
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ∧
      ∃ t₂ κ₂ : ℝ, 0 < κ₂ ∧ L' j t₂ = -(2 * s) • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∧ deriv
          (L' j) t₂ = κ₂ • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have hFc : IsClosed F := st.isCompact.isClosed
  -- the polygon
  obtain ⟨N, V, lam, y₀, hlam, hlamy, hy₀ρ, hV0, hVN, hVN1, hfree, hsimple, hdir, hgen, hPD⟩ :=
    exists_free_polygon hFc st.isPathConnected_compl h1.pos h2.pos hR h1.norm_T h1.norm_W
      h1.inner_TW hm h1.surface h2.surface hhalf hq
  -- the journey
  have h2' : IsFlatEdge L F j (V 0) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (-(EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) ρ₂ := by rw [hV0]; exact h2
  obtain ⟨ψ, δ, ρ', hψ, hδ0, hδη, hfixD, hE2, hlast⟩ :=
    h2'.exists_journey N V hFc hfree hsimple hdir hgen
        (isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (ε := lam)) hPD (η := lam / 8) (by positivity)
  have st1 := st.move hψ
  have hE1 : IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) i 0
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) lam :=
    (h1.mono hlam (hlamy.le.trans hy₀ρ.le)).of_fixed (ψ 1)
      fun x hx => hfixD x (ball_subset_closedBall hx)
  -- the docking
  have hc : V N - δ • (-(EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = -(y₀ - δ) •
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
    rw [hVN]
    module
  rw [hc] at hE2
  have hfree' : ∀ y ∈ Ico (lam / 4 - δ) (y₀ - δ), -y • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∉
      ψ 1 '' F := by
    intro y hy
    have hpos : 0 < y₀ - lam / 4 := by linarith
    have hτ := hlast ((y₀ - δ - y) / (y₀ - lam / 4))
      ⟨div_pos (by linarith [hy.2]) hpos, (div_le_one hpos).2 (by linarith [hy.1])⟩
    have heq : V N - δ • (-(EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
        ((y₀ - δ - y) / (y₀ - lam / 4)) • (V (N + 1) - V N) =
        -y • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      rw [hVN, hVN1]
      have h3 : (0 : EuclideanSpace ℝ (Fin 3)) - (lam / 4) •
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) -
              (0 - y₀ • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = (y₀ - lam / 4) •
                  (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by module
      rw [h3, smul_smul, div_mul_cancel₀ _ hpos.ne']
      module
    rwa [heq] at hτ
  obtain ⟨ψ', s, hψ', hs, hsurf, hcar, hi, hj⟩ :=
    exists_dock st1.isCompact.isClosed st1.carrier_subset hE1 hE2
      (y₁ := lam / 4 - δ) (by linarith) (by linarith) (by linarith) hfree'
  exact ⟨_, _, s, st1.move hψ', hs, hsurf, hcar, hi, hj⟩

/-- Multiplying the third row of a `3 × 3` matrix by `c` multiplies the determinant by `c`. -/
theorem det_of_smul_row (a b v : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![a, b, c • v]).det = c * (Matrix.of ![a, b, v]).det := by
  simp [Matrix.det_fin_three]
  ring

/-- A Seifert state is preserved by changes of parameter of the components of the link. -/
theorem IsSeifertState.reparam {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSeifertState L₀ S x L F) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    IsSeifertState L₀ S x (L.reparam φ hφ hpos hper) F := by
  obtain ⟨hiso, ν, ⟨hg, hint, hedge, hν, h1, ho⟩, x₀, a, b, ha, hb, hS, hco⟩ := h
  refine ⟨hiso.trans (L.isotopic_reparam φ hφ hpos hper), ν, ⟨hg, ?_, ?_, hν, h1, ?_⟩,
    x₀, a, b, ha, hb, hS, fun k d γ hd hγ i => ?_⟩
  · rw [Link.carrier_reparam]
    exact hint
  · rw [Link.carrier_reparam]
    exact hedge
  · intro γ w hγ hd
    refine ⟨(ho γ w hγ hd).1, fun i t hit => ?_⟩
    have h2 := (ho γ w hγ hd).2 i (φ i t) hit
    have hderiv : deriv (L.reparam φ hφ hpos hper i) t = deriv (φ i) t • deriv (L i) (φ i t) := by
      have hL : HasDerivAt (L i) (deriv (L i) (φ i t)) (φ i t) :=
        ((L.contDiff i).differentiable (by simp) _).hasDerivAt
      have hφ' : HasDerivAt (φ i) (deriv (φ i) t) t :=
        ((hφ i).differentiable (by simp) _).hasDerivAt
      exact (hL.scomp t hφ').deriv
    rw [hderiv, WithLp.ofLp_smul, det_of_smul_row]
    exact mul_nonneg (hpos i t).le h2
  · -- the component with the old parameter is freely homotopic to the new one in the surface
    have hLF : ∀ t, L k t ∈ F := fun t =>
      (hedge _ (mem_iUnion.2 ⟨k, mem_range_self t⟩)).mem (mem_iUnion.2 ⟨k, mem_range_self t⟩)
    let f : ℝ → ℝ → F := fun u t => ⟨L k ((1 - u) * φ k t + u * t), hLF _⟩
    have hf : Continuous (Function.uncurry f) :=
      ((L.contDiff k).continuous.comp (((continuous_const.sub continuous_fst).mul
        ((hφ k).continuous.comp continuous_snd)).add
          (continuous_fst.mul continuous_snd))).subtype_mk _
    have hp : ∀ u, Function.Periodic (f u) (2 * Real.pi) := fun u t => Subtype.ext <| by
      show L k ((1 - u) * φ k (t + 2 * Real.pi) + u * (t + 2 * Real.pi)) =
        L k ((1 - u) * φ k t + u * t)
      rw [hper k t, ← L.periodic k ((1 - u) * φ k t + u * t)]
      ring_nf
    obtain ⟨c, hc⟩ := exists_circleMap_of_periodic (hf.comp (Continuous.prodMk_right 1)) (hp 1)
    refine hco k c γ (fun t => ?_) (hγ.of_homotopic ?_) i
    · rw [hc]
      simp [f]
    · refine FundamentalGroup.homotopic_of_periodic hf hp (fun t => Subtype.ext ?_) hc
      rw [hd, Link.reparam_apply]
      simp [f]

/-- From the docked position to band position. -/
theorem IsSeifertState.exists_isBandPosition_of_docked {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {i j : Fin n} {s : ℝ} (st : IsSeifertState L₀ S x L F) (hij : i ≠ j) (hs : 0 < s)
    (hsurf : F ∩ {x | ∀ k, |x k| ≤ 9 * s} =
      {x | x 2 = 0 ∧ (0 ≤ x 1 ∨ x 1 ≤ -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s})
    (hcar : L.carrier ∩ {x | ∀ k, |x k| ≤ 9 * s} =
      {x | x 2 = 0 ∧ (x 1 = 0 ∨ x 1 = -(2 * s))} ∩ {x | ∀ k, |x k| ≤ 9 * s})
    (hi : ∃ t₁ κ₁ : ℝ, 0 < κ₁ ∧ L i t₁ = 0 ∧ deriv (L i) t₁ = κ₁ •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    (hj : ∃ t₂ κ₂ : ℝ, 0 < κ₂ ∧ L j t₂ = -(2 * s) • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∧
        deriv (L j) t₂ = κ₂ • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F' : Set (EuclideanSpace ℝ (Fin 3))),
        IsSeifertState L₀ S x L' F' ∧
      IsBandPosition L' F' i j := by
  obtain ⟨ψ, hψ, hsurf8, hcar8, hcar8', hi8, hj8⟩ := exists_scale_family hs hsurf hcar hi hj
  have st8 := st.move hψ
  have hT : ‖((EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp
  have hcoord : ∀ k : Fin 3, Continuous fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hbox : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 15 / 2} := by
    have : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 15 / 2} = ⋂ k,
        {p : EuclideanSpace ℝ (Fin 3) | |p k| < 15 / 2} := by
      ext p
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (hcoord k).abs continuous_const
  -- the component `i`
  obtain ⟨φ, hφ, hpos, hper, a, d, hd, hφid, haff⟩ :=
    exists_reparam_affine (L.mapDiffeo (ψ 1)) i (c := !₂[0, 1, 0])
        (T := (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) hT
      (O := {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 15 / 2} ∩
          {p : EuclideanSpace ℝ (Fin 3) | 0 < p 1})
      (hbox.inter (isOpen_lt continuous_const (hcoord 1))) (r := 7) (by norm_num)
      (by
        intro t ht
        refine ⟨fun k => ?_, ?_⟩
        · fin_cases k
          · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            simp
            rw [abs_lt]
            constructor <;> linarith [ht.1, ht.2]
          · simp
            norm_num
          · simp
        · simp)
      (by
        rintro x ⟨hx, hxb, hx1⟩
        have h2 := hcar8' ⟨hx, hxb⟩
        have h1 : x 1 = 1 := by
          have h3 : (0 : ℝ) < x 1 := hx1
          have h4 := h2.2
          rwa [abs_of_pos h3] at h4
        refine ⟨x 0, ?_⟩
        ext k
        fin_cases k
        · simp
        · simp [h1]
        · simpa using h2.1)
      hi8
  have st9 := st8.reparam φ hφ hpos hper
  have hLj : ((L.mapDiffeo (ψ 1)).reparam φ hφ hpos hper) j = (L.mapDiffeo (ψ 1)) j := by
    funext t
    rw [Link.reparam_apply, hφid j (Ne.symm hij)]
    rfl
  -- the component `j`
  obtain ⟨φ', hφ', hpos', hper', a', d', hd', hφid', haff'⟩ :=
    exists_reparam_affine ((L.mapDiffeo (ψ 1)).reparam φ hφ hpos hper) j
      (c := !₂[0, -1, 0]) (T := (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) hT
      (O := {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 15 / 2} ∩
          {p : EuclideanSpace ℝ (Fin 3) | p 1 < 0})
      (hbox.inter (isOpen_lt (hcoord 1) continuous_const)) (r := 7) (by norm_num)
      (by
        intro t ht
        refine ⟨fun k => ?_, ?_⟩
        · fin_cases k
          · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            simp
            rw [abs_lt]
            constructor <;> linarith [ht.1, ht.2]
          · simp
            norm_num
          · simp
        · simp)
      (by
        rintro x ⟨hx, hxb, hx1⟩
        rw [Link.carrier_reparam] at hx
        have h2 := hcar8' ⟨hx, hxb⟩
        have h1 : x 1 = -1 := by
          have h3 : x 1 < 0 := hx1
          have h4 := h2.2
          rw [abs_of_neg h3] at h4
          linarith
        refine ⟨x 0, ?_⟩
        ext k
        fin_cases k
        · simp
        · simp [h1]
        · simpa using h2.1)
      (by rw [hLj]; exact hj8)
  have st10 := st9.reparam φ' hφ' hpos' hper'
  refine ⟨_, _, st10, ⟨hsurf8, ?_, ⟨a, d, hd, fun t ht => ?_⟩, ⟨a', d', hd', fun t ht => ?_⟩⟩⟩
  · rw [Link.carrier_reparam, Link.carrier_reparam]
    exact hcar8
  · rw [Link.reparam_apply, hφid' i hij]
    have h := haff t ht
    rw [show id (a + d * t) = a + d * t from rfl, h]
    ext k
    fin_cases k <;> simp
  · have h := haff' t ht
    rw [h]
    ext k
    fin_cases k <;> simp

/-- Flat edges on two given components, in disjoint balls. -/
theorem IsSeifertState.exists_two_flatEdges {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (st : IsSeifertState L₀ S x L F) {i j : Fin n}
    (hij : i ≠ j) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F' : Set (EuclideanSpace ℝ (Fin 3)))
      (p₁ p₂ T₁ W₁ T₂ W₂ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), IsSeifertState L₀ S x L' F' ∧
      IsFlatEdge L' F' i p₁ T₁ W₁ ρ ∧ IsFlatEdge L' F' j p₂ T₂ W₂ ρ ∧ 2 * ρ ≤ dist p₁ p₂ := by
  have hne : L i 0 ≠ L j 0 := fun h => hij (L.injective h).1
  set ε : ℝ := dist (L i 0) (L j 0) / 4 with hε_def
  have hdist : 0 < dist (L i 0) (L j 0) := dist_pos.2 hne
  have hε : 0 < ε := by positivity
  -- flatten at the point of the second component
  obtain ⟨ψ, W₂, ρ₂, hψ, hfix, hρ₂, g2⟩ :=
    exists_flatten_family (L := L) (F := F) j 0 (st.isSurfaceWithEdgeAt j 0) hε
  have st1 := st.move hψ
  have hp1 : L.mapDiffeo (ψ 1) i 0 = L i 0 := by
    rw [Link.mapDiffeo_apply]
    refine hfix _ fun h => ?_
    rw [mem_ball] at h
    linarith
  -- flatten at the point of the first component
  obtain ⟨φ, W₁, ρ₁, hφ, hfix', hρ₁, g1⟩ :=
    exists_flatten_family (L := L.mapDiffeo (ψ 1)) (F := ψ 1 '' F) i 0
      (st1.isSurfaceWithEdgeAt i 0) hε
  have st2 := st1.move hφ
  rw [hp1] at g1 hfix'
  have g2' := g2.of_fixed (φ 1) fun x hx => hfix' x fun hx' => by
    rw [mem_ball] at hx hx'
    have h3 := dist_triangle_right (L i 0) (L j 0) x
    linarith [dist_comm x (L i 0), dist_comm x (L j 0)]
  have hρ : 0 < min ρ₁ ρ₂ := lt_min g1.pos g2.pos
  refine ⟨_, _, L i 0, L j 0, _, W₁, _, W₂, min ρ₁ ρ₂, st2,
    g1.mono hρ (min_le_left _ _), g2'.mono hρ (min_le_right _ _), ?_⟩
  have := min_le_left ρ₁ ρ₂
  linarith

/-- The two flat edges are brought to the frames `(e0, e1)` at the origin and
`(e0, -e1)` at a point `q`; near `q` the surface lies in a half-space. -/
theorem IsSeifertState.exists_standard_flatEdges {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {i j : Fin n} {p₁ p₂ T₁ W₁ T₂ W₂ : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ}
        (st : IsSeifertState L₀ S x L F)
    (h1 : IsFlatEdge L F i p₁ T₁ W₁ ρ) (h2 : IsFlatEdge L F j p₂ T₂ W₂ ρ)
    (hd : 2 * ρ ≤ dist p₁ p₂) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (F' : Set (EuclideanSpace ℝ (Fin 3)))
        (q m' : EuclideanSpace ℝ (Fin 3)) (ρ₁ ρ₂ R : ℝ),
      IsSeifertState L₀ S x L' F' ∧ IsFlatEdge L' F' i 0 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ρ₁ ∧
      IsFlatEdge L' F' j q (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (-(EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) ρ₂ ∧ ρ₂ ≤ R ∧ ‖m'‖ = 1 ∧
      F' ∩ ball q R ⊆ {x | 0 ≤ inner ℝ m' (x - q)} ∧ ρ₁ + R ≤ dist (0 : EuclideanSpace ℝ (Fin 3)) q
          := by
  have hρ := h1.pos
  -- the second edge is turned into the frame opposite to the first
  have hW : ‖-W₁‖ = 1 := by rw [norm_neg]; exact h1.norm_W
  have hTW : inner ℝ T₁ (-W₁) = 0 := by rw [inner_neg_right, h1.inner_TW, neg_zero]
  obtain ⟨ψ, hψ, hfix, g2, hplane⟩ := h2.exists_frame h1.norm_T hW hTW
  have st1 := st.move hψ
  have g1 : IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) i p₁ T₁ W₁ ρ :=
    h1.of_fixed (ψ 1) fun x hx => hfix x fun hx2 => by
      rw [mem_ball] at hx hx2
      have h3 := dist_triangle_right p₁ p₂ x
      linarith [dist_comm x p₁, dist_comm x p₂]
  -- a unit normal of the common plane
  obtain ⟨b, hb0, hb1⟩ := exists_orthonormalBasis_of_pair h1.norm_T h1.norm_W h1.inner_TW
  have hmT : inner ℝ (b 2) T₁ = 0 := by
    rw [← hb0]
    exact b.orthonormal.2 (by decide)
  have hmW : inner ℝ (b 2) (-W₁) = 0 := by
    rw [inner_neg_right, ← hb1, b.orthonormal.2 (by decide), neg_zero]
  -- the rigid motion
  obtain ⟨φ, A, hφ, hφA, hAT, hAW⟩ :=
    exists_rigid_family p₁ T₁ W₁ h1.norm_T h1.norm_W h1.inner_TW
  have st2 := st1.move hφ
  have k1 := g1.map_isometry (φ 1) A p₁ hφA
  have k2 := g2.map_isometry (φ 1) A p₁ hφA
  rw [hφA p₁, sub_self, map_zero, hAT, hAW] at k1
  rw [hAT, map_neg, hAW] at k2
  refine ⟨_, _, φ 1 p₂, A (b 2), ρ, ρ / 8, ρ / 4, st2, k1, k2, by linarith, ?_, ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact b.orthonormal.1 2
  · rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    have hsub : φ 1 x - φ 1 p₂ = A (x - p₂) := by
      rw [hφA, hφA, ← map_sub, sub_sub_sub_cancel_right]
    have hx2 : x ∈ ball p₂ (ρ / 4) := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rwa [hsub, LinearIsometryEquiv.norm_map] at hy
    have h0 : inner ℝ (b 2) (x - p₂) = 0 := hplane (b 2) hmT hmW ⟨hx, hx2⟩
    change 0 ≤ inner ℝ (A (b 2)) (φ 1 x - φ 1 p₂)
    rw [hsub, LinearIsometryEquiv.inner_map_map, h0]
  · rw [hφA, dist_zero_left, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
    linarith

/-- A Seifert state is carried to one in band position for two given components. -/
theorem IsSeifertState.exists_isBandPosition {x : Fin (n + 2) → Fin r → ℤ}
    {L₀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)}
    {F : Set (EuclideanSpace ℝ (Fin 3))} (st : IsSeifertState L₀ S x L F) {i j : Fin (n + 2)}
    (hij : i ≠ j) :
    ∃ (L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)) (F' : Set (EuclideanSpace ℝ (Fin 3))),
      IsSeifertState L₀ S x L' F' ∧ IsBandPosition L' F' i j := by
  obtain ⟨L₁, F₁, p₁, p₂, T₁, W₁, T₂, W₂, ρ, st1, h1, h2, hd⟩ := st.exists_two_flatEdges hij
  obtain ⟨L₂, F₂, q, m', ρ₁, ρ₂, R, st2, g1, g2, hR, hm', hhalf, hq⟩ :=
    st1.exists_standard_flatEdges h1 h2 hd
  obtain ⟨L₃, F₃, s, st3, hs, hsurf, hcar, hi, hj⟩ := st2.exists_docked g1 g2 hR hm' hhalf hq
  exact st3.exists_isBandPosition_of_docked hij hs hsurf hcar hi hj

/-- A Seifert matrix of a link is the matrix of a Seifert state: the coordinate vectors `x k` of
the components, all of them but the last together with vectors `P s` on which the skew form
`S - Sᵀ` is unimodular, form a basis. -/
theorem IsSeifertMatrix.exists_isSeifertState {q : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ (x : Fin (q + 1) → Fin r → ℤ) (F : Set (EuclideanSpace ℝ (Fin 3))) (g₀ : ℕ)
      (P : Fin g₀ ⊕ Fin g₀ → Fin r → ℤ) (σ : Fin g₀ → ℤ),
      IsSeifertState L S x L F ∧ (∀ k, σ k = 1 ∨ σ k = -1) ∧
      (∀ k, (S - S.transpose).mulVec (x k) = 0) ∧
      (∀ s s', P s ⬝ᵥ (S - S.transpose).mulVec (P s') =
        (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s s') ∧
      ∃ bb : Module.Basis ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ (Fin r → ℤ),
        ∀ s, bb s = Sum.elim P (fun k => x k.castSucc) s := by
  obtain ⟨F, ν, hF, x₀, a, b, hsm, hb, hSev⟩ := hS
  choose γ hγrep hγb using hb
  obtain ⟨x, g₀, P, σ, hx, h1, h2, h3, h4, -⟩ :=
    hF.exists_boundary_coordinates x₀ a hsm b γ hγrep hγb S hSev
  exact ⟨x, F, g₀, P, σ, ⟨Link.IsotopicB.refl L, ν, hF, x₀, a, b, hsm,
    fun i => ⟨γ i, hγrep i, hγb i⟩, hSev, hx⟩, h1, h2, h3, h4⟩

end Knot
