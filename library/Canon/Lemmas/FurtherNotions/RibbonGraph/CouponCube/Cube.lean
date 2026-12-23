/-
Cubes round a coupon of a ribbon diagram over a surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Surface.CubeValues
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.RibbonGraph.Skein

/-!
# Cubes round a coupon

A small cube round a coupon of a ribbon diagram over a surface meets the diagram in this coupon and
in an initial piece of each of its legs. In a good cube these pieces are vertical, run to the bottom
and the top face, and arrive there at given points.

Let two smooth families of diagrams over a surface begin with one diagram and differ only by a
coupon and the near parts of its legs. Then for small times their diagrams are the same away from
the cube, and meet it, besides in the coupon, only in the near parts of the legs, up to the points
where these leave the cube.

## Main definitions

* `FurtherNotions.CouponCube.fromEnd`: the parameter at a given distance from an end of a ribbon.
* `FurtherNotions.CouponCube.IsCouponCube`: such a cube.

## Main results

* `FurtherNotions.CouponCube.figure_eq_of_push_eq`: an embedded cube carries different ribbon diagrams
  of the cube to different figures.
* `FurtherNotions.CouponCube.IsCouponCube.eventually_outside_eq`: families away from the cube.
* `FurtherNotions.CouponCube.IsCouponCube.eventually_near`: families in the cube.
-/

open FurtherNotions
open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB RibbonGraphB.SurfaceDiagram
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace FurtherNotions.CouponCube

/-! ### Cubes -/

section

/-- The parameter at the distance `s` from the end `e` of the unit interval. -/
def fromEnd (e : Bool) (s : ℝ) : ℝ :=
  level e - outward e * s

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The cube `ε` over the surface contains the coupon `c` of the diagram `S` in its interior and
meets `S` otherwise only in an initial piece of each leg of `c`, of a length between `b'` and `b`.
Such a piece is vertical in the cube, framed by the first coordinate direction, and the `i`-th leg
at the base `top` leaves the cube at the point of the face `top` with second coordinate
`x top i`. -/
structure IsCouponCube (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons)
    (x : ∀ top, Fin (S.graph.legs c top).length → ℝ) (ε : ℝ × ℝ × ℝ → M × ℝ) (b' b : ℝ) :
    Prop where
  isSurfaceCube : IsSurfaceCube U ε
  pos : 0 < b'
  lt : b' < b
  lt_half : b < 1 / 2
  plaque : ∀ q ∈ unitSquare, ∃ z ∈ openCube, ε z = S.plaque c q ∧
    ∃ w : ℝ × ℝ × ℝ, 0 < w.2.2 ∧ spaceDeriv ε z w = spaceDeriv (S.plaque c) q (0, 1)
  plaque_notMem : ∀ c', c' ≠ c → ∀ q ∈ unitSquare, S.plaque c' q ∉ ε '' Icc 0 1
  strand_notMem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ e top, (r, e) ∈ S.graph.legs c top → b ≤ |s - level e|) → S.strand r s ∉ ε '' Icc 0 1
  leg : ∀ top (i : Fin (S.graph.legs c top).length), ∃ m ∈ Ioo b' b,
    S.strand ((S.graph.legs c top).get i).1 (fromEnd ((S.graph.legs c top).get i).2 m) =
        ε (1 / 2, x top i, level top) ∧
      (∀ s ∈ Ico 0 m, ∃ t ∈ Ioo (0 : ℝ) 1,
        S.strand ((S.graph.legs c top).get i).1 (fromEnd ((S.graph.legs c top).get i).2 s) =
          ε (1 / 2, x top i, t)) ∧
      (∀ s ∈ Icc 0 m, ∀ t ∈ Icc (0 : ℝ) 1,
        S.strand ((S.graph.legs c top).get i).1 (fromEnd ((S.graph.legs c top).get i).2 s) =
          ε (1 / 2, x top i, t) → ∃ a > (0 : ℝ), ∃ d : ℝ,
        S.framing ((S.graph.legs c top).get i).1 (fromEnd ((S.graph.legs c top).get i).2 s) =
          a • spaceDeriv ε (1 / 2, x top i, t) (1, 0, 0) +
            d • spaceDeriv (S.strand ((S.graph.legs c top).get i).1)
              (fromEnd ((S.graph.legs c top).get i).2 s) 1) ∧
      ∀ s ∈ Ioc m b,
        S.strand ((S.graph.legs c top).get i).1 (fromEnd ((S.graph.legs c top).get i).2 s) ∉
          ε '' Icc 0 1

end

/-! ### Families away from the cube -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
  {ε : ℝ × ℝ × ℝ → M × ℝ}

/-- An embedded cube carries different ribbon diagrams of the cube to different figures. -/
theorem figure_eq_of_push_eq (hε : IsSurfaceCube U ε) {A B A' B' : Boundary C} {E : Diagram A B}
    {E' : Diagram A' B'} (h : E.figure.push ε = E'.figure.push ε) : E.figure = E'.figure := by
  have key {A B A' B' : Boundary C} {E : Diagram A B} {E' : Diagram A' B'}
      (h : E.figure.push ε = E'.figure.push ε) :
      E.figure.1 ⊆ E'.figure.1 ∧ E.figure.2 ⊆ E'.figure.2 := by
    refine ⟨fun z hz => ?_, fun w hw => ?_⟩
    · have hm : (ε z.1, spaceDeriv ε z.1 z.2.1, spaceDeriv ε z.1 z.2.2.1, z.2.2.2) ∈
          (E'.figure.push ε).1 := h ▸ ⟨z, hz, rfl⟩
      obtain ⟨b, hb, e⟩ := hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      have hx := E.mem_Icc_of_mem_figure.1 z hz
      have hp : b.1 = z.1 := hε.2.2.1 (E'.mem_Icc_of_mem_figure.1 b hb) hx e1
      rw [hp] at e2 e3
      have hbz : b = z := Prod.ext hp (Prod.ext (hε.spaceDeriv_injective hx e2)
        (Prod.ext (hε.spaceDeriv_injective hx e3) e4))
      exact hbz ▸ hb
    · have hm : (ε ∘ w.1, w.2) ∈ (E'.figure.push ε).2 := h ▸ ⟨w, hw, rfl⟩
      obtain ⟨b, hb, e⟩ := hm
      simp only [Prod.mk.injEq] at e
      have hbw : b = w := Prod.ext (funext fun q => hε.2.2.1 (E'.mem_Icc_of_mem_figure.2 b hb q)
        (E.mem_Icc_of_mem_figure.2 w hw q) (congrFun e.1 q)) e.2
      exact hbw ▸ hb
  exact Prod.ext (Subset.antisymm (key h).1 (key h.symm).1)
    (Subset.antisymm (key h).2 (key h.symm).2)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A B}
  {c : Fin S.graph.coupons} {x : ∀ top, Fin (S.graph.legs c top).length → ℝ} {b' b : ℝ}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The distance to an end of the unit interval as a parameter. -/
theorem fromEnd_abs_sub {e : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fromEnd e |s - level e| = s := by
  cases e
  · simp [fromEnd, level, outward, abs_of_nonneg hs.1]
  · simp [fromEnd, level, outward, abs_of_nonpos (sub_nonpos.2 hs.2)]

/-- The curves, framings and squares of a diagram that is a member of a family. -/
theorem eq_of_data_eq {γ : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ}
    {ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ}
    {t : ℝ} (h : S.data = dataAt S.colouring γ ν κ t) :
    (∀ r s, S.strand r s = γ r (t, s)) ∧ (∀ r s, S.framing r s = ν r (t, s)) ∧
      ∀ c q, S.plaque c q = κ c (t, q) := by
  have h' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  simp only [Prod.mk.injEq] at h'
  exact ⟨fun r s => congrFun (congrFun h'.2.1 r) s, fun r s => congrFun (congrFun h'.2.2.1 r) s,
    fun c q => congrFun (congrFun h'.2.2.2 c) q⟩

/-- In a family of diagrams the near parts of the legs of the coupon `c` stay in the cube for small
times, and so does the coupon. -/
theorem IsCouponCube.eventually_mem (H : IsCouponCube S c x ε b' b)
    (hx : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1) {γ : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ}
    {ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ}
    (hs : IsSmoothFamily univ γ ν κ) (h0 : S.data = dataAt S.colouring γ ν κ 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ), (∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ s ∈ Icc (0 : ℝ) 1,
      |s - level e| ≤ b' → γ r (p, s) ∈ ε '' openCube) ∧
        ∀ q ∈ unitSquare, κ c (p, q) ∈ ε '' openCube := by
  have hO : IsOpen (ε '' openCube) := H.isSurfaceCube.isOpen_image
  obtain ⟨h1, -, h3⟩ := eq_of_data_eq h0
  refine Filter.Eventually.and (Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun e =>
    Filter.eventually_all.2 fun top => ?_) ?_
  · by_cases hr : (r, e) ∈ S.graph.legs c top
    swap
    · exact Filter.Eventually.of_forall fun p h => (hr h).elim
    have hc : Continuous (γ r) := by
      have h := hs.strand r
      rw [univ_prod_univ] at h
      exact (contMDiffOn_univ.1 h.1).continuous.prodMk (contDiffOn_univ.1 h.2).continuous
    have hL : IsCompact (Icc (0 : ℝ) 1 ∩ {s | |s - level e| ≤ b'}) :=
      isCompact_Icc.inter_right (isClosed_le (by fun_prop) continuous_const)
    refine (hL.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun p s => γ r (p, s) ∈ ε '' openCube) fun s hs' => ?_).mono
        fun p hp _ s hs' hb => hp s ⟨hs', hb⟩
    refine hc.continuousAt.eventually_mem (hO.mem_nhds ?_)
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hr
    obtain ⟨m, hm, -, h, -⟩ := H.leg top i
    obtain ⟨t, ht, h⟩ := h |s - level e| ⟨abs_nonneg _, hs'.2.trans_lt hm.1⟩
    rw [hi, fromEnd_abs_sub hs'.1] at h
    rw [← h1, h]
    exact ⟨(1 / 2, x top i, t), ⟨⟨⟨by norm_num, by norm_num⟩, hx top i⟩, ht⟩, rfl⟩
  · have hc : Continuous (κ c) := by
      have h := hs.plaque c
      rw [univ_prod_univ] at h
      exact (contMDiffOn_univ.1 h.1).continuous.prodMk (contDiffOn_univ.1 h.2).continuous
    have hL : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
    refine hL.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun p q => κ c (p, q) ∈ ε '' openCube) fun q hq => ?_
    refine hc.continuousAt.eventually_mem (hO.mem_nhds ?_)
    obtain ⟨z, hz, h, -⟩ := H.plaque q hq
    exact ⟨z, hz, h.trans (h3 c q)⟩

/-- Half of `IsCouponCube.eventually_outside_eq`. -/
theorem outside_subset {K : Set (M × ℝ)} {γ γ' : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ}
    {ν ν' : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ κ' : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ} {p : ℝ}
    (hD : ∃ D : SurfaceDiagram U A B, D.data = dataAt S.colouring γ ν κ p)
    (hD' : ∃ D : SurfaceDiagram U A B, D.data = dataAt S.colouring γ' ν' κ' p)
    (hκ : ∀ c', c' ≠ c → κ c' = κ' c')
    (hγ : ∀ r s, (∀ e top, (r, e) ∈ S.graph.legs c top → b' ≤ |s - level e|) →
      γ r (p, s) = γ' r (p, s) ∧ ν r (p, s) = ν' r (p, s))
    (hK : ∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ s ∈ Icc (0 : ℝ) 1, |s - level e| ≤ b' →
      γ r (p, s) ∈ K) (hKc : ∀ q ∈ unitSquare, κ c (p, q) ∈ K) :
    ((ofData _ hD).figure.outside K).1 ⊆ ((ofData _ hD').figure.outside K).1 ∧
      ((ofData _ hD).figure.outside K).2 ⊆ ((ofData _ hD').figure.outside K).2 := by
  refine ⟨?_, ?_⟩
  · rintro z ⟨⟨r, s, hs, α, hα, β, hβ, w, rfl⟩, hz⟩
    have hfar : ∀ e top, (r, e) ∈ S.graph.legs c top → b' < |s - level e| := fun e top h =>
      lt_of_not_ge fun h' => hz (hK r e top h s hs h')
    have hev : ∀ᶠ s' in 𝓝 s, ∀ e top, (r, e) ∈ S.graph.legs c top → b' ≤ |s' - level e| := by
      refine Filter.eventually_all.2 fun e => Filter.eventually_all.2 fun top => ?_
      by_cases h : (r, e) ∈ S.graph.legs c top
      · have hc : Continuous fun s' : ℝ => |s' - level e| := by fun_prop
        filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hfar e top h))] with s' hs' _
        exact hs'.le
      · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
    have h1 := hγ r s hev.self_of_nhds
    have h2 : spaceDeriv (fun s => γ r (p, s)) s 1 = spaceDeriv (fun s => γ' r (p, s)) s 1 :=
      spaceDeriv_congr (hev.mono fun s' hs' => (hγ r s' hs').1) 1
    refine ⟨⟨r, s, hs, α, hα, β, hβ, w, ?_⟩, hz⟩
    show (γ r (p, s), (α * outward (S.graph.dir r)) • spaceDeriv (fun s => γ r (p, s)) s 1,
        β • ν r (p, s) + w • spaceDeriv (fun s => γ r (p, s)) s 1, S.colouring.ribbon r) =
      (γ' r (p, s), (α * outward (S.graph.dir r)) • spaceDeriv (fun s => γ' r (p, s)) s 1,
        β • ν' r (p, s) + w • spaceDeriv (fun s => γ' r (p, s)) s 1, S.colouring.ribbon r)
    rw [h1.1, h1.2, h2]
  · rintro w ⟨⟨c', rfl⟩, hw⟩
    have hc : c' ≠ c := by
      rintro rfl
      have hq : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact disjoint_left.1 hw ⟨⟨0, hq⟩, rfl⟩ (hKc 0 hq)
    refine ⟨⟨c', Prod.ext (funext fun q => ?_) rfl⟩, hw⟩
    exact (congrFun (hκ c' hc) (p, q.1)).symm

/-- **Away from the cube nothing differs.** Let two smooth families of diagrams on one coloured
graph begin with the diagram `S` and differ only by the coupon `c` and by its legs at distances
less than `b'` from it. Then, for small times, their diagrams are the same away from a cube round
the coupon that contains these parts of the legs. -/
theorem IsCouponCube.eventually_outside_eq (H : IsCouponCube S c x ε b' b)
    (hx : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1) {γ γ' : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ}
    {ν ν' : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ κ' : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ} (hs : IsSmoothFamily univ γ ν κ)
    (hs' : IsSmoothFamily univ γ' ν' κ')
    (hD : ∀ p, ∃ D : SurfaceDiagram U A B, D.data = dataAt S.colouring γ ν κ p)
    (hD' : ∀ p, ∃ D : SurfaceDiagram U A B, D.data = dataAt S.colouring γ' ν' κ' p)
    (h0 : S.data = dataAt S.colouring γ ν κ 0) (h0' : S.data = dataAt S.colouring γ' ν' κ' 0)
    (hκ : ∀ c', c' ≠ c → κ c' = κ' c')
    (hγ : ∀ r p s, (∀ e top, (r, e) ∈ S.graph.legs c top → b' ≤ |s - level e|) →
      γ r (p, s) = γ' r (p, s) ∧ ν r (p, s) = ν' r (p, s)) :
    ∀ᶠ p in 𝓝 (0 : ℝ), (ofData _ (hD p)).figure.outside (ε '' Icc 0 1) =
      (ofData _ (hD' p)).figure.outside (ε '' Icc 0 1) := by
  have hO : ε '' openCube ⊆ ε '' Icc 0 1 := image_mono openCube_subset_Icc
  filter_upwards [H.eventually_mem hx hs h0, H.eventually_mem hx hs' h0'] with p h h'
  have h1 := outside_subset (hD p) (hD' p) hκ (fun r s hrs => hγ r p s hrs)
    (fun r e top hr s hs hb => hO (h.1 r e top hr s hs hb)) fun q hq => hO (h.2 q hq)
  have h2 := outside_subset (hD' p) (hD p) (fun c' hc => (hκ c' hc).symm)
    (fun r s hrs => ⟨(hγ r p s hrs).1.symm, (hγ r p s hrs).2.symm⟩)
    (fun r e top hr s hs hb => hO (h'.1 r e top hr s hs hb)) fun q hq => hO (h'.2 q hq)
  exact Prod.ext (h1.1.antisymm h2.1) (h1.2.antisymm h2.2)

end

/-! ### Families in the cube -/

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {U : Opens M}
  {ε : ℝ × ℝ × ℝ → M × ℝ} [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M]
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {S : SurfaceDiagram U A B}
  {c : Fin S.graph.coupons} {x : ∀ top, Fin (S.graph.legs c top).length → ℝ} {b' b : ℝ}

/-- In a family of diagrams that stands still in the middle parts of the legs of the coupon `c`,
for small times only the near parts of these legs and the coupon itself lie in the cube. The leg `i`
at the base `top` leaves the cube at the distance `m top i` from its end. -/
theorem IsCouponCube.eventually_near (H : IsCouponCube S c x ε b' b)
    {γ : Fin S.graph.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin S.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : Fin S.graph.coupons → ℝ × ℝ × ℝ → M × ℝ} (hs : IsSmoothFamily univ γ ν κ)
    (h0 : S.data = dataAt S.colouring γ ν κ 0)
    (hstill : ∀ r e top, (r, e) ∈ S.graph.legs c top → ∀ p s, b' ≤ |s - level e| →
      |s - level e| ≤ b → γ r (p, s) = γ r (0, s))
    {m : ∀ top, Fin (S.graph.legs c top).length → ℝ} (hm : ∀ top i, b' ≤ m top i)
    (hout : ∀ top i, ∀ s ∈ Ioc (m top i) b, S.strand ((S.graph.legs c top).get i).1
      (fromEnd ((S.graph.legs c top).get i).2 s) ∉ ε '' Icc 0 1) :
    ∀ᶠ p in 𝓝 (0 : ℝ), (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r (p, s) ∈ ε '' Icc 0 1 →
      ∃ top i, r = ((S.graph.legs c top).get i).1 ∧
        ∃ σ ∈ Icc 0 (m top i), s = fromEnd ((S.graph.legs c top).get i).2 σ) ∧
      ∀ c', c' ≠ c → ∀ q ∈ unitSquare, κ c' (p, q) ∉ ε '' Icc 0 1 := by
  have hK : IsClosed (ε '' Icc 0 1) :=
    (isCompact_Icc.image H.isSurfaceCube.contMDiff.continuous).isClosed
  obtain ⟨h1, -, h3⟩ := eq_of_data_eq h0
  refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun c' => ?_)
  · have hfar : ∀ᶠ p in 𝓝 (0 : ℝ), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
        (∀ e top, (r, e) ∈ S.graph.legs c top → b ≤ |s - level e|) →
          γ r (p, s) ∉ ε '' Icc 0 1 := by
      refine Filter.eventually_all.2 fun r => ?_
      have hc : Continuous (γ r) := by
        have h := hs.strand r
        rw [univ_prod_univ] at h
        exact (contMDiffOn_univ.1 h.1).continuous.prodMk (contDiffOn_univ.1 h.2).continuous
      have hL : IsCompact (Icc (0 : ℝ) 1 ∩
          {s | ∀ e top, (r, e) ∈ S.graph.legs c top → b ≤ |s - level e|}) := by
        refine isCompact_Icc.inter_right ?_
        simp only [ofPred_forall]
        exact isClosed_iInter fun e => isClosed_iInter fun top => isClosed_iInter fun _ =>
          isClosed_le continuous_const (by fun_prop)
      refine (hL.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
        (P := fun p s => γ r (p, s) ∉ ε '' Icc 0 1) fun s hs' => ?_).mono
          fun p hp s hs' h => hp s ⟨hs', h⟩
      refine hc.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds ?_)
      rw [← h1]
      exact H.strand_notMem r s hs'.1 hs'.2
    filter_upwards [hfar] with p hp r s hs' hr
    obtain ⟨e, top, hleg, hb⟩ : ∃ e top, (r, e) ∈ S.graph.legs c top ∧ |s - level e| < b := by
      by_contra! h
      exact hp r s hs' h hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hleg
    refine ⟨top, i, by rw [hi], |s - level e|, ⟨abs_nonneg _, ?_⟩, by rw [hi, fromEnd_abs_sub hs']⟩
    by_contra! hlt
    refine hout top i |s - level e| ⟨hlt, hb.le⟩ ?_
    rw [hi, fromEnd_abs_sub hs', h1, ← hstill r e top hleg p s ((hm top i).trans hlt.le) hb.le]
    exact hr
  · by_cases hc' : c' = c
    · exact Filter.Eventually.of_forall fun p h => (h hc').elim
    have hc : Continuous (κ c') := by
      have h := hs.plaque c'
      rw [univ_prod_univ] at h
      exact (contMDiffOn_univ.1 h.1).continuous.prodMk (contDiffOn_univ.1 h.2).continuous
    have hL : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
    refine (hL.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun p q => κ c' (p, q) ∉ ε '' Icc 0 1) fun q hq => ?_).mono fun p hp _ => hp
    refine hc.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds ?_)
    rw [← h3]
    exact H.plaque_notMem c' hc' q hq

end

end FurtherNotions.CouponCube

end
