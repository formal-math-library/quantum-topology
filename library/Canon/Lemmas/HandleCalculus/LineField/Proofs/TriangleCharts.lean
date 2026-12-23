/-
A triangulation of a cut-open surface with a chart for each triangle.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.IndexTurn
import Canon.Lemmas.HandleCalculus.LineField.Proofs.StarTurning

/-!
# Charts for the triangles

Finitely many systems of pairs on a cut-open surface, pushes off the sheet away from finitely many
interior points and with exponents there, admit a triangulation in which each triangle has a sheet
chart containing the triangles that meet it, with lifts of the pairs when the triangle reaches
the boundary, and with one chart round each exceptional point.

## Main definitions and results

* `HandleCalculus.LineField.HasExponentAt`: exponents at a point.
* `HandleCalculus.LineField.hasExponentAt_of_hev`, `hasExponentAt_zero`: where they come from.
* `HandleCalculus.LineField.TriangleCharts`: the triangulation with its charts.
* `HandleCalculus.LineField.exists_triangleCharts`: it exists.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open scoped Real

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}

/-- In every sheet chart about `x` the product of the normal coordinates of short pushes is, on
small annuli, the power `2 c` of the coordinate about `x` times an exponential. -/
def HasExponentAt {W : SimplicialComplex ℝ E} (ω : W.Orientation 4) (X : Set E)
    (C : SimplicialComplex ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (P : (Fin k → ℝ) → ℝ → Sym2 E) (x : Fin k → ℝ) (c : ℝ) : Prop :=
  ∀ (g : (Fin 4 → ℝ) → E) (κ : Fin 3) (O : Set E) (N : Set (Fin k → ℝ)),
    IsSheetChart ω X C f g κ O N → x ∈ N → ∃ ρ > 0, ∀ δ ∈ Ioc (0 : ℝ) ρ,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (m : ℤ) (l : ℂ → ℂ),
        (m : ℝ) = 2 * c ∧ ContinuousOn l (Complex.closedAnnulus δ ρ) ∧
          ∀ z ∈ N, sheetParam g f z - sheetParam g f x ∈ Complex.closedAnnulus δ ρ →
            pairProduct g (P z s) = (sheetParam g f z - sheetParam g f x) ^ m *
              Complex.exp (l (sheetParam g f z - sheetParam g f x))

variable {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set (Fin k → ℝ)} {x : Fin k → ℝ}
  {P : (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c r : ℝ}

omit [DecidableEq E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- An injective continuous function on a compact set has a continuous inverse. -/
theorem continuousOn_invFunOn_of_isCompact {p : (Fin k → ℝ) → ℂ} {K : Set (Fin k → ℝ)}
    (hK : IsCompact K) (hc : ContinuousOn p K) (hinj : InjOn p K) :
    ContinuousOn (Function.invFunOn p K) (p '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht =>
    ⟨p '' (K ∩ t), ((hK.inter_right ht).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
      ?_⟩
  ext v
  constructor
  · rintro ⟨hv, w, hw, rfl⟩
    exact ⟨⟨w, ⟨hw, by simpa [hinj.leftInvOn_invFunOn hw] using hv⟩, rfl⟩, w, hw, rfl⟩
  · rintro ⟨⟨w, ⟨hw, hwt⟩, rfl⟩, -⟩
    exact ⟨by simpa [hinj.leftInvOn_invFunOn hw] using hwt, w, hw, rfl⟩

/-- At a point where the pairs are pushes off the sheet the exponent is zero. -/
theorem hasExponentAt_zero (h : IsCutSurface X (regionAt X x₀) C f)
    (hxB : x ∉ (C.boundary 2).space)
    (hP : ∀ᶠ z in 𝓝[C.space] x, IsPushOffAt W.space X C.space (C.boundary 2).space f P z) :
    HasExponentAt ω X C f P x 0 := by
  classical
  intro g κ O N hc hx
  have hB : IsClosed (C.boundary 2).space := isClosed_boundary h
  obtain ⟨t, ht, htsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (inter_mem (hc.mem_nhds x hx) hP)
    (mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds hxB)))
  set K := closedBall x (t / 2) ∩ C.space
  have hKsub : ∀ z ∈ K, z ∈ N ∧ IsPushOffAt W.space X C.space (C.boundary 2).space f P z ∧
      z ∉ (C.boundary 2).space := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := htsub ⟨closedBall_subset_ball (half_lt_self ht) hz.1, hz.2⟩
    exact ⟨h1, h2, h3⟩
  have hK : IsCompact K := h.isCompact_space.inter_left isClosed_closedBall
  obtain ⟨R, hR, hRpre⟩ := hc.exists_preimage h hx (U := K) (inter_mem
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x (half_pos ht))) self_mem_nhdsWithin)
  have hcore : sheetParam g f x ∈ sheetCore κ :=
    not_not.1 fun hn => hxB ((hc.mem_boundary_iff h hx).2 hn)
  obtain ⟨R', hR', hR'sub⟩ := Metric.isOpen_iff.1 (isOpen_sheetCore κ) _ hcore
  set ρ := min R R' / 2
  have hρ : 0 < ρ := by positivity
  set u₀ := sheetParam g f x
  have hcov : closedBall u₀ ρ ⊆ sheetParam g f '' K := fun v hv => by
    have hv' : dist v u₀ < min R R' :=
      lt_of_le_of_lt hv (half_lt_self (lt_min hR hR'))
    obtain ⟨z, hz, e⟩ := hRpre v (lt_of_lt_of_le hv' (min_le_left _ _))
      (sideFun_eq_zero_of_mem_sheetCore (hR'sub (lt_of_lt_of_le hv' (min_le_right _ _))))
    exact ⟨z, hz.2, e⟩
  have hpc : ContinuousOn (sheetParam g f) K :=
    (hc.continuousOn_param h).mono fun z hz => (hKsub z hz).1
  have hinj : InjOn (sheetParam g f) K := hc.injOn_param.mono fun z hz => (hKsub z hz).1
  let Z : ℂ → Fin k → ℝ := Function.invFunOn (sheetParam g f) K
  have hZ : ContinuousOn Z (closedBall u₀ ρ) :=
    (continuousOn_invFunOn_of_isCompact hK hpc hinj).mono hcov
  refine ⟨ρ, hρ, fun δ hδ => ?_⟩
  filter_upwards [hc.eventually_pairProduct h hK (fun z hz => (hKsub z hz).1)
    (disjoint_left.2 fun z hz => (hKsub z hz).2.2) (fun z hz => (hKsub z hz).2.1) (U := W.space)
    fun z _ => self_mem_nhdsWithin] with s ⟨_, hcont, hne, _⟩
  have hmaps : MapsTo (fun w => u₀ + w) (closedBall (0 : ℂ) ρ) (closedBall u₀ ρ) := fun w hw => by
    simpa [mem_closedBall_iff_norm] using hw
  have hZK : MapsTo (fun w => Z (u₀ + w)) (closedBall (0 : ℂ) ρ) K := fun w hw =>
    Function.invFunOn_mem (hcov (hmaps hw))
  obtain ⟨l, hl, hle⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_closedBall (0 : ℂ) ρ).starConvex (mem_closedBall_self hρ.le))
    (mem_closedBall_self hρ.le) (F := fun w => pairProduct g (P (Z (u₀ + w)) s))
    (hcont.comp (hZ.comp (continuous_const.add continuous_id).continuousOn hmaps) hZK)
    fun w hw => hne _ (hZK hw)
  refine ⟨0, l, by simp, hl.mono fun w hw => mem_closedBall_zero_iff.2 hw.2, fun z hz hzA => ?_⟩
  have hzb : sheetParam g f z ∈ closedBall u₀ ρ := mem_closedBall_iff_norm.2 hzA.2
  obtain ⟨w, hw, e⟩ := hcov hzb
  obtain rfl := hc.injOn_param (hKsub w hw).1 hz e
  have := hle (sheetParam g f w - u₀) (mem_closedBall_zero_iff.2 hzA.2)
  simp only [Z, add_sub_cancel, hinj.leftInvOn_invFunOn hw] at this
  rw [zpow_zero, one_mul, this]

/-- The index on all small circles gives the exponent. -/
theorem hasExponentAt_of_hev (h : IsCutSurface X (regionAt X x₀) C f)
    {g₀ : (Fin 4 → ℝ) → E} {N₀ : Set (Fin k → ℝ)}
    (hxB : x ∉ (C.boundary 2).space)
    (hg₀ : IsAdaptedChart W.space X C.space f x g₀ N₀) (hpos : ω.IsPositiveCube g₀)
    (hr : r ∈ Ioc (0 : ℝ) 1) (hfree : ∀ y ∈ N₀, y ∉ (C.boundary 2).space ∧ (y ∈ S → y = x))
    (hdisc : ∀ q ∈ closedBall (0 : ℂ) r, ∃ y ∈ N₀, f y = g₀ ![q.re, q.im, 0, 0])
    (hev : ∀ r' ∈ Ioc (0 : ℝ) r, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∃ (y : ℝ → Fin k → ℝ) (a b : ℝ → Fin 4 → ℝ) (θ : ℝ → ℝ),
        ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧ ContinuousOn θ (Icc 0 1) ∧
          θ 1 - θ 0 = 4 * π * c ∧
            ∀ t ∈ Icc (0 : ℝ) 1, y t ∈ N₀ ∧
              f (y t) = g₀ ![r' * Real.cos (2 * π * t), r' * Real.sin (2 * π * t), 0, 0] ∧
              a t ∈ Icc (-1) 1 ∧ b t ∈ Icc (-1) 1 ∧ P (y t) s = s(g₀ (a t), g₀ (b t)) ∧
              normalCoord (a t) * normalCoord (b t) ≠ 0 ∧
              normalCoord (a t) * normalCoord (b t) =
                (‖normalCoord (a t) * normalCoord (b t)‖ : ℝ) *
                  Complex.exp ((θ t : ℝ) * Complex.I))
    (hP : ∀ y ∈ C.space, y ∉ S → IsPushOffAt W.space X C.space (C.boundary 2).space f P y) :
    HasExponentAt ω X C f P x c := fun _ _ _ _ hc hx => by
  obtain ⟨ρ, hρ, -, hex⟩ :=
    hc.exists_index_exponent h hx hxB hg₀ hpos hr hfree hdisc hev hP
  exact ⟨ρ, hρ, hex⟩

variable {J : Type*}

/-- A triangulation of the surface in which every triangle has a sheet chart, containing the
triangles that meet it with the coordinate affine on them, with lifts of the pairs when the
triangle reaches the boundary, and the same for all triangles at an exceptional point. -/
structure TriangleCharts (ω : W.Orientation 4) (X : Set E) (C : SimplicialComplex ℝ (Fin k → ℝ))
    (f : (Fin k → ℝ) → E) (P : J → (Fin k → ℝ) → ℝ → Sym2 E) (S : Finset (Fin k → ℝ))
    (c : J → (Fin k → ℝ) → ℝ) where
  /-- The triangulation. -/
  K : SimplicialComplex ℝ (Fin k → ℝ)
  /-- The chart of a triangle. -/
  chart : Finset (Fin k → ℝ) → (Fin 4 → ℝ) → E
  /-- Its kind. -/
  kind : Finset (Fin k → ℝ) → Fin 3
  /-- Its open set. -/
  region : Finset (Fin k → ℝ) → Set E
  /-- Its part of the surface. -/
  domain : Finset (Fin k → ℝ) → Set (Fin k → ℝ)
  /-- The first lifts. -/
  fst : J → Finset (Fin k → ℝ) → (Fin k → ℝ) × ℝ → Fin 4 → ℝ
  /-- The second lifts. -/
  snd : J → Finset (Fin k → ℝ) → (Fin k → ℝ) × ℝ → Fin 4 → ℝ
  /-- The time of the lifts. -/
  time : J → Finset (Fin k → ℝ) → ℝ
  manifold : K.IsCombinatorialManifoldWithBoundary 2
  space_eq : K.space = C.space
  boundary_eq : (K.boundary 2).space = (C.boundary 2).space
  vertex : ∀ x ∈ S, {x} ∈ K.faces
  apart : ∀ t ∈ K.faces, ∀ x ∈ t, x ∈ S → ∀ y ∈ t,
    (y ∈ S → y = x) ∧ y ∉ (C.boundary 2).space
  boundary_face : ∀ t ∈ K.faces, (∀ y ∈ t, y ∈ (C.boundary 2).space) → t ∈ (K.boundary 2).faces
  isChart : ∀ t ∈ K.faces, t.card = 3 →
    IsSheetChart ω X C f (chart t) (kind t) (region t) (domain t)
  near : ∀ t ∈ K.faces, t.card = 3 → ∀ t' ∈ K.faces, t'.card = 3 → (∃ v ∈ t, v ∈ t') →
    convexHull ℝ (t' : Set (Fin k → ℝ)) ⊆ domain t ∧ ∃ a : (Fin k → ℝ) →ᴬ[ℝ] ℂ,
      EqOn (sheetParam (chart t) f) a (convexHull ℝ (t' : Set (Fin k → ℝ)))
  centre : ∀ t ∈ K.faces, t.card = 3 → ∀ t' ∈ K.faces, t'.card = 3 → ∀ x ∈ S, x ∈ t → x ∈ t' →
    chart t = chart t' ∧ domain t = domain t'
  exponent : ∀ t ∈ K.faces, t.card = 3 → ∀ x ∈ S, x ∈ t → ∀ j, ∃ ρ > 0,
    (∀ z ∈ domain t, ‖sheetParam (chart t) f z - sheetParam (chart t) f x‖ ≤ ρ) ∧
      ∀ δ ∈ Ioc (0 : ℝ) ρ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (m : ℤ) (l : ℂ → ℂ),
        (m : ℝ) = 2 * c j x ∧ ContinuousOn l (Complex.closedAnnulus δ ρ) ∧
          ∀ z ∈ domain t, sheetParam (chart t) f z - sheetParam (chart t) f x ∈
              Complex.closedAnnulus δ ρ →
            pairProduct (chart t) (P j z s) =
              (sheetParam (chart t) f z - sheetParam (chart t) f x) ^ m *
                Complex.exp (l (sheetParam (chart t) f z - sheetParam (chart t) f x))
  lift : ∀ t ∈ K.faces, t.card = 3 → (∃ v ∈ t, v ∈ (C.boundary 2).space) → ∀ j,
    IsSideLift C f (P j) (chart t) (kind t) (domain t) (time j t) (fst j t) (snd j t)

/-- **Charts for the triangles exist.** -/
theorem exists_triangleCharts [FiniteDimensional ℝ E] [Finite J]
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (h : IsCutSurface X (regionAt X x₀) C f)
    {P : J → (Fin k → ℝ) → ℝ → Sym2 E} {c : J → (Fin k → ℝ) → ℝ}
    (hS : ↑S ⊆ C.space \ (C.boundary 2).space)
    (hP : ∀ j, ∀ y ∈ C.space, y ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) y)
    (hexp : ∀ j, ∀ x ∈ S, HasExponentAt ω X C f (P j) x (c j x)) :
    Nonempty (TriangleCharts ω X C f P S c) := by
  classical
  have := Fintype.ofFinite J
  have hB : IsClosed (C.boundary 2).space := isClosed_boundary h
  -- a chart at each point
  have hex : ∀ y : C.space, ∃ g κ O N, ∃ Ω : Set (Fin k → ℝ),
      ∃ (ε : J → ℝ) (a b : J → (Fin k → ℝ) × ℝ → Fin 4 → ℝ),
      IsSheetChart ω X C f g κ O N ∧ IsOpen Ω ∧ (y : Fin k → ℝ) ∈ Ω ∧ Ω ∩ C.space ⊆ N ∧
        (∀ x ∈ S, x ∈ N → x = (y : Fin k → ℝ)) ∧
        ((y : Fin k → ℝ) ∈ S → Disjoint N (C.boundary 2).space ∧ ∀ j, ∃ ρ > 0,
          (∀ z ∈ N, ‖sheetParam g f z - sheetParam g f y‖ ≤ ρ) ∧
            ∀ δ ∈ Ioc (0 : ℝ) ρ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ (m : ℤ) (l : ℂ → ℂ),
              (m : ℝ) = 2 * c j y ∧ ContinuousOn l (Complex.closedAnnulus δ ρ) ∧
                ∀ z ∈ N, sheetParam g f z - sheetParam g f y ∈ Complex.closedAnnulus δ ρ →
                  pairProduct g (P j z s) = (sheetParam g f z - sheetParam g f y) ^ m *
                    Complex.exp (l (sheetParam g f z - sheetParam g f y))) ∧
        ((y : Fin k → ℝ) ∉ S → ∀ j, IsSideLift C f (P j) g κ N (ε j) (a j) (b j)) := by
    rintro ⟨y, hy⟩
    obtain ⟨g, κ, O, N, hc, hyN, -, -⟩ := exists_isSheetChart ω hW hX h hy
    have hSc : IsClosed ((↑(S.erase y) : Set (Fin k → ℝ))) := (S.erase y).finite_toSet.isClosed
    have hyS' : y ∈ (↑(S.erase y) : Set (Fin k → ℝ))ᶜ := by simp
    by_cases hyS : y ∈ S
    · choose ρ hρ hρex using fun j => hexp j y hyS g κ O N hc hyN
      have hball : {z | ∀ j, ‖sheetParam g f z - sheetParam g f y‖ < ρ j} ∈ 𝓝[C.space] y := by
        refine eventually_all.2 fun j => ?_
        have hcont : ContinuousWithinAt (sheetParam g f) C.space y :=
          ((hc.continuousOn_param h) y hyN).mono_of_mem_nhdsWithin (hc.mem_nhds y hyN)
        exact ((hcont.sub continuousWithinAt_const).norm).eventually
          (gt_mem_nhds (by simpa using hρ j))
      obtain ⟨U, hU, hyU, hUsub⟩ := mem_nhdsWithin.1 hball
      have hV : IsOpen (U ∩ (↑(S.erase y) : Set (Fin k → ℝ))ᶜ ∩ (C.boundary 2).spaceᶜ) :=
        (hU.inter hSc.isOpen_compl).inter hB.isOpen_compl
      obtain ⟨Ω, hΩ, hyΩ, hΩN⟩ := mem_nhdsWithin.1 ((hc.mono hV).mem_nhds y
        ⟨hyN, ⟨hyU, hyS'⟩, (hS hyS).2⟩)
      refine ⟨g, κ, O, _, Ω, fun _ => 0, fun _ _ => 0, fun _ _ => 0, hc.mono hV, hΩ, hyΩ, hΩN,
        fun x hx hxN => by simpa [hx] using hxN.2.1.2, fun _ =>
          ⟨disjoint_left.2 fun z hz => hz.2.2, fun j => ⟨ρ j, hρ j, fun z hz =>
            (hUsub ⟨hz.2.1.1, hc.subset hz.1⟩ j).le, fun δ hδ => ?_⟩⟩, fun h' => absurd hyS h'⟩
      filter_upwards [hρex j δ hδ] with s ⟨m, l, h1, h2, h3⟩
      exact ⟨m, l, h1, h2, fun z hz => h3 z hz.1⟩
    · choose M hM hMN ε a b hl using fun j => exists_isSideLift hc h (hP j y hy hyS) hyN
      obtain ⟨U, hU, hyU, hUsub⟩ := mem_nhdsWithin.1 (eventually_all.2 hM :
        ∀ᶠ z in 𝓝[C.space] y, ∀ j, z ∈ M j)
      have hV : IsOpen (U ∩ (↑(S.erase y) : Set (Fin k → ℝ))ᶜ) := hU.inter hSc.isOpen_compl
      obtain ⟨Ω, hΩ, hyΩ, hΩN⟩ := mem_nhdsWithin.1 ((hc.mono hV).mem_nhds y ⟨hyN, hyU, hyS'⟩)
      refine ⟨g, κ, O, _, Ω, ε, a, b, hc.mono hV, hΩ, hyΩ, hΩN,
        fun x hx hxN => by simpa [hx] using hxN.2.2, fun h' => absurd h' hyS, fun _ j => ?_⟩
      exact (hl j).mono (fun z hz => hUsub ⟨hz.2.1, hc.subset hz.1⟩ j) (hl j).pos le_rfl
  choose g κ O N Ω ε a b hc hΩ hyΩ hΩN honly hsing hlift using hex
  obtain ⟨Z, hZ⟩ := h.isCompact_space.elim_finite_subcover Ω hΩ
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyΩ ⟨y, hy⟩⟩
  obtain ⟨K, hK, hsub, hbd, hvert, hapart, hbface, hstar⟩ :=
    exists_fineTriangulation (ι := Z) (gs := fun i => g i) (κs := fun i => κ i)
      (Os := fun i => O i) (Ns := fun i => N i) h (fun i => hc i)
      (fun y hy => by
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hZ hy)
        exact mem_iUnion.2 ⟨⟨i, hi⟩, hΩN i ⟨hyi, hy⟩⟩) S hS
  have hne : Nonempty Z ∨ ∀ t ∈ K.faces, False := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hZe, t, ht, -⟩ := hcon
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
    have hvC : v ∈ C.space := hsub.space_eq ▸ mem_space_iff.2 ⟨t, ht, subset_convexHull ℝ _ hv⟩
    obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 (hZ hvC)
    exact hZe.false ⟨j, hj⟩
  -- the vertex whose chart a triangle takes
  let pick : Finset (Fin k → ℝ) → Fin k → ℝ := fun t =>
    if hx : ∃ x ∈ t, x ∈ S then hx.choose else if hv : t.Nonempty then hv.choose else 0
  have hpick : ∀ t ∈ K.faces, pick t ∈ t ∧ ∀ x ∈ S, x ∈ t → pick t = x := fun t ht => by
    by_cases hx : ∃ x ∈ t, x ∈ S
    · simp only [pick, dif_pos hx]
      exact ⟨hx.choose_spec.1, fun x hxS hxt =>
        (((hapart t ht x hxt hxS) _ hx.choose_spec.1).1 hx.choose_spec.2)⟩
    · simp only [pick, dif_neg hx, dif_pos (K.nonempty_of_mem_faces ht)]
      exact ⟨(K.nonempty_of_mem_faces ht).choose_spec, fun x hxS hxt => absurd ⟨x, hxt, hxS⟩ hx⟩
  have hvertex : ∀ t ∈ K.faces, ∀ v ∈ t, {v} ∈ K.faces := fun t ht v hv =>
    K.down_closed ht (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  rcases hne with hne | hne
  · choose! i hi using hstar
    let I : Finset (Fin k → ℝ) → Z := fun t => i (pick t)
    have hdom : ∀ t ∈ K.faces, ∀ t' ∈ K.faces, (∃ v ∈ t, v ∈ t') →
        convexHull ℝ (t' : Set (Fin k → ℝ)) ⊆ N (I t) ∧ ∃ a : (Fin k → ℝ) →ᴬ[ℝ] ℂ,
          EqOn (sheetParam (g (I t)) f) a (convexHull ℝ (t' : Set (Fin k → ℝ))) :=
      fun t ht t' ht' ⟨v, hv, hv'⟩ =>
        hi _ (hvertex t ht _ (hpick t ht).1) t ht (hpick t ht).1 v hv t' ht' hv'
    have hself : ∀ t ∈ K.faces, ∀ v ∈ t, v ∈ N (I t) := fun t ht v hv =>
      (hdom t ht t ht ⟨v, hv, hv⟩).1 (subset_convexHull ℝ _ hv)
    have hcentre : ∀ t ∈ K.faces, ∀ x ∈ S, x ∈ t → ((I t : C.space) : Fin k → ℝ) = x :=
      fun t ht x hxS hxt => (honly _ x hxS (hself t ht x hxt)).symm
    refine ⟨{
      K := K
      chart := fun t => g (I t)
      kind := fun t => κ (I t)
      region := fun t => O (I t)
      domain := fun t => N (I t)
      fst := fun j t => a (I t) j
      snd := fun j t => b (I t) j
      time := fun j t => ε (I t) j
      manifold := hK
      space_eq := hsub.space_eq
      boundary_eq := hbd
      vertex := hvert
      apart := hapart
      boundary_face := hbface
      isChart := fun t _ _ => hc _
      near := fun t ht _ t' ht' _ hv => hdom t ht t' ht' hv
      centre := fun t ht _ t' ht' _ x hxS hxt hxt' => by
        have e : I t = I t' := Subtype.ext (Subtype.ext
          ((hcentre t ht x hxS hxt).trans (hcentre t' ht' x hxS hxt').symm))
        simp only [e, and_self]
      exponent := fun t ht _ x hxS hxt j => by
        have e := hcentre t ht x hxS hxt
        have := (hsing (I t) (e.symm ▸ hxS)).2 j
        rwa [e] at this
      lift := fun t ht _ ⟨v, hv, hvB⟩ j => hlift (I t) (fun hyS =>
        disjoint_left.1 (hsing (I t) hyS).1 (hself t ht v hv) hvB) j }⟩
  · exact ⟨{
      K := K
      chart := fun _ _ => 0
      kind := fun _ => 0
      region := fun _ => ∅
      domain := fun _ => ∅
      fst := fun _ _ _ => 0
      snd := fun _ _ _ => 0
      time := fun _ _ => 0
      manifold := hK
      space_eq := hsub.space_eq
      boundary_eq := hbd
      vertex := hvert
      apart := hapart
      boundary_face := hbface
      isChart := fun t ht => (hne t ht).elim
      near := fun t ht => (hne t ht).elim
      centre := fun t ht => (hne t ht).elim
      exponent := fun t ht => (hne t ht).elim
      lift := fun t ht => (hne t ht).elim }⟩

end HandleCalculus.LineField

end
