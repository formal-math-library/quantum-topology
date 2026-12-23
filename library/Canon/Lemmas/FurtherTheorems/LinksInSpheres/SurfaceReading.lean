/-
A surface of a 4-manifold read as a link cobordism, and readings in changed coordinates.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Coordinates
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PolarDet
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellReading
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Surfaces read in product coordinates

Coordinates on a 4-manifold, or on a region of it, that are a product of the 3-sphere and an
interval, with a chart of the sphere less a point, read a surface as a link cobordism of `ℝ³`.
Let a frame read a surface in coordinates `Θ` and let other coordinates be `Θ` after a map `D` of
the shell.  The cobordism read in those coordinates and the shell reading of `D` in the frame have
the same levels and, by the orientation of the one surface, the same co-orientation, so they are
isotopic.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.IsReadIn C Θ τ S`: `S` is the surface `C` read in `Θ` and `τ`.
* `FurtherTheorems.LinksInSpheres.cone_iff_surface`: the cobordism laid in the shell is the surface.
* `FurtherTheorems.LinksInSpheres.isotopicB_of_chartChange`: the reading in the changed coordinates.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- Two pairs of positive frames with one positive frame of the kernel have images of positive
determinant. -/
theorem pairDet_pos_of_frameDet_pos {D : R3 × ℝ →L[ℝ] ℝ × ℝ} {u w n₁ n₂ a b : R3 × ℝ}
    (hu : D u = 0) (hw : D w = 0) (hli : ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0)
    (h₁ : D n₁ = (1, 0)) (h₂ : D n₂ = (0, 1)) (hn : 0 < frameDet u w n₁ n₂)
    (hab : 0 < frameDet u w a b) : 0 < pairDet (D a) (D b) := by
  obtain ⟨p, q, ea⟩ := exists_eq_of_apply_eq hu hw hli h₁ h₂ a
  obtain ⟨p', q', eb⟩ := exists_eq_of_apply_eq hu hw hli h₁ h₂ b
  have e : frameDet u w a b = pairDet (D a) (D b) * frameDet u w n₁ n₂ := by
    conv_lhs => rw [ea, eb, frameDet_change_right]
    rfl
  rw [e] at hab
  exact (mul_pos_iff_of_pos_right hn).1 hab

/-- Two families with one level link give one co-orientation there. -/
theorem pairDet_pos_of_isLevelLink {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {W : LevelFamily Q} {W' : LevelFamily Q'} {q : Q}
    {q' : Q'} {L : SpaceLink} (hr' : W'.IsRegular q') (hL : W.IsLevelLink q L)
    (hL' : W'.IsLevelLink q' L) {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g)
    {U' : Set (Q' × R3)} {g' : Q' × R3 → ℝ × ℝ} (hg' : W'.IsEquation U' g') {x : R3}
    (hx : (q, x) ∈ W.carrier) (hU : (q, x) ∈ U) (hU' : (q', x) ∈ U') {a b : R3}
    (ha : fderiv ℝ g (q, x) (0, a) = (1, 0)) (hb : fderiv ℝ g (q, x) (0, b) = (0, 1)) :
    0 < pairDet (fderiv ℝ g' (q', x) (0, a)) (fderiv ℝ g' (q', x) (0, b)) := by
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((Set.ext_iff.1 hL.1 x).2 hx)
  set v := deriv (L.2 i) s
  have hmem : ∀ s', (q', L.2 i s') ∈ W'.carrier := fun s' =>
    (Set.ext_iff.1 hL'.1 (L.2 i s')).1 (mem_iUnion.2 ⟨i, s', rfl⟩)
  obtain ⟨n₁, hn₁⟩ := hr'.2 U' g' hg' _ ⟨hU', hmem s⟩ (1, 0)
  obtain ⟨n₂, hn₂⟩ := hr'.2 U' g' hg' _ ⟨hU', hmem s⟩ (0, 1)
  set D := fderiv ℝ (g' ∘ pathPoint fun _ : ℝ => q') (L.2 i s, (0 : ℝ))
  have hD : ∀ z : R3 × ℝ, D z = fderiv ℝ g' (q', L.2 i s) (0, z.1) := fun z => by
    rw [LevelFamily.fderiv_comp_pathPoint contDiff_const hg' (z := (L.2 i s, (0 : ℝ))) hU']
    simp [pathPoint]
  have hd : HasDerivAt (fun s' => (L.2 i s', (0 : ℝ))) (v, 0) s :=
    ((L.2.contDiff i).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s 0)
  have hDv : D (v, 0) = 0 := by
    have h := LevelFamily.fderiv_eqn_eq_zero (contDiff_const (c := q')) hd.differentiableAt
      (Eventually.of_forall hmem) hg' hU' (1 : ℝ)
    rwa [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  have hDt : D (0, 1) = 0 := by rw [hD]; exact map_zero _
  have hli : ∀ y z : ℝ, y • ((v, 0) : R3 × ℝ) + z • ((0, 1) : R3 × ℝ) = 0 → y = 0 ∧ z = 0 := by
    intro y z h
    simp [Prod.ext_iff] at h
    exact ⟨h.1.resolve_right (L.2.deriv_ne_zero i s), h.2⟩
  have hf : ∀ c d : R3, frameDet (v, 0) (0, 1) (c, 0) (d, 0) = planeDet v c d := fun c d => by
    have h := frameDet_collar v c d 1 0 0 1
    simpa using h
  have h := pairDet_pos_of_frameDet_pos hDv hDt hli (n₁ := (n₁, 0)) (n₂ := (n₂, 0))
    (a := (a, 0)) (b := (b, 0)) ((hD _).trans hn₁) ((hD _).trans hn₂)
    ((hf n₁ n₂).symm ▸ hL'.2 U' g' hg' i s hU' n₁ n₂ hn₁ hn₂)
    ((hf a b).symm ▸ hL.2 U g hg i s hU a b ha hb)
  rwa [hD, hD] at h

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace 4) Z]
  [IsManifold (𝓡∂ 4) ∞ Z]

/-- The link cobordism `S` is the surface `C` read in the coordinates `Θ` and the chart `τ` of the
sphere: in the slab it consists of the points that go to `C`, and between the ends a positive basis
of it, taken in the other order, goes to a positive basis of `C`. -/
structure IsReadIn (C : OrientedSurface (𝓡∂ 4) Z) (Θ : S₃ × ℝ → Z) (τ : R3 → S₃) {m n : ℕ}
    {K : Knot.Link (𝓡 3) R3 m} {K' : Knot.Link (𝓡 3) R3 n} (S : Knot.LinkCobordism K K') :
    Prop where
  /-- The points. -/
  mem_iff : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ Θ (τ x, t) ∈ C.carrier
  /-- The orientation. -/
  mem_frames : ∀ (U : Set (ℝ × ℝ)) (φ : ℝ × ℝ → R3 × ℝ),
    Knot.IsPositiveChart S.carrier S.coframe U φ → ∀ v ∈ U, (φ v).2 ∈ Ioo (0 : ℝ) 1 →
      let F : ℝ × ℝ → Z := fun w => Θ (τ (φ w).1, (φ w).2)
      ((⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((0, 1) : ℝ × ℝ)⟩,
        ⟨F v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) F v ((1, 0) : ℝ × ℝ)⟩) :
          TangentBundle (𝓡∂ 4) Z × TangentBundle (𝓡∂ 4) Z) ∈ C.frames

variable {X Y : BallLink} {C : OrientedSurface (𝓡∂ 4) Z} {Θ Θ' : S₃ × ℝ → Z}
  {R : ShellFrame X Y} {D : E₄ → E₄} {q : S₃} {τ : R3 → S₃}

/-- **The cobordism laid in the shell is the surface.** -/
theorem cone_iff_surface (hS : IsReadIn C Θ R.chart R.cobordism)
    (hoff : ∀ t ∈ Icc (0 : ℝ) 1, Θ (R.omitted, t) ∉ C.carrier) {y : E₄} (hy : y ∈ roundShell) :
    y ∈ R.cone ↔ Θ (LinkedBall.radialDir y, shellLevel y) ∈ C.carrier := by
  have ht := shellLevel_mem_Icc hy
  by_cases hd : LinkedBall.radialDir y = R.omitted
  · refine iff_of_false (fun h => h.1.2 hd) ?_
    rw [hd]
    exact hoff _ ht
  · have he := apply_invFun_sphereChart R.isSphereChart' hd
    refine Iff.trans ⟨fun h => h.2, fun h => ⟨⟨ne_zero_of_mem_roundShell hy, hd⟩, h⟩⟩ ?_
    show (invFun R.chart (LinkedBall.radialDir y), shellLevel y) ∈ R.cobordism.carrier ↔ _
    rw [hS.mem_iff _ _ ht, he]

omit [IsManifold (𝓡∂ 4) ∞ Z] in
/-- The coordinates are differentiable between the ends. -/
theorem mdifferentiableAt_slab
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1))
    (hτ : IsSphereChart q τ) {w : R3 × ℝ} (hw : w.2 ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) (fun w : R3 × ℝ => Θ (τ w.1, w.2)) w :=
  ((hΘ.contMDiffAt (prod_mem_nhds univ_mem (Icc_mem_nhds hw.1 hw.2))).comp w
    ((hτ.1.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff w)).mdifferentiableAt
      (by simp)

section

variable (hS : IsReadIn C Θ R.chart R.cobordism)
  (hoff₀ : ∀ t ∈ Icc (0 : ℝ) 1, Θ (R.omitted, t) ∉ C.carrier) (hD : IsShellMap D)
  (hDΘ : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
    Θ' (p, t) = Θ (LinkedBall.radialDir (D (shellAt p t)), shellLevel (D (shellAt p t))))
  (hτ : IsSphereChart q τ)

include hS hoff₀ hD hDΘ hτ

/-- The levels of the pulled back frame are the points carried into the surface. -/
theorem mem_family_iff_surface {x : R3} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((0, t), x) ∈ (R.family hD.isShellFamily hτ).carrier ↔
      Θ' (τ x, t) ∈ C.carrier := by
  rw [hDΘ _ t ht, ← cone_iff_surface hS hoff₀ (hD.bijOn.mapsTo (shellAt_mem_roundShell _ ht))]
  exact mem_pulledFamily_iff ⟨le_rfl, zero_le_one⟩ ht

/-- Between the two spheres the co-orientation of a cobordism read in the changed coordinates is
that of the pulled back frame. -/
theorem pairDet_pos_of_mem_Ioo {d : LinkChart X} {d' : LinkChart Y}
    {T : Knot.LinkCobordism d.link d'.link} (hT : IsReadIn C Θ' τ T)
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1))
    {U : Set (ℝ × R3)} {g : ℝ × R3 → ℝ × ℝ}
    (hg : (LevelFamily.ofCobordism (L := ⟨_, d.link⟩) (M := ⟨_, d'.link⟩) T).IsEquation U g)
    {U' : Set ((ℝ × ℝ) × R3)} {g' : (ℝ × ℝ) × R3 → ℝ × ℝ}
    (hg' : (R.family hD.isShellFamily hτ).IsEquation U' g') {w : R3 × ℝ} (hwT : w ∈ T.carrier)
    (hs : w.2 ∈ Ioo (0 : ℝ) 1) (hU : pathPoint id w ∈ U)
    (hU' : pathPoint (fun t : ℝ => ((0 : ℝ), t)) w ∈ U') {a b : R3 × ℝ}
    (ha : fderiv ℝ (g ∘ pathPoint id) w a = (1, 0))
    (hb : fderiv ℝ (g ∘ pathPoint id) w b = (0, 1)) :
    0 < pairDet (fderiv ℝ (g' ∘ pathPoint fun t : ℝ => ((0 : ℝ), t)) w a)
      (fderiv ℝ (g' ∘ pathPoint fun t : ℝ => ((0 : ℝ), t)) w b) := by
  obtain ⟨U₁, g₁, hg₁, rfl, rfl⟩ := hg'
  obtain ⟨-, -, -, -, hor⟩ := hg
  obtain ⟨-, -, -, -, hor₁⟩ := id hg₁
  obtain ⟨hU₁o, hg₁s, -, hsurj⟩ := (LevelFamily.ofCobordism
    (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism).isEquation' U₁ g₁ hg₁
  set γ₀ : ℝ → ℝ × ℝ := fun t => ((0 : ℝ), t)
  have hγ₀ : ContDiff ℝ ∞ γ₀ := contDiff_const.prodMk contDiff_id
  set pm := pulledMap R.chart (fun _ => D) τ
  obtain ⟨x, s⟩ := w
  obtain ⟨hp, hpU⟩ := hU'
  have hso := isOpen_pulledSource (q₀ := R.omitted) hD.isShellFamily hτ
  have hpmd : ∀ {z}, z ∈ pulledSource hD.isShellFamily R.omitted τ → DifferentiableAt ℝ pm z :=
    fun hz => ((contDiffOn_pulledMap hD.isShellFamily R.isSphereChart' hτ).contDiffAt
      (hso.mem_nhds hz)).differentiableAt (by simp)
  set Ψ : R3 × ℝ → R3 × ℝ := fun z => (pm (pathPoint γ₀ z)).swap
  have hΨd : DifferentiableAt ℝ Ψ (x, s) :=
    ((ContinuousLinearEquiv.prodComm ℝ ℝ R3).differentiableAt).comp (x, s)
      ((hpmd hp).comp (x, s) ((LevelFamily.contDiff_pathPoint hγ₀).differentiable (by simp) _))
  have hcomp : (g₁ ∘ pm) ∘ pathPoint γ₀ = (g₁ ∘ pathPoint id) ∘ Ψ := rfl
  have hg₁d : DifferentiableAt ℝ (g₁ ∘ pathPoint id) (Ψ (x, s)) :=
    ((hg₁s.contDiffAt (hU₁o.mem_nhds hpU)).differentiableAt (by simp)).comp (Ψ (x, s))
      ((LevelFamily.contDiff_pathPoint contDiff_id).differentiable (by simp) _)
  rw [hcomp, fderiv_comp (x, s) hg₁d hΨd]
  -- the polar points near the point
  have hnear : ∀ᶠ z in 𝓝 (x, s), z.2 ∈ Ioo (0 : ℝ) 1 ∧
      pathPoint γ₀ z ∈ pulledSource hD.isShellFamily R.omitted τ :=
    (continuous_snd.continuousAt.eventually_mem (Ioo_mem_nhds hs.1 hs.2)).and
      ((LevelFamily.contDiff_pathPoint hγ₀).continuous.continuousAt.eventually_mem
        (hso.mem_nhds hp))
  have hpolar : ∀ᶠ z in 𝓝 (x, s), polarPoint R.chart ((Ψ z).2, (Ψ z).1) =
      D (polarPoint τ (z.2, z.1)) :=
    hnear.mono fun z hz => polarPoint_polarChart R.isSphereChart' hz.2.2.2
  have hy := shellAt_mem_roundShell (τ x) (Ioo_subset_Icc_self hs)
  obtain ⟨W, hW, hsW, hDW⟩ := hD.exists_contDiffOn
  have hlev : (Ψ (x, s)).2 ∈ Ioo (0 : ℝ) 1 := by
    have hn := norm_shellAt (τ x) (show -1 ≤ s by linarith [hs.1])
    have hmem := hD.bijOn.mapsTo hy
    have h0 : ‖D (shellAt (τ x) s)‖ ≠ 1 / 2 := fun h => by
      have := (hD.norm_eq_half_iff _ hy).1 h
      linarith [hs.1]
    have h1 : ‖D (shellAt (τ x) s)‖ ≠ 1 := fun h => by
      have := (hD.norm_eq_one_iff _ hy).1 h
      linarith [hs.2]
    show 2 * ‖D (shellAt (τ x) s)‖ - 1 ∈ Ioo (0 : ℝ) 1
    constructor <;> linarith [lt_of_le_of_ne hmem.1 h0.symm, lt_of_le_of_ne hmem.2 h1]
  obtain ⟨c, hc, hfr⟩ := exists_pos_frameDet_eq hτ R.isSphereChart' (Φ := Ψ) (w := (x, s))
    (show -1 < s by linarith [hs.1]) (by linarith [hlev.1]) hΨd (D := D)
    ((hDW.contDiffAt (hW.mem_nhds (hsW hy))).differentiableAt (by simp)) (hD.det_pos _ hy) hpolar
  -- positive parametrisations
  obtain ⟨V, ξ, hξ, r, hr, hrw⟩ := T.exists_chart' (x, s) hwT
  have hξd := hξ.differentiableAt hr
  have hev : ∀ᶠ z in 𝓝 r, pathPoint γ₀ (ξ z) ∈ (R.family hD.isShellFamily hτ).carrier ∧
      Ψ (ξ z) ∈ R.cobordism.carrier := by
    filter_upwards [hξ.1.mem_nhds hr, hξd.continuousAt.eventually (hrw ▸ hnear)] with z hz hz'
    have hm : pathPoint γ₀ (ξ z) ∈ (R.family hD.isShellFamily hτ).carrier :=
      (mem_family_iff_surface hS hoff₀ hD hDΘ hτ (Ioo_subset_Icc_self hz'.1)).2
        ((hT.mem_iff _ _ (Ioo_subset_Icc_self hz'.1)).1 (hξ.mapsTo hz))
    exact ⟨hm, hm.2⟩
  have hSmem : Ψ (x, s) ∈ R.cobordism.carrier := hrw ▸ hev.self_of_nhds.2
  obtain ⟨W₂, η, hη, r₂, hr₂, hr₂w⟩ := R.cobordism.exists_chart' _ hSmem
  set L := fderiv ℝ Ψ (x, s)
  have hψd : ∀ v, fderiv ℝ (Ψ ∘ ξ) r v = L (fderiv ℝ ξ r v) := fun v => by
    rw [fderiv_comp r (hrw.symm ▸ hΨd) hξd, hrw]
    rfl
  have hψd' : DifferentiableAt ℝ (Ψ ∘ ξ) r := DifferentiableAt.comp r (hrw.symm ▸ hΨd) hξd
  have hψw : (Ψ ∘ ξ) r = η r₂ := by rw [comp_apply, hrw]; exact hr₂w.symm
  obtain ⟨⟨e₁, e₃⟩, h1⟩ := hη.fderiv_mem_range_of_eventually_mem hψd'
    (hev.mono fun z hz => hz.2) hr₂ hψw (1, 0)
  obtain ⟨⟨e₂, e₄⟩, h2⟩ := hη.fderiv_mem_range_of_eventually_mem hψd'
    (hev.mono fun z hz => hz.2) hr₂ hψw (0, 1)
  replace h1 : L (fderiv ℝ ξ r (1, 0)) =
      e₁ • fderiv ℝ η r₂ (1, 0) + e₃ • fderiv ℝ η r₂ (0, 1) := by
    rw [← hψd, ← Knot.continuousLinearMap_apply_prodMk]; exact h1.symm
  replace h2 : L (fderiv ℝ ξ r (0, 1)) =
      e₂ • fderiv ℝ η r₂ (1, 0) + e₄ • fderiv ℝ η r₂ (0, 1) := by
    rw [← hψd, ← Knot.continuousLinearMap_apply_prodMk]; exact h2.symm
  -- the surface decides
  have key : 0 < e₁ * e₄ - e₂ * e₃ := by
    set P : R3 × ℝ → Z := fun z => Θ (R.chart z.1, z.2)
    have hP := mdifferentiableAt_slab hΘ R.isSphereChart' hlev
    set A := mfderiv 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) P (Ψ (x, s))
    have heq : (fun z => Θ' (τ (ξ z).1, (ξ z).2)) =ᶠ[𝓝 r] P ∘ (Ψ ∘ ξ) := by
      filter_upwards [hξd.continuousAt.eventually (hrw ▸ hnear)] with z hz
      rw [hDΘ _ _ (Ioo_subset_Icc_self hz.1)]
      show _ = Θ (R.chart (invFun R.chart _), _)
      rw [apply_invFun_sphereChart R.isSphereChart' hz.2.2.2.2]
      rfl
    have eF : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun z => Θ' (τ (ξ z).1, (ξ z).2)) r v =
        A (L (fderiv ℝ ξ r v)) := fun v => by
      have hP' : HasMFDerivAt 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) P ((Ψ ∘ ξ) r) A := by
        rw [comp_apply, hrw]; exact hP.hasMFDerivAt
      refine Eq.trans ?_ (congrArg A (hψd v))
      exact DFunLike.congr_fun ((hP'.comp r hψd'.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        heq).mfderiv v
    have eG : ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun z => Θ (R.chart (η z).1, (η z).2)) r₂ v =
        A (fderiv ℝ η r₂ v) := fun v => by
      have hP' : HasMFDerivAt 𝓘(ℝ, R3 × ℝ) (𝓡∂ 4) P (η r₂) A := by
        rw [hr₂w]; exact hP.hasMFDerivAt
      exact DFunLike.congr_fun
        (hP'.comp r₂ (hη.differentiableAt hr₂).hasFDerivAt.hasMFDerivAt).mfderiv v
    have hF := hT.mem_frames V ξ hξ r hr (hrw.symm ▸ hs)
    have hG := hS.mem_frames W₂ η hη r₂ hr₂ (hr₂w.symm ▸ hlev)
    have toP : ∀ v, (⟨Θ' (τ (ξ r).1, (ξ r).2),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun z => Θ' (τ (ξ z).1, (ξ z).2)) r v⟩ :
        TangentBundle (𝓡∂ 4) Z) = ⟨P (Ψ (x, s)), A (L (fderiv ℝ ξ r v))⟩ := fun v =>
      Bundle.TotalSpace.ext (by rw [heq.eq_of_nhds, comp_apply, comp_apply, hrw]) (heq_of_eq (eF v))
    have toQ : ∀ v, (⟨Θ (R.chart (η r₂).1, (η r₂).2),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 4) (fun z => Θ (R.chart (η z).1, (η z).2)) r₂ v⟩ :
        TangentBundle (𝓡∂ 4) Z) = ⟨P (Ψ (x, s)), A (fderiv ℝ η r₂ v)⟩ := fun v =>
      Bundle.TotalSpace.ext (by rw [hr₂w]) (heq_of_eq (eG v))
    have hF' := mem_of_eq_of_mem (congrArg₂ Prod.mk (toP (0, 1)) (toP (1, 0))).symm hF
    have hG' := mem_of_eq_of_mem (congrArg₂ Prod.mk (toQ (0, 1)) (toQ (1, 0))).symm hG
    have := det_pos_of_mem_frames C hG' hF' (a := e₄) (b := e₃) (c := e₂) (d := e₁)
      (by rw [h2]; exact ((A.map_add _ _).trans (congrArg₂ (· + ·) (A.map_smul _ _)
        (A.map_smul _ _))).trans (add_comm _ _))
      (by rw [h1]; exact ((A.map_add _ _).trans (congrArg₂ (· + ·) (A.map_smul _ _)
        (A.map_smul _ _))).trans (add_comm _ _))
    linarith
  -- preimages of the unit vectors
  have hL : Surjective fun v => (fderiv ℝ (g₁ ∘ pathPoint id) (Ψ (x, s))).comp L v := fun y => by
    obtain ⟨v₁, hv₁⟩ := hsurj (pm (pathPoint γ₀ (x, s))) ⟨hpU, hSmem⟩ y
    obtain ⟨v, hv⟩ :=
      (bijective_fderiv_pulledMap_stage hD.isShellFamily R.isSphereChart' hτ hp).2 v₁
    refine ⟨(v.2, v.1), ?_⟩
    show (fderiv ℝ (g₁ ∘ pathPoint id) (Ψ (x, s))).comp L (v.2, v.1) = y
    rw [← fderiv_comp (x, s) hg₁d hΨd, ← hcomp,
      fderiv_comp (x, s)
        (((hg₁s.contDiffAt (hU₁o.mem_nhds hpU)).differentiableAt (by simp)).comp _ (hpmd hp))
        ((LevelFamily.contDiff_pathPoint hγ₀).differentiable (by simp) _),
      fderiv_comp _ ((hg₁s.contDiffAt (hU₁o.mem_nhds hpU)).differentiableAt (by simp)) (hpmd hp)]
    simp only [ContinuousLinearMap.comp_apply, LevelFamily.fderiv_pathPoint hγ₀]
    rw [← hv₁, ← hv]
    congr 2
    simp [γ₀, ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id' s)).deriv]
  obtain ⟨n₁, hn₁⟩ := hL (1, 0)
  obtain ⟨n₂, hn₂⟩ := hL (0, 1)
  have hkill : ∀ v, (fderiv ℝ (g₁ ∘ pathPoint id) (Ψ (x, s))).comp L (fderiv ℝ ξ r v) = 0 := by
    intro v
    rw [ContinuousLinearMap.comp_apply, ← hψd]
    obtain ⟨p₁, h⟩ := hη.fderiv_mem_range_of_eventually_mem hψd'
      (hev.mono fun z hz => hz.2) hr₂ hψw v
    rw [← h, ← hr₂w]
    exact LevelFamily.equation_apply_chart hU₁o hg₁s
      (fun z hz hz0 => (((LevelFamily.ofCobordism (L := ⟨_, R.lower.link⟩)
        (M := ⟨_, R.upper.link⟩) R.cobordism).isEquation' U₁ g₁ hg₁).2.2.1 z hz).1 hz0)
      (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) hη hr₂ (hr₂w.symm ▸ hpU) p₁
  refine pairDet_pos_of_frameDet_pos (hkill _) (hkill _) (LevelFamily.chart_independent
    (L := ⟨_, d.link⟩) (M := ⟨_, d'.link⟩) hξ hr)
    hn₁ hn₂ ?_ (hor V ξ hξ r hr (hrw.symm ▸ hU) a b (hrw.symm ▸ ha) (hrw.symm ▸ hb))
  have hpos := hor₁ W₂ η hη r₂ hr₂ (hr₂w.symm ▸ hpU) (L n₁) (L n₂)
    (by rw [hr₂w]; exact hn₁) (by rw [hr₂w]; exact hn₂)
  have h := hfr (fderiv ℝ ξ r (1, 0)) (fderiv ℝ ξ r (0, 1)) n₁ n₂
  rw [h1, h2, frameDet_change_left] at h
  exact (mul_pos_iff_of_pos_left hc).1 (h ▸ mul_pos (by linarith) hpos)

end

/-- **A reading in changed coordinates is the shell reading of the change.** -/
theorem isotopicB_of_chartChange
    (hΘ : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ Θ (univ ×ˢ Icc 0 1))
    (hS : IsReadIn C Θ R.chart R.cobordism)
    (hoff₀ : ∀ t ∈ Icc (0 : ℝ) 1, Θ (R.omitted, t) ∉ C.carrier) (hD : IsShellMap D)
    (hDΘ : ∀ p : S₃, ∀ t ∈ Icc (0 : ℝ) 1,
      Θ' (p, t) = Θ (LinkedBall.radialDir (D (shellAt p t)), shellLevel (D (shellAt p t))))
    (hτ : IsSphereChart q τ) (hoff : ∀ t ∈ Icc (0 : ℝ) 1, Θ' (q, t) ∉ C.carrier)
    {d : LinkChart X} {d' : LinkChart Y} (hab : R.HasEndCharts D q τ d d')
    {T : Knot.LinkCobordism d.link d'.link} (hT : IsReadIn C Θ' τ T) :
    ∃ T₁ : Knot.LinkCobordism d.link d'.link, R.IsShellReading D q τ T₁ ∧ T.IsotopicB T₁ := by
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hseg : R.SegmentOff D q := fun t ht h =>
    hoff t ht (hDΘ q t ht ▸ (cone_iff_surface hS hoff₀ (hD.bijOn.mapsTo
      (shellAt_mem_roundShell q ht))).1 h)
  obtain ⟨a, b, T₁, hT₁⟩ := ShellFrame.exists_isShellReading hD hτ hseg
  obtain ⟨rfl, rfl⟩ := hT₁.2.2.2.1.eq hab
  obtain ⟨_, _, -, -, hT₁c⟩ := id hT₁
  refine ⟨T₁, hT₁, ?_⟩
  set F := R.family hD.isShellFamily hτ
  obtain ⟨hlk, huk⟩ := ShellFrame.isLevelLink_family hD.isShellFamily hτ I0 hab
  obtain ⟨τp, hp0, hp1, hpI, hpd, hps, -, -, hptr, hpT⟩ :=
    LevelFamily.exists_profile (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩) T
  have hsplit : ∀ t, (τp t = 0 ∨ τp t = 1) ∨ deriv τp t ≠ 0 := fun t => by
    rcases hps t with h | h | h
    exacts [Or.inr h, Or.inl (Or.inl h.2), Or.inl (Or.inr h.2)]
  obtain ⟨ε, hε, hε0, hε1⟩ := hptr.2.1
  set γ : ℝ → ℝ × ℝ := fun t => (0, τp t)
  have hγ : F.IsTransversal γ := isTransversal_pulledFamily contDiff_const hptr.1
    ⟨ε, hε, fun t ht => ⟨rfl, hε0 t ht⟩, fun t ht => ⟨rfl, hε1 t ht⟩⟩ (fun _ => I0) hpI
    (fun t => hseg _ (hpI t)) fun t => (hsplit t).imp_right fun h => ⟨deriv_const _ _, h⟩
  have hag : LevelFamily.AgreeAlong
      (LevelFamily.ofCobordism (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩) T) τp F γ := by
    refine ⟨fun z => (mem_family_iff_surface hS hoff₀ hD hDΘ hτ (hpI z.2)).trans
      (hT.mem_iff z.1 _ (hpI z.2)).symm, ?_⟩
    intro z hz U g U' g' hg hg' hU hU' u v hu hv
    rw [LevelFamily.fderiv_comp_pathPoint hptr.1 hg hU] at hu hv
    rw [LevelFamily.fderiv_comp_pathPoint hγ.1 hg' hU',
      LevelFamily.fderiv_comp_pathPoint hγ.1 hg' hU']
    have hγd : deriv γ z.2 = (0, deriv τp z.2) :=
      ((hasDerivAt_const z.2 (0 : ℝ)).prodMk
        (hptr.1.differentiable (by simp) z.2).hasDerivAt).deriv
    by_cases hd0 : deriv τp z.2 = 0
    · rw [hd0, smul_zero] at hu hv
      rw [hγd, hd0, Prod.mk_zero_zero, smul_zero, smul_zero]
      rcases (hsplit z.2).resolve_right (not_not.2 hd0) with h | h
      · have h0 := hpT.isLevelLink_zero hptr
        rw [hp0] at h0
        refine pairDet_pos_of_isLevelLink (q := τp z.2) (q' := γ z.2) ?_ (h.symm ▸ h0) ?_
          hg hg' hz hU hU' hu hv
        · exact isRegular_pulledFamily I0 (Or.inl h) (hseg _ (hpI z.2))
        · show F.IsLevelLink (0, τp z.2) _
          rw [h]; exact hlk
      · have h1 := hpT.isLevelLink_one hptr
        rw [hp1] at h1
        refine pairDet_pos_of_isLevelLink (q := τp z.2) (q' := γ z.2) ?_ (h.symm ▸ h1) ?_
          hg hg' hz hU hU' hu hv
        · exact isRegular_pulledFamily I0 (Or.inr h) (hseg _ (hpI z.2))
        · show F.IsLevelLink (0, τp z.2) _
          rw [h]; exact huk
    · have hs : τp z.2 ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨(hpI z.2).1.lt_of_ne fun h => hd0 ?_, (hpI z.2).2.lt_of_ne fun h => hd0 ?_⟩
        · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => h ▸ (hpI t).1)
        · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => h.symm ▸ (hpI t).2)
      have hγ₀ : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
      have hγ₀d : deriv (fun t : ℝ => ((0 : ℝ), t)) (τp z.2) = ((0 : ℝ), (1 : ℝ)) :=
        ((hasDerivAt_const (τp z.2) (0 : ℝ)).prodMk (hasDerivAt_id' _)).deriv
      have e : ∀ w : R3 × ℝ, fderiv ℝ g' (pathPoint γ z) (w.2 • deriv γ z.2, w.1) =
          fderiv ℝ (g' ∘ pathPoint fun t : ℝ => ((0 : ℝ), t)) (z.1, τp z.2)
            (w.1, w.2 * deriv τp z.2) := fun w => by
        rw [LevelFamily.fderiv_comp_pathPoint hγ₀ hg' (z := (z.1, τp z.2)) hU', hγd, hγ₀d]
        simp [pathPoint, γ]
      have e' : ∀ w : R3 × ℝ, fderiv ℝ g (pathPoint τp z) (w.2 • deriv τp z.2, w.1) =
          fderiv ℝ (g ∘ pathPoint id) (z.1, τp z.2) (w.1, w.2 * deriv τp z.2) := fun w => by
        rw [LevelFamily.fderiv_comp_pathPoint contDiff_id hg (z := (z.1, τp z.2)) hU]
        simp [pathPoint]
      rw [e, e]
      exact pairDet_pos_of_mem_Ioo hS hoff₀ hD hDΘ hτ hT hΘ hg hg' (w := (z.1, τp z.2)) hz hs hU hU'
        ((e' u).symm.trans hu) ((e' v).symm.trans hv)
  have hTF := hpT.congr hptr hγ hag
  have hdr : ∀ t, deriv restProfile t = 0 → (t < 1 / 2 ∧ restProfile t = 0) ∨
      (1 / 2 < t ∧ restProfile t = 1) := fun t h => by
    rcases le_or_gt t (1 / 8) with h0 | h0
    · exact Or.inl ⟨by linarith, restProfile_of_le h0⟩
    rcases le_or_gt (7 / 8) t with h1 | h1
    · exact Or.inr ⟨by linarith, restProfile_of_ge h1⟩
    exact absurd h (deriv_restProfile_pos h0 h1).ne'
  set H : ℝ → ℝ → ℝ × ℝ := fun s t => (0, (1 - s) * τp t + s * restProfile t)
  have hH0 : H 0 = γ := funext fun t => by simp [H, γ]
  have hH1 : H 1 = fun t => ((0 : ℝ), restProfile t) := funext fun t => by simp [H]
  have hlow : ∀ t < min ε (1 / 8), τp t = 0 ∧ restProfile t = 0 := fun t ht =>
    ⟨(hε0 t (ht.trans_le (min_le_left _ _))).trans hp0,
      restProfile_of_le (ht.le.trans (min_le_right _ _))⟩
  have hhigh : ∀ t > 1 - min ε (1 / 8), τp t = 1 ∧ restProfile t = 1 := fun t ht =>
    ⟨(hε1 t (by linarith [min_le_left ε (1 / 8 : ℝ)])).trans hp1,
      restProfile_of_ge (by linarith [min_le_right ε (1 / 8 : ℝ)])⟩
  have r0 : restProfile 0 = 0 := restProfile_of_le (by norm_num)
  have r1 : restProfile 1 = 1 := restProfile_of_ge (by norm_num)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (1 - s) * τp t + s * restProfile t ∈ Icc (0 : ℝ) 1 :=
    fun s hs t => convex_Icc 0 1 (hpI t) (restProfile_mem_Icc t) (sub_nonneg.2 hs.2) hs.1
      (sub_add_cancel 1 s)
  refine LevelFamily.isotopicB_of_homotopy (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩) (W := F)
    (H := H) (contDiff_const.prodMk
    (((contDiff_const.sub contDiff_fst).mul (hptr.1.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_restProfile.comp contDiff_snd)))) ?_
    ⟨min ε (1 / 8), lt_min hε (by norm_num), fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩ T T₁
    (hH0.symm ▸ hTF) (hH1.symm ▸ hT₁c)
  · intro s hs
    refine isTransversal_pulledFamily contDiff_const
      ((contDiff_const.mul hptr.1).add (contDiff_const.mul contDiff_restProfile))
      ⟨min ε (1 / 8), lt_min hε (by norm_num), fun t ht => ⟨rfl, ?_⟩, fun t ht => ⟨rfl, ?_⟩⟩
      (fun _ => I0) (hmem s hs) (fun t => hseg _ (hmem s hs t)) fun t => ?_
    · rw [(hlow t ht).1, (hlow t ht).2, hp0, r0]
    · rw [(hhigh t ht).1, (hhigh t ht).2, hp1, r1]
    by_cases hder : deriv (fun t => (1 - s) * τp t + s * restProfile t) t = 0
    swap
    · exact Or.inr ⟨deriv_const _ _, hder⟩
    refine Or.inl ?_
    rw [deriv_fun_add ((hptr.1.differentiable (by simp) t).const_mul _)
      ((contDiff_restProfile.differentiable (by simp) t).const_mul _), deriv_const_mul_field,
      deriv_const_mul_field] at hder
    have h1 := mul_nonneg (sub_nonneg.2 hs.2) (hpd t)
    have h2 := mul_nonneg hs.1 (deriv_restProfile_nonneg t)
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using (hsplit t).resolve_right (not_not.2 (by linarith))
    rcases hs.2.eq_or_lt with rfl | hs1
    · rcases hdr t (by linarith) with h | h <;> simp [h.2]
    have d1 : deriv τp t = 0 :=
      (mul_eq_zero.1 (by linarith : (1 - s) * deriv τp t = 0)).resolve_left (by linarith)
    have d2 : deriv restProfile t = 0 :=
      (mul_eq_zero.1 (by linarith : s * deriv restProfile t = 0)).resolve_left hs0.ne'
    rcases (hps t).resolve_left (not_not.2 d1) with h | h <;>
      rcases hdr t d2 with h' | h'
    · exact Or.inl (by simp [h.2, h'.2])
    · linarith [h.1, h'.1]
    · linarith [h.1, h'.1]
    · exact Or.inr (by simp [h.2, h'.2])
  · simp [H, (hlow t ht).1, (hlow t ht).2, hp0, r0]
  · simp [H, (hhigh t ht).1, (hhigh t ht).2, hp1, r1]

end FurtherTheorems.LinksInSpheres

end
