/-
Phases of loops in the group along horizontal paths of curves in the universal total space.
-/
import Canon.Lemmas.ChernSimons.BorderedCycles
import Canon.Lemmas.FurtherTheory.ChernSimons.Caps
import Canon.Lemmas.FurtherTheory.ChernSimons.HorizontalHomotopy
import Canon.Lemmas.FurtherTheory.ChernSimons.HorizontalVanishing
import Canon.Lemmas.FurtherTheory.ChernSimons.Potential
import Canon.Lemmas.Geometry.Manifold.CylinderCochain
import Canon.Lemmas.Manifold.CircleLoop

/-!
# Phases of a loop in the group

Let `β` be a homomorphism on two-chains of the universal total space whose coboundary is the
projected cochain less the integral of the Chern–Simons form, modulo the integers, and let `γ` be a
smooth map of a closed curve `S` to the group. A family of curves `S → P` in the total space has a
translate by `γ` over the same family of curves in the base. Along families that are horizontal in
the parameter, and along their translates, the Chern–Simons form vanishes, so the difference of the
values of `β` on a family and on its translate is additive on horizontal paths of curves. It
vanishes on closed paths, which are joined to constant ones by horizontal homotopies, and is
therefore the change of one function of curves, of modulus one.

## Main results

* `FurtherTheory.pathDefect_eq_zero_of_closed`: the difference vanishes on closed paths.
* `FurtherTheory.pathDefect_add`: the differences of the sides of a triangle of paths add up.
* `FurtherTheory.exists_loopGenerator`: the function of modulus one.
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex ChernSimons
open scoped Manifold ContDiff Topology Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ))
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] {HZ : Type} [TopologicalSpace HZ]
  {IZ : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- The translate of a smooth map to the universal total space by one to the group is smooth. -/
theorem contMDiff_translate {K : Y → D.bundle.E} (hK : ContMDiff IY D.IP ∞ K) {g : Y → G}
    (hg : ContMDiff IY I ∞ g) : ContMDiff IY D.IP ∞ fun y => op (g y) • K y :=
  D.isSmooth.contMDiff_smul.comp (hK.prodMk hg)

/-- The value of `β` on the image of a two-chain by a map `K` to the universal total space less
its value on the image by the translate of `K` by a map to the group. -/
def translateDefect {K : Y → D.bundle.E} (hK : ContMDiff IY D.IP ∞ K) {g : Y → G}
    (hg : ContMDiff IY I ∞ g) : (SmoothSimplex IY Y 2 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
  β.comp (pushChain hK 2).toAddMonoidHom -
    β.comp (pushChain (contMDiff_translate D hK hg) 2).toAddMonoidHom

theorem translateDefect_apply {K : Y → D.bundle.E} (hK : ContMDiff IY D.IP ∞ K) {g : Y → G}
    (hg : ContMDiff IY I ∞ g) (c : SmoothSimplex IY Y 2 →₀ ℤ) :
    translateDefect D β hK hg c =
      β (pushChain hK 2 c) - β (pushChain (contMDiff_translate D hK hg) 2 c) :=
  rfl

/-- The difference for a composite is the difference on the image of the chain. -/
theorem translateDefect_pushChain {K : Y → D.bundle.E} (hK : ContMDiff IY D.IP ∞ K) {g : Y → G}
    (hg : ContMDiff IY I ∞ g) {f : Z → Y} (hf : ContMDiff IZ IY ∞ f)
    (c : SmoothSimplex IZ Z 2 →₀ ℤ) :
    translateDefect D β hK hg (pushChain hf 2 c) =
      translateDefect D β (hK.comp hf) (hg.comp hf) c := by
  rw [translateDefect_apply, translateDefect_apply, pushChain_pushChain, pushChain_pushChain]

variable {β} (hβ : ∀ c : SmoothSimplex D.IP D.bundle.E 3 →₀ ℤ, β (chainBoundary 2 c) =
    (D.cochain (pushChain D.isSmooth.contMDiff_proj 3 c) : AddCircle (1 : ℝ)) -
      (chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) c : AddCircle (1 : ℝ)))
include hβ

/-- The difference vanishes on boundaries when the Chern–Simons form pulls back to zero along the
map and along its translate. -/
theorem translateDefect_chainBoundary [IsManifold IY ∞ Y] {K : Y → D.bundle.E}
    (hK : ContMDiff IY D.IP ∞ K) {g : Y → G} (hg : ContMDiff IY I ∞ g)
    (h₀ : Manifold.pullback IY D.IP K (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
      ⟨D.connection, D.isConnection⟩) = 0)
    (h₁ : Manifold.pullback IY D.IP (fun y => op (g y) • K y)
      (D.bundle.chernSimonsForm I D.IP (k := 1) D.form ⟨D.connection, D.isConnection⟩) = 0)
    (e : SmoothSimplex IY Y 3 →₀ ℤ) :
    translateDefect D β hK hg (chainBoundary 2 e) = 0 := by
  have key : ∀ {F : Y → D.bundle.E} (hF : ContMDiff IY D.IP ∞ F),
      Manifold.pullback IY D.IP F (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
        ⟨D.connection, D.isConnection⟩) = 0 → β (pushChain hF 2 (chainBoundary 2 e)) =
        (D.cochain (pushChain (D.isSmooth.contMDiff_proj.comp hF) 3 e) : AddCircle (1 : ℝ)) := by
    intro F hF h
    rw [← chainBoundary_pushChain hF, hβ, chainIntegral_pushChain, h, chainIntegral_zero,
      AddCircle.coe_zero, sub_zero, pushChain_pushChain]
  rw [translateDefect_apply, key hK h₀, key (contMDiff_translate D hK hg) h₁, sub_eq_zero,
    pushChain_congr _ (D.isSmooth.contMDiff_proj.comp (contMDiff_translate D hK hg))
      fun y => (D.bundle.proj_smul _ _).symm]

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
  [IsManifold (𝓡 1) ∞ S] {γ : S → G} (hγ : ContMDiff (𝓡 1) I ∞ γ)

omit hβ [IsManifold IM ∞ M] [IsManifold (𝓡 1) ∞ S] in
include hγ in
/-- The translate of a family of curves by a map of the curve to the group is horizontal in the
parameter where the family is. -/
theorem horizontal_translate {K : M × S → D.bundle.E} (hK : ContMDiff (IM.prod (𝓡 1)) D.IP ∞ K)
    {q : M × S} {v : EM} (h : D.connection (K q) (mfderiv (IM.prod (𝓡 1)) D.IP K q
      ((v, 0) : EM × EuclideanSpace ℝ (Fin 1))) = 0) :
    D.connection (op (γ q.2) • K q) (mfderiv (IM.prod (𝓡 1)) D.IP (fun q => op (γ q.2) • K q) q
      ((v, 0) : EM × EuclideanSpace ℝ (Fin 1))) = 0 := by
  have hg : ContMDiff (IM.prod (𝓡 1)) I ∞ (γ ∘ Prod.snd : M × S → G) := hγ.comp contMDiff_snd
  have h1 := D.isConnection.apply_mfderiv_smul (r := K) (h := γ ∘ Prod.snd) (y := q)
    (hK.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    ((v, 0) : EM × EuclideanSpace ℝ (Fin 1))
  have h2 : mfderiv (IM.prod (𝓡 1)) I (γ ∘ Prod.snd : M × S → G) q
      ((v, 0) : EM × EuclideanSpace ℝ (Fin 1)) = 0 := by
    rw [mfderiv_comp q (hγ.mdifferentiableAt (by simp))
      (contMDiff_snd.mdifferentiableAt (n := ∞) (by simp)), mfderiv_snd]
    exact map_zero (mfderiv (𝓡 1) I γ q.2)
  refine h1.trans ?_
  rw [h, h2]
  exact (congrArg₂ (fun a b : E => a + b) (map_zero (LieGroup.adjoint I G ((γ ∘ Prod.snd) q)⁻¹))
    (map_zero (mfderiv I I (fun z : G => ((γ ∘ Prod.snd) q)⁻¹ * z) ((γ ∘ Prod.snd) q)))).trans
      (add_zero 0)

/-- The difference vanishes on boundaries for families of curves that are horizontal in the
parameter. -/
theorem translateDefect_chainBoundary_family {K : M × S → D.bundle.E}
    (hK : ContMDiff (IM.prod (𝓡 1)) D.IP ∞ K)
    (h : ∀ q (v : EM), D.connection (K q) (mfderiv (IM.prod (𝓡 1)) D.IP K q
      ((v, 0) : EM × EuclideanSpace ℝ (Fin 1))) = 0)
    (e : SmoothSimplex (IM.prod (𝓡 1)) (M × S) 3 →₀ ℤ) :
    translateDefect D β hK (hγ.comp contMDiff_snd) (chainBoundary 2 e) = 0 :=
  translateDefect_chainBoundary D hβ hK (hγ.comp contMDiff_snd)
    (PrincipalBundle.pullback_chernSimonsForm_eq_zero_of_horizontal D.form
      ⟨D.connection, D.isConnection⟩ hK h)
    (PrincipalBundle.pullback_chernSimonsForm_eq_zero_of_horizontal D.form
      ⟨D.connection, D.isConnection⟩ (contMDiff_translate D hK (hγ.comp contMDiff_snd))
      fun q v => horizontal_translate D hγ hK (h q v)) e

/-- The difference vanishes on boundaries for homotopies of families of curves that are horizontal
in both parameters. -/
theorem translateDefect_chainBoundary_homotopy {T : ℝ × (M × S) → D.bundle.E}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) D.IP ∞ T)
    (h : ∀ t q (τ : ℝ) (v : EM), D.connection (T (t, q))
      (mfderiv (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) D.IP T (t, q)
        ((τ, (v, 0)) : ℝ × (EM × EuclideanSpace ℝ (Fin 1)))) = 0)
    (e : SmoothSimplex (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) (ℝ × (M × S)) 3 →₀ ℤ) :
    translateDefect D β hT ((hγ.comp contMDiff_snd).comp contMDiff_snd) (chainBoundary 2 e) =
      0 := by
  let ρ : ℝ × (M × S) → (ℝ × M) × S := fun w => ((w.1, w.2.1), w.2.2)
  let ρ' : (ℝ × M) × S → ℝ × (M × S) := fun w => (w.1.1, (w.1.2, w.2))
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) ((𝓘(ℝ, ℝ).prod IM).prod (𝓡 1)) ∞ ρ :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  have hρ' : ContMDiff ((𝓘(ℝ, ℝ).prod IM).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) ∞ ρ' :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have h0 := translateDefect_chainBoundary_family D hβ hγ (hT.comp hρ') (fun q v => ?_)
    (pushChain hρ 3 e)
  · rw [chainBoundary_pushChain hρ, translateDefect_pushChain] at h0
    exact h0
  · have h1 : mfderiv ((𝓘(ℝ, ℝ).prod IM).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) ρ' q
        ((v, 0) : (ℝ × EM) × EuclideanSpace ℝ (Fin 1)) =
        ((v.1, (v.2, 0)) : ℝ × (EM × EuclideanSpace ℝ (Fin 1))) := by
      have hf := (contMDiff_fst (I := 𝓘(ℝ, ℝ).prod IM) (J := 𝓡 1) (M := ℝ × M) (N := S)
        (n := ∞)).mdifferentiableAt (x := q) (by simp)
      show mfderiv ((𝓘(ℝ, ℝ).prod IM).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1)))
        (fun w : (ℝ × M) × S => ((Prod.fst ∘ Prod.fst) w, ((Prod.snd ∘ Prod.fst) w, w.2))) q _ = _
      rw [mfderiv_prodMk ((mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := IM)).comp q hf)
          (((mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := IM)).comp q hf).prodMk
            mdifferentiableAt_snd),
        mfderiv_prodMk ((mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ)) (I' := IM)).comp q hf)
          mdifferentiableAt_snd,
        mfderiv_comp q mdifferentiableAt_fst hf, mfderiv_comp q mdifferentiableAt_snd hf,
        mfderiv_fst, mfderiv_fst, mfderiv_snd, mfderiv_snd]
      rfl
    rw [mfderiv_comp q (hT.mdifferentiableAt (by simp)) (hρ'.mdifferentiableAt (by simp))]
    exact (congrArg (fun w => D.connection (T (ρ' q)) (mfderiv (𝓘(ℝ, ℝ).prod (IM.prod (𝓡 1))) D.IP
      T (ρ' q) w)) h1).trans (h _ _ _ _)

omit hβ in
/-- The difference depends only on the values of the maps. -/
theorem translateDefect_congr {K K' : Y → D.bundle.E} (hK : ContMDiff IY D.IP ∞ K)
    (hK' : ContMDiff IY D.IP ∞ K') {g g' : Y → G} (hg : ContMDiff IY I ∞ g)
    (hg' : ContMDiff IY I ∞ g') (h : ∀ y, K y = K' y) (h' : ∀ y, g y = g' y)
    (c : SmoothSimplex IY Y 2 →₀ ℤ) :
    translateDefect D β hK hg c = translateDefect D β hK' hg' c := by
  obtain rfl : K = K' := funext h
  obtain rfl : g = g' := funext h'
  rfl

omit hβ in
/-- The homotopy formula: where the difference for a homotopy vanishes on boundaries, the
differences for its ends differ by that for the product of the interval with the boundary. -/
theorem translateDefect_sub_ends [IsManifold IY ∞ Y] {T : ℝ × Y → D.bundle.E}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IP ∞ T) {g : Y → G} (hg : ContMDiff IY I ∞ g)
    (h0 : ∀ e, translateDefect D β hT (hg.comp contMDiff_snd) (chainBoundary 2 e) = 0)
    (c : SmoothSimplex IY Y 2 →₀ ℤ) :
    translateDefect D β (K := fun y => T (1, y)) (hT.comp (contMDiff_const.prodMk contMDiff_id)) hg
        c -
      translateDefect D β (K := fun y => T (0, y)) (hT.comp (contMDiff_const.prodMk contMDiff_id))
        hg c =
      translateDefect D β hT (hg.comp contMDiff_snd)
        (crossOne 1 (Finsupp.single unitPath 1) (chainBoundary 1 c)) := by
  have h := congrArg (translateDefect D β hT (hg.comp contMDiff_snd))
    (chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) unitPath c)
  rw [map_add, h0, zero_add, map_sub, translateDefect_pushChain, translateDefect_pushChain] at h
  rw [h]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact translateDefect_congr D _ _ _ _ (fun y => by simp [unitPath_vertex_one]) (fun _ => rfl) _
  · exact translateDefect_congr D _ _ _ _ (fun y => by simp [unitPath_vertex_zero]) (fun _ => rfl) _

omit hβ in
/-- The difference over the product of the interval with the image of a chain. -/
theorem translateDefect_crossOne_pushChain {T : ℝ × Y → D.bundle.E}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod IY) D.IP ∞ T) {g : Y → G} (hg : ContMDiff IY I ∞ g) {ψ : Z → Y}
    (hψ : ContMDiff IZ IY ∞ ψ) (z : SmoothSimplex IZ Z 1 →₀ ℤ) :
    translateDefect D β hT (hg.comp contMDiff_snd)
        (crossOne 1 (Finsupp.single unitPath 1) (pushChain hψ 1 z)) =
      translateDefect D β (hT.comp ((contMDiff_id (I := 𝓘(ℝ, ℝ))).prodMap hψ))
        ((hg.comp hψ).comp contMDiff_snd) (crossOne 1 (Finsupp.single unitPath 1) z) := by
  rw [translateDefect_apply, translateDefect_apply, pushChain_crossOne_pushChain,
    pushChain_crossOne_pushChain]

/-- The difference for a path of curves over the product of the interval with a chain. -/
def pathDefect (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ))
    {U : ℝ × S → D.bundle.E} (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ) : AddCircle (1 : ℝ) :=
  translateDefect D β hU (hγ.comp contMDiff_snd) (crossOne 1 (Finsupp.single unitPath 1) z)

/-- The differences for the sides of a square of curves that is horizontal in both parameters. -/
theorem pathDefect_square {T : ℝ × (ℝ × S) → D.bundle.E}
    (hT : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) D.IP ∞ T)
    (h : ∀ t q (τ v : ℝ), D.connection (T (t, q))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) D.IP T (t, q)
        ((τ, (v, 0)) : ℝ × (ℝ × EuclideanSpace ℝ (Fin 1)))) = 0)
    {K₀ K₁ L₀ L₁ : ℝ × S → D.bundle.E} (hK₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ K₀)
    (hK₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ K₁)
    (hL₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ L₀)
    (hL₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ L₁)
    (a₀ : ∀ q, T (0, q) = K₀ q) (a₁ : ∀ q, T (1, q) = K₁ q)
    (b₀ : ∀ t x, T (t, (0, x)) = L₀ (t, x)) (b₁ : ∀ t x, T (t, (1, x)) = L₁ (t, x))
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    pathDefect D hγ β hL₁ z - pathDefect D hγ β hL₀ z =
      pathDefect D hγ β hK₁ z - pathDefect D hγ β hK₀ z := by
  have e := translateDefect_sub_ends D hT (hγ.comp contMDiff_snd)
    (translateDefect_chainBoundary_homotopy D hβ hγ hT h)
    (crossOne 1 (Finsupp.single unitPath 1) z)
  have hc := chainBoundary_crossOne_one (I := 𝓘(ℝ, ℝ)) unitPath z
  rw [hz, map_zero, add_zero] at hc
  rw [hc, map_sub, map_sub, translateDefect_crossOne_pushChain D hT (hγ.comp contMDiff_snd),
    translateDefect_crossOne_pushChain D hT (hγ.comp contMDiff_snd)] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · refine congrArg₂ (· - ·) ?_ ?_
    · exact translateDefect_congr D _ _ _ _
        (fun y => by simp [Prod.map, unitPath_vertex_one, b₁]) (fun _ => rfl) _
    · exact translateDefect_congr D _ _ _ _
        (fun y => by simp [Prod.map, unitPath_vertex_zero, b₀]) (fun _ => rfl) _
  · refine congrArg₂ (· - ·) ?_ ?_
    · exact translateDefect_congr D _ _ _ _ a₁ (fun _ => rfl) _
    · exact translateDefect_congr D _ _ _ _ a₀ (fun _ => rfl) _

omit hβ [IsManifold (𝓡 1) ∞ S] in
/-- A composite with a horizontal path of curves is horizontal where the curve parameter is
stationary. -/
theorem horizontal_comp_prodMk {U : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (h : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) {f : Y → ℝ} {x : Y → S} {y : Y}
    (hf : MDifferentiableAt IY 𝓘(ℝ, ℝ) f y) (hx : MDifferentiableAt IY (𝓡 1) x y) {v : EY}
    (hv : mfderiv IY (𝓡 1) x y v = 0) :
    D.connection (U (f y, x y)) (mfderiv IY D.IP (fun y => U (f y, x y)) y v) = 0 := by
  have h1 := mfderiv_comp_apply_of_eq (g := U) (f := fun y => (f y, x y)) y
    (hU.mdifferentiableAt (by simp)) (hf.prodMk hx) rfl v
  rw [mfderiv_prodMk hf hx] at h1
  refine (congrArg (D.connection (U (f y, x y))) h1).trans ?_
  refine Eq.trans ?_ (horizontal_smul (h (f y, x y)) (mfderiv IY 𝓘(ℝ, ℝ) f y v))
  exact congrArg (fun w : EuclideanSpace ℝ (Fin 1) => D.connection (U (f y, x y))
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U (f y, x y)
      ((mfderiv IY 𝓘(ℝ, ℝ) f y v, w) : ℝ × EuclideanSpace ℝ (Fin 1)))) hv

variable [T2Space S] [CompactSpace S]

/-- The difference for a curve vanishes on cycles. -/
theorem translateDefect_curve {u : S → D.bundle.E} (hu : ContMDiff (𝓡 1) D.IP ∞ u)
    {c : SmoothSimplex (𝓡 1) S 2 →₀ ℤ} (hc : chainBoundary 1 c = 0) :
    translateDefect D β hu hγ c = 0 := by
  obtain ⟨e, rfl⟩ := exists_chainBoundary_eq_curve c hc
  exact translateDefect_chainBoundary D hβ hu hγ (D.pullback_chernSimonsForm_curve_eq_zero hu)
    (D.pullback_chernSimonsForm_curve_eq_zero (contMDiff_translate D hu hγ)) e

/-- The difference for a horizontal path that is closed and constant near its ends vanishes. -/
theorem pathDefect_eq_zero_of_flat {U : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (h : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) {u : S → D.bundle.E}
    (h₀ : ∀ t ≤ 1 / 3, ∀ x, U (t, x) = u x) (h₁ : ∀ t, 2 / 3 ≤ t → ∀ x, U (t, x) = u x)
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    pathDefect D hγ β hU z = 0 := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) S
  obtain ⟨ψ, hψ, hloc, hψe⟩ := Circle.exists_contMDiff_of_flat_ends hU h₀ h₁
  obtain ⟨e₀⟩ := D.nonempty_total
  obtain ⟨K, hK, hK0, hK1, hKv⟩ := exists_homotopy_kernel D (M := Circle × S)
    (by simp [Module.finrank_prod]) hψ
    (contMDiff_const (c := e₀))
  have hKh : ∀ t q (τ : ℝ) (v : EuclideanSpace ℝ (Fin 1)), D.connection (K (t, q))
      (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) D.IP K (t, q)
        ((τ, (v, 0)) : ℝ × (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) = 0 := by
    intro t q τ v
    refine hKv q _ ?_ ?_ t τ
    · obtain ⟨ψ', hψ', hev⟩ := hloc q.1
      have hd : (fun w : Circle × S => U (ψ w.1, w.2)) =ᶠ[𝓝 q] fun w => U (ψ' w.1, w.2) := by
        filter_upwards [(continuous_fst.tendsto q).eventually hev] with r hr
        exact hr r.2
      rw [hd.mfderiv_eq]
      refine (PrincipalBundle.form_apply_congr D.connection hd.self_of_nhds _).trans
        (horizontal_comp_prodMk D hU h (f := ψ' ∘ Prod.fst) (x := Prod.snd)
          ((hψ'.mdifferentiableAt (by simp)).comp q mdifferentiableAt_fst) mdifferentiableAt_snd ?_)
      rw [mfderiv_snd]
      rfl
    · rw [mfderiv_const]
      exact map_zero _
  -- the cycle of the torus
  have hE : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞
      fun q : ℝ × S => (Circle.exp (π * (2 * q.1 - 1)), q.2) :=
    (Circle.contMDiff_exp_affine.comp contMDiff_fst).prodMk contMDiff_snd
  have hc : chainBoundary 1 (pushChain hE 2 (crossOne 1 (Finsupp.single unitPath 1) z)) = 0 := by
    have h1 := chainBoundary_crossOne_one (I := 𝓘(ℝ, ℝ)) unitPath z
    rw [hz, map_zero, add_zero] at h1
    rw [chainBoundary_pushChain hE, h1, map_sub, pushChain_pushChain, pushChain_pushChain,
      sub_eq_zero]
    refine pushChain_congr _ _ (fun x => ?_) 1 z
    refine Prod.ext ?_ rfl
    show Circle.exp (π * (2 * unitPath.1 (stdSimplex.vertex 1) - 1)) =
      Circle.exp (π * (2 * unitPath.1 (stdSimplex.vertex 0) - 1))
    rw [unitPath_vertex_one, unitPath_vertex_zero,
      show π * (2 * 1 - 1) = π * (2 * 0 - 1) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi,
      mul_one]
  have e := translateDefect_sub_ends D hK (hγ.comp contMDiff_snd)
    (translateDefect_chainBoundary_homotopy D hβ hγ hK hKh)
    (pushChain hE 2 (crossOne 1 (Finsupp.single unitPath 1) z))
  rw [hc, map_zero, map_zero, sub_eq_zero] at e
  -- the end over the constant map has the value of a cycle of the curve
  have hsnd : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (Prod.snd : Circle × S → S) := contMDiff_snd
  have hconst : ContMDiff (𝓡 1) D.IP ∞ fun _ : S => e₀ := contMDiff_const
  have e₁ : translateDefect D β (hconst.comp hsnd) (hγ.comp hsnd)
      (pushChain hE 2 (crossOne 1 (Finsupp.single unitPath 1) z)) = 0 := by
    rw [← translateDefect_pushChain D β hconst hγ hsnd]
    exact translateDefect_curve D hβ hγ hconst (by rw [chainBoundary_pushChain hsnd, hc, map_zero])
  refine Eq.trans ?_
    (e.symm.trans ((translateDefect_congr D _ _ _ _ hK1 (fun _ => rfl) _).trans e₁))
  rw [translateDefect_pushChain, translateDefect_apply, pathDefect, translateDefect_apply]
  have hUK : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, U (t, x) = K (0, (Circle.exp (π * (2 * t - 1)), x)) :=
    fun t ht x => by rw [hK0]; exact (hψe t ht x).symm
  refine congrArg₂ (fun a b => β a - β b) ?_ ?_
  · exact pushChain_crossOne_congr_of_eqOn _ _ hUK 1 z
  · exact pushChain_crossOne_congr_of_eqOn _ _
      (fun t ht x => congrArg (op (γ x) • ·) (hUK t ht x)) 1 z

/-- The difference for a closed horizontal path vanishes. -/
theorem pathDefect_eq_zero_of_closed {U : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (h : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) (hclosed : ∀ x, U (0, x) = U (1, x))
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    pathDefect D hγ β hU z = 0 := by
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := Real.exists_flat_ends
  have hφU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ fun q : ℝ × S => U (φ q.1, q.2) :=
    hU.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞
      fun w : ℝ × (ℝ × S) => (1 - w.1) * φ w.2.1 + w.1 * w.2.1 := by
    have hc : ContDiff ℝ ∞ fun w : ℝ × ℝ => (1 - w.1) * φ w.2 + w.1 * w.2 :=
      ((contDiff_const.sub contDiff_fst).mul (hφ.comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_snd)
    exact hc.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd))
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) (𝓡 1) ∞
      (Prod.snd ∘ Prod.snd : ℝ × (ℝ × S) → S) := contMDiff_snd.comp contMDiff_snd
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ fun q : ℝ × S => U (0, q.2) :=
    hU.comp (contMDiff_const.prodMk contMDiff_snd)
  have e := pathDefect_square D hβ hγ (hU.comp (hf.prodMk hx)) (fun t q τ v => ?_) hφU hU hc hc
    (fun q => by simp) (fun q => by simp) (fun t x => by simp [hφ0 0 (by norm_num)])
    (fun t x => by simp [hφ1 1 (by norm_num), hclosed]) hz
  · rw [sub_self, eq_comm, sub_eq_zero] at e
    rw [e]
    refine pathDefect_eq_zero_of_flat D hβ hγ hφU (horizontal_reparam hU h hφ)
      (u := fun x => U (0, x)) (fun t ht x => by rw [hφ0 t ht])
      (fun t ht x => by rw [hφ1 t ht, hclosed]) hz
  · refine horizontal_comp_prodMk D hU h (hf.mdifferentiableAt (by simp))
      (hx.mdifferentiableAt (by simp)) ?_
    rw [mfderiv_comp _ mdifferentiableAt_snd mdifferentiableAt_snd, mfderiv_snd, mfderiv_snd]
    rfl

/-- Two horizontal paths are opposite sides of a square with horizontal sides, whose differences
have the same difference. -/
theorem exists_pathDefect_sub {U U' : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (h : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0)
    (hU' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U')
    (h' : ∀ q, D.connection (U' q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U' q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0)
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    ∃ (L : ℝ → ℝ × S → D.bundle.E) (hL : ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ (L a)),
      (∀ a q, D.connection (L a q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP (L a) q
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) ∧
      (∀ a x, L a (0, x) = U (a, x)) ∧ (∀ a x, L a (1, x) = U' (a, x)) ∧
      pathDefect D hγ β (hL 1) z - pathDefect D hγ β (hL 0) z =
        pathDefect D hγ β hU' z - pathDefect D hγ β hU z := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) S
  obtain ⟨T, hT, hT0, hT1, hTv⟩ := exists_homotopy_kernel D (M := ℝ × S)
    (by simp [Module.finrank_prod]) hU hU'
  have hs : ∀ a : ℝ, ContMDiff (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ fun x : S => (a, x) := fun a =>
    contMDiff_const.prodMk contMDiff_id
  have hTh : ∀ t q (τ v : ℝ), D.connection (T (t, q))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 1))) D.IP T (t, q)
        ((τ, (v, 0)) : ℝ × (ℝ × EuclideanSpace ℝ (Fin 1)))) = 0 := fun t q τ v =>
    hTv q _ (horizontal_smul (h q) v) (horizontal_smul (h' q) v) t τ
  have hL : ∀ a : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ fun q : ℝ × S => T (q.1, (a, q.2)) :=
    fun a => hT.comp (contMDiff_fst.prodMk ((hs a).comp contMDiff_snd))
  exact ⟨fun a q => T (q.1, (a, q.2)), hL,
    fun a => horizontal_comp hT (fun q => hTh q.1 q.2 1 0) (hs a), fun a x => hT0 (a, x),
    fun a x => hT1 (a, x),
    pathDefect_square D hβ hγ hT hTh hU hU' (hL 0) (hL 1) hT0 hT1 (fun _ _ => rfl)
      (fun _ _ => rfl) hz⟩

/-- Horizontal paths with the same ends have the same difference. -/
theorem pathDefect_eq_of_ends {U U' : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (h : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0)
    (hU' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U')
    (h' : ∀ q, D.connection (U' q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U' q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) (h₀ : ∀ x, U (0, x) = U' (0, x))
    (h₁ : ∀ x, U (1, x) = U' (1, x))
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    pathDefect D hγ β hU z = pathDefect D hγ β hU' z := by
  obtain ⟨L, hL, hLh, a₀, a₁, e⟩ := exists_pathDefect_sub D hβ hγ hU h hU' h' hz
  rw [pathDefect_eq_zero_of_closed D hβ hγ (hL 0) (hLh 0) (fun x => by rw [a₀, a₁, h₀]) hz,
    pathDefect_eq_zero_of_closed D hβ hγ (hL 1) (hLh 1) (fun x => by rw [a₀, a₁, h₁]) hz, sub_self,
    eq_comm, sub_eq_zero] at e
  exact e.symm

/-- The difference for the third side of a triangle of horizontal paths is the sum of the others. -/
theorem pathDefect_add {U V W : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (hUh : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ V)
    (hVh : ∀ q, D.connection (V q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP V q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0)
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ W)
    (hWh : ∀ q, D.connection (W q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP W q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) (e₀ : ∀ x, U (0, x) = W (0, x))
    (e₁ : ∀ x, U (1, x) = V (0, x)) (e₂ : ∀ x, V (1, x) = W (1, x))
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ} (hz : chainBoundary 0 z = 0) :
    pathDefect D hγ β hW z = pathDefect D hγ β hU z + pathDefect D hγ β hV z := by
  obtain ⟨L, hL, hLh, a₀, a₁, e⟩ := exists_pathDefect_sub D hβ hγ hU hUh hW hWh hz
  rw [pathDefect_eq_zero_of_closed D hβ hγ (hL 0) (hLh 0) (fun x => by rw [a₀, a₁, e₀]) hz,
    pathDefect_eq_of_ends D hβ hγ (hL 1) (hLh 1) hV hVh (fun x => by rw [a₀, e₁])
      (fun x => by rw [a₁, e₂]) hz, sub_zero] at e
  rw [e, add_sub_cancel]

omit [T2Space S] [CompactSpace S] in
/-- The difference over the product of the interval with a boundary. -/
theorem pathDefect_chainBoundary {U : ℝ × S → D.bundle.E}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U)
    (h : ∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
      ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) {u₀ u₁ : S → D.bundle.E}
    (hu₀ : ContMDiff (𝓡 1) D.IP ∞ u₀) (hu₁ : ContMDiff (𝓡 1) D.IP ∞ u₁)
    (h₀ : ∀ x, U (0, x) = u₀ x) (h₁ : ∀ x, U (1, x) = u₁ x) (w : SmoothSimplex (𝓡 1) S 2 →₀ ℤ) :
    pathDefect D hγ β hU (chainBoundary 1 w) =
      translateDefect D β hu₁ hγ w - translateDefect D β hu₀ hγ w := by
  refine (translateDefect_sub_ends D hU hγ (translateDefect_chainBoundary_family D hβ hγ hU
    fun q v => horizontal_smul (h q) v) w).symm.trans (congrArg₂ (· - ·) ?_ ?_)
  · exact translateDefect_congr D _ _ _ _ h₁ (fun _ => rfl) _
  · exact translateDefect_congr D _ _ _ _ h₀ (fun _ => rfl) _

include hγ in
/-- **The phases of a loop in the group.** Some function of modulus one of a curve in the universal
total space and a fundamental cycle of the curve changes along every horizontal path of curves, and
every change of the cycle, by the difference of the values of `β` on the path and on its translate
by `γ`. -/
theorem exists_loopGenerator (o : Orientation (𝓡 1) S) :
    ∃ v : C^∞⟮𝓡 1, S; D.IP, D.bundle.E⟯ → SmoothFundamentalCycle o 1 → Circle,
      ∀ (u₀ u₁ : C^∞⟮𝓡 1, S; D.IP, D.bundle.E⟯) (U : ℝ × S → D.bundle.E)
        (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP ∞ U),
        (∀ q, D.connection (U q) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) D.IP U q
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 1)))) = 0) →
        (∀ x, U (0, x) = u₀ x) → (∀ x, U (1, x) = u₁ x) →
        ∀ (z₀ z₁ : SmoothFundamentalCycle o 1) (w : SmoothSimplex (𝓡 1) S 2 →₀ ℤ),
          chainBoundary 1 w = z₁.chain - z₀.chain →
          v u₁ z₁ = AddCircle.toCircle (β (pushChain hU 2
              (crossOne 1 (Finsupp.single unitPath 1) z₀.chain)) +
            β (pushChain u₁.contMDiff 2 w) -
            β (pushChain (contMDiff_translate D hU (hγ.comp contMDiff_snd)) 2
              (crossOne 1 (Finsupp.single unitPath 1) z₀.chain)) -
            β (pushChain (contMDiff_translate D u₁.contMDiff hγ) 2 w)) * v u₀ z₀ := by
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) S
  obtain ⟨e₀⟩ := D.nonempty_total
  obtain ⟨z⟩ := SmoothFundamentalCycle.nonempty_curve o
  choose c hc using fun z' => SmoothFundamentalCycle.exists_chainBoundary_eq_sub_curve z z'
  choose K hK hK₀ hK₁ hKh using fun u : C^∞⟮𝓡 1, S; D.IP, D.bundle.E⟯ =>
    exists_horizontal_homotopy D (M := S) (by simp) (contMDiff_const (c := e₀)) u.contMDiff
  refine ⟨fun u z' => AddCircle.toCircle (pathDefect D hγ β (hK u) z.chain +
    translateDefect D β u.contMDiff hγ (c z')), fun u₀ u₁ U hU hUh h₀ h₁ z₀ z₁ w hw => ?_⟩
  have e₁ := pathDefect_add D hβ hγ (hK u₀) (hKh u₀) hU hUh (hK u₁) (hKh u₁)
    (fun x => by rw [hK₀, hK₀]) (fun x => by rw [hK₁, h₀]) (fun x => by rw [h₁, hK₁])
    z.chainBoundary_eq_zero
  have e₂ := pathDefect_chainBoundary D hβ hγ hU hUh u₀.contMDiff u₁.contMDiff h₀ h₁ (c z₀)
  have e₃ := translateDefect_curve D hβ hγ u₁.contMDiff (c := c z₁ - c z₀ - w)
    (by rw [map_sub, map_sub, hc, hc, hw]; abel)
  rw [hc, pathDefect, map_sub, map_sub] at e₂
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at e₃
  have e₄ : pathDefect D hγ β hU z₀.chain = translateDefect D β u₁.contMDiff hγ (c z₀) -
      translateDefect D β u₀.contMDiff hγ (c z₀) + pathDefect D hγ β hU z.chain :=
    sub_eq_iff_eq_add.1 e₂
  have e₅ : β (pushChain hU 2 (crossOne 1 (Finsupp.single unitPath 1) z₀.chain)) +
      β (pushChain u₁.contMDiff 2 w) -
      β (pushChain (contMDiff_translate D hU (hγ.comp contMDiff_snd)) 2
        (crossOne 1 (Finsupp.single unitPath 1) z₀.chain)) -
      β (pushChain (contMDiff_translate D u₁.contMDiff hγ) 2 w) =
      pathDefect D hγ β hU z₀.chain + translateDefect D β u₁.contMDiff hγ w := by
    rw [pathDefect, translateDefect_apply, translateDefect_apply]
    abel
  refine Eq.trans (congrArg AddCircle.toCircle ?_) (AddCircle.toCircle_add _ _)
  rw [e₅, e₄, e₁, e₃]
  abel

end FurtherTheory
