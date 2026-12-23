/-
The coloured pairs of a polar family have the shape of a face.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons.Variation
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.AngularValue
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourVariation

/-!
# The shape of the pairs of a polar family

Inside a block a coloured pair is minus the angular form on equal colours plus the diagonal part
at the place of the block.  The angular form sees the parameter, the place and the ray of the
difference of the offsets, the diagonal part the parameter and the place, and a pair between two
blocks the two places.

## Main definitions

* `Gauge.AxelrodSinger.frameReading`: a framing read in a chart.
* `Gauge.AxelrodSinger.faceAngularForms`: minus the angular form inside a block.
* `Gauge.AxelrodSinger.faceTensorForms`: the diagonal part in colours.

## Main results

* `Gauge.AxelrodSinger.faceAngularForms_apply`
* `Gauge.AxelrodSinger.IsPolarFamily.hasColourShape_pairFaceForms`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel familyPull position BlockMap twoFormBilin twoFormBilin_apply)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The inverse of a framing read in the chart at `x₀`, with the parameter. -/
def frameReading (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M)
    (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    ((τ z.1 ((extChartAt (𝓡 3) x₀).symm z.2)).symm.toLinearMap.comp
      (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z.2)
        ((extChartAt (𝓡 3) x₀).symm z.2)).toLinearMap)

variable {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- A framing of family data read in a chart is smooth. -/
theorem IsFamilyData.contDiffAt_frameReading (hd : IsFamilyData o τ α) (x₀ : M)
    {z : ℝ × EuclideanSpace ℝ (Fin 3)} (hz : z.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContDiffAt ℝ ∞ (frameReading τ x₀) z :=
  ((contDiffOn_clm_apply (s := univ ×ˢ (extChartAt (𝓡 3) x₀).target)).2 fun v w hw =>
    ((hd.contDiffAt_framedDirection x₀ (w := (w.1, w.2, v)) hw.2).comp
      (f := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => (z.1, z.2, v)) w
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).contDiffWithinAt).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target x₀)).mem_nhds ⟨mem_univ _, hz⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E}
  {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}

variable (f₀ : E3 → M) (z : Fin m → M) (f : BlockMap cl)
  (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

/-- The parameter and the position of the block of `a`. -/
def blockBase (a : Fin m) : ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (position (f.first (some a)))

/-- Minus the angular form inside a block. -/
def faceAngularForms (a b : Fin m) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  if f.first (some a) = f.first (some b) then
    -twoFormBilin (angularForm (blockDirection f₀ z f τ a b) (blockConnection f₀ z f α a) w)
  else 0

/-- The diagonal part in colours at the place of a block. -/
def faceTensorForms {κ : Type*} (e : κ → E) (s : M → P.E)
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (ξ ζ : κ) (a : Fin m) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  twoFormBilin (blockDiagonalPart s f₀ z f ρ a (e ξ) (e ζ) w)

variable {f₀ z τ α}

omit [DecidableEq ι] in
/-- **The angular form inside a block** as the value of its ingredients. -/
theorem faceAngularForms_apply (hd : IsFamilyData o τ α) {a b : Fin m}
    (heq : f.first (some a) = f.first (some b)) (hza : z a ≠ f₀ 0) {t : ℝ} {q : Fin m → E3}
    (hq : position (f.first (some a)) q ∈ (extChartAt (𝓡 3) (z a)).target)
    (hδ : f.offsetVector (some b, some a) q ≠ 0) (X Z : ℝ × (Fin m → E3)) :
    faceAngularForms f₀ z f τ α a b (t, q) X Z =
      -angularValue (frameReading τ (z a) (blockBase f a (t, q)) (f.offsetVector (some b, some a) q))
        (fderiv ℝ (frameReading τ (z a)) (blockBase f a (t, q)) (blockBase f a X)
            (f.offsetVector (some b, some a) q) +
          frameReading τ (z a) (blockBase f a (t, q)) (f.offsetVector (some b, some a) X.2))
        (fderiv ℝ (frameReading τ (z a)) (blockBase f a (t, q)) (blockBase f a Z)
            (f.offsetVector (some b, some a) q) +
          frameReading τ (z a) (blockBase f a (t, q)) (f.offsetVector (some b, some a) Z.2))
        (connectionInChart α (z a) (blockBase f a (t, q)) (blockBase f a X))
        (connectionInChart α (z a) (blockBase f a (t, q)) (blockBase f a Z))
        (fderiv ℝ (connectionInChart α (z a)) (blockBase f a (t, q)) (blockBase f a X)
            (blockBase f a Z) -
          fderiv ℝ (connectionInChart α (z a)) (blockBase f a (t, q)) (blockBase f a Z)
            (blockBase f a X)) := by
  have hnear : ∀ᶠ w in 𝓝 (t, q),
      position (f.first (some a)) w.2 ∈ (extChartAt (𝓡 3) (z a)).target :=
    ((position (f.first (some a))).continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (z a)).mem_nhds hq)
  have hang : angularForm (blockDirection f₀ z f τ a b) (blockConnection f₀ z f α a) (t, q) =
      angularForm
        (fun w => frameReading τ (z a) (blockBase f a w)
          (((f.offsetVector (some b, some a)).comp (ContinuousLinearMap.snd ℝ ℝ _)) w))
        (fun w => (connectionInChart α (z a) (blockBase f a w)).comp (blockBase f a)) (t, q) := by
    refine angularForm_congr ?_ ?_
    · filter_upwards [hnear] with w hw
      exact blockDirection_eq f (t := w.1) (q := w.2) (b := b) hza hw
    · filter_upwards [hnear] with w hw
      exact blockConnection_eq f (t := w.1) (q := w.2) (b := b) hza hw
  have hL := (hd.contDiffAt_frameReading (z a) (z := blockBase f a (t, q)) hq).differentiableAt
    (by simp)
  have hA := ((hd.smooth_form (z a)).contDiffAt
    ((isOpen_univ.prod (isOpen_extChartAt_target (z a))).mem_nhds
      (x := blockBase f a (t, q)) ⟨mem_univ _, hq⟩)).differentiableAt (by simp)
  have h0 : frameReading τ (z a) (blockBase f a (t, q)) (f.offsetVector (some b, some a) q) ≠ 0 :=
    fun h => hδ (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero hq h)
  simp only [faceAngularForms, if_pos heq, neg_apply, twoFormBilin_apply]
  rw [hang]
  exact congrArg Neg.neg (angularForm_linearDirection (blockBase f a)
    ((f.offsetVector (some b, some a)).comp (ContinuousLinearMap.snd ℝ ℝ _)) hL hA h0 X Z)

omit [IsManifold (𝓡 3) ∞ M] [DecidableEq ι] in
/-- A component pulled back by two points of a face, on two vectors. -/
theorem familyPull_scaledPoint {Ω' : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
    {a b : Fin m} {q : Fin m → E3}
    (ha : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q))
    (hb : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z b)) (position (f.first (some b)) q))
    (t : ℝ) (X Z : ℝ × (Fin m → E3)) :
    familyPull Ω' (fun x => f.scaledPoint f₀ z a (0, x)) (fun x => f.scaledPoint f₀ z b (0, x))
        (t, q) ![X, Z] =
      (show (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ from
          Ω' (t, placeMap f₀ (z a) (position (f.first (some a)) q),
            placeMap f₀ (z b) (position (f.first (some b)) q)))
        ![(X.1, mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
              (position (f.first (some a)) X.2),
            mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z b)) (position (f.first (some b)) q)
              (position (f.first (some b)) X.2)),
          (Z.1, mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
              (position (f.first (some a)) Z.2),
            mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z b)) (position (f.first (some b)) q)
              (position (f.first (some b)) Z.2))] := by
  have hfun : ∀ c : Fin m, (fun x => f.scaledPoint f₀ z c (0, x)) =
      placeMap f₀ (z c) ∘ position (f.first (some c)) := fun c => funext fun x => f.scaledPoint_zero c
  rw [hfun, hfun]
  unfold familyPull Manifold.pullback
  rw [Manifold3.KKT.mfderiv_parameterPair
      (ha.comp q (position _).differentiableAt.mdifferentiableAt)
      (hb.comp q (position _).differentiableAt.mdifferentiableAt),
    mfderiv_comp q ha (position _).differentiableAt.mdifferentiableAt,
    mfderiv_comp q hb (position _).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  exact congrArg
    (show (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ from
      Ω' (t, placeMap f₀ (z a) (position (f.first (some a)) q),
        placeMap f₀ (z b) (position (f.first (some b)) q)))
    (funext fun i => by fin_cases i <;> rfl)

variable {r ε : ℝ} {N : Set (Fin m → E3)}
  {b : Basis (Fin (finrank ℝ E)) ℝ E}
  (he : IsEndParametrisation o f₀) (hr : r ≤ 1) (hε : IsRadius f₀ r z ε) (hz : ∀ v, z v ≠ f₀ 0)
  (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
  (hcl : ∀ a b, cl a = cl b ↔ place f₀ z a = place f₀ z b)
  (hN : ∀ x ∈ N, ∀ v, x v ∈ Metric.closedBall (placeCentre f₀ (z v)) ε)
  (h : IsPolarFamily Θ B τ α Ω ρ) (hs : IsParallelSection Θ U s) (hd : IsFamilyData o τ α)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
include he hr hε hz hzU hcl hN h hs hd hb

/-- **The coloured pairs of a polar family have the shape of a face.** -/
theorem IsPolarFamily.hasColourShape_pairFaceForms (J : Set ℝ) :
    HasColourShape f (structureConstant I (G := G) B b)
      (pairFaceForms Ω B (⇑b) s f₀ z f τ α ρ) (faceAngularForms f₀ z f τ α)
      (faceTensorForms f₀ z f (⇑b) s ρ) J N := by
  have hfin : ∀ a, f.first (some a) ≠ none := first_ne_none f hz hcl
  have hball : ∀ {q : Fin m → E3}, q ∈ f.genericSet N → ∀ a,
      position (f.first (some a)) q ∈ Metric.closedBall (placeCentre f₀ (z a)) ε :=
    fun hq a => f.position_first_mem_ball hε hN hq (some a)
  have htarget : ∀ {q : Fin m → E3}, q ∈ f.genericSet N → ∀ a,
      position (f.first (some a)) q ∈ (extChartAt (𝓡 3) (z a)).target :=
    fun hq a => hε.mem_target (some a) (hz a) _ (hball hq a)
  have hmd : ∀ {q : Fin m → E3}, q ∈ f.genericSet N → ∀ a, MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3)
      (placeMap f₀ (z a)) (position (f.first (some a)) q) := fun hq a =>
    (contMDiffAt_placeMap he hr hε (a := some a) (hball hq a)).mdifferentiableAt (by simp)
  have hpl : ∀ {a a' : Fin m}, f.first (some a') = f.first (some a) → z a' = z a :=
    fun e => f.place_eq_of_first_eq hcl e
  have hoff : ∀ (c d : Option (Fin m)) (x : Fin m → E3),
      f.offsetVector (c, d) x = -f.offsetVector (d, c) x := fun c d x => by
    simp [BlockMap.offsetVector]
  have hinner : ∀ t, ∀ a a₁ a' a₁' : Fin m, a ≠ a₁ → a' ≠ a₁' →
      f.first (some a₁) = f.first (some a) → f.first (some a') = f.first (some a) →
      f.first (some a₁') = f.first (some a) →
      ∀ (g : (Fin m → E3) →L[ℝ] Fin m → E3) (σ : ℝ), σ ≠ 0 →
      (∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w ∧
        f.offsetVector (some a', some a₁') (g w) = σ • f.offsetVector (some a, some a₁) w) →
      ∀ q ∈ f.genericSet N, g q ∈ f.genericSet N → ∀ x y,
        faceAngularForms f₀ z f τ α a' a₁' (t, g q) (x.1, g x.2) (y.1, g y.2) =
          Real.sign σ * faceAngularForms f₀ z f τ α a a₁ (t, q) x y := by
    intro t a a₁ a' a₁' hab hab' h1 h2 h3 g σ hσ hg q hq hgq x y
    have hδ := f.offsetVector_ne_zero hq (fun e => hab (Option.some_inj.1 e).symm) h1
    have hδ' := f.offsetVector_ne_zero hgq (fun e => hab' (Option.some_inj.1 e).symm)
      (h3.trans h2.symm)
    rw [faceAngularForms_apply f hd (h2.trans h3.symm) (hz a') (htarget hgq a') hδ',
      faceAngularForms_apply f hd h1.symm (hz a) (htarget hq a) hδ, hpl h2]
    have hbase : ∀ v : ℝ × (Fin m → E3), blockBase f a' (v.1, g v.2) = blockBase f a v := fun v => by
      show (v.1, position (f.first (some a')) (g v.2)) = (v.1, position (f.first (some a)) v.2)
      rw [h2, (hg v.2).1]
    have hvec : ∀ w : Fin m → E3, f.offsetVector (some a₁', some a') (g w) =
        σ • f.offsetVector (some a₁, some a) w := fun w => by
      rw [hoff, (hg w).2, hoff (some a), smul_neg, neg_neg]
    simp only [hbase x, hbase y, hbase (t, q), hvec, map_smul, ← smul_add, angularValue_smul hσ]
    ring
  have hanti : ∀ (a a₁ : Fin m) (w x y : ℝ × (Fin m → E3)),
      faceAngularForms f₀ z f τ α a a₁ w y x = -faceAngularForms f₀ z f τ α a a₁ w x y := by
    intro a a₁ w x y
    by_cases e : f.first (some a) = f.first (some a₁)
    · simp only [faceAngularForms, if_pos e, neg_apply, twoFormBilin_apply]
      set θ := angularForm (blockDirection f₀ z f τ a a₁) (blockConnection f₀ z f α a) w
      rw [show (![y, x] : Fin 2 → ℝ × (Fin m → E3)) = ![x, y] ∘ Equiv.swap 0 1 from
        funext fun i => by fin_cases i <;> rfl]
      exact congrArg Neg.neg (θ.toAlternatingMap.map_swap ![x, y] (i := 0) (j := 1) (by simp))
    · simp [faceAngularForms, if_neg e]
  have hscalar : f.HasFaceShape (faceAngularForms f₀ z f τ α) J N := by
    refine ⟨fun t _ q hq a a₁ hab x y => ?_, fun t _ q hq a a₁ hab w hw => ?_,
      fun t _ a a₁ a' a₁' hab hab' h1 h2 h3 _ => hinner t a a₁ a' a₁' hab hab' h1 h2 h3,
      fun t _ a a₁ a' a₁' hne _ _ h2 h3 g _ q _ _ x y => ?_⟩
    · by_cases e : f.first (some a) = f.first (some a₁)
      · have hh := hinner t a a₁ a₁ a hab hab.symm e.symm e.symm rfl
          (ContinuousLinearMap.id ℝ _) (-1) (by norm_num)
          (fun w => ⟨rfl, by rw [neg_one_smul]; exact hoff _ _ w⟩) q hq hq x y
        rw [Real.sign_of_neg (by norm_num), neg_one_mul, ← hanti] at hh
        exact hh
      · simp [faceAngularForms, if_neg e, if_neg (Ne.symm e)]
    · refine ContinuousLinearMap.ext fun y => ?_
      by_cases e : f.first (some a) = f.first (some a₁)
      · rw [BlockMap.Invisible, if_neg (not_or.2 ⟨hfin a, hfin a₁⟩)] at hw
        obtain ⟨h0, hpa, -, hc⟩ := hw
        obtain ⟨c, hc⟩ := hc e
        have hδ := f.offsetVector_ne_zero hq (fun e' => hab (Option.some_inj.1 e').symm) e.symm
        rw [faceAngularForms_apply f hd e (hz a) (htarget hq a) hδ]
        have hX : blockBase f a w = 0 := Prod.ext h0 hpa
        have hδw : f.offsetVector (some a₁, some a) w.2 =
            c • f.offsetVector (some a₁, some a) q := by
          rw [hoff, hc, hoff (some a₁), smul_neg]
        simp only [hX, hδw, map_zero, zero_apply, zero_add, map_smul, sub_self]
        have hd0 : frameReading τ (z a) (blockBase f a (t, q))
            (f.offsetVector (some a₁, some a) q) ≠ 0 := fun h0 => hδ
          (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero (htarget hq a) h0)
        rw [angularValue_radial hd0, neg_zero]
      · simp [faceAngularForms, if_neg e]
    · simp [faceAngularForms, if_neg hne, if_neg (show ¬f.first (some a') = f.first (some a₁') by
        rw [h2, h3]; exact hne)]
  have hcross : ∀ {q : Fin m → E3}, q ∈ f.genericSet N → ∀ (t : ℝ) (ξ ζ : Fin (finrank ℝ E))
      (a a₁ : Fin m), f.first (some a₁) ≠ f.first (some a) → ∀ X Z,
      pairFaceForms Ω B (⇑b) s f₀ z f τ α ρ ξ ζ a a₁ (t, q) X Z =
        Ω t (s (placeMap f₀ (z a) (position (f.first (some a)) q)))
          (s (placeMap f₀ (z a₁) (position (f.first (some a₁)) q)))
          ![(X.1, mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
                (position (f.first (some a)) X.2),
              mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a₁)) (position (f.first (some a₁)) q)
                (position (f.first (some a₁)) X.2)),
            (Z.1, mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
                (position (f.first (some a)) Z.2),
              mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a₁)) (position (f.first (some a₁)) q)
                (position (f.first (some a₁)) Z.2))] (b ξ) (b ζ) := by
    intro q hq t ξ ζ a a₁ hne X Z
    rw [pairFaceForms, twoFormBilin_apply, colourFaceTwoForm, if_neg (Ne.symm hne),
      familyPull_scaledPoint f (hmd hq a) (hmd hq a₁)]
    rfl
  exact
  { finite := hfin
    scalar := hscalar
    symm := by
      intro t ht q hq ξ ζ a a₁ hab x y
      by_cases e : f.first (some a₁) = f.first (some a)
      · have hρ : ∀ (v v' : ℝ × E3), ρ (t, s (blockPlace f₀ z f a q)) ![v, v'] (b ζ) (b ξ) =
            ρ (t, s (blockPlace f₀ z f a q)) ![v', v] (b ξ) (b ζ) := fun v v' => by
          rw [h.antisymm_rho, show (![v', v] : Fin 2 → ℝ × E3) = ![v, v'] ∘ Equiv.swap 0 1 from
            funext fun i => by fin_cases i <;> rfl]
          exact (congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (b ξ) (b ζ))
            ((ρ (t, s (blockPlace f₀ z f a q))).toAlternatingMap.map_swap ![v, v'] (i := 0) (j := 1)
              (by simp))).symm
        have hsc := hscalar.symm t ht q hq a a₁ hab x y
        simp only [faceAngularForms, if_pos e, if_pos e.symm, neg_apply, neg_inj,
          twoFormBilin_apply] at hsc
        simp only [pairFaceForms, twoFormBilin_apply, colourFaceTwoForm, if_pos e, if_pos e.symm,
          ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          hsc, hb, eq_comm (a := ζ)]
        refine congrArg (· - _) ?_
        have hp : blockPlace f₀ z f a₁ q = blockPlace f₀ z f a q := by
          rw [blockPlace, blockPlace, hpl e, e]
        have hD : blockDifferential f₀ z f a₁ q = blockDifferential f₀ z f a q := by
          rw [blockDifferential, blockDifferential, hpl e, e]
        simp only [blockDiagonalPart, hp, hD, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have e₂ : ∀ u v, (⇑(blockDifferential f₀ z f a q) ∘ ![u, v]) =
            ![blockDifferential f₀ z f a q u, blockDifferential f₀ z f a q v] := fun u v => by
          funext i; fin_cases i <;> rfl
        rw [e₂, e₂]
        exact hρ _ _
      · rw [hcross hq t ζ ξ a₁ a (Ne.symm e), hcross hq t ξ ζ a a₁ e]
        set pa := placeMap f₀ (z a) (position (f.first (some a)) q)
        set pb := placeMap f₀ (z a₁) (position (f.first (some a₁)) q)
        have hpa := (hs.2.2 pa (hzU a _ (hball hq a))).1
        have hpb := (hs.2.2 pb (hzU a₁ _ (hball hq a₁))).1
        have hne : P.proj (s pa) ≠ P.proj (s pb) := by
          rw [hpa, hpb]
          exact f.placeMap_first_ne hε hN hq he hr hcl (c := some a) (d := some a₁) (Ne.symm e)
        set La : E3 →L[ℝ] E3 :=
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
        set Lb : E3 →L[ℝ] E3 :=
          mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a₁)) (position (f.first (some a₁)) q)
        let X' : ℝ × E3 × E3 :=
          (x.1, La (position (f.first (some a)) x.2), Lb (position (f.first (some a₁)) x.2))
        let Y' : ℝ × E3 × E3 :=
          (y.1, La (position (f.first (some a)) y.2), Lb (position (f.first (some a₁)) y.2))
        have hA := h.antisymm t (s pa) (s pb) hne ![X', Y'] (b ξ) (b ζ)
        have hS : Ω t (s pa) (s pb) ![Y', X'] (b ξ) (b ζ) =
            -Ω t (s pa) (s pb) ![X', Y'] (b ξ) (b ζ) := by
          rw [show (![Y', X'] : Fin 2 → ℝ × E3 × E3) = ![X', Y'] ∘ Equiv.swap 0 1 from
            funext fun i => by fin_cases i <;> rfl]
          exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (b ξ) (b ζ))
            ((Ω t (s pa) (s pb)).toAlternatingMap.map_swap ![X', Y'] (i := 0) (j := 1) (by simp))
        refine Eq.trans ?_ (hA.trans hS.symm)
        exact congrArg (fun w => Ω t (s pb) (s pa) w (b ζ) (b ξ))
          (funext fun i => by fin_cases i <;> rfl)
    block := by
      intro t _ q _ ξ ζ a a₁ _ e
      refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      simp only [pairFaceForms, faceTensorForms, twoFormBilin_apply, colourFaceTwoForm,
        if_pos e.symm, add_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hb]
      split_ifs
      · simp [faceAngularForms, if_pos e.symm, twoFormBilin_apply]; ring
      · simp
    killed := by
      intro t _ q hq ξ ζ a a₁ e u hu
      refine ContinuousLinearMap.ext fun y => ?_
      rw [hcross hq t ξ ζ a a₁ e, hu, hu]
      refine congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A (b ξ) (b ζ))
        ((Ω t _ _).map_coord_zero (0 : Fin 2) ?_)
      exact Prod.ext rfl (Prod.ext (map_zero _) (map_zero _))
    cross := by
      intro t _ ξ ζ a a₁ a' a₁' e h2 h3 g hg q hq hgq x y
      rw [hcross hgq t ξ ζ a' a₁' (by rw [h2, h3]; exact e), hcross hq t ξ ζ a a₁ e]
      let Φ : M → E3 → E3 → E3 := fun p u v => mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ p) u v
      let val : (Fin m → E3) → Fin m → Fin m → (ℝ × (Fin m → E3)) → (ℝ × (Fin m → E3)) → ℝ :=
        fun q a a₁ X Z => Ω t (s (placeMap f₀ (z a) (position (f.first (some a)) q)))
          (s (placeMap f₀ (z a₁) (position (f.first (some a₁)) q)))
          ![(X.1, Φ (z a) (position (f.first (some a)) q) (position (f.first (some a)) X.2),
              Φ (z a₁) (position (f.first (some a₁)) q) (position (f.first (some a₁)) X.2)),
            (Z.1, Φ (z a) (position (f.first (some a)) q) (position (f.first (some a)) Z.2),
              Φ (z a₁) (position (f.first (some a₁)) q) (position (f.first (some a₁)) Z.2))] (b ξ) (b ζ)
      show val (g q) a' a₁' (x.1, g x.2) (y.1, g y.2) = val q a a₁ x y
      simp only [val, h2, h3, hpl h2, hpl h3, (hg q).1, (hg q).2, (hg x.2).1, (hg x.2).2, (hg y.2).1,
        (hg y.2).2]
    rho_antisymm := by
      intro t _ q _ ξ ζ a
      refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
      simp only [faceTensorForms, neg_apply, twoFormBilin_apply, blockDiagonalPart,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact h.antisymm_rho _ _ _ _
    rho_killed := by
      intro t _ q _ ξ ζ a u hu
      refine ContinuousLinearMap.ext fun y => ?_
      simp only [faceTensorForms, twoFormBilin_apply, blockDiagonalPart, zero_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) ?_
      refine Prod.ext rfl ?_
      let A : E3 →L[ℝ] E3 :=
        mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
      exact (congrArg A (hu (some a))).trans (map_zero A)
    rho_map := by
      intro t _ ξ ζ a g hg q _ _ x y
      have hp : blockPlace f₀ z f a (g q) = blockPlace f₀ z f a q := by
        rw [blockPlace, blockPlace, hg]
      have hD : blockDifferential f₀ z f a (g q) = blockDifferential f₀ z f a q := by
        rw [blockDifferential, blockDifferential, hg]
      simp only [faceTensorForms, twoFormBilin_apply, blockDiagonalPart, hp, hD,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine congrArg _ (funext fun i => ?_)
      let A : E3 →L[ℝ] E3 :=
        mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
      fin_cases i <;> exact Prod.ext rfl (congrArg A (hg _))
    bracket := by
      intro t _ q _ i a x y
      simp only [faceTensorForms, twoFormBilin_apply, blockDiagonalPart,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      exact h.zero_contraction b hb (t, s (blockPlace f₀ z f a q)) _ i }

end Gauge.AxelrodSinger

end
