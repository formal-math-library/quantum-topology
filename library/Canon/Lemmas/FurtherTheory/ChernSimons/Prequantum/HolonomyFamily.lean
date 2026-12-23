/-
The transports of a family of flat connections and their velocities.
-/
import Canon.Lemmas.Covering.TransportFamily
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Holonomy
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Periods
import Canon.Lemmas.Gauge.LieGaugeTransform
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Transports of a family of connections

For a family of connections with horizontal sections depending smoothly on the parameter, the
transport of each path is smooth in the parameter, and its logarithmic velocity is the period of
the variation.  Near a point the horizontal section at time `t` is the one at time zero times a
function `K t`, so the velocity of `K` is minus a primitive of the variation: the mixed second
derivatives of `K t y * (K t y₀)⁻¹` are symmetric.

## Main results

* `ChernSimons.SurfaceBundle.contMDiff_flatTransport`: smoothness in the parameter.
* `ChernSimons.SurfaceBundle.mfderiv_flatTransport`: the velocity is the period.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {q : P.surface.carrier → P.bundle.E}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- Where the connections of a family have horizontal sections depending smoothly on the
parameter, the transport of every path is smooth in the parameter. -/
theorem contMDiff_flatTransport (hq : ∀ x, P.bundle.proj (q x) = x) {γ : V → P.Connection}
    {τ : V → PathTransport P.surface.carrier G} (hτ : ∀ v, P.IsFlatTransport (γ v) q (τ v))
    (hfam : ∀ x, ∃ U, x ∈ U ∧ ∃ s : V × P.surface.carrier → P.bundle.E,
      ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ U) ∧
        ∀ v, P.IsHorizontalSection (γ v) U fun y => s (v, y))
    {b c : P.surface.carrier} (p : Path b c) :
    ContMDiff 𝓘(ℝ, V) I ∞ fun v => (τ v).toFun p := by
  choose U hxU s hs hh using hfam
  have hU : ∀ x, IsOpen (U x) := fun x => (hh x 0).1
  have hsmall : ∀ x ⦃b' c' : P.surface.carrier⦄ (δ : Path b' c'), (∀ r, δ r ∈ U x) →
      ContMDiff 𝓘(ℝ, V) I ∞ fun v => (τ v).toFun δ := by
    intro x b' c' δ hδ
    choose g hg using fun v => exists_coord hq (hh x v).2.2.1
    have hgy : ∀ y ∈ U x, ContMDiff 𝓘(ℝ, V) I ∞ fun v => g v y := by
      intro y hy
      obtain ⟨e, hye, he, hesm, -⟩ := P.isSmooth.exists_trivialization y
      have hm : ∀ v, s x (v, y) ∈ e.source := fun v =>
        e.mem_source.2 (by rw [(hh x v).2.2.1 y hy]; exact hye)
      have hmq : q y ∈ e.source := e.mem_source.2 (by rw [hq]; exact hye)
      have hsy : ContMDiff 𝓘(ℝ, V) P.IQ ∞ fun v => s x (v, y) := fun v =>
        ((hs x).contMDiffAt ((isOpen_univ.prod (hU x)).mem_nhds ⟨mem_univ v, hy⟩)).comp v
          (contMDiffAt_id.prodMk contMDiffAt_const)
      have h : ContMDiff 𝓘(ℝ, V) I ∞ fun v => (e (q y)).2⁻¹ * (e (s x (v, y))).2 :=
        contMDiff_const.mul
          ((contMDiff_snd.comp_contMDiffOn hesm).comp_contMDiff hsy hm)
      exact h.congr fun v => by rw [← hg v y hy, he _ hmq, inv_mul_cancel_left]
    have hb : b' ∈ U x := by simpa using hδ 0
    have hc : c' ∈ U x := by simpa using hδ 1
    exact ((hgy b' hb).mul (hgy c' hc).inv).congr fun v => by
      rw [hτ v (hh x v) (g v) (hg v) δ hδ, inv_inv]
      rfl
  let S : Submonoid (V → G) :=
    { carrier := {f | ContMDiff 𝓘(ℝ, V) I ∞ f}
      mul_mem' := fun hf hg => hf.mul hg
      one_mem' := contMDiff_const }
  exact PathTransport.mem_of_forall_nhds (H := S) (fun x => ⟨U x, (hU x).mem_nhds (hxU x),
    fun _ _ δ hδ => hsmall x δ hδ⟩) p

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The velocity at the unit of a product. -/
theorem mfderiv_mul_of_eq_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] {f g : N → G} {n : N} (hf : MDifferentiableAt J I f n)
    (hg : MDifferentiableAt J I g n) (hf1 : f n = 1) (hg1 : g n = 1) (v : TangentSpace J n) :
    @id E (mfderiv J I (fun m => f m * g m) n v) =
      @id E (mfderiv J I f n v) + @id E (mfderiv J I g n v) := by
  have h := LieGroup.mfderiv_mul_apply hf hg v
  rw [hf1, hg1, show (fun a : G => a * 1) = id from funext mul_one,
    show (fun b : G => 1 * b) = id from funext one_mul, mfderiv_id] at h
  exact h

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The velocity at the unit of a conjugate is the adjoint of the velocity. -/
theorem mfderiv_conj_of_eq_one {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] {f : N → G} {n : N} (hf : MDifferentiableAt J I f n) (hf1 : f n = 1)
    (a : G) (v : TangentSpace J n) :
    @id E (mfderiv J I (fun m => a * f m * a⁻¹) n v) = adE I a (@id E (mfderiv J I f n v)) := by
  exact mfderiv_comp_apply_of_eq (g := fun h : G => a * h * a⁻¹) (f := f) n
    (LieGroup.mdifferentiableAt_mul_mul a a⁻¹ 1) hf hf1 v

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- In a family of horizontal sections the coordinate `K` over the section at time zero has a
velocity whose differential is minus the variation. -/
theorem velocity_coordinate {γ : ℝ → P.Connection} {a : P.Variation}
    (ha : P.HasVariation γ 0 1 a) {U : Set P.surface.carrier}
    {S : ℝ × P.surface.carrier → P.bundle.E}
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) P.IQ ∞ S (univ ×ˢ U))
    (hh : ∀ t, P.IsHorizontalSection (γ t) U fun y => S (t, y))
    {κ : P.bundle.E → G} (hκs : ContMDiffOn P.IQ I ∞ κ (P.bundle.proj ⁻¹' U))
    (hκ : ∀ p, P.bundle.proj p ∈ U → op (κ p) • S (0, P.bundle.proj p) = p) :
    P.IsPrimitiveAlong a U (fun y => S (0, y))
      fun y => -@id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => κ (S (t, y))) 0 (1 : ℝ)) := by
  have hU : IsOpen U := (hh 0).1
  set K : ℝ × P.surface.carrier → G := κ ∘ S with hK
  have hKs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) I ∞ K (univ ×ˢ U) :=
    hκs.comp hS fun z hz => by
      show P.bundle.proj (S z) ∈ U
      rw [(hh z.1).2.2.1 z.2 hz.2]
      exact hz.2
  have hK0 : ∀ y ∈ U, K (0, y) = 1 := fun y hy => by
    have hπ : P.bundle.proj (S (0, y)) = y := (hh 0).2.2.1 y hy
    have h := hκ (S (0, y)) (hπ.symm ▸ hy)
    rw [hπ] at h
    exact P.bundle.smul_left_injective (S (0, y))
      (show op (κ (S (0, y))) • S (0, y) = op (1 : G) • S (0, y) by rw [h, op_one, one_smul])
  have hKeq : ∀ t, ∀ y ∈ U, op (K (t, y)) • S (0, y) = S (t, y) := fun t y hy => by
    have hπ : P.bundle.proj (S (t, y)) = y := (hh t).2.2.1 y hy
    have h := hκ (S (t, y)) (hπ.symm ▸ hy)
    rwa [hπ] at h
  set ξ : P.surface.carrier → E :=
    fun y => @id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => K (t, y)) 0 (1 : ℝ)) with hξ
  suffices key : ∀ y₀ ∈ U, ContMDiffAt (𝓡 2) 𝓘(ℝ, E) ∞ ξ y₀ ∧
      ∀ w, @id E (mfderiv (𝓡 2) 𝓘(ℝ, E) ξ y₀ w) =
        -@id E (a.1 (S (0, y₀)) (mfderiv (𝓡 2) P.IQ (fun y => S (0, y)) y₀ w)) by
    refine ⟨fun y hy => (ContMDiffAt.neg (key y hy).1).contMDiffWithinAt, fun y hy w => ?_⟩
    show @id E (mfderiv (𝓡 2) 𝓘(ℝ, E) (-ξ) y w) = _
    rw [mfderiv_neg]
    exact (congrArg Neg.neg ((key y hy).2 w)).trans (neg_neg _)
  intro y₀ hy₀
  set ψ := extChartAt (𝓡 2) y₀ with hψ
  set φ := extChartAt I (1 : G) with hφ
  set D := ψ.target ∩ ψ.symm ⁻¹' U with hD
  have hDo : IsOpen D := (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage
    (isOpen_extChartAt_target y₀) hU
  set R : ℝ × EuclideanSpace ℝ (Fin 2) → G :=
    fun z => K (z.1, ψ.symm z.2) * (K (z.1, y₀))⁻¹ with hR
  have hRs : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞ R (univ ×ˢ D) := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, ψ.symm z.2)) (univ ×ˢ D) :=
      (contDiff_fst.contMDiff.contMDiffOn).prodMk
        ((contMDiffOn_extChartAt_symm y₀).comp contDiff_snd.contMDiff.contMDiffOn
          fun z hz => hz.2.1)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (z.1, y₀)) :=
      contDiff_fst.contMDiff.prodMk contMDiff_const
    exact (hKs.comp h1 fun z hz => ⟨mem_univ _, hz.2.2⟩).mul
      (hKs.comp h2.contMDiffOn fun z _ => ⟨mem_univ _, hy₀⟩).inv
  set O := univ ×ˢ D ∩ R ⁻¹' φ.source with hO
  have hOo : IsOpen O := hRs.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hDo)
    (isOpen_extChartAt_source _)
  set h : ℝ × EuclideanSpace ℝ (Fin 2) → E := φ ∘ R with hh'
  have hhs : ContDiffOn ℝ ∞ h O := contMDiffOn_iff_contDiffOn.1 <|
    (contMDiffOn_extChartAt (I := I) (x := (1 : G))).comp (hRs.mono inter_subset_left)
      fun z hz => by
        rw [← extChartAt_source I]
        exact hz.2
  set z₀ := ψ y₀ with hz₀
  have hψ₀ : ψ.symm z₀ = y₀ := extChartAt_to_inv y₀
  have hz₀D : z₀ ∈ D := ⟨mem_extChartAt_target y₀, by rw [mem_preimage, hψ₀]; exact hy₀⟩
  have hR₀ : ∀ t, R (t, z₀) = 1 := fun t => by
    simp only [hR, hψ₀, mul_inv_cancel]
  have hmemt : ∀ t, (t, z₀) ∈ O := fun t =>
    ⟨⟨mem_univ _, hz₀D⟩, by rw [mem_preimage, hR₀]; exact mem_extChartAt_source _⟩
  have hKt : ∀ y ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => K (t, y)) 0 := fun y hy =>
    (((hKs.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ (0 : ℝ), hy⟩)).comp 0
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp))
  have hKy : ∀ t, MDifferentiableAt (𝓡 2) I (fun y => K (t, y)) y₀ := fun t =>
    (((hKs.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hy₀⟩)).comp y₀
      (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
  have hmem0 : ∀ z ∈ D, ((0 : ℝ), z) ∈ O := fun z hz =>
    ⟨⟨mem_univ _, hz⟩, by
      rw [mem_preimage, show R (0, z) = 1 by
        simp only [hR, hK0 _ hz.2, hK0 _ hy₀, inv_one, mul_one]]
      exact mem_extChartAt_source _⟩
  -- the derivative in the time
  have hT : ∀ z ∈ D, fderiv ℝ h (0, z) (1, 0) = ξ (ψ.symm z) - ξ y₀ := by
    intro z hz
    set f : ℝ → G := fun t => K (t, ψ.symm z) * (K (t, y₀))⁻¹ with hf
    have hinv : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t => (K (t, y₀))⁻¹) 0 :=
      ((contMDiff_inv I ∞).mdifferentiableAt (by simp)).comp 0 (hKt y₀ hy₀)
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) I f 0 :=
      (((hKs.contMDiffAt ((isOpen_univ.prod hU).mem_nhds
        (show ((0 : ℝ), ψ.symm z) ∈ (univ : Set ℝ) ×ˢ U from ⟨mem_univ _, hz.2⟩))).comp 0
        (contMDiffAt_id.prodMk contMDiffAt_const)).mul
        ((hKs.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ (0 : ℝ), hy₀⟩)).comp 0
        (contMDiffAt_id.prodMk contMDiffAt_const)).inv).mdifferentiableAt (by simp)
    have e1 : @id E (mfderiv 𝓘(ℝ, ℝ) I f 0 (1 : ℝ)) =
        ξ (ψ.symm z) + @id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => (K (t, y₀))⁻¹) 0 (1 : ℝ)) :=
      mfderiv_mul_of_eq_one (hKt _ hz.2) hinv (hK0 _ hz.2) (by rw [hK0 _ hy₀, inv_one]) _
    have e2 : ξ y₀ + @id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => (K (t, y₀))⁻¹) 0 (1 : ℝ)) = 0 := by
      refine (mfderiv_mul_of_eq_one (hKt _ hy₀) hinv (hK0 _ hy₀)
        (by rw [hK0 _ hy₀, inv_one]) (1 : ℝ)).symm.trans ?_
      rw [show (fun t : ℝ => K (t, y₀) * (K (t, y₀))⁻¹) = fun _ => (1 : G) from
        funext fun t => mul_inv_cancel _, mfderiv_const]
      rfl
    have e3 : @id E (mfderiv 𝓘(ℝ, ℝ) I f 0 (1 : ℝ)) = fderiv ℝ h (0, z) (1, 0) := by
      have hf0 : f 0 = 1 := by simp only [hf, hK0 _ hz.2, hK0 _ hy₀, inv_one, mul_one]
      rw [hfd.mfderiv]
      simp only [writtenInExtChartAt, mfld_simps, hf0, fderivWithin_univ]
      have hd : HasFDerivAt (fun t : ℝ => (t, z))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 :=
        (hasFDerivAt_id 0).prodMk (hasFDerivAt_const z 0)
      have hc := ((hhs.contDiffAt (hOo.mem_nhds (hmem0 z hz))).differentiableAt
        (by simp)).hasFDerivAt.comp 0 hd
      exact congrArg (fun L : ℝ →L[ℝ] E => L 1) hc.fderiv
    rw [← e3, e1, eq_sub_iff_add_eq, add_assoc,
      add_comm (@id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => (K (t, y₀))⁻¹) 0 (1 : ℝ))), e2, add_zero]
  -- the derivative in the point
  have hS0 : MDifferentiableAt (𝓡 2) P.IQ (fun y => S (0, y)) y₀ :=
    (((hh 0).2.1.contMDiffAt (hU.mem_nhds hy₀)).mdifferentiableAt (by simp))
  have hY : ∀ t (w : EuclideanSpace ℝ (Fin 2)), fderiv ℝ h (t, z₀) (0, w) =
      -@id E ((γ t).1 (S (0, y₀)) (mfderiv (𝓡 2) P.IQ (fun y => S (0, y)) y₀ w)) := by
    intro t w
    set f : P.surface.carrier → G := fun y => K (t, y) * (K (t, y₀))⁻¹ with hf
    have hfd : MDifferentiableAt (𝓡 2) I f y₀ :=
      (((hKs.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ t, hy₀⟩)).comp y₀
        (contMDiffAt_const.prodMk contMDiffAt_id)).mul
        contMDiffAt_const).mdifferentiableAt (by simp)
    have e3 : @id E (mfderiv (𝓡 2) I f y₀ w) = fderiv ℝ h (t, z₀) (0, w) := by
      have hf0 : f y₀ = 1 := mul_inv_cancel _
      rw [hfd.mfderiv]
      simp only [writtenInExtChartAt, mfld_simps, hf0, fderivWithin_univ]
      have hd : HasFDerivAt (fun z => (t, z))
          ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) z₀ :=
        (hasFDerivAt_const t z₀).prodMk (hasFDerivAt_id z₀)
      have hc := ((hhs.contDiffAt (hOo.mem_nhds (hmemt t))).differentiableAt
        (by simp)).hasFDerivAt.comp z₀ hd
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L w) hc.fderiv
    set k := K (t, y₀) with hk
    have hev : (fun y => S (t, y)) =ᶠ[𝓝 y₀] fun y => op (K (t, y)) • S (0, y) :=
      eventually_of_mem (hU.mem_nhds hy₀) fun y hy => (hKeq t y hy).symm
    have e4 := connection_mfderiv_smul (γ t) (hKy t) hS0 hev w
    have e0 : @id E ((γ t).1 (S (t, y₀)) (mfderiv (𝓡 2) P.IQ (fun y => S (t, y)) y₀ w)) = 0 :=
      (hh t).2.2.2 y₀ hy₀ w
    have e5 : @id E (mfderiv (𝓡 2) I f y₀ w) =
        adE I k (@id E (mfderiv (𝓡 2) I (fun y => k⁻¹ * K (t, y)) y₀ w)) := by
      rw [show f = fun y => k * (k⁻¹ * K (t, y)) * k⁻¹ from funext fun y => by
        rw [mul_inv_cancel_left]]
      exact mfderiv_conj_of_eq_one
        ((LieGroup.mdifferentiableAt_const_mul k⁻¹ _).comp y₀ (hKy t)) (inv_mul_cancel k) k w
    have e6 := eq_neg_of_add_eq_zero_right (e4.symm.trans e0)
    rw [← e3, e5, e6]
    exact (map_neg (adE I k) _).trans (congrArg Neg.neg ((adjoint_mul_apply k k⁻¹ _).symm.trans
      (by rw [mul_inv_cancel]; exact adjoint_one_apply _)))
  -- the symmetry of the second derivative
  have h0 : ContDiffAt ℝ ∞ h (0, z₀) := hhs.contDiffAt (hOo.mem_nhds (hmemt 0))
  have hd2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (0, z₀)) (0, z₀) :=
    ((h0.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have hsym := h0.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hT' : (fun z => ξ (ψ.symm z)) =ᶠ[𝓝 z₀] fun z => fderiv ℝ h (0, z) (1, 0) + ξ y₀ :=
    eventually_of_mem (hDo.mem_nhds hz₀D) fun z hz => by beta_reduce; rw [hT z hz, sub_add_cancel]
  have hξs : ContMDiffAt (𝓡 2) 𝓘(ℝ, E) ∞ ξ y₀ := by
    refine contMDiffAt_iff_source.2 (ContMDiffAt.contMDiffWithinAt ?_)
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => fderiv ℝ h (0, z) (1, 0) + ξ y₀) ?_ hT'
    exact ((((h0.fderiv_right (m := ∞) le_rfl).comp z₀
      (contDiffAt_const.prodMk contDiffAt_id)).clm_apply contDiffAt_const).add
        contDiffAt_const).contMDiffAt
  refine ⟨hξs, fun (w : EuclideanSpace ℝ (Fin 2)) => ?_⟩
  have l1 : @id E (mfderiv (𝓡 2) 𝓘(ℝ, E) ξ y₀ w) =
      fderiv ℝ (fderiv ℝ h) (0, z₀) (0, w) (1, 0) := by
    rw [(hξs.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    have hd : HasFDerivAt (fun z => fderiv ℝ h (0, z) (1, 0) + ξ y₀)
        (((ContinuousLinearMap.apply ℝ E (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))).comp
          (fderiv ℝ (fderiv ℝ h) (0, z₀))).comp
          ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _))) z₀ :=
      (((ContinuousLinearMap.apply ℝ E _).hasFDerivAt.comp _ hd2).comp z₀
        ((hasFDerivAt_const (0 : ℝ) z₀).prodMk (hasFDerivAt_id z₀))).add_const _
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L w)
      (hd.congr_of_eventuallyEq hT').fderiv
  have l2 : HasDerivAt (fun t : ℝ => fderiv ℝ h (t, z₀) (0, w))
      (fderiv ℝ (fderiv ℝ h) (0, z₀) (1, 0) (0, w)) 0 := by
    have h1 := ((ContinuousLinearMap.apply ℝ E ((0 : ℝ), w)).hasFDerivAt.comp _ hd2).comp_hasDerivAt
      (f := fun t : ℝ => (t, z₀)) (0 : ℝ)
      (HasDerivAt.prodMk (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) z₀))
    exact h1
  have l3 : HasDerivAt (fun t : ℝ => fderiv ℝ h (t, z₀) (0, w))
      (-@id E (a.1 (S (0, y₀)) (mfderiv (𝓡 2) P.IQ (fun y => S (0, y)) y₀ w))) 0 := by
    simp only [hY]
    have h := ha (S (0, y₀)) (mfderiv (𝓡 2) P.IQ (fun y => S (0, y)) y₀ w)
    simp only [smul_eq_mul, mul_one, zero_add] at h
    exact h.neg
  rw [l1, hsym.eq (0, w) (1, 0)]
  exact l2.unique l3

omit [IsTopologicalGroup G] [FiniteDimensional ℝ E] in
/-- The velocity of the transports of a family of connections, moved to the unit, is the period
of the variation. -/
theorem mfderiv_flatTransport (hq : ∀ x, P.bundle.proj (q x) = x) {γ : V → P.Connection}
    {τ : V → PathTransport P.surface.carrier G} (hτ : ∀ v, P.IsFlatTransport (γ v) q (τ v))
    (hfam : ∀ x, ∃ U, x ∈ U ∧ ∃ s : V × P.surface.carrier → P.bundle.E,
      ContMDiffOn (𝓘(ℝ, V).prod (𝓡 2)) P.IQ ∞ s (univ ×ˢ U) ∧
        ∀ v, P.IsHorizontalSection (γ v) U fun y => s (v, y))
    {v u : V} {a : P.Variation} (ha : P.HasVariation γ v u a)
    {z : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E} (hz : P.IsPeriods (γ v) a q (τ v) z)
    {b c : P.surface.carrier} (p : Path b c) :
    @id E (mfderiv 𝓘(ℝ, V) I (fun w => (τ w).toFun p * ((τ v).toFun p)⁻¹) v u) = z p := by
  let r : ℝ → V := fun t => v + t • u
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hr0 : r 0 = v := by simp [r]
  have hsm : ∀ {b' c' : P.surface.carrier} (δ : Path b' c'), MDifferentiableAt 𝓘(ℝ, V) I
      (fun w => (τ w).toFun δ * ((τ v).toFun δ)⁻¹) v := fun δ =>
    (((contMDiff_flatTransport hq hτ hfam δ).mul contMDiff_const) v).mdifferentiableAt (by simp)
  let F : ∀ {b' c' : P.surface.carrier}, Path b' c' → ℝ → G :=
    fun δ t => (τ (r t)).toFun δ * ((τ v).toFun δ)⁻¹
  have hF0 : ∀ {b' c' : P.surface.carrier} (δ : Path b' c'), F δ 0 = 1 := fun δ => by
    simp [F, hr0]
  have hFd : ∀ {b' c' : P.surface.carrier} (δ : Path b' c'),
      MDifferentiableAt 𝓘(ℝ, ℝ) I (F δ) 0 := fun δ =>
    MDifferentiableAt.comp (g := fun w => (τ w).toFun δ * ((τ v).toFun δ)⁻¹) (0 : ℝ)
      (by rw [hr0]; exact hsm δ) (hr.contMDiff.mdifferentiableAt (by simp))
  let W : ∀ ⦃x y : P.surface.carrier⦄, Path x y → E := fun _ _ δ =>
    @id E (mfderiv 𝓘(ℝ, ℝ) I (F δ) 0 (1 : ℝ))
  have hW : @id E (mfderiv 𝓘(ℝ, V) I (fun w => (τ w).toFun p * ((τ v).toFun p)⁻¹) v u) = W p := by
    have hru : HasFDerivAt r (ContinuousLinearMap.toSpanSingleton ℝ u) 0 := by
      have h : HasDerivAt r u 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
        rw [one_smul] at h1
        exact h1
      exact h.hasFDerivAt
    have e := mfderiv_comp_apply_of_eq (g := fun w => (τ w).toFun p * ((τ v).toFun p)⁻¹)
      (f := r) (0 : ℝ) (hsm p) (hr.contMDiff.mdifferentiableAt (by simp)) hr0 (1 : ℝ)
    rw [hru.hasMFDerivAt.mfderiv] at e
    refine Eq.trans ?_ e.symm
    exact congrArg (mfderiv 𝓘(ℝ, V) I (fun w => (τ w).toFun p * ((τ v).toFun p)⁻¹) v)
      (one_smul ℝ u).symm
  rw [hW]
  refine (hz.eq_of_forall_nhds (w := W) (fun x y δ δ' h => ?_) (fun x y w δ δ' => ?_)
    (fun x => ?_) p).symm
  · exact congrArg (fun f => @id E (mfderiv 𝓘(ℝ, ℝ) I f 0 (1 : ℝ)))
      (funext fun t => by simp only [F, (τ (r t)).map_homotopic h, (τ v).map_homotopic h])
  · have e : F (δ.trans δ') =
        fun t => F δ t * ((τ v).toFun δ * F δ' t * ((τ v).toFun δ)⁻¹) := funext fun t => by
      simp only [F, PathTransport.map_trans]
      group
    show @id E (mfderiv 𝓘(ℝ, ℝ) I (F (δ.trans δ')) 0 (1 : ℝ)) = _
    rw [e]
    refine (mfderiv_mul_of_eq_one (hFd δ) ((LieGroup.mdifferentiableAt_mul_mul _ _ _).comp 0
      (hFd δ')) (hF0 δ) (by simp [hF0 δ']) _).trans ?_
    exact congrArg (_ + ·) (mfderiv_conj_of_eq_one (hFd δ') (hF0 δ') _ _)
  · obtain ⟨U, hxU, s, hs, hh⟩ := hfam x
    let S : ℝ × P.surface.carrier → P.bundle.E := fun z => s (r z.1, z.2)
    have hSs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) P.IQ ∞ S (univ ×ˢ U) :=
      hs.comp ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
        fun z hz => ⟨mem_univ _, hz.2⟩
    have hh0 : P.IsHorizontalSection (γ v) U fun y => S (0, y) := by
      have h := hh (r 0)
      rwa [show γ (r 0) = γ v by rw [hr0]] at h
    obtain ⟨κ, hκs, hκ⟩ := hh0.exists_coordinate
    have hvar : P.HasVariation (fun t => γ (r t)) 0 1 a := fun p' w' => by
      simpa [r, smul_eq_mul] using ha p' w'
    have hprim : P.IsPrimitiveAlong a U (fun y => S (0, y))
        fun y => -@id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => κ (S (t, y))) 0 (1 : ℝ)) :=
      velocity_coordinate (γ := fun t => γ (r t)) hvar hSs (fun t => hh (r t)) hκs hκ
    obtain ⟨g, hg⟩ := exists_coord hq hh0.2.2.1
    refine ⟨U, hh0.1.mem_nhds hxU, fun b' c' δ hδ => ?_⟩
    have hb : b' ∈ U := by simpa using hδ 0
    have hc : c' ∈ U := by simpa using hδ 1
    rw [hz.eq_sub hh0 hprim g hg δ hδ]
    have hκt : ∀ t, ∀ y ∈ U, op (g y * κ (S (t, y))) • q y = S (t, y) := fun t y hy => by
      have hπ : P.bundle.proj (S (t, y)) = y := (hh (r t)).2.2.1 y hy
      have h := hκ (S (t, y)) (hπ.symm ▸ hy)
      rw [hπ] at h
      rw [op_mul, mul_smul, hg y hy, h]
    have e : F δ = fun t => g b' * (κ (S (t, b')) * (κ (S (t, c')))⁻¹) * (g b')⁻¹ :=
      funext fun t => by
        simp only [F]
        rw [hτ (r t) (hh (r t)) (fun y => g y * κ (S (t, y))) (hκt t) δ hδ,
          hτ v hh0 g hg δ hδ]
        group
    have hK : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun t => κ (S (t, y))) 0 := fun y hy =>
      (hκs.contMDiffAt ((hh0.1.preimage P.isSmooth.contMDiff_proj.continuous).mem_nhds
        (show P.bundle.proj (S (0, y)) ∈ U by rw [hh0.2.2.1 y hy]; exact hy))).comp (0 : ℝ)
        ((hSs.contMDiffAt ((isOpen_univ.prod hh0.1).mem_nhds ⟨mem_univ (0 : ℝ), hy⟩)).comp (0 : ℝ)
          (contMDiffAt_id.prodMk contMDiffAt_const))
    have hone : ∀ y ∈ U, κ (S (0, y)) = 1 := fun y hy => by
      have hπ : P.bundle.proj (S (0, y)) = y := hh0.2.2.1 y hy
      have h := hκ (S (0, y)) (hπ.symm ▸ hy)
      rw [hπ] at h
      exact P.bundle.smul_left_injective (S (0, y))
        (show op (κ (S (0, y))) • S (0, y) = op (1 : G) • S (0, y) by rw [h, op_one, one_smul])
    show _ = @id E (mfderiv 𝓘(ℝ, ℝ) I (F δ) 0 (1 : ℝ))
    rw [e]
    refine Eq.symm ((mfderiv_conj_of_eq_one
      (((hK b' hb).mul (hK c' hc).inv).mdifferentiableAt (by simp))
      (by simp only [Pi.mul_apply]; rw [hone b' hb, hone c' hc, inv_one, mul_one]) (g b')
      (1 : ℝ)).trans ?_)
    refine congrArg (adE I (g b')) ?_
    have hi := ((hK c' hc).inv).mdifferentiableAt (n := ∞) (by simp)
    have h2 : (0 : E) = @id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => κ (S (t, c'))) 0 (1 : ℝ)) +
        @id E (mfderiv 𝓘(ℝ, ℝ) I (fun t => (κ (S (t, c')))⁻¹) 0 (1 : ℝ)) := by
      refine Eq.trans ?_ (mfderiv_mul_of_eq_one ((hK c' hc).mdifferentiableAt (by simp)) hi
        (hone c' hc) (by rw [hone c' hc, inv_one]) (1 : ℝ))
      rw [show (fun t : ℝ => κ (S (t, c')) * (κ (S (t, c')))⁻¹) = fun _ => (1 : G) from
        funext fun t => mul_inv_cancel _, mfderiv_const]
      rfl
    refine (mfderiv_mul_of_eq_one ((hK b' hb).mdifferentiableAt (by simp)) hi (hone b' hb)
      (by rw [hone c' hc, inv_one]) (1 : ℝ)).trans ?_
    rw [eq_neg_of_add_eq_zero_right h2.symm]
    abel

end ChernSimons.SurfaceBundle
