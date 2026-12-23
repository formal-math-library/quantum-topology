/-
The path of a fixed long neck changed so that it looks like the split path of a longer one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.InnerChart
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.ZoneFamily
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase

/-!
# Fixed models of longer necks

On the model of a fixed neck let a path be the complex structure where a point is in the annulus of
a cut-off.  Near the cross of the torus, and with the others near finitely many tuples, it is
changed on this annulus to the conjugate of the complex structure by the untwist of a longer neck.
When the size of the longer neck tends to zero the changed paths tend to the given one, and they are
nearly symmetric.

## Main definitions

* `FurtherTheory.FloerNaturality.untwistCore`: where the path is changed.
* `FurtherTheory.FloerNaturality.IsUntwistedPath`: the changed path.

## Main results

* `FurtherTheory.FloerNaturality.closure_crossNbhd_subset`: wider neighbourhoods of the cross.
* `FurtherTheory.FloerNaturality.exists_untwistedPaths`: the paths.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

/-- The closure of a neighbourhood of the cross lies in every wider one. -/
theorem closure_crossNbhd_subset {η η' : ℝ} (h : η < η') :
    closure (crossNbhd η) ⊆ crossNbhd η' := by
  set K : Set ℂ := Icc (-η) η ×ℂ Icc (-π) π ∪ Icc (-π) π ×ℂ Icc (-η) η with hK
  have hKc : IsCompact (AngleTorus.proj '' K) := ((isCompact_Icc.reProdIm isCompact_Icc).union
    (isCompact_Icc.reProdIm isCompact_Icc)).image AngleTorus.continuous_proj
  refine (closure_minimal ?_ hKc.isClosed).trans ?_
  · rintro _ ⟨z, hz, rfl⟩
    have harg : ∀ x : ℝ, Circle.exp (Complex.arg (Circle.exp x)) = Circle.exp x ∧
        Complex.arg (Circle.exp x) ∈ Icc (-π) π := fun x =>
      ⟨Circle.exp_arg _, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    rcases hz with hz | hz
    · refine ⟨⟨z.re, Complex.arg (Circle.exp z.im)⟩, Or.inl ⟨abs_le.1 hz.le, (harg _).2⟩, ?_⟩
      exact congrArg (AngleTorus.mk (Circle.exp z.re)) (harg z.im).1
    · refine ⟨⟨Complex.arg (Circle.exp z.re), z.im⟩, Or.inr ⟨(harg _).2, abs_le.1 hz.le⟩, ?_⟩
      exact congrArg (fun a => AngleTorus.mk a (Circle.exp z.im)) (harg z.re).1
  · exact image_mono fun z hz => hz.imp (fun hz => (abs_le.2 hz.1).trans_lt h)
      fun hz => (abs_le.2 hz.2).trans_lt h

variable {X : Type*} [TopologicalSpace X] {m : ℕ}

/-- The pairs near the annulus of the cut-off form an open set. -/
theorem isOpen_bandPairs (r : ℝ) : IsOpen (bandPairs r) :=
  (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_crossNbhd 1).preimage continuous_snd))

/-- Where the path of the fixed neck is changed: the others in `K₃`, the point of the neck in the
annulus of the cut-off, and that of the torus near the cross. -/
def untwistCore (r : ℝ) (K₃ : Set (SymmetricProductSpace X m)) :
    Set (SymmetricProductSpace X m × (ℂ × AngleTorus)) :=
  K₃ ×ˢ ({ζ : ℂ | 3 * r / 4 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 9 * r / 4} ×ˢ closure (crossNbhd (31 / 32)))

/-- It is compact. -/
theorem isCompact_untwistCore {r : ℝ} {K₃ : Set (SymmetricProductSpace X m)} (hK : IsCompact K₃) :
    IsCompact (untwistCore r K₃) := by
  refine hK.prod (IsCompact.prod ?_ isClosed_closure.isCompact)
  exact (isCompact_closedBall (0 : ℂ) (9 * r / 4)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2

variable [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X] {c c₀ : BoundaryCoordinates X 1}
  {l₁ r B : ℝ} {K₃ : Set (SymmetricProductSpace X m)}

/-- It lies in the domain of the chart of the zone. -/
theorem untwistCore_subset (hc : IsShrunkCoordinate c c₀ l₁) (hlr : 8 * l₁ ≤ r) (hr : 3 * r ≤ 1)
    (hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀) :
    untwistCore r K₃ ⊆ (neckZoneChart c c₀ r).source := by
  rintro ⟨x, ζ, e⟩ ⟨hx, ⟨hζ₁, hζ₂⟩, he⟩
  have hr0 : 0 < r := by linarith [hc.pos]
  exact (mem_neckZoneChart_source_iff hc hlr hr).2 ⟨hfar x hx, ⟨by linarith, by linarith⟩, fun he' =>
    notMem_punctureDisc_of_mem_crossNbhd one_le_two
      (closure_crossNbhd_subset (by norm_num : (31 / 32 : ℝ) < 1) he)
      (image_mono (closedBall_subset_closedBall (by norm_num)) he')⟩

/-- A path `F` of the fixed neck that looks like the split path of a longer neck with untwist `N`:
it is the given path off the core, and near the cross, with the others those of `O`, it is on the
annulus the conjugate of `i` by the untwist. -/
structure IsUntwistedPath (c c₀ : BoundaryCoordinates X 1) (r : ℝ)
    (K₃ : Set (SymmetricProductSpace X m)) (O : Set (SymmetricProductSpace X (m + 1)))
    (N : ℂ × AngleTorus → (ℂ × ℂ →L[ℝ] ℂ × ℂ))
    (J F : ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y) :
    Prop where
  /-- Off the core it is the given path. -/
  eq_path : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∉ neckZoneChart c c₀ r '' untwistCore r K₃,
    ∀ v : Fin (m + 1 + 1) → ℂ, F s y v = J s y v
  /-- On the annulus it is the conjugate of `i` by the untwist. -/
  eq_zone : ∀ q ∈ (neckZoneChart (m := m) c c₀ r).source, q.1 ∈ othersTuples c₀ O →
    q.2.2 ∈ crossNbhd (15 / 16) → ∀ (s : ℝ) (v : (Fin m → ℂ) × (ℂ × ℂ)),
      F s (neckZoneChart c c₀ r q) (neckZoneDeriv c c₀ r q v) = neckZoneDeriv c c₀ r q
        (zoneField (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => N q.2) q v)

/-- **The paths of the fixed neck that look like those of longer necks.**  They tend to the given
path when the size `l` of the longer neck tends to zero, and are nearly symmetric off the core. -/
theorem exists_untwistedPaths (hc : IsShrunkCoordinate c c₀ l₁) (hlr : 8 * l₁ ≤ r) (hr : 3 * r ≤ 1)
    {β : ℂ → ℝ} (hβ : IsNeckCutoff β B r) {χ₃ : SymmetricProductSpace X m → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ₃) (hχI : ∀ x, χ₃ x ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ x ∉ K₃, χ₃ x = 0) (hK : IsCompact K₃) (hnd : ∀ x ∈ K₃, (points x).Nodup)
    (hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀)
    {O : Set (SymmetricProductSpace X (m + 1))} (hχO : ∀ x ∈ othersTuples c₀ O, χ₃ x = 1)
    {V : Set (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))}
    (hV : MapsTo (neckZoneChart (m := m) c c₀ r) (neckZoneChart (m := m) c c₀ r).source V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : ModelSurface c) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J : EndomorphismPath 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    ∃ F : ℝ → EndomorphismPath 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
        (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)), Tendsto F (𝓝 0) (𝓝 J) ∧
      ∀ᶠ l in 𝓝 (0 : ℝ), IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (V \ neckZoneChart c c₀ r '' untwistCore r K₃) g (F l) ∧
        ∃ N, IsUntwist (l / 4) r β N ∧ IsUntwistedPath c c₀ r K₃ O N J (F l) := by
  obtain ⟨l₀, hl₀, N, hN, hN0, hNu⟩ := exists_untwist hβ
  obtain ⟨κ, hκ, hκI, hκ0, hκ1⟩ := exists_cutoff (S' := AngleTorus)
    (A := closure (crossNbhd (15 / 16))) (K := closure (crossNbhd (31 / 32))) isClosed_closure
    ((closure_crossNbhd_subset (by norm_num)).trans
      (interior_maximal subset_closure (isOpen_crossNbhd _)))
  have hD : ∀ l ∈ Ioo (-(4 * l₀)) (4 * l₀), l / 4 ∈ Ioo (-l₀) l₀ := fun l hl =>
    ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hκ' : ∀ e ∉ crossNbhd 1, κ e = 0 := fun e he =>
    hκ0 e fun h => he (closure_crossNbhd_subset (by norm_num) h)
  set Z := neckZoneChart (m := m) c c₀ r with hZ
  have hband : ∀ q ∈ Z.source, q.2.2 ∈ crossNbhd 1 → q.2 ∈ bandPairs r := fun q hq he =>
    ⟨((mem_neckZoneChart_source_iff hc hlr hr).1 hq).2.1.1,
      ((mem_neckZoneChart_source_iff hc hlr hr).1 hq).2.1.2, he⟩
  let G : ℝ → SymmetricProductSpace X m × (ℂ × AngleTorus) → (ℂ × ℂ →L[ℝ] ℂ × ℂ) := fun l q =>
    (χ₃ q.1 * κ q.2.2) • N (l / 4) q.2
  have hsmul : ∀ l q, χ₃ q.1 * κ q.2.2 = 0 → G l q = 0 := fun l q h =>
    ContinuousLinearMap.ext fun v => (congrArg (· • N (l / 4) q.2 v) h).trans (zero_smul ℝ _)
  have hzero : ∀ l q, q.2.2 ∉ crossNbhd 1 → G l q = 0 := fun l q he =>
    hsmul l q (by rw [hκ' _ he, mul_zero])
  have hG0 : ∀ q ∈ Z.source, G 0 q = 0 := fun q hq => by
    by_cases he : q.2.2 ∈ crossNbhd 1
    · refine ContinuousLinearMap.ext fun v => ?_
      show (χ₃ q.1 * κ q.2.2) • N (0 / 4) q.2 v = 0
      rw [zero_div, hN0 _ (hband q hq he)]
      exact smul_zero _
    · exact hzero 0 q he
  have hb : ∀ l ∈ Ioo (-(4 * l₀)) (4 * l₀), ∀ q ∈ Z.source, ‖G l q‖ ≤ 1 / 2 := fun l hl q hq => by
    by_cases he : q.2.2 ∈ crossNbhd 1
    · refine le_trans ?_ ((hNu _ (hD l hl)).norm_le _ (hband q hq he))
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hχI _).1 (hκI _).1)]
      exact mul_le_of_le_one_left (norm_nonneg (N (l / 4) q.2))
        (mul_le_one₀ (hχI _).2 (hκI _).1 (hκI _).2)
    · rw [hzero l q he, norm_zero]
      norm_num
  have hcomm : ∀ l ∈ Ioo (-(4 * l₀)) (4 * l₀), ∀ q ∈ Z.source, q ∉ untwistCore r K₃ →
      Scaling.mulI (ℂ × ℂ) * G l q = G l q * Scaling.mulI (ℂ × ℂ) := fun l hl q hq hqK => by
    by_cases h0 : χ₃ q.1 * κ q.2.2 = 0
    · rw [hsmul l q h0, mul_zero, zero_mul]
    · rw [← ne_eq, mul_ne_zero_iff] at h0
      have he : q.2.2 ∈ closure (crossNbhd (31 / 32)) := not_not.1 fun h => h0.2 (hκ0 _ h)
      have hx : q.1 ∈ K₃ := not_not.1 fun h => h0.1 (hχ0 _ h)
      have hq' : ‖q.2.1‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖q.2.1‖ := by
        by_contra hcon
        push Not at hcon
        exact hqK ⟨hx, hcon, he⟩
      have := (hNu _ (hD l hl)).comm q.2 (hband q hq (closure_crossNbhd_subset (by norm_num) he)) hq'
      refine ContinuousLinearMap.ext fun v => ?_
      show Complex.I • ((χ₃ q.1 * κ q.2.2) • N (l / 4) q.2 v) =
        (χ₃ q.1 * κ q.2.2) • N (l / 4) q.2 (Complex.I • v)
      rw [smul_comm]
      exact congrArg _ (ContinuousLinearMap.ext_iff.1 this v)
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod (zoneModel m)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
      (fun p : ℝ × (SymmetricProductSpace X m × (ℂ × AngleTorus)) => G p.1 p.2)
      (Ioo (-(4 * l₀)) (4 * l₀) ×ˢ Z.source) := by
    rintro ⟨l, q⟩ ⟨hl, hq⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases he : q.2.2 ∈ crossNbhd 1
    · have h₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod (zoneModel m)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × (SymmetricProductSpace X m × (ℂ × AngleTorus)) => χ₃ p.2.1) (l, q) :=
        hχ.contMDiffAt.comp (l, q) (contMDiffAt_fst.comp (l, q) contMDiffAt_snd)
      have h₂ : ContMDiffAt (𝓘(ℝ, ℝ).prod (zoneModel m)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × (SymmetricProductSpace X m × (ℂ × AngleTorus)) => κ p.2.2.2) (l, q) :=
        hκ.contMDiffAt.comp (l, q)
          (contMDiffAt_snd.comp (l, q) (contMDiffAt_snd.comp (l, q) contMDiffAt_snd))
      have h₃ : ContMDiffAt (𝓘(ℝ, ℝ).prod (zoneModel m))
          (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))) ∞
          (fun p : ℝ × (SymmetricProductSpace X m × (ℂ × AngleTorus)) => (p.1 / 4, p.2.2))
          (l, q) :=
        (ContMDiffAt.comp (l, q) (g := fun x : ℝ => x / 4)
          (contDiff_id.div_const 4).contMDiff.contMDiffAt contMDiffAt_fst).prodMk
          (contMDiffAt_snd.comp (l, q) contMDiffAt_snd)
      have h₄ := (hN.contMDiffAt (x := (l / 4, q.2)) ((isOpen_Ioo.prod
        (isOpen_bandPairs r)).mem_nhds ⟨hD l hl, hband q hq he⟩)).comp (l, q) h₃
      exact (h₁.mul h₂).smul h₄
    · refine (contMDiffAt_const (c := (0 : ℂ × ℂ →L[ℝ] ℂ × ℂ))).congr_of_eventuallyEq ?_
      have hcl : IsOpen {p : ℝ × (SymmetricProductSpace X m × (ℂ × AngleTorus)) |
          p.2.2.2 ∉ closure (crossNbhd (31 / 32))} := isClosed_closure.isOpen_compl.preimage
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
      filter_upwards [hcl.mem_nhds fun h => he (closure_crossNbhd_subset (by norm_num) h)] with p hp
      exact hsmul p.1 p.2 (by rw [hκ0 _ hp, mul_zero])
  refine ⟨fun l => zonePath (oldPiece c) (puncturedPiece c).open_target
    (disjoint_oldPiece_puncturedPiece c) (neckAnnulus c₀ r) isOpen_interior
    (disjoint_farSide_neckAnnulus c₀ r) (puncturedPiece c) J (G l), ?_, ?_⟩
  · exact tendsto_zonePath _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_neckAnnulus c₀ r).2
      (contMDiffOn_puncturedPiece c).1 (contMDiffOn_puncturedPiece c).2 hJ hV
      (isCompact_untwistCore hK) (untwistCore_subset hc hlr hr hfar) isOpen_Ioo
      ⟨by linarith, by linarith⟩ hsm hG0 hb hcomm
  filter_upwards [eventually_isNearlySymmetricPathFor_zonePath _ _ _ _ _ _ _
    (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
    (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_neckAnnulus c₀ r).2
    (contMDiffOn_puncturedPiece c).1 (contMDiffOn_puncturedPiece c).2 hJ hV
    (isCompact_untwistCore hK) (untwistCore_subset hc hlr hr hfar) isOpen_Ioo
    (show (0 : ℝ) ∈ Ioo (-(4 * l₀)) (4 * l₀) from ⟨by linarith, by linarith⟩) hsm hG0 hb hcomm
    (fun q hq => hnd _ hq.1) hg,
    Ioo_mem_nhds (show -(4 * l₀) < 0 by linarith) (show 0 < 4 * l₀ by linarith)] with l hl hlD
  refine ⟨hl, N (l / 4), hNu _ (hD l hlD), fun s hs y hy v => zonePath_eq _ _ _ _ _ _ _
      (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
      (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_neckAnnulus c₀ r).2
      (contMDiffOn_puncturedPiece c).1 (contMDiffOn_puncturedPiece c).2 hJ hV (hb l hlD)
      (hcomm l hlD) hs hy v, fun q hq hqO he s v => ?_⟩
  have hGq : G l q = N (l / 4) q.2 := by
    refine ContinuousLinearMap.ext fun v => ?_
    show (χ₃ q.1 * κ q.2.2) • N (l / 4) q.2 v = _
    rw [hχO _ hqO, hκ1.self_of_nhdsSet _ (subset_closure he), one_mul, one_smul]
  refine (zonePath_apply _ _ _ _ _ _ _ (contMDiffOn_oldPiece c).1 (contMDiffOn_oldPiece c).2
    (contMDiffOn_neckAnnulus c₀ r).1 (contMDiffOn_neckAnnulus c₀ r).2
    (contMDiffOn_puncturedPiece c).1 (contMDiffOn_puncturedPiece c).2 s hq v.1 v.2).trans ?_
  rw [hGq]
  rfl

end FurtherTheory.FloerNaturality

end
