/-
Isotopies of the solid torus extend over any space that contains it.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.SolidTorusPattern
import Canon.Lemmas.Topology.HomeomorphSpread

/-!
# Spreading an isotopy of the solid torus

An ambient isotopy of the solid torus `S¹ × D²` need not fix the boundary torus, so it does not
extend by the identity to a space in which the solid torus is embedded.  It can however be spread
over a collar: on the torus of radius `1 + s` one uses the map of the boundary torus at the
time `1 - s`, and beyond radius `2` the identity.

## Main results

* `Knot.Pattern.exists_homeomorph_spread`: an isotopy of the solid torus gives a homeomorphism of
  `S¹ × ℂ` that is its final map on the solid torus and the identity beyond radius `2`.
* `Knot.Pattern.coarseEquivalent_image_of_ambientIsotopic_core`: if a knot of the solid torus is
  ambient isotopic to the core, then every embedding of the solid torus in a `3`-manifold carries
  it to a set that a homeomorphism of the manifold maps onto the image of the core.
* `Knot.Pattern.exists_isTube_of_exists_isTube_image`: a subset of the open solid torus is tame in the solid
  torus as soon as its image under an embedding of the solid torus in a `3`-manifold is tame.
-/

open Set Metric Topology Module

namespace Knot.Pattern

/-! ### Isotopies of the solid torus, spread over the open solid torus of infinite radius -/

/-- A homeomorphism of the solid torus `S¹ × D²` maps the boundary torus into itself. -/
theorem norm_snd_homeomorph_eq_one
    (k : (Circle × closedBall (0 : ℂ) 1) ≃ₜ (Circle × closedBall (0 : ℂ) 1))
    {p : Circle × closedBall (0 : ℂ) 1} (hp : ‖(p.2 : ℂ)‖ = 1) : ‖((k p).2 : ℂ)‖ = 1 := by
  have hle : ‖((k p).2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 (k p).2.2
  by_contra hne
  have hlt : ‖((k p).2 : ℂ)‖ < 1 := lt_of_le_of_ne hle hne
  have h := image_openSolidTorus_subset k.symm.continuous k.symm.injective ⟨k p, hlt, rfl⟩
  rw [Homeomorph.symm_apply_apply] at h
  have h' : ‖(p.2 : ℂ)‖ < 1 := h
  rw [hp] at h'
  exact lt_irrefl _ h'

/-- The inverses of a continuous family of homeomorphisms of the solid torus form a continuous
family. -/
theorem continuous_symm_apply
    {f : unitInterval → (Circle × closedBall (0 : ℂ) 1) ≃ₜ (Circle × closedBall (0 : ℂ) 1)}
    (hc : Continuous fun p : unitInterval × (Circle × closedBall (0 : ℂ) 1) => f p.1 p.2) :
    Continuous fun p : unitInterval × (Circle × closedBall (0 : ℂ) 1) => (f p.1).symm p.2 := by
  let F : unitInterval × (Circle × closedBall (0 : ℂ) 1) ≃
      unitInterval × (Circle × closedBall (0 : ℂ) 1) :=
    { toFun := fun p => (p.1, f p.1 p.2)
      invFun := fun p => (p.1, (f p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hF : Continuous F := continuous_fst.prodMk hc
  exact continuous_snd.comp (hF.homeoOfEquivCompactToT2).symm.continuous

/-- The radial retraction of the plane onto the closed unit disc. -/
noncomputable def discRetract (v : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖v‖)⁻¹ • v, by
    have hpos : 0 < max 1 ‖v‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _⟩

/-- The radial retraction of the plane onto the closed unit disc is continuous. -/
theorem continuous_discRetract : Continuous discRetract := by
  have hpos : ∀ v : ℂ, 0 < max 1 ‖v‖ := fun v => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun v => (hpos v).ne').smul continuous_id) _

/-- The time at radius `r`: it is `1` up to radius `1`, decreases to `0` at radius `2`, and is `0`
beyond. -/
noncomputable def spreadTime (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (2 - r)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The time at radius `r` depends continuously on `r`. -/
theorem continuous_spreadTime : Continuous spreadTime :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min (continuous_const.sub
    continuous_id))) _

/-- A family `g t` of self-maps of the solid torus `S¹ × D²`, spread over `S¹ × ℂ`: inside the
solid torus it is `g 1`; on the torus of radius `r` between `1` and `2` it is the map `g (2 - r)`
of the boundary torus, scaled to radius `r`; beyond radius `2` it is `g 0`, scaled. -/
noncomputable def spread (g : unitInterval → Circle × closedBall (0 : ℂ) 1 →
    Circle × closedBall (0 : ℂ) 1) (q : Circle × ℂ) : Circle × ℂ :=
  ((g (spreadTime ‖q.2‖) (q.1, discRetract q.2)).1,
    (max 1 ‖q.2‖) • ((g (spreadTime ‖q.2‖) (q.1, discRetract q.2)).2 : ℂ))

/-- The spread of a continuous family is continuous. -/
theorem continuous_spread {g : unitInterval → Circle × closedBall (0 : ℂ) 1 →
    Circle × closedBall (0 : ℂ) 1}
    (hg : Continuous fun p : unitInterval × (Circle × closedBall (0 : ℂ) 1) => g p.1 p.2) :
    Continuous (spread g) := by
  have h1 : Continuous fun q : Circle × ℂ =>
      g (spreadTime ‖q.2‖) (q.1, discRetract q.2) :=
    hg.comp ((continuous_spreadTime.comp (continuous_norm.comp continuous_snd)).prodMk
      (continuous_fst.prodMk (continuous_discRetract.comp continuous_snd)))
  exact (continuous_fst.comp h1).prodMk
    ((continuous_const.max (continuous_norm.comp continuous_snd)).smul
      (continuous_subtype_val.comp (continuous_snd.comp h1)))

/-- Inside the solid torus the spread of a family `g` is the map `g 1`. -/
theorem spread_of_norm_le (g : unitInterval → Circle × closedBall (0 : ℂ) 1 →
    Circle × closedBall (0 : ℂ) 1) (p : Circle × closedBall (0 : ℂ) 1) :
    spread g (p.1, (p.2 : ℂ)) = ((g 1 p).1, ((g 1 p).2 : ℂ)) := by
  have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
  have h1 : spreadTime ‖(p.2 : ℂ)‖ = 1 := by
    apply Subtype.ext
    show max 0 (min 1 (2 - ‖(p.2 : ℂ)‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have h2 : discRetract (p.2 : ℂ) = p.2 := by
    apply Subtype.ext
    show (max 1 ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ) = p.2
    rw [max_eq_left hp, inv_one, one_smul]
  simp only [spread, h1, h2, max_eq_left hp, one_smul]

/-- Beyond radius `2` the spread of a family `g` with `g 0` the identity is the identity. -/
theorem spread_of_two_le {g : unitInterval → Circle × closedBall (0 : ℂ) 1 →
    Circle × closedBall (0 : ℂ) 1} (hg : ∀ p, g 0 p = p) {q : Circle × ℂ} (hq : 2 ≤ ‖q.2‖) :
    spread g q = q := by
  have h1 : spreadTime ‖q.2‖ = 0 := by
    apply Subtype.ext
    show max 0 (min 1 (2 - ‖q.2‖)) = 0
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hm : max 1 ‖q.2‖ = ‖q.2‖ := max_eq_right (by linarith)
  have hne : ‖q.2‖ ≠ 0 := by linarith
  refine Prod.ext ?_ ?_
  · simp only [spread, h1, hg]
  · simp only [spread, h1, hg, hm]
    show ‖q.2‖ • ((max 1 ‖q.2‖)⁻¹ • q.2) = q.2
    rw [hm, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- If `g' t` is a left inverse of `g t` for every `t`, and the maps `g t` send the boundary
torus into itself, then the spread of `g'` is a left inverse of the spread of `g`. -/
theorem spread_spread {g g' : unitInterval → Circle × closedBall (0 : ℂ) 1 →
    Circle × closedBall (0 : ℂ) 1} (hinv : ∀ t p, g' t (g t p) = p)
    (hbd : ∀ t (p : Circle × closedBall (0 : ℂ) 1), ‖(p.2 : ℂ)‖ = 1 → ‖((g t p).2 : ℂ)‖ = 1)
    (q : Circle × ℂ) : spread g' (spread g q) = q := by
  rcases le_total ‖q.2‖ 1 with hr | hr
  · -- inside the solid torus
    have hq : q = ((q.1, (⟨q.2, mem_closedBall_zero_iff.2 hr⟩ : closedBall (0 : ℂ) 1)).1,
        (((q.1, (⟨q.2, mem_closedBall_zero_iff.2 hr⟩ : closedBall (0 : ℂ) 1)).2 :
          closedBall (0 : ℂ) 1) : ℂ)) := rfl
    rw [hq, spread_of_norm_le, spread_of_norm_le, hinv]
  · -- on the torus of radius `‖q.2‖ ≥ 1`
    have hm : max 1 ‖q.2‖ = ‖q.2‖ := max_eq_right hr
    have hne : ‖q.2‖ ≠ 0 := by linarith
    have hnorm : ‖((discRetract q.2 : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by
      show ‖(max 1 ‖q.2‖)⁻¹ • q.2‖ = 1
      rw [hm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
    have hy := hbd (spreadTime ‖q.2‖) (q.1, discRetract q.2) hnorm
    set y := g (spreadTime ‖q.2‖) (q.1, discRetract q.2) with hydef
    have hsq : spread g q = (y.1, ‖q.2‖ • (y.2 : ℂ)) := by
      simp only [spread, hm, ← hydef]
    have hn2 : ‖‖q.2‖ • (y.2 : ℂ)‖ = ‖q.2‖ := by
      rw [norm_smul, norm_norm, hy, mul_one]
    have hret : discRetract (‖q.2‖ • (y.2 : ℂ)) = y.2 := by
      apply Subtype.ext
      show (max 1 ‖‖q.2‖ • (y.2 : ℂ)‖)⁻¹ • (‖q.2‖ • (y.2 : ℂ)) = y.2
      rw [hn2, hm, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hg' : g' (spreadTime ‖q.2‖) (y.1, y.2) = (q.1, discRetract q.2) := by
      rw [Prod.mk.eta, hydef, hinv]
    have hsq' : spread g' (y.1, ‖q.2‖ • (y.2 : ℂ)) =
        (q.1, ‖q.2‖ • ((discRetract q.2 : closedBall (0 : ℂ) 1) : ℂ)) := by
      simp only [spread, hn2, hret, hg', hm]
    rw [hsq, hsq']
    refine Prod.ext rfl ?_
    show ‖q.2‖ • ((max 1 ‖q.2‖)⁻¹ • q.2) = q.2
    rw [hm, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- An isotopy `f` of the solid torus `S¹ × D²`, starting at the identity, gives a homeomorphism
of `S¹ × ℂ` that is `f 1` on the solid torus and the identity beyond radius `2`. -/
theorem exists_homeomorph_spread
    {f : unitInterval → (Circle × closedBall (0 : ℂ) 1) ≃ₜ (Circle × closedBall (0 : ℂ) 1)}
    (hc : Continuous fun p : unitInterval × (Circle × closedBall (0 : ℂ) 1) => f p.1 p.2)
    (h0 : f 0 = Homeomorph.refl _) :
    ∃ Ψ : (Circle × ℂ) ≃ₜ (Circle × ℂ),
      (∀ p : Circle × closedBall (0 : ℂ) 1,
        Ψ (p.1, (p.2 : ℂ)) = ((f 1 p).1, ((f 1 p).2 : ℂ))) ∧
        ∀ q : Circle × ℂ, 2 ≤ ‖q.2‖ → Ψ q = q := by
  refine ⟨{ toFun := spread fun t => f t
            invFun := spread fun t => (f t).symm
            left_inv := spread_spread (fun t p => (f t).symm_apply_apply p)
              fun t p hp => norm_snd_homeomorph_eq_one (f t) hp
            right_inv := spread_spread (fun t p => (f t).apply_symm_apply p)
              fun t p hp => norm_snd_homeomorph_eq_one (f t).symm hp
            continuous_toFun := continuous_spread hc
            continuous_invFun := continuous_spread (continuous_symm_apply hc) }, ?_, ?_⟩
  · intro p
    exact spread_of_norm_le (fun t => f t) p
  · intro q hq
    refine spread_of_two_le (g := fun t => f t) (fun p => ?_) hq
    rw [h0]
    rfl

/-- A knot of the solid torus `S¹ × D²` that is ambient isotopic to the core is carried, by any
open embedding `j` of `S¹ × ℂ` into a Hausdorff space, to a set that some homeomorphism of the
space maps onto the image of the core: the isotopy, spread over `S¹ × ℂ`, is the identity beyond
radius `2` and extends by the identity. -/
theorem coarseEquivalent_image_of_ambientIsotopic_core_of_isOpenEmbedding {X : Type*}
    [TopologicalSpace X] [T2Space X] {j : Circle × ℂ → X} (hj : IsOpenEmbedding j)
    {P : Set (Circle × closedBall (0 : ℂ) 1)}
    (h : AmbientIsotopic P {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}) :
    CoarseEquivalent (j '' ((fun p : Circle × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ))) '' P))
      (j '' {q : Circle × ℂ | q.2 = 0}) := by
  obtain ⟨f, hc, h0, h1⟩ := h
  obtain ⟨Ψ, hΨ, hΨ2⟩ := exists_homeomorph_spread hc h0
  have hC : IsCompact {q : Circle × ℂ | ‖q.2‖ ≤ 2} := by
    have : {q : Circle × ℂ | ‖q.2‖ ≤ 2} = (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 2 := by
      ext q
      simp
    rw [this]
    exact isCompact_univ.prod (isCompact_closedBall 0 2)
  obtain ⟨Φ, hΦ, -⟩ := exists_homeomorph_of_isOpenEmbedding hj Ψ hC fun q hq =>
    hΨ2 q (le_of_lt (not_le.1 hq))
  refine ⟨Φ, ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    refine ⟨((f 1 p).1, ((f 1 p).2 : ℂ)), ?_, ?_⟩
    · have : f 1 p ∈ f 1 '' P := ⟨p, hp, rfl⟩
      rw [h1] at this
      exact this
    · rw [hΦ, hΨ]
  · rintro ⟨q, hq, rfl⟩
    have hq' : q.2 = 0 := hq
    have hmem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hcore : (q.1, (⟨0, hmem⟩ : closedBall (0 : ℂ) 1)) ∈ f 1 '' P := by
      rw [h1]
      rfl
    obtain ⟨p, hp, hfp⟩ := hcore
    refine ⟨j (p.1, (p.2 : ℂ)), ⟨_, ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
    rw [hΦ, hΨ, hfp]
    exact congrArg j (Prod.ext rfl hq'.symm)

/-! ### Squeezing the plane into the open unit disc -/

/-- The radial squeeze of the complex plane into the open unit disc that fixes the disc of radius
`r`: it divides a point `w` by `1 + max 0 (‖w‖ - r)`. -/
noncomputable def openSqueeze (r : ℝ) (w : ℂ) : ℂ :=
  (1 + max 0 (‖w‖ - r))⁻¹ • w

/-- The squeeze fixes the disc of radius `r`. -/
theorem openSqueeze_of_norm_le {r : ℝ} {w : ℂ} (h : ‖w‖ ≤ r) : openSqueeze r w = w := by
  simp [openSqueeze, max_eq_left (sub_nonpos.2 h)]

/-- The norm of a squeezed point. -/
theorem norm_openSqueeze (r : ℝ) (w : ℂ) :
    ‖openSqueeze r w‖ = ‖w‖ / (1 + max 0 (‖w‖ - r)) := by
  have hpos : 0 < 1 + max 0 (‖w‖ - r) := by linarith [le_max_left 0 (‖w‖ - r)]
  rw [openSqueeze, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_eq_div]

/-- For `r < 1` the squeeze maps the plane into the open unit disc. -/
theorem norm_openSqueeze_lt_one {r : ℝ} (h1 : r < 1) (w : ℂ) : ‖openSqueeze r w‖ < 1 := by
  have hpos : 0 < 1 + max 0 (‖w‖ - r) := by linarith [le_max_left 0 (‖w‖ - r)]
  rw [norm_openSqueeze, div_lt_one hpos]
  rcases le_total ‖w‖ r with h | h
  · rw [max_eq_left (sub_nonpos.2 h)]
    linarith
  · rw [max_eq_right (sub_nonneg.2 h)]
    linarith

/-- The squeeze is continuous. -/
theorem continuous_openSqueeze (r : ℝ) : Continuous (openSqueeze r) := by
  have hd : ∀ w : ℂ, 1 + max 0 (‖w‖ - r) ≠ 0 := fun w => by
    linarith [le_max_left 0 (‖w‖ - r)]
  unfold openSqueeze
  fun_prop (disch := exact hd _)

/-- For `r < 1` the squeeze is injective. -/
theorem openSqueeze_injective {r : ℝ} (h1 : r < 1) : Function.Injective (openSqueeze r) := by
  intro w w' h
  have hpos : ∀ a : ℝ, 0 < 1 + max 0 (a - r) := fun a => by linarith [le_max_left 0 (a - r)]
  have hn : ‖w‖ / (1 + max 0 (‖w‖ - r)) = ‖w'‖ / (1 + max 0 (‖w'‖ - r)) := by
    rw [← norm_openSqueeze, ← norm_openSqueeze, h]
  have key : ∀ a b : ℝ, a ≤ b → a / (1 + max 0 (a - r)) = b / (1 + max 0 (b - r)) → a = b := by
    intro a b hab hEq
    rw [div_eq_div_iff (hpos a).ne' (hpos b).ne'] at hEq
    rcases le_total a r with ha | ha <;> rcases le_total b r with hb | hb
    · rw [max_eq_left (sub_nonpos.2 ha), max_eq_left (sub_nonpos.2 hb)] at hEq
      linarith
    · rw [max_eq_left (sub_nonpos.2 ha), max_eq_right (sub_nonneg.2 hb)] at hEq
      have h2 : 0 ≤ (r - a) * (b - r) := mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)
      have h3 : 0 ≤ (1 - r) * (b - r) := mul_nonneg (by linarith) (sub_nonneg.2 hb)
      have h4 : a = r := by nlinarith
      have h5 : (1 - r) * (b - r) = 0 := by nlinarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · linarith
    · linarith
    · rw [max_eq_right (sub_nonneg.2 ha), max_eq_right (sub_nonneg.2 hb)] at hEq
      have h5 : (1 - r) * (a - b) = 0 := by nlinarith
      rcases mul_eq_zero.1 h5 with h6 | h6
      · linarith
      · linarith
  have ht : ‖w‖ = ‖w'‖ := by
    rcases le_total ‖w‖ ‖w'‖ with hle | hle
    · exact key _ _ hle hn
    · exact (key _ _ hle hn.symm).symm
  unfold openSqueeze at h
  rw [← ht] at h
  exact smul_right_injective ℂ (inv_ne_zero (hpos ‖w‖).ne') h

/-! ### Embedded solid tori -/

/-- If a knot of the solid torus `S¹ × D²` is ambient isotopic to the core, then every embedding
of the solid torus in a Hausdorff space charted on Euclidean `3`-space carries it to a set that
some homeomorphism of the space maps onto the image of the core.  The knot lies in a smaller
solid torus; the embedding, restricted to it and continued over `S¹ × ℂ` inside the open solid
torus, is an open embedding by invariance of domain, through which the spread isotopy extends
by the identity. -/
theorem coarseEquivalent_image_of_ambientIsotopic_core {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {e : Circle × closedBall (0 : ℂ) 1 → M} (he : Continuous e) (hinj : Function.Injective e)
    {P : Set (Circle × closedBall (0 : ℂ) 1)}
    (h : AmbientIsotopic P {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}) :
    CoarseEquivalent (e '' P) (e '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0}) := by
  -- the knot lies in a smaller solid torus
  obtain ⟨r, h0, h1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ p ∈ P, ‖(p.2 : ℂ)‖ ≤ r := by
    obtain ⟨f, -, -, hf⟩ := h
    have hPeq : P = (f 1).symm '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
      rw [← hf, Homeomorph.image_symm, Homeomorph.preimage_image]
    refine exists_lt_one_forall_norm_le ?_ ?_
    · rw [hPeq]
      exact isCompact_core.image (f 1).symm.continuous
    · intro p hp
      rw [hPeq] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      refine image_openSolidTorus_subset (f 1).symm.continuous (f 1).symm.injective ⟨q, ?_, rfl⟩
      have hq' : (q.2 : ℂ) = 0 := hq
      change ‖(q.2 : ℂ)‖ < 1
      rw [hq', norm_zero]
      exact zero_lt_one
  -- the embedding, continued over `S¹ × ℂ`
  let j : Circle × ℂ → M := fun q =>
    e (q.1, ⟨openSqueeze r q.2, mem_closedBall_zero_iff.2 (norm_openSqueeze_lt_one h1 q.2).le⟩)
  have hjc : Continuous j :=
    he.comp (continuous_fst.prodMk
      (((continuous_openSqueeze r).comp continuous_snd).subtype_mk _))
  have hjinj : Function.Injective j := by
    intro q q' hqq
    have h2 := hinj hqq
    rw [Prod.mk.injEq] at h2
    exact Prod.ext h2.1 (openSqueeze_injective h1 (congrArg Subtype.val h2.2))
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex]
  have hjo : IsOpenMap j :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 1) × ℂ)
      (F := EuclideanSpace ℝ (Fin 3)) hdim continuous_id Function.injective_id
      (fun q => ⟨(chartAt (EuclideanSpace ℝ (Fin 1)) q.1).prod (OpenPartialHomeomorph.refl ℂ),
        by simp⟩)
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩) hjc hjinj
  have key := coarseEquivalent_image_of_ambientIsotopic_core_of_isOpenEmbedding
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hjc hjinj hjo) h
  have hje : ∀ p : Circle × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ ≤ r →
      j (p.1, (p.2 : ℂ)) = e p := by
    intro p hp
    change e (p.1, ⟨openSqueeze r (p.2 : ℂ), _⟩) = e p
    congr 1
    exact Prod.ext rfl (Subtype.ext (openSqueeze_of_norm_le hp))
  have e1 : j '' ((fun p : Circle × closedBall (0 : ℂ) 1 => (p.1, (p.2 : ℂ))) '' P) = e '' P := by
    rw [image_image]
    exact image_congr fun p hp => hje p (hr p hp)
  have e2 : j '' {q : Circle × ℂ | q.2 = 0} =
      e '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q.2 = 0 := hq
      have hmem : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
      refine ⟨(q.1, ⟨0, hmem⟩), rfl, ?_⟩
      rw [← hje (q.1, ⟨0, hmem⟩) (by simpa using h0.le)]
      exact congrArg j (Prod.ext rfl hq'.symm)
    · rintro ⟨p, hp, rfl⟩
      have hp' : (p.2 : ℂ) = 0 := hp
      exact ⟨(p.1, (p.2 : ℂ)), hp', hje p (by rw [hp', norm_zero]; exact h0.le)⟩
  rwa [e1, e2] at key

/-- A subset `P` of the open solid torus has a tube in the solid torus `S¹ × D²` as soon as its
image under an embedding `e` of the solid torus in a space charted on Euclidean `3`-space has
one there: a thin tube around the image lies in the image of the open solid torus, which is
open by invariance of domain, and is pulled back by `e`. -/
theorem exists_isTube_of_exists_isTube_image {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {e : Circle × closedBall (0 : ℂ) 1 → M} (he : IsEmbedding e)
    {P : Set (Circle × closedBall (0 : ℂ) 1)} (hP : ∀ p ∈ P, ‖(p.2 : ℂ)‖ < 1)
    (h : ∃ ν, IsTube (e '' P) ν) : ∃ ν, IsTube P ν := by
  obtain ⟨ν, hν, hK, -⟩ := h
  have hU : IsOpen (e '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1}) :=
    isOpen_image_openSolidTorus_of_chartedSpace he.continuous he.injective
  -- a thin tube inside the image of the open solid torus
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ p : Circle × closedBall (0 : ℂ) 1, ‖(p.2 : ℂ)‖ ≤ ε →
        ν p ∈ e '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1} := by
    have hW : IsCompact (ν ⁻¹' (e '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1}))ᶜ :=
      (hU.preimage hν.continuous).isClosed_compl.isCompact
    have hcore : ∀ p : Circle × closedBall (0 : ℂ) 1, (p.2 : ℂ) = 0 →
        ν p ∈ e '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1} := by
      intro p hp
      have hmem : ν p ∈ ν '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := ⟨p, hp, rfl⟩
      rw [hK] at hmem
      obtain ⟨q, hq, hqp⟩ := hmem
      exact ⟨q, hP q hq, hqp⟩
    rcases (ν ⁻¹' (e '' {p : Circle × closedBall (0 : ℂ) 1 |
      ‖(p.2 : ℂ)‖ < 1}))ᶜ.eq_empty_or_nonempty with hem | hne
    · refine ⟨1, zero_lt_one, le_rfl, fun p _ => ?_⟩
      by_contra hp
      have : p ∈ (ν ⁻¹' (e '' {p : Circle × closedBall (0 : ℂ) 1 | ‖(p.2 : ℂ)‖ < 1}))ᶜ := hp
      rw [hem] at this
      exact this
    · have hc : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => ‖(p.2 : ℂ)‖ :=
        (continuous_subtype_val.comp continuous_snd).norm
      obtain ⟨p₀, hp₀, hmin⟩ := hW.exists_isMinOn hne hc.continuousOn
      have hpos : 0 < ‖(p₀.2 : ℂ)‖ := by
        rw [norm_pos_iff]
        exact fun h0 => hp₀ (hcore p₀ h0)
      refine ⟨min 1 (‖(p₀.2 : ℂ)‖ / 2), lt_min zero_lt_one (half_pos hpos), min_le_left _ _,
        fun p hp => ?_⟩
      by_contra hp'
      have h2 : ‖(p₀.2 : ℂ)‖ ≤ ‖(p.2 : ℂ)‖ := hmin (a := p) hp'
      have h3 : ‖(p.2 : ℂ)‖ ≤ ‖(p₀.2 : ℂ)‖ / 2 := hp.trans (min_le_right _ _)
      linarith
  -- the thin tube, pulled back
  have hmem : ∀ p : Circle × closedBall (0 : ℂ) 1, (ε : ℂ) * (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    intro p
    have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    nlinarith [norm_nonneg (p.2 : ℂ)]
  let σ : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun p =>
    (p.1, ⟨(ε : ℂ) * (p.2 : ℂ), hmem p⟩)
  have hσc : Continuous σ :=
    continuous_fst.prodMk ((continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hσinj : Function.Injective σ := by
    intro p q hpq
    have h2 : (p.1, (⟨(ε : ℂ) * (p.2 : ℂ), hmem p⟩ : closedBall (0 : ℂ) 1)) =
        (q.1, ⟨(ε : ℂ) * (q.2 : ℂ), hmem q⟩) := hpq
    rw [Prod.mk.injEq] at h2
    have h3 : (ε : ℂ) * (p.2 : ℂ) = (ε : ℂ) * (q.2 : ℂ) := congrArg Subtype.val h2.2
    exact Prod.ext h2.1
      (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε0.ne') h3))
  have hσn : ∀ p, ‖((σ p).2 : ℂ)‖ ≤ ε := by
    intro p
    have hp : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    change ‖(ε : ℂ) * (p.2 : ℂ)‖ ≤ ε
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    nlinarith [norm_nonneg (p.2 : ℂ)]
  have hσcore : ∀ p : Circle × closedBall (0 : ℂ) 1, (p.2 : ℂ) = 0 → σ p = p := by
    intro p hp
    refine Prod.ext rfl (Subtype.ext ?_)
    change (ε : ℂ) * (p.2 : ℂ) = p.2
    rw [hp, mul_zero]
  have hrange : ∀ p, ν (σ p) ∈ range e := fun p =>
    image_subset_range _ _ (hε (σ p) (hσn p))
  let ν' : Circle × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun p =>
    he.toHomeomorph.symm ⟨ν (σ p), hrange p⟩
  have hν'c : Continuous ν' :=
    he.toHomeomorph.symm.continuous.comp ((hν.continuous.comp hσc).subtype_mk _)
  have heν' : ∀ p, e (ν' p) = ν (σ p) := by
    intro p
    have h2 : he.toHomeomorph (ν' p) = ⟨ν (σ p), hrange p⟩ :=
      he.toHomeomorph.apply_symm_apply _
    exact congrArg Subtype.val h2
  have hν'inj : Function.Injective ν' := by
    intro p q hpq
    have h2 : ν (σ p) = ν (σ q) := by rw [← heν', ← heν', hpq]
    exact hσinj (hν.injective h2)
  refine exists_isTube_of_isEmbedding_solidTorus (hν'c.isClosedEmbedding hν'inj).isEmbedding ?_
  ext p
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hmem' : ν (σ c) ∈ ν '' {p : Circle × closedBall (0 : ℂ) 1 | (p.2 : ℂ) = 0} := by
      rw [hσcore c hc]
      exact ⟨c, hc, rfl⟩
    rw [hK] at hmem'
    obtain ⟨q, hq, hqc⟩ := hmem'
    have : ν' c = q := he.injective ((heν' c).trans hqc.symm)
    rw [this]
    exact hq
  · intro hp
    have hmem' : e p ∈ e '' P := ⟨p, hp, rfl⟩
    rw [← hK] at hmem'
    obtain ⟨c, hc, hcp⟩ := hmem'
    refine ⟨c, hc, he.injective ?_⟩
    rw [heν', hσcore c hc, hcp]

end Knot.Pattern
