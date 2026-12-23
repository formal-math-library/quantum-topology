/-
Transverse closed braids of positively Markov equivalent braids are transversely isotopic.
-/
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Braid.ClosedBraid.BraidedMoves
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Transverse.PositiveStabilisation
import Canon.Lemmas.Knot.Transverse.TransverseIsotopy

/-!
# Squashing closed braids

A map `(x, y, z) ↦ (x, y, a z)` with small `a > 0` makes every closed braid about the axis
transverse, since `x dy - y dx` is positive on it, and along the way a transverse closed braid
stays transverse.  So deformations through closed braids become transverse isotopies.

## Main results

* `Knot.Link.transverselyIsotopic_of_braidIsotopic`.
* `Knot.Link.TransverselyIsotopic.symm`: transverse isotopy is symmetric.
* `Knot.Link.exists_transverselyIsotopic_of_representsBraid_conj`: transverse closed braids of
  conjugate braids are transversely isotopic.
* `Knot.Link.exists_isTransverse_representsBraid`: every braid has a transverse closed braid.
* `Knot.Link.transverselyIsotopic_of_positiveMarkovEquiv`: positively Markov equivalent braids
  have transversely isotopic transverse closed braids.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

variable {m n : ℕ}

/-- The map `(x, y, z) ↦ (x, y, a z)`. -/
def squashMap (a : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ +
    (a - 1) • (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single 2 (1 : ℝ))

/-- The coordinates of a squashed point. -/
theorem squashMap_apply (a : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    squashMap a v 0 = v 0 ∧ squashMap a v 1 = v 1 ∧ squashMap a v 2 = a * v 2 := by
  simp [squashMap]
  ring

/-- Squashing by a positive factor is injective. -/
theorem squashMap_injective {a : ℝ} (ha : 0 < a) : Function.Injective (squashMap a) :=
  fun v w h => by
  obtain ⟨h0, h1, h2⟩ := squashMap_apply a v
  obtain ⟨k0, k1, k2⟩ := squashMap_apply a w
  rw [h] at h0 h1 h2
  ext i
  fin_cases i
  exacts [h0.symm.trans k0, h1.symm.trans k1, mul_left_cancel₀ ha.ne' (h2.symm.trans k2)]

/-- Squashing by `1` changes nothing. -/
theorem squashMap_one : squashMap 1 = ContinuousLinearMap.id ℝ _ := by
  ext v
  simp [squashMap]

/-- The value of the contact form on a squashed velocity. -/
theorem standardContactForm_squashMap (a : ℝ) (p v : EuclideanSpace ℝ (Fin 3)) :
    standardContactForm (squashMap a p) (squashMap a v) = a * v 2 + (p 0 * v 1 - p 1 * v 0) := by
  obtain ⟨h0, h1, h2⟩ := squashMap_apply a v
  obtain ⟨k0, k1, -⟩ := squashMap_apply a p
  simp [standardContactForm, h0, h1, h2, k0, k1]
  ring

/-- The velocity of a squashed curve. -/
theorem deriv_squashMap_comp (a : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (t : ℝ) : deriv (fun t => squashMap a (γ t)) t = squashMap a (deriv γ t) :=
  ((squashMap a).hasFDerivAt.comp_hasDerivAt t
    ((hγ.differentiable (by simp)) t).hasDerivAt).deriv

/-- **Along a family of closed braids one squashing makes all members transverse.** -/
theorem exists_squash {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hF : IsSmoothFamily F) (hb : ∀ u, Braid.IsBraided (F u)) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t,
      0 < a * deriv (F u i) t 2 +
        (F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0) := by
  have key : ∀ i, ∃ a : ℝ, 0 < a ∧ ∀ b ∈ Set.Ioc 0 a, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t,
      0 < b * deriv (F u i) t 2 +
        (F u i t 0 * deriv (F u i) t 1 - F u i t 1 * deriv (F u i) t 0) := fun i => by
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 :=
      contMDiff_prod_iff_contDiff.1 (hF i)
    have hder : ∀ u t, deriv (F u i) t = fderiv ℝ (fun q : ℝ × ℝ => F q.1 i q.2) (u, t) (0, 1) :=
      fun u t => ((hs.differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))).deriv
    have hx : ∀ j : Fin 3, Continuous fun q : ℝ × ℝ => F q.1 i q.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hs.continuous
    have hv : ∀ j : Fin 3, Continuous fun q : ℝ × ℝ => deriv (F q.1 i) q.2 j := fun j => by
      simp only [hder]
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
    set S := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hne : S.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, by positivity⟩
    obtain ⟨q₀, -, hmin⟩ := hS.exists_isMinOn hne
      (((hx 0).mul (hv 1)).sub ((hx 1).mul (hv 0))).continuousOn
    obtain ⟨q₁, -, hmax⟩ := hS.exists_isMaxOn hne (hv 2).abs.continuousOn
    set δ := F q₀.1 i q₀.2 0 * deriv (F q₀.1 i) q₀.2 1 - F q₀.1 i q₀.2 1 * deriv (F q₀.1 i) q₀.2 0
    set M := |deriv (F q₁.1 i) q₁.2 2|
    have hδ : 0 < δ := hb q₀.1 i q₀.2
    have hM : 0 ≤ M := abs_nonneg _
    refine ⟨δ / (M + 1), by positivity, fun b hb' u hu t => ?_⟩
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
    have hper := (F u).periodic i
    have hval : F u i (t + k • (2 * Real.pi)) = F u i t := hper.zsmul k t
    have hdval : deriv (F u i) (t + k • (2 * Real.pi)) = deriv (F u i) t :=
      (deriv_periodic_of_periodic hper).zsmul k t
    have hmem : (u, t + k • (2 * Real.pi)) ∈ S :=
      ⟨hu, hk.1, by have := hk.2; linarith⟩
    have h1 := isMinOn_iff.1 hmin _ hmem
    have h2 := isMaxOn_iff.1 hmax _ hmem
    simp only [Pi.sub_apply, Pi.mul_apply, hval, hdval] at h1 h2
    have h3 : b * M < δ := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb'.2 hM) (by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
    have h4 : -(b * deriv (F u i) t 2) ≤ b * M :=
      (neg_le_abs _).trans (by
        rw [abs_mul, abs_of_pos hb'.1]
        exact mul_le_mul_of_nonneg_left h2 hb'.1.le)
    linarith
  choose a ha hab using key
  obtain ⟨c, hc, hca⟩ : ∃ c > (0 : ℝ), ∀ i, c ≤ a i :=
    (Finite.exists_le fun i => (a i)⁻¹).imp' (fun M => (max M 1)⁻¹) fun M hM =>
      ⟨by positivity, fun i => inv_le_of_inv_le₀ (ha i) ((hM i).trans (le_max_left _ _))⟩
  exact ⟨min c 1, lt_min hc one_pos, min_le_right _ _, fun u hu i t =>
    hab i _ ⟨lt_min hc one_pos, (min_le_left _ _).trans (hca i)⟩ u hu t⟩

/-- The squashed link. -/
def squash (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {a : ℝ} (ha : 0 < a) :
    Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m :=
  L.mapAffine (squashMap a) (squashMap_injective ha) 0

/-- A point of the squashed link. -/
theorem squash_apply (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {a : ℝ} (ha : 0 < a) (i : Fin m)
    (t : ℝ) : L.squash ha i t = squashMap a (L i t) := by
  rw [squash, mapAffine_apply, add_zero]

/-- A family of squashings of links joins the ends through links with the property. -/
theorem joinedThrough_squash_family {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m → Prop}
    {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hF : IsSmoothFamily F) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < φ u)
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      (∀ i t, K i t = squashMap (φ u) (F u i t)) → P K)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h0 : ∀ i t, squashMap (φ 0) (F 0 i t) = L i t)
    (h1 : ∀ i t, squashMap (φ 1) (F 1 i t) = L' i t) : JoinedThrough P L L' := by
  refine joinedThrough_of_curveFamily L L' (fun u i t => squashMap (φ u) (F u i t)) (fun i => ?_)
    (fun u hu i t => by simp only [(F u).periodic i t]) (fun u hu i t => ?_)
    (fun u hu i j s t h => (F u).injective (squashMap_injective (hpos u hu) h)) hP h0 h1
  · have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2 := contMDiff_prod_iff_contDiff.1 (hF i)
    exact (contDiff_const.add (((hφ.comp contDiff_fst).sub contDiff_const).smul
      contDiff_const)).clm_apply hs
  · rw [deriv_squashMap_comp _ ((F u).contDiff i)]
    exact fun h => (F u).deriv_ne_zero i t (squashMap_injective (hpos u hu) (by rw [h, map_zero]))

/-- A link that is a squashed curve is transverse when the form is positive. -/
theorem isTransverse_of_eq_squashMap {L K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {b : ℝ}
    (hK : ∀ i t, K i t = squashMap b (L i t))
    (h : ∀ i t, 0 < b * deriv (L i) t 2 +
      (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)) : K.IsTransverse := fun i t => by
  rw [show (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => squashMap b (L i t) from funext (hK i),
    deriv_squashMap_comp b (L.contDiff i), standardContactForm_squashMap]
  exact h i t

/-- A transverse closed braid is joined through transverse links to its squashings. -/
theorem IsTransverse.joinedThrough_squash {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : L.IsTransverse) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (h : ∀ i t, 0 < a * deriv (L i) t 2 +
      (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0)) :
    JoinedThrough IsTransverse L (L.squash ha) := by
  refine joinedThrough_squash_family (isSmoothFamily_const L) (fun u => 1 + u * (a - 1))
    (contDiff_const.add (contDiff_id.mul contDiff_const))
    (fun u hu => by nlinarith [hu.1, hu.2]) (fun u hu K hK => isTransverse_of_eq_squashMap hK ?_)
    (fun i t => by simp [squashMap_one]) (fun i t => by simp [squash_apply])
  intro i t
  have h1 := hL i t
  simp [standardContactForm] at h1
  rcases hu.2.eq_or_lt with rfl | hu'
  · simpa using h i t
  · nlinarith [mul_nonneg hu.1 (h i t).le, mul_pos (sub_pos.2 hu') (sub_pos.2 h1)]

/-- **Transverse closed braids joined through closed braids are transversely isotopic.** -/
theorem transverselyIsotopic_of_braidIsotopic {X X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hX : X.IsTransverse) (hX' : X'.IsTransverse) (h : Braid.BraidIsotopic X X') :
    X.TransverselyIsotopic X' := by
  obtain ⟨σ, F, hF, h0, h1, hb⟩ := h
  obtain ⟨a, ha, ha1, hpos⟩ := exists_squash hF hb
  have hσ : (X.reindex σ).IsTransverse := fun i t => hX (σ i) t
  have e0 := hσ.joinedThrough_squash ha ha1 (h0 ▸ hpos 0 (by simp))
  have e2 := hX'.joinedThrough_squash ha ha1 (h1 ▸ hpos 1 (by simp))
  have e1 : JoinedThrough IsTransverse ((X.reindex σ).squash ha) (X'.squash ha) :=
    joinedThrough_squash_family hF (fun _ => a) contDiff_const (fun _ _ => ha)
      (fun u hu K hK => isTransverse_of_eq_squashMap hK (hpos u hu))
      (fun i t => by rw [squash_apply, h0]) (fun i t => by rw [squash_apply, h1])
  obtain ⟨G, hG, hG0, hG1, hGt⟩ := (e0.trans e1).trans e2.symm
  exact ⟨σ, G, hG, hG0, hG1, hGt⟩

/-- Transverse isotopy is symmetric: run the isotopy backwards. -/
theorem TransverselyIsotopic.symm {X X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : X.TransverselyIsotopic X') : X'.TransverselyIsotopic X := by
  obtain ⟨σ, F, hF, h0, h1, hT⟩ := h
  have e : JoinedThrough IsTransverse (X.reindex σ) X' := ⟨F, hF, h0, h1, hT⟩
  have e' := e.symm.reindex σ⁻¹ fun K hK i t => hK _ t
  rw [reindex_reindex, mul_inv_cancel, reindex_one] at e'
  obtain ⟨G, hG, hG0, hG1, hGT⟩ := e'
  exact ⟨σ⁻¹, G, hG, hG0, hG1, hGT⟩

/-- A link that represents a braid is braid isotopic to the closed braid of a word of it. -/
theorem RepresentsBraid.exists_braidIsotopic {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n} (h : X.RepresentsBraid β) :
    ∃ (w : List (Fin (n - 1) × Bool)) (C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.BraidGroup.mk n (FreeGroup.mk w) = β ∧ Braid.IsClosedBraid w C ∧
        Braid.BraidIsotopic X C := by
  obtain ⟨w, C, σ, F, hw, hC, hF, h0, h1, hb⟩ := h
  exact ⟨w, C, hw, hC, σ, F, hF, h0, h1, hb⟩

/-- **Transverse closed braids of conjugate braids are transversely isotopic**, and have equally
many components. -/
theorem exists_transverselyIsotopic_of_representsBraid_conj {m' : ℕ} {β : Braid.BraidGroup n}
    (γ : Braid.BraidGroup n) {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} (hX : X.IsTransverse) (hX' : X'.IsTransverse)
    (hβ : X.RepresentsBraid β) (hβ' : X'.RepresentsBraid (γ * β * γ⁻¹)) :
    ∃ e : m = m', (e ▸ X).TransverselyIsotopic X' := by
  obtain ⟨w, C, hw, hC, hXC⟩ := hβ.exists_braidIsotopic
  obtain ⟨w', C', hw', hC', hXC'⟩ := hβ'.exists_braidIsotopic
  obtain ⟨rfl, h⟩ := hC.exists_braidIsotopic_conj γ (hw ▸ hw') hC'
  exact ⟨rfl, transverselyIsotopic_of_braidIsotopic hX hX' ((hXC.trans h).trans hXC'.symm)⟩

/-- **Every braid has a transverse closed braid.** -/
theorem exists_isTransverse_representsBraid (β : Braid.BraidGroup n) :
    ∃ (k : ℕ) (X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      X.IsTransverse ∧ X.RepresentsBraid β := by
  obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨C, hC⟩ := Braid.ClosedBraid.exists_isClosedBraid w
  obtain ⟨a, ha, ha1, hpos⟩ := exists_squash (isSmoothFamily_const C) fun _ => hC.isBraided
  have hj : JoinedThrough IsClosedBraidAboutAxis (C.squash ha) C :=
    joinedThrough_squash_family (isSmoothFamily_const C) (fun u => a + u * (1 - a))
      (contDiff_const.add (contDiff_id.mul contDiff_const))
      (fun u hu => by nlinarith [hu.1, hu.2])
      (fun u _ K hK i t => by
        have hb := hC.isBraided i t
        rw [show (K i : ℝ → EuclideanSpace ℝ (Fin 3)) = fun t => squashMap _ (C i t) from
          funext (hK i), deriv_squashMap_comp _ (C.contDiff i)]
        simp only [(squashMap_apply _ (C i t)).1, (squashMap_apply _ (C i t)).2.1,
          (squashMap_apply _ (deriv (C i) t)).1, (squashMap_apply _ (deriv (C i) t)).2.1]
        exact hb)
      (fun i t => by simp [squash_apply]) (fun i t => by simp [squashMap_one])
  obtain ⟨G, hG, hG0, hG1, hGb⟩ := hj
  exact ⟨_, C.squash ha, isTransverse_of_eq_squashMap (squash_apply C ha)
    (hpos 0 (by simp)), w, C, 1, G, rfl, hC, hG, hG0, hG1, hGb⟩

/-- **Positively Markov equivalent braids have one transverse closed braid up to transverse
isotopy.** -/
theorem transverselyIsotopic_of_positiveMarkovEquiv {k k' : ℕ} {β : Braid.BraidGroup n}
    {β' : Braid.BraidGroup m} {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'} (hX : X.IsTransverse) (hX' : X'.IsTransverse)
    (hβ : X.RepresentsBraid β) (hβ' : X'.RepresentsBraid β')
    (h : Braid.PositiveMarkovEquiv ⟨n, β⟩ ⟨m, β'⟩) :
    ∃ e : k = k', (e ▸ X).TransverselyIsotopic X' := by
  let R : (Σ n, Braid.BraidGroup n) → (Σ n, Braid.BraidGroup n) → Prop := fun x y =>
    ∀ {k k' : ℕ} {X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
      {X' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'}, X.IsTransverse → X'.IsTransverse →
      X.RepresentsBraid x.2 → X'.RepresentsBraid y.2 →
      ∃ e : k = k', (e ▸ X).TransverselyIsotopic X'
  have hconj : ∀ (x : Σ n, Braid.BraidGroup n) (α : Braid.BraidGroup x.1),
      R x ⟨x.1, α⁻¹ * x.2 * α⟩ := fun x α _ _ _ _ hX hX' hx hy =>
    exists_transverselyIsotopic_of_representsBraid_conj α⁻¹ hX hX' hx (by simpa using hy)
  have hsymm : ∀ x y, R x y → R y x := fun x y hxy _ _ _ _ hX hX' hx hy => by
    obtain ⟨rfl, h⟩ := hxy hX' hX hy hx
    exact ⟨rfl, h.symm⟩
  have htrans : ∀ x y z, R x y → R y z → R x z := fun x y z hxy hyz _ _ _ _ hX hX' hx hz => by
    obtain ⟨l, Y, hY, hy⟩ := exists_isTransverse_representsBraid y.2
    obtain ⟨rfl, h⟩ := hxy hX hY hx hy
    obtain ⟨rfl, h'⟩ := hyz hY hX' hy hz
    exact ⟨rfl, h.trans h'⟩
  have hrefl : ∀ x, R x x := fun x _ _ _ _ hX hX' hx hy =>
    exists_transverselyIsotopic_of_representsBraid_conj 1 hX hX' hx (by simpa using hy)
  have hpos : ∀ x y, Braid.PositiveMarkovMove x y → R x y :=
    fun x y hxy _ _ _ _ hX hX' hx hy => by
    obtain ⟨l, Y, Y', hY, hY', hx', hy', h⟩ :=
      exists_transverselyIsotopic_of_isPositiveStabilisation hxy
    obtain ⟨rfl, h₁⟩ := hrefl x hX hY hx hx'
    obtain ⟨rfl, h₂⟩ := hrefl y hY' hX' hy' hy
    exact ⟨rfl, (h₁.trans h).trans h₂⟩
  suffices ∀ x y, Braid.PositiveMarkovEquiv x y → R x y from this _ _ h hX hX' hβ hβ'
  intro x y h
  induction h with
  | rel x y h =>
    rcases h with ⟨α, rfl⟩ | h | h
    exacts [hconj x α, hpos x y h, hsymm _ _ (hpos y x h)]
  | refl x => exact hrefl x
  | symm x y _ ih => exact hsymm x y ih
  | trans x y z _ _ ih ih' => exact htrans x y z ih ih'

end Knot.Link
