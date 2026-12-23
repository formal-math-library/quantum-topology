/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Linking.TubePairing
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SphereDegree
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.SeamForms
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.SolidClasses
import Canon.Lemmas.FurtherTheory.RhoInvariant.LevineSignature.SpherePairing

/-!
# Classes with the Seifert form as intersection numbers

The four-ball and the standard solid times the circle are glued along a band about a surface.  The
curves of the surface give classes of the glued space over the Laurent polynomials, three for each
curve at three heights of the band, whose intersection numbers at different heights are the
entries of `(1 - t) S + (1 - t⁻¹) Sᵀ` for the linking numbers `S` of the pushed curves.

## Main definitions and results

* `FurtherTheory.RhoInvariant.levineMatrix S`: the matrix.
* `FurtherTheory.RhoInvariant.exists_threeFamilies`: the classes.
-/

open CategoryTheory Simplicial Opposite Set Topology AlgebraicTopology GroupRing SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open FarTopology.Rank.Base TopologicalFour.InfiniteRank Knot
open Knot.CappedTube (Sphere₃)
open Surface (StandardCut.carrier StandardCut.level)
open Manifold3 (smoothHandlebody)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- The matrix `(1 - t) S + (1 - t⁻¹) Sᵀ` over the Laurent polynomials in `t`. -/
def levineMatrix {r : ℕ} (S : Matrix (Fin r) (Fin r) ℤ) :
    Matrix (Fin r) (Fin r) (MonoidAlgebra ℂ (Multiplicative ℤ)) := Matrix.of fun i k =>
  MonoidAlgebra.single 1 ((S i k + S k i : ℤ) : ℂ) -
    MonoidAlgebra.single (Multiplicative.ofAdd 1) ((S i k : ℤ) : ℂ) -
    MonoidAlgebra.single (Multiplicative.ofAdd (-1)) ((S k i : ℤ) : ℂ)

variable {L : Knot.Link (𝓡 3) Sphere₃ 1} {T : Knot.Tube L} {g : ℕ}
  {β : C(StandardCut.carrier g × ℝ, T.exterior)}

section

variable {O : singularChain Sphere₃ 3 → Sphere₃ → Prop}
  {e : C(EuclideanSpace ℝ (Fin 3), Sphere₃)} {κ : ℚ} {γ γ' δ : C(Circle, EuclideanSpace ℝ (Fin 3))}
  {p q p' q' : ℝ} {C C' : Set (StandardCut.carrier g × ℝ)} {l m l' m' : singularCochain Sphere₃ ℚ 1}

/-- **The products of two folded classes** at different heights. -/
theorem IsFoldedClass.cupValue_eq (h : IsFoldedClass β O e κ γ p q C l m)
    (h' : IsFoldedClass β O e κ γ' p' q' C' l' m') (hO : IsOrientation O)
    (hb : IsOpenEmbedding (seamSphere β)) (hp' : 0 ≤ p') (hqp : q' ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    {α : C(Circle, StandardCut.carrier g)}
    (hα : ∀ w, (α w : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g) {s u : ℝ}
    (hs : s ∈ Ioo p' q') (hu : u ∈ Ioo q 1) (hγ' : ∀ w, e (γ' w) = bandSphere β (α w, s))
    (hδ : ∀ w, e (δ w) = bandSphere β (α w, u))
    (hγc : ContDiff ℝ 1 fun t => γ' (Circle.exp t)) (hδc : ContDiff ℝ 1 fun t => δ (Circle.exp t))
    {A B : ℤ} (hA : curveLinkingNumber (fun t => γ (Circle.exp t)) (fun t => δ (Circle.exp t)) = A)
    (hB : curveLinkingNumber (fun t => γ (Circle.exp t)) (fun t => γ' (Circle.exp t)) = B)
    {c : singularChain Sphere₃ 3} (hc : IsOrientedFundamentalChain O univ c)
    (hcs : c ∈ singularChainsIn Sphere₃ (bandSphere β '' folded C)ᶜ 3 ⊔
      singularChainsIn Sphere₃ (bandSphere β '' folded C')ᶜ 3) :
    cupValue (fun _ => (1 : Multiplicative ℤ)) 1 2 3 c (pairCochain l (m - l))
        (pairCochain (singularCoboundary ℚ Sphere₃ ℚ 1 l')
          (singularCoboundary ℚ Sphere₃ ℚ 1 m' - singularCoboundary ℚ Sphere₃ ℚ 1 l')) =
      (κ : ℂ) • (MonoidAlgebra.single 1 ((A + B : ℤ) : ℂ) -
        MonoidAlgebra.single (Multiplicative.ofAdd 1) ((A : ℤ) : ℂ) -
        MonoidAlgebra.single (Multiplicative.ofAdd (-1)) ((B : ℤ) : ℂ)) := by
  have hp0 : 0 ≤ p := hp'.trans ((hs.1.trans hs.2).le.trans hqp)
  have hD : IsCompact (folded C) := isCompact_folded h.isCompact
  have hDi : folded C ⊆ seamInterior g := (folded_subset_below C).trans (h.below_subset hq)
  have hDq : ∀ y ∈ folded C, q' ≤ |y.2| := fun y hy => hqp.trans (h.mem _ hy).2.1.le
  have hq' : q' ≤ 1 := hqp.trans (hpq.trans hq)
  have hl : IsVanishingOn (singularCoboundary ℚ Sphere₃ ℚ 1 l) (bandSphere β '' folded C)ᶜ :=
    h.support.mono (compl_subset_compl.2 (image_mono (h.subset_folded hp0)))
  -- the values on the two curves
  have hoff : ∀ {y : StandardCut.carrier g} {v : ℝ}, y.1 0 < StandardCut.level g →
      v ∈ Ioo (-1 : ℝ) 1 → v ∉ Ioo p q → bandSphere β (y, v) ∉ seamLayer β p q := by
    rintro y v hy hv hvn ⟨z, hz, hzy⟩
    have h1 : seamSphere β ⟨z, hz.1, by linarith [hz.2.1], hz.2.2.trans_le hq⟩ =
      seamSphere β ⟨(y, v), hy, hv⟩ := hzy
    have h2 : z = (y, v) := congrArg Subtype.val (hb.injective h1)
    rw [h2] at hz
    exact hvn hz.2
  have hvB := h.value γ' hγc fun w => by
    rw [hγ']
    exact hoff (hα w) ⟨by linarith [hs.1], by linarith [hs.2]⟩ fun hs' => by
      linarith [hs.2, hs'.1]
  have hvA := h.value δ hδc fun w => by
    rw [hδ]
    exact hoff (hα w) ⟨by linarith [hu.1], hu.2⟩ fun hs' => by linarith [hu.1, hs'.2]
  have hm := h.fold_value hb hq hα (s := s) (u := u) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [hu.1], hu.2⟩ hu.1.le hγ' hδ
  rw [hvA, hvB, hA, hB] at hm
  rw [hB] at hvB
  -- the four products
  have e1 := h'.cup hO hb hp' hq' hD hDi hDq hl hc hcs
  have e2 := h'.cup hO hb hp' hq' hD hDi hDq h.support_fold hc hcs
  have hc0 := singularChainBoundary_eq_zero_of_univ hc
  have e3 := h'.cup_fold hb hq' hD hDi hDq hl hc0 hcs
  have e4 := h'.cup_fold hb hq' hD hDi hDq h.support_fold hc0 hcs
  rw [hvB] at e1
  rw [hm] at e2
  have r2 : ratCup c l (singularCoboundary ℚ Sphere₃ ℚ 1 m' - singularCoboundary ℚ Sphere₃ ℚ 1 l') =
      -(κ * B) := by
    rw [ratCup, map_sub, linearCombination_sub_cochain, e3, e1, zero_sub]
  have r3 : ratCup c (m - l) (singularCoboundary ℚ Sphere₃ ℚ 1 l') = -(κ * A) := by
    rw [ratCup, map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, e2, e1]
    ring
  have r4 : ratCup c (m - l) (singularCoboundary ℚ Sphere₃ ℚ 1 m' -
      singularCoboundary ℚ Sphere₃ ℚ 1 l') = κ * A := by
    rw [ratCup, map_sub, linearCombination_sub_cochain, map_sub, LinearMap.sub_apply,
      LinearMap.sub_apply, linearCombination_sub_cochain, linearCombination_sub_cochain, e1, e2, e3,
      e4]
    ring
  rw [cupValue_pairCochain, r2, r3, r4, ratCup, e1, smul_sub, smul_sub, MonoidAlgebra.smul_single,
    MonoidAlgebra.smul_single, MonoidAlgebra.smul_single]
  push_cast
  rw [MonoidAlgebra.single_neg, MonoidAlgebra.single_neg,
    show (κ : ℂ) * B + κ * A = κ * (A + B) by ring]
  simp only [smul_eq_mul]
  abel

end

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {j : C(Ball₄, W)}
  {j₂ : C(smoothHandlebody g × Circle, W)} {a : singularCochain W (Multiplicative ℤ) 1}

/-- **Classes at three heights** with the entries of the Seifert form as intersection numbers. -/
theorem exists_threeFamilies (h : IsSeamGlued β j j₂) (ha : IsGroupCocycle a)
    (haj : pullCochain j a = fun _ => 1)
    (ha₂ : pullCochain j₂ a = pullCochain ContinuousMap.snd collapseCochain)
    {z : singularChain W 4} (hz : IsRelativeFundamentalCycle z)
    (e : C(EuclideanSpace ℝ (Fin 3), Sphere₃)) (he : IsOpenEmbedding e) {r : ℕ}
    {α : Fin r → C(Circle, StandardCut.carrier g)}
    (hα : ∀ i w, (α i w : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g)
    {γ : Fin r → ℝ → C(Circle, EuclideanSpace ℝ (Fin 3))}
    (hγ : ∀ i s w, e (γ i s w) = bandSphere β (α i w, s))
    (hγc : ∀ i s, ContDiff ℝ 1 fun t => γ i s (Circle.exp t)) {S : Matrix (Fin r) (Fin r) ℤ}
    (hlt : ∀ i k s s', s < s' → curveLinkingNumber (fun t => γ i s (Circle.exp t))
      (fun t => γ k s' (Circle.exp t)) = S i k)
    (hgt : ∀ i k s s', s' < s → curveLinkingNumber (fun t => γ i s (Circle.exp t))
      (fun t => γ k s' (Circle.exp t)) = S k i) :
    ∃ (κ : ℚ) (φ : Fin 3 → Fin r → singularCochain W (MonoidAlgebra ℂ (Multiplicative ℤ)) 2),
      κ ≠ 0 ∧ (∀ p i, φ p i ∈ equivariantCocycles a (boundary 4 W)) ∧
      ∀ p q, p < q → ∀ i k,
        equivariantPairing a z (φ p i) (φ q k) = (κ : ℂ) • levineMatrix S i k := by
  classical
  have hb : IsOpenEmbedding (seamSphere β) :=
    ⟨(isEmbedding_bandSphere h.isOpenEmbedding_band).comp IsEmbedding.subtypeVal, by
      have h1 := h.isOpen_image_seamInterior
      rwa [image_eq_range] at h1⟩
  have := subsingleton_cohomology_one_threeSphere
  have hO := FarTopology.Rank.isOrientation_sphere
  set O := fun (z : singularChain Sphere₃ 3) x =>
    Manifold.IsLocalCycleAt (Manifold.sphereOrientation 3) z x
  obtain ⟨κ, hκ, key⟩ := exists_isFoldedClass hb hO e he
  -- the three heights
  let ctr : Fin 3 → ℝ := fun p => (3 - (p : ℝ)) / 4
  have hp2 : ∀ p : Fin 3, (p : ℝ) ≤ 2 := fun p => by exact_mod_cast Nat.lt_succ_iff.1 p.2
  have hp0 : ∀ p : Fin 3, (0 : ℝ) ≤ (p : ℝ) := fun p => Nat.cast_nonneg _
  choose C l m hC using fun k : Fin 3 × Fin r =>
    key (γ k.2 (ctr k.1)) (ctr k.1 - 1 / 8) (ctr k.1 + 1 / 8) (hγc _ _)
      (by simp only [ctr]; linarith [hp2 k.1]) (by linarith)
      (by simp only [ctr]; linarith [hp0 k.1]) fun w =>
        ⟨(α k.2 w, ctr k.1), ⟨hα _ _, by linarith, by linarith⟩, (hγ _ _ _).symm⟩
  have hCpos : ∀ k, ∀ y ∈ C k, (y.1 : EuclideanSpace ℝ (Fin 3)) 0 < StandardCut.level g ∧
      y.2 ∈ Ioo (0 : ℝ) 1 := fun k y hy => by
    obtain ⟨h1, h2, h3⟩ := (hC k).mem y hy
    simp only [ctr] at h2 h3
    exact ⟨h1, by linarith [hp2 k.1], by linarith [hp0 k.1]⟩
  have hCi : ∀ k, C k ⊆ seamInterior g := fun k y hy =>
    ⟨(hCpos k y hy).1, by linarith [(hCpos k y hy).2.1], (hCpos k y hy).2.2⟩
  -- the classes of the solid times the circle
  obtain ⟨b, hb'⟩ := exists_isStandardCollar g
  let v : Fin 3 × Fin r → singularCochain (seamInterior g) ℚ 2 := fun k =>
    singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 (l k))
  choose x hx hxZ hsmall using fun k => exists_solidClass hb' (hC k).isCompact (hCpos k)
    (v := complexify (v k))
    (by
      rw [singularCoboundary_complexify, ← singularCochainMap_singularCoboundary,
        singularCoboundary_singularCoboundary, map_zero]
      exact funext fun σ => Rat.cast_zero)
    (isVanishingOn_complexify (((hC k).support.singularCochainMap ℚ (seamSphere β)).mono
      fun y hy h => hy (mem_of_seamSphere_mem hb (hCi k) h)))
  have hseam : ∀ k, seamImage β (solidSupport b (C k)) = bandSphere β '' folded (C k) := fun k => by
    rw [seamImage, seamInterior_inter_solidSupport hb' (hCpos k)]
  obtain ⟨s, c, φ, hs, hc, hcZ, hφ, hpair⟩ := exists_seamForms h ha haj ha₂ hz hO
    (Z := fun k => solidSupport b (C k))
    (fun k => isAdmissible_solidSupport hb' (hC k).isCompact (hCpos k)) hx hxZ
    (ℓ := fun k => pairCochain (l k) (m k - l k))
    (V := fun k => pairCochain (singularCoboundary ℚ Sphere₃ ℚ 1 (l k))
      (singularCoboundary ℚ Sphere₃ ℚ 1 (m k) - singularCoboundary ℚ Sphere₃ ℚ 1 (l k)))
    (fun k => by rw [equivariantCoboundary_pairCochain, map_sub])
    (fun k => by
      have h1 := (hC k).support.mono (compl_subset_compl.2 (image_mono
        ((hC k).subset_folded (by simp only [ctr]; linarith [hp2 k.1]))))
      rw [hseam k]
      exact isVanishingOn_pairCochain h1 ((hC k).support_fold.sub h1))
    (fun k => by
      obtain ⟨𝒰, h1, h2, h3⟩ := hsmall k
      refine ⟨𝒰, h1, h2, fun σ hσ => (h3 σ hσ).trans ?_⟩
      have h4 : singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 (m k)) σ =
        singularCochainMap ℚ ℚ 2 (seamFold g) (v k) σ := congrFun (hC k).fold σ
      have h5 : ((singularCochainMap ℚ ℚ 2 (seamFold g) (v k) σ : ℚ) : ℂ) - (v k σ : ℚ) =
          ((singularCochainMap ℚ ℚ 2 (seamSphere β) (singularCoboundary ℚ Sphere₃ ℚ 1 (m k)) σ -
            v k σ : ℚ) : ℂ) := by
        rw [h4]
        push_cast
        rfl
      exact congrArg (fun y => MonoidAlgebra.single 1 (complexify (v k) σ) +
        MonoidAlgebra.single (Multiplicative.ofAdd (-1)) y) h5)
  refine ⟨s * κ, fun p i => φ (p, i), mul_ne_zero (by exact_mod_cast hs.ne_zero) hκ,
    fun p i => hφ _, fun p q hpq i k => ?_⟩
  have hpq' : (p : ℝ) + 1 ≤ q := by exact_mod_cast hpq
  have hdisj : Disjoint (solidSupport b (C (p, i))) (solidSupport b (C (q, k))) :=
    disjoint_solidSupport hb' (disjoint_left.2 fun y hy hy' => by
      have h1 := ((hC _).mem y hy).2.1
      have h2 := ((hC _).mem y hy').2.2
      simp only [ctr] at h1 h2
      linarith)
  have hcs := hcZ _ _ hdisj
  rw [hseam, hseam] at hcs
  rw [hpair _ _ hdisj, (hC (p, i)).cupValue_eq (hC (q, k)) hO hb (α := α k) (s := ctr q)
    (u := 15 / 16) (δ := γ k (15 / 16)) (A := S i k) (B := S k i)
    (by simp only [ctr]; linarith [hp2 q]) (by simp only [ctr]; linarith)
    (by simp only [ctr]; linarith [hp0 p]) (by linarith) (hα k) ⟨by linarith, by linarith⟩
    ⟨by simp only [ctr]; linarith [hp0 p], by norm_num⟩ (hγ _ _) (hγ _ _) (hγc _ _) (hγc _ _)
    (hlt _ _ _ _ (by simp only [ctr]; linarith [hp0 p]))
    (hgt _ _ _ _ (by simp only [ctr]; linarith)) hc hcs, ← Int.cast_smul_eq_zsmul ℂ s, smul_smul,
    Rat.cast_mul, Rat.cast_intCast]
  rfl

end FurtherTheory.RhoInvariant
