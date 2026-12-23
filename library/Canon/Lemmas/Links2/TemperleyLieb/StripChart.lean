/-
Diffeomorphisms of the plane that draw the unit square in a strip.
-/
import Canon.Lemmas.Checks.TemperleyLieb.DrawnArcs
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Tangle.ProductClass
import Canon.Lemmas.Tangle.XShearIsotopy
import Canon.Published2.TemperleyLieb.PlanarTangle
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The unit square in a strip

The chosen points of the lower and upper edge of the unit square can be carried to any increasing
positions on the two sides of a strip of the plane.

## Main definitions

* `Published2.Links.TemperleyLieb.IsStripChart x y a b h`: the diffeomorphism `h` of the plane does
  this, and carries levels to levels.

## Main results

* `Published2.Links.TemperleyLieb.exists_isStripChart`: there is such a diffeomorphism.
-/

open Set Function Metric Filter Sum
open TemperleyLieb TemperleyLiebB Checks.DrawnArcs
open scoped ContDiff Topology ENNReal Manifold
open Manifold (contDiffOn_invFunOn_of_bijective_fderiv)

noncomputable section

namespace Published2.Links.TemperleyLieb

variable {m n c : ℕ}

/-- An increasing list between two bounds. -/
theorem pairwise_bounded_ofFn {x : Fin m → ℝ} (hx : StrictMono x) {d l r : ℝ} (hdl : d < l)
    (hlr : l < r) (hl : ∀ i, l < x i) (hr : ∀ i, x i < r) :
    (d :: l :: (List.ofFn x ++ [r])).Pairwise (· < ·) := by
  have h : (l :: (List.ofFn x ++ [r])).Pairwise (· < ·) := by
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i j h => hx h,
      List.pairwise_singleton _ _, ?_⟩⟩
    · simpa [List.mem_ofFn, or_imp, forall_and] using And.intro hl hlr
    · simpa [List.mem_ofFn] using hr
  refine List.pairwise_cons.2 ⟨fun a ha => ?_, h⟩
  rcases List.mem_cons.1 ha with rfl | ha
  exacts [hdl, hdl.trans ((List.pairwise_cons.1 h).1 a ha)]

/-- An increasing diffeomorphism of the line carries the chosen points of the unit interval to given
increasing positions, and the ends of the interval to given bounds. -/
theorem exists_isIncrDiffeo {x : Fin m → ℝ} (hx : StrictMono x) {R : ℝ} (hR : 0 < R)
    (hxR : ∀ i, |x i| < R) : ∃ φ : ℝ → ℝ, TangleB.IsIncrDiffeo φ ∧ φ 0 = -R ∧ φ 1 = R ∧
      ∀ i : Fin m, φ (((i : ℝ) + 1) / (m + 1)) = x i := by
  obtain ⟨φ, hφ, -, h⟩ := TangleB.exists_isIncrDiffeo_map_eq
    (0 :: (List.ofFn (fun i : Fin m => ((i : ℝ) + 1) / (m + 1)) ++ [1]))
    (-R :: (List.ofFn x ++ [R])) (-R - 1) (by simp)
    (pairwise_bounded_ofFn (fun i j h => div_lt_div_of_lt h) (by linarith) one_pos
      (fun i => (div_mem_Ioo i).1) fun i => (div_mem_Ioo i).2)
    (pairwise_bounded_ofFn hx (by linarith) (by linarith) (fun i => (abs_lt.1 (hxR i)).1)
      fun i => (abs_lt.1 (hxR i)).2)
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h.2 (by simp)
  exact ⟨φ, hφ, h.1, by simpa using h2, fun i => congrFun (List.ofFn_injective h1) i⟩

/-- A smooth map of the plane which carries each level to a level, and each of them by an increasing
diffeomorphism of the line, is a diffeomorphism. -/
theorem exists_diffeomorph_levels {H : ℝ × ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hi : ∀ v, TangleB.IsIncrDiffeo fun u => H (u, v)) {a k : ℝ} (hk : k ≠ 0) :
    ∃ h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), ∀ p, h p = (H p, a + k * p.2) := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (H p, a + k * p.2)
  have hF : ContDiff ℝ ∞ F := hH.prodMk (by fun_prop)
  have hlev : ∀ {p q : ℝ × ℝ}, (F p).2 = (F q).2 → p.2 = q.2 := fun h =>
    mul_left_cancel₀ hk (add_left_cancel h)
  have hinj : Injective F := fun p q h => by
    have h2 := hlev (congrArg Prod.snd h)
    refine Prod.ext ((hi q.2).strictMono.injective ?_) h2
    have h1 := congrArg Prod.fst h
    rwa [show p = (p.1, q.2) from Prod.ext rfl h2] at h1
  have hsurj : Surjective F := fun q => by
    obtain ⟨u, hu⟩ := (hi ((q.2 - a) / k)).surjective q.1
    exact ⟨(u, (q.2 - a) / k), Prod.ext hu (by simp only [F]; field_simp; ring)⟩
  have hd : ∀ p, Bijective (fderiv ℝ F p) := fun p => by
    have hp := (hF.differentiable (by simp) p).hasFDerivAt
    have h2 : ∀ v, (fderiv ℝ F p v).2 = k * v.2 := fun v => by
      have e1 : HasFDerivAt (fun p : ℝ × ℝ => a + k * p.2) (k • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        (hasFDerivAt_snd.const_mul k).const_add a
      exact DFunLike.congr_fun (hp.snd.unique e1) v
    have h1 : fderiv ℝ F p (1, 0) = (deriv (fun u => H (u, p.2)) p.1, 0) := by
      have e1 : HasDerivAt (fun u : ℝ => (u, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
      have e2 := HasFDerivAt.comp_hasDerivAt p.1
        (show HasFDerivAt F (fderiv ℝ F p) ((fun u : ℝ => (u, p.2)) p.1) from hp) e1
      exact e2.unique (((hi p.2).hasDerivAt p.1).prodMk (hasDerivAt_const p.1 (a + k * p.2)))
    have hker : Injective (fderiv ℝ F p) := (injective_iff_map_eq_zero _).2 fun v hv => by
      have hv2 : v.2 = 0 :=
        (mul_eq_zero.1 ((h2 v).symm.trans (congrArg Prod.snd hv))).resolve_left hk
      have hv1 : v = v.1 • (1, 0) := Prod.ext (by simp) (by simp [hv2])
      rw [hv1, map_smul, h1] at hv
      have := (mul_eq_zero.1 (congrArg Prod.fst hv)).resolve_right ((hi p.2).deriv_pos p.1).ne'
      exact Prod.ext this hv2
    exact ⟨hker, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ F p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 hker⟩
  obtain ⟨-, hinv⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hF.contDiffOn hinj.injOn
    fun p _ => hd p
  have he : ∀ q, (Equiv.ofBijective F ⟨hinj, hsurj⟩).symm q = invFunOn F univ q := fun q => by
    rw [Equiv.symm_apply_eq]
    obtain ⟨p, rfl⟩ := hsurj q
    exact (invFunOn_eq ⟨p, mem_univ p, rfl⟩).symm
  refine ⟨⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, hF.contMDiff, ContDiff.contMDiff ?_⟩, fun p => rfl⟩
  rw [image_univ, hsurj.range_eq, contDiffOn_univ] at hinv
  exact (funext he : _ = invFunOn F univ) ▸ hinv

/-- A diffeomorphism of the plane **draws the unit square in the strip** between the levels `a` and
`b`: it carries levels to levels, the lower and the upper edge into the sides of the strip, and the
chosen points of these edges to the points at the positions `x` below and `y` above. -/
structure IsStripChart (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) (h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) :
    Prop where
  snd_apply : ∀ p, (h p).2 = a + (b - a) * p.2
  apply_endPoint : ∀ z : Fin m ⊕ Fin n, h (Published2.TemperleyLieb.endPoint z) =
    Sum.elim (fun i => (x i, a)) (fun j => (y j, b)) z

/-- For increasing positions the unit square can be drawn in the strip, and so widely that it covers
a given bounded part of it. -/
theorem exists_isStripChart {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {a b : ℝ} (hab : a < b) (R : ℝ) : ∃ h, IsStripChart x y a b h ∧
      ∀ p : ℝ × ℝ, |p.1| ≤ R → p.2 ∈ Icc a b → h.symm p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  obtain ⟨r, hr, hRr, hxr, hyr⟩ : ∃ r > 0, R ≤ r ∧ (∀ i, |x i| < r) ∧ ∀ j, |y j| < r := by
    obtain ⟨A, hA⟩ := (finite_range fun i => |x i|).bddAbove
    obtain ⟨B, hB⟩ := (finite_range fun j => |y j|).bddAbove
    refine ⟨max (max A B) (max R 0) + 1, ?_, ?_, fun i => ?_, fun j => ?_⟩
    · linarith [(le_max_right R 0).trans (le_max_right (max A B) (max R 0))]
    · linarith [(le_max_left R 0).trans (le_max_right (max A B) (max R 0))]
    · linarith [hA (mem_range_self i), (le_max_left A B).trans (le_max_left _ (max R 0))]
    · linarith [hB (mem_range_self j), (le_max_right A B).trans (le_max_left _ (max R 0))]
  obtain ⟨φ, hφ, hφ0, hφ1, hφx⟩ := exists_isIncrDiffeo hx hr hxr
  obtain ⟨ψ, hψ, hψ0, hψ1, hψy⟩ := exists_isIncrDiffeo hy hr hyr
  let s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => s p.2 := Real.smoothTransition.contDiff.comp contDiff_snd
  let H : ℝ × ℝ → ℝ := fun p => (1 - s p.2) * φ p.1 + s p.2 * ψ p.1
  have hH : ContDiff ℝ ∞ H := ((contDiff_const.sub hs).mul (hφ.contDiff.comp contDiff_fst)).add
    (hs.mul (hψ.contDiff.comp contDiff_fst))
  have hi : ∀ v, TangleB.IsIncrDiffeo fun u => H (u, v) := fun v =>
    hφ.lerp hψ (Real.smoothTransition.nonneg v) (Real.smoothTransition.le_one v)
  obtain ⟨h, hh⟩ := exists_diffeomorph_levels hH hi (a := a) (sub_pos.2 hab).ne'
  refine ⟨h, ⟨fun p => congrArg Prod.snd (hh p), ?_⟩, fun p hp hpab => ?_⟩
  · rintro (i | j)
    · simp [hh, H, s, Published2.TemperleyLieb.endPoint, Real.smoothTransition.zero, hφx]
    · simp [hh, H, s, Published2.TemperleyLieb.endPoint, Real.smoothTransition.one, hψy]
  · obtain ⟨q, rfl⟩ : ∃ q, h q = p := h.surjective p
    rw [h.symm_apply_apply]
    rw [hh] at hp hpab
    have h0 : H (0, q.2) = -r := by simp only [H, hφ0, hψ0]; ring
    have h1 : H (1, q.2) = r := by simp only [H, hφ1, hψ1]; ring
    have hk := sub_pos.2 hab
    refine ⟨⟨(hi q.2).strictMono.le_iff_le.1 ?_, (hi q.2).strictMono.le_iff_le.1 ?_⟩, ?_, ?_⟩
    · exact h0.le.trans (by linarith [(abs_le.1 hp).1])
    · exact le_trans (by linarith [(abs_le.1 hp).2]) h1.ge
    · exact nonneg_of_mul_nonneg_right (by linarith [hpab.1]) hk
    · exact le_of_mul_le_mul_left (by linarith [hpab.2]) hk

end Published2.Links.TemperleyLieb
