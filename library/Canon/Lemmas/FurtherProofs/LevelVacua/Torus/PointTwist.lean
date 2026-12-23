/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutTwist
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PairComponent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SupportDescent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.TwistRelations

/-!
# The twist at a point of a standard sphere

Full turns of a small cap about a point of a standard sphere are isotopic to turns with support
in any neighbourhood of the point, off the point itself.  So they are glued from turns of a
sphere with two points, whose spaces are lines, and a modular functor takes them to multiples by
a factor of the label of the point.

## Main results

* `LevelVacua.exists_supported_turn`: turns with small support.
* `LevelVacua.exists_pointDisc`: a standard sphere as a disc round one of its points glued to a
  standard sphere.
* `LevelVacua.exists_map_pointTurn`: the twist at a point acts by a factor of its label.
-/

open Set Filter Topology CategoryTheory BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct RealInnerProductSpace

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace LevelVacua

/-- A neighbourhood of a point of the equator contains a cap about it. -/
theorem exists_cap_subset {α : ℝ} {p : (ClosedOrientedManifold.sphere 2).carrier}
    (hp : p.1 = Surface.equatorPoint α) {O : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hO : O ∈ 𝓝 p) {r : ℝ} (hr : 0 < r) :
    ∃ B, 0 < B ∧ B < r ∧ ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      Real.cos B ≤ ⟪Surface.equatorPoint α, x.1⟫ → x ∈ O := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1
    (show O ∈ @nhds (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) _ p from hO)
  have h : Tendsto (fun B : ℝ => 2 - 2 * Real.cos B) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨B, ⟨hB, hBr⟩, hB0⟩ := (((h.eventually (gt_mem_nhds (sq_pos_of_pos hε))).and
    (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds |>.and eventually_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
  refine ⟨B, hB0, hBr, fun x hx => hεO ?_⟩
  have hd : ‖x.1 - p.1‖ ^ 2 = 2 - 2 * ⟪Surface.equatorPoint α, x.1⟫ := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.1 x.2, mem_sphere_zero_iff_norm.1 p.2,
      real_inner_comm, hp]
    ring
  show dist x.1 p.1 < ε
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [hd]; linarith)

/-- **Turns with small support.** -/
theorem exists_supported_turn {n : ℕ} [NeZero n] (j : Fin n) (k : ℤ)
    {O : Set (ClosedOrientedManifold.sphere 2).carrier} (hO : O ∈ 𝓝 (standardPoint n j)) :
    ∃ (f : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n))
      (K : Set (ClosedOrientedManifold.sphere 2).carrier), IsCompact K ∧ K ⊆ O ∧
      Disjoint K ((standardSphere n).points : Set (standardSphere n).surface.carrier) ∧
      (∀ x ∉ K, f.1 x = x) ∧ Morphism.Isotopic (pointTurn n j k) f := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hπ := Real.pi_pos
  obtain ⟨B, hB, hBn, hBO⟩ := exists_cap_subset (standardPoint_val n j) hO
    (r := Real.pi / (2 * n)) (by positivity)
  have hBπ : B < Real.pi := hBn.trans_le (div_le_self hπ.le (by linarith))
  have hAB : Real.cos B < Real.cos (B / 2) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hBπ.le (by linarith)
  have hcos : ∀ {r : ℝ}, 0 < r → r < Real.pi → -1 < Real.cos r ∧ Real.cos r < 1 := fun h0 h =>
    ⟨Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h,
      Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h.le h0⟩
  have hA1 := (hcos (half_pos hB) (by linarith)).2
  have hk : Real.cos (2 * Real.pi * k) = 1 := by
    simpa [mul_comm] using Real.cos_int_mul_two_pi k
  set α := standardAngle n j with hα
  -- the heights of the other points lie below the cap
  have hne : ∀ l, l ≠ j → Real.cos (α - standardAngle n l) < Real.cos (Real.pi / (2 * n)) := by
    intro l hl
    have hn2 : (2 : ℝ) ≤ n := by
      exact_mod_cast (by have := Fin.val_ne_of_ne hl; omega : 2 ≤ n)
    refine (cos_standardAngle_sub_le hl.symm).trans_lt
      (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_)
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
    · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hBc : Real.cos (Real.pi / (2 * n)) < Real.cos B :=
    Real.cos_lt_cos_of_nonneg_of_le_pi hB.le (div_le_self hπ.le (by linarith)) hBn
  let g := Manifold.sphereEquatorTurn α (capAngle (B / 2) B (2 * Real.pi * k))
    (contDiff_capAngle _ _ _)
  let K : Set (ClosedOrientedManifold.sphere 2).carrier :=
    {x | ⟪Surface.equatorPoint α, x.1⟫ ∈ Icc (Real.cos B) (Real.cos (B / 2))}
  have hK : IsCompact K := (isClosed_Icc.preimage
    (continuous_const.inner continuous_subtype_val)).isCompact
  have hfix : ∀ x ∉ K, g x = x := by
    intro x hx
    refine Subtype.ext (Surface.equatorTurn_of_cos_eq_one ?_)
    rcases lt_or_ge ⟪Surface.equatorPoint α, x.1⟫ (Real.cos B) with h | h
    · rw [capAngle_of_ge hAB h.le, Real.cos_zero]
    · rw [capAngle_of_le hAB (not_le.1 fun h' => hx ⟨h, h'⟩).le, hk]
  have hpt : ∀ l, standardPoint n l ∉ K := by
    intro l hl
    have hl' : Real.cos (α - standardAngle n l) ∈ Icc (Real.cos B) (Real.cos (B / 2)) := by
      rw [← Surface.inner_equatorPoint, ← standardPoint_val n l]
      exact hl
    by_cases h : l = j
    · rw [h, ← hα, sub_self, Real.cos_zero] at hl'
      exact hA1.not_ge hl'.2
    · exact ((hne l h).trans hBc).not_ge hl'.1
  have hdisj : Disjoint K ((standardSphere n).points : Set (standardSphere n).surface.carrier) :=
    disjoint_left.2 fun x hx hxp => by
      obtain ⟨l, hl⟩ := (standardNumbering n).surjective ⟨x, hxp⟩
      obtain rfl : standardPoint n l = x := congrArg Subtype.val hl
      exact hpt l hx
  have : ConnectedSpace (standardSphere n).surface.carrier := isConnected_iff_connectedSpace.1
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  refine ⟨⟨g, isMarkedDiffeo_of_support (S := standardSphere n) g hK hdisj ⟨_, hpt j⟩ hfix⟩, K, hK,
    fun x hx => hBO x hx.1, hdisj, hfix, isotopic_of_turns α (contDiff_capAngle _ _ _)
      (contDiff_capAngle _ _ _) ?_ (fun l => ?_) (fun x => pointCap_val n j _ x)
      fun _ => rfl⟩
  · filter_upwards [ge_mem_nhds (hcos hB hBπ).1, ge_mem_nhds (hcos (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith : Real.pi / (2 * n) < Real.pi)).1]
      with t h1 h2
    rw [capAngle_of_ge hAB h1, capAngle_of_ge (cos_pointRadius n) h2]
    exact ⟨rfl, Real.cos_zero⟩
  · by_cases h : l = j
    · subst h
      rw [← hα, sub_self, Real.cos_zero]
      filter_upwards [le_mem_nhds hA1, le_mem_nhds (hcos (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith : Real.pi / (4 * n) < Real.pi)).2]
        with t h1 h2
      rw [capAngle_of_le hAB h1, capAngle_of_le (cos_pointRadius n) h2]
      exact ⟨rfl, hk⟩
    · filter_upwards [ge_mem_nhds ((hne l h).trans hBc), ge_mem_nhds (hne l h)] with t h1 h2
      rw [capAngle_of_ge hAB h1, capAngle_of_ge (cos_pointRadius n) h2]
      exact ⟨rfl, Real.cos_zero⟩

/-- **A standard sphere is a disc round one of its points glued to a standard sphere.** -/
theorem exists_pointDisc {m : ℕ} (j : Fin (m + 1)) :
    ∃ (c : Module.RaySpace (TangentSpace (𝓡 2)
          ((standardSphere (m + 1)).sumInl (standardSphere 2) (standardNumbering (m + 1) 0) :
            ((standardSphere (m + 1)).union (standardSphere 2)).surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2)
          ((standardSphere (m + 1)).sumInr (standardSphere 2) (standardNumbering 2 0) :
            ((standardSphere (m + 1)).union (standardSphere 2)).surface.carrier)))
      (G : ((standardSphere (m + 1)).union (standardSphere 2)).Glueing
        ((standardSphere (m + 1)).sumInl (standardSphere 2) (standardNumbering (m + 1) 0))
        ((standardSphere (m + 1)).sumInr (standardSphere 2) (standardNumbering 2 0)) c
        (standardSphere (m + 1))),
      G.collapse (standardPoint (m + 1) j) = Sum.inr (standardPoint 2 1) := by
  obtain ⟨c, hc⟩ := StandardSpheres.exists_isGlueingMap_pair (standardPoints (m + 1))
    (standardPoints (1 + 1)) (standardRay (m + 1)) (standardRay (1 + 1))
    (standardNumbering (m + 1) 0) (standardNumbering (1 + 1) 0)
  obtain ⟨G, -, hG⟩ :=
    StandardSpheres.exists_glueing_standardSphere_concat (m := m) (n := 1) 0 0 c hc
  obtain ⟨f, hf⟩ := exists_markedDiffeo_standardSphere (standardPoints (m + 1))
    (standardRay (m + 1)) ((_root_.Equiv.swap j (Fin.natAdd m (0 : Fin 1))).trans
      (standardNumbering (m + 1)))
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℤ
      (standardSphere (m + 1)).surface.carrier ℤ 1) := subsingleton_cohomology_standardSphere _
  obtain ⟨G', hG'⟩ := StandardSpheres.exists_glueing_of_markedDiffeo G f
  refine ⟨c, G', ?_⟩
  rw [← hf j]
  refine (hG' _).trans ?_
  rw [_root_.Equiv.trans_apply, _root_.Equiv.swap_apply_left]
  exact (hG 0).trans rfl

variable {Λ : Type} [LabelSet Λ] [Finite Λ]

/-- The tensor product of the identity and a multiple of it. -/
theorem tensorMap_eq_smul {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {f : M →ₗ[ℂ] M} {g : N →ₗ[ℂ] N} {t : ℂ} (hf : f = LinearMap.id) (hg : ∀ y, g y = t • y)
    (w : M ⊗[ℂ] N) : TensorProduct.map f g w = t • w := by
  rw [hf, show g = t • LinearMap.id from LinearMap.ext hg, TensorProduct.map_smul_right,
    TensorProduct.map_id]
  rfl

/-- **A mapping class of the sphere with two points acts by a factor of the label** of the second
one. -/
theorem exists_map_twoSphere (V : BordismB.ModularFunctor Λ)
    (s : Morphism.MarkedDiffeo (standardSphere 2) (standardSphere 2))
    (hs : ∀ x : (standardSphere 2).points, s.1 x = x) (a : Λ) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ (d : (standardSphere 2).points → Λ) (_ : d (standardNumbering 2 1) = a)
      (y : V.obj (Labeled.mk (standardSphere 2) d)), V.map (fixHom s hs d) y = t • y := by
  let d₀ : (standardSphere 2).points → Λ := (standardLabeled ![LabelSet.dual a, a]).label
  have h0 : d₀ (standardNumbering 2 0) = LabelSet.dual a := standardLabeled_label _ 0
  have h1 : d₀ (standardNumbering 2 1) = a := standardLabeled_label _ 1
  obtain ⟨v, coord, hv, hcoord⟩ := exists_line
    ((finrank_annulus (V := V) d₀).1 (by rw [h0, h1]))
  refine ⟨coord (V.map (fixHom s hs d₀) v), fun h => ?_, fun d hd y => ?_⟩
  · have hz : V.map (fixHom s hs d₀) v = 0 := by rw [hcoord (V.map _ v), h, zero_smul]
    have hv0 : v = 0 := (map_eq_zero_iff _ (bijective_map V (fixHom s hs d₀)).injective).1 hz
    rw [hv0, map_zero] at hv
    exact zero_ne_one hv
  by_cases hd0 : d (standardNumbering 2 0) = LabelSet.dual a
  · obtain rfl : d = d₀ := funext fun z => by
      obtain ⟨i, rfl⟩ := (standardNumbering 2).surjective z
      fin_cases i
      · exact hd0.trans h0.symm
      · exact hd.trans h1.symm
    conv_lhs => rw [hcoord y]
    refine ((V.map (fixHom s hs d₀)).hom.hom.map_smul (coord y) v).trans ?_
    refine (congrArg (coord y • ·) (hcoord _)).trans ((smul_comm (coord y) _ v).trans ?_)
    rw [← hcoord y]
    rfl
  · have : Subsingleton (V.obj (Labeled.mk (standardSphere 2) d)) :=
      Module.finrank_zero_iff.1 ((finrank_annulus d).2 (by rwa [hd]))
    exact Subsingleton.elim _ _

/-- **The twist at a point acts by a factor of its label.** -/
theorem exists_map_pointTurn (V : BordismB.ModularFunctor Λ) {n : ℕ} [NeZero n] (j : Fin n)
    (k : ℤ) :
    ∃ t : Λ → ℂ, (∀ a, t a ≠ 0) ∧
      ∀ (h : ∀ x : (standardSphere n).points, (pointTurn n j k).1 x = x)
        (l : (standardSphere n).points → Λ) (x : V.obj (Labeled.mk (standardSphere n) l)),
        V.map (fixHom (pointTurn n j k) h l) x = t (l (standardNumbering n j)) • x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨c, G, hG⟩ := exists_pointDisc j
  have hO : IsOpen ((range G.seam)ᶜ ∩ G.collapse ⁻¹' range Sum.inr) :=
    G.contMDiffOn_collapse.continuousOn.isOpen_inter_preimage
      G.isClosed_range_seam.isOpen_compl isOpen_range_inr
  have hmem : standardPoint (m + 1) j ∈ (range G.seam)ᶜ ∩ G.collapse ⁻¹' range Sum.inr :=
    ⟨fun hs => Sum.inr_ne_inl (hG.symm.trans ((G.mem_range_seam_iff _).1 hs)), _, hG.symm⟩
  obtain ⟨f, K, hK, hKO, hKp, hfix, hf⟩ := exists_supported_turn j k (hO.mem_nhds hmem)
  have : ConnectedSpace (standardSphere 2).surface.carrier := isConnected_iff_connectedSpace.1
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  obtain ⟨s, hs, hglue⟩ := exists_isGluedMorphism_of_support_right (standardNumbering 2 0) G f hK
    (disjoint_left.2 fun x hx => (hKO hx).1) hKp hfix (image_subset_iff.2 fun x hx => (hKO hx).2)
  choose t ht0 ht using exists_map_twoSphere V s hs
  refine ⟨t, ht0, fun h l x => ?_⟩
  have hff : ∀ x : (standardSphere (m + 1)).points, f.1 x = x := fun x =>
    hfix x.1 fun hx => disjoint_left.1 hKp hx x.2
  have hclass : fixHom (pointTurn (m + 1) j k) h l = fixHom f hff l :=
    Labeled.Hom.ext (Morphism.ext (Quot.sound hf) rfl)
  rw [hclass, ← sub_eq_zero]
  -- the labels of the two spheres
  let lab := G.label l (l (standardNumbering (m + 1) j))
  let A : Labeled Λ := Labeled.mk (standardSphere (m + 1)) fun x => lab (sumInl _ _ x)
  let B : Labeled Λ := Labeled.mk (standardSphere 2) fun x => lab (sumInr _ _ x)
  have hpair : IsPairLabelling (Z := Labeled.mk (standardSphere (m + 1)) l) (A := A) (B := B) G :=
    fun x => (congrArg (fun μ => G.label l μ x) (G.label_left _ _)).trans
      (congrFun (sumLabels_restrict lab) x).symm
  have hlab : B.label (standardNumbering 2 1) = l (standardNumbering (m + 1) j) :=
    G.label_collapse l _ (standardNumbering (m + 1) j) _ hG
  refine eq_zero_of_pairComponent hpair fun μ => ?_
  rw [map_sub, map_smul, sub_eq_zero]
  refine (pairComponent_natural (hpair.relabel μ) (hpair.relabel μ) (𝟙 _) (fixHom s hs _)
    (fixHom f hff l) rfl hglue x).trans ?_
  have hB : (relabel B (standardNumbering 2 0) (LabelSet.dual μ)).label (standardNumbering 2 1) =
      l (standardNumbering (m + 1) j) :=
    (relabel_label_of_ne _ _ _ fun e =>
      absurd ((standardNumbering 2).injective e) (by decide)).trans hlab
  exact tensorMap_eq_smul (by rw [V.map_id]; rfl) (ht _ _ hB) _

end LevelVacua
