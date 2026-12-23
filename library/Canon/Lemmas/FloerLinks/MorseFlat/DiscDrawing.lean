/-
Drawn links that keep the rims of round discs.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FloerLinks.Picture.Reparam
import Canon.Lemmas.FloerLinks.Picture.RimChart

/-!
# Drawings across the rim of a disc

Let the projection of a link meet disjoint rims of round discs transversally and have no crossing
on them.  After a change of the parameters the points on the rim are nodes of all fine polygons,
whose displacement onto the projection is then small beside the distances to the rims.  So the
link is drawn by a diagram whose segments lie on one side of each rim, placed by a chart that
fixes them.

## Main results

* `FloerLinks.MorseFlat.exists_nodeReparam`: the change of the parameters.
* `FloerLinks.MorseFlat.exists_draws_fitsRims`: the drawing.
* `FloerLinks.MorseFlat.exists_draws_fitsRim`: one disc without crossings.
-/

open Set FoamCat
open Diagram (SameParam IsCircleReparam polygonAngle polygonEdgeAt polygonLoop)
open FloerLinks.Picture
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Finitely many simple zeros of periodic functions become nodes after changes of the
parameters, which keep countably many parameters off all nodes. -/
theorem exists_nodeReparam {g : Fin n → ℝ → ℝ} (hg : ∀ i, Differentiable ℝ (g i))
    (hp : ∀ i, Function.Periodic (g i) (2 * Real.pi)) (hz : ∀ i a, g i a = 0 → deriv (g i) a ≠ 0)
    {D : Fin n → Set ℝ} (hD : ∀ i, (D i).Countable) (hDg : ∀ i, ∀ x ∈ D i, g i x ≠ 0) :
    ∃ φ : Fin n → ℝ → ℝ, (∀ i, IsCircleReparam (φ i)) ∧
      (∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, K ∣ N + 1 → ∀ i t, g i (φ i t) = 0 →
        ∃ z : ℤ, t = polygonAngle N z) ∧
      ∀ i, ∀ x ∈ D i, ∀ (N : ℕ) (z : ℤ), φ i (polygonAngle N z) ≠ x := by
  classical
  have hfin : ∀ i, {θ : ℝ | θ ∈ Ico 0 (2 * Real.pi) ∧ g i θ = 0}.Finite := fun i => by
    choose U hU hUs using fun x : ℝ =>
      (show ∃ U ∈ nhds x, ∀ y ∈ U, g i y = 0 → y = x by
        by_cases hx : g i x = 0
        · refine ⟨_, eventually_nhdsWithin_iff.1
            ((hg i x).hasDerivAt.eventually_ne (hz i x hx) (c := 0)), fun y hy h0 => ?_⟩
          exact not_not.1 fun hne => hy hne h0
        · exact ⟨_, (hg i).continuous.continuousAt.eventually_ne hx, fun y hy h0 => absurd h0 hy⟩)
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).elim_nhds_subcover U
      fun x _ => hU x
    refine t.finite_toSet.subset fun θ hθ => ?_
    obtain ⟨w, hw, hθw⟩ := mem_iUnion₂.1 (ht (Ico_subset_Icc_self hθ.1))
    exact hUs w θ hθw hθ.2 ▸ hw
  have hex : ∀ i, ∃ φ : ℝ → ℝ, IsCircleReparam φ ∧
      (∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, K ∣ N + 1 → ∀ t, g i (φ t) = 0 →
        ∃ z : ℤ, t = polygonAngle N z) ∧
      ∀ x ∈ D i, ∀ (N : ℕ) (z : ℤ), φ (polygonAngle N z) ≠ x := fun i => by
    let : Fintype {θ : ℝ | θ ∈ Ico 0 (2 * Real.pi) ∧ g i θ = 0} := (hfin i).fintype
    have hinj : ∀ a b : {θ : ℝ | θ ∈ Ico 0 (2 * Real.pi) ∧ g i θ = 0}, a ≠ b →
        ∀ z : ℤ, (a : ℝ) ≠ b + z * (2 * Real.pi) := fun a b hab z e => by
      obtain ⟨ha1, ha2⟩ := a.2.1
      obtain ⟨hb1, hb2⟩ := b.2.1
      rcases lt_trichotomy z 0 with h | rfl | h
      · have : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith [Real.pi_pos]
      · exact hab (Subtype.ext (by simpa using e))
      · have : (1 : ℝ) ≤ z := by exact_mod_cast h
        nlinarith [Real.pi_pos]
    obtain ⟨φ, hφ, hφd, hφp, ⟨K, hK, hnode⟩, hfree⟩ := exists_nodeParam
      (fun a : {θ : ℝ | θ ∈ Ico 0 (2 * Real.pi) ∧ g i θ = 0} => (a : ℝ))
      hinj (hD i) fun x hx a z e => hDg i x hx (by
        rw [e, (hp i).int_mul z]
        exact a.2.2)
    have hper : ∀ (q : ℤ) x, φ (x + q * (2 * Real.pi)) = φ x + q * (2 * Real.pi) := fun q x => by
      have : Function.Periodic (fun y => φ y - y) (2 * Real.pi) := fun y => by
        simp only [hφp]
        ring
      have h1 := this.int_mul q x
      linarith
    refine ⟨φ, ⟨hφ, hφp, hφd⟩, ⟨K, hK, fun N hN t ht => ?_⟩, hfree⟩
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 (φ t)
    have e := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 (φ t)
    rw [zsmul_eq_mul] at e
    rw [zero_add] at hmem
    set q := toIcoDiv Real.two_pi_pos 0 (φ t)
    obtain ⟨z, hz'⟩ := hnode N hN ⟨toIcoMod Real.two_pi_pos 0 (φ t), hmem, by
      rw [← e, (hp i).sub_int_mul_eq q, ht]⟩
    refine ⟨z + q * ((N : ℤ) + 1), (strictMono_of_deriv_pos hφd).injective ?_⟩
    push_cast
    rw [Diagram.polygonAngle_add_int_mul, hper, hz']
    show φ t = toIcoMod Real.two_pi_pos 0 (φ t) + q * (2 * Real.pi)
    linarith
  choose φ hφ hK hfree using hex
  choose K hK hnode using hK
  exact ⟨φ, hφ, ⟨∏ i, K i, Finset.prod_pos fun i _ => hK i, fun N hN i =>
    hnode i N ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hN)⟩, hfree⟩

/-- **Drawing across rims.**  A link whose projection meets finitely many disjoint rims of round
discs transversally, away from its crossings, is drawn by a diagram with each segment on one side
of each rim and the quadrilateral of each crossing off every rim, placed by a chart that fixes the
rims. -/
theorem exists_draws_fitsRims {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) {ι : Type}
    [Finite ι] {c : ι → ℝ × ℝ} {r : ι → ℝ} (hr : ∀ l, 0 < r l)
    (hdisj : ∀ l l', l ≠ l' →
      Disjoint (frontier (roundDisc (c l) (r l))) (frontier (roundDisc (c l') (r l'))))
    (htrans : ∀ l i θ, (L i θ 0 - (c l).1) ^ 2 + (L i θ 1 - (c l).2) ^ 2 = r l ^ 2 →
      deriv (fun t => (L i t 0 - (c l).1) ^ 2 + (L i t 1 - (c l).2) ^ 2) θ ≠ 0)
    (hcross : ∀ l i j s t, planeProj (L i s) = planeProj (L j t) →
      planeProj (L i s) ∈ frontier (roundDisc (c l) (r l)) → L i s = L j t) :
    ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L h ∧
      ∀ l, EqOn h id (frontier (roundDisc (c l) (r l))) ∧
        h '' roundDisc (c l) (r l) = roundDisc (c l) (r l) ∧
        h '' interior (roundDisc (c l) (r l)) = interior (roundDisc (c l) (r l)) ∧
        (∀ e, InDisc D (roundDisc (c l) (r l)) e ∨
          segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc (c l) (r l)) = ∅) ∧
        ∀ x, convexHull ℝ (corners D x) ⊆ interior (roundDisc (c l) (r l)) ∨
          Disjoint (convexHull ℝ (corners D x)) (roundDisc (c l) (r l)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  set U : ι → Set (ℝ × ℝ) := fun l => roundDisc (c l) (r l)
  have hf : IsGeneric (P.toFun) :=
    ⟨fun i => (P.contDiff' i).of_le (by exact_mod_cast le_top), P.periodic', P.deriv_ne_zero',
      fun i j s t h => P.transversal' i j s t h.1 h.2, P.no_triple'⟩
  have hpp : ∀ i, ContDiff ℝ ∞ fun t => planeProj (L i t) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (L.contDiff i)).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (L.contDiff i))
  set g : ι → Fin n → ℝ → ℝ := fun l i t => discFun (c l) (r l) (planeProj (L i t)) with hgdef
  have hgd : ∀ l i, Differentiable ℝ (g l i) := fun l i => by
    have hd : ContDiff ℝ ∞ (discFun (c l) (r l)) := by
      unfold discFun
      fun_prop
    exact (hd.comp (hpp i)).differentiable (by simp)
  have hgp : ∀ l i, Function.Periodic (g l i) (2 * Real.pi) := fun l i t => by
    simp only [hgdef, L.periodic i t]
  have hgz : ∀ l i a, g l i a = 0 → deriv (g l i) a ≠ 0 := fun l i a ha => by
    rw [show g l i = fun t => (L i t 0 - (c l).1) ^ 2 + (L i t 1 - (c l).2) ^ 2 - r l ^ 2 from rfl,
      deriv_sub_const]
    exact htrans l i a (sub_eq_zero.1 ha)
  have hgone : ∀ l l' i a, g l i a = 0 → g l' i a = 0 → l' = l := fun l l' i a h h' =>
    by_contra fun hne => disjoint_left.1 (hdisj _ _ hne)
      ((mem_frontier_iff_discFun (hr l').ne').2 h') ((mem_frontier_iff_discFun (hr l).ne').2 h)
  have hgdouble : ∀ l i j s t, IsDoublePair P.toFun i j s t → g l i s ≠ 0 :=
    fun l i j s t h h0 => by
    obtain ⟨h1, h2⟩ := h
    rw [hP.1, hP.1] at h1
    have he : planeProj (L i s) = planeProj (L j t) := congrArg (fun w => (w 0, w 1)) h1
    obtain ⟨e, z, hz⟩ := L.injective
      (hcross l i j s t he ((mem_frontier_iff_discFun (hr l).ne').2 h0))
    exact h2 ⟨e, z, by linarith⟩
  have hDc : ∀ i, {x | ∃ j t, IsDoublePair P.toFun i j x t}.Countable := fun i => by
    refine (countable_doubleParams hf).mono ?_
    rintro x ⟨j, t, h⟩
    exact ⟨i, j, t, h⟩
  obtain ⟨φ, hφ, ⟨K, hK, hnode⟩, hfree⟩ := exists_nodeReparam (g := fun i => fun t => ∏ l, g l i t)
    (fun i => Differentiable.fun_finsetProd fun l _ => hgd l i)
    (fun i t => Finset.prod_congr rfl fun l _ => hgp l i t) (fun i a ha => by
      obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 ha
      rw [(HasDerivAt.fun_finsetProd fun l _ => (hgd l i a).hasDerivAt).deriv,
        Finset.sum_eq_single l (fun l' _ hne => by
          rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ l⟩) hl,
            zero_smul]) (by simp), smul_eq_mul]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun l' hl' h0 => ?_) (hgz l i a hl)
      exact (Finset.ne_of_mem_erase hl') (hgone l l' i a hl h0))
    (D := fun i => {x | ∃ j t, IsDoublePair P.toFun i j x t}) hDc
    fun i x ⟨j, t, h⟩ => Finset.prod_ne_zero_iff.2 fun l _ => hgdouble l i j x t h
  have hφsmooth : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => (hφ i).1
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => L i (φ i t)
  set G : ι → Fin n → ℝ → ℝ := fun l i t => g l i (φ i t)
  have hγp : ∀ i, Function.Periodic (γ i) (2 * Real.pi) := fun i t => by
    simp only [γ, (hφ i).2.1, L.periodic i _]
  have hGc : ∀ l i, Continuous (G l i) := fun l i =>
    (hgd l i).continuous.comp (hφsmooth i).continuous
  have hGp : ∀ l i, Function.Periodic (G l i) (2 * Real.pi) := fun l i t =>
    congrArg (fun x => discFun (c l) (r l) (planeProj x)) (hγp i t)
  have hGzero : ∀ l i t, G l i t = 0 → ∏ l', g l' i (φ i t) = 0 := fun l i t h =>
    Finset.prod_eq_zero (Finset.mem_univ l) h
  have hshadow : shadowCurves γ = fun i t => P.toFun i (φ i t) := by
    funext i t
    exact (hP.1 i (φ i t)).symm
  have hgen : IsGeneric (shadowCurves γ) := hshadow ▸ isGeneric_reparam hf hφ
  -- the bound at the zeros
  choose κ' hκ' hκb using fun p : ι × Fin n => exists_zeroBound (g := G p.1 p.2)
    ((hgd p.1 p.2).comp ((hφsmooth p.2).differentiable (by simp))) Real.two_pi_pos (hGp p.1 p.2)
    fun a ha => by
      rw [show G p.1 p.2 = g p.1 p.2 ∘ φ p.2 from rfl, deriv_comp a (hgd p.1 p.2 _)
        ((hφsmooth p.2).differentiable (by simp) a)]
      exact mul_ne_zero (hgz p.1 p.2 _ ha) ((hφ p.2).2.2 a).ne'
  obtain ⟨κ, hκ, hκle⟩ := Knot.exists_pos_forall_le_of_finite κ' hκ'
  -- the size of the curves
  obtain ⟨C, hC, hCb⟩ : ∃ C > 0, ∀ l i t,
      (∀ z ∈ U l, |G l i t - discFun (c l) (r l) z| ≤ C * ‖planeProj (γ i t) - z‖) ∧
      (G l i t ≤ 0 → ∀ y, ‖planeProj (γ i t) - y‖ ≤ 1 →
        |discFun (c l) (r l) y - G l i t| ≤ C * ‖planeProj (γ i t) - y‖) := by
    have hcpt : IsCompact (⋃ i, (fun t => planeProj (L i t)) '' Icc 0 (2 * Real.pi)) :=
      isCompact_iUnion fun i => isCompact_Icc.image (hpp i).continuous
    choose R hR hb using fun l =>
      (hcpt.image (f := fun p => p - c l) (by fun_prop)).isBounded.exists_pos_norm_le
    have hb' : ∀ l i t, ‖planeProj (γ i t) - c l‖ ≤ R l := fun l i t => by
      obtain ⟨u, hu, he⟩ := (L.periodic i).exists_mem_Ico₀ Real.two_pi_pos (φ i t)
      refine hb l _ ⟨_, mem_iUnion.2 ⟨i, u, Ico_subset_Icc_self hu, rfl⟩, ?_⟩
      simp only [γ, he]
    have hpos : ∀ l, 0 ≤ 2 * (R l + 1 + r l) := fun l => by linarith [hR l, hr l]
    have hle : ∀ l, 2 * (R l + 1 + r l) ≤ 1 + ∑ l', 2 * (R l' + 1 + r l') := fun l => by
      linarith [Finset.single_le_sum (fun l' _ => hpos l') (Finset.mem_univ l)]
    refine ⟨1 + ∑ l, 2 * (R l + 1 + r l),
      by linarith [Finset.sum_nonneg (s := Finset.univ) fun l _ => hpos l],
      fun l i t => ⟨fun z hz => ?_, fun hG y hy => ?_⟩⟩
    · exact (abs_discFun_sub_le (hr l).le ((hb' l i t).trans (by linarith)) hz).trans
        (mul_le_mul_of_nonneg_right (hle l) (norm_nonneg _))
    · rw [norm_sub_rev] at hy ⊢
      exact (abs_discFun_sub_le (hr l).le ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (by linarith [hb' l i t] : ‖y - planeProj (γ i t)‖ + ‖planeProj (γ i t) - c l‖ ≤ R l + 1))
        (mem_roundDisc_iff_discFun.2 hG)).trans
        (mul_le_mul_of_nonneg_right (hle l) (norm_nonneg _))
  -- the crossings are away
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ l i j s t, IsDoublePair (shadowCurves γ) i j s t →
      η ≤ |G l i s| := by
    have hS := finite_doubleParams hgen
    let : Fintype {s : ℝ | s ∈ Icc 0 (2 * Real.pi) ∧
      ∃ i j t, IsDoublePair (shadowCurves γ) i j s t} := hS.fintype
    obtain ⟨η, hη, hle⟩ := Knot.exists_pos_forall_le_of_finite
      (fun p : ι × Fin n × {s : ℝ | s ∈ Icc 0 (2 * Real.pi) ∧
        ∃ i j t, IsDoublePair (shadowCurves γ) i j s t} =>
          if G p.1 p.2.1 p.2.2 ≠ 0 then |G p.1 p.2.1 p.2.2| else 1)
      fun p => by split_ifs with h; exacts [abs_pos.2 h, one_pos]
    refine ⟨η, hη, fun l i j s t h => ?_⟩
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    have e := self_sub_toIcoDiv_zsmul Real.two_pi_pos 0 s
    rw [zsmul_eq_mul] at e
    rw [zero_add] at hmem
    set q := toIcoDiv Real.two_pi_pos 0 s
    have hd' := h.add_periods hgen (-q) 0
    rw [show s + ((-q : ℤ) : ℝ) * (2 * Real.pi) = toIcoMod Real.two_pi_pos 0 s by
      push_cast; linarith] at hd'
    have hne : G l i (toIcoMod Real.two_pi_pos 0 s) ≠ 0 := by
      obtain ⟨h1, h2⟩ := hd'
      rw [hshadow] at h1
      exact hgdouble l i j _ _ ⟨h1, fun e' => h2 ((Diagram.sameParam_reparam_iff hφ).1 e')⟩
    have := hle (l, i, ⟨_, Ico_subset_Icc_self hmem, i, j, _, hd'⟩)
    rw [if_pos hne] at this
    exact this.trans_eq (congrArg abs
      ((congrArg (G l i) e.symm).trans ((hGp l i).sub_int_mul_eq q)))
  choose δ' hδ' hδb using fun p : ι × Fin n =>
    Knot.exists_forall_norm_sub_le_of_periodic (hGc p.1 p.2) (hGp p.1 p.2) (half_pos hη)
  obtain ⟨d, hd, hdle⟩ := Knot.exists_pos_forall_le_of_finite δ' hδ'
  -- fine polygons
  set μ : ℝ := 1 / (3 * C)
  have hμ : 0 < μ := by positivity
  obtain ⟨m, M, δ, ε, ρ, cT, N₀, hεe, -, hT⟩ := exists_forall_isTight (γ := γ) hgen
    (fun i => ((L.contDiff i).comp (hφsmooth i)).of_le (by exact_mod_cast le_top)) hγp
    (fun i j s t h => by
      obtain ⟨e, z, hz⟩ := L.injective h
      exact (Diagram.sameParam_reparam_iff hφ).1 ⟨e, z, by linarith⟩)
    (lt_min one_pos (by positivity : 0 < μ * κ / 2))
  have hT' : ∀ N, N₀ ≤ N → IsTight γ (tightVertices γ N) m M δ ε ρ cT := fun N hN =>
    hT N hN fun i j s t h z e => by
      obtain ⟨h1, h2⟩ := h
      rw [hshadow] at h1
      exact hfree i (φ i s)
        ⟨j, φ j t, h1, fun e' => h2 ((Diagram.sameParam_reparam_iff hφ).1 e')⟩ N z
        (congrArg (φ i) e.symm)
  have hρ : 0 < ρ := (step_pos N₀).trans_le (hT' N₀ le_rfl).step_le
  obtain ⟨b, hb, hb1, hb2, hb3, hb4, hb5⟩ : ∃ b > 0, b ≤ μ * κ ∧ b ≤ μ * κ * ρ ∧ b < d ∧
      C * ((|M| + 1) * b) < η ∧ (|M| + 1) * b ≤ 1 := by
    refine ⟨min (μ * κ) (min (μ * κ * ρ) (min (d / 2)
      (min (η / (2 * C * (|M| + 1))) (1 / (|M| + 1))))),
      lt_min (by positivity) (lt_min (by positivity) (lt_min (half_pos hd)
        (lt_min (by positivity) (by positivity)))),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans_lt
        (half_lt_self hd), ?_, ?_⟩
    · have := ((min_le_right (μ * κ) _).trans (min_le_right (μ * κ * ρ) _)).trans
        ((min_le_right (d / 2) _).trans (min_le_left (η / (2 * C * (|M| + 1))) (1 / (|M| + 1))))
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    · have := ((min_le_right (μ * κ) _).trans (min_le_right (μ * κ * ρ) _)).trans
        ((min_le_right (d / 2) _).trans (min_le_right (η / (2 * C * (|M| + 1))) (1 / (|M| + 1))))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * Real.pi / b)
  set N := K * (N₀ + N₁ + 1) - 1
  have hKN : N + 1 = K * (N₀ + N₁ + 1) := Nat.sub_add_cancel (Nat.mul_pos hK (Nat.succ_pos _))
  have hNle : N₀ + N₁ ≤ N := by nlinarith
  have hstep : step N < b := by
    rw [step, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hb] at hN₁
    have : (N₁ : ℝ) ≤ N := by exact_mod_cast (Nat.le_add_left N₁ N₀).trans hNle
    nlinarith
  have T := hT' N ((Nat.le_add_right N₀ N₁).trans hNle)
  set v := tightVertices γ N
  have hε : ε ≤ 1 ∧ 2 * ε ≤ μ * κ :=
    ⟨hεe.trans (min_le_left _ _), by linarith [hεe.trans (min_le_right _ _)]⟩
  -- exact at the rims
  have hexact : ∀ l i (z : ℤ), G l i (polygonAngle N z) = 0 →
      polygonShadows v i (polygonAngle N z) = shadowCurves γ i (polygonAngle N z) :=
      fun l i z hz => by
    show Diagram.vertProj (polygonLoop (v i) (polygonAngle N z)) = Diagram.vertProj (γ i _)
    congr 1
    rw [Diagram.polygonLoop_polygonAngle, Diagram.polygonRun_of_floor_le (v i) (z : ℝ)
      (by rw [Int.floor_intCast]) (by rw [Int.floor_intCast]; linarith), Int.floor_intCast,
      sub_self, AffineMap.lineMap_apply_zero]
    have hsame := sample_polygonEdgeAt (hγp i) N (z : ℝ)
    rw [Int.floor_intCast] at hsame
    refine (tightVertices_of_far fun s hs q => not_lt.1 fun hlt => ?_).trans hsame
    obtain ⟨j, t, hst⟩ := hs
    have h1 := hηb l i j _ _ (hst.add_periods hgen q 0)
    have h2 := hδb (l, i) (polygonAngle N (polygonEdgeAt N (z : ℝ) : ℕ)) (s + q * (2 * Real.pi))
      (hlt.trans (hstep.trans (hb3.trans_le (hdle (l, i)))))
    have h3 : G l i (polygonAngle N (polygonEdgeAt N (z : ℝ) : ℕ)) = 0 :=
      (congrArg (fun x => discFun (c l) (r l) (planeProj x)) hsame).trans hz
    rw [h3, sub_zero, Real.norm_eq_abs] at h2
    linarith
  -- small displacements
  have hclose : ∀ l i θ, ‖shadowCurves γ i θ - polygonShadows v i θ‖ ≤ μ * |G l i θ| :=
      fun l i θ => by
    have hεs : ε * step N ≤ b :=
      ((mul_le_of_le_one_left (step_pos N).le hε.1).trans hstep.le)
    have hκli := hκle (l, i)
    rcases hκb (l, i) θ with h1 | ⟨a, ha, h1⟩
    · rw [norm_sub_rev]
      refine (((T.fine i).close θ).trans (hεs.trans hb1)).trans ?_
      exact mul_le_mul_of_nonneg_left (hκli.trans h1) hμ.le
    rcases le_or_gt |θ - a| ρ with hθ | hθ
    · obtain ⟨z, rfl⟩ := hnode N ⟨N₀ + N₁ + 1, hKN⟩ i a (hGzero l i a ha)
      have h0 : |polygonAngle N z - polygonAngle N z| ≤ ρ := by simpa using hρ.le
      have a1 := (T.smooth i).secant _ _ θ h0 hθ
      have a2 := (T.fine i).secant _ _ θ h0 hθ
      rw [hexact l i z ha] at a2
      calc ‖shadowCurves γ i θ - polygonShadows v i θ‖
          = ‖(shadowCurves γ i θ - shadowCurves γ i (polygonAngle N z) -
              (θ - polygonAngle N z) • deriv (shadowCurves γ i) (polygonAngle N z)) -
              (polygonShadows v i θ - shadowCurves γ i (polygonAngle N z) -
              (θ - polygonAngle N z) • deriv (shadowCurves γ i) (polygonAngle N z))‖ := by
            congr 1
            abel
        _ ≤ 2 * ε * |θ - polygonAngle N z| := (norm_sub_le _ _).trans (by linarith)
        _ ≤ μ * κ * |θ - polygonAngle N z| := mul_le_mul_of_nonneg_right hε.2 (abs_nonneg _)
        _ ≤ μ * |G l i θ| := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right hκli (abs_nonneg _)).trans h1) hμ.le
    · rw [norm_sub_rev]
      refine (((T.fine i).close θ).trans (hεs.trans hb2)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul hκli hθ.le hρ.le (hκ' (l, i)).le).trans h1) hμ.le
  -- the chart
  set F : Fin n × ℝ → ℝ × ℝ := fun a => toPlane (shadowCurves γ a.1 a.2)
  set Q : Fin n × ℝ → ℝ × ℝ := fun a => toPlane (polygonShadows v a.1 a.2)
  set Z : Set (ℝ × ℝ) := ⋃ l, frontier (U l)
  have hrim : ∀ a, ∀ z ∈ Z, ‖F a - Q a‖ ≤ 1 / 2 * ‖Q a - z‖ := fun a z hz => by
    obtain ⟨l, hz⟩ := mem_iUnion.1 hz
    have h1 : ‖F a - Q a‖ ≤ μ * |G l a.1 a.2| := by
      simp only [F, Q, ← map_sub]
      exact (norm_toPlane_le _).trans (hclose l a.1 a.2)
    have h2 := (hCb l a.1 a.2).1 z ((isCompact_roundDisc _ _).isClosed.frontier_subset hz)
    rw [(mem_frontier_iff_discFun (hr l).ne').1 hz, sub_zero] at h2
    have h3 : ‖F a - z‖ ≤ ‖F a - Q a‖ + ‖Q a - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : μ * |G l a.1 a.2| ≤ μ * (C * (‖F a - Q a‖ + ‖Q a - z‖)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC.le)) hμ.le
    have h5 : μ * C = 1 / 3 := by simp only [μ]; field_simp
    rw [← mul_assoc, h5] at h4
    linarith
  obtain ⟨u, hu, huq⟩ := exists_displacement (K := 1 / 2)
    (Sum.elim Q ((↑) : Z → ℝ × ℝ)) (Sum.elim F (↑)) (by
      push_cast
      rintro (a | z) (b | w) <;> simp only [Sum.elim_inl, Sum.elim_inr, sub_self, sub_zero,
        zero_sub, norm_neg, norm_zero]
      · simp only [F, Q, ← map_sub]
        linarith [(norm_toPlane_le _).trans (T.displacement_le a.1 b.1 a.2 b.2),
          norm_le_two_mul_norm_toPlane (polygonShadows v a.1 a.2 - polygonShadows v b.1 b.2)]
      · exact hrim a w w.2
      · rw [norm_sub_rev (z : ℝ × ℝ)]
        exact hrim b z z.2
      · positivity)
  obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_of_lipschitz hu (by norm_num)
  have hu0 : ∀ l, ∀ z ∈ frontier (U l), u z = 0 := fun l z hz => by
    simpa using huq (Sum.inr ⟨z, mem_iUnion.2 ⟨l, hz⟩⟩)
  have hval : ∀ i θ, ψ.toFun 1 (toPlane (polygonShadows v i θ)) = planeProj (γ i θ) := fun i θ => by
    rw [hψ, show toPlane (polygonShadows v i θ) = Sum.elim Q _ (Sum.inl (i, θ)) from rfl, huq,
      add_sub_cancel]
    rfl
  have hmem : ∀ l x, (ψ.toFun 1 x ∈ U l ↔ x ∈ U l) ∧
      (ψ.toFun 1 x ∈ interior (U l) ↔ x ∈ interior (U l)) := fun l x => by
    rw [hψ]
    exact add_mem_iff (isCompact_roundDisc _ _).isClosed hu (by norm_num) (hu0 l) x
  have himage : ∀ S : Set (ℝ × ℝ), (∀ x, ψ.toFun 1 x ∈ S ↔ x ∈ S) → ψ.toFun 1 '' S = S := by
    intro S hS
    ext y
    obtain ⟨x, rfl⟩ := (ψ.toFun 1).surjective y
    rw [(ψ.toFun 1).injective.mem_set_image, hS]
  refine ⟨_, ψ.toFun 1, T.isDrawable.drawing_uncoloured, T.isDrawable.drawing_apart,
    T.draws hP (τ := φ) (fun i => (hφsmooth i).continuous)
      (fun i => strictMono_of_deriv_pos (hφ i).2.2) (fun i => (hφ i).2.1) ψ hval,
    fun l => ⟨fun z hz => by rw [hψ, hu0 l z hz, add_zero, id], himage _ fun x => (hmem l x).1,
      himage _ fun x => (hmem l x).2, fun e => ?_, fun x => ?_⟩⟩
  · set E := IsDrawable.edgeAt (fun _ : Fin n => N) e
    set S : ℝ → ℝ := fun s => G l E.1 (angleOf (E, s))
    have hline : ∀ s ∈ Icc (0 : ℝ) 1, S s = discFun (c l) (r l) (ψ.toFun 1
        (AffineMap.lineMap (T.isDrawable.drawing.tail e) (T.isDrawable.drawing.head e) s)) :=
      fun s hs => by
      rw [show AffineMap.lineMap (T.isDrawable.drawing.tail e) (T.isDrawable.drawing.head e) s =
          toPlane (polygonShadows v E.1 (angleOf (E, s))) by
        rw [← polygonShadow_polygonPoint E hs, shadow_polygonPoint]
        rfl, hval]
    have hSc : Continuous S := (hGc l E.1).comp (by simp only [angleOf_eq]; fun_prop)
    have hne : ∀ s ∈ Ioo (0 : ℝ) 1, S s ≠ 0 := fun s hs h0 => by
      obtain ⟨z, hz⟩ := hnode N ⟨N₀ + N₁ + 1, hKN⟩ E.1 _ (hGzero l _ _ h0)
      have e1 : ((E.2 : ℕ) : ℝ) + s = z := (Diagram.polygonAngle_strictMono N).injective hz
      have h1 : ((E.2 : ℕ) : ℤ) < z := by
        exact_mod_cast (show ((E.2 : ℕ) : ℝ) < z by linarith [hs.1])
      have h2 : z < ((E.2 : ℕ) : ℤ) + 1 := by
        exact_mod_cast (show (z : ℝ) < ((E.2 : ℕ) : ℝ) + 1 by linarith [hs.2])
      omega
    by_cases hneg : ∃ s₀ ∈ Ioo (0 : ℝ) 1, S s₀ < 0
    · obtain ⟨s₀, hs₀, hlt⟩ := hneg
      have hall : Icc (0 : ℝ) 1 ⊆ {s | S s ≤ 0} := by
        rw [← closure_Ioo zero_ne_one]
        refine closure_minimal (fun s hs => show S s ≤ 0 from not_lt.1 fun hpos => ?_)
          (isClosed_le hSc continuous_const)
        obtain ⟨x, hx, h0⟩ := isPreconnected_Ioo.intermediate_value₂ hs₀ hs hSc.continuousOn
          continuousOn_const hlt.le hpos.le
        exact hne x hx h0
      have hin : ∀ s ∈ Icc (0 : ℝ) 1,
          AffineMap.lineMap (T.isDrawable.drawing.tail e) (T.isDrawable.drawing.head e) s ∈ U l :=
        fun s hs => (hmem l _).1.1 (mem_roundDisc_iff_discFun.2 (hline s hs ▸ hall hs))
      refine Or.inl ⟨?_, ?_⟩
      · simpa using hin 0 ⟨le_rfl, zero_le_one⟩
      · simpa using hin 1 ⟨zero_le_one, le_rfl⟩
    · push Not at hneg
      have hall : Icc (0 : ℝ) 1 ⊆ {s | 0 ≤ S s} := by
        rw [← closure_Ioo zero_ne_one]
        exact closure_minimal hneg (isClosed_le continuous_const hSc)
      refine Or.inr (eq_empty_iff_forall_notMem.2 fun y ⟨hy, hyi⟩ => ?_)
      rw [segment_eq_image_lineMap] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have h1 := (mem_interior_iff_discFun (hr l).ne').1 ((hmem l _).2.2 hyi)
      rw [← hline s hs] at h1
      exact h1.not_ge (hall hs)
  · obtain ⟨s, s', hov, -⟩ := T.isDrawable.crossing_spec x
    set ex := IsDrawable.edgeAt (fun _ : Fin n => N) (T.isDrawable.drawing.overEdge x) with hex
    set ey := IsDrawable.edgeAt (fun _ : Fin n => N) (T.isDrawable.drawing.underEdge x) with hey
    have hcorners : corners T.isDrawable.drawing x = {shadowStart v ex,
        shadowStart v (nextEdge ex), shadowStart v ey, shadowStart v (nextEdge ey)} := rfl
    rw [hcorners]
    have h1 := hηb l _ _ _ _ (T.isDoublePair_of_overlap (p := (ex, s)) (q := (ey, s')) hov)
    have hnear : ∀ w ∈ crossingHull v ex ey,
        ‖planeProj (γ ex.1 (angleOf (ex, s))) - w‖ ≤ (|M| + 1) * b := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := T.crossingHull_subset_ball (p := (ex, s)) (q := (ey, s')) hov hy
      rw [show planeProj (γ ex.1 (angleOf (ex, s))) =
        toPlane (shadowCurves γ ex.1 (angleOf (ex, s))) from rfl, ← map_sub]
      refine (norm_toPlane_le _).trans ?_
      rw [norm_sub_rev]
      refine (mem_closedBall_iff_norm.1 hw).trans ?_
      exact mul_le_mul (add_le_add (le_abs_self M) hε.1) hstep.le (step_pos N).le (by positivity)
    rcases le_total (G l ex.1 (angleOf (ex, s))) 0 with hin | hout
    · refine Or.inl fun y hy => (mem_interior_iff_discFun (hr l).ne').2 ?_
      have h2 := (hCb l ex.1 (angleOf (ex, s))).2 hin y ((hnear y hy).trans hb5)
      rw [abs_of_nonpos hin] at h1
      linarith [le_abs_self (discFun (c l) (r l) y - G l ex.1 (angleOf (ex, s))),
        mul_le_mul_of_nonneg_left (hnear y hy) hC.le]
    · refine Or.inr (disjoint_left.2 fun y hy hyU => ?_)
      have h2 := (hCb l ex.1 (angleOf (ex, s))).1 y hyU
      have h4 := mem_roundDisc_iff_discFun.1 hyU
      rw [abs_of_nonneg hout] at h1
      linarith [le_abs_self (G l ex.1 (angleOf (ex, s)) - discFun (c l) (r l) y),
        mul_le_mul_of_nonneg_left (hnear y hy) hC.le]

/-- **Drawing across a rim.**  A link whose projection meets the rim of a round disc transversally
and has no crossing in the disc is drawn by a diagram with each segment on one side of the rim and
all quadrilaterals of crossings outside, placed by a chart that fixes the rim. -/
theorem exists_draws_fitsRim {P : Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L) {c : ℝ × ℝ}
    {r : ℝ} (hr : 0 < r)
    (htrans : ∀ i θ, (L i θ 0 - c.1) ^ 2 + (L i θ 1 - c.2) ^ 2 = r ^ 2 →
      deriv (fun t => (L i t 0 - c.1) ^ 2 + (L i t 1 - c.2) ^ 2) θ ≠ 0)
    (hcross : ∀ i j s t, planeProj (L i s) = planeProj (L j t) →
      planeProj (L i s) ∈ roundDisc c r → L i s = L j t) :
    ∃ (D : GlFoam.DrawnDiagram) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      D.IsUncoloured ∧ CrossingsApart D ∧ Draws D L h ∧
      EqOn h id (frontier (roundDisc c r)) ∧
      h '' roundDisc c r = roundDisc c r ∧
      h '' interior (roundDisc c r) = interior (roundDisc c r) ∧
      (∀ e, InDisc D (roundDisc c r) e ∨
        segment ℝ (D.tail e) (D.head e) ∩ interior (roundDisc c r) = ∅) ∧
      ∀ x, Disjoint (convexHull ℝ (corners D x)) (roundDisc c r) := by
  obtain ⟨D, h, hD, hA, hdraw, hl⟩ := exists_draws_fitsRims hP (ι := Unit) (c := fun _ => c)
    (r := fun _ => r) (fun _ => hr) (fun _ _ hne => absurd rfl hne) (fun _ => htrans)
    fun _ i j s t e hf =>
      hcross i j s t e ((isCompact_roundDisc c r).isClosed.frontier_subset hf)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hl ()
  refine ⟨D, h, hD, hA, hdraw, h1, h2, h3, h4, fun x => (h5 x).resolve_left fun hsub => ?_⟩
  obtain ⟨-, -, comp, u, hu, -, -, hover⟩ := hdraw
  obtain ⟨-, y, hy, hy'⟩ := D.crosses x
  rw [openSegment_eq_image_lineMap] at hy hy'
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨s', hs', he⟩ := hy'
  have e1 := (hu (D.overEdge x)).2.2 s (Ioo_subset_Icc_self hs)
  have e2 := (hu (D.underEdge x)).2.2 s' (Ioo_subset_Icc_self hs')
  have hlt := hover x s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') he.symm
  have hmem : AffineMap.lineMap (D.tail (D.overEdge x)) (D.head (D.overEdge x)) s ∈
      roundDisc c r := by
    refine interior_subset (hsub ?_)
    exact segment_subset_convexHull
      (show D.tail (D.overEdge x) ∈ corners D x by simp [corners])
      (show D.head (D.overEdge x) ∈ corners D x by simp [corners])
      (openSegment_subset_segment ℝ _ _ (by
        rw [openSegment_eq_image_lineMap]
        exact ⟨s, hs, rfl⟩))
  rw [he, ← e1] at e2
  exact hlt.ne (congrArg (fun w => w 2) (hcross _ _ _ _ e2 (by
    rw [e2, e1, ← h2]
    exact ⟨_, hmem, rfl⟩)))

end FloerLinks.MorseFlat

end
