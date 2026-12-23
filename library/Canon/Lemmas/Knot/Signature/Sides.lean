/-
Two Seifert surfaces of a knot that meet in the knot only cut space into two sides.
-/
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.MeridianCrossing
import Canon.Lemmas.Knot.SeifertComplementConnected
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Knot.Signature.DisjointSurfaces
import Mathlib.Topology.Subpath

/-!
# The two sides of a pair of Seifert surfaces

Let the Seifert surfaces `F`, `F'` of a knot `K` meet in the knot only.  The linking number with
`K` has a potential on the complement of each of them, and the difference `d` of the two
potentials is locally constant off both.  It takes one value on each side of `F`; the two differ,
as the linking number is not trivial, and likewise for `F'`.  As the complement of a surface is
connected these are the same two values, and they cut space into two sides.  A meridian that
crosses a surface once along its normal has the same linking number for both surfaces, so the
normals point to opposite sides.  So the surfaces have the same signature.

## Main results

* `Knot.exists_crossing_jump`.
* `Knot.exists_sides_of_inter_eq_carrier`.
* `Knot.signature_eq_of_inter_eq_carrier`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set unitInterval

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [CommGroup H]

/-- A multiplicative, homotopy invariant function on paths that is near each point the quotient
of the values of a function at the end points is so on every path. -/
theorem eq_inv_mul_of_locally {Λ : ∀ a b : X, Path a b → H}
    (hmul : ∀ {a b c : X} (p : Path a b) (q : Path b c), Λ _ _ (p.trans q) = Λ _ _ p * Λ _ _ q)
    (hhom : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Λ _ _ p = Λ _ _ q) (G : X → H)
    (hloc : ∀ x, ∃ V ∈ 𝓝 x, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ V) →
      Λ _ _ p = (G a)⁻¹ * G b) {a b : X} (p : Path a b) : Λ _ _ p = (G a)⁻¹ * G b := by
  set f : I → H := fun t => Λ _ _ (p.subpath 0 t) * (G (p t))⁻¹ with hf
  have hconst : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun t₀ => ?_
    obtain ⟨V, hV, hVval⟩ := hloc (p t₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (p.continuous.continuousAt.preimage_mem_nhds hV)
    filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
    have hsub : ∀ u, p.subpath t₀ t u ∈ V := by
      intro u
      have hu : p.subpath t₀ t u ∈ range (p.subpath t₀ t) := mem_range_self u
      rw [Path.range_subpath] at hu
      obtain ⟨s, hs, hsu⟩ := hu
      rw [← hsu]
      refine hball ?_
      refine (convex_ball (t₀ : ℝ) δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) ht ?_
      exact ⟨hs.1, hs.2⟩
    simp only [hf]
    rw [← hhom _ _ ⟨Path.Homotopy.subpathTransSubpath p 0 t₀ t⟩, hmul, hVval _ hsub, mul_assoc,
      mul_assoc, mul_inv_cancel, mul_one]
  have h := hconst.apply_eq_of_preconnectedSpace 0 1
  have e1 : Λ _ _ (p.subpath 0 1) = Λ _ _ p :=
    congr_of_forall_eq Λ _ _ fun t => by rw [Path.subpath_zero_one]; rfl
  simp only [hf] at h
  rw [Path.subpath_self, map_refl_of_mul hmul, one_mul, e1, p.source, p.target] at h
  rw [h, inv_mul_cancel_right]

/-- A multiplicative, homotopy invariant function on paths that is trivial on the loops inside a
path connected set has a potential there. -/
theorem exists_potential_of_forall_loop {Λ : ∀ a b : X, Path a b → H}
    (hmul : ∀ {a b c : X} (p : Path a b) (q : Path b c), Λ _ _ (p.trans q) = Λ _ _ p * Λ _ _ q)
    (hhom : ∀ {a b : X} (p q : Path a b), p.Homotopic q → Λ _ _ p = Λ _ _ q)
    {U : Set X} (hU : IsPathConnected U)
    (hloop : ∀ {a : X} (p : Path a a), (∀ t, p t ∈ U) → Λ _ _ p = 1) :
    ∃ g : X → H, ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → Λ _ _ p = (g a)⁻¹ * g b := by
  classical
  obtain ⟨x₀, hx₀, hjoin⟩ := hU
  have hsymm : ∀ {a b : X} (q : Path a b), Λ _ _ q.symm = (Λ _ _ q)⁻¹ := by
    intro a b q
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hmul, hhom _ _ (Path.Homotopic.trans_symm q), map_refl_of_mul hmul]
  refine ⟨fun x => if h : x ∈ U then Λ _ _ (hjoin h).somePath else 1, fun {a b} p hp => ?_⟩
  have ha : a ∈ U := by simpa using hp 0
  have hb : b ∈ U := by simpa using hp 1
  have h := hloop (((hjoin ha).somePath.trans p).trans (hjoin hb).somePath.symm)
    (Path.trans_mem (Path.trans_mem (hjoin ha).somePath_mem hp)
      fun t => (hjoin hb).somePath_mem (σ t))
  rw [hmul, hmul, hsymm, mul_inv_eq_one] at h
  simp only [dif_pos ha, dif_pos hb]
  rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]

end VanKampen

namespace Knot

/-- **The jump across an oriented surface.**  If potentials of the linking number with the knot are
given off the oriented surface `S` and off a closed set `T` that meets it in the knot only, their
difference grows by one across some point of `S` in the direction of the normal. -/
theorem exists_crossing_jump {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {S T : Set (EuclideanSpace ℝ (Fin 3))}
    {μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K S μ) (hT : IsClosed T) (hST : S ∩ T ⊆ K.carrier)
    {Λ : ∀ a b : K.complement, Path a b → Multiplicative ℤ}
    (hmul : ∀ {a b c : K.complement} (p : Path a b) (q : Path b c),
      Λ _ _ (p.trans q) = Λ _ _ p * Λ _ _ q)
    (hhom : ∀ {a b : K.complement} (p q : Path a b), p.Homotopic q → Λ _ _ p = Λ _ _ q)
    (hlk : ∀ {a : K.complement} (p : Path a a), Λ _ _ p = K.componentLinkingHom 0 a
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
    {gS gT : K.complement → Multiplicative ℤ}
    (hgS : ∀ {a b : K.complement} (p : Path a b),
      (∀ t, ((p t : K.complement) : EuclideanSpace ℝ (Fin 3)) ∉ S) →
        Λ _ _ p = (gS a)⁻¹ * gS b)
    (hgT : ∀ {a b : K.complement} (p : Path a b),
      (∀ t, ((p t : K.complement) : EuclideanSpace ℝ (Fin 3)) ∉ T) →
        Λ _ _ p = (gT a)⁻¹ * gT b) :
    ∃ p ∈ S \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : K.complement,
      (a : EuclideanSpace ℝ (Fin 3)) = p + ε • μ p → (b : EuclideanSpace ℝ (Fin 3)) = p - ε • μ p →
        gT a * (gS a)⁻¹ * (gT b * (gS b)⁻¹)⁻¹ = Multiplicative.ofAdd 1 := by
  obtain ⟨p, η, γ, hγ, hp, hη, hγC, hline, hγS, hγlk⟩ := h.exists_crossing_meridian 0
  have hunit := h.2.2.2.2.1 p hp.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl p fun hpT => hp.2 (hST ⟨hp.1, hpT⟩)
  refine ⟨p, hp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (lt_min hη hr)] with ε hε hεlt a b ha hb
  obtain ⟨hεη, hεr⟩ := lt_min_iff.1 hεlt.2
  let ℓ : C(Circle, K.complement) := ⟨fun z => ⟨γ z, hγC z⟩, γ.continuous.subtype_mk _⟩
  let g : C(ℝ, K.complement) := ℓ.comp Circle.exp
  let arc : ∀ x y : ℝ, Path (g x) (g y) := fun x y => (Path.segment x y).map g.continuous
  have hcomb : ∀ x y z, Λ _ _ (arc x y) * Λ _ _ (arc y z) = Λ _ _ (arc x z) := fun x y z => by
    rw [← hmul]
    refine hhom _ _ ?_
    rw [← Path.map_trans]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map g
  have harc : ∀ {P : ℝ → Prop} {x y : ℝ}, x ≤ y → (∀ θ ∈ Icc x y, P θ) →
      ∀ t : I, P (Path.segment x y t) := by
    intro P x y hxy hP t
    refine hP _ ?_
    rw [← segment_eq_Icc hxy, ← Path.range_segment]
    exact mem_range_self t
  have hfull : Λ _ _ (arc 0 (2 * Real.pi)) = Multiplicative.ofAdd (-1) := by
    rw [VanKampen.congr_of_forall_eq Λ _ (FundamentalGroup.circleLoop ℓ) fun t => ?_, hlk]
    · rw [← hγlk]
      exact linkingHom_eq_linkingWith _ _ (K.complementInclusion 0) (γ := ℓ)
        (FundamentalGroup.representsLoop_fromPath _ _ fun t => rfl) γ hγ fun z => rfl
    · show ℓ (Circle.exp (Path.segment 0 (2 * Real.pi) t)) = ℓ (Circle.exp (2 * Real.pi * t))
      rw [Path.segment_apply, AffineMap.lineMap_apply_ring', sub_zero, add_zero, mul_comm]
  -- the crossing of width `ε`
  set δ := ε / (2 * η) with hδdef
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδ2 : δ ≤ 1 / 2 := by rw [hδdef, div_le_iff₀ (by linarith)]; linarith
  set θ₀ := Real.arccos δ
  have hcos : Real.cos θ₀ = δ := Real.cos_arccos (by linarith) (by linarith)
  have hθpos : 0 < θ₀ := Real.arccos_pos.2 (by linarith)
  have hθlt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.2 hδ
  have hpi := Real.pi_pos
  have hpt : ∀ θ ∈ Icc θ₀ (Real.pi - θ₀), (g θ : EuclideanSpace ℝ (Fin 3)) =
      p + (2 * η * Real.cos θ) • μ p ∧ |Real.cos θ| ≤ δ := by
    intro θ hθ
    have h1 : |Real.cos θ| ≤ δ := by
      have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hθpos.le (by linarith [hθ.2]) hθ.1
      have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (x := θ) (y := Real.pi - θ₀)
        (by linarith [hθ.1]) (by linarith) hθ.2
      rw [Real.cos_pi_sub, hcos] at h3
      rw [hcos] at h2
      exact abs_le.2 ⟨h3, h2⟩
    refine ⟨?_, h1⟩
    show γ (Circle.exp θ) = _
    rw [hline] <;> rw [Circle.coe_exp]
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    · rw [Complex.exp_ofReal_mul_I_re]
      linarith
  have hoff : ∀ θ, Real.cos θ ≠ 0 ∨ Real.sin θ ≤ 0 →
      (g θ : EuclideanSpace ℝ (Fin 3)) ∉ S := fun θ hθ => hγS _ (by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact hθ)
  have h₀ : θ₀ ≤ Real.pi - θ₀ := by linarith
  have hga : g θ₀ = a := by
    refine Subtype.ext ?_
    rw [(hpt θ₀ ⟨le_rfl, h₀⟩).1, ha, hcos, hδdef, mul_div_cancel₀ _ (by linarith)]
  have hgb : g (Real.pi - θ₀) = b := by
    refine Subtype.ext ?_
    rw [(hpt _ ⟨h₀, le_rfl⟩).1, hb, Real.cos_pi_sub, hcos, hδdef, mul_neg,
      mul_div_cancel₀ _ (by linarith), neg_smul, sub_eq_add_neg]
  have h1 := hgS (arc 0 θ₀) (harc (P := fun θ => (g θ : EuclideanSpace ℝ (Fin 3)) ∉ S) hθpos.le
    fun θ hθ => hoff θ (Or.inl (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).ne'))
  have h2 := hgT (arc θ₀ (Real.pi - θ₀))
    (harc (P := fun θ => (g θ : EuclideanSpace ℝ (Fin 3)) ∉ T) h₀ fun θ hθ => hball (by
      rw [(hpt θ hθ).1, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hunit,
        mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * η)]
      calc 2 * η * |Real.cos θ| ≤ 2 * η * δ :=
            mul_le_mul_of_nonneg_left (hpt θ hθ).2 (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)
        _ < r := hεr))
  have h3 := hgS (arc (Real.pi - θ₀) (2 * Real.pi))
    (harc (P := fun θ => (g θ : EuclideanSpace ℝ (Fin 3)) ∉ S) (by linarith) fun θ hθ =>
      hoff θ (by
        rcases lt_or_ge θ Real.pi with hlt | hge
        · exact Or.inl (Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1])
            (by linarith)).ne
        · refine Or.inr ?_
          have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith)
            (by linarith [hθ.2])
          rw [Real.sin_sub_pi] at h4
          linarith))
  have hend : g (2 * Real.pi) = g 0 := congrArg ℓ (by rw [Circle.exp_two_pi, Circle.exp_zero])
  have hsum := (congrArg (· * Λ _ _ (arc (Real.pi - θ₀) (2 * Real.pi)))
    (hcomb 0 θ₀ (Real.pi - θ₀))).trans (hcomb 0 (Real.pi - θ₀) (2 * Real.pi))
  rw [hfull, h1, h2, h3, hend, hga, hgb] at hsum
  apply Multiplicative.toAdd.injective
  replace hsum := congrArg Multiplicative.toAdd hsum
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at hsum ⊢
  linarith

/-- **The two sides of a pair of Seifert surfaces.**  If two Seifert surfaces of a knot meet in the
knot only, their complement is the disjoint union of two open sets such that the normal of each
of the first surface points from the second of them into the first all along the surface, and
that of the second surface from the first into the second. -/
theorem exists_sides_of_inter_eq_carrier {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F F' : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) (h' : IsSeifertMatrix.IsOrientedSurface K F' ν')
    (hcap : F ∩ F' = K.carrier) :
    ∃ W O : Set (EuclideanSpace ℝ (Fin 3)), IsOpen W ∧ IsOpen O ∧ Disjoint W O ∧
      W ∪ O = (F ∪ F')ᶜ ∧
      (∀ p ∈ F \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ), p + ε • ν p ∈ W ∧ p - ε • ν p ∈ O) ∧
      ∀ p ∈ F' \ K.carrier, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        p - ε • ν' p ∈ W ∧ p + ε • ν' p ∈ O := by
  classical
  obtain ⟨hType, hint, hedge, hν, hunit, ho⟩ := id h
  obtain ⟨hType', hint', hedge', hν', hunit', ho'⟩ := id h'
  set C : Set (EuclideanSpace ℝ (Fin 3)) := K.carrier with hC
  have hCc : IsClosed C := K.isClosed_carrier
  have hCne : C.Nonempty := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  obtain ⟨Λ, hmul, hhom, hlkval⟩ := VanKampen.exists_pathFunction_of_family
    (K.componentLinkingHom 0) fun p g => K.componentLinkingHom_mulEquivOfPath 0 p g
  -- one surface
  have single : ∀ {S T : Set (EuclideanSpace ℝ (Fin 3))}
      {μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      IsSeifertSurface K S → IsSeifertSurface K T → ContDiff ℝ ∞ μ → (∀ p ∈ S, ‖μ p‖ = 1) →
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ S) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (μ (γ 0)) w = 0) →
      S ∩ T = C → ∀ gS gT : K.complement → Multiplicative ℤ,
      (∀ {a b : K.complement} (p : Path a b),
        (∀ t, ((p t : K.complement) : EuclideanSpace ℝ (Fin 3)) ∉ S) →
          Λ _ _ p = (gS a)⁻¹ * gS b) →
      (∀ {a b : K.complement} (p : Path a b),
        (∀ t, ((p t : K.complement) : EuclideanSpace ℝ (Fin 3)) ∉ T) →
          Λ _ _ p = (gT a)⁻¹ * gT b) →
      ∀ d : EuclideanSpace ℝ (Fin 3) → Multiplicative ℤ,
      (∀ x : K.complement, d x = gT x * (gS x)⁻¹) →
      (∀ s : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected s → s ⊆ (S ∪ T)ᶜ →
        ∀ x ∈ s, ∀ y ∈ s, d x = d y) →
      ∃ u v : Multiplicative ℤ, u ≠ v ∧
        (∀ p ∈ S \ C, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (p + ε • μ p ∉ S ∪ T ∧ d (p + ε • μ p) = u) ∧
            (p - ε • μ p ∉ S ∪ T ∧ d (p - ε • μ p) = v)) ∧
        ∀ p ∈ S \ C, ∀ᶠ x in 𝓝 p, x ∉ S → d x = u ∨ d x = v := by
    intro S T μ hS hT hμ hμ1 hμo hST gS gT hgS hgT d hd hdc
    obtain ⟨⟨g, hgType⟩, hintS, hedgeS⟩ := hS
    obtain ⟨⟨gt, hgtType⟩, hintT, hedgeT⟩ := hT
    have hSc : IsCompact S := isCompact_iff_compactSpace.2 hgType.compactSpace
    have hTc : IsCompact T := isCompact_iff_compactSpace.2 hgtType.compactSpace
    have hCS : C ⊆ S := hST ▸ inter_subset_left
    have hCT : C ⊆ T := hST ▸ inter_subset_right
    have hnT : ∀ p ∈ S \ C, p ∉ T := fun p hp hp' => hp.2 (hST.subset ⟨hp.1, hp'⟩)
    obtain ⟨e₀, he₀, -, hoff⟩ := exists_pos_forall_ne_add_smul hSc hintS hedgeS
      hμ.continuous.continuousOn hμ1 hμo
    obtain ⟨Φ, hΦ, hΦ0, hΦd, hΦp, hΦm⟩ := exists_bicollar_real_away hCc hCne hintS hμ hμ1 hμo
      hTc.isClosed hCT hnT (half_pos he₀)
    have hval : Continuous fun z => ((Φ z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) :=
      continuous_subtype_val.comp hΦ.continuous
    have hΦT : ∀ z, ((Φ z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∉ T := by
      rintro ⟨p, t⟩ hmem
      have h1 := Metric.infDist_le_dist_of_mem (x := (p : EuclideanSpace ℝ (Fin 3))) hmem
      have h2 := hΦd p t
      rw [dist_eq_norm, norm_sub_rev] at h1
      linarith [norm_nonneg (((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) - p)]
    have hΦS : ∀ p t, t ≠ 0 → ((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∉ S := by
      intro p t ht hmem
      have e : Φ (⟨_, hmem, (Φ (p, t)).2⟩, 0) = Φ (p, t) := Subtype.ext (hΦ0 _)
      exact ht (congrArg Prod.snd (hΦ.injective e)).symm
    have : PathConnectedSpace ↥(S \ C) := isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_diff_of_isSurfaceWithEdgeAt
        (isConnected_iff_connectedSpace.2 hgType.connectedSpace) hintS hedgeS)
    obtain ⟨p₀⟩ := (inferInstance : Nonempty ↥(S \ C))
    -- the values on the two halves of the collar
    have hhalf : ∀ (J : Set ℝ), IsPreconnected J → (0 : ℝ) ∉ J →
        ∀ p q : ↥(S \ C), ∀ s ∈ J, ∀ t ∈ J,
          d ((Φ (p, s) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) =
            d ((Φ (q, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) := by
      intro J hJ hJ0 p q s hs t ht
      refine hdc _ ((isPreconnected_univ.prod hJ).image _ hval.continuousOn) ?_ _
        ⟨(p, s), ⟨trivial, hs⟩, rfl⟩ _ ⟨(q, t), ⟨trivial, ht⟩, rfl⟩
      rintro _ ⟨⟨p', t'⟩, ⟨-, ht'⟩, rfl⟩ (hm | hm)
      · exact hΦS p' t' (fun h0 => hJ0 (h0 ▸ ht')) hm
      · exact hΦT _ hm
    set u := d ((Φ (p₀, 1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) with hu
    set v := d ((Φ (p₀, -1) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) with hv
    have hΦu : ∀ p t, 0 < t → d ((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = u :=
      fun p t ht => hhalf (Ioi 0) isPreconnected_Ioi self_notMem_Ioi p p₀ t ht 1
        (mem_Ioi.2 one_pos)
    have hΦv : ∀ p t, t < 0 → d ((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = v :=
      fun p t ht => hhalf (Iio 0) isPreconnected_Iio self_notMem_Iio p p₀ t ht (-1)
        (mem_Iio.2 (by norm_num))
    refine ⟨u, v, ?_, fun p hp => ?_, fun p hp => ?_⟩
    · intro huv
      have hS' : IsSeifertSurface K S := ⟨⟨g, hgType⟩, hintS, hedgeS⟩
      let G : K.complement → Multiplicative ℤ := fun x =>
        if (x : EuclideanSpace ℝ (Fin 3)) ∈ S then gT x * u⁻¹ else gS x
      have hloc : ∀ x, ∃ V ∈ 𝓝 x, ∀ {a b : K.complement} (p : Path a b), (∀ t, p t ∈ V) →
          Λ _ _ p = (G a)⁻¹ * G b := by
        intro x
        by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ S
        · let V : Set K.complement := range Φ
          have hV : IsOpen V := hΦ.isOpen_range
          refine ⟨V, hV.mem_nhds ⟨(⟨_, hx, x.2⟩, 0), Subtype.ext (hΦ0 _)⟩,
            fun {a b} q hq => ?_⟩
          have hGV : ∀ y ∈ V, G y = gT y * u⁻¹ := by
            rintro y ⟨⟨p, t⟩, rfl⟩
            by_cases hy : ((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) ∈ S
            · exact if_pos hy
            · have ht : t ≠ 0 := fun h0 => hy (by rw [h0, hΦ0]; exact p.2.1)
              have hdu : d ((Φ (p, t) : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3)) = u := by
                rcases lt_or_gt_of_ne ht with h | h
                · rw [hΦv p t h, huv]
                · exact hΦu p t h
              have hd' : u = gT (Φ (p, t)) * (gS (Φ (p, t)))⁻¹ := hdu ▸ hd (Φ (p, t))
              show G _ = _
              rw [show G (Φ (p, t)) = gS (Φ (p, t)) from if_neg hy, hd', mul_inv_rev, inv_inv,
                mul_left_comm, mul_inv_cancel, mul_one]
          rw [hGV a (q.source ▸ hq 0), hGV b (q.target ▸ hq 1), hgT q fun t => ?_]
          · rw [mul_inv_rev, inv_inv, mul_comm u, mul_assoc, mul_left_comm u, mul_inv_cancel,
              mul_one]
          · obtain ⟨z, hz⟩ := hq t
            rw [← hz]
            exact hΦT z
        · refine ⟨{y | (y : EuclideanSpace ℝ (Fin 3)) ∉ S},
            (hSc.isClosed.isOpen_compl.preimage continuous_subtype_val).mem_nhds hx,
            fun {a b} q hq => ?_⟩
          have ha : (a : EuclideanSpace ℝ (Fin 3)) ∉ S := q.source ▸ hq 0
          have hb : (b : EuclideanSpace ℝ (Fin 3)) ∉ S := q.target ▸ hq 1
          rw [show G a = gS a from if_neg ha, show G b = gS b from if_neg hb]
          exact hgS q hq
      let x₁ : K.complement := ⟨(Φ (p₀, 1) : ↥(Cᶜ)), (Φ (p₀, 1)).2⟩
      obtain ⟨m, hm, -⟩ := K.exists_forall_componentLinkingHom_eq x₁
      obtain ⟨q, hq⟩ : ∃ q : Path x₁ x₁,
          m 0 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) :=
        Quotient.inductionOn (m 0) fun q => ⟨q, rfl⟩
      have hone : K.componentLinkingHom 0 x₁ (m 0) = 1 := by
        rw [hq, ← hlkval, VanKampen.eq_inv_mul_of_locally hmul hhom G hloc, inv_mul_cancel]
      rcases hm 0 with hm | hm <;> rw [hone] at hm <;>
        exact absurd (congrArg Multiplicative.toAdd hm) (by simp)
    · have hside : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) → ∀ s, 0 < s → s < e₀ → s < Metric.infDist p T →
          ∀ t ∈ Ioc 0 s, p + (sg * t) • μ p ∈ (S ∪ T)ᶜ := by
        intro sg hsg s hs hse hsT t ht hm
        have habs : |sg * t| = t := by
          rcases hsg with rfl | rfl <;> simp [abs_of_pos ht.1]
        rcases hm with hm | hm
        · exact hoff (sg * t) (by intro h0; rw [h0, abs_zero] at habs; linarith [ht.1])
            (by rw [habs]; linarith [ht.2]) _ hm p hp.1 rfl
        · have h1 := Metric.infDist_le_dist_of_mem (x := p) hm
          rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hμ1 p hp.1, mul_one,
            Real.norm_eq_abs, habs] at h1
          linarith [ht.2]
      have hpre : ∀ (sg : ℝ) (J : Set ℝ), IsPreconnected J →
          IsPreconnected ((fun t : ℝ => p + (sg * t) • μ p) '' J) := fun sg J hJ =>
        hJ.image _ (Continuous.continuousOn (by fun_prop))
      obtain ⟨s, hs, hse, hsT, hes⟩ := hΦp ⟨p, hp⟩
      obtain ⟨s', hs', hse', hsT', hes'⟩ := hΦm ⟨p, hp⟩
      filter_upwards [Ioc_mem_nhdsGT hs, Ioc_mem_nhdsGT hs'] with ε hε hε'
      have key₁ := hside 1 (Or.inl rfl) s hs (by linarith) hsT
      have key₂ := hside (-1) (Or.inr rfl) s' hs' (by linarith) hsT'
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa using key₁ ε hε
      · rw [← hΦu ⟨p, hp⟩ 1 one_pos, hes]
        refine hdc _ (hpre 1 _ isPreconnected_Ioc) (image_subset_iff.2 key₁) _
          ⟨ε, hε, by simp⟩ _ ⟨s, right_mem_Ioc.2 hs, by simp⟩
      · simpa [← sub_eq_add_neg] using key₂ ε hε'
      · rw [← hΦv ⟨p, hp⟩ (-1) (by norm_num), hes']
        refine hdc _ (hpre (-1) _ isPreconnected_Ioc) (image_subset_iff.2 key₂) _
          ⟨ε, hε', by simp [← sub_eq_add_neg]⟩ _
          ⟨s', right_mem_Ioc.2 hs', by simp [← sub_eq_add_neg]⟩
    · have hopen : IsOpen (range fun z => ((Φ z : ↥(Cᶜ)) : EuclideanSpace ℝ (Fin 3))) :=
        (hCc.isOpen_compl.isOpenEmbedding_subtypeVal.comp hΦ).isOpen_range
      refine Filter.eventually_of_mem (hopen.mem_nhds ⟨(⟨p, hp⟩, 0), hΦ0 _⟩) ?_
      rintro _ ⟨⟨q, t⟩, rfl⟩ hq
      rcases lt_trichotomy t 0 with ht | ht | ht
      · exact Or.inr (hΦv q t ht)
      · exact absurd (by subst ht; simp only [hΦ0]; exact q.2.1) hq
      · exact Or.inl (hΦu q t ht)
  -- the potentials
  have hS : IsSeifertSurface K F := ⟨hType, hint, hedge⟩
  have hS' : IsSeifertSurface K F' := ⟨hType', hint', hedge'⟩
  obtain ⟨g₀, hg₀⟩ := hType
  obtain ⟨g₀', hg₀'⟩ := hType'
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hg₀.compactSpace
  have hF'c : IsCompact F' := isCompact_iff_compactSpace.2 hg₀'.compactSpace
  have pot : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, IsSeifertSurface K S →
      ∃ g : K.complement → Multiplicative ℤ, ∀ {a b : K.complement} (p : Path a b),
        (∀ t, ((p t : K.complement) : EuclideanSpace ℝ (Fin 3)) ∉ S) →
          Λ _ _ p = (g a)⁻¹ * g b := by
    intro S hS
    obtain ⟨⟨g, hgType⟩, hintS, hedgeS⟩ := id hS
    refine VanKampen.exists_potential_of_forall_loop hmul hhom
      (U := {x : K.complement | (x : EuclideanSpace ℝ (Fin 3)) ∉ S})
      (isPathConnected_cutOpen (isCompact_iff_compactSpace.2 hgType.compactSpace) hintS hedgeS
        hCne (isPreconnected_diff_of_isSurfaceWithEdgeAt
          (isConnected_iff_connectedSpace.2 hgType.connectedSpace).isPreconnected hedgeS))
      fun {a} p hp => ?_
    rw [hlkval]
    let i : C(↥{x : K.complement | (x : EuclideanSpace ℝ (Fin 3)) ∉ S}, K.complement) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    let q : Path (⟨a, by simpa using hp 0⟩ :
        ↥{x : K.complement | (x : EuclideanSpace ℝ (Fin 3)) ∉ S}) ⟨a, by simpa using hp 0⟩ :=
      { toFun := fun t => ⟨p t, hp t⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact componentLinkingHom_map_eq_one_of_notMem hS i (fun y => y.2) _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
  obtain ⟨gF, hgF⟩ := pot hS
  obtain ⟨gF', hgF'⟩ := pot hS'
  let d : EuclideanSpace ℝ (Fin 3) → Multiplicative ℤ := fun x =>
    if h : x ∈ C then 1 else gF' ⟨x, h⟩ * (gF ⟨x, h⟩)⁻¹
  have hdval : ∀ x : K.complement, d x = gF' x * (gF x)⁻¹ := fun x => dif_neg x.2
  have hCF : C ⊆ F := hcap ▸ inter_subset_left
  have hCF' : C ⊆ F' := hcap ▸ inter_subset_right
  have hUo : IsOpen (F ∪ F')ᶜ := (hFc.isClosed.union hF'c.isClosed).isOpen_compl
  have hnear : ∀ x ∈ (F ∪ F')ᶜ, ∀ᶠ y in 𝓝 x, d y = d x := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hseg : ∀ t : I, (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ Metric.ball x r := fun t =>
      (convex_ball x r) (Metric.mem_ball_self hr) hy (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel _ _)
    have hxC : x ∉ C := fun h => hx (Or.inl (hCF h))
    have hyC : y ∉ C := fun h => hball hy (Or.inl (hCF h))
    let p : Path (⟨x, hxC⟩ : K.complement) ⟨y, hyC⟩ :=
      { toFun := fun t => ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y,
          fun h => hball (hseg t) (Or.inl (hCF h))⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    have h1 := hgF p fun t h => hball (hseg t) (Or.inl h)
    have h2 := hgF' p fun t h => hball (hseg t) (Or.inr h)
    rw [show d y = gF' ⟨y, hyC⟩ * (gF ⟨y, hyC⟩)⁻¹ from dif_neg hyC,
      show d x = gF' ⟨x, hxC⟩ * (gF ⟨x, hxC⟩)⁻¹ from dif_neg hxC]
    rw [h1, eq_inv_mul_iff_mul_eq] at h2
    rw [← h2, mul_inv_eq_iff_eq_mul, mul_assoc]
  have hconst : ∀ s : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected s → s ⊆ (F ∪ F')ᶜ →
      ∀ x ∈ s, ∀ y ∈ s, d x = d y := by
    intro s hs hsU x hx y hy
    have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
    have hl : IsLocallyConstant fun z : s => d z := (IsLocallyConstant.iff_eventually_eq _).2
      fun z => (continuous_subtype_val.tendsto z).eventually (hnear z (hsU z.2))
    exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨u, v, huv, hside, -⟩ := single hS hS' hν hunit
    (fun γ w h1 h2 => (ho γ w h1 h2).1) hcap gF gF' hgF hgF' d hdval hconst
  obtain ⟨u', v', huv', hside', hclose'⟩ := single hS' hS hν' hunit'
    (fun γ w h1 h2 => (ho' γ w h1 h2).1) (by rw [inter_comm, hcap]) gF' gF hgF' hgF
    (fun x => (d x)⁻¹) (fun x => by rw [hdval, mul_inv_rev, inv_inv])
    fun s hs hsU x hx y hy => by rw [hconst s hs (by rwa [union_comm] at hsU) x hx y hy]
  have hlev : ∀ w, IsOpen {x | x ∈ (F ∪ F')ᶜ ∧ d x = w} := fun w => isOpen_iff_mem_nhds.2
    fun x hx => Filter.mem_of_superset (Filter.inter_mem (hUo.mem_nhds hx.1) (hnear x hx.1))
      fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
  -- a value attained is one of the two values at `F'`
  have hmem : ∀ w, (∃ x ∈ (F ∪ F')ᶜ, d x = w) → (∃ y ∈ (F ∪ F')ᶜ, d y ≠ w) →
      w = u'⁻¹ ∨ w = v'⁻¹ := by
    intro w hx hy
    by_contra hw
    obtain ⟨x, hxU, hxw⟩ := hx
    obtain ⟨y, hyU, hyw⟩ := hy
    push Not at hw
    have hpre : IsPreconnected Fᶜ := isPreconnected_compl_of_isSurfaceWithEdgeAt hFc.isClosed
      hint hedge hCne (isPreconnected_diff_of_isSurfaceWithEdgeAt
        (isConnected_iff_connectedSpace.2 hg₀.connectedSpace).isPreconnected hedge)
    have hother : IsOpen (Fᶜ \ {x | x ∈ (F ∪ F')ᶜ ∧ d x = w}) := by
      refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      by_cases hzF' : z ∈ F'
      · have hzC : z ∉ C := fun h => hz.1 (hCF h)
        filter_upwards [hFc.isClosed.isOpen_compl.mem_nhds hz.1, hclose' z ⟨hzF', hzC⟩]
          with t ht1 ht2
        refine ⟨ht1, fun ht => ?_⟩
        rcases ht2 fun h => ht.1 (Or.inr h) with h | h
        · exact hw.1 (by rw [← h, inv_inv, ht.2])
        · exact hw.2 (by rw [← h, inv_inv, ht.2])
      · have hzU : z ∈ (F ∪ F')ᶜ := fun h => h.elim hz.1 hzF'
        filter_upwards [hFc.isClosed.isOpen_compl.mem_nhds hz.1, hnear z hzU] with t ht1 ht2
        exact ⟨ht1, fun ht => hz.2 ⟨hzU, ht2 ▸ ht.2⟩⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hpre _ _ (hlev w) hother
      (fun z hz => by by_cases h : z ∈ {x | x ∈ (F ∪ F')ᶜ ∧ d x = w}
                      · exact Or.inl h
                      · exact Or.inr ⟨hz, h⟩)
      ⟨x, fun h => hxU (Or.inl h), hxU, hxw⟩
      ⟨y, fun h => hyU (Or.inl h), fun h => hyU (Or.inl h), fun h => hyw h.2⟩
    exact hz2.2 hz1
  -- the two values at `F` are the two values at `F'`
  obtain ⟨p₀, hp₀⟩ := nonempty_diff_of_isSurfaceWithEdgeAt
    (isConnected_iff_connectedSpace.2 hg₀.connectedSpace).nonempty hedge
  obtain ⟨ε, ⟨hu₁, hu₂⟩, hv₁, hv₂⟩ := (hside p₀ hp₀).exists
  have hall : ∀ x ∈ (F ∪ F')ᶜ, d x = u'⁻¹ ∨ d x = v'⁻¹ := fun x hx =>
    hmem _ ⟨x, hx, rfl⟩ (by
      by_cases h : d x = u
      · exact ⟨_, hv₁, by rw [hv₂, h]; exact huv.symm⟩
      · exact ⟨_, hu₁, by rw [hu₂]; exact Ne.symm h⟩)
  have hu' := hu₂ ▸ hall _ hu₁
  have hv' := hv₂ ▸ hall _ hv₁
  refine ⟨{x | x ∈ (F ∪ F')ᶜ ∧ d x = u}, {x | x ∈ (F ∪ F')ᶜ ∧ d x = v}, hlev u, hlev v,
    disjoint_left.2 fun x hx hx' => huv (hx.2.symm.trans hx'.2), ?_, hside, ?_⟩
  · ext x
    refine ⟨fun hx => hx.elim And.left And.left, fun hx => ?_⟩
    rcases hall x hx with h | h <;> rcases hu' with h₁ | h₁ <;> rcases hv' with h₂ | h₂
    all_goals first
      | exact absurd (h₁.trans h₂.symm) huv
      | exact Or.inl ⟨hx, h.trans h₁.symm⟩
      | exact Or.inr ⟨hx, h.trans h₂.symm⟩
  · obtain ⟨q, hq, hjump⟩ := exists_crossing_jump h hF'c.isClosed hcap.subset hmul hhom hlkval
      (fun p => hgF p) fun p => hgF' p
    obtain ⟨ε, hεj, ⟨ha, ha'⟩, hb, hb'⟩ := (hjump.and (hside q hq)).exists
    have hval := hεj ⟨_, fun hm => ha (Or.inl (hCF hm))⟩ ⟨_, fun hm => hb (Or.inl (hCF hm))⟩
      rfl rfl
    rw [← hdval, ← hdval, ha', hb'] at hval
    obtain ⟨q', hq', hjump'⟩ := exists_crossing_jump h' hFc.isClosed
      (by rw [inter_comm, hcap]) hmul hhom hlkval (fun p => hgF' p) fun p => hgF p
    obtain ⟨ε', hεj', ⟨hc, hc'⟩, he, he'⟩ := (hjump'.and (hside' q' hq')).exists
    have hdinv : ∀ x : K.complement, gF x * (gF' x)⁻¹ = (d x)⁻¹ := fun x => by
      rw [hdval, mul_inv_rev, inv_inv]
    have hval' := hεj' ⟨_, fun hm => hc (Or.inl (hCF' hm))⟩ ⟨_, fun hm => he (Or.inl (hCF' hm))⟩
      rfl rfl
    rw [hdinv, hdinv, hc', he'] at hval'
    rcases hu' with h₁ | h₁
    · have h₂ : v = v'⁻¹ := hv'.resolve_left fun h => huv (h₁.trans h.symm)
      rw [h₁, h₂] at hval
      replace hval := congrArg Multiplicative.toAdd hval
      replace hval' := congrArg Multiplicative.toAdd hval'
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd] at hval hval'
      omega
    · have h₂ : v = u'⁻¹ := hv'.resolve_right fun h => huv (h₁.trans h.symm)
      intro p hp
      refine (hside' p hp).mono fun ε hε => ?_
      obtain ⟨⟨ha, ha'⟩, hb, hb'⟩ := hε
      rw [union_comm] at ha hb
      exact ⟨⟨hb, by rw [h₁, ← hb', inv_inv]⟩, ha, by rw [h₂, ← ha', inv_inv]⟩

/-- **Two Seifert surfaces of a knot that meet in the knot only have the same signature.** -/
theorem signature_eq_of_inter_eq_carrier {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F F' : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface K F ν) (h' : IsSeifertMatrix.IsOrientedSurface K F' ν')
    (hcap : F ∩ F' = K.carrier)
    {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ} {S' : Matrix (Fin r') (Fin r') ℤ}
    (hS : IsSeifertMatrix.OnSurface F ν S) (hS' : IsSeifertMatrix.OnSurface F' ν' S') :
    ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature =
      ((S' + S'ᵀ).map (Int.cast : ℤ → ℝ)).signature := by
  obtain ⟨W, O, hW, hO, hWO, hcov, hside, hside'⟩ := exists_sides_of_inter_eq_carrier h h' hcap
  exact signature_eq_of_sides h h' hcap hW hO hWO hcov hside (Or.inr hside') hS hS'

end Knot
