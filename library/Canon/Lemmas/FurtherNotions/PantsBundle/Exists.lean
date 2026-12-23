/-
Surface bundles over the pair of pants with given monodromies exist.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Base
import Canon.Lemmas.FurtherNotions.PantsBundle.Glue
import Canon.Lemmas.FurtherNotions.PantsBundle.Monodromy

/-!
# Existence of surface bundles over the pair of pants

The pair of pants is cut downwards from its two holes, and the product with the fibre is glued again
along the cuts by the two monodromies.

## Main statements

* `FurtherNotions.PantsBundle.exists_orientedBundle`: two orientation preserving diffeomorphisms of a
  closed oriented surface are the monodromies of a smooth oriented bundle over the pair of pants.
* `FurtherNotions.PantsBundle.exists_isPantsBundle`: the same for the predicate `IsPantsBundle`.
-/

open Set Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

variable {F : Type} [TopologicalSpace F]

/-- **Surface bundles over the pair of pants exist**: two orientation preserving diffeomorphisms `f`
and `h` of the closed oriented surface `F` are the monodromies round the two holes of a smooth
compact oriented 4-manifold that is a smooth oriented bundle over the pair of pants with fibre
`F`. -/
theorem exists_orientedBundle [T2Space F] [CompactSpace F] [Nonempty F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (oF : Manifold.Orientation (𝓡 2) F) (f h : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hf : oF.Preserves oF f)
    (hh : oF.Preserves oF h) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (_ : ChartedSpace (EuclideanHalfSpace 4) E) (_ : IsManifold (𝓡∂ 4) ∞ E)
      (oE : Manifold.Orientation (𝓡∂ 4) E) (p : E → pants),
      (∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet ∧ IsOrientedTrivialization oF oE e) ∧
      ∃ e : Trivialization F p, origin ∈ e.baseSet ∧ IsOrientedTrivialization oF oE e ∧
        IsMonodromy e (-1) f ∧ IsMonodromy e 1 h := by
  obtain ⟨P, _, _, _, b, oP, hb, hbo⟩ := exists_manifold_pants
  have : CompactSpace pants := isCompact_iff_compactSpace.1 isCompact_pants
  have : CompactSpace P := b.symm.compactSpace
  have : T2Space P := b.symm.t2Space
  have hre : Continuous fun x : P => (b x : ℂ).re := by fun_prop
  have him : Continuous fun x : P => (b x : ℂ).im := by fun_prop
  let A : Opens P := ⟨{x | |(b x : ℂ).re| ≠ 1 ∨ 0 < (b x : ℂ).im},
    (isOpen_ne_fun hre.abs continuous_const).union (isOpen_lt continuous_const him)⟩
  let B : Opens P := ⟨{x | |(|(b x : ℂ).re| - 1)| < 1 / 2 ∧ (b x : ℂ).im < 0},
    (isOpen_lt (hre.abs.sub continuous_const).abs continuous_const).inter
      (isOpen_lt him continuous_const)⟩
  have hmA (x : P) : x ∈ A ↔ |(b x : ℂ).re| ≠ 1 ∨ 0 < (b x : ℂ).im := Iff.rfl
  have hmB (x : P) : x ∈ B ↔ |(|(b x : ℂ).re| - 1)| < 1 / 2 ∧ (b x : ℂ).im < 0 := Iff.rfl
  let g (x : P) : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F := open Classical in
    if (b x : ℂ).re < -1 then f else if 0 < (b x : ℂ).re ∧ (b x : ℂ).re < 1 then h else
      Diffeomorph.refl _ _ _
  have hg (x) (hA : x ∈ A) (hB : x ∈ B) : ∀ᶠ y in 𝓝 x, g y = g x := by
    have key (c : ℝ) (hc : (b x : ℂ).re ≠ c) :
        ∀ᶠ y in 𝓝 x, ((b y : ℂ).re < c ↔ (b x : ℂ).re < c) := by
      rcases hc.lt_or_gt with h | h
      · filter_upwards [(isOpen_lt hre continuous_const).mem_nhds h] with y hy
        exact iff_of_true hy h
      · filter_upwards [(isOpen_lt continuous_const hre).mem_nhds h] with y hy
        exact iff_of_false (not_lt.2 (le_of_lt hy)) h.not_gt
    have h1 : |(b x : ℂ).re| ≠ 1 := hA.resolve_right hB.2.not_gt
    have h2 := (abs_lt.1 hB.1).1
    have h3 : (b x : ℂ).re ≠ 0 := fun h => by norm_num [h] at h2
    filter_upwards [key (-1) fun h => h1 (by simp [h]), key 0 h3, key 1 fun h => h1 (by simp [h]),
      hre.continuousAt.eventually_ne h3] with y h4 h5 h6 h7
    have h8 : 0 < (b y : ℂ).re ↔ 0 < (b x : ℂ).re := by
      rw [← not_le, ← not_le, h7.le_iff_lt, h3.le_iff_lt, h5]
    simp only [g, h4, h6, h8]
  have ho (x) : oF.Preserves oF (g x) := by
    simp only [g]
    split_ifs
    · exact hf
    · exact hh
    · exact oF.preservesAt_id
  have hAB (x) : x ∈ A ∨ x ∈ B := by
    refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨h1, h2⟩ : |(b x : ℂ).re| = 1 ∧ (b x : ℂ).im ≤ 0 := by
      simpa [hmA, not_or] using hx
    refine ⟨by rw [h1]; norm_num, h2.lt_of_ne fun h3 => ?_⟩
    rcases eq_or_eq_neg_of_abs_eq h1 with h | h
    · have h4 := (b x).2.2.2
      rw [show (b x : ℂ) = 1 from Complex.ext h h3] at h4
      norm_num at h4
    · have h4 := (b x).2.2.1
      rw [show (b x : ℂ) = -1 from Complex.ext h (by simpa using h3)] at h4
      norm_num at h4
  have hA0 : b.symm origin ∈ A := by simp [hmA, origin]
  have hB0 : (B : Set P).Nonempty := by
    have h : 1 - Complex.I ∈ pants := by
      have h1 := norm_sub_le 1 Complex.I
      have h2 := norm_sub_norm_le 2 Complex.I
      norm_num at h1 h2
      refine ⟨by linarith, ?_, by norm_num⟩
      rw [show 1 - Complex.I + 1 = 2 - Complex.I by ring]
      linarith
    exact ⟨b.symm ⟨_, h⟩, (hmB _).2 (by simp)⟩
  obtain ⟨E, _, _, _, _, _, oE, p, α, β, hα, hβ, hαβ, hαβo⟩ :=
    exists_bundle (A := A) (B := B) (g := g) oP oF ⟨_, hA0⟩ hB0 hAB hg ho
  have hα' (z : pants) : z ∈ (α.homeomorphComp b).baseSet ↔ |(z : ℂ).re| ≠ 1 ∨ 0 < (z : ℂ).im := by
    change b.symm z ∈ α.baseSet ↔ _
    rw [hα, SetLike.mem_coe, hmA, b.apply_symm_apply]
  have hβ' (z : pants) : z ∈ (β.homeomorphComp b).baseSet ↔
      |(|(z : ℂ).re| - 1)| < 1 / 2 ∧ (z : ℂ).im < 0 := by
    change b.symm z ∈ β.baseSet ↔ _
    rw [hβ, SetLike.mem_coe, hmB, b.apply_symm_apply]
  have hab {z : E} (h1 : (b (p z) : ℂ).im < 0) (h2 : 1 / 2 < |(b (p z) : ℂ).re|)
      (h3 : |(b (p z) : ℂ).re| < 3 / 2) (h4 : |(b (p z) : ℂ).re| ≠ 1) :
      (β z).2 = g (p z) (α z).2 :=
    hαβ z ((hmA _).2 (.inl h4)) ((hmB _).2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, h1⟩)
  have hβ1 (z : pants) (h1 : |(z : ℂ).re| = 1) (h2 : (z : ℂ).im < 0) :
      z ∈ (β.homeomorphComp b).baseSet := (hβ' z).2 ⟨by rw [h1]; norm_num, h2⟩
  have htriv (e : Trivialization F p) (he : e = α ∨ e = β) :
      IsOrientedTrivialization oF oE (e.homeomorphComp b) := by
    intro z hz
    have hz' : p z ∈ e.baseSet := by
      have h : b.symm (b (p z)) ∈ e.baseSet := hz
      rwa [b.symm_apply_apply] at h
    obtain ⟨hd, ho'⟩ := hαβo e he z hz'
    have hb1 := (hb.mdifferentiable (by simp) (e z).1)
    have h1 : (fun y => (((b ∘ p) y : ℂ), (e.homeomorphComp b y).2)) =ᶠ[𝓝 z]
        Prod.map (fun x => (b x : ℂ)) id ∘ e := by
      filter_upwards [e.open_source.mem_nhds (e.mem_source.2 hz')] with y hy
      exact Prod.ext (congrArg (fun x => (b x : ℂ)) (e.coe_fst hy).symm) rfl
    exact ⟨((hb.prodMap contMDiff_id).contMDiffAt.comp z hd).congr_of_eventuallyEq h1,
      ((Manifold.Orientation.PreservesAt.prodMap (hbo _) (oF.preservesAt_id _) hb1
        mdifferentiableAt_id).comp ho' (hb1.prodMap mdifferentiableAt_id)
          (hd.mdifferentiableAt (by simp))).congr_of_eventuallyEq h1.symm⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oE, b ∘ p,
    fun z => ?_, α.homeomorphComp b, (hα ▸ hA0 : b.symm origin ∈ α.baseSet), htriv α (.inl rfl),
    ?_, ?_⟩
  · rcases hAB (b.symm z) with h | h
    · exact ⟨α.homeomorphComp b, (hα ▸ h : b.symm z ∈ α.baseSet), htriv α (.inl rfl)⟩
    · exact ⟨β.homeomorphComp b, (hβ ▸ h : b.symm z ∈ β.baseSet), htriv β (.inr rfl)⟩
  · refine mod_cast isMonodromy_of_cut (c := -1) (.inr rfl) f.toHomeomorph (fun z => (hα' z).2) hβ1
      (fun z h1 ⟨h2, h3⟩ => ?_) fun z h1 ⟨h2, h3⟩ => ?_ <;> rw [Function.comp_apply] at h1 h2 h3
    · have h4 := abs_of_neg (h3.trans neg_one_lt_zero)
      refine (hab h1 ?_ ?_ ?_).trans (congrArg (fun k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F => k (α z).2) (if_pos h3))
      · linarith
      · linarith
      · exact h4.trans_ne (by linarith : 1 < -(b (p z) : ℂ).re).ne'
    · have h4 := abs_of_neg (h3.trans (by norm_num))
      refine (hab h1 ?_ ?_ ?_).trans (congrArg (fun k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F => k (α z).2)
        ((if_neg h2.not_gt).trans (if_neg fun h => ?_)))
      · linarith
      · linarith
      · exact h4.trans_ne (by linarith : -(b (p z) : ℂ).re < 1).ne
      · linarith [h.1]
  · refine mod_cast isMonodromy_of_cut (c := 1) (.inl rfl) h.toHomeomorph (fun z => (hα' z).2) hβ1
      (fun z h1 ⟨h2, h3⟩ => ?_) fun z h1 ⟨h2, h3⟩ => ?_ <;> rw [Function.comp_apply] at h1 h2 h3
    · have h4 := abs_of_pos (a := (b (p z) : ℂ).re) (by linarith)
      refine (hab h1 ?_ ?_ ?_).trans (congrArg (fun k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F => k (α z).2)
        ((if_neg ?_).trans (if_pos ⟨?_, h3⟩)))
      · linarith
      · linarith
      · exact h4.trans_ne h3.ne
      · linarith
      · linarith
    · have h4 := abs_of_pos (a := (b (p z) : ℂ).re) (by linarith)
      refine (hab h1 ?_ ?_ ?_).trans (congrArg (fun k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F => k (α z).2)
        ((if_neg ?_).trans (if_neg fun h => ?_)))
      · linarith
      · linarith
      · exact h4.trans_ne h2.ne'
      · linarith
      · linarith [h.2]

/-- Two orientation preserving diffeomorphisms `f` and `h` of the closed oriented surface `F` are
the monodromies of a surface bundle over the pair of pants. -/
theorem exists_isPantsBundle [T2Space F] [CompactSpace F] [Nonempty F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (oF : Manifold.Orientation (𝓡 2) F) (f h : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (hf : oF.Preserves oF f)
    (hh : oF.Preserves oF h) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : CompactSpace E) (_ : T2Space E)
      (_ : ChartedSpace (EuclideanHalfSpace 4) E) (_ : IsManifold (𝓡∂ 4) ∞ E)
      (oE : Manifold.Orientation (𝓡∂ 4) E) (p : E → pants), IsPantsBundle oF oE p f h := by
  obtain ⟨E, _, _, _, _, _, oE, p, h1, e, h2, h3, h4⟩ := exists_orientedBundle oF f h hf hh
  exact ⟨E, _, inferInstance, inferInstance, _, inferInstance, oE, p,
    fun b => (h1 b).imp fun _ h => h.1, e, h2, fun x hx => (h3 x (hx ▸ h2)).2, h4⟩

end FurtherNotions.PantsBundle
