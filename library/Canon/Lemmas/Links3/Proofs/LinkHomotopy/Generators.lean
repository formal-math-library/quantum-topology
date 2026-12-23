/-
The generators over points of a circle are the string links of the full twists of two strands.
-/
import Canon.Lemmas.Links3.Proofs.LinkHomotopy.TwistLassos
import Canon.Lemmas.LinkHomotopy.Decide.Standard
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup

/-!
# String links of full twists

A loop of configurations in the closed disc traces a string link.  Over points that follow one
another counterclockwise on a half circle, the loops of the full twist of the strands `s` and `t`
trace string links of the class `LinkHomotopy.gen p s t`.

## Main definitions and results

* `Published3.Links.traceConfig`.
* `Published3.Links.gen_eq_mk_traceConfig`: the agreement.
* `Published3.Links.isCounterclockwise_stdPoints`: it applies to the rational points.
-/

open Set Function
open scoped unitInterval ComplexConjugate
open DiscStringLink (openDisc centres)
open LinkHomotopy (Config ConfigClass centres_injective)
open Published3.Links.HalfTurns

noncomputable section

namespace Published3.Links

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The points of a string link as an ordered configuration. -/
abbrev basePoints (p : Fin n ↪ openDisc) : TopCat.configurationSpace (Fin n) ℂ :=
  ⟨centres p, centres_injective p⟩

/-- The string link traced by a loop of configurations in the closed disc. -/
def traceConfig (γ : Path (basePoints p) (basePoints p)) (h : ∀ t i, ‖(γ t).1 i‖ ≤ 1) :
    Config (centres p) :=
  Config.ofPlanar
    (fun i => ⟨fun t => (γ t).1 i,
      (continuous_apply i).comp (continuous_subtype_val.comp γ.continuous)⟩)
    (fun i => by simp) (fun i => by simp) (fun i t => mem_closedBall_zero_iff.2 (h t i))
    fun _ _ hij t => (γ t).2.ne hij

/-- A continuous family of loops in the disc traces link-homotopic string links. -/
theorem traceConfig_homotopic_of_family (Γ : I → Path (basePoints p) (basePoints p))
    (hc : Continuous fun z : I × I => Γ z.1 z.2) (h : ∀ u t i, ‖(Γ u t).1 i‖ ≤ 1) :
    (traceConfig (Γ 0) (h 0)).Homotopic (traceConfig (Γ 1) (h 1)) :=
  Config.homotopic_of_family (fun u => traceConfig (Γ u) (h u)) fun i =>
    ((continuous_apply i).comp (continuous_subtype_val.comp hc)).prodMk
      (continuous_subtype_val.comp continuous_snd)

/-- The loop squeezed towards the disc of radius one half, which contains its base points. -/
def squeezeLoop (hp : ∀ i, ‖centres p i‖ = 1 / 2) (u : I)
    (γ : Path (basePoints p) (basePoints p)) : Path (basePoints p) (basePoints p) where
  toFun t := ⟨fun i => ConfigurationSpace.squeeze (1 / 2) u ((γ t).1 i), fun _ _ e => (γ t).2
    (ConfigurationSpace.squeeze_injective (by norm_num) (by norm_num) u.2 e)⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_tuple fun i =>
    (ConfigurationSpace.continuous_squeeze (by norm_num) (by norm_num)).comp
      (continuous_const.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp γ.continuous)))
  source' := Subtype.ext (funext fun i => by
    rw [γ.source]
    exact ConfigurationSpace.squeeze_of_le _ (hp i).le)
  target' := Subtype.ext (funext fun i => by
    rw [γ.target]
    exact ConfigurationSpace.squeeze_of_le _ (hp i).le)

/-- Over points of the circle of radius one half, loops in the disc whose classes agree without the
order of the points trace link-homotopic string links. -/
theorem traceConfig_homotopic (hp : ∀ i, ‖centres p i‖ = 1 / 2)
    {γ δ : Path (basePoints p) (basePoints p)} (hγ : ∀ t i, ‖(γ t).1 i‖ ≤ 1)
    (hδ : ∀ t i, ‖(δ t).1 i‖ ≤ 1)
    (h : cls (γ.map UnorderedConfigurationSpace.continuous_mk) =
      cls (δ.map UnorderedConfigurationSpace.continuous_mk)) :
    (traceConfig γ hγ).Homotopic (traceConfig δ hδ) := by
  have r0 : (0 : ℝ) < 1 / 2 := by norm_num
  have r1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨H⟩ : γ.Homotopic δ := Path.Homotopic.Quotient.eq.1
    ((UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n)
      (M := ℂ)).injective_path_homotopic_map _ _ (MulOpposite.op_injective h))
  have hsq := ConfigurationSpace.continuous_squeeze r0 r1
  have hS : ∀ (ε : Path (basePoints p) (basePoints p)) (hε : ∀ t i, ‖(ε t).1 i‖ ≤ 1)
      (hε' : ∀ t i, ‖(squeezeLoop hp 1 ε t).1 i‖ ≤ 1),
      (traceConfig ε hε).Homotopic (traceConfig (squeezeLoop hp 1 ε) hε') := fun ε hε _ => by
    have e0 : squeezeLoop hp 0 ε = ε := Path.ext (funext fun t => Subtype.ext (funext fun i =>
      ConfigurationSpace.squeeze_zero (1 / 2) ((ε t).1 i)))
    have := traceConfig_homotopic_of_family (fun u => squeezeLoop hp u ε)
      (UnorderedConfigurationSpace.continuous_tuple fun i => hsq.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk ((continuous_apply i).comp
          (continuous_subtype_val.comp (ε.continuous.comp continuous_snd)))))
      fun u t i => (ConfigurationSpace.norm_squeeze_le r0 r1 u.2 _).trans (hε t i)
    simpa only [e0] using this
  have hn : ∀ (ε : Path (basePoints p) (basePoints p)) t i, ‖(squeezeLoop hp 1 ε t).1 i‖ ≤ 1 :=
    fun ε t i => (ConfigurationSpace.norm_squeeze_one_lt r0 r1 _).le
  have hH := traceConfig_homotopic_of_family (fun u => squeezeLoop hp 1 (H.eval u))
    (UnorderedConfigurationSpace.continuous_tuple fun i => hsq.comp
      (continuous_const.prodMk ((continuous_apply i).comp
        (continuous_subtype_val.comp H.continuous)))) fun u => hn _
  simp only [Path.Homotopy.eval_zero, Path.Homotopy.eval_one] at hH
  exact (hS γ hγ (hn γ)).trans (hH.trans (hS δ hδ (hn δ)).symm)

/-- A loop in the disc with the class of a lasso traces a string link of the class of the lasso. -/
theorem mk_traceConfig_eq_gen (hp : IsCounterclockwise (centres p)) {s t : Fin n} (hst : s ≠ t) :
    ∃ (h : Sees (centres p) s t) (τ : I) (hτ : IsNear (centres p) s t τ)
      (hn : ∀ v i, ‖(lassoTuple (centres_injective p) h hτ v).1 i‖ ≤ 1),
      ConfigClass.mk (traceConfig (lassoTuple (centres_injective p) h hτ) hn) =
        LinkHomotopy.gen p s t := by
  obtain ⟨τ, hτ⟩ := LinkHomotopy.exists_isLassoAt p hst
  have hmem := hτ.lassoPath_mem hp.1
  refine ⟨hp.sees hst, τ, ⟨hτ.2.1, fun l _ hl => ?_⟩, fun v i => ?_, ?_⟩
  · rw [← LinkHomotopy.norm_straightArc_sub]
    exact hτ.2.2.2 l hl
  · show ‖update (centres p) s (lasso (centres p) s t τ v) i‖ ≤ 1
    rcases eq_or_ne i s with rfl | hi
    · rw [update_self]
      exact (hmem v).1.le
    · rw [update_of_ne hi, hp.1]
      norm_num
  · rw [LinkHomotopy.gen_eq hp.1 hτ]
    refine congrArg ConfigClass.mk (LinkHomotopy.Config.ext fun i v => ?_)
    refine Prod.ext (?_ : update (centres p) s (lasso (centres p) s t τ v) i = _) ?_
    · rcases eq_or_ne i s with rfl | hi
      · rw [update_self, LinkHomotopy.loopConfig_path_self]
        rfl
      · rw [update_of_ne hi, LinkHomotopy.loopConfig_path_of_ne _ _ hi]
    · rfl

/-- **The generators are the full twists.**  Over points that follow one another counterclockwise on
a half circle, the isomorphism of the braid group with the fundamental group of the unordered
configurations that sends Artin's generators to the half turns of neighbours sends the full twist of
the strands `s` and `t` to classes of loops of ordered configurations in the disc, and all of these
trace string links of the class `LinkHomotopy.gen p s t`. -/
theorem gen_eq_mk_traceConfig (hp : IsCounterclockwise (centres p)) :
    ∃ φ : Braid.BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (conf (centres p) hp.isClear.1))ᵐᵒᵖ,
      Bijective φ ∧ (∀ i, φ (Braid.BraidGroup.σ i) = cls (turnLoop hp.isClear i)) ∧
        ∀ s t : Fin n,
          (∃ γ : Path (basePoints p) (basePoints p), (∀ v i, ‖(γ v).1 i‖ ≤ 1) ∧
            cls (γ.map UnorderedConfigurationSpace.continuous_mk) =
              φ (Braid.PureBraidGroup.A s t)) ∧
          ∀ (γ : Path (basePoints p) (basePoints p)) (h : ∀ v i, ‖(γ v).1 i‖ ≤ 1),
            cls (γ.map UnorderedConfigurationSpace.continuous_mk) =
              φ (Braid.PureBraidGroup.A s t) →
            ConfigClass.mk (traceConfig γ h) = LinkHomotopy.gen p s t := by
  obtain ⟨φ, hφ, hσ, hA⟩ := hp.exists_hom_A
  refine ⟨φ, hφ, hσ, fun s t => ?_⟩
  obtain ⟨δ, hδ, hcls, hgen⟩ : ∃ (δ : Path (basePoints p) (basePoints p))
      (h : ∀ v i, ‖(δ v).1 i‖ ≤ 1), cls (δ.map UnorderedConfigurationSpace.continuous_mk) =
        φ (Braid.PureBraidGroup.A s t) ∧
      ConfigClass.mk (traceConfig δ h) = LinkHomotopy.gen p s t := by
    rcases eq_or_ne s t with rfl | hst
    · refine ⟨Path.refl _, fun v i => (hp.1 i).le.trans (by norm_num), ?_, ?_⟩
      · rw [Braid.PureBraidGroup.A_self, map_one]
        rfl
      · rw [LinkHomotopy.gen, dif_neg fun h => h.2.choose_spec.1 rfl]
        rfl
    · obtain ⟨h, τ, hτ, hn, hgen⟩ := mk_traceConfig_eq_gen hp hst
      exact ⟨_, hn, hA s t h τ hτ, hgen⟩
  exact ⟨⟨δ, hδ, hcls⟩, fun γ h hγ => (LinkHomotopy.ConfigClass.mk_eq_mk_iff.2
    (traceConfig_homotopic hp.1 h hδ (hγ.trans hcls.symm))).trans hgen⟩

/-- The rational points of the circle follow one another counterclockwise on a half circle. -/
theorem isCounterclockwise_stdPoints (n : ℕ) :
    IsCounterclockwise (centres (LinkHomotopy.stdPoints n)) := by
  refine ⟨LinkHomotopy.onCircle_stdPoints n, fun j k hjk => ?_⟩
  have hlt : (j : ℝ) < k := by exact_mod_cast hjk
  have e : (conj (LinkHomotopy.ratPoint (j : ℕ)) * LinkHomotopy.ratPoint (k : ℕ)).im =
      ((k : ℝ) - j) * (1 + j * k) / (2 * (1 + (j : ℝ) ^ 2) * (1 + (k : ℝ) ^ 2)) := by
    have hj : (1 : ℝ) + (j : ℝ) ^ 2 ≠ 0 := by positivity
    have hk : (1 : ℝ) + (k : ℝ) ^ 2 ≠ 0 := by positivity
    simp only [LinkHomotopy.ratPoint, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    field_simp
    ring
  rw [LinkHomotopy.centres_stdPoints, LinkHomotopy.centres_stdPoints, e]
  have := sub_pos.2 hlt
  positivity

end Published3.Links

end
