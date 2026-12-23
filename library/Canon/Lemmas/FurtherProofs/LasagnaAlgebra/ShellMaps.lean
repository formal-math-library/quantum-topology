/-
The exact values of oriented shells in the lasagna machine.
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.ShellSphere
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.OrientedShell

/-!
# Values of oriented shells

The value of the reading of an oriented shell, or of a shell over a product, is the map of its
cobordism.  No hypothesis on the signs of the theory is needed.

## Main results

* `FurtherProofs.LasagnaAlgebra.pathMap_eq_map`: the slab through the shell.
* `FurtherProofs.LasagnaAlgebra.sphereValue_eq_map`: the value in the sphere.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Knot Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

open CappedSystem (slabPath slabPath_zero slabPath_one slabPath_eq slabHeight contDiff_slabHeight)

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ} {L M : SpaceLink}
  {S : LinkCobordism L.2 M.2}

/-- Along the times of a slab a cobordism keeps its isotopy class. -/
theorem exists_slab_cobordism (S : LinkCobordism L.2 M.2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ (S' : LinkCobordism L.2 M.2), S'.IsotopicB S ∧
      (LevelFamily.ofCobordism S).IsTransversal
        (fun u => shellTime (slabHeight (-3 / 4) τ u)) ∧
      (LevelFamily.ofCobordism S).IsPathCobordism
        (fun u => shellTime (slabHeight (-3 / 4) τ u)) S' ∧
      (LevelFamily.ofCobordism S).IsLevelLink 0 L ∧
      (LevelFamily.ofCobordism S).IsLevelLink 1 M := by
  obtain ⟨τ₀, h00, h01, -, hmono, hsplit, hr0, hr1, hτ₀, hS⟩ := LevelFamily.exists_profile S
  set W := LevelFamily.ofCobordism S
  set θ : ℝ → ℝ := fun u => shellTime (slabHeight (-3 / 4) τ u)
  have hθs : ContDiff ℝ ∞ θ := contDiff_shellTime.comp (contDiff_slabHeight _ _)
  have hθ0 : ∀ u ≤ (1 / 8 : ℝ), θ u = 0 := fun u hu => by
    simp only [θ, slabHeight, restProfile_of_le hu]
    exact shellTime_of_le (by linarith)
  have hθ1 : ∀ u, (7 / 8 : ℝ) ≤ u → θ u = 1 := fun u hu => by
    simp only [θ, slabHeight, restProfile_of_ge hu]
    exact shellTime_of_ge (by linarith [hτ.1])
  obtain ⟨ε, hε, he0, he1⟩ := hτ₀.2.1
  set δ := min ε (1 / 8)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  -- the homotopy of the times
  set H : ℝ → ℝ → ℝ := fun u t => (1 - u) * θ t + u * τ₀ t
  have hlow : ∀ t < δ, θ t = 0 ∧ τ₀ t = 0 := fun t ht =>
    ⟨hθ0 t (ht.le.trans (min_le_right _ _)), (he0 t (ht.trans_le (min_le_left _ _))).trans h00⟩
  have hhigh : ∀ t > 1 - δ, θ t = 1 ∧ τ₀ t = 1 := fun t ht =>
    ⟨hθ1 t (by linarith [min_le_right ε (1 / 8)]),
      (he1 t (by linarith [min_le_left ε (1 / 8)])).trans h01⟩
  have hl : ∀ u t, t < δ → H u t = 0 := fun u t ht => by
    simp [H, (hlow t ht).1, (hlow t ht).2]
  have hh : ∀ u t, 1 - δ < t → H u t = 1 := fun u t ht => by
    simp [H, (hhigh t ht).1, (hhigh t ht).2]
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, W.IsTransversal (H u) := fun u hu => by
    refine LevelFamily.isTransversal_of_deriv ((contDiff_const.mul hθs).add
      (contDiff_const.mul hτ₀.1)) ⟨δ, hδ, fun t ht => (hl u t ht).trans (hl u 0 hδ).symm,
        fun t ht => (hh u t ht).trans (hh u 1 (by linarith)).symm⟩ (fun _ => mem_univ _)
      fun t => ?_
    refine or_iff_not_imp_left.2 fun hd0 => ?_
    have hd : deriv (fun t => (1 - u) * θ t + u * τ₀ t) t =
        (1 - u) * deriv θ t + u * deriv τ₀ t :=
      (((hθs.differentiable (by simp) t).hasDerivAt.const_mul (1 - u)).add
        ((hτ₀.1.differentiable (by simp) t).hasDerivAt.const_mul u)).deriv
    obtain ⟨hθd, hθc⟩ := deriv_shellTime_slabHeight hτ t
    have hsum : (1 - u) * deriv θ t + u * deriv τ₀ t = 0 := hd ▸ not_not.1 hd0
    have hθd' : 0 ≤ deriv θ t := hθd
    have h1 : (1 - u) * deriv θ t = 0 := by
      linarith [mul_nonneg hu.1 (hmono t), mul_nonneg (sub_nonneg.2 hu.2) hθd']
    have h2 : u * deriv τ₀ t = 0 := by linarith
    show W.IsRegular ((1 - u) * θ t + u * τ₀ t)
    rcases hu.1.eq_or_lt with rfl | hu0
    · rcases hθc.resolve_left (not_not.2 (by simpa using h1)) with e | e
      · rw [show θ t = 0 from e.2]; simpa using hr0
      · rw [show θ t = 1 from e.2]; simpa using hr1
    have hτc := (hsplit t).resolve_left (not_not.2 ((mul_eq_zero.1 h2).resolve_left hu0.ne'))
    rcases hu.2.eq_or_lt with rfl | hu1
    · rcases hτc with e | e
      · rw [e.2]; simpa using hr0
      · rw [e.2]; simpa using hr1
    have hθc' := hθc.resolve_left
      (not_not.2 ((mul_eq_zero.1 h1).resolve_left (by linarith)))
    rcases hθc' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hτc with ⟨c, d⟩ | ⟨c, d⟩
    · rw [show θ t = 0 from b, d]; simpa using hr0
    · linarith
    · linarith
    · rw [show θ t = 1 from b, d]; simpa using hr1
  have hH0 : H 0 = θ := by funext t; simp [H]
  have hH1 : H 1 = τ₀ := by funext t; simp [H]
  have hθT : W.IsTransversal θ := hH0 ▸ hW 0 ⟨le_rfl, zero_le_one⟩
  have hL : W.IsLevelLink 0 L := h00 ▸ hS.isLevelLink_zero hτ₀
  have hM : W.IsLevelLink 1 M := h01 ▸ hS.isLevelLink_one hτ₀
  obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hθT
    (show W.IsLevelLink (θ 0) L by rw [hθ0 0 (by norm_num)]; exact hL)
    (show W.IsLevelLink (θ 1) M by rw [hθ1 1 (by norm_num)]; exact hM)
  exact ⟨S', LevelFamily.isotopicB_of_homotopy
    (((contDiff_const.sub contDiff_fst).mul (hθs.comp contDiff_snd)).add
      (contDiff_fst.mul (hτ₀.1.comp contDiff_snd))) hW
    ⟨δ, hδ, fun u t => ⟨fun ht => (hl u t ht).trans (hl 0 0 hδ).symm,
      fun ht => (hh u t ht).trans (hh 0 1 (by linarith)).symm⟩⟩ S' S
    (hH0.symm ▸ hS') (hH1.symm ▸ hS), hθT, hS', hL, hM⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : Type} [Field k]
  {A : SpaceTheory k}

/-- **The slab through an oriented shell, or a shell over a product, is the cobordism.** -/
theorem pathMap_eq_map (h : IsShellOver E r S) (ho : IsProductOver S ∨ OrientsOver E r S)
    (hK : IsSkyImage K L) (hT : IsSkyImage T M) (p : P) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2))
    (hle : (-3 / 4 : ℝ) ≤ τ) (h₀ : (h.system P).IsLevel ∅ (p, -3 / 4))
    (h₁ : (h.system P).IsLevel ∅ (p, τ)) (n : ℤ) :
    A.pathMap ((h.system P).isTransversal_slabPath hle h₀ h₁)
        (by rw [slabPath_zero]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩)
        (by rw [slabPath_one]; exact h.isLevelLink_outer hT p (by linarith [hτ.1])) n =
      A.map S n := by
  set γ := slabPath p (-3 / 4) τ
  have hγ := (h.system P).isTransversal_slabPath hle h₀ h₁
  have hL : ((h.system P).family ∅).IsLevelLink (γ 0) L := by
    simp only [γ, slabPath_zero]; exact h.isLevelLink_inner hK p ⟨le_rfl, by norm_num⟩
  have hM : ((h.system P).family ∅).IsLevelLink (γ 1) M := by
    simp only [γ, slabPath_one]; exact h.isLevelLink_outer hT p (by linarith [hτ.1])
  obtain ⟨S₁, hiso, hθT, hS₁, hl, hm⟩ := exists_slab_cobordism S hτ
  rcases ho with hprod | ho
  · obtain ⟨S', hS'⟩ := LevelFamily.exists_pathCobordism hγ hL hM
    rw [A.pathMap_eq hγ hL hM hS', A.map_isotopic' S' S]
    refine IsProductOver.isotopicB (fun t x => ?_) hprod
    have hge : (-3 / 4 : ℝ) ≤ slabHeight (-3 / 4) τ t :=
      le_add_of_nonneg_right (mul_nonneg (restProfile_mem_Icc t).1 (sub_nonneg.2 hle))
    rw [hS'.1]
    show (slabPath p (-3 / 4) τ t, x) ∈ ((h.system P).family ∅).carrier ↔ _
    rw [congrFun (slabPath_eq p (-3 / 4) τ) t, h.mem_family_empty_iff, h.shellMap_mem_iff,
      shellScale_of_ge hge, inv_one, one_smul]
    exact (and_iff_right (show -1 < slabHeight (-3 / 4) τ t by linarith)).trans (hprod _ x)
  · rw [A.pathMap_eq hγ hL hM
      (hS₁.congr hθT hγ (agreeAlong_slab h ho hK hT p hτ hl hm)), A.map_isotopic' _ _ hiso]

variable [FiniteDimensional ℝ P]

/-- **The value of an oriented shell in the sphere is the map of its cobordism.** -/
theorem sphereValue_eq_map (h : IsShellOver E r S) (ho : IsProductOver S ∨ OrientsOver E r S)
    (hK : IsSkyImage K L) (hT : IsSkyImage T M) (Bs : SphereTheory A)
    (Bp : FloerLinks.LasagnaMachine.BallProduct A) (p : P) {d : Unit → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (v : ∀ i, Bs.space (mirrorRound K) (d i)) :
    FloerLinks.LasagnaMachine.Reading.sphereValue (h.reading P) Bs Bp p e v =
      Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
        (Manifold.Orientation.preserves_diffeomorph_refl _) M.round (mirrorRound T)
        (h.isImage_refl_outer hT) m ((Bs.chart M m).symm (A.map S m
          (A.castDeg (by rw [← e, Fintype.sum_unique]) (Bs.chart L (d ())
            ((Bs.transport (Diffeomorph.refl (𝓡 3) S3 ∞)
              (Manifold.Orientation.preserves_diffeomorph_refl _) L.round (mirrorRound K)
              (h.isImage_refl_inner hK) (d ())).symm (v ())))))) := by
  have h₀ := h.isLevel_rest (0 : P) (t := -3 / 4) (by norm_num) (Or.inl (by norm_num))
  have h₁ := h.isLevel_rest (0 : P) (t := 1 / 2) (by norm_num) (Or.inr (by norm_num))
  rw [FloerLinks.LasagnaMachine.Reading.sphereValue_eq (h.reading P) Bs Bp p 0]
  have ha : ∀ i, ((0 : P), (h.system P).height i 0 + (h.system P).cap i 0 / 2) ∈
      ((h.system P).sect i).dom := fun i => CappedSystem.SphereEnds.mid_mem (X := h.system P) i 0
  have hempty := fun (s : ℝ) (hs : s ≤ (h.system P).height () 0 + (h.system P).cap () 0 / 2) x =>
    h.notMem_family_univ (ha ()) hs x
  have hlev := (h.system P).isLevel_single ha (hempty _ le_rfl)
  have hlink := (h.system P).isLevelLink_single ha (hempty _ le_rfl)
  have hh : (h.system P).height () 0 + (h.system P).cap () 0 / 2 ≤ -3 / 4 := by
    have h8 : 8 * (h.reading P).toConed.capOf (0 : P) ≤ 1 / 8 :=
      ((h.reading P).toConed.capOf_le (0 : P)).1
    show -1 + (h.reading P).toConed.capOf (0 : P) / 2 ≤ -3 / 4
    linarith
  refine (congrArg ((h.reading P).ends.topClass Bs 0 m)
    (FloerLinks.LasagnaMachine.CappedSystem.value_single (h.system P) Bp ha hempty
      ((h.reading P).isLevel_empty 0 one_pos) (hh.trans (by norm_num))
      (injective_of_subsingleton orderRank) e fun i =>
        (h.reading P).ends.sectClass Bs (ha i) (d i) (v i))).trans ?_
  have hM := h.isLevelLink_outer hT (0 : P) (t := 1 / 2) (by norm_num)
  have hL := h.isLevelLink_inner hK (0 : P) (t := -3 / 4) ⟨le_rfl, by norm_num⟩
  have hdm : d () = m := by rw [← e, Fintype.sum_unique]
  subst hdm
  simp only [SpaceTheory.castDeg_rfl]
  rw [← LinearMap.congr_fun ((h.system P).pathMap_slab_join A hh (by norm_num) hlev h₀
    ((h.reading P).isLevel_empty 0 one_pos) hlink hL ((h.system P).isLevelLink_link _) (d ())) _,
    LinearMap.comp_apply]
  erw [h.pathMap_sectClass hK Bs (ha ()) hh hlev hlink h₀]
  rw [← LinearMap.congr_fun ((h.system P).pathMap_slab_join A (show (-3 / 4 : ℝ) ≤ 1 /
      2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) h₀ h₁ ((h.reading P).isLevel_empty 0 one_pos) hL hM
    ((h.system P).isLevelLink_link _) (d ())) _, LinearMap.comp_apply,
    pathMap_eq_map h ho hK hT (0 : P) (τ := 1 / 2) ⟨by norm_num, le_rfl⟩ (by norm_num) h₀ h₁]
  exact h.topClass_pathMap hT Bs 0 h₁ (by norm_num) (d ()) _

end FurtherProofs.LasagnaAlgebra

end
