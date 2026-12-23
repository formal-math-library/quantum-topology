import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Sections

/-!
# Segments in families of manifolds with walls

In a chart of a family of manifolds with walls the points near the centre are joined by segments.
The complement of the walls is divided there by the sign of the height, and segments between points
with heights of the same sign do not meet the walls, unless they lie in them.

## Main results

* `HigherFusion.WalledFamily.IsManifold.exists_segment`
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace HigherFusion

variable {Q : ParameterSpace}

/-- The parameter at the time `τ` on the way from `b` to `b'`. -/
def ParameterSpace.between (Q : ParameterSpace) (b b' : Q.Point) (τ : ℝ) : Q.Point :=
  Q.retract (AffineMap.lineMap (Q.vec b) (Q.vec b') τ)

theorem ParameterSpace.continuous_between :
    Continuous fun x : (Q.Point × Q.Point) × ℝ => Q.between x.1.1 x.1.2 x.2 := by
  refine Q.continuous_retract.comp ?_
  simp only [AffineMap.lineMap_apply_module]
  have h1 := Q.continuous_vec.comp
    (continuous_fst.comp (continuous_fst (X := Q.Point × Q.Point) (Y := ℝ)))
  have h2 := Q.continuous_vec.comp
    (continuous_snd.comp (continuous_fst (X := Q.Point × Q.Point) (Y := ℝ)))
  have h3 := continuous_snd (X := Q.Point × Q.Point) (Y := ℝ)
  exact ((continuous_const.sub h3).smul h1).add (h3.smul h2)

theorem ParameterSpace.between_zero (b b' : Q.Point) : Q.between b b' 0 = b := by
  rw [between, AffineMap.lineMap_apply_zero, Q.retract_vec]

theorem ParameterSpace.between_one (b b' : Q.Point) : Q.between b b' 1 = b' := by
  rw [between, AffineMap.lineMap_apply_one, Q.retract_vec]

theorem ParameterSpace.between_self (b : Q.Point) (τ : ℝ) : Q.between b b τ = b := by
  rw [between, AffineMap.lineMap_same_apply, Q.retract_vec]

/-- Between two numbers there are only numbers with the sign of the second one, if the first one is
zero or has the same sign. -/
theorem sign_lineMap {a b τ : ℝ} (hτ : τ ∈ Ioc 0 1)
    (h : a = 0 ∨ SignType.sign a = SignType.sign b) :
    SignType.sign (AffineMap.lineMap a b τ) = SignType.sign b := by
  have e : AffineMap.lineMap a b τ = (1 - τ) * a + τ * b := AffineMap.lineMap_apply_module a b τ
  have h0 : 0 ≤ 1 - τ := sub_nonneg.2 hτ.2
  rw [e]
  rcases h with rfl | h
  · rw [mul_zero, zero_add, sign_mul, sign_pos hτ.1, one_mul]
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [sign_neg hb] at h ⊢
    exact sign_neg (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos h0 (sign_eq_neg_one_iff.1 h).le)
        (mul_neg_of_pos_of_neg hτ.1 hb))
  · rw [sign_zero] at h
    rw [sign_eq_zero_iff.1 h, mul_zero, mul_zero, add_zero]
  · rw [sign_pos hb] at h ⊢
    exact sign_pos (add_pos_of_nonneg_of_pos (mul_nonneg h0 (sign_eq_one_iff.1 h).le)
      (mul_pos hτ.1 hb))

namespace WalledFamily

variable {W : WalledFamily Q} {B D : Set Q.Point} {w₀ : Q.Points W.dim}

/-- **Segments near a point**, over a set `D` of parameters. The map `S` joins the points near `w₀`.
They fall into three parts `K s`, each inside the walls or off the walls. The segments from `w₀` to
a point of a part, and those between points of the same part, run in this part and near `w₀`. -/
theorem IsManifold.exists_segment (hW : W.IsManifold B) (hw₀ : w₀ ∈ W.space) (hDB : D ⊆ B)
    (hD : ∀ b ∈ insert w₀.2 D, ∀ b' ∈ D, ∀ τ ∈ Ioc (0 : ℝ) 1, Q.between b b' τ ∈ D) :
    ∃ (S : (Q.Points W.dim × Q.Points W.dim) × ℝ → Q.Points W.dim)
      (K : SignType → Set (Q.Points W.dim)), (∀ τ, S ((w₀, w₀), τ) = w₀) ∧
      (∀ᶠ w in 𝓝[W.space] w₀, w.2 ∈ D → ∃ s, w ∈ K s) ∧
      ∀ s, (K s ⊆ W.wall ∨ K s ⊆ W.space \ W.wall) ∧ (∀ w ∈ K s, w.2 ∈ D) ∧
        ∀ O ∈ 𝓝 w₀, ∃ N ∈ 𝓝 w₀,
          ContinuousOn S ((insert w₀ (N ∩ K s) ×ˢ insert w₀ (N ∩ K s)) ×ˢ I) ∧
          ∀ w ∈ insert w₀ (N ∩ K s), ∀ w' ∈ N ∩ K s, S ((w, w'), 0) = w ∧ S ((w, w'), 1) = w' ∧
            ∀ τ ∈ Ioc (0 : ℝ) 1, S ((w, w'), τ) ∈ O ∩ K s := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt w₀ hw₀
  let y (z : (Q.Points W.dim × Q.Points W.dim) × ℝ) : (Fin 3 → ℝ) × Q.Vec :=
    (AffineMap.lineMap (φ (Q.toVec z.1.1)) (φ (Q.toVec z.1.2)) z.2,
      Q.vec (Q.between z.1.1.2 z.1.2.2 z.2))
  let S (z : (Q.Points W.dim × Q.Points W.dim) × ℝ) : Q.Points W.dim :=
    (κ (y z), Q.between z.1.1.2 z.1.2.2 z.2)
  have hb : Continuous fun z : (Q.Points W.dim × Q.Points W.dim) × ℝ =>
      Q.between z.1.1.2 z.1.2.2 z.2 := Q.continuous_between.comp
    (((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
  have hyc {z : (Q.Points W.dim × Q.Points W.dim) × ℝ}
      (h1 : ContinuousAt φ (Q.toVec z.1.1)) (h2 : ContinuousAt φ (Q.toVec z.1.2)) :
      ContinuousAt y z := by
    have h3 : ContinuousAt (fun z : (Q.Points W.dim × Q.Points W.dim) × ℝ =>
        φ (Q.toVec z.1.1)) z :=
      ContinuousAt.comp (f := fun z : (Q.Points W.dim × Q.Points W.dim) × ℝ => Q.toVec z.1.1) h1
        (Q.continuous_toVec.comp (continuous_fst.comp continuous_fst)).continuousAt
    have h4 : ContinuousAt (fun z : (Q.Points W.dim × Q.Points W.dim) × ℝ =>
        φ (Q.toVec z.1.2)) z :=
      ContinuousAt.comp (f := fun z : (Q.Points W.dim × Q.Points W.dim) × ℝ => Q.toVec z.1.2) h2
        (Q.continuous_toVec.comp (continuous_snd.comp continuous_fst)).continuousAt
    refine ContinuousAt.prodMk ?_ (Q.continuous_vec.comp hb).continuousAt
    simp only [AffineMap.lineMap_apply_module]
    exact ((continuousAt_const.sub continuousAt_snd).smul h3).add (continuousAt_snd.smul h4)
  have hy0 (τ : ℝ) : y ((w₀, w₀), τ) = (φ (Q.toVec w₀), Q.vec w₀.2) := by
    simp only [y, AffineMap.lineMap_same_apply, Q.between_self]
  have hφ0 := h.contDiffAt.self_of_nhds.continuousAt
  have hS0 (τ : ℝ) : S ((w₀, w₀), τ) = w₀ := by
    refine Prod.ext ?_ (Q.between_self _ _)
    change κ (y ((w₀, w₀), τ)) = w₀.1
    rw [hy0]
    exact (h.mem_space.self_of_nhds.1 hw₀).2.2
  have hSc {z} (h1 : ContinuousAt y z) (h2 : ContinuousAt κ (y z)) : ContinuousAt S z :=
    (ContinuousAt.comp h2 h1).prodMk hb.continuousAt
  -- a multiple of the height that vanishes on the wall only, or everywhere if there is no wall
  obtain ⟨u, hu⟩ : ∃ u : ℝ, ∀ a, a ∈ m.2 ↔ u ≠ 0 ∧ u * a = 0 := by
    have h0 : m.2 = ∅ ∨ m.2 = {0} := by
      rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl <;> simp
    rcases h0 with h0 | h0
    · exact ⟨0, fun a => by simp [h0]⟩
    · exact ⟨1, fun a => by simp [h0]⟩
  let a (w : Q.Points W.dim) : ℝ := u * φ (Q.toVec w) 2
  let V : Set (Q.Points W.dim) := {z | z ∈ W.wall ↔ z ∈ W.space ∧ φ (Q.toVec z) 2 ∈ m.2}
  refine ⟨S, fun s => {w | w ∈ V ∧ w ∈ W.space ∧ w.2 ∈ D ∧ SignType.sign (a w) = s}, hS0, ?_,
    fun s => ⟨?_, fun w hw => hw.2.2.1, fun O hO => ?_⟩⟩
  · filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds h.mem_wall] with w h1 h2 h3
    exact ⟨_, h2, h1, h3, rfl⟩
  · by_cases hs : u ≠ 0 ∧ s = 0
    · exact .inl fun w hw =>
        hw.1.2 ⟨hw.2.1, (hu _).2 ⟨hs.1, sign_eq_zero_iff.1 (hw.2.2.2.trans hs.2)⟩⟩
    · refine .inr fun w hw => ⟨hw.2.1, fun hw' => hs ?_⟩
      obtain ⟨h1, h2⟩ := (hu _).1 (hw.1.1 hw').2
      exact ⟨h1, hw.2.2.2.symm.trans (sign_eq_zero_iff.2 h2)⟩
  have key : ∀ᶠ w in 𝓝 (w₀, w₀), ∀ τ ∈ I, (φ (κ (y (w, τ)), (y (w, τ)).2) = (y (w, τ)).1 ∧
      ContinuousAt κ (y (w, τ))) ∧ S (w, τ) ∈ O ∩ V ∧ (S (w, τ) ∈ W.space ↔ (S (w, τ)).2 ∈ B ∧
        φ (Q.toVec (S (w, τ))) 2 ∈ m.1 ∧
          κ (φ (Q.toVec (S (w, τ))), Q.vec (S (w, τ)).2) = (S (w, τ)).1) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have h1 : ContinuousAt y ((w₀, w₀), τ) := hyc hφ0 hφ0
    have h2 : ContinuousAt S ((w₀, w₀), τ) := hSc h1 (by
      rw [hy0]; exact h.contDiffAt_symm.self_of_nhds.continuousAt)
    rw [ContinuousAt, hy0] at h1
    rw [ContinuousAt, hS0] at h2
    exact ((h1.eventually h.left_inv).and (h1.eventually
      (h.contDiffAt_symm.mono fun _ h => h.continuousAt))).and
        ((h2.eventually (inter_mem hO h.mem_wall)).and (h2.eventually h.mem_space))
  obtain ⟨N₁, hN₁, hN₁'⟩ := Filter.mem_prod_same_iff.1 (nhds_prod_eq (x := w₀) (y := w₀) ▸ key)
  have hφc : ∀ᶠ w in 𝓝 w₀, ContinuousAt φ (Q.toVec w) :=
    (Q.continuous_toVec.continuousAt.eventually h.contDiffAt).mono fun _ h => h.continuousAt
  have hsign : ∀ᶠ w in 𝓝 w₀, a w₀ = 0 ∨ SignType.sign (a w₀) = SignType.sign (a w) := by
    by_cases h0 : a w₀ = 0
    · exact .of_forall fun _ => .inl h0
    · have h1 : ContinuousAt a w₀ := continuousAt_const.mul (continuousAt_pi.1
        (ContinuousAt.comp (f := Q.toVec) hφ0 Q.continuous_toVec.continuousAt) 2)
      have h2 : ContinuousAt (fun w => SignType.sign (a w)) w₀ :=
        ContinuousAt.comp (f := a) (continuousAt_sign_of_ne_zero h0) h1
      exact (h2.eventually ((isOpen_discrete {SignType.sign (a w₀)}).mem_nhds rfl)).mono
        fun w hw => .inr (Eq.symm hw)
  obtain ⟨N, hN, hN'⟩ := (Filter.eventually_iff_exists_mem.1 ((eventually_mem_nhds_iff.2 hN₁).and
    (hsign.and (hφc.and h.mem_space))))
  have hm : Convex ℝ m.1 := by
    rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
    exacts [convex_univ, convex_univ, convex_Ici _, convex_Iic _, convex_singleton _]
  have hmem {s w} (hw : w ∈ insert w₀ (N ∩ {w | w ∈ V ∧ w ∈ W.space ∧ w.2 ∈ D ∧
      SignType.sign (a w) = s})) : w ∈ N ∧ w ∈ W.space := by
    rcases hw with rfl | hw
    exacts [⟨mem_of_mem_nhds hN, hw₀⟩, ⟨hw.1, hw.2.2.1⟩]
  have hkey {w w' τ} (hw : w ∈ N) (hw' : w' ∈ N) (hτ : τ ∈ I) :=
    hN₁' (mk_mem_prod (mem_of_mem_nhds (hN' w hw).1) (mem_of_mem_nhds (hN' w' hw').1)) τ hτ
  have hspace {w} (hw : w ∈ N ∧ w ∈ W.space) := ((hN' w hw.1).2.2.2.1 hw.2).2
  refine ⟨N, hN, fun z hz => ?_, fun w hw w' hw' => ⟨?_, ?_, fun τ hτ => ?_⟩⟩
  · have h1 := hmem hz.1.1
    have h2 := hmem hz.1.2
    exact (hSc (hyc (hN' _ h1.1).2.2.1 (hN' _ h2.1).2.2.1)
      (hkey h1.1 h2.1 hz.2).1.2).continuousWithinAt
  · refine Prod.ext ?_ (Q.between_zero _ _)
    change κ (AffineMap.lineMap _ _ (0 : ℝ), Q.vec (Q.between _ _ 0)) = _
    rw [AffineMap.lineMap_apply_zero, Q.between_zero]
    exact (hspace (hmem hw)).2
  · refine Prod.ext ?_ (Q.between_one _ _)
    change κ (AffineMap.lineMap _ _ (1 : ℝ), Q.vec (Q.between _ _ 1)) = _
    rw [AffineMap.lineMap_apply_one, Q.between_one]
    exact (hspace (hmem (.inr hw'))).2
  · have hτ' : τ ∈ I := Ioc_subset_Icc_self hτ
    obtain ⟨⟨e, -⟩, ⟨hO, hV⟩, hs⟩ := hkey (hmem hw).1 hw'.1 hτ'
    have e' : φ (Q.toVec (S ((w, w'), τ))) 2 =
        AffineMap.lineMap (φ (Q.toVec w) 2) (φ (Q.toVec w') 2) τ :=
      (congrFun e 2).trans (AffineMap.pi_lineMap_apply _ _ _ _)
    have h1 : (S ((w, w'), τ)).2 ∈ D := hD _ (by
      rcases hw with rfl | hw
      exacts [.inl rfl, .inr hw.2.2.2.1]) _ hw'.2.2.2.1 τ hτ
    refine ⟨hO, hV, hs.2 ⟨hDB h1, ?_, congrArg (fun v => κ (v, _)) e⟩, h1, ?_⟩
    · rw [e']
      exact hm.lineMap_mem (hspace (hmem hw)).1 (hspace (hmem (.inr hw'))).1 hτ'
    · have h2 : a (S ((w, w'), τ)) = AffineMap.lineMap (a w) (a w') τ := by
        change u * _ = _
        rw [e', AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
        simp only [a, smul_eq_mul]
        ring
      refine (congrArg SignType.sign h2).trans ((sign_lineMap hτ ?_).trans hw'.2.2.2.2)
      rcases hw with rfl | hw
      · exact (hN' w' hw'.1).2.1
      · exact .inr (hw.2.2.2.2.trans hw'.2.2.2.2.symm)

end WalledFamily

end HigherFusion
