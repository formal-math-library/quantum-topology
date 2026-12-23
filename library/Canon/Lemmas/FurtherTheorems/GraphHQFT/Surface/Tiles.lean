/-
Tiles around points of surfaces.
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Column

/-!
# Tiles around points of surfaces

Around every point of an oriented surface there are tiles with any sign and any tangent direction.

## Main results

* `FurtherTheorems.GraphHQFT.IsTile.eq_sign`: a tile has only one sign.
* `FurtherTheorems.GraphHQFT.exists_tile`: a point with a sign and a tangent direction has a tile.
-/

open Set HQFT Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {M : PointedClosedManifold.{0} 2} {ε ε' : Bool} {f f' : ℝ × ℝ → M.M}

/-- The mirror image of the plane, with right and left exchanged. -/
def flip (q : ℝ × ℝ) : ℝ × ℝ :=
  (1 - q.1, q.2)

theorem flip_flip (q : ℝ × ℝ) : flip (flip q) = q :=
  Prod.ext (sub_sub_cancel 1 q.1) rfl

theorem hasFDerivAt_flip (q : ℝ × ℝ) : HasFDerivAt flip
    ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
  (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd

theorem preservesAt_flip (q : ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt
      (-Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation) flip q := by
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  have h : ((Basis.finTwoProd ℝ).det fun i => fderiv ℝ flip q (Basis.finTwoProd ℝ i)) < 0 := by
    rw [(hasFDerivAt_flip q).fderiv, Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  refine (Manifold.Orientation.preservesAt_neg_iff_basis_det_neg h2 h2 (Basis.finTwoProd ℝ)
    (Basis.finTwoProd ℝ) rfl rfl).2 ?_
  rwa [mfderiv_eq_fderiv]

/-- The mirror image of a tile has the opposite sign. -/
theorem IsTile.flip (h : IsTile M ε f) : IsTile M (!ε) (f ∘ flip) := by
  obtain ⟨U, hU, hbU, hs, hi, ho⟩ := h
  have hc : ContDiff ℝ ∞ GraphHQFT.flip := by
    unfold GraphHQFT.flip
    fun_prop
  refine ⟨_, hU.preimage hc.continuous, fun q hq => hbU ⟨?_, hq.2⟩,
    hs.comp hc.contMDiff.contMDiffOn fun _ hq => hq, hi.comp
      (Function.LeftInverse.injective flip_flip).injOn fun _ hq => hq, fun q hq => ?_⟩
  · exact ⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩
  · have h := (ho _ hq).neg_neg.comp (preservesAt_flip q)
      ((hs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
      (hc.contMDiff.mdifferentiableAt (by simp))
    cases ε
    · exact h
    · exact Manifold.Orientation.neg_neg M.orientation.toOrientation ▸ h

/-- **A tile has only one sign.** -/
theorem IsTile.eq_sign (h : IsTile M ε f) (h' : IsTile M ε' f') (hf : EqOn f f' unitTile) :
    ε = ε' := by
  obtain ⟨U, -, hU, -, -, H⟩ := h
  obtain ⟨U', -, hU', -, -, H'⟩ := h'
  have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  have hn : f' =ᶠ[𝓝 (1 / 2, 0)] f := Filter.mem_of_superset
    (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      (Icc_mem_nhds (by norm_num) (by norm_num))) fun q hq => (hf hq).symm
  have h := H _ (hU hc)
  have h' := (H' _ (hU' hc)).congr_of_eventuallyEq hn
  cases ε <;> cases ε'
  · rfl
  · exact (h.not_neg h').elim
  · exact (h'.not_neg h).elim
  · rfl

/-- An embedding of surfaces that preserves the orientation carries tiles to tiles. -/
theorem IsTile.comp {L : PointedClosedManifold.{0} 2} {i : M.M → L.M} (h : IsTile M ε f)
    (hi : ContMDiff (𝓡 2) (𝓡 2) ∞ i) (hinj : Function.Injective i)
    (ho : M.orientation.IsPreserving L.orientation i) : IsTile L ε (i ∘ f) := by
  obtain ⟨U, hU, hbU, hs, hfi, H⟩ := h
  refine ⟨U, hU, hbU, hi.comp_contMDiffOn hs, hinj.comp_injOn hfi, fun q hq => ?_⟩
  have h := (ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2 (ho (f q))
  have hd := (hi (f q)).mdifferentiableAt (by simp)
  have hd' := (hs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  cases ε
  · exact h.comp (H q hq) hd hd'
  · exact (Manifold.Orientation.PreservesAt.neg_neg h).comp (H q hq) hd hd'

/-- A smooth embedding of the plane is a tile for one of the signs. -/
theorem isTile_or (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f) (hi : Function.Injective f)
    (hb : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f q)) (ε : Bool) :
    IsTile M ε f ∨ IsTile M (!ε) f := by
  have key : ∀ o, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt o f 0 →
      ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation).PreservesAt o f q :=
    fun o h q => h.of_isPreconnected isPreconnected_univ
      (fun q _ => (hf q).of_le (by simp)) (fun q _ => hb q) trivial trivial
  have h := Manifold.Orientation.preservesAt_or_neg
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) planeOrientation) M.orientation.toOrientation (hb 0)
  cases ε
  · exact h.imp (fun h => ⟨univ, isOpen_univ, subset_univ _, hf.contMDiffOn, hi.injOn,
      fun q _ => key _ h q⟩) fun h => ⟨univ, isOpen_univ, subset_univ _, hf.contMDiffOn, hi.injOn,
      fun q _ => key _ h q⟩
  · exact h.symm.imp (fun h => ⟨univ, isOpen_univ, subset_univ _, hf.contMDiffOn, hi.injOn,
      fun q _ => key _ h q⟩) fun h => ⟨univ, isOpen_univ, subset_univ _, hf.contMDiffOn, hi.injOn,
      fun q _ => key _ h q⟩

/-- The affine map of the plane with the given image of the second unit vector. -/
def steer (u q : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + ((q.1 - 1 / 2) * u.2 + q.2 * u.1), -((q.1 - 1 / 2) * u.1) + q.2 * u.2)

/-- Its derivative. -/
def steerDeriv (u : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (-(u.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) + u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem hasFDerivAt_steer (u q : ℝ × ℝ) : HasFDerivAt (steer u) (steerDeriv u) q := by
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ => q.1 - 1 / 2) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst.sub_const _
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  exact (((h₁.mul_const u.2).add (h₂.mul_const u.1)).const_add _).prodMk
    ((h₁.mul_const u.1).neg.add (h₂.mul_const u.2))

theorem injective_steerDeriv {u : ℝ × ℝ} (hu : u ≠ 0) : Function.Injective (steerDeriv u) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h₁ : u.2 * v.1 + u.1 * v.2 = 0 := congrArg Prod.fst hv
  have h₂ : -(u.1 * v.1) + u.2 * v.2 = 0 := congrArg Prod.snd hv
  have hd : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := fun h => by
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    exact hu (Prod.ext (by simpa using h₁) (by simpa using h₂))
  refine Prod.ext ((mul_eq_zero.1 (?_ : (u.1 ^ 2 + u.2 ^ 2) * v.1 = 0)).resolve_left hd)
    ((mul_eq_zero.1 (?_ : (u.1 ^ 2 + u.2 ^ 2) * v.2 = 0)).resolve_left hd)
  · linear_combination u.2 * h₁ - u.1 * h₂
  · linear_combination u.1 * h₁ + u.2 * h₂

/-- **Every point with a sign and a tangent direction has a tile**, in any neighbourhood. -/
theorem exists_tile (ε : Bool) (a : M.M) {V : Set M.M} (hV : V ∈ 𝓝 a)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ f : ℝ × ℝ → M.M, IsTile M ε f ∧ f (1 / 2, 0) = a ∧ (∀ q, f q ∈ V) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (1 / 2, 0) (0, 1) = v := by
  obtain ⟨i, r, hi, hr, hri, hia, hiV⟩ := FurtherTheory.GraphHQFT.exists_plane a hV
  have hD : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) i q) := fun q => by
    have h := mfderiv_comp q (hr q) (hi.mdifferentiableAt (by simp))
    rw [hri.comp_eq_id, mfderiv_id] at h
    have hi' : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) i q) := fun v w hvw =>
      (DFunLike.congr_fun h v).trans ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) r (i q)) hvw).trans
        (DFunLike.congr_fun h w).symm)
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) i q
    exact ⟨hi', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) (by simp)).1 hi'⟩
  obtain ⟨u, hu⟩ := (hD (1 / 2, 0)).2 v
  have hu₀ : u ≠ 0 := by
    rintro rfl
    exact hv (hu.symm.trans (map_zero _))
  have hc : steer u (1 / 2, 0) = (1 / 2, 0) := by simp [steer]
  have hf : ∀ q, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i ∘ steer u) q
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) i (steer u q)).comp (steerDeriv u)) := fun q =>
    ((hi _).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hasFDerivAt_steer u q).hasMFDerivAt
  have hs : ContDiff ℝ ∞ (steer u) := by
    unfold steer
    fun_prop
  have hsi : Function.Injective (steer u) := fun q q' h => by
    refine sub_eq_zero.1 (injective_steerDeriv hu₀ (Eq.trans ?_ (map_zero _).symm))
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [steer] at h₁ h₂
    refine Prod.ext ?_ ?_
    · change u.2 * (q.1 - q'.1) + u.1 * (q.2 - q'.2) = 0
      linarith
    · change -(u.1 * (q.1 - q'.1)) + u.2 * (q.2 - q'.2) = 0
      linarith
  have hb : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i ∘ steer u) q) := fun q => by
    rw [(hf q).mfderiv]
    exact (hD _).comp ⟨injective_steerDeriv hu₀, (LinearMap.injective_iff_surjective
      (f := (steerDeriv u : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))).1 (injective_steerDeriv hu₀)⟩
  have hv' : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i ∘ steer u) (1 / 2, 0) (0, 1) = v := by
    have key : ∀ q, q = ((1 / 2, 0) : ℝ × ℝ) →
        (show ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) i q)
          (steerDeriv u (0, 1)) = v := by
      rintro _ rfl
      exact Eq.trans (congrArg _ (Prod.ext (by simp [steerDeriv]) (by simp [steerDeriv]))) hu
    exact (DFunLike.congr_fun (hf _).mfderiv _).trans (key _ hc)
  rcases isTile_or (hi.comp hs.contMDiff) (hri.injective.comp hsi) hb ε with h | h
  · exact ⟨_, h, (congrArg i hc).trans hia, fun q => hiV _, hv'⟩
  · have hc' : flip (1 / 2, 0) = (1 / 2, 0) := by norm_num [flip]
    refine ⟨_, Bool.not_not ε ▸ h.flip, ?_, fun q => hiV _, ?_⟩
    · exact (congrArg (i ∘ steer u) hc').trans ((congrArg i hc).trans hia)
    · have h₁ := (((hi.comp hs.contMDiff) _).mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (1 / 2, 0) (hasFDerivAt_flip (1 / 2, 0)).hasMFDerivAt
      have key : ∀ q, q = ((1 / 2, 0) : ℝ × ℝ) →
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i ∘ steer u) q (0, 1) = v := by
        rintro _ rfl
        exact hv'
      refine (DFunLike.congr_fun h₁.mfderiv _).trans (Eq.trans
        (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (i ∘ steer u) (flip (1 / 2, 0))) ?_) (key _ hc'))
      exact Prod.ext (neg_zero : -(0 : ℝ) = 0) rfl

/-- Finitely many points with signs and tangent directions have disjoint tiles. -/
theorem exists_tiles {n : ℕ} (ε : Fin n → Bool) {a : Fin n → M.M} (ha : Function.Injective a)
    {v : Fin n → EuclideanSpace ℝ (Fin 2)} (hv : ∀ j, v j ≠ 0) :
    ∃ f : Fin n → ℝ × ℝ → M.M, (∀ j, IsTile M (ε j) (f j)) ∧
      (∀ j l, j ≠ l → Disjoint (f j '' unitTile) (f l '' unitTile)) ∧ (∀ j, f j (1 / 2, 0) = a j) ∧
        ∀ j, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (f j) (1 / 2, 0) (0, 1) = v j := by
  obtain ⟨U, hU, hd⟩ := (finite_range a).t2_separation
  choose f hf hfa hfU hfv using fun j =>
    exists_tile (ε j) (a j) ((hU (a j)).2.mem_nhds (hU (a j)).1) (hv j)
  refine ⟨f, hf, fun j l h => ?_, hfa, hfv⟩
  exact (hd (mem_range_self j) (mem_range_self l) (ha.ne h)).mono
    (image_subset_iff.2 fun q _ => hfU j q) (image_subset_iff.2 fun q _ => hfU l q)

end FurtherTheorems.GraphHQFT

end
