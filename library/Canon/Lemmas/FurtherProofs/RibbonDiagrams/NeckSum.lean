/-
A neck between two balls of a three-manifold which lie in a common ball is a summand.
-/
import Canon.Lemmas.Manifold.DiscTheoremLarge
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.NeckCoordinates

/-!
# A neck in a ball

Let a three-manifold be completed by a neck between two balls which lie in a common ball of it, and
the three-sphere by a neck between the same two balls of space.  The first result is the connected
sum of the manifold and the second result: the ball is cut out, and what has been done in it is done
in the three-sphere, outside a ball about the point at infinity.

## Main results

* `FurtherProofs.RibbonDiagrams.IsNeck.isConnectedSum`: the connected sum.
-/

open Set Function Metric Filter Manifold
open EuclideanGeometry (inversion)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RibbonDiagrams

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

private theorem inversion_ne {x : E3} (hx : x ≠ 0) : inversion 0 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hx

private theorem norm_inversion (x : E3) : ‖inversion 0 1 x‖ = ‖x‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : E3) x 1

private theorem isLocalDiffeomorphAt_inversion {x : E3} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (inversion (0 : E3) 1) x := by
  obtain ⟨f, -, -, hf, hfx⟩ := exists_inversion_chart_stereoInv
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((isLocalDiffeomorph_stereoInv x).comp _ _
    (hf _ fun h => hx (Knot.stereoInv_injective h))) ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact hfx y hy

/-- A manifold without a point is pushed out of a ball about the point. -/
private theorem exists_pushOut [T2Space M] {q : E3 → M} (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hqi : Injective q) {o : Manifold.Orientation (𝓡 3) M}
    (hqo : (Orientation.euclidean 3).Preserves o q) :
    ∃ (φ : E3 → E3) (τ : M → M), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧
      (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) φ ∧ φ 0 = 0 ∧
      (∀ v, ‖φ v‖ < 2) ∧ (∀ m ≠ q 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ τ m ∧
        o.PreservesAt o τ m) ∧ InjOn τ {q 0}ᶜ ∧ (∀ m ∉ range q, τ m = m) ∧
      ∀ x ≠ 0, τ (q x) = q (inversion 0 1 (φ (inversion 0 1 x))) := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_isLocalDiffeomorph_smul (n := 3) one_pos one_lt_two
  have h0 : φ 0 = 0 := by simpa using h5 0 (by simp)
  have hne : ∀ v ≠ 0, φ v ≠ 0 := fun v hv h => hv (h2 (h.trans h0.symm))
  let T : E3 → E3 := fun x => inversion 0 1 (φ (inversion 0 1 x))
  have hT1 : ∀ x, 1 < ‖x‖ → T x = x := fun x hx => by
    have : φ (inversion 0 1 x) = inversion 0 1 x := by
      simpa using h5 (inversion 0 1 x) (by
        rw [mem_closedBall_zero_iff, norm_inversion]
        exact inv_le_one_of_one_le₀ hx.le)
    simp only [T, this]
    exact EuclideanGeometry.inversion_inversion _ one_ne_zero _
  have hT2 : ∀ x ≠ 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T x := fun x hx =>
    ((isLocalDiffeomorphAt_inversion hx).comp _ _ (h1 _)).comp _ _
      (isLocalDiffeomorphAt_inversion (hne _ (inversion_ne hx)))
  have hi : ∀ x ≠ 0, (Orientation.euclidean 3).PreservesAt (-Orientation.euclidean 3)
      (inversion (0 : E3) 1) x := fun x hx => Orientation.preservesAt_neg_inversion _ hx
  have hid : ∀ x ≠ 0, MDifferentiableAt (𝓡 3) (𝓡 3) (inversion (0 : E3) 1) x := fun x hx =>
    mdifferentiableAt_inversion hx
  have hφd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x => (h1 x).mdifferentiableAt (by simp)
  have hT3 : ∀ x ≠ 0, (Orientation.euclidean 3).PreservesAt (Orientation.euclidean 3) T x :=
    fun x hx => Orientation.PreservesAt.comp (f := φ ∘ inversion 0 1)
      (Orientation.preservesAt_neg_left_iff.2 (hi _ (hne _ (inversion_ne hx))))
      (Orientation.PreservesAt.comp (h3 _).neg (hi x hx) (hφd _) (hid x hx))
      (hid _ (hne _ (inversion_ne hx))) ((hφd _).comp x (hid x hx))
  have hT4 : Injective T := (EuclideanGeometry.inversion_injective _ one_ne_zero).comp
    (h2.comp (EuclideanGeometry.inversion_injective _ one_ne_zero))
  have hl : ∀ x, invFun q (q x) = x := leftInverse_invFun hqi
  classical
  let τ : M → M := fun m => if m ∈ range q then q (T (invFun q m)) else m
  have hτ1 : ∀ x, τ (q x) = q (T x) := fun x => by simp [τ, hl]
  have hτ2 : ∀ m ∉ range q, τ m = m := fun m hm => if_neg hm
  have hτ3 : ∀ m ∉ range q, τ =ᶠ[𝓝 m] id := fun m hm => by
    have hK : IsClosed (q '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : E3) 1).image hq.contMDiff.continuous).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hm (image_subset_range _ _ h)] with m' hm'
    by_cases h : m' ∈ range q
    · obtain ⟨x, rfl⟩ := h
      rw [hτ1, hT1 x (not_le.1 fun hx => hm' ⟨x, by simpa using hx, rfl⟩), id]
    · exact hτ2 _ h
  refine ⟨φ, τ, h1, h2, h3, h0, fun v => by simpa using h4 v, fun m hm => ?_, ?_, hτ2,
    fun x _ => hτ1 x⟩
  · by_cases h : m ∈ range q
    · obtain ⟨x, rfl⟩ := h
      have hx : x ≠ 0 := fun h => hm (h ▸ rfl)
      have hc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (q ∘ T) x := (hT2 x hx).comp _ _ (hq _)
      have hd := isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := τ) (hq x) hc
        (Eventually.of_forall hτ1)
      exact ⟨hd, Orientation.PreservesAt.of_comp_right (hqo x) (((hqo _).comp (hT3 x hx)
        ((hq _).mdifferentiableAt (by simp)) ((hT2 x hx).mdifferentiableAt
          (by simp))).congr_of_eventuallyEq (Eventually.of_forall fun y => (hτ1 y).symm))
        (hd.mdifferentiableAt (by simp)) ((hq x).mdifferentiableAt (by simp))⟩
    · exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph m) (hτ3 m h).symm,
        (Orientation.preservesAt_id o m).congr_of_eventuallyEq (hτ3 m h).symm⟩
  · intro m _ m' _ h
    by_cases hm : m ∈ range q <;> by_cases hm' : m' ∈ range q
    · obtain ⟨x, rfl⟩ := hm
      obtain ⟨y, rfl⟩ := hm'
      rw [hτ1, hτ1] at h
      rw [hT4 (hqi h)]
    · obtain ⟨x, rfl⟩ := hm
      rw [hτ1, hτ2 m' hm'] at h
      exact absurd ⟨_, h⟩ hm'
    · obtain ⟨x, rfl⟩ := hm'
      rw [hτ1, hτ2 m hm] at h
      exact absurd ⟨_, h.symm⟩ hm
    · rwa [hτ2 m hm, hτ2 m' hm'] at h

variable [T2Space M] {N N₀ : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N₀]
  [T2Space N₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N₀] [IsManifold (𝓡 3) ∞ N₀]

/-- The chart of the three-sphere about the point at infinity. -/
private def polar (v : E3) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := -Knot.stereoInv (-v)

private theorem isLocalDiffeomorph_polar : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ polar := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hneg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) => -x :=
    (ContinuousLinearEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)).toDiffeomorph.isLocalDiffeomorph
  let A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Equiv.neg _
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  exact fun x => ((hneg x).comp _ _ (isLocalDiffeomorph_stereoInv (-x))).comp _ _
    (A.isLocalDiffeomorph _)

private theorem polar_injective : Injective polar := fun _ _ h =>
  neg_injective (Knot.stereoInv_injective (neg_injective h))

private theorem polar_inversion {x : E3} (hx : x ≠ 0) :
    polar (inversion 0 1 x) = Knot.stereoInv x := neg_stereoInv_neg_inversion hx

private theorem polar_zero_ne (x : E3) : polar 0 ≠ Knot.stereoInv x := fun h => by
  by_cases hx : x = 0
  · rw [hx, polar, neg_zero] at h
    refine ne_zero_of_mem_unit_sphere (Knot.stereoInv 0) (PiLp.ext fun i => ?_)
    exact self_eq_neg.1 (congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y i)
      (Subtype.ext_iff.1 h)).symm
  · rw [← polar_inversion hx] at h
    exact inversion_ne hx (polar_injective h).symm

private theorem polar_eq {y : E3} (hy : y ≠ 0) : polar y = Knot.stereoInv (inversion 0 1 y) := by
  rw [← polar_inversion (inversion_ne hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]

private theorem mem_range_stereoInv {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ≠ polar 0) : y ∈ range Knot.stereoInv := by
  have hp : polar 0 ∉ range Knot.stereoInv := fun ⟨x, hx⟩ => polar_zero_ne x hx.symm
  rw [Knot.range_stereoInv_eq_compl_pole, notMem_compl_iff, mem_singleton_iff] at hp
  rw [Knot.range_stereoInv_eq_compl_pole]
  exact hp ▸ hy

/-- **A neck in a ball is a summand.**  Let `N` be the manifold `M` completed by a neck between two
balls inside its ball `q`, and `N₀` the three-sphere completed by a neck between the same two balls
of space.  Then `N` is the connected sum of `M` and `N₀`. -/
theorem IsNeck.isConnectedSum {o : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {o₀ : Manifold.Orientation (𝓡 3) N₀}
    {q : EuclideanSpace ℝ (Fin 3) → M} (hq : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q)
    (hqi : Injective q) (hqo : (Orientation.euclidean 3).Preserves o q) {i : N → M}
    {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
    {b : Bool → EuclideanSpace ℝ (Fin 3) → M} (h : IsNeck i G b)
    (ho : ∀ x ∈ (G '' ({0} ×ˢ univ))ᶜ, oN.PreservesAt o i x)
    {i₀ : N₀ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {G₀ : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N₀}
    {b₀ : Bool → EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h₀ : IsNeck i₀ G₀ b₀)
    (ho₀ : ∀ x ∈ (G₀ '' ({0} ×ˢ univ))ᶜ, o₀.PreservesAt (sphereOrientation 3) i₀ x)
    {β : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hβ : ∀ j, ∀ y ∈ ball 0 1, ‖β j y‖ < 1 / 2) {c c₀ : ℝ} (hc : c ∈ Ioc 0 1)
    (hc₀ : c₀ ∈ Ioc 0 1) (hb : ∀ j, ∀ y ∈ ball 0 1, b j (c • y) = q (β j y))
    (hb₀ : ∀ j, ∀ y ∈ ball 0 1, b₀ j (c₀ • y) = Knot.stereoInv (β j y)) :
    Manifold3.IsConnectedSum o o₀ oN := by
  have : Nonempty N := ⟨G (0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  have : Nonempty N₀ := ⟨G₀ (0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  have hbc : ∀ j, b j 0 = q (β j 0) := fun j => by simpa using hb j 0 (by simp)
  have hbc₀ : ∀ j, b₀ j 0 = Knot.stereoInv (β j 0) := fun j => by simpa using hb₀ j 0 (by simp)
  have hβi : ∀ j v, v ≠ 0 → ‖v‖ < 2 → β j 0 ≠ inversion 0 1 v := fun j v hv hv2 e => by
    have h1 := hβ j 0 (by simp)
    rw [e, norm_inversion, one_div] at h1
    exact absurd h1 (not_lt.2 (inv_strictAnti₀ (norm_pos_iff.2 hv) hv2).le)
  obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := Orientation.exists_inverse_of_bijOn
    h.isClosed_middle.isOpen_compl h.isLocalDiffeomorphOn
    (h.image_compl ▸ h.injOn_compl.bijOn_image) ho
  obtain ⟨r₀, hs1, hs2, hs3, hs4, hs5⟩ := Orientation.exists_inverse_of_bijOn
    h₀.isClosed_middle.isOpen_compl h₀.isLocalDiffeomorphOn
    (h₀.image_compl ▸ h₀.injOn_compl.bijOn_image) ho₀
  obtain ⟨φ, τ, hφ1, hφ2, hφ3, hφ0, hφn, hτ1, hτ2, hτ3, hτ4⟩ := exists_pushOut hq hqi hqo
  have hφne : ∀ v ≠ 0, φ v ≠ 0 := fun v hv e => hv (hφ2 (e.trans hφ0.symm))
  have hσl : ∀ x, invFun Knot.stereoInv (Knot.stereoInv x) = x :=
    leftInverse_invFun Knot.stereoInv_injective
  -- neither the ball about infinity nor what is left of `M` contains a centre
  have hA : ∀ v, polar (φ v) ∈ (range fun j => b₀ j 0)ᶜ := by
    rintro v ⟨j, hj⟩
    by_cases hv : φ v = 0
    · exact polar_zero_ne _ ((congrArg polar hv).symm.trans (hj.symm.trans (hbc₀ j)))
    · exact hβi j _ hv (hφn v) (Knot.stereoInv_injective
        ((hbc₀ j).symm.trans (hj.trans (polar_eq hv))))
  have hB : ∀ m ≠ q 0, τ m ∈ (range fun j => b j 0)ᶜ := by
    rintro m hm ⟨j, hj⟩
    by_cases hq' : m ∈ range q
    · obtain ⟨x, rfl⟩ := hq'
      have hx : x ≠ 0 := fun e => hm (e ▸ rfl)
      exact hβi j _ (hφne _ (inversion_ne hx)) (hφn _)
        (hqi ((hbc j).symm.trans (hj.trans (hτ4 x hx))))
    · rw [hτ3 m hq'] at hj
      exact hq' ⟨β j 0, (hbc j).symm.trans hj⟩
  -- the second summand, on the middle sphere of its neck and off it
  classical
  let j₂ : N₀ → N := fun n => if h : ∃ v, G₀ (0, v) = n then G (0, h.choose) else
    r (q (invFun Knot.stereoInv (i₀ n)))
  have hj1 : ∀ v, j₂ (G₀ (0, v)) = G (0, v) := fun v => by
    have hv : ∃ w, G₀ (0, w) = G₀ (0, v) := ⟨v, rfl⟩
    have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
    have e := congrArg Prod.snd (h₀.injOn_neck ⟨h0, mem_univ _⟩ ⟨h0, mem_univ _⟩ hv.choose_spec)
    exact (dif_pos hv).trans (congrArg (fun w => G (0, w)) e)
  have hj2 : ∀ n ∈ (G₀ '' ({0} ×ˢ univ))ᶜ, j₂ n = r (q (invFun Knot.stereoInv (i₀ n))) :=
    fun n hn => dif_neg fun ⟨v, hv⟩ => hn ⟨(0, v), by simp, hv⟩
  have hk : ∀ (j : Bool) (t t₀ : ℝ) (y : E3) (v : sphere (0 : E3) 1), y ∈ ball (0 : E3) 1 →
      t ∈ Ioo (-1 : ℝ) 1 → t ≠ 0 → t₀ ∈ Ioo (-1 : ℝ) 1 → t₀ ≠ 0 → i (G (t, v)) = b j (c • y) →
      i₀ (G₀ (t₀, v)) = b₀ j (c₀ • y) → j₂ (G₀ (t₀, v)) = G (t, v) := by
    intro j t t₀ y v hy ht h0 ht₀ h0' e e₀
    rw [hj2 _ (h₀.notMem_middle ht₀ h0' v), e₀, hb₀ j y hy, hσl, ← hb j y hy, ← e,
      hr4 _ (h.notMem_middle ht h0 v)]
  have hj3 : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ v, j₂ (G₀ (c₀ * s, v)) = G (c * s, v) := by
    have hcs : ∀ c ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, c * s ∈ Ioo (0 : ℝ) 1 :=
      fun c hc s hs => ⟨mul_pos hc.1 hs.1, (mul_le_of_le_one_left hs.1.le hc.2).trans_lt hs.2⟩
    have hy : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v : sphere (0 : E3) 1, s • (v : E3) ∈ ball (0 : E3) 1 :=
      fun s hs v => by simpa [norm_smul, abs_of_pos hs.1] using hs.2
    intro s hs v
    rcases lt_trichotomy s 0 with h1 | rfl | h1
    · have hs' : -s ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.2 h1, by linarith [hs.1]⟩
      have h2 := hcs c hc _ hs'
      have h3 := hcs c₀ hc₀ _ hs'
      have h4 := (h.apply_neck _ h2 v).2
      have h5 := (h₀.apply_neck _ h3 v).2
      rw [mul_neg, neg_neg] at h4 h5
      refine hk false _ _ (-s • (v : E3)) v (hy _ hs' v) ⟨by linarith [h2.2], by linarith [h2.1]⟩
        (mul_neg_of_pos_of_neg hc.1 h1).ne ⟨by linarith [h3.2], by linarith [h3.1]⟩
        (mul_neg_of_pos_of_neg hc₀.1 h1).ne ?_ ?_
      · rw [h4, smul_smul, mul_neg]
      · rw [h5, smul_smul, mul_neg]
    · rw [mul_zero, mul_zero, hj1]
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨h1, hs.2⟩
      have h2 := hcs c hc _ hs'
      have h3 := hcs c₀ hc₀ _ hs'
      refine hk true _ _ (s • (v : E3)) v (hy _ hs' v) ⟨by linarith [h2.1], h2.2⟩ h2.1.ne'
        ⟨by linarith [h3.1], h3.2⟩ h3.1.ne' ?_ ?_
      · rw [(h.apply_neck _ h2 v).1, smul_smul]
      · rw [(h₀.apply_neck _ h3 v).1, smul_smul]
  have hi₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (r₀ ∘ polar ∘ φ) := fun v =>
    ((hφ1 v).comp _ _ (isLocalDiffeomorph_polar _)).comp _ _ (hs1 ⟨_, hA v⟩)
  have hi₂' : Injective (r₀ ∘ polar ∘ φ) := fun v w e =>
    hφ2 (polar_injective (hs2.injOn (hA v) (hA w) e))
  have hn : ∀ n ∈ (G₀ '' ({0} ×ˢ univ))ᶜ, n ≠ (r₀ ∘ polar ∘ φ) 0 →
      ∃ x, i₀ n = Knot.stereoInv x ∧ q x ∈ (range fun j => b j 0)ᶜ := fun n hn hn' => by
    obtain ⟨x, hx⟩ := mem_range_stereoInv (y := i₀ n) fun e => hn' (by
      rw [← hs4 n hn, e, comp_apply, comp_apply, hφ0])
    refine ⟨x, hx.symm, ?_⟩
    rintro ⟨j, hj⟩
    have hi : i₀ n ∈ (range fun j => b₀ j 0)ᶜ := h₀.image_compl ▸ mem_image_of_mem i₀ hn
    exact hi ⟨j, (hbc₀ j).trans (by rw [hqi ((hbc j).symm.trans hj), hx])⟩
  have hj7 : ∀ n ∈ (G₀ '' ({0} ×ˢ univ))ᶜ, n ≠ (r₀ ∘ polar ∘ φ) 0 →
      j₂ n ∈ (G '' ({0} ×ˢ univ))ᶜ := fun n hn₁ hn₂ => by
    obtain ⟨x, hx, hqx⟩ := hn n hn₁ hn₂
    rw [hj2 n hn₁, hx, hσl]
    exact hr2.mapsTo hqx
  have hinv : ∀ x : E3, x ≠ 0 → (r ∘ τ) (q x) = j₂ ((r₀ ∘ polar ∘ φ) (inversion 0 1 x)) := by
    intro x hx
    rw [comp_apply, comp_apply, comp_apply, hτ4 x hx, hj2 _ (hs2.mapsTo (hA _)), hs5 _ (hA _),
      polar_eq (hφne _ (inversion_ne hx)), hσl]
  have hrev : (Orientation.euclidean 3).Reverses o₀ (r₀ ∘ polar ∘ φ) := by
    have h1 := Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp)
      isLocalDiffeomorph_stereoInv isLocalDiffeomorph_polar
      (fun x hx => (polar_inversion hx).symm) Knot.preserves_stereoInv
    exact fun v => (hs3 _ (hA v)).neg.comp (f := polar ∘ φ) ((h1 (φ v)).comp (hφ3 v)
      ((isLocalDiffeomorph_polar _).mdifferentiableAt (by simp))
        ((hφ1 v).mdifferentiableAt (by simp))) ((hs1 ⟨_, hA v⟩).mdifferentiableAt (by simp))
          (((hφ1 v).comp _ _ (isLocalDiffeomorph_polar _)).mdifferentiableAt (by simp))
  have hσd : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun Knot.stereoInv)
      (Knot.stereoInv x) := fun x => isLocalDiffeomorphAt_of_eventually_comp_eq
    (isLocalDiffeomorph_stereoInv x) ((Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph x)
    (Eventually.of_forall hσl)
  have hj4 : ∀ n ∈ (G₀ '' ({0} ×ˢ univ))ᶜ, n ≠ (r₀ ∘ polar ∘ φ) 0 →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j₂ n ∧ o₀.PreservesAt oN j₂ n := by
    intro n hn₁ hn₂
    obtain ⟨x, hx, hqx⟩ := hn n hn₁ hn₂
    have hx' : invFun Knot.stereoInv (i₀ n) = x := by rw [hx, hσl]
    have a₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i₀ n := h₀.isLocalDiffeomorphOn ⟨n, hn₁⟩
    have a₂ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFun Knot.stereoInv) (i₀ n) := by
      rw [hx]; exact hσd x
    have a₃ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (r ∘ q) (invFun Knot.stereoInv (i₀ n)) := by
      rw [hx']; exact (hq x).comp _ _ (hr1 ⟨_, hqx⟩)
    have b₂ : (sphereOrientation 3).PreservesAt (Orientation.euclidean 3) (invFun Knot.stereoInv)
        (i₀ n) := by
      rw [hx]
      exact (Knot.preserves_stereoInv x).of_comp_right ((Orientation.preservesAt_id _
        x).congr_of_eventuallyEq (Eventually.of_forall fun u => (hσl u).symm))
        ((hσd x).mdifferentiableAt (by simp))
        ((isLocalDiffeomorph_stereoInv x).mdifferentiableAt (by simp))
    have b₃ : (Orientation.euclidean 3).PreservesAt oN (r ∘ q)
        (invFun Knot.stereoInv (i₀ n)) := by
      rw [hx']
      exact (hr3 _ hqx).comp (hqo x) ((hr1 ⟨_, hqx⟩).mdifferentiableAt (by simp))
        ((hq x).mdifferentiableAt (by simp))
    have e : (r ∘ q) ∘ invFun Knot.stereoInv ∘ i₀ =ᶠ[𝓝 n] j₂ := by
      filter_upwards [h₀.isClosed_middle.isOpen_compl.mem_nhds hn₁] with m hm
      exact (hj2 m hm).symm
    exact ⟨isLocalDiffeomorphAt_congr_of_eventuallyEq ((a₁.comp _ _ a₂).comp _ _ a₃) e,
      (b₃.comp (f := invFun Knot.stereoInv ∘ i₀) (b₂.comp (ho₀ n hn₁)
        (a₂.mdifferentiableAt (by simp)) (a₁.mdifferentiableAt (by simp)))
          (a₃.mdifferentiableAt (by simp)) ((a₁.comp _ _ a₂).mdifferentiableAt
            (by simp))).congr_of_eventuallyEq e⟩
  have hj5 : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j₂ (G₀ (0, v)) := fun v => by
    have hD : ∀ c ∈ Ioc (0 : ℝ) 1, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2))
        (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun u : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
          (c * u.1, u.2)) (0, v) := fun c hc =>
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
        (Units.mk0 c hc.1.ne')).toDiffeomorph.prodCongr
          (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)).isLocalDiffeomorph _
    have h0 : ∀ c : ℝ, c * 0 ∈ Ioo (-1 : ℝ) 1 := fun c => by simp
    have e := isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := j₂)
      ((hD c₀ hc₀).comp _ _ (h₀.isLocalDiffeomorphAt (h0 c₀) v))
      ((hD c hc).comp _ _ (h.isLocalDiffeomorphAt (h0 c) v)) (by
        filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds (by simp : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1))
          univ_mem] with u hu
        exact hj3 u.1 hu.1 u.2)
    simpa using e
  have hj6 : ∀ v, o₀.PreservesAt oN j₂ (G₀ (0, v)) := fun v => by
    refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp) (hj5 v) ?_
    have hc : Tendsto (fun s : ℝ => G₀ (s, v)) (𝓝[≠] 0) (𝓝 (G₀ (0, v))) :=
      ((h₀.contMDiffAt (by simp) v).continuousAt.comp (f := fun s : ℝ => (s, v))
        (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hc ?_
    have hne : G₀ (0, v) ≠ (r₀ ∘ polar ∘ φ) 0 := fun e =>
      hs2.mapsTo (hA 0) ⟨(0, v), by simp, e⟩
    filter_upwards [self_mem_nhdsWithin, hc.eventually_ne hne, nhdsWithin_le_nhds
      (isOpen_Ioo.mem_nhds (by simp : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1))] with s h1 h2 h3
    exact (hj4 _ (h₀.notMem_middle h3 h1 v) h2).2
  have hj : ∀ n ≠ (r₀ ∘ polar ∘ φ) 0,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j₂ n ∧ o₀.PreservesAt oN j₂ n := fun n hn => by
    by_cases hn' : n ∈ G₀ '' ({0} ×ˢ univ)
    · obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hn'
      exact ⟨hj5 v, hj6 v⟩
    · exact hj4 n hn' hn
  refine Manifold3.isConnectedSum_of_mapsInto (i₁ := q) (i₂ := r₀ ∘ polar ∘ φ) (j₁ := r ∘ τ)
    (j₂ := j₂) hq hqi hi₂ hi₂' ⟨_, hqo, hrev⟩ (fun m => (hτ1 m m.2).1.comp _ _ (hr1 ⟨_, hB m m.2⟩))
    (fun m hm m' hm' e => hτ2 hm hm' (hr2.injOn (hB m hm) (hB m' hm') e))
    (fun n => (hj n n.2).1) ?_ (fun m hm => (hr3 _ (hB m hm)).comp (hτ1 m hm).2
      ((hr1 ⟨_, hB m hm⟩).mdifferentiableAt (by simp)) ((hτ1 m hm).1.mdifferentiableAt (by simp)))
    (fun n hn => (hj n hn).2) ?_ ?_ hinv
  · intro n hn₁ m hm₁ e
    by_cases hn₂ : n ∈ G₀ '' ({0} ×ˢ univ) <;> by_cases hm₂ : m ∈ G₀ '' ({0} ×ˢ univ)
    · obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hn₂
      obtain ⟨⟨_, w⟩, ⟨rfl, -⟩, rfl⟩ := hm₂
      rw [hj1, hj1] at e
      have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
      exact congrArg (fun u => G₀ (0, u))
        (congrArg Prod.snd (h.injOn_neck ⟨h0, mem_univ v⟩ ⟨h0, mem_univ w⟩ e))
    · obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hn₂
      rw [hj1] at e
      exact absurd ⟨(0, v), by simp, e⟩ (hj7 m hm₂ hm₁)
    · obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hm₂
      rw [hj1] at e
      exact absurd ⟨(0, v), by simp, e.symm⟩ (hj7 n hn₂ hn₁)
    · obtain ⟨x, hx, hqx⟩ := hn n hn₂ hn₁
      obtain ⟨y, hy, hqy⟩ := hn m hm₂ hm₁
      rw [hj2 n hn₂, hj2 m hm₂, hx, hy, hσl, hσl] at e
      rw [← hs4 n hn₂, ← hs4 m hm₂, hx, hy, hqi (hr2.injOn hqx hqy e)]
  · refine eq_univ_of_forall fun p => ?_
    by_cases hp : p ∈ G '' ({0} ×ˢ univ)
    · obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hp
      exact Or.inr ⟨_, fun e => hs2.mapsTo (hA 0) ⟨(0, v), by simp, e⟩, hj1 v⟩
    have hip : i p ∈ (range fun j => b j 0)ᶜ := h.image_compl ▸ mem_image_of_mem i hp
    by_cases hq' : i p ∈ range q
    · obtain ⟨x, hx⟩ := hq'
      have hx' : Knot.stereoInv x ∈ (range fun j => b₀ j 0)ᶜ := by
        rintro ⟨j, hj⟩
        exact hip ⟨j, (hbc j).trans (by
          rw [Knot.stereoInv_injective ((hbc₀ j).symm.trans hj), hx])⟩
      refine Or.inr ⟨r₀ (Knot.stereoInv x), fun e => polar_zero_ne x ?_, ?_⟩
      · rw [← hs5 _ hx', e, comp_apply, comp_apply, hs5 _ (hA 0), hφ0]
      · rw [hj2 _ (hs2.mapsTo hx'), hs5 _ hx', hσl, hx, hr4 p hp]
    · exact Or.inl ⟨i p, fun e => hq' ⟨0, e.symm⟩, by rw [comp_apply, hτ3 _ hq', hr4 p hp]⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨m, hm, rfl⟩, n, hn₁, e⟩
      by_cases hq' : m ∈ range q
      · obtain ⟨x, rfl⟩ := hq'
        exact ⟨_, ⟨x, fun h => hm (h ▸ rfl), rfl⟩, rfl⟩
      by_cases hn₂ : n ∈ G₀ '' ({0} ×ˢ univ)
      · obtain ⟨⟨_, v⟩, ⟨rfl, -⟩, rfl⟩ := hn₂
        rw [hj1] at e
        exact absurd ⟨(0, v), by simp, e⟩ (hr2.mapsTo (hB m hm))
      · obtain ⟨x, hx, hqx⟩ := hn n hn₂ hn₁
        rw [hj2 n hn₂, hx, hσl, comp_apply] at e
        have e' := hr2.injOn hqx (hB m hm) e
        rw [hτ3 m hq'] at e'
        exact absurd ⟨x, e'⟩ hq'
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨⟨_, fun e => hx (hqi e), rfl⟩, _, fun e => inversion_ne hx (hi₂' e), (hinv x hx).symm⟩

end FurtherProofs.RibbonDiagrams
