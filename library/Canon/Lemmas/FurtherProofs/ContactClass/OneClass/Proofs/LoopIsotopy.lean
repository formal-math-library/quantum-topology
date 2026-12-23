/-
Functions that vanish on loops at a point and follow a moving field.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SameSide

/-!
# Functions on loops that follow a moving field

Let a function vanish on embedded loops at a point and increase along a field.  If the field moves
and is never tangent to the loops, the function can be carried to one that increases along the last
field: at times close together the fields, seen at the loops, lie on one side of them.

## Main result

* `FurtherProofs.ContactClass.exists_isotopy_of_moving_field`: a function follows a moving field.
-/

open Function Set Filter Topology FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- An immersed curve has a velocity. -/
theorem velocity_ne_zero {γ : ℝ → M} {u : ℝ} (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u ≠ 0) :
    (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ)) ≠ 0 := fun h0 => by
  let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u
  exact h (ContinuousLinearMap.ext_ring (f := A) (g := 0) h0)

/-- Isotopies of a closed manifold, one after the other at each time. -/
theorem isotopy_trans [CompactSpace M] {ψ χ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ)
    (hχ : Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) χ) :
    Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) fun t => (ψ t).trans (χ t) := by
  refine ⟨hχ.1.comp (contMDiff_fst.prodMk hψ.1), Diffeomorph.ext fun x => ?_, univ, isCompact_univ,
    fun _ _ h => absurd (mem_univ _) h⟩
  show χ 0 (ψ 0 x) = x
  rw [hψ.2.1, hχ.2.1]
  rfl

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Let a field move and never be tangent to a curve.  Then at times close together it lies on one
side of the curve. -/
theorem eventually_sameSide {P : ℝ → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hP : Continuous fun p : ℝ × M => (⟨p.2, P p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u ≠ 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      (show E from P t (γ u)) ≠ a • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ i < n, ∀ u ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b : ℝ,
      (1 - a) • (show E from P (i / n) (γ u)) + a • (show E from P ((i + 1 : ℕ) / n) (γ u)) ≠
        b • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ) := by
  let e : ℝ → E := fun u => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ u (1 : ℝ)
  have he : Continuous fun u => (⟨γ u, e u⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    ((hγ.continuous_tangentMap (by simp)).comp
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : ℝ => (1 : ℝ))).2
        contDiff_const).continuous :)
  let v : ℝ → ℝ → E := fun t u => P t (γ u)
  have hv : Continuous fun q : ℝ × ℝ => (⟨γ q.2, v q.1 q.2⟩ : TangentBundle 𝓘(ℝ, E) M) :=
    hP.comp (continuous_fst.prodMk (hγ.continuous.comp continuous_snd))
  let G : ℝ × ℝ × ℝ × ℝ → Fin 2 → E := fun q =>
    ![(1 - q.2.2.1) • v q.1 q.2.2.2 + q.2.2.1 • v q.2.1 q.2.2.2, e q.2.2.2]
  let K : Set (ℝ × ℝ × ℝ × ℝ) :=
    (fun q : ℝ × ℝ × ℝ => (q.1, q.1, q.2.1, q.2.2)) '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)
  have hS : {q | LinearIndependent ℝ (G q)} ∈ 𝓝ˢ K := by
    refine mem_nhdsSet_iff_forall.2 ?_
    rintro _ ⟨⟨t, a, u⟩, ⟨ht, ha, hu⟩, rfl⟩
    have h0 : LinearIndependent ℝ (G (t, t, a, u)) := by
      refine linearIndependent_fin2.2 ⟨velocity_ne_zero (himm u hu), fun b hb => hne t ht u hu b ?_⟩
      have h1 : (1 - a) • v t u + a • v t u = v t u := by rw [← add_smul, sub_add_cancel, one_smul]
      exact (hb.trans h1).symm
    set T := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ u)
    have hb : ∀ᶠ s in 𝓝 u, γ s ∈ T.baseSet := hγ.continuous.continuousAt.eventually
      (T.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (γ u)))
    have hTc : ∀ {X : Type} [TopologicalSpace X] {g : X → TangentBundle 𝓘(ℝ, E) M} {x : X},
        Continuous g → (g x).proj = γ u → ContinuousAt (fun x => (T (g x)).2) x := fun hg hx =>
      continuousAt_snd.comp ((T.continuousOn.continuousAt (T.open_source.mem_nhds (T.mem_source.2
        (hx ▸ FiberBundle.mem_baseSet_trivializationAt' (γ u))))).comp hg.continuousAt)
    let H : ℝ × ℝ × ℝ × ℝ → Fin 2 → E := fun q =>
      ![(1 - q.2.2.1) • (T ⟨γ q.2.2.2, v q.1 q.2.2.2⟩).2 +
        q.2.2.1 • (T ⟨γ q.2.2.2, v q.2.1 q.2.2.2⟩).2, (T ⟨γ q.2.2.2, e q.2.2.2⟩).2]
    have hH : ∀ᶠ q in 𝓝 (t, t, a, u), LinearIndependent ℝ (H q) ↔ LinearIndependent ℝ (G q) := by
      have h1 : Tendsto (fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2) (𝓝 (t, t, a, u)) (𝓝 u) :=
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt
      filter_upwards [h1.eventually hb] with q hq
      let L : E ≃L[ℝ] E := T.continuousLinearEquivAt ℝ (γ q.2.2.2) hq
      have h2 : H q = L ∘ G q := by
        funext j
        fin_cases j
        · show (1 - q.2.2.1) • L (v q.1 q.2.2.2) + q.2.2.1 • L (v q.2.1 q.2.2.2) =
            L ((1 - q.2.2.1) • v q.1 q.2.2.2 + q.2.2.1 • v q.2.1 q.2.2.2)
          rw [map_add, map_smul, map_smul]
        · rfl
      rw [h2]
      exact L.toLinearEquiv.toLinearMap.linearIndependent_iff L.toLinearEquiv.ker
    have hHc : ContinuousAt H (t, t, a, u) := by
      have h1 := hTc (x := (t, t, a, u)) (hv.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.1, q.2.2.2))
        (by fun_prop)) rfl
      have h2 := hTc (x := (t, t, a, u)) (hv.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.2.1, q.2.2.2))
        (by fun_prop)) rfl
      have h3 := hTc (x := (t, t, a, u)) (he.comp (f := fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.2)
        (by fun_prop)) rfl
      have h4 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 := by fun_prop
      refine continuousAt_pi.2 fun j => ?_
      fin_cases j
      · exact ((continuous_const.sub h4).continuousAt.smul h1).add (h4.continuousAt.smul h2)
      · exact h3
    filter_upwards [hH, hHc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds
      (hH.self_of_nhds.2 h0))] with q h1 h2 using h1.1 h2
  obtain ⟨δ, hδ, hS⟩ := (Metric.hasBasis_nhdsSet_thickening hK).mem_iff.1 hS
  filter_upwards [eventually_gt_atTop ⌈1 / δ⌉₊] with n hn i hi u hu a ha b h
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hi0 : (i / n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast hi.le)⟩
  have h1 := hS (a := ((i / n : ℝ), ((i + 1 : ℕ) / n : ℝ), a, u)) (by
    refine Metric.mem_thickening_iff.2 ⟨_, ⟨((i / n : ℝ), a, u), ⟨hi0, ha, hu⟩, rfl⟩, ?_⟩
    have h2 : ((i + 1 : ℕ) / n : ℝ) - i / n = 1 / n := by
      push_cast
      ring
    have h3 : (1 / n : ℝ) < δ :=
      (one_div_lt hn0 hδ).2 ((Nat.le_ceil _).trans_lt (Nat.cast_lt.2 hn))
    have h4 : |((i + 1 : ℕ) / n : ℝ) - i / n| < δ := by
      rwa [h2, abs_of_pos (by positivity)]
    simpa only [Prod.dist_eq, Real.dist_eq, dist_self, sub_self, abs_zero, max_lt_iff, hδ, and_true,
      true_and] using h4)
  exact (linearIndependent_fin2.1 h1).2 b h.symm

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] {κ : Type*} [Finite κ] {w : M}

/-- **A function follows a moving field.**  Let a function vanish on loops at `w` and increase along
a field.  If the field moves, with its value at `w` fixed, and is never tangent to the loops, then
an isotopy that fixes the loops carries the function to one that increases along the last field. -/
theorem exists_isotopy_of_moving_field {γ : κ → ℝ → M}
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γ k))
    (himm : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ k) u ≠ 0)
    (hinj : ∀ k l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ k u = γ l v → k = l ∧ u = v)
    (hw : ∀ k, γ k 0 = w ∧ γ k 1 = w) {P : ℝ → (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hP : Continuous fun p : ℝ × M => (⟨p.2, P p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hPs : ∀ t, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      fun x => (⟨x, P t x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (hPw : ∀ t, P t w = P 0 w)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
      (show E from P t (γ k u)) ≠ a • mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ k) u (1 : ℝ))
    {f : M → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, f x = 0)
    (hfP : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, 0 < rate f x (P 0 x)) :
    ∃ (g : M → ℝ) (ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      (∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x) ∧
      (∀ x ∈ ⋃ k, γ k '' Icc 0 1, g x = 0) ∧
      (∀ x ∈ ⋃ k, γ k '' Icc 0 1, 0 < rate g x (P 1 x)) ∧
      Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∈ ⋃ k, γ k '' Icc 0 1, ψ t x = x) ∧
      ∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), g (ψ 1 x) = f x := by
  set Γ := ⋃ k, γ k '' Icc (0 : ℝ) 1
  have hΓ : IsCompact Γ := isCompact_iUnion fun k => isCompact_Icc.image (hγ k).continuous
  -- near an inner point of a loop there is only this loop
  have hloc : ∀ k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ V ∈ 𝓝 u, ∀ᶠ y in 𝓝 (γ k u), y ∈ Γ → y ∈ γ k '' V := by
    intro k u hu V hV
    let O : κ → Set ℝ := fun l => {v | l = k ∧ v ∈ interior V}
    have hD : IsCompact (⋃ l, γ l '' (Icc 0 1 \ O l)) := isCompact_iUnion fun l =>
      (isCompact_Icc.diff (isOpen_const.and isOpen_interior)).image (hγ l).continuous
    filter_upwards [hD.isClosed.isOpen_compl.mem_nhds (x := γ k u) (by
      intro h
      obtain ⟨l, v, hv, hvu⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := hinj k l u hu v hv.1 hvu.symm
      exact hv.2 ⟨rfl, mem_interior_iff_mem_nhds.2 hV⟩)] with y hy hyΓ
    obtain ⟨l, v, hv, rfl⟩ := mem_iUnion.1 hyΓ
    by_contra h
    exact hy (mem_iUnion.2 ⟨l, v, ⟨hv, fun h' => h ⟨v, interior_subset h'.2, h'.1 ▸ rfl⟩⟩, rfl⟩)
  obtain ⟨n, hn0, hn⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k =>
    eventually_sameSide hP (hγ k) (himm k) fun t ht => hne t ht k)).exists
  have key : ∀ i ≤ n, ∃ (g : M → ℝ) (ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      (∀ᶠ x in 𝓝ˢ Γ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g x) ∧ (∀ x ∈ Γ, g x = 0) ∧
      (∀ x ∈ Γ, 0 < rate g x (P (i / n) x)) ∧ Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ ∧
      (∀ t, ∀ x ∈ Γ, ψ t x = x) ∧ ∀ᶠ x in 𝓝ˢ Γ, g (ψ 1 x) = f x := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨f, fun _ => Diffeomorph.refl _ M ∞, hf, hf0, by simpa using hfP,
        ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ _ _ => rfl,
        Eventually.of_forall fun _ => rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨g, ψ, hg, hg0, hgP, hψ, hψΓ, hψg⟩ := ih (by omega)
      obtain ⟨g', χ, hg', hg0', hgP', hχ, hχΓ, hχg⟩ := exists_isotopy_of_sameSide hΓ
        (hPs (i / n)) (hPs ((i + 1 : ℕ) / n)) hg hg0 hgP fun x hx => by
          obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
          by_cases hx : γ k u = w
          · left
            have h1 := hgP _ (mem_iUnion.2 ⟨k, u, hu, rfl⟩)
            rw [hx, hPw] at h1 ⊢
            exact h1
          · have hu' : u ∈ Ioo (0 : ℝ) 1 :=
              ⟨hu.1.lt_of_ne fun h => hx (h ▸ (hw k).1), hu.2.lt_of_ne fun h => hx (h ▸ (hw k).2)⟩
            exact Or.inr ⟨γ k, u, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ k) u (1 : ℝ), rfl,
              Eventually.of_forall fun s => hγ k s, rfl, velocity_ne_zero (himm k u hu),
              hloc k u hu', hn k i (by omega) u hu⟩
      refine ⟨g', fun t => (ψ t).trans (χ t), hg', hg0', hgP', isotopy_trans hψ hχ,
        fun t x hx => (congrArg (χ t) (hψΓ t x hx)).trans (hχΓ t x hx), ?_⟩
      have h1 : MapsTo (ψ 1) Γ Γ := fun x hx => by rwa [hψΓ 1 x hx]
      filter_upwards [hψg, ((ψ 1).continuous.tendsto_nhdsSet h1).eventually hχg] with x h2 h3
      exact h3.trans h2
  obtain ⟨g, ψ, h⟩ := key n le_rfl
  rw [div_self (by exact_mod_cast hn0.ne')] at h
  exact ⟨g, ψ, h⟩

end FurtherProofs.ContactClass
