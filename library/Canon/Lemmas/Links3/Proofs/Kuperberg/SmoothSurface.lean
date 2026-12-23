/-
The circles of a Heegaard diagram as smooth curves on a smooth surface.
-/
import Canon.Lemmas.Links3.Proofs.Kuperberg.CrossingCode
import Canon.Lemmas.Links3.Proofs.Kuperberg.CrossingPlane
import Canon.Lemmas.Links3.Proofs.Kuperberg.StraightCrossing
import Canon.Published3.Kuperberg.ManifoldCode

/-!
# The circles of a Heegaard diagram on a smooth surface

The circles of a Heegaard diagram, perhaps with redundant ones, are topological circles on a
topological surface.  For a suitable smooth structure on the surface they are smooth curves, and
their crossings are straightened crossings.

## Main results

* `Published3.Links.CodeDiagram.exists_smoothSurface`: the smooth surface with its curves.
-/

noncomputable section

open Set Function Filter Topology Manifold3
open scoped Manifold ContDiff Real

namespace Published3.Links.CodeDiagram

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {T : Canon.ClosedOrientedManifold 3} {g m m' n : ℕ} {H₁ H₂ : Set T.carrier}

/-- The Heegaard surface is a closed surface of the genus of the splitting. -/
theorem isSurfaceOfType_inter (hs : IsHeegaardSplitting g H₁ H₂) :
    Canon.IsSurfaceOfType g 0 ↥(H₁ ∩ H₂) := by
  obtain ⟨e₁, he₁⟩ := hs.exists_homeomorph_fst
  let eS : ↥(H₁ ∩ H₂) ≃ₜ frontier (handlebody g) :=
    { toFun := fun q => ⟨(e₁ ⟨q.1, q.2.1⟩ : ℂ × ℝ), (he₁ ⟨q.1, q.2.1⟩).1 q.2.2⟩
      invFun := fun q => ⟨(e₁.symm ⟨q.1, frontier_subset_iff_isClosed.2
          (isClosed_handlebody g) q.2⟩ : T.carrier), Subtype.prop _,
        (he₁ _).2 (by rw [e₁.apply_symm_apply]; exact q.2)⟩
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (isOfType_frontier_handlebody g).isSurfaceOfType.of_homeomorph eS.symm

/-- The Heegaard surface is covered by discs. -/
theorem hasPlaneCharts_inter (hs : IsHeegaardSplitting g H₁ H₂) :
    Canon.HasPlaneCharts ↥(H₁ ∩ H₂) := by
  have hS := isSurfaceOfType_inter hs
  refine Canon.hasPlaneCharts_of_manifoldInterior_eq_univ (compl_empty_iff.1 ?_)
  have := hS.boundaryComponents.some.isEmpty
  exact eq_empty_of_forall_notMem fun x hx => isEmptyElim (ConnectedComponents.mk
    (⟨x, hx⟩ : Canon.manifoldBoundary 2 ↥(H₁ ∩ H₂)))

/-- The circle, run once round in a unit of time. -/
def turn (u : ℝ) : Circle := Circle.exp (2 * π * u)

/-- The point at an angle is met at the corresponding part of the time. -/
theorem turn_div (s : ℝ) : turn (s / (2 * π)) = Circle.exp s := by
  rw [turn, mul_div_cancel₀ _ Real.two_pi_pos.ne']

/-- A little later than a point with given angle. -/
theorem turn_add (s u : ℝ) : turn (s / (2 * π) + u) = Circle.exp s * Circle.exp (2 * π * u) := by
  rw [turn, mul_add, Circle.exp_add, mul_div_cancel₀ _ Real.two_pi_pos.ne']

theorem continuous_turn : Continuous turn :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)

theorem periodic_turn : Periodic turn 1 := fun u => by
  show Circle.exp (2 * π * (u + 1)) = _
  rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  rfl

/-- Two times of one point differ by an integer. -/
theorem turn_eq_turn {u v : ℝ} (h : turn u = turn v) : ∃ k : ℤ, v = u + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  refine ⟨-k, ?_⟩
  push_cast
  nlinarith [Real.pi_pos]

theorem surjective_turn : Surjective turn := fun z => by
  obtain ⟨r, rfl⟩ := Circle.exp_surjective z
  exact ⟨r / (2 * π), turn_div r⟩

theorem tendsto_two_pi_mul : Tendsto (fun u : ℝ => 2 * π * u) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((by fun_prop : Continuous fun u : ℝ => 2 * π * u).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos Real.two_pi_pos hu

/-- Every circle of an embedded family is embedded. -/
theorem isEmbedding_of_uncurry {k : ℕ} {α : Fin k → Circle → T.carrier}
    (hα : IsEmbedding (uncurry α)) (i : Fin k) : IsEmbedding (α i) :=
  hα.comp (isEmbedding_prodMkRight i)

/-- Crossings on one circle of a family have different angles. -/
theorem eq_of_angle_eq {k : ℕ} {l : Fin k → List (Fin n)} {α : Fin k → Circle → T.carrier}
    (hα : IsEmbedding (uncurry α)) {s : Fin n → ℝ} (hs : ∀ x, s x ∈ Ioo 0 (2 * π))
    (hl : ∀ i, (l i).Pairwise fun x y => s x < s y) {i j : Fin k} {x y : Fin n} (hx : x ∈ l i)
    (hy : y ∈ l j) (h : α i (Circle.exp (s x)) = α j (Circle.exp (s y))) : x = y := by
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1
    (hα.injective (a₁ := (i, Circle.exp (s x))) (a₂ := (j, Circle.exp (s y))) h)
  have hxy : s x = s y := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp)
    (Ioo_subset_Ico_self (hs x)) (Ioo_subset_Ico_self (hs y)) h
  by_contra hne
  have : Std.Symm fun x y => s x ≠ s y := ⟨fun _ _ h => h.symm⟩
  exact List.Pairwise.forall (R := fun x y => s x ≠ s y) ((hl i).imp fun h => h.ne) hx hy hne hxy

/-- The velocity of a curve which a map straightens. -/
theorem mfderiv_velocity {F : Canon.ClosedOrientedManifold 2} {c : F.carrier → ℂ}
    {γ : Canon.SimpleClosedCurve (𝓡 2) F.carrier} {τ : ℝ} {w : ℂ}
    (hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) c (γ τ))
    (h : ∀ᶠ u in 𝓝 (0 : ℝ), c (γ (τ + u)) = u • w) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) c (γ τ) (γ.velocity τ) = w := by
  have h1 := hc.hasMFDerivAt.comp τ
    ((γ.contMDiff_toFun τ).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasFDerivAt (fun u : ℝ => (u - τ) • w) ((ContinuousLinearMap.id ℝ ℝ).smulRight w) τ :=
    ((hasFDerivAt_id τ).sub_const τ).smul_const w
  have heq : c ∘ γ.toFun =ᶠ[𝓝 τ] fun u => (u - τ) • w := by
    have ht : Tendsto (fun u : ℝ => u - τ) (𝓝 τ) (𝓝 0) := by
      simpa using (continuous_sub_right τ).tendsto τ
    filter_upwards [ht.eventually h] with u hu
    rw [Function.comp_apply, ← hu, add_sub_cancel]
  exact (DFunLike.congr_fun (hasMFDerivAt_unique (h2.congr_of_eventuallyEq heq).hasMFDerivAt h1)
    (1 : ℝ)).symm.trans (one_smul ℝ w)

variable {C : CrossingCode m m' (Fin n)} {α : Fin m → Circle → T.carrier}
  {β : Fin m' → Circle → T.carrier} {s t : Fin n → ℝ}

/-- **The circles of a code on a smooth surface.**  The lower and upper circles of a diagram with a
code are smooth curves on a closed smooth surface that is embedded as the Heegaard surface, and each
crossing is straightened at the times of its angles. -/
theorem exists_smoothSurface (hs : IsHeegaardSplitting g H₁ H₂) (hα : IsEmbedding (uncurry α))
    (hβ : IsEmbedding (uncurry β)) (hαs : range (uncurry α) ⊆ H₁ ∩ H₂)
    (hβs : range (uncurry β) ⊆ H₁ ∩ H₂)
    (hst : ∀ x, s x ∈ Ioo 0 (2 * π) ∧ t x ∈ Ioo 0 (2 * π))
    (hl : ∀ i, (C.lower i).Pairwise fun x y => s x < s y)
    (hx : ∀ i j, ∀ x ∈ C.lower i, x ∈ C.upper j → IsHeegaardCrossing
      (Manifold.Orientation.ofOther T.orientation) H₁ H₂ (α i) (β j) (Circle.exp (s x))
      (Circle.exp (t x)) (C.sign x))
    (hall : ∀ i j u v, α i u = β j v → ∃ x ∈ C.lower i, x ∈ C.upper j ∧ Circle.exp (s x) = u) :
    ∃ (F : Canon.ClosedOrientedManifold 2) (incl : F.carrier → T.carrier)
      (a : Fin m → Canon.SimpleClosedCurve (𝓡 2) F.carrier)
      (b : Fin m' → Canon.SimpleClosedCurve (𝓡 2) F.carrier),
      ConnectedSpace F.carrier ∧ Canon.IsSurfaceOfType g 0 F.carrier ∧ IsEmbedding incl ∧
      range incl = H₁ ∩ H₂ ∧ (∀ i, incl '' (a i).range = range (α i)) ∧
      (∀ j, incl '' (b j).range = range (β j)) ∧
      ∀ i j, ∀ x ∈ C.lower i, x ∈ C.upper j → incl (a i (s x / (2 * π))) = α i (Circle.exp (s x)) ∧
        Nonempty (StraightCrossing H₁ H₂ incl (a i) (b j) (s x / (2 * π)) (t x / (2 * π))
          (C.sign x)) := by
  classical
  have hS := isSurfaceOfType_inter hs
  have hX := hasPlaneCharts_inter hs
  have := hS.compactSpace
  choose i hi using C.exists_lower
  choose j hj using C.exists_upper
  have hi' : ∀ {x a b}, x ∈ C.lower a → x ∈ C.lower b → a = b := fun {x a b} =>
    (CrossingCodes.existsUnique_of_nodup_flatten C.nodup_lower C.exists_lower x).unique
  have hj' : ∀ {x a b}, x ∈ C.upper a → x ∈ C.upper b → a = b := fun {x a b} =>
    (CrossingCodes.existsUnique_of_nodup_flatten C.nodup_upper C.exists_upper x).unique
  choose ψ c hψ hsymm hsrc hpt haxis hre him using fun x =>
    exists_crossingChart hX (hx (i x) (j x) x (hi x) (hj x))
  let K : Fin m ⊕ Fin m' → Circle → T.carrier := Sum.elim α β
  have hK : ∀ l, IsEmbedding (K l) := fun l => by
    cases l with
    | inl a => exact isEmbedding_of_uncurry hα a
    | inr b => exact isEmbedding_of_uncurry hβ b
  have hKs : ∀ l z, K l z ∈ H₁ ∩ H₂ := fun l z => by
    cases l with
    | inl a => exact hαs ⟨(a, z), rfl⟩
    | inr b => exact hβs ⟨(b, z), rfl⟩
  let γ : Fin m ⊕ Fin m' → ℝ → ↥(H₁ ∩ H₂) := fun l u => ⟨K l (turn u), hKs l _⟩
  have hγ : ∀ l (y : ↥(H₁ ∩ H₂)), y ∈ range (γ l) ↔ (y : T.carrier) ∈ range (K l) := fun l y => by
    refine ⟨?_, fun ⟨z, hz⟩ => ?_⟩
    · rintro ⟨u, rfl⟩
      exact mem_range_self _
    · obtain ⟨u, rfl⟩ := surjective_turn z
      exact ⟨u, Subtype.ext hz⟩
  have hγA : ∀ x, (γ (.inl (i x)) (s x / (2 * π)) : T.carrier) = α (i x) (Circle.exp (s x)) :=
    fun x => congrArg (α (i x)) (turn_div (s x))
  have hγB : ∀ x, (γ (.inr (j x)) (t x / (2 * π)) : T.carrier) = β (j x) (Circle.exp (t x)) :=
    fun x => congrArg (β (j x)) (turn_div (t x))
  have hεs : ∀ x, ((C.sign x : ℤ) : ℝ) = 1 ∨ ((C.sign x : ℤ) : ℝ) = -1 := fun x => by
    rcases Int.units_eq_one_or (C.sign x) with e | e <;> simp [e]
  let D : Canon.AxisCrossings ↥(H₁ ∩ H₂) (Fin m ⊕ Fin m') (Fin n) :=
    { curve := γ
      continuous_curve := fun l => ((hK l).continuous.comp continuous_turn).subtype_mk _
      periodic_curve := fun l u => Subtype.ext (congrArg (K l) (periodic_turn u))
      curve_injective_mod := fun l u v h => turn_eq_turn ((hK l).injective (congrArg Subtype.val h))
      fst := fun x => .inl (i x)
      snd := fun x => .inr (j x)
      fstTime := fun x => s x / (2 * π)
      sndTime := fun x => t x / (2 * π)
      sign := fun x => ((C.sign x : ℤ) : ℝ)
      sign_eq := hεs
      fst_ne_snd := fun x => by simp
      chart := c
      mem_source := fun x => (hsrc x _ (hγA x)).1
      map_point := fun x => (hsrc x _ (hγA x)).2
      eq_point := fun x => Subtype.ext ((hγB x).trans ((hpt x).symm.trans (hγA x).symm))
      im_eq_zero_iff := fun x y hy => (haxis x y hy).1.trans (hγ (.inl (i x)) y).symm
      re_eq_zero_iff := fun x y hy => (haxis x y hy).2.trans (hγ (.inr (j x)) y).symm
      eventually_re_pos := fun x => by
        filter_upwards [tendsto_two_pi_mul.eventually (hre x)] with u hu
        exact hu _ (congrArg (α (i x)) (turn_add (s x) u))
      eventually_im_pos := fun x => by
        filter_upwards [tendsto_two_pi_mul.eventually (him x)] with u hu
        exact hu _ (congrArg (β (j x)) (turn_add (t x) u))
      point_injective := fun x y h => eq_of_angle_eq hα (fun x => (hst x).1) hl (hi x) (hi y)
        ((hγA x).symm.trans ((congrArg Subtype.val h).trans (hγA y)))
      exists_crossing := fun l l' hne u v h => by
        have h' : K l (turn u) = K l' (turn v) := congrArg Subtype.val h
        have key : ∀ a b u v, α a (turn u) = β b (turn v) → ∃ x, i x = a ∧ j x = b ∧
            Circle.exp (s x) = turn u := fun a b u v h => by
          obtain ⟨x, hxa, hxb, hx⟩ := hall a b _ _ h
          exact ⟨x, hi' (hi x) hxa, hj' (hj x) hxb, hx⟩
        rcases l with a | a <;> rcases l' with b | b
        · exact absurd (congrArg Sum.inl (Prod.ext_iff.1 (hα.injective (a₁ := (a, turn u))
            (a₂ := (b, turn v)) h')).1) hne
        · obtain ⟨x, rfl, rfl, hx⟩ := key a b u v h'
          exact ⟨x, Subtype.ext ((hγA x).trans (congrArg (α (i x)) hx)), .inl ⟨rfl, rfl⟩⟩
        · obtain ⟨x, rfl, rfl, hx⟩ := key b a v u h'.symm
          exact ⟨x, Subtype.ext ((hγA x).trans ((congrArg (α (i x)) hx).trans h'.symm)),
            .inr ⟨rfl, rfl⟩⟩
        · exact absurd (congrArg Sum.inr (Prod.ext_iff.1 (hβ.injective (a₁ := (a, turn u))
            (a₂ := (b, turn v)) h')).1) hne }
  obtain ⟨cs, hman, γ', hrange, hloc⟩ := D.exists_smoothing hX
  obtain ⟨o⟩ := hS.orientable.isSmoothlyOrientable (n := 2) (M := ↥(H₁ ∩ H₂))
  let F : Canon.ClosedOrientedManifold 2 := { carrier := ↥(H₁ ∩ H₂), orientation := o }
  have himage : ∀ l, (Subtype.val : ↥(H₁ ∩ H₂) → T.carrier) '' (γ' l).range = range (K l) :=
    fun l => by
      rw [hrange l]
      ext y
      refine ⟨?_, fun hy => ?_⟩
      · rintro ⟨z, hz, rfl⟩
        exact (hγ l z).1 hz
      · obtain ⟨z, rfl⟩ := hy
        exact ⟨⟨K l z, hKs l z⟩, (hγ l _).2 (mem_range_self z), rfl⟩
  refine ⟨F, Subtype.val, fun a => γ' (.inl a), fun b => γ' (.inr b), hS.connectedSpace, hS,
    IsEmbedding.subtypeVal, Subtype.range_coe, fun a => himage (.inl a), fun b => himage (.inr b),
    fun a b x hxa hxb => ?_⟩
  obtain rfl := hi' (hi x) hxa
  obtain rfl := hj' (hj x) hxb
  refine ⟨(congrArg Subtype.val (hloc x).1).trans (hγA x), ⟨?_⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hloc x
  set p : F.carrier := D.curve (D.fst x) (D.fstTime x)
  have hp1 : γ' (.inl (i x)) (s x / (2 * π)) = p := h1
  have hp2 : γ' (.inr (j x)) (t x / (2 * π)) = p := h2
  let r : ℂ ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr
  have hr1 : r 1 = EuclideanSpace.single 0 (1 : ℝ) := by
    ext k; fin_cases k <;> simp [r]
  have hrI : ∀ a : ℝ, r ((a : ℂ) * Complex.I) = EuclideanSpace.single 1 a := fun a => by
    ext k; fin_cases k <;> simp [r]
  let ch : OpenPartialHomeomorph F.carrier E2 :=
    (c x).trans r.toHomeomorph.toOpenPartialHomeomorph
  have hcp : c x p = 0 := D.map_point x
  have hc := h3.self_of_nhds
  have hchd : HasMFDerivAt (𝓡 2) (𝓡 2) ch p
      (r.toContinuousLinearEquiv.toContinuousLinearMap.comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c x) p)) :=
    r.toContinuousLinearEquiv.toContinuousLinearMap.hasMFDerivAt.comp p
      (hc.mdifferentiableAt (by simp)).hasMFDerivAt
  have hvel : ∀ l (τ : ℝ) (w : ℂ), γ' l τ = p → (∀ᶠ u in 𝓝 (0 : ℝ), c x (γ' l (τ + u)) = u • w) →
      mfderiv (𝓡 2) (𝓡 2) ch p ((γ' l).velocity τ) = r w := fun l τ w hτ hev => by
    rw [hchd.mfderiv]
    refine congrArg r ?_
    rw [← hτ] at hc ⊢
    exact mfderiv_velocity (F := F) (c := c x) (γ := γ' l) (hc.mdifferentiableAt (by simp)) hev
  exact
    { space := ψ x
      space_smooth := (hψ x).1
      space_injective := (hψ x).2.1
      space_preserves := (hψ x).2.2.1
      space_mem_fst := (hψ x).2.2.2.1
      space_mem_snd := (hψ x).2.2.2.2
      eq_point := hp1.trans hp2.symm
      chart := ch
      mem_source := by simpa [ch, hp1] using D.mem_source x
      chart_point := by
        show r (c x (γ' _ _)) = 0
        rw [hp1, hcp, map_zero]
      incl_symm := fun w _ => by
        show ((c x).symm (r.symm w) : T.carrier) = _
        rw [hsymm]
        refine congrArg (ψ x) (Canon.planeLineSplit.injective ?_)
        rw [Canon.planeLineSplit.apply_symm_apply]
        refine Prod.ext ?_ rfl
        ext k
        fin_cases k <;> simp [Canon.planeLineSplit, r]
      chart_smooth := by
        show ContMDiffAt (𝓡 2) (𝓡 2) ∞ (r ∘ c x) (γ' _ _)
        rw [hp1]
        exact r.toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.comp _ hc
      chart_regular := by
        show Bijective (mfderiv (𝓡 2) (𝓡 2) ch (γ' _ _))
        rw [hp1, hchd.mfderiv]
        exact r.bijective.comp h4
      chart_fst := by
        show mfderiv (𝓡 2) (𝓡 2) ch (γ' _ _) ((γ' _).velocity _) = _
        rw [hp1, hvel _ _ 1 hp1 (h5.mono fun u hu => by rw [hu]; simp), hr1]
      chart_snd := by
        show mfderiv (𝓡 2) (𝓡 2) ch (γ' _ _) ((γ' _).velocity _) = _
        rw [hp1, hvel _ _ ((((C.sign x : ℤ) : ℝ) : ℂ) * Complex.I) hp2 (h6.mono fun u hu => by
          rw [hu]; simp [D]; ring), hrI] }

end Published3.Links.CodeDiagram
