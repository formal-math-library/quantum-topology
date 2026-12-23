/-
The Maslov index of a pair of discs in two disjoint open sets.
-/
import Canon.Lemmas.FloerAnalysis.Stab.BlockChart
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The index of a pair of discs

A disc of tuples of points of two disjoint open sets is a pair of discs through the union of
tuples, which is biholomorphic there.  Frames along the two discs give one along the pair, in
which the determinants of the tangent lines of the tori are the products of those of the parts,
and the corner angles add; so the indices add.

## Main results

* `FloerTheory.BorderedUniqueness.hasMaslovIndex_appendTuple`: the index of a pair.
* `FloerTheory.BorderedUniqueness.isMaslovIndex_appendTuple`: the index of its class.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {dL dR : ℕ} {O₁ O₂ : Set S}

/-- Two vectors as one, as a complex linear map. -/
def appendVectors (m n : ℕ) : ((Fin m → ℂ) × (Fin n → ℂ)) →L[ℂ] (Fin (m + n) → ℂ) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _))
    (fun j => (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ _ _)))

/-- It appends the vectors. -/
theorem appendVectors_apply {m n : ℕ} (p : (Fin m → ℂ) × (Fin n → ℂ)) :
    appendVectors m n p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [appendVectors]

section Frame

variable (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)

/-- The two parts of a tuple of the block depend holomorphically on it. -/
theorem contMDiffAt_blockParts {s : SymmetricProductSpace S (dL + dR)}
    (hs : s ∈ (Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).target) :
    ContMDiffAt 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dL → ℂ) ω
        (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).1) s ∧
      ContMDiffAt 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dR → ℂ) ω
        (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).2) s := by
  have h := (Stab.contMDiffOn_blockChart_symm (a := dL) (b := dR) hO₁ hO₂ hd).contMDiffAt
    ((Stab.blockChart hO₁ hO₂ hd).open_target.mem_nhds hs)
  rwa [contMDiffAt_prod_iff] at h

/-- The derivatives of the two parts have no common zero but zero. -/
theorem eq_zero_of_mfderiv_blockParts {s : SymmetricProductSpace S (dL + dR)}
    (hs : s ∈ (Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).target) {v : Fin (dL + dR) → ℂ}
    (h₁ : (mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dL → ℂ)
      (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).1) s v :
        Fin dL → ℂ) = 0)
    (h₂ : (mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dR → ℂ)
      (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).2) s v :
        Fin dR → ℂ) = 0) : v = 0 := by
  set e := Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd
  have he : e.MDifferentiable ((𝓘(ℂ, Fin dL → ℂ)).prod 𝓘(ℂ, Fin dR → ℂ))
      𝓘(ℂ, Fin (dL + dR) → ℂ) :=
    ⟨(Stab.contMDiffOn_blockChart hO₁ hO₂ hd).mdifferentiableOn (by simp),
      (Stab.contMDiffOn_blockChart_symm hO₁ hO₂ hd).mdifferentiableOn (by simp)⟩
  obtain ⟨c₁, c₂⟩ := contMDiffAt_blockParts hO₁ hO₂ hd hs
  have hp := (c₁.mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
    (c₂.mdifferentiableAt (by simp)).hasMFDerivAt
  exact he.symm.mfderiv_injective hs
    (((DFunLike.congr_fun hp.mfderiv v).trans
      (Prod.ext (y := ((0 : Fin dL → ℂ), (0 : Fin dR → ℂ))) h₁ h₂)).trans (map_zero _).symm)

/-- At an ordered tuple of the block the derivatives of the parts after that of the quotient map
are those of the quotient maps at the two halves. -/
theorem mfderiv_blockParts_mk {P : Fin (dL + dR) → S} (hP₁ : ∀ k, P (Fin.castAdd dR k) ∈ O₁)
    (hP₂ : ∀ k, P (Fin.natAdd dL k) ∈ O₂) (v : Fin (dL + dR) → ℂ) :
    (mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dL → ℂ)
        (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).1) (mk P)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (dL + dR) => 𝓘(ℂ)) 𝓘(ℂ, Fin (dL + dR) → ℂ)
          (mk : (Fin (dL + dR) → S) → SymmetricProductSpace S (dL + dR)) P v) : Fin dL → ℂ) =
      mfderiv (ModelWithCorners.pi fun _ : Fin dL => 𝓘(ℂ)) 𝓘(ℂ, Fin dL → ℂ)
        (mk : (Fin dL → S) → SymmetricProductSpace S dL) (fun k => P (Fin.castAdd dR k))
        (fun k => v (Fin.castAdd dR k)) ∧
    (mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dR → ℂ)
        (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).2) (mk P)
        (mfderiv (ModelWithCorners.pi fun _ : Fin (dL + dR) => 𝓘(ℂ)) 𝓘(ℂ, Fin (dL + dR) → ℂ)
          (mk : (Fin (dL + dR) → S) → SymmetricProductSpace S (dL + dR)) P v) : Fin dR → ℂ) =
      mfderiv (ModelWithCorners.pi fun _ : Fin dR => 𝓘(ℂ)) 𝓘(ℂ, Fin dR → ℂ)
        (mk : (Fin dR → S) → SymmetricProductSpace S dR) (fun k => P (Fin.natAdd dL k))
        (fun k => v (Fin.natAdd dL k)) := by
  set e := Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd with he
  have hsplit : ∀ p : Fin (dL + dR) → S, (∀ k, p (Fin.castAdd dR k) ∈ O₁) →
      (∀ k, p (Fin.natAdd dL k) ∈ O₂) → mk p ∈ e.target ∧
        e.symm (mk p) = (mk fun k => p (Fin.castAdd dR k), mk fun k => p (Fin.natAdd dL k)) := by
    intro p h₁ h₂
    have hq : (mk fun k => p (Fin.castAdd dR k), mk fun k => p (Fin.natAdd dL k)) ∈ e.source := by
      refine (Stab.mem_blockChart_source hO₁ hO₂ hd).2 ⟨fun r hr => ?_, fun r hr => ?_⟩ <;>
        obtain ⟨k, rfl⟩ := mem_points_mk.1 hr
      exacts [h₁ k, h₂ k]
    have hval : e (mk fun k => p (Fin.castAdd dR k), mk fun k => p (Fin.natAdd dL k)) = mk p := by
      rw [he, Stab.coe_blockChart, Stab.appendTuple_mk, Fin.append_castAdd_natAdd]
    exact ⟨hval ▸ e.map_source hq, hval ▸ e.left_inv hq⟩
  obtain ⟨c₁, c₂⟩ := contMDiffAt_blockParts hO₁ hO₂ hd (hsplit P hP₁ hP₂).1
  have hmk := (mdifferentiable_mk P).hasMFDerivAt
  have hev : ∀ᶠ p : Fin (dL + dR) → S in 𝓝 P,
      (∀ k, p (Fin.castAdd dR k) ∈ O₁) ∧ ∀ k, p (Fin.natAdd dL k) ∈ O₂ :=
    (eventually_all.2 fun k => (continuous_apply _).continuousAt.eventually_mem
        (hO₁.mem_nhds (hP₁ k))).and
      (eventually_all.2 fun k => (continuous_apply _).continuousAt.eventually_mem
        (hO₂.mem_nhds (hP₂ k)))
  refine ⟨?_, ?_⟩
  · have h1 := (c₁.mdifferentiableAt (by simp)).hasMFDerivAt.comp P hmk
    have h2 := HasMFDerivAt.comp P (mdifferentiable_mk fun k => P (Fin.castAdd dR k)).hasMFDerivAt
      (Stab.hasMFDerivAt_pi (g := fun (p : Fin (dL + dR) → S) k => p (Fin.castAdd dR k))
        fun k => Stab.hasMFDerivAt_comp_apply (h := id) (Fin.castAdd dR k)
          (hasMFDerivAt_id (I := 𝓘(ℂ)) (P (Fin.castAdd dR k))))
    have hEq : (fun t => (e.symm t).1) ∘ (mk : (Fin (dL + dR) → S) → _) =ᶠ[𝓝 P]
        (mk : (Fin dL → S) → SymmetricProductSpace S dL) ∘ fun p k => p (Fin.castAdd dR k) := by
      filter_upwards [hev] with p hp
      exact congrArg Prod.fst (hsplit p hp.1 hp.2).2
    exact DFunLike.congr_fun ((h1.mfderiv.symm.trans hEq.mfderiv_eq).trans h2.mfderiv) v
  · have h1 := (c₂.mdifferentiableAt (by simp)).hasMFDerivAt.comp P hmk
    have h2 := HasMFDerivAt.comp P (mdifferentiable_mk fun k => P (Fin.natAdd dL k)).hasMFDerivAt
      (Stab.hasMFDerivAt_pi (g := fun (p : Fin (dL + dR) → S) k => p (Fin.natAdd dL k))
        fun k => Stab.hasMFDerivAt_comp_apply (h := id) (Fin.natAdd dL k)
          (hasMFDerivAt_id (I := 𝓘(ℂ)) (P (Fin.natAdd dL k))))
    have hEq : (fun t => (e.symm t).2) ∘ (mk : (Fin (dL + dR) → S) → _) =ᶠ[𝓝 P]
        (mk : (Fin dR → S) → SymmetricProductSpace S dR) ∘ fun p k => p (Fin.natAdd dL k) := by
      filter_upwards [hev] with p hp
      exact congrArg Prod.snd (hsplit p hp.1 hp.2).2
    exact DFunLike.congr_fun ((h1.mfderiv.symm.trans hEq.mfderiv_eq).trans h2.mfderiv) v

/-- The frame along a pair made of frames along its parts. -/
def pairFrame (f : ℂ → SymmetricProductSpace S (dL + dR))
    (Φ : ℂ → (Fin dL → ℂ) →L[ℂ] (Fin dL → ℂ)) (Ψ : ℂ → (Fin dR → ℂ) →L[ℂ] (Fin dR → ℂ)) (z : ℂ) :
    (Fin (dL + dR) → ℂ) →L[ℂ] (Fin (dL + dR) → ℂ) :=
  (appendVectors dL dR).comp
    (((Φ z).comp (show (Fin (dL + dR) → ℂ) →L[ℂ] (Fin dL → ℂ) from
      mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dL → ℂ)
        (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).1) (f z))).prod
    ((Ψ z).comp (show (Fin (dL + dR) → ℂ) →L[ℂ] (Fin dR → ℂ) from
      mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dR → ℂ)
        (fun t => ((Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd).symm t).2) (f z))))

variable {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL)}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
  (hu : ∀ z, u z = Stab.appendTuple (v z, w z))
  (hv : ∀ z, ∀ r ∈ points (v z), r ∈ O₁) (hw : ∀ z, ∀ r ∈ points (w z), r ∈ O₂)

include hu in
omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The extension of a pair is the pair of the extensions. -/
theorem diskExtension_appendTuple (z : ℂ) :
    diskExtension u z = Stab.appendTuple (diskExtension v z, diskExtension w z) := by
  simp only [diskExtension]
  split_ifs <;> exact hu _

include hu hv hw

/-- The frame of a pair is a trivialisation. -/
theorem isTrivialization_pairFrame {Φ : ℂ → (Fin dL → ℂ) →L[ℂ] (Fin dL → ℂ)}
    {Ψ : ℂ → (Fin dR → ℂ) →L[ℂ] (Fin dR → ℂ)} (hΦ : IsTrivialization v Φ)
    (hΨ : IsTrivialization w Ψ) :
    IsTrivialization u (pairFrame hO₁ hO₂ hd (diskExtension u) Φ Ψ) := by
  intro z₀ hz₀
  set e := Stab.blockChart (a := dL) (b := dR) hO₁ hO₂ hd with he
  set f := diskExtension u with hf
  have hmem : ∀ z, (diskExtension v z, diskExtension w z) ∈ e.source := fun z => by
    refine (Stab.mem_blockChart_source hO₁ hO₂ hd).2 ⟨?_, ?_⟩ <;> simp only [diskExtension] <;>
      split_ifs
    exacts [hv _, hv _, hw _, hw _]
  have hfu : ∀ z, f z = e (diskExtension v z, diskExtension w z) := fun z => by
    rw [hf, diskExtension_appendTuple hu, he, Stab.coe_blockChart]
  have hft : ∀ z, f z ∈ e.target := fun z => hfu z ▸ e.map_source (hmem z)
  have hparts : ∀ z, e.symm (f z) = (diskExtension v z, diskExtension w z) := fun z =>
    hfu z ▸ e.left_inv (hmem z)
  obtain ⟨⟨Φ₀, hΦ₀⟩, hcΦ⟩ := hΦ z₀ hz₀
  obtain ⟨⟨Ψ₀, hΨ₀⟩, hcΨ⟩ := hΨ z₀ hz₀
  obtain ⟨c₁, c₂⟩ := contMDiffAt_blockParts hO₁ hO₂ hd (hft z₀)
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (pairFrame hO₁ hO₂ hd f Φ Ψ z₀) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      set x₁ := (show (Fin (dL + dR) → ℂ) →L[ℂ] (Fin dL → ℂ) from
        mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dL → ℂ) (fun t => (e.symm t).1) (f z₀)) x
      set x₂ := (show (Fin (dL + dR) → ℂ) →L[ℂ] (Fin dR → ℂ) from
        mfderiv 𝓘(ℂ, Fin (dL + dR) → ℂ) 𝓘(ℂ, Fin dR → ℂ) (fun t => (e.symm t).2) (f z₀)) x
      have hx' : Fin.append (Φ z₀ x₁) (Ψ z₀ x₂) = 0 :=
        (appendVectors_apply (Φ z₀ x₁, Ψ z₀ x₂)).symm.trans hx
      refine eq_zero_of_mfderiv_blockParts hO₁ hO₂ hd (hft z₀) ?_ ?_
      · have h0 : Φ z₀ x₁ = 0 := funext fun k => by
          simpa using congrFun hx' (Fin.castAdd dR k)
        exact ((DFunLike.congr_fun hΦ₀ x₁).symm.trans (congrArg Φ₀ h0)).trans (map_zero Φ₀)
      · have h0 : Ψ z₀ x₂ = 0 := funext fun k => by
          simpa using congrFun hx' (Fin.natAdd dL k)
        exact ((DFunLike.congr_fun hΨ₀ x₂).symm.trans (congrArg Ψ₀ h0)).trans (map_zero Ψ₀)
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (pairFrame hO₁ hO₂ hd f Φ Ψ z₀).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    exact ⟨g.toContinuousLinearMap, ContinuousLinearMap.ext fun x => LinearMap.congr_fun hg x⟩
  · have hcf : ContinuousWithinAt f (closedBall 0 1) z₀ :=
      MultiplicityUnique.continuousOn_diskExtension _ z₀ hz₀
    have hv' := fun z => congrArg₂ (fun p q => (Φ z).comp (show (Fin dL → ℂ) →L[ℂ] (Fin dL → ℂ)
      from mfderiv 𝓘(ℂ, Fin dL → ℂ) 𝓘(ℂ, Fin dL → ℂ) (chartAt (Fin dL → ℂ) p).symm
        (chartAt (Fin dL → ℂ) p q))) (congrArg Prod.fst (hparts z₀)) (congrArg Prod.fst (hparts z))
    have hw' := fun z => congrArg₂ (fun p q => (Ψ z).comp (show (Fin dR → ℂ) →L[ℂ] (Fin dR → ℂ)
      from mfderiv 𝓘(ℂ, Fin dR → ℂ) 𝓘(ℂ, Fin dR → ℂ) (chartAt (Fin dR → ℂ) p).symm
        (chartAt (Fin dR → ℂ) p q))) (congrArg Prod.snd (hparts z₀)) (congrArg Prod.snd (hparts z))
    have h1 := Stab.continuousWithinAt_comp_mfderiv hz₀ hcf (c₁.of_le le_top) (A := Φ)
      (hcΦ.congr (fun z _ => hv' z) (hv' z₀))
    have h2 := Stab.continuousWithinAt_comp_mfderiv hz₀ hcf (c₂.of_le le_top) (A := Ψ)
      (hcΨ.congr (fun z _ => hw' z) (hw' z₀))
    let E := appendVectors dL dR
    refine (((continuousWithinAt_const (b := E.comp (ContinuousLinearMap.inl ℂ _ _))).clm_comp
      h1).add ((continuousWithinAt_const (b := E.comp (ContinuousLinearMap.inr ℂ _ _))).clm_comp
        h2)).congr (fun z _ => ?_) ?_
    all_goals
      refine ContinuousLinearMap.ext fun x => ?_
      exact (congrArg E (Prod.ext (add_zero _).symm (zero_add _).symm)).trans (map_add E _ _)

/-- Angles of the tori of the parts add to an angle of the torus of the pair. -/
theorem isBoundaryAngle_pairFrame {c : Fin dL → Set S} {γ : Fin dR → Set S}
    {Φ : ℂ → (Fin dL → ℂ) →L[ℂ] (Fin dL → ℂ)} {Ψ : ℂ → (Fin dR → ℂ) →L[ℂ] (Fin dR → ℂ)}
    {t₀ t₁ : ℝ} {ϑ η : ℝ → ℝ} (hϑ : IsBoundaryAngle mk c v Φ t₀ t₁ ϑ)
    (hη : IsBoundaryAngle mk γ w Ψ t₀ t₁ η) :
    IsBoundaryAngle mk (Fin.append c γ) u (pairFrame hO₁ hO₂ hd (diskExtension u) Φ Ψ) t₀ t₁
      fun t => ϑ t + η t := by
  obtain ⟨hcϑ, P, τ, D, hD⟩ := hϑ
  obtain ⟨hcη, Q, σ, E, hE⟩ := hη
  refine ⟨hcϑ.add hcη, fun t => Fin.append (P t) (Q t), fun t => Fin.append (τ t) (σ t),
    fun t => D t * E t, fun t ht => ?_⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := hD t ht
  obtain ⟨q1, q2, q3, q4, q5⟩ := hE t ht
  set z := Complex.exp (t * Complex.I) with hz
  have hPO : ∀ k, P t k ∈ O₁ := fun k => by
    have hk : P t k ∈ points (diskExtension v z) := p1 ▸ mem_points_mk.2 ⟨k, rfl⟩
    simp only [diskExtension] at hk
    split_ifs at hk <;> exact hv _ _ hk
  have hQO : ∀ k, Q t k ∈ O₂ := fun k => by
    have hk : Q t k ∈ points (diskExtension w z) := q1 ▸ mem_points_mk.2 ⟨k, rfl⟩
    simp only [diskExtension] at hk
    split_ifs at hk <;> exact hw _ _ hk
  have hcur : mk (Fin.append (P t) (Q t)) = diskExtension u z := by
    rw [diskExtension_appendTuple hu, ← Stab.appendTuple_mk, p1, q1]
  refine ⟨hcur, ?_, ?_, mul_ne_zero p4 q4, ?_⟩
  · intro k
    refine k.addCases (fun k => ?_) (fun k => ?_)
    · simpa only [Fin.append_left] using p2 k
    · simpa only [Fin.append_right] using q2 k
  · have hcol : ∀ x : Fin (dL + dR) → ℂ,
        pairFrame hO₁ hO₂ hd (diskExtension u) Φ Ψ z
          (mfderiv (ModelWithCorners.pi fun _ : Fin (dL + dR) => 𝓘(ℂ)) 𝓘(ℂ, Fin (dL + dR) → ℂ)
            (mk : (Fin (dL + dR) → S) → SymmetricProductSpace S (dL + dR))
            (Fin.append (P t) (Q t)) x) =
          Fin.append
            (Φ z (mfderiv (ModelWithCorners.pi fun _ : Fin dL => 𝓘(ℂ)) 𝓘(ℂ, Fin dL → ℂ)
              (mk : (Fin dL → S) → SymmetricProductSpace S dL) (P t)
              fun k => x (Fin.castAdd dR k)))
            (Ψ z (mfderiv (ModelWithCorners.pi fun _ : Fin dR => 𝓘(ℂ)) 𝓘(ℂ, Fin dR → ℂ)
              (mk : (Fin dR → S) → SymmetricProductSpace S dR) (Q t)
              fun k => x (Fin.natAdd dL k))) := fun x => by
      obtain ⟨e₁, e₂⟩ := mfderiv_blockParts_mk hO₁ hO₂ hd (P := Fin.append (P t) (Q t))
        (fun k => by simpa using hPO k) (fun k => by simpa using hQO k) x
      have h₁ : (fun k => Fin.append (P t) (Q t) (Fin.castAdd dR k)) = P t :=
        funext fun k => Fin.append_left _ _ k
      have h₂ : (fun k => Fin.append (P t) (Q t) (Fin.natAdd dL k)) = Q t :=
        funext fun k => Fin.append_right _ _ k
      rw [h₁] at e₁
      rw [h₂] at e₂
      rw [pairFrame, ← hcur]
      exact (appendVectors_apply _).trans
        (congrArg₂ (fun p q => Fin.append (Φ z p) (Ψ z q)) e₁ e₂)
    set τ' : Fin (dL + dR) → ℂ := Fin.append (τ t) (σ t) with hτ'
    set M := Matrix.of fun i k => (Φ z) (mfderiv (ModelWithCorners.pi fun _ : Fin dL => 𝓘(ℂ))
      𝓘(ℂ, Fin dL → ℂ) (mk : (Fin dL → S) → SymmetricProductSpace S dL) (P t)
      (Pi.single k (τ t k))) i with hM
    set N := Matrix.of fun i k => (Ψ z) (mfderiv (ModelWithCorners.pi fun _ : Fin dR => 𝓘(ℂ))
      𝓘(ℂ, Fin dR → ℂ) (mk : (Fin dR → S) → SymmetricProductSpace S dR) (Q t)
      (Pi.single k (σ t k))) i with hN
    set T := Matrix.of fun i k => pairFrame hO₁ hO₂ hd (diskExtension u) Φ Ψ z
      (mfderiv (ModelWithCorners.pi fun _ : Fin (dL + dR) => 𝓘(ℂ)) 𝓘(ℂ, Fin (dL + dR) → ℂ)
        (mk : (Fin (dL + dR) → S) → SymmetricProductSpace S (dL + dR))
        (Fin.append (P t) (Q t)) (Pi.single k (τ' k))) i with hT
    show D t * E t = T.det
    have hT' : T.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks M 0 0 N := by
      have s₁ : ∀ k : Fin dL, (fun j : Fin dL => (Pi.single (Fin.castAdd dR k)
          (τ' (Fin.castAdd dR k)) : Fin (dL + dR) → ℂ) (Fin.castAdd dR j)) =
            Pi.single k (τ t k) := fun k => funext fun j => by
        simp [hτ', Pi.single_apply, (Fin.castAdd_injective dL dR).eq_iff]
      have s₂ : ∀ k : Fin dR, (fun j : Fin dR => (Pi.single (Fin.natAdd dL k)
          (τ' (Fin.natAdd dL k)) : Fin (dL + dR) → ℂ) (Fin.natAdd dL j)) =
            Pi.single k (σ t k) := fun k => funext fun j => by
        simp [hτ', Pi.single_apply]
      have z₁ : ∀ k : Fin dR, (fun j : Fin dL => (Pi.single (Fin.natAdd dL k)
          (τ' (Fin.natAdd dL k)) : Fin (dL + dR) → ℂ) (Fin.castAdd dR j)) = 0 :=
        fun k => funext fun j => Pi.single_eq_of_ne
          (fun h => by simp [Fin.ext_iff] at h; omega) _
      have z₂ : ∀ k : Fin dL, (fun j : Fin dR => (Pi.single (Fin.castAdd dR k)
          (τ' (Fin.castAdd dR k)) : Fin (dL + dR) → ℂ) (Fin.natAdd dL j)) = 0 :=
        fun k => funext fun j => Pi.single_eq_of_ne
          (fun h => by simp [Fin.ext_iff] at h; omega) _
      ext (i | i) (k | k) <;>
        simp only [Matrix.submatrix_apply, hT, Matrix.of_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply] <;>
        rw [hcol] <;> simp only [Fin.append_left, Fin.append_right, s₁, s₂, z₁, z₂, hM, hN,
          Matrix.of_apply]
      · exact (congrArg (fun r => Φ z r i) (map_zero _)).trans (congrFun (map_zero (Φ z)) i)
      · exact (congrArg (fun r => Ψ z r i) (map_zero _)).trans (congrFun (map_zero (Ψ z)) i)
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv T, hT', Matrix.det_fromBlocks_zero₂₁,
      p3, q3]
  · show (D t * E t) ^ 2 = _
    rw [mul_pow, p5, q5, norm_mul, mul_pow, Complex.ofReal_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring

end Frame

omit [RiemannSurface S] [Nonempty S] in
/-- Corner angles of two tuples add to one of their union. -/
theorem isCornerAngle_appendTuple {a b : Fin dL → Set S} {α β : Fin dR → Set S}
    {x : SymmetricProductSpace S dL} {y : SymmetricProductSpace S dR} {Θ Ξ : ℝ}
    (hx : IsCornerAngle mk a b x Θ) (hy : IsCornerAngle mk α β y Ξ) :
    IsCornerAngle mk (Fin.append a α) (Fin.append b β) (Stab.appendTuple (x, y)) (Θ + Ξ) := by
  obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := hx
  obtain ⟨q, sa, sb, hq, hl, hΞ⟩ := hy
  refine ⟨Fin.append p q, Fin.append ta sa, Fin.append tb sb, ?_, fun i => ?_, ?_⟩
  · rw [← Stab.appendTuple_mk, hp, hq]
  · refine i.addCases (fun k => ?_) (fun k => ?_)
    · obtain ⟨h1, h2, h3, ⟨γ, g1, g2, g3, g4⟩, h5⟩ := hk k
      simp only [Fin.append_left]
      refine ⟨h1, h2, h3, ⟨γ, g1, fun t => ?_, g3, g4⟩, h5⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (g2 t)
      exact mem_iUnion.2 ⟨Fin.castAdd dR j, by rwa [Fin.append_left]⟩
    · obtain ⟨h1, h2, h3, ⟨γ, g1, g2, g3, g4⟩, h5⟩ := hl k
      simp only [Fin.append_right]
      refine ⟨h1, h2, h3, ⟨γ, g1, fun t => ?_, g3, g4⟩, h5⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (g2 t)
      exact mem_iUnion.2 ⟨Fin.natAdd dL j, by rwa [Fin.append_right]⟩
  · rw [Fin.sum_univ_add, hΘ, hΞ]
    simp only [Fin.append_left, Fin.append_right]

/-- **The index of a pair of discs** in two disjoint open sets is the sum of their indices. -/
theorem hasMaslovIndex_appendTuple (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)
    {a b : Fin dL → Set S} {α β : Fin dR → Set S} {x x' : SymmetricProductSpace S dL}
    {y y' : SymmetricProductSpace S dR}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
    (hu : ∀ z, u z = Stab.appendTuple (v z, w z))
    (hv : ∀ z, ∀ r ∈ points (v z), r ∈ O₁) (hw : ∀ z, ∀ r ∈ points (w z), r ∈ O₂) {μ ν : ℤ}
    (hμ : HasMaslovIndex mk a b x x' v μ) (hν : HasMaslovIndex mk α β y y' w ν) :
    HasMaslovIndex mk (Fin.append a α) (Fin.append b β) (Stab.appendTuple (x, y))
      (Stab.appendTuple (x', y')) u (μ + ν) := by
  obtain ⟨Φ, ϑa, ϑb, Θ, Θ', hΦ, hϑa, hϑb, hΘ, hΘ', hμ⟩ := hμ
  obtain ⟨Ψ, ηa, ηb, Ξ, Ξ', hΨ, hηa, hηb, hΞ, hΞ', hν⟩ := hν
  refine ⟨_, _, _, _, _, isTrivialization_pairFrame hO₁ hO₂ hd hu hv hw hΦ hΨ,
    isBoundaryAngle_pairFrame hO₁ hO₂ hd hu hv hw hϑa hηa,
    isBoundaryAngle_pairFrame hO₁ hO₂ hd hu hv hw hϑb hηb,
    isCornerAngle_appendTuple hΘ hΞ, isCornerAngle_appendTuple hΘ' hΞ', ?_⟩
  push_cast
  linarith

/-- **The class of a pair of discs** in two disjoint open sets has the sum of the indices, for
families of circles that are, up to renumbering, those of the two discs. -/
theorem isMaslovIndex_appendTuple (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) (hd : Disjoint O₁ O₂)
    {a b : Fin dL → Circle → S} {α β : Fin dR → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β)
    {A B : Fin (dL + dR) → Circle → S}
    (π ρ : Equiv.Perm (Fin (dL + dR))) (hπ : ∀ k, range (A (π k)) = range (Fin.append a α k))
    (hρ : ∀ k, range (B (ρ k)) = range (Fin.append b β k))
    {x x' : SymmetricProductSpace S dL} {y y' : SymmetricProductSpace S dR}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dL)}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dR)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (dL + dR))}
    (hu : ∀ z, u z = Stab.appendTuple (v z, w z))
    (hv : ∀ z, ∀ r ∈ points (v z), r ∈ O₁) (hw : ∀ z, ∀ r ∈ points (w z), r ∈ O₂)
    (hvW : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x x' v)
    (hwW : IsWhitneyDisk (torus (range ∘ α)) (torus (range ∘ β)) y y' w)
    (huW : IsWhitneyDisk (torus (range ∘ A)) (torus (range ∘ B)) (Stab.appendTuple (x, y))
      (Stab.appendTuple (x', y')) u) {μ ν : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b)
      (Quot.mk _ ⟨v, hvW⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') μ)
    (hν : IsMaslovIndex (range ∘ α) (range ∘ β)
      (Quot.mk _ ⟨w, hwW⟩ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) y y') ν) :
    IsMaslovIndex (range ∘ A) (range ∘ B)
      (Quot.mk _ ⟨u, huW⟩ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B))
        (Stab.appendTuple (x, y)) (Stab.appendTuple (x', y'))) (μ + ν) := by
  have hrep : ∀ {d : ℕ} {c e : Fin d → Circle → S}, CurveFamily.IsCurveFamily c →
      CurveFamily.IsCurveFamily e → CurveFamily.Crosses c e →
      ∀ {p p' : SymmetricProductSpace S d} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
        (hf : IsWhitneyDisk (torus (range ∘ c)) (torus (range ∘ e)) p p' f) {m : ℤ},
        IsMaslovIndex (range ∘ c) (range ∘ e)
          (Quot.mk _ ⟨f, hf⟩ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ e)) p p') m →
          HasMaslovIndex mk (range ∘ c) (range ∘ e) p p' f m := by
    intro d c e hc he hce p p' f hf m hm
    have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
      IsManifold.of_le (n := ω) le_top
    obtain ⟨k, hk, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
      (fun r hr => bijective_mfderiv_mk hr) hc he (ContinuousMap.HomotopicWith.refl f hf)
    rw [(DiagramClasses.existsUnique_hasClassMaslovIndex hc he hce _).unique hm
      ⟨f, hf, rfl, hk⟩]
    exact hk
  have happ : ∀ {c : Fin dL → Circle → S} {γ : Fin dR → Circle → S}
      {C : Fin (dL + dR) → Circle → S} {σ : Equiv.Perm (Fin (dL + dR))},
      (∀ k, range (C (σ k)) = range (Fin.append c γ k)) →
        range ∘ C = (Fin.append (range ∘ c) (range ∘ γ) : Fin (dL + dR) → Set S) ∘ σ.symm := by
    intro c γ C σ hσ
    funext i
    obtain ⟨i, rfl⟩ := σ.surjective i
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hσ]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp
  refine ⟨u, huW, rfl, ?_⟩
  obtain ⟨Φ, ϑa, ϑb, Θ, Θ', hΦ, hϑa, hϑb, hΘ, hΘ', hi⟩ :=
    hasMaslovIndex_appendTuple hO₁ hO₂ hd hu hv hw (hrep ha hb hab hvW hμ) (hrep hα hβ hαβ hwW hν)
  have hcorner : ∀ {p : SymmetricProductSpace S (dL + dR)} {Γ : ℝ},
      IsCornerAngle mk (Fin.append (range ∘ a) (range ∘ α)) (Fin.append (range ∘ b) (range ∘ β))
        p Γ → IsCornerAngle mk (range ∘ A) (range ∘ B) p Γ := by
    intro p Γ h
    obtain ⟨r, ta, tb, hr, hk, hΓ⟩ := isCornerAngle_comp_perm π.symm h
    rw [happ hπ, happ hρ]
    refine ⟨r, ta, tb, hr, fun k => ?_, hΓ⟩
    simp only [Function.comp_apply] at hk ⊢
    rw [ρ.symm.surjective.iUnion_comp (Fin.append (range ∘ b) (range ∘ β)),
      ← π.symm.surjective.iUnion_comp (Fin.append (range ∘ b) (range ∘ β))]
    exact hk k
  refine ⟨Φ, ϑa, ϑb, Θ, Θ', hΦ, ?_, ?_, hcorner hΘ, hcorner hΘ', hi⟩
  · exact happ hπ ▸ isBoundaryAngle_comp_perm π.symm hϑa
  · exact happ hρ ▸ isBoundaryAngle_comp_perm ρ.symm hϑb

end FloerTheory.BorderedUniqueness

end
