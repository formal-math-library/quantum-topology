/-
Maps of curves that are exact on discs in the core.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ExactDiscs
import Canon.Lemmas.GromovWitten.VirtualClass.MarkedLimit

/-!
# Exact discs in the core

A map that shows a nodal curve nearly within data for its nodes, and that is near the identity of
given discs, is changed on the discs to the identity.

## Main results

* `StableMappingClass.Moduli.NodalCurve.exists_exact_of_discs`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A holomorphic disc in a surface is a coordinate, also when its parameter is scaled. -/
theorem exists_coordinate_of_disc {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {D : ℂ → X}
    {b c : ℝ} (hc : 0 < c) (hD : ∀ u ∈ ball 0 b, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω D u)
    (hDi : InjOn D (ball 0 b)) : ∃ w : OpenPartialHomeomorph X ℂ,
      (∀ v, w.symm v = D (c * v)) ∧ ∀ v, v ∈ w.target ↔ (c * v : ℂ) ∈ ball (0 : ℂ) b := by
  have hl : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω D (ball 0 b) := fun v => hD v.1 v.2
  have hopen : IsOpenMap ((ball (0 : ℂ) b).domRestrict D) := isOpenMap_iff_nhds_le.2 fun v => by
    change 𝓝 (D v) ≤ map (D ∘ Subtype.val) (𝓝 v)
    rw [← map_map, isOpen_ball.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hl.isLocalHomeomorphOn.map_nhds_eq v.2]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hDi.toPartialEquiv
    (fun u hu => (hD u hu).contMDiffAt.continuousAt.continuousWithinAt) hopen isOpen_ball
  exact ⟨((Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc.ne')
    ).toOpenPartialHomeomorph.trans e).symm, fun v => rfl, fun v => by simp [e]⟩

namespace NodalCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι κ : Type*} [Finite ι] [Finite κ] {m : ℕ} {z : ι × Bool → OpenPartialHomeomorph X ℂ} {r ε : ℝ}

/-- **Exact discs in the core.**  Let nodal curves be nearly within data for their nodes by maps
`h`, and let these be, on rings in discs `D₀ i` of the data and `D i` of the curves, holomorphic and
close enough to the identity, the centres being mapped to each other.  Then they may be changed on
the discs so that they carry the parameter `u` to itself for `|u| ≤ a i`. -/
theorem exists_exact_of_discs (hr : 0 < r) (hz : ∀ σ, closedBall 0 r ⊆ (z σ).target)
    (hzd : Pairwise (Disjoint on fun σ => (z σ).symm '' closedBall 0 r)) {D₀ : κ → ℂ → X}
    {a b : κ → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hD₀ : ∀ i, ∀ u ∈ ball 0 (b i), IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (D₀ i) u)
    (hD₀i : ∀ i, InjOn (D₀ i) (ball 0 (b i)))
    (hD₀d : Pairwise (Disjoint on fun i => D₀ i '' ball 0 (b i)))
    (hD₀n : ∀ i k, Disjoint (D₀ i '' ball 0 (b i)) ((z k).symm '' closedBall 0 r)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (C : NodalCurve m) (h : X → C.carrier) (D : κ → ℂ → C.carrier),
      C.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h →
      (∀ i, ∀ u ∈ ball 0 (b i), IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (D i) u) →
      (∀ i, InjOn (D i) (ball 0 (b i))) → (∀ i, D i 0 = h (D₀ i 0)) →
      (∀ i, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | a i < ‖u‖ ∧ ‖u‖ < b i} ∧
        ∀ u, a i < ‖u‖ → ‖u‖ < b i → ‖g u - u‖ ≤ δ ∧ h (D₀ i u) = D i (g u)) →
      ∃ h', C.unmarked.IsNearlyWithinBy (Sum.elim z Fin.elim0) r ε h' ∧
        (∀ i u, ‖u‖ ≤ a i → h' (D₀ i u) = D i u) ∧
          ∀ x, (∀ i, x ∉ D₀ i '' ball 0 (b i)) → h' x = h x := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  choose w hw hwt using fun i => exists_coordinate_of_disc (c := a i / r) (div_pos (ha i) hr)
    (hD₀ i) (hD₀i i)
  have hwr : ∀ i, ∀ v ∈ closedBall (0 : ℂ) r, ((a i / r : ℝ) * v : ℂ) ∈ closedBall (0 : ℂ) (a i) :=
    fun i v hv => by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos (ha i) hr).le]
      calc a i / r * ‖v‖ ≤ a i / r * r := mul_le_mul_of_nonneg_left hv (div_pos (ha i) hr).le
        _ = a i := div_mul_cancel₀ _ hr.ne'
  have hsub : ∀ i, closedBall (0 : ℂ) (a i) ⊆ ball 0 (b i) := fun i =>
    closedBall_subset_ball (hab i)
  have hwD : ∀ i, (w i).symm '' closedBall 0 r ⊆ D₀ i '' closedBall 0 (a i) := by
    rintro i _ ⟨v, hv, rfl⟩
    exact ⟨_, hwr i v hv, (hw i v).symm⟩
  set z' : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ := Sum.elim z fun j => w (e.symm j)
  have hz' : ∀ σ, closedBall 0 r ⊆ (z' σ).target := by
    rintro (k | j)
    exacts [hz k, fun v hv => (hwt _ v).2 (hsub _ (hwr _ v hv))]
  have hzd' : Pairwise (Disjoint on fun σ => (z' σ).symm '' closedBall 0 r) := by
    rintro (k | i) (l | j) hne
    · exact hzd fun h => hne (congrArg _ h)
    · exact (hD₀n _ k).symm.mono_right ((hwD _).trans (image_mono (hsub _)))
    · exact (hD₀n _ l).mono_left ((hwD _).trans (image_mono (hsub _)))
    · exact (hD₀d fun h => hne (congrArg _ (e.symm.injective h))).mono
        ((hwD _).trans (image_mono (hsub _))) ((hwD _).trans (image_mono (hsub _)))
  obtain ⟨δ, hδ, hδC⟩ := exists_exact_of_rings (z := z') hr hz' hzd'
    (D₀ := fun j => D₀ (e.symm j)) (fun j => ha _) (fun j => hab _) (fun j => hD₀ _)
    (fun j => hD₀i _) (fun i j hij => hD₀d fun h => hij (e.symm.injective h)) (fun j => hD₀n _)
    (fun j => hwD _) hε
  refine ⟨δ, hδ, fun C h D hC hD hDi hD0 hg => ?_⟩
  have h0 : ∀ i, (0 : ℂ) ∈ ball (0 : ℂ) (b i) := fun i => mem_ball_self ((ha i).trans (hab i))
  have hcore : ∀ i, D₀ i 0 ∈ core (Sum.elim z Fin.elim0 : (ι × Bool) ⊕ Fin 0 → _) r := by
    rintro i (k | j)
    exacts [fun h => disjoint_left.1 (hD₀n i k) ⟨0, h0 i, rfl⟩
      (image_mono ball_subset_closedBall h), j.elim0]
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hrest⟩ := id hC
  let C' : NodalCurve n :=
    { carrier := C.carrier
      nodes := C.nodes
      node := C.node
      mark := fun j => h (D₀ (e.symm j) 0)
      injective_branch := C.injective_branch
      injective_mark := fun i j hij => by
        by_contra hne
        exact disjoint_left.1 (hD₀d fun h => hne (e.symm.injective h)) ⟨0, h0 _, rfl⟩
          ⟨0, h0 _, (hinj (hKU (hcore _)) (hKU (hcore _)) hij).symm⟩
      mark_ne_branch := fun j q hq => disjoint_left.1 hfree ⟨_, hcore _, rfl⟩ (.inl ⟨q, hq.symm⟩) }
  have hC' : C'.IsNearlyWithinBy z' r ε h := .of_unmarked hr hz' hzd' hC fun j =>
    ⟨_, ⟨0, mem_ball_self hr, rfl⟩, by
      change h ((w (e.symm j)).symm 0) = h (D₀ (e.symm j) 0)
      rw [hw, mul_zero]⟩
  obtain ⟨h', h1, h2, h3⟩ := hδC C' h (fun j => D (e.symm j)) hC' (fun j => hD _) (fun j => hDi _)
    (fun j => hD0 _) fun j => hg _
  refine ⟨h', h1, fun i => ?_, fun x hx => h3 x fun j => hx _⟩
  simpa using h2 (e i)

end NodalCurve

end StableMappingClass.Moduli
