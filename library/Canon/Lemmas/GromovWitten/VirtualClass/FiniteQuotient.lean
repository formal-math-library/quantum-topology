/-
Finite quotients of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CocycleChart
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.RegularWreathProduct

/-!
# Finite quotients of complex vector bundles over orbifolds

Let a finite group act on a complex vector bundle over an orbifold, linearly on the fibres.  The
quotient is again such a bundle.  Its charts consist of the tuples of points of a chart over all the
translates of a point, together with the coordinates of the translated vectors.

## Main results

* `IsOrbibundleChart.exists_quotient`.
-/

universe u v

open Set Filter Topology

noncomputable section

namespace IsOrbibundleChart

/-- An invertible map followed by its inverse. -/
theorem inv_apply_apply {r : ℕ} (A : ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ) (y : Fin r → ℂ) :
    A⁻¹.val (A.val y) = y :=
  DFunLike.congr_fun A.inv_mul y

section Fibre

variable {V U G : Type*} {r : ℕ} [Group G] [Finite G] [MulAction G U]
  {σ : G →* ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ} {ψ : U × (Fin r → ℂ) → V}
  (hσ : ∀ u v y z, ψ (u, y) = ψ (v, z) ↔ ∃ g : G, g • u = v ∧ (σ g).val y = z)

include hσ

/-- Linear maps into the fibres of a chart that have the same values differ by one element of the
group. -/
theorem exists_smul_eq {u v : U} {A A' : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)}
    (h : ∀ y, ψ (u, A y) = ψ (v, A' y)) : ∃ g : G, g • u = v ∧ (σ g).val * A = A' := by
  let K (g : {g : G // g • u = v}) : Submodule ℂ (Fin r → ℂ) :=
    LinearMap.eqLocus ((σ g).val * A).toLinearMap A'.toLinearMap
  obtain ⟨g, hg⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := K) (eq_univ_of_forall fun y =>
    let ⟨g, hg, hy⟩ := (hσ _ _ _ _).1 (h y)
    mem_iUnion.2 ⟨⟨g, hg⟩, hy⟩)
  exact ⟨g, g.2, ContinuousLinearMap.ext fun y => (hg ▸ Submodule.mem_top : y ∈ K g)⟩

/-- Linear maps into the fibres of a chart whose values converge do so themselves, up to one element
of the group. -/
theorem exists_tendsto_smul [TopologicalSpace V] [TopologicalSpace U] (hψ : IsOpenMap ψ)
    {I : Type*} {F : Ultrafilter I} {u : I → U} {A : I → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)} {u₀ : U}
    {A₀ : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)}
    (h : ∀ y, Tendsto (fun i => ψ (u i, A i y)) F (𝓝 (ψ (u₀, A₀ y)))) :
    ∃ g : G, Tendsto (fun i => g • u i) F (𝓝 u₀) ∧
      ∀ y, Tendsto (fun i => (σ g).val (A i y)) F (𝓝 (A₀ y)) := by
  have h' (y : Fin r → ℂ) :
      ∃ g : G, Tendsto (fun i => (g • u i, (σ g).val (A i y))) F (𝓝 (u₀, A₀ y)) := by
    by_contra! hg
    simp only [tendsto_def, not_forall, exists_prop] at hg
    choose N hN hNF using hg
    have h₁ := h y (hψ.image_mem_nhds (iInter_mem.2 hN))
    obtain ⟨g, hg⟩ := Ultrafilter.eventually_exists_iff.1
      (mem_of_superset h₁ fun i ⟨q, hq, hi⟩ => by
        obtain ⟨g, hg⟩ := (hσ _ _ _ _).1 hi.symm
        exact ⟨g, show (g • u i, (σ g).val (A i y)) ∈ N g by
          rw [hg.1, hg.2]
          exact mem_iInter.1 hq g⟩)
    exact hNF g hg
  let K (g : {g : G // Tendsto (fun i => g • u i) F (𝓝 u₀)}) : Submodule ℂ (Fin r → ℂ) :=
    { carrier := {y | Tendsto (fun i => (σ g).val (A i y)) F (𝓝 (A₀ y))}
      zero_mem' := by simp
      add_mem' := fun {y z} hy hz => by simpa using hy.add hz
      smul_mem' := fun a y hy => by simpa using hy.const_smul a }
  obtain ⟨g, hg⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := K) (eq_univ_of_forall fun y =>
    let ⟨g, hg⟩ := h' y
    mem_iUnion.2 ⟨⟨g, (continuous_fst.tendsto _).comp hg⟩, (continuous_snd.tendsto _).comp hg⟩)
  exact ⟨g, g.2, fun y => (hg ▸ Submodule.mem_top : y ∈ K g)⟩

end Fibre

/-- Linear maps that converge at every vector converge. -/
theorem tendsto_of_forall_apply {r : ℕ} {I : Type*} {F : Filter I}
    {A : I → (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)} {A₀ : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ)}
    (h : ∀ y, Tendsto (fun i => A i y) F (𝓝 (A₀ y))) : Tendsto A F (𝓝 A₀) := by
  let L := ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := Fin r → ℂ) (Fin r)
  refine (L.toHomeomorph.isInducing.tendsto_nhds_iff).2 (tendsto_pi_nhds.2 fun i => ?_)
  exact h (Pi.single i 1)

section Tuples

variable {W B U G H : Type*} {r : ℕ} [Group G] [MulAction G U] [Group H] [MulAction H W]
  [MulAction H B] {φ : U → B} {ψ : U × (Fin r → ℂ) → W} {N : Set B}
  {σ : G →* ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ}

variable (H φ ψ N) in
/-- Points of the charts at the translates of a point, with the coordinates. -/
def tuples : Set ((H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)) :=
  {q | φ (q.1 1) ∈ N ∧ q.2 1 = 1 ∧ ∀ h y, ψ (q.1 h, (q.2 h).val y) = h⁻¹ • ψ (q.1 1, y)}

variable (hσ : ∀ u v y z, ψ (u, y) = ψ (v, z) ↔ ∃ g : G, g • u = v ∧ (σ g).val y = z)

/-- The group moves the tuples. -/
def moveTuple (σ : G →* ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ) (γ : G ≀ᵣ H)
    (q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)) :
    (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ) :=
  (fun x => γ.left x • q.1 (γ.right⁻¹ * x),
    fun x => σ (γ.left x) * q.2 (γ.right⁻¹ * x) * (σ (γ.left 1) * q.2 γ.right⁻¹)⁻¹)

/-- Products move tuples by one factor after the other. -/
theorem moveTuple_mul (γ δ : G ≀ᵣ H) (q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)) :
    moveTuple σ (γ * δ) q = moveTuple σ γ (moveTuple σ δ q) := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · simp [moveTuple, mul_smul, mul_assoc]
  · simp [moveTuple, mul_assoc]

/-- The unit element leaves tuples where they are. -/
theorem moveTuple_one {q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)} (hq : q.2 1 = 1) :
    moveTuple σ (1 : G ≀ᵣ H) q = q :=
  Prod.ext (funext fun x => by simp [moveTuple]) (funext fun x => by simp [moveTuple, hq])

include hσ in
omit [Group H] [MulAction H W] [MulAction H B] in
/-- The vectors over a point moved by the group of the chart. -/
theorem smul_chart (g : G) (u : U) (y : Fin r → ℂ) : ψ (g • u, y) = ψ (u, (σ g)⁻¹.val y) :=
  ((hσ _ _ _ _).2 ⟨g, rfl, DFunLike.congr_fun (σ g).mul_inv y⟩).symm

omit [MulAction H B] in
/-- The vectors over a point of a tuple are translates of those over the first point. -/
theorem apply_tuple {q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)}
    (hq : q ∈ tuples H φ ψ N) (h : H) (y : Fin r → ℂ) :
    ψ (q.1 h⁻¹, y) = h • ψ (q.1 1, (q.2 h⁻¹)⁻¹.val y) := by
  have h₁ := hq.2.2 h⁻¹ ((q.2 h⁻¹)⁻¹.val y)
  rw [inv_inv] at h₁
  rw [← h₁]
  exact congrArg (fun y => ψ (_, y)) (DFunLike.congr_fun (q.2 h⁻¹).mul_inv y).symm

include hσ in
/-- The group moves tuples to tuples. -/
theorem moveTuple_mem {p : W → B} (hp : ∀ u y, p (ψ (u, y)) = φ u)
    (hpH : ∀ (h : H) x, p (h • x) = h • p x) (hN : ∀ h : H, ∀ x ∈ N, h • x ∈ N) (γ : G ≀ᵣ H)
    {q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)} (hq : q ∈ tuples H φ ψ N) :
    moveTuple σ γ q ∈ tuples H φ ψ N := by
  refine ⟨?_, by simp [moveTuple], fun x y => ?_⟩
  · change φ (γ.left 1 • q.1 (γ.right⁻¹ * 1)) ∈ N
    rw [← hp _ 0, mul_one, smul_chart hσ, apply_tuple hq, hpH, hp]
    exact hN _ _ hq.1
  · change ψ (γ.left x • q.1 (γ.right⁻¹ * x), (σ (γ.left x) * q.2 (γ.right⁻¹ * x) *
      (σ (γ.left 1) * q.2 γ.right⁻¹)⁻¹).val y) = x⁻¹ • ψ (γ.left 1 • q.1 (γ.right⁻¹ * 1), y)
    have h₁ : (σ (γ.left x))⁻¹.val ((σ (γ.left x) * q.2 (γ.right⁻¹ * x) *
        (σ (γ.left 1) * q.2 γ.right⁻¹)⁻¹).val y) =
        (q.2 (γ.right⁻¹ * x)).val ((q.2 γ.right⁻¹)⁻¹.val ((σ (γ.left 1))⁻¹.val y)) := by
      have h : (σ (γ.left x))⁻¹ * (σ (γ.left x) * q.2 (γ.right⁻¹ * x) *
          (σ (γ.left 1) * q.2 γ.right⁻¹)⁻¹) =
          q.2 (γ.right⁻¹ * x) * ((q.2 γ.right⁻¹)⁻¹ * (σ (γ.left 1))⁻¹) := by group
      exact DFunLike.congr_fun (congrArg Units.val h) y
    rw [smul_chart hσ, smul_chart hσ, h₁, mul_one, apply_tuple hq, smul_smul, hq.2.2, mul_inv_rev,
      inv_inv]

/-- The change of coordinates when the group moves the tuples. -/
def tupleCocycle (σ : G →* ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ) (γ : G ≀ᵣ H)
    (q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)) : (Fin r → ℂ) →L[ℂ] (Fin r → ℂ) :=
  (σ (γ.left 1) * q.2 γ.right⁻¹).val

/-- The change of coordinates is a cocycle. -/
theorem tupleCocycle_mul (γ δ : G ≀ᵣ H)
    (q : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)) :
    tupleCocycle σ (γ * δ) q = tupleCocycle σ γ (moveTuple σ δ q) * tupleCocycle σ δ q := by
  rw [tupleCocycle, tupleCocycle, tupleCocycle, ← Units.val_mul]
  congr 1
  simp [moveTuple, mul_assoc]

include hσ in
omit [MulAction H B] in
/-- Vectors over two tuples have the same image exactly when the group moves one to the other. -/
theorem exists_smul_eq_iff [Finite G] {q q' : (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ)}
    (hq : q ∈ tuples H φ ψ N) (hq' : q' ∈ tuples H φ ψ N) (y z : Fin r → ℂ) :
    (∃ h : H, h • ψ (q.1 1, y) = ψ (q'.1 1, z)) ↔
      ∃ γ : G ≀ᵣ H, moveTuple σ γ q = q' ∧ tupleCocycle σ γ q y = z := by
  constructor
  · rintro ⟨h, hh⟩
    have h₁ := hq.2.2 h⁻¹ y
    rw [inv_inv, hh] at h₁
    obtain ⟨g, hg, hgz⟩ := (hσ _ _ _ _).1 h₁
    have h₂ (x : H) : ∃ g' : G, g' • q.1 (h⁻¹ * x) = q'.1 x ∧
        σ g' * q.2 (h⁻¹ * x) * (σ g * q.2 h⁻¹)⁻¹ = q'.2 x := by
      obtain ⟨g', h₁, h₂⟩ := exists_smul_eq hσ (u := q.1 (h⁻¹ * x)) (v := q'.1 x)
        (A := (q.2 (h⁻¹ * x) * (σ g * q.2 h⁻¹)⁻¹).val) (A' := (q'.2 x).val) fun w => by
          have h₃ := apply_tuple hq h ((σ g)⁻¹.val w)
          rw [← smul_chart hσ, hg] at h₃
          have h₄ := hq.2.2 (h⁻¹ * x) ((q.2 h⁻¹)⁻¹.val ((σ g)⁻¹.val w))
          rw [mul_inv_rev, inv_inv] at h₄
          rw [hq'.2.2, h₃, smul_smul, ← h₄, mul_inv_rev]
          rfl
      exact ⟨g', h₁, Units.ext (by simpa [mul_assoc] using h₂)⟩
    choose g' hg' hgA using h₂
    have h₃ : σ (g' 1) = σ g := by
      have := hgA 1
      rw [mul_one, hq'.2.1] at this
      exact mul_right_cancel (mul_inv_eq_one.1 this)
    refine ⟨⟨g', h⟩, Prod.ext (funext hg') (funext fun x => ?_), ?_⟩
    · rw [← hgA, ← h₃]
      rfl
    · rw [← hgz, ← h₃]
      rfl
  · rintro ⟨γ, rfl, rfl⟩
    refine ⟨γ.right, ?_⟩
    change _ = ψ (γ.left 1 • q.1 (γ.right⁻¹ * 1), _)
    rw [smul_chart hσ, mul_one, apply_tuple hq, tupleCocycle, Units.val_mul, mul_apply_eq_comp,
      inv_apply_apply, inv_apply_apply]

/-- The translates of a fibre have charts. -/
theorem exists_translate (hNφ : N ⊆ range φ) (hNH : ∀ h : H, ∀ x ∈ N, h • x ∈ N)
    (hL : ∀ (h : H) u v, h • φ u = φ v →
      ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, h • ψ (u, y) = ψ (v, A y)) (h : H) (u : U)
    (hu : φ u ∈ N) : ∃ v, ∃ A : ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ,
      ∀ y, ψ (v, A.val y) = h⁻¹ • ψ (u, y) := by
  obtain ⟨v, hv⟩ := hNφ (hNH h⁻¹ _ hu)
  obtain ⟨A, hA⟩ := hL h⁻¹ u v hv.symm
  exact ⟨v, A.toContinuousLinearEquiv.toUnit, fun y => (hA y).symm⟩

/-- Every point of the chart begins a tuple. -/
theorem exists_tuple (hNφ : N ⊆ range φ) (hNH : ∀ h : H, ∀ x ∈ N, h • x ∈ N)
    (hL : ∀ (h : H) u v, h • φ u = φ v →
      ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, h • ψ (u, y) = ψ (v, A y)) (u : U)
    (hu : φ u ∈ N) : ∃ q ∈ tuples H φ ψ N, q.1 1 = u := by
  have h (h : H) : ∃ s : U × ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ, (h = 1 → s = (u, 1)) ∧
      ∀ y, ψ (s.1, s.2.val y) = h⁻¹ • ψ (u, y) := by
    by_cases h₁ : h = 1
    · exact ⟨(u, 1), fun _ => rfl, fun y => by simp [h₁]⟩
    · obtain ⟨v, A, hA⟩ := exists_translate hNφ hNH hL h u hu
      exact ⟨(v, A), fun h => (h₁ h).elim, hA⟩
  choose s hs hsψ using h
  exact ⟨(fun h => (s h).1, fun h => (s h).2), ⟨by simpa [hs 1 rfl] using hu, by simp [hs 1 rfl],
    fun h y => by simp [hs 1 rfl, hsψ]⟩, by simp [hs 1 rfl]⟩

include hσ in
/-- The first point of a tuple varies freely. -/
theorem isOpenMap_tuple [Finite G] [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace U]
    [ContinuousConstSMul H W] (hφ : Continuous φ) (hψ : Continuous ψ) (hψ' : IsOpenMap ψ)
    (hN : IsOpen N) (hNφ : N ⊆ range φ) (hNH : ∀ h : H, ∀ x ∈ N, h • x ∈ N)
    (hL : ∀ (h : H) u v, h • φ u = φ v →
      ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, h • ψ (u, y) = ψ (v, A y)) :
    IsOpenMap fun q : tuples H φ ψ N => q.1.1 1 := by
  refine isOpenMap_iff_nhds_le.2 fun q => le_iff_ultrafilter.2 fun F hF => ?_
  have hFN : ∀ᶠ u in F, φ u ∈ N := hF (hφ.continuousAt (hN.mem_nhds q.2.1))
  have h (h : H) : ∃ s : U → U × ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ,
      Tendsto s F (𝓝 (q.1.1 h, q.1.2 h)) ∧ (h = 1 → ∀ u, s u = (u, 1)) ∧
        ∀ u, φ u ∈ N → ∀ y, ψ ((s u).1, (s u).2.val y) = h⁻¹ • ψ (u, y) := by
    by_cases h₁ : h = 1
    · subst h₁
      refine ⟨fun u => (u, 1), ?_, fun _ _ => rfl, fun u _ y => by simp⟩
      rw [q.2.2.1]
      exact Tendsto.prodMk_nhds hF tendsto_const_nhds
    · choose! v A hA using exists_translate hNφ hNH hL h
      obtain ⟨g, hg, hgA⟩ := exists_tendsto_smul hσ hψ' (F := F) (u := v) (A := fun u => (A u).val)
        (u₀ := q.1.1 h) (A₀ := (q.1.2 h).val) fun y => by
          rw [q.2.2.2]
          have h₂ := (continuous_const_smul h⁻¹).comp (hψ.comp (.prodMk_left y))
          exact (h₂.continuousAt.mono_left hF).congr' (hFN.mono fun u hu => (hA u hu y).symm)
      refine ⟨fun u => (g • v u, σ g * A u), hg.prodMk_nhds
        (Units.isOpenEmbedding_val.isInducing.tendsto_nhds_iff.2 (tendsto_of_forall_apply hgA)),
        fun h => (h₁ h).elim, fun u hu y => ?_⟩
      rw [smul_chart hσ, Units.val_mul, mul_apply_eq_comp, inv_apply_apply, hA u hu]
  choose s hs hs₁ hsψ using h
  have hmem (u : U) (hu : φ u ∈ N) :
      (fun h => (s h u).1, fun h => (s h u).2) ∈ tuples H φ ψ N := by
    refine ⟨?_, ?_, fun h y => ?_⟩
    · simpa [hs₁ 1 rfl] using hu
    · simp [hs₁ 1 rfl]
    · simp [hs₁ 1 rfl, hsψ h u hu]
  intro O hO
  rw [Filter.mem_map, nhds_subtype_eq_comap, mem_comap] at hO
  obtain ⟨O', hO', hOO⟩ := hO
  have ht : Tendsto (fun u => ((fun h => (s h u).1, fun h => (s h u).2) :
      (H → U) × (H → ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ))) F (𝓝 q) :=
    (tendsto_pi_nhds.2 fun h => (continuous_fst.tendsto _).comp (hs h)).prodMk_nhds
      (tendsto_pi_nhds.2 fun h => (continuous_snd.tendsto _).comp (hs h))
  filter_upwards [hFN, ht hO'] with u hu hu'
  have := @hOO ⟨_, hmem u hu⟩ hu'
  simpa [hs₁ 1 rfl] using this

end Tuples

variable {W B : Type u} {V A : Type v} [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace V] [TopologicalSpace A] [MulAction ℂ W] [MulAction ℂ V] {p : C(W, B)}
  {q : C(V, A)} {S : Type} [Group S] [Finite S] [MulAction S W] [MulAction S B]
  [ContinuousConstSMul S W] [ContinuousConstSMul S B] {k : C(W, V)} {l : C(B, A)} {r : ℕ} {U : Type}
  [TopologicalSpace U] [T2Space U] {φ : C(U, B)} {ψ : C(U × (Fin r → ℂ), W)}

/-- **A finite quotient of a complex vector bundle** over an orbifold has a chart at the image of
every point of a chart.  Here the group `S` acts on the bundle `p : W → B`, linearly on the fibres,
and the maps `k` and `l` to the bundle `q : V → A` have its orbits as fibres. -/
theorem exists_quotient [T2Space B] (hpS : ∀ (s : S) x, p (s • x) = s • p x)
    (hk : IsOpenMap k) (hl : IsOpenMap l) (hkl : ∀ x, q (k x) = l (p x))
    (hks : ∀ (a : ℂ) x, k (a • x) = a • k x) (hk' : ∀ x y, k x = k y ↔ ∃ s : S, s • x = y)
    (hl' : ∀ x y, l x = l y ↔ ∃ s : S, s • x = y) (hr : q ⁻¹' range l ⊆ range k)
    (h : IsOrbibundleChart p φ ψ) (hL : ∀ (s : S) u v, s • φ u = φ v →
      ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, s • ψ (u, y) = ψ (v, L y)) (u₀ : U) :
    ∃ (U' : Type) (_ : TopologicalSpace U') (φ' : C(U', A)) (ψ' : C(U' × (Fin r → ℂ), V)),
      T2Space U' ∧ l (φ u₀) ∈ range φ' ∧ IsOrbibundleChart q φ' ψ' ∧
        ∀ u', ∃ u, ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, ψ' (u', y) = k (ψ (u, L y)) := by
  obtain ⟨hφ, hψ, hrψ, hp, hs, G, _, _, _, _, ρ, hU, hV⟩ := h
  obtain ⟨N, hNφ, hN, hN₀, hNS, hmove⟩ := exists_invariant_nhds (Γ := S)
    (hφ.range_mem_nhds u₀)
  let H := MulAction.stabilizer S (φ u₀)
  let σ : G →* ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ))ˣ :=
    ((Module.End.toContinuousLinearMap (𝕜 := ℂ) (Fin r → ℂ)).toMonoidHom.comp ρ).toHomUnits
  have hσ (u v : U) (y z : Fin r → ℂ) :
      ψ (u, y) = ψ (v, z) ↔ ∃ g : G, g • u = v ∧ (σ g).val y = z := hV u v y z
  have hNH (h : H) : ∀ x ∈ N, h • x ∈ N := hNS h h.2
  have hLH (h : H) (u v : U) (huv : h • φ u = φ v) :
      ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, h • ψ (u, y) = ψ (v, L y) := hL h u v huv
  let T := tuples H φ ψ N
  let _ : MulAction (G ≀ᵣ H) T :=
    { smul γ t := ⟨moveTuple σ γ t, moveTuple_mem (H := H) hσ hp (fun h x => hpS h x) hNH γ t.2⟩
      one_smul t := Subtype.ext (moveTuple_one t.2.2.1)
      mul_smul γ δ t := Subtype.ext (moveTuple_mul (σ := σ) γ δ t.1) }
  have : ContinuousConstSMul (G ≀ᵣ H) T := by
    refine ⟨fun γ => Continuous.subtype_mk ?_ _⟩
    unfold moveTuple
    fun_prop
  have : ContinuousConstSMul H W := ⟨fun h => continuous_const_smul (h : S)⟩
  have hopen : IsOpenMap fun t : T => t.1.1 1 := isOpenMap_tuple hσ φ.continuous ψ.continuous hψ hN
    hNφ hNH hLH
  have hcont : Continuous fun t : T => t.1.1 1 := by fun_prop
  obtain ⟨t₀, ht₀, htu⟩ := exists_tuple hNφ hNH hLH u₀ hN₀
  have hST (t t' : T) (s : S) (hs : s • φ (t.1.1 1) = φ (t'.1.1 1)) : s ∈ H :=
    hmove s _ t.2.1 (hs ▸ t'.2.1)
  have h₁ (t t' : T) (y z : Fin r → ℂ) : k (ψ (t.1.1 1, y)) = k (ψ (t'.1.1 1, z)) ↔
      ∃ γ : G ≀ᵣ H, γ • t = t' ∧ tupleCocycle σ γ t.1 y = z := by
    refine (hk' _ _).trans (Iff.trans ?_ ((exists_smul_eq_iff hσ t.2 t'.2 y z).trans
      (exists_congr fun γ => and_congr_left' ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)))
    exact ⟨fun ⟨s, hs⟩ => ⟨⟨s, hST t t' s (by rw [← hp _ y, ← hpS, hs, hp])⟩, hs⟩,
      fun ⟨s, hs⟩ => ⟨s, hs⟩⟩
  have h₂ (t t' : T) : l (φ (t.1.1 1)) = l (φ (t'.1.1 1)) ↔ ∃ γ : G ≀ᵣ H, γ • t = t' := by
    refine ⟨fun h => ?_, fun ⟨γ, hγ⟩ => ?_⟩
    · obtain ⟨s, hs⟩ := (hl' _ _).1 h
      obtain ⟨L, hL⟩ := hL s _ _ hs
      exact ((h₁ t t' 0 _).1 ((hk' _ _).2 ⟨s, hL 0⟩)).imp fun γ => And.left
    · rw [← hp _ 0, ← hkl, (h₁ t t' 0 _).2 ⟨γ, hγ, rfl⟩, hkl, hp]
  have h₃ : range (fun t : T × (Fin r → ℂ) => k (ψ (t.1.1.1 1, t.2))) =
      q ⁻¹' range fun t : T => l (φ (t.1.1 1)) := by
    refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t.1, ((hkl _).trans
      (congrArg l (hp _ _))).symm⟩) ?_
    rintro x ⟨t, ht⟩
    obtain ⟨w, rfl⟩ := hr ⟨_, ht⟩
    obtain ⟨s, hs⟩ := (hl' _ _).1 ((hkl w).symm.trans ht.symm)
    obtain ⟨⟨u, y⟩, hu⟩ := hrψ.symm.subset ⟨t.1.1 1, (hs.symm.trans (hpS s w).symm)⟩
    obtain ⟨g, hg⟩ := (hU u (t.1.1 1)).1 (by rw [← hp u y, hu, hpS, hs])
    refine ⟨(t, (σ g).val y), ?_⟩
    exact (congrArg k ((hσ _ _ _ _).2 ⟨g, hg, rfl⟩)).symm.trans
      ((congrArg k hu).trans ((hk' _ _).2 ⟨s, rfl⟩).symm)
  have h₄ (γ : G ≀ᵣ H) : Continuous fun t : T => tupleCocycle σ γ t.1 := by
    unfold tupleCocycle
    fun_prop
  obtain ⟨N', ψ', hN', hc, hψ'⟩ := exists_of_cocycle (p := q) (φ := (l.comp φ).comp ⟨_, hcont⟩)
    (ψ := (k.comp ψ).comp ⟨fun t => (t.1.1.1 1, t.2), by fun_prop⟩) ((hl.comp hφ).comp hopen)
    ((hk.comp hψ).comp (hopen.prodMap .id)) h₃ (fun t y => (hkl _).trans (congrArg l (hp _ _)))
    (fun a t y => (congrArg k (hs a _ _)).trans (hks a _)) h₄
    (fun t => by simp [tupleCocycle, t.2.2.1]) (fun γ δ t => tupleCocycle_mul γ δ t.1) h₂ h₁
    ⟨t₀, ht₀⟩
  exact ⟨N', inferInstance, _, ψ', inferInstance, ⟨⟨_, hN'⟩, congrArg (l ∘ φ) htu⟩, hc, fun u' =>
    let ⟨L, hL⟩ := hψ' u'
    ⟨u'.1.1.1 1, L, hL⟩⟩

end IsOrbibundleChart
