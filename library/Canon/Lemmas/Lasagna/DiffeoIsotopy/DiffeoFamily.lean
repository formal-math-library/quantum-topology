/-
The morphisms of a smooth family of diffeomorphisms.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.DiffeoValue

/-!
# Smooth families of diffeomorphisms

Along a smooth family of diffeomorphisms the morphisms follow the isotopy of the image seen in
space: each is the first followed by the value of the isotopy up to there.

## Main results

* `Lasagna.diffeoValue_family`.
-/

open scoped Manifold ContDiff Topology
open Metric Knot CategoryTheory

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ} {C : Type*} [Category C]
  {Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C} (hΨ : SphereBlind Ψ)
  (hT : ForgetsTurns Ψ)
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {a c : EuclideanSpace ℝ (Fin 3)}
  {M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hM : IsView L a M)
  {g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
    fun x : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g x.1 x.2)
  (hor : ∀ u, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g u))
  {β : ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : ContDiff ℝ ∞ β)
  {T : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hTf : Link.IsLinkFamily T)
  (vT : ∀ u, IsView (L.mapDiffeo (g u)) (β u) (T u))

/-- A link is its own reparametrisation. -/
theorem isReparametrization_mapDiffeo (u : ℝ) :
    (L.mapDiffeo (g u)).IsReparametrization (L.mapDiffeo (g u)) :=
  Link.IsReparametrization.refl _

include hΨ hT hg hβ hTf

/-- A family read from one pole throughout. -/
theorem diffeoValue_family_of_pole (hc : PoleOff L ∅ c)
    (hgood : ∀ u, g u (turnedPole c) ≠ southPole) :
    diffeoValue Ψ (hor 0) (isReparametrization_mapDiffeo 0) hM (vT 0) ≫
        Ψ.segTo hTf 0 1 rfl rfl =
      diffeoValue Ψ (hor 1) (isReparametrization_mapDiffeo 1) hM (vT 1) := by
  let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    poleCoord (g u (turnedPole c) : EuclideanSpace ℝ (Fin 4))
  have hgu : ∀ u, g u (turnedPole c) = turnedPole (δ u) := fun u =>
    (turnedPole_poleCoord ((apply_three_ne_iff _).2 (hgood u))).symm
  have hδ : ContDiff ℝ ∞ δ := contDiff_of_turnedPole_eq hg (contDiff_const (c := c)) hgu
  obtain ⟨N, hN⟩ := exists_view hc
  have hNf : Link.IsLinkFamily fun _ : ℝ => N := fun i => (N.contMDiff i).comp contMDiff_snd
  have hU : Link.IsLinkFamily fun u => L.mapDiffeo (g u) := fun i =>
    hg.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))
  obtain ⟨B, hB, vb⟩ := exists_view_family (P := ℝ) hU hδ
    fun u => (hc.mapDiffeo (hgu u)).1
  obtain ⟨R₀⟩ := nonempty_readingMotion (hor 0) (hgu 0)
  obtain ⟨R₁⟩ := nonempty_readingMotion (hor 1) (hgu 1)
  have sq := ReadingMotion.value_square hT hg (contDiff_const (c := c)) hgu hNf hB (fun _ => hN)
    vb R₀ R₁
  rw [Ψ.segTo_const hNf (fun _ => rfl), Category.id_comp] at sq
  rw [diffeoValue_eq hΨ hT (hor 0) ⟨c, δ 0, R₀, N, B 0, B 0, hN, vb 0, vb 0⟩,
    diffeoValue_eq hΨ hT (hor 1) ⟨c, δ 1, R₁, N, B 1, B 1, hN, vb 1, vb 1⟩]
  simp only [Route.value, Category.assoc, Ψ.map_atRest_self]
  rw [Category.id_comp, Category.id_comp,
    changeView_comp_segTo hΨ hU hδ hβ hB hTf (fun u _ => vb u) (fun u _ => vT u) rfl rfl rfl rfl
      (vb 0) (vb 1) (vT 0) (vT 1),
    reassoc_of% sq]

/-- **Along a family of diffeomorphisms the morphisms follow the isotopy of the image.** -/
theorem diffeoValue_family (b : ℝ) :
    diffeoValue Ψ (hor 0) (isReparametrization_mapDiffeo 0) hM (vT 0) ≫
        Ψ.segTo hTf 0 b rfl rfl =
      diffeoValue Ψ (hor b) (isReparametrization_mapDiffeo b) hM (vT b) := by
  let W : ℝ → Prop := fun u =>
    diffeoValue Ψ (hor 0) (isReparametrization_mapDiffeo 0) hM (vT 0) ≫
        Ψ.segTo hTf 0 u rfl rfl =
      diffeoValue Ψ (hor u) (isReparametrization_mapDiffeo u) hM (vT u)
  have step : ∀ (x y : ℝ) (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → φ 0 = x → φ 1 = y →
      ∀ c, PoleOff L ∅ c → (∀ s, g (φ s) (turnedPole c) ≠ southPole) → W x → W y := by
    intro x y φ hφ hx hy c hc hgood hW
    subst hx hy
    have h := diffeoValue_family_of_pole hΨ hT hM (g := fun s => g (φ s))
      (hg.comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (fun s => hor (φ s))
      (hβ.comp hφ) (hTf.comp hφ) (fun s => vT (φ s)) hc hgood
    rw [Ψ.segTo_comp_path hTf hφ rfl rfl, ← hW, Category.assoc, Ψ.segTo_comp] at h
    exact h
  have near : ∀ u, ∃ ε > 0, ∀ x ∈ ball u ε, ∀ y ∈ ball u ε, W x → W y := by
    intro u
    obtain ⟨c, hc⟩ := exists_poleOff L (Set.finite_singleton ((g u).symm southPole))
    have hu : g u (turnedPole c) ≠ southPole := fun e =>
      hc.2 (by rw [Set.mem_singleton_iff, ← e, (g u).symm_apply_apply])
    have hcont : Continuous fun s => g s (turnedPole c) :=
      hg.continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((isOpen_compl_singleton.preimage hcont).mem_nhds (x := u) hu)
    refine ⟨ε, hε, fun x hx y hy => ?_⟩
    refine step x y (fun s => x + Real.smoothTransition s • (y - x))
      (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const))
      (by simp) (by simp) c ⟨hc.1, Set.notMem_empty _⟩ fun s => hball ?_
    exact (convex_ball u ε).add_smul_sub_mem hx hy
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hopen : IsOpen {u | W u} := isOpen_iff_mem_nhds.2 fun u hu => by
    obtain ⟨ε, hε, h⟩ := near u
    exact Filter.mem_of_superset (ball_mem_nhds u hε) fun y hy => h u (mem_ball_self hε) y hy hu
  have hclosed : IsClosed {u | W u} := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun u hu => by
    obtain ⟨ε, hε, h⟩ := near u
    exact Filter.mem_of_superset (ball_mem_nhds u hε) fun y hy hy' =>
      hu (h y hy u (mem_ball_self hε) hy')
  have h0 : W 0 := by
    simp only [W]
    rw [Ψ.segTo_self, Category.comp_id]
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩) b

end Lasagna

end
