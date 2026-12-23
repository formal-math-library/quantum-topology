/-
Disc levels and crossing squares as a stack of layers.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.DiscLevels
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.LayerStack

/-!
# Disc levels as a stack of layers

Discs parametrising consecutive disc levels are disjoint and crossed once by every core, and a
square between two levels whose ends rise is a square of the layer: its ends lie in the discs, as
they are joined to the side within the levels, and are transversal to them.

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels.isLayerSquare`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels.isLayerStack`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  {X : LiftedExterior N n} {k : ℕ} {G : ℂ × ℝ → ℝ} {A : ℤ → Set (ℂ × ℝ)}

namespace IsDiscLevels

variable (hA : X.IsDiscLevels k G A)
include hA

/-- A rising path is not tangent to a disc in a level. -/
theorem notMem_range_fderiv {D : ℂ → ℂ × ℝ} (hD : ContDiff ℝ ∞ D) {m : ℝ}
    (hm : ∀ z ∈ ball (0 : ℂ) 1, G (D z) = m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) {f : ℝ → ℂ × ℝ}
    (hf : Differentiable ℝ f) {t : ℝ} (he : f t = D z) (hpos : 0 < deriv (fun u => G (f u)) t) :
    deriv f t ∉ range (fderiv ℝ D z) := by
  rintro ⟨v, hv⟩
  have hGd : DifferentiableAt ℝ G (D z) := hA.contDiff.differentiable (by simp) _
  have h1 : fderiv ℝ (G ∘ D) z = 0 := by
    have : G ∘ D =ᶠ[𝓝 z] fun _ => m := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact hm y hy
    rw [this.fderiv_eq, fderiv_fun_const]; rfl
  have h2 : deriv (fun u => G (f u)) t = fderiv ℝ G (D z) (deriv f t) := by
    rw [show (fun u => G (f u)) = G ∘ f from rfl, fderiv_comp_deriv t (he ▸ hGd) (hf t), he]
  rw [fderiv_comp z hGd (hD.differentiable (by simp) z)] at h1
  have h3 := DFunLike.congr_fun h1 v
  rw [ContinuousLinearMap.comp_apply, hv, ← h2, zero_apply] at h3
  exact hpos.ne' h3

/-- **A square between two levels is a square of the layer** between their discs. -/
theorem isLayerSquare {m : ℤ} {i : Fin n} {τ₀ τ₁ : ℝ} {D₀ D₁ : ℂ → ℂ × ℝ}
    (h₀ : IsLevelDisc τ₀ D₀) (he₀ : D₀ '' ball 0 1 = A m ∩ {p | ‖p.1‖ < 1})
    (h₁ : IsLevelDisc τ₁ D₁) (he₁ : D₁ '' ball 0 1 = A (m + 1) ∩ {p | ‖p.1‖ < 1})
    {E : ℝ → ℝ → ℂ × ℝ} (hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2)
    (hne : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, deriv (E s) t ≠ 0)
    (hinj : ∀ s ∈ Ioc (0 : ℝ) 1, InjOn (E s) (Icc 0 1))
    (hstart : ∀ s ∈ Icc (0 : ℝ) 1, G (E s 0) = m ∧ 0 < deriv (fun t => G (E s t)) 0)
    (hfinish : ∀ s ∈ Icc (0 : ℝ) 1, G (E s 1) = m + 1 ∧ 0 < deriv (fun t => G (E s t)) 1)
    (hbetween : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, G (E s t) ∈ Ioo (m : ℝ) (m + 1))
    (hnorm : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖(E s t).1‖ < 1)
    (havoid : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ j u, E s t ≠ X.tube j (u, 0))
    (hline : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv f t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, E 1 t = X.tube i (f t, 0))
    (hside : ∀ t ∈ Icc (0 : ℝ) 1, ‖(E 0 t).1‖ = 1 ∧ 0 < (deriv (E 0) t).2) :
    IsLayerSquare (fun i u => X.tube i (u, 0)) D₀ D₁ i E := by
  have hsm : ∀ s, Differentiable ℝ (E s) := fun s =>
    (hE.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hpath : ∀ (a : ℤ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (∀ s ∈ Icc (0 : ℝ) 1, G (E s t) = a) →
      ∀ s ∈ Ioc (0 : ℝ) 1, E s t ∈ A a ∩ {p | ‖p.1‖ < 1} := fun a t ht hGa s hs =>
    ⟨hA.mem_of_path (f := fun u => E u t)
      (hE.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun u hu => ⟨(eq_or_lt_of_le hu.1).elim (fun h => by rw [← h, (hside t ht).1])
        fun h => (hnorm u ⟨h, hu.2⟩ t ht).le, hGa u hu⟩) (hside t ht).1 ⟨hs.1.le, hs.2⟩,
      hnorm s hs t ht⟩
  have hval : ∀ {a : ℤ} {D : ℂ → ℂ × ℝ}, D '' ball 0 1 = A a ∩ {p | ‖p.1‖ < 1} →
      ∀ z ∈ ball (0 : ℂ) 1, G (D z) = (a : ℝ) := fun {a D} he z hz =>
    (hA.subset a (he.subset (mem_image_of_mem D hz)).1).2
  have hend : ∀ {a : ℤ} {τ : ℝ} {D : ℂ → ℂ × ℝ}, IsLevelDisc τ D →
      D '' ball 0 1 = A a ∩ {p | ‖p.1‖ < 1} → ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ Icc (0 : ℝ) 1, G (E s t) = a ∧ 0 < deriv (fun u => G (E s u)) t) →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∃ z ∈ ball (0 : ℂ) 1,
        E s t = D z ∧ deriv (E s) t ∉ range (fderiv ℝ D z) := fun {a τ D} hD he t ht hat s hs => by
    obtain ⟨z, hz, hzE⟩ := he.superset (hpath a t ht (fun u hu => (hat u hu).1) s hs)
    exact ⟨z, hz, hzE.symm, hA.notMem_range_fderiv hD.contDiff (hval he) hz (hsm s) hzE.symm
      (hat s ⟨hs.1.le, hs.2⟩).2⟩
  refine ⟨hE, hne, hinj, hend h₀ he₀ 0 ⟨le_rfl, zero_le_one⟩ hstart,
    hend h₁ he₁ 1 ⟨zero_le_one, le_rfl⟩ (fun s hs => by
      push_cast
      exact hfinish s hs), fun s hs t ht => ⟨hnorm s hs t ⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩,
    fun s hs t ht j ⟨u, hu⟩ => havoid s hs t ht j u hu.symm, hline, hside⟩
  · rintro ⟨z, hz, he⟩
    have h := hval he₀ z hz
    rw [he] at h
    exact (hbetween s ⟨hs.1.le, hs.2⟩ t ht).1.ne' h
  · rintro ⟨z, hz, he⟩
    have h := hval he₁ z hz
    rw [he] at h
    push_cast at h
    exact (hbetween s ⟨hs.1.le, hs.2⟩ t ht).2.ne h

/-- **Consecutive disc levels are a stack** crossed by the cores. -/
theorem isLayerStack {φ ψ : N → ℂ} {w : ℝ} (hG : X.IsLevelMap φ ψ k w G) (hk : 0 < k) (m₀ : ℤ)
    {τ : ℤ → ℝ} (hτ : StrictMono τ) {D : ℤ → ℂ → ℂ × ℝ} (hD : ∀ m, IsLevelDisc (τ m) (D m))
    (he : ∀ m, D m '' ball 0 1 = A m ∩ {p | ‖p.1‖ < 1})
    (hsq : ∀ i m, ∃ E, IsLayerSquare (fun i u => X.tube i (u, 0)) (D m) (D (m + 1)) i E) (M : ℕ) :
    IsLayerStack (fun i u => X.tube i (u, 0)) (fun j => τ (m₀ + j)) (fun j => D (m₀ + j)) M where
  lt j _ := hτ (by push_cast; omega)
  disc j _ := hD _
  disjoint i j hij _ := by
    rw [he, he, Set.disjoint_left]
    rintro p ⟨h1, -⟩ ⟨h2, -⟩
    have h : ((m₀ + i : ℤ) : ℝ) = ((m₀ + j : ℤ) : ℝ) :=
      (hA.subset _ h1).2.symm.trans (hA.subset _ h2).2
    have := Int.cast_injective (α := ℝ) h
    omega
  contDiff i := (X.contDiff_tube i).comp (contDiff_id.prodMk contDiff_const)
  deriv_ne_zero i u := by
    obtain ⟨L, hL⟩ := X.exists_hasStrictFDerivAt_tube i (q := (u, 0)) (by simp)
    have hl : HasDerivAt (fun x : ℝ => (x, (0 : ℂ))) ((1 : ℝ), (0 : ℂ)) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u (0 : ℂ))
    have h : HasDerivAt (fun x => X.tube i (x, (0 : ℂ)))
        ((L : ℝ × ℂ →L[ℝ] ℂ × ℝ) ((1 : ℝ), (0 : ℂ))) u :=
      HasFDerivAt.comp_hasDerivAt (l := X.tube i) u hL.hasFDerivAt hl
    rw [h.deriv]
    exact (L.map_ne_zero_iff).2 (by simp)
  mapsTo i u := (X.norm_tube_lt i (u, 0) (by simp)).trans X.radius_lt_one
  injective := fun ⟨i, u⟩ ⟨j, v⟩ h => by
    obtain ⟨rfl, h'⟩ := X.tube_injective i j (u, 0) (v, 0) (by simp) (by simp) h
    rw [(Prod.mk.inj h').1]
  crossing i j _ := by
    obtain ⟨s, hs, huniq⟩ := hG.existsUnique_tube hk i (v := 0) (by simp) (m₀ + j)
    simp only [he, mem_inter_iff, mem_ofPred_eq, hA.core]
    exact ⟨s, ⟨hs, (X.norm_tube_lt i (s, 0) (by simp)).trans X.radius_lt_one⟩,
      fun u hu => huniq u hu.1⟩
  square j _ i := by
    obtain ⟨E, hE⟩ := hsq i (m₀ + j)
    exact ⟨E, by convert hE using 2; push_cast; ring⟩

end IsDiscLevels

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
