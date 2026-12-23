import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Carried
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactIsotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowPath

/-!
# Extension of paths of exact Lagrangians

Hamiltonian flows and transport are families of exact diffeomorphisms.  Every path of compact exact
Lagrangian submanifolds of the members of a tame family is the restriction of a family of exact
diffeomorphisms of the first member to the others.

## Main results

* `FurtherTheory.SymplecticKhovanov.isExactFamily_flow`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.exists_isExactFamily`
-/

open Set Function EmbeddedKahler SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {d : ℕ} {L : Set E}

/-- Hamiltonian flows of compact support are families of exact diffeomorphisms. -/
theorem isExactFamily_flow {G : E → W} {Y : Set E} (h : IsRegularFibre G Y) {H : ℝ → E → ℝ}
    (hH : ContDiff ℝ ∞ (uncurry H)) {χ : E → ℝ} {Θ : ℝ → ℝ → E → E} (hΘ : IsCutoffFlow G H χ Θ)
    (hΘH : IsExactHamiltonianIsotopy Y H (Θ 0)) :
    IsExactFamily (Icc 0 1) (fun _ => Y) (fun _ => Y) (Θ 0) fun s => Θ s 0 := by
  obtain ⟨k, hk, hke⟩ := h.exists_primitive_flow hH hΘ hΘH
  refine ⟨hΘ.contDiff.comp (f := fun q : ℝ × E => ((0 : ℝ), q.1, q.2)) (by fun_prop),
    hΘ.contDiff.comp (f := fun q : ℝ × E => (q.1, (0 : ℝ), q.2)) (by fun_prop),
    fun s y => by rw [hΘ.trans, hΘ.self], fun s y => by rw [hΘ.trans, hΘ.self],
    fun s hs => (hΘH.bijOn s hs).mapsTo, fun s hs y hy => ?_, k, hk, fun s hs y hy v hv => by
      rw [← hke s hs y hy v hv]
      ring⟩
  obtain ⟨x, hx, rfl⟩ := (hΘH.bijOn s hs).surjOn hy
  rwa [hΘ.trans, hΘ.self]

/-- Transport without rescaling is a family of exact diffeomorphisms. -/
theorem isExactFamily_evolution {G : B × E → W} {O : Set B} (h : IsTameFamily G O)
    {b : ℝ × ℝ → B} {φ : ℝ → ℝ → ℝ → E → E}
    (hφ : IsEvolution G b (fun _ => 0) (Icc 0 1) (Icc 0 1) φ)
    (hO : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) ∈ O) :
    IsExactFamily (Icc 0 1) (fun r => level G (b (r, 0))) (fun r => level G (b (r, r)))
      (fun r => φ r 0 r) fun r => φ r r 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨k, hk, hke⟩ := hφ.exists_primitive contDiff_const ordConnected_Icc
  refine ⟨hφ.contDiff.comp (f := fun q : ℝ × E => (q.1, (0 : ℝ), q.1, q.2)) (by fun_prop),
    hφ.contDiff.comp (f := fun q : ℝ × E => (q.1, q.1, (0 : ℝ), q.2)) (by fun_prop),
    fun r y => by rw [hφ.comp, hφ.self], fun r y => by rw [hφ.comp, hφ.self],
    fun r hr => hφ.mem r hr 0 h0 r hr, fun r hr => hφ.mem r hr r hr 0 h0, fun r => k r 0 r,
    hk.comp (f := fun q : ℝ × E => (q.1, (0 : ℝ), q.1, q.2)) (by fun_prop),
    fun r hr y hy v hv => ?_⟩
  have h1 := hke r hr 0 h0 r hr y hy v ((h.mem_tangent_iff (hO r hr) hy v).1 hv)
  rw [← h1, zero_mul, Real.exp_zero, one_mul]
  simp only [liouvilleForm, symplecticForm]
  ring

/-- **Paths of exact Lagrangians extend.**  A path of compact exact Lagrangian submanifolds of the
members of a tame family is the restriction of a family of exact diffeomorphisms of the members. -/
theorem IsExactPath.exists_isExactFamily [FiniteDimensional ℝ B] {G : B × E → W} {O : Set B}
    (h : IsTameFamily G O) {b : ℝ → B} (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
    {f : ℝ → E → E} (hf : IsExactPath d (fun r => level G (b r)) L f) :
    ∃ g g', IsExactFamily (Icc 0 1) (fun _ => level G (b 0)) (fun r => level G (b r)) g g' ∧
      (∀ y, g 0 y = y) ∧ ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, g r y = f r y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hb.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => b p.2) (hb.comp contDiff_snd) (σ := fun _ => 0)
    contDiff_const (S := Icc 0 1) (ordConnected_Icc (a := (0 : ℝ)) (b := 1))
    fun _ _ s hs => mem_image_of_mem b hs
  have h1 := hf.evolution (b := fun p => b p.2) (p := id) (q := fun _ => 0) h contDiff_const
    Subset.rfl ordConnected_Icc hφ contDiff_id contDiff_const (fun _ hr => hr) (fun _ _ => h0) hO
  simp only [id, hφ.self, image_id'] at h1
  obtain ⟨H, Φ, hΦ, hΦf⟩ := (h.isRegularFibre (hO 0 h0)).exists_flow_of_isExactPath h1
  obtain ⟨H, χ, Θ, hH, hΘ, hΘH, hΦΘ⟩ := (h.isRegularFibre (hO 0 h0)).exists_isCutoffFlow hΦ
  have h2 := (isExactFamily_flow (h.isRegularFibre (hO 0 h0)) hH hΘ hΘH).trans
    (isExactFamily_evolution h hφ fun _ _ => hO 0 h0)
  refine ⟨_, _, h2, fun y => by rw [hΘ.self, hφ.self], fun r hr y hy => ?_⟩
  have h3 : y ∈ level G (b 0) := hf.zero y hy ▸ hf.mapsTo 0 h0 hy
  rw [← hΦΘ y h3 r hr, hΦf r hr y hy, hφ.comp, hφ.self]

end FurtherTheory.SymplecticKhovanov
