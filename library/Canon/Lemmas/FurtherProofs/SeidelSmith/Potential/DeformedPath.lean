import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Carried
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactIsotopic
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath

/-!
# Deformations of the potential along paths

An exact submanifold for the flat form can be deformed together with the potential, from the flat
one to another one.  If the flat submanifold and the one at the end of the deformation move along
the same path of members of a family, each exact for its potential, then the results are related by
a deformation as well.

## Main results

* `SeidelSmith.areExactIsotopic_of_isExactPath`: exact paths over one path have isotopic ends.
* `SeidelSmith.IsMoserFamily.isPotentialPath_of_isExactPath`
* `SeidelSmith.IsMoserFamily.exists_isPotentialPath`: the deformation at the end.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {E : Type} {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
  (h : IsTameFamily G O) {b : ℝ → B} {d : ℕ} {K K' : Set E} {f f' : ℝ → E → E}
include h

section Flat

variable [FiniteDimensional ℝ B] (hb : ContDiff ℝ ∞ b) (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
include hb hO

/-- Naive transport moves exact submanifolds through such. -/
theorem exists_isExactPath_carried_self
    (hK : IsExactPath d (fun _ => level G (b 0)) K fun _ => id) :
    ∃ f, IsExactPath d (fun r => level G (b r)) K f ∧
      f 1 '' K = carried (fun r => level G (b r)) K := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hb.continuous) (image_subset_iff.2 hO)
    (b := fun p : ℝ × ℝ => b p.2) (hb.comp contDiff_snd) (σ := fun _ => 0) contDiff_const
    (S := univ) ordConnected_Icc fun _ _ s hs => mem_image_of_mem b hs
  have h1 := hK.evolution (b := fun p => b p.2) (p := fun _ => 0) (q := id) h contDiff_const
    (subset_univ _) ordConnected_Icc hφ contDiff_const contDiff_id (fun _ _ => h0)
    (fun _ hr => hr) fun _ _ => hO 0 h0
  simp only [id, hφ.self, image_id'] at h1
  exact ⟨_, h1, (carried_eq_image h hφ (q := 1) trivial rfl Subset.rfl hO (hK.mapsTo 0 h0)).symm⟩

/-- An exact path ends with a submanifold that is isotopic to the one made with naive transport. -/
theorem areExactIsotopic_carried_of_isExactPath
    (hf : IsExactPath d (fun r => level G (b r)) K f) :
    AreExactIsotopic d (level G (b 1)) (carried (fun r => level G (b r)) K) (f 1 '' K) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hb.continuous) (image_subset_iff.2 hO)
    (b := fun p : ℝ × ℝ => b p.2) (hb.comp contDiff_snd) (σ := fun _ => 0) contDiff_const
    (S := univ) ordConnected_Icc fun _ _ s hs => mem_image_of_mem b hs
  have h2 := hf.evolution (b := fun p => b p.2) (p := id) (q := fun _ => 1) h contDiff_const
    (subset_univ _) ordConnected_Icc hφ contDiff_id contDiff_const (fun _ hr => hr)
    (fun _ _ => h1) hO
  have h3 := carried_eq_image h hφ (q := 0) trivial rfl Subset.rfl hO (hf.start.mapsTo 0 h0)
  rw [id, ← h3] at h2
  refine ⟨_, h2, ?_⟩
  rw [h3, image_image]
  exact image_congr fun y _ => by simp only [id, hφ.comp, hφ.self]

/-- **Exact paths over one path have isotopic ends** if they have isotopic beginnings. -/
theorem areExactIsotopic_of_isExactPath (hf : IsExactPath d (fun r => level G (b r)) K f)
    (hf' : IsExactPath d (fun r => level G (b r)) K' f')
    (hK : AreExactIsotopic d (level G (b 0)) K K') :
    AreExactIsotopic d (level G (b 1)) (f 1 '' K) (f' 1 '' K') := by
  obtain ⟨p, hp, rfl⟩ := hK
  have hY := h.isRegularFibre (hO 1 (right_mem_Icc.2 zero_le_one))
  obtain ⟨g, hg, hg'⟩ := exists_isExactPath_carried h (b := fun p : ℝ × ℝ => b p.2)
    (hb.comp contDiff_snd) (fun _ _ => hO) hp
  exact (((areExactIsotopic_carried_of_isExactPath h hb hO hf).symm hY).trans hY
    ⟨g, hg, hg' 1 (right_mem_Icc.2 zero_le_one)⟩).trans hY
      (areExactIsotopic_carried_of_isExactPath h hb hO hf')

end Flat

variable {Φ : ℝ → E → ℝ} {N : ℝ} {L : Set E} (hO : ∀ r ∈ Icc (0 : ℝ) 1, b r ∈ O)
include hO

/-- **Moser's maps deform exact paths** for the flat form to paths of submanifolds that are exact
for the potentials, if they begin with the identity. -/
theorem IsMoserFamily.isPotentialPath_of_isExactPath {g g' : ℝ → E → E}
    (hg : IsMoserFamily G b (Icc 0 1) N Φ g g') (hg0 : ∀ y, g 0 y = y)
    (hf : IsExactPath d (fun r => level G (b r)) K f) :
    IsPotentialPath d (fun r => level G (b r)) Φ K fun r y => g r (f r y) := by
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  obtain ⟨k, hk, hfk⟩ := hf.exact
  have hgd := differentiable_of_uncurry hg.contDiff
  have hfd := differentiable_of_uncurry hf.contDiff
  have hp : ContDiff ℝ ∞ fun q : ℝ × E => (q.1, f q.1 q.2) := contDiff_fst.prodMk hf.contDiff
  have hD : ∀ r y v, fderiv ℝ (fun y => g r (f r y)) y v =
      fderiv ℝ (g r) (f r y) (fderiv ℝ (f r) y v) := fun r y v => by
    rw [fderiv_fun_comp y (hgd r _) (hfd r y)]
    rfl
  refine ⟨hf.isCompact, hf.isSubmanifold, hg.contDiff.comp hp,
    fun y hy => by rw [hg0, hf.zero y hy], fun r hr => (hg.mapsTo r hr).comp (hf.mapsTo r hr),
    fun r hr => (LeftInverse.injective (hg.left_inverse r)).comp_injOn (hf.injOn r hr),
    fun r hr y hy v hv h0 => hf.injective_fderiv r hr y hy v hv ?_,
    fun r y => N * k r y + κ r (f r y), (contDiff_const.mul hk).add (hκ.comp hp),
    fun r hr y hy v hv => ?_⟩
  · rw [← fderiv_fderiv_of_leftInverse (differentiable_of_uncurry hg.contDiff_inverse r) (hgd r)
      (hg.left_inverse r) (f r y) (fderiv ℝ (f r) y v), ← hD, h0, map_zero]
  · have hx := hf.mapsTo r hr hy
    have h1 : HasFDerivAt (fun y => N * k r y + κ r (f r y)) _ y :=
      ((differentiable_of_uncurry hk r y).hasFDerivAt.const_mul N).add
        ((differentiable_of_uncurry hκ r (f r y)).hasFDerivAt.comp y (hfd r y).hasFDerivAt)
    rw [hD, hθ r hr _ hx _ ((h.mem_tangent_iff (hO r hr) hx _).1
      (fderiv_mem_tangent (hfd r y) (hf.mapsTo r hr) hv)), hfk r hr y hy v hv, h1.fderiv]
    rfl

/-- **Deformations follow paths.**  An exact submanifold for the flat form is deformed together with
the potential.  It moves along a path of members of the family, and the result of the deformation
moves along the same path.  Then there is a deformation of the one at the end to the other. -/
theorem IsMoserFamily.exists_isPotentialPath [FiniteDimensional ℝ B] (hb : ContDiff ℝ ∞ b)
    {g g' : ℝ × ℝ → E → E} (hg : IsMoserFamily G (fun q : ℝ × ℝ => b q.2) (univ ×ˢ Icc 0 1) N
      (fun q => Φ q.1) g g') (hg0 : ∀ r y, g (0, r) y = y) (hN : N ≠ 0)
    (hf : IsExactPath d (fun r => level G (b r)) K f)
    (hf' : IsPotentialPath d (fun r => level G (b r)) (fun _ => Φ 1) L f')
    (hKL : ∃ j, IsPotentialPath d (fun _ => level G (b 0)) Φ K j ∧ j 1 '' K = L) :
    ∃ j, IsPotentialPath d (fun _ => level G (b 1)) Φ (f 1 '' K) j ∧
      j 1 '' (f 1 '' K) = f' 1 '' L := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨j, hj, rfl⟩ := hKL
  have hg0' : ∀ r y, g' (0, r) y = y := fun r y =>
    (congrArg (g' (0, r)) (hg0 r y).symm).trans (hg.left_inverse (0, r) y)
  -- the flat copy of the end of the deformation
  have e1 := (hg.comp (ι := fun r : ℝ => (r, (0 : ℝ))) (contDiff_prodMk_left 0)
    fun r _ => ⟨trivial, h0⟩).isExactPath h (fun _ _ => hO 0 h0) hN hj
  have e2 := (hg.comp (ι := fun r : ℝ => ((1 : ℝ), r)) (contDiff_prodMk_right 1)
    fun r hr => ⟨trivial, hr⟩).isExactPath h hO hN hf'
  simp only [comp_apply, hg0, hg0', image_id'] at e1
  obtain ⟨e, he, he'⟩ := areExactIsotopic_of_isExactPath h hb hO hf e2 ⟨_, e1, by
    simp only [comp_apply, image_image]⟩
  refine ⟨_, (hg.comp (ι := fun r : ℝ => (r, (1 : ℝ))) (contDiff_prodMk_left 1)
    fun r _ => ⟨trivial, h1⟩).isPotentialPath_of_isExactPath h (fun _ _ => hO 1 h1) (hg0 1) he, ?_⟩
  simp only [comp_apply]
  rw [← image_image (g (1, 1)), he']
  simp only [comp_apply, image_image, hg.right_inverse]

end SeidelSmith
