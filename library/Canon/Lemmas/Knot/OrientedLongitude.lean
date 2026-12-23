/-
Conjugating the disc coordinate of a tube on some components, and the existence of
orientation-preserving tubes with null-homologous parallels.
-/
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Manifold.Orientation.Sphere
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Orientation-preserving tubes and the preferred longitude

Each parametrization of a tube in an oriented 3-manifold either preserves or reverses
orientation.  Conjugating the disc coordinate, `(t, w) ↦ T i (t, conj w)`, on the components
where it reverses gives a tube `Knot.Tube.conjOn T c` that preserves orientation, with the same
solid tori and the same parallels.  Together with the twists of
`Canon.Lemmas.Knot.TubeTwist`, this gives in every oriented simply connected Hausdorff
3-manifold, and in particular in the 3-sphere, a tube that preserves orientation and whose
parallels are null-homologous in the complements of the components: the parallel of such a tube
is the preferred longitude, and the tube is the one used for surgery coefficients.

## Main results

* `Knot.Tube.conjOn`: the tube conjugated on the components selected by a family of flags.
* `Knot.Tube.exists_conjOn_preserves`: every tube in an oriented 3-manifold can be made
  orientation-preserving in this way.
* `Knot.Tube.exists_preserves_abelianization_parallel_eq_one`,
  `Knot.Tube.exists_preserves_abelianization_parallel_eq_one_sphere`: existence of
  orientation-preserving tubes with null-homologous parallels.
-/

open scoped Manifold ContDiff EuclideanSpace
open unitInterval Metric Set Module

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The reflection `(t, w) ↦ (t, conj w)` of `ℝ × ℂ` if the flag is set, the identity
otherwise. -/
noncomputable def discConjIf : Bool → ((ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ))
  | true => discConj
  | false => ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)

/-- The reflection `discConjIf` does not change the circle coordinate. -/
theorem discConjIf_fst (c : Bool) (p : ℝ × ℂ) : (discConjIf c p).1 = p.1 := by
  cases c <;> rfl

/-- The reflection `discConjIf` does not change the modulus of the disc coordinate. -/
theorem norm_discConjIf_snd (c : Bool) (p : ℝ × ℂ) : ‖(discConjIf c p).2‖ = ‖p.2‖ := by
  cases c
  · rfl
  · exact Complex.norm_conj p.2

/-- The reflection `discConjIf` is an involution. -/
theorem discConjIf_discConjIf (c : Bool) (p : ℝ × ℂ) : discConjIf c (discConjIf c p) = p := by
  cases c
  · rfl
  · obtain ⟨t, w⟩ := p
    simp [discConjIf]

/-- The reflection `discConjIf` fixes the points with real disc coordinate. -/
theorem discConjIf_ofReal (c : Bool) (t r : ℝ) : discConjIf c (t, (r : ℂ)) = (t, (r : ℂ)) := by
  cases c
  · rfl
  · simp [discConjIf]

/-- The tube `T` with the disc coordinate conjugated on the components selected by `c`: the
`i`-th solid torus is parametrized by `(t, w) ↦ T i (t, conj w)` if `c i` holds and by `T i`
otherwise.  It has the same solid tori, the same core and the same parallels as `T`. -/
noncomputable def conjOn (T : Tube L) (c : Fin n → Bool) : Tube L where
  toFun i p := T i (discConjIf (c i) p)
  contMDiff' i := contMDiff_comp_cle (T.contMDiff i) (discConjIf (c i))
  periodic' i t w := by
    have h : ∀ b : Bool, T i (discConjIf b (t + 2 * Real.pi, w)) = T i (discConjIf b (t, w)) := by
      intro b
      cases b <;> exact T.periodic i t _
    exact h (c i)
  mfderiv_injective' i p :=
    mfderiv_comp_cle_injective (T.contMDiff i) (discConjIf (c i)) p (T.mfderiv_injective i _)
  injective' i j s t w w' h := by
    have key : ∀ (b : Bool) (s : ℝ) (w : ℂ), discConjIf b (s, w) = (s, (discConjIf b (s, w)).2) :=
      fun b s w => Prod.ext (discConjIf_fst b (s, w)) rfl
    change T i (discConjIf (c i) (s, w)) = T j (discConjIf (c j) (t, w')) at h
    rw [key (c i) s w, key (c j) t w'] at h
    obtain ⟨rfl, hw, hk⟩ := T.injective h
    refine ⟨rfl, ?_, hk⟩
    have h2 := congrArg (fun z => (discConjIf (c i) (s, z)).2) hw
    have e : ∀ (b : Bool) (s t : ℝ) (z : ℂ),
        (discConjIf b (s, (discConjIf b (t, z)).2)).2 = z := by
      intro b s t z
      cases b
      · rfl
      · simp [discConjIf]
    simpa only [e] using h2
  core' i t := by
    have h := discConjIf_ofReal (c i) t 0
    rw [Complex.ofReal_zero] at h
    show T i (discConjIf (c i) (t, 0)) = L i t
    rw [h, T.core]

/-- The points of the tube conjugated on some components. -/
theorem conjOn_apply (T : Tube L) (c : Fin n → Bool) (i : Fin n) (p : ℝ × ℂ) :
    T.conjOn c i p = T i (discConjIf (c i) p) :=
  rfl

/-- Conjugating the disc coordinate on some components does not change the parallels of a
tube. -/
theorem conjOn_apply_one (T : Tube L) (c : Fin n → Bool) (i : Fin n) (t : ℝ) :
    T.conjOn c i (t, 1) = T i (t, 1) := by
  have h := discConjIf_ofReal (c i) t 1
  rw [Complex.ofReal_one] at h
  rw [conjOn_apply, h]

/-- The tube conjugated on some components has the same image as the tube on every set of
points `(t, w)` given by a condition on the modulus of `w`. -/
theorem conjOn_image (T : Tube L) (c : Fin n → Bool) (i : Fin n) {S : Set ℂ}
    (hS : ∀ w w' : ℂ, ‖w‖ = ‖w'‖ → w ∈ S → w' ∈ S) :
    T.conjOn c i '' (univ ×ˢ S) = T i '' (univ ×ˢ S) := by
  have hmem : ∀ p : ℝ × ℂ, p ∈ (univ : Set ℝ) ×ˢ S → discConjIf (c i) p ∈ (univ : Set ℝ) ×ˢ S :=
    fun p hp => ⟨mem_univ _, hS _ _ (norm_discConjIf_snd (c i) p).symm hp.2⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨discConjIf (c i) p, hmem p hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨discConjIf (c i) p, hmem p hp, congrArg (T i) (discConjIf_discConjIf (c i) p)⟩

/-- The tube conjugated on some components has the same closed tubular neighbourhood. -/
theorem closedTube_conjOn (T : Tube L) (c : Fin n → Bool) :
    (T.conjOn c).closedTube = T.closedTube :=
  iUnion_congr fun i => T.conjOn_image c i fun w w' h hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rwa [← h]

/-- The reflection of the disc coordinate reverses the standard orientation of `ℝ × ℂ`. -/
theorem map_discConj_stdOrientationRealComplex :
    _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) discConj.toLinearEquiv
      Manifold3.stdOrientationRealComplex = -Manifold3.stdOrientationRealComplex := by
  rw [_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)]
  have h : (discConj.toLinearEquiv : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) =
      LinearMap.prodMap LinearMap.id Complex.conjAe.toLinearEquiv.toLinearMap := rfl
  rw [h, LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe]
  norm_num

/-- If a parametrization of a tube reverses orientation, then its composition with the
reflection of the disc coordinate preserves orientation. -/
theorem preserves_comp_discConj [IsManifold (𝓡 3) ∞ M] (T : Tube L) (i : Fin n)
    {o : Manifold.Orientation (𝓡 3) M}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (-o) (T i)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves o
      (fun p => T i (discConj p)) := by
  intro x
  have hf := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv discConj
    Manifold3.stdOrientationRealComplex x
  rw [map_discConj_stdOrientationRealComplex, ← Manifold.Orientation.neg_ofModel] at hf
  have hg : (-(Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex)).PreservesAt o (T i) (discConj x) :=
    Manifold.Orientation.preservesAt_neg_left_iff.2 (h _)
  exact Manifold.Orientation.PreservesAt.comp hg hf
    (((T.contMDiff_self i).mdifferentiable (by simp)) _) discConj.differentiableAt.mdifferentiableAt

/-- **Every tube can be made orientation-preserving.**  For a tube in an oriented 3-manifold,
conjugating the disc coordinate on the components where the tube reverses orientation gives a
tube each of whose parametrizations carries the standard orientation of `ℝ × ℂ` to the
orientation of the manifold. -/
theorem exists_conjOn_preserves [IsManifold (𝓡 3) ∞ M] (T : Tube L)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ c : Fin n → Bool, ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (T.conjOn c i) := by
  have h : ∀ i, ∃ b : Bool, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (fun p => T i (discConjIf b p)) := by
    intro i
    rcases T.preserves_or_preserves_neg i o Manifold3.stdOrientationRealComplex with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, T.preserves_comp_discConj i h⟩
  choose c hc using h
  exact ⟨c, hc⟩

/-- **Existence of the preferred longitude, with orientation.**  In an oriented, simply connected
Hausdorff 3-manifold, every tube can be changed, without changing its solid tori, into a tube
that preserves orientation and all of whose parallels are null-homologous: every loop `l` in the
complement of the `i`-th component with `l s = T' i (2πs, 1)` has trivial class in the abelianised
fundamental group. -/
theorem exists_preserves_abelianization_parallel_eq_one [T2Space M] [SimplyConnectedSpace M]
    [IsManifold (𝓡 3) ∞ M] (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ T' : Tube L, T'.closedTube = T.closedTube ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves o (T' i)) ∧
      ∀ (i : Fin n) (b : ↥(Set.range (L i))ᶜ) (l : Path b b),
        (∀ s : I, (l s : M) = T' i (2 * Real.pi * s, 1)) →
          Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
  obtain ⟨k, hk⟩ := T.exists_twist_abelianization_parallel_eq_one
  obtain ⟨c, hc⟩ := (T.twist k).exists_conjOn_preserves o
  refine ⟨(T.twist k).conjOn c, by rw [closedTube_conjOn, closedTube_twist], hc,
    fun i b l hl => hk i b l fun s => ?_⟩
  rw [hl, conjOn_apply_one]

/-- **Existence of the preferred longitude in the 3-sphere, with orientation.**  Every link in
the 3-sphere has, inside any given neighbourhood, a tube that preserves orientation and all of
whose parallels are null-homologous: every loop `l` in the complement of the `i`-th component
with `l s = T i (2πs, 1)` has trivial class in the abelianised fundamental group. -/
theorem exists_preserves_abelianization_parallel_eq_one_sphere
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hLU : L.carrier ⊆ U) :
    ∃ T : Tube L, T.closedTube ⊆ U ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves (Manifold.sphereOrientation 3) (T i)) ∧
      ∀ (i : Fin n) (b : ↥(Set.range (L i))ᶜ) (l : Path b b),
        (∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (2 * Real.pi * s, 1)) →
          Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1 := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := exists_closedTube_subset_sphere L hU hLU
  obtain ⟨T', hT', ho, hl⟩ :=
    T.exists_preserves_abelianization_parallel_eq_one (Manifold.sphereOrientation 3)
  exact ⟨T', by rwa [hT'], ho, hl⟩

end Knot.Tube
