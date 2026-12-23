/-
Conjugate families over the triangle in the coordinates of a reflection of the disc.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.FamilyPullback
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily
import Canon.Lemmas.HeegaardFloer.Conjugation.FamilyTransfer
import Canon.Lemmas.HeegaardFloer.Conjugation.Triangle

/-!
# Reflected families over the triangle

The reflection `z ↦ z̄` of the disc fixes the vertex `-1` of the triangle and exchanges `-i` and
`i`, and at all three it respects the coordinates of the strip.  So an antiholomorphic homeomorphism
of surfaces carries a family over the triangle for the tori of `a`, `b`, `c`, read through it, to
one for those of `a`, `c`, `b` with the conjugate paths at the vertices.  This is a homeomorphism,
so properties of generic families correspond.  The conjugate family, for `c`, `b`, `a`, is the
reflected one with the vertices permuted.

## Main definitions

* `FurtherProofs.FloerNaturality.reflectFamily`: the reflected family.

## Main results

* `FurtherProofs.FloerNaturality.rotateFamily_conjTriangleFamily`: the conjugate family.
* `FurtherProofs.FloerNaturality.isTriangleFamily_reflectFamily`: the reflected family is a family
  over the triangle.
* `FurtherProofs.FloerNaturality.tendsto_reflectFamily`: continuity.
* `FurtherProofs.FloerNaturality.holdsForGenericTriangleFamily_reflectFamily`: generic properties
  correspond.
-/

open Complex Filter Set FloerAnalysis HeegaardFloer HeegaardFloer.Conjugation
open FurtherTheory.FloerNaturality
open FloerAnalysis.FamilySpace (familyCoefficients familyDomain)
open scoped Manifold Topology Real ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

section Disc

/-- The reflection preserves the coordinate of the strip. -/
theorem stripCoordinate_conj (z : ℂ) : stripCoordinate (conj z) = stripCoordinate z := by
  have h : I * (1 + I * conj z) / (1 - I * conj z) = (conj (I * (1 + I * z) / (1 - I * z)))⁻¹ := by
    simp only [map_div₀, map_mul, map_add, map_sub, map_one, conj_I, inv_div]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_neg, inv_I]
    ring
  rw [stripCoordinate, stripCoordinate, h]
  generalize I * (1 + I * z) / (1 - I * z) = q
  rw [arg_inv, arg_conj]
  by_cases hq : arg q = π
  · simp [hq]
  · rw [if_neg hq, if_neg fun h => by linarith [neg_pi_lt_arg q], neg_neg]

/-- The reflection preserves the triangle without its vertices. -/
theorem conj_mem_puncturedTriangle {z : ℂ} (hz : z ∈ puncturedTriangle) :
    conj z ∈ puncturedTriangle := by
  refine ⟨by simpa using hz.1, fun h => hz.2 ?_⟩
  have h' : conj (conj z) ∈ ({-I, -1, I} : Set ℂ) := by
    rcases h with h | h | h <;> rw [h] <;> simp
  rwa [Complex.conj_conj] at h'

/-- The reflection exchanges the ends of the strip. -/
theorem conj_mem_end_iff {z : ℂ} {T : ℝ} : (conj z ∈ incomingEnd T ↔ z ∈ outgoingEnd T) ∧
    (conj z ∈ outgoingEnd T ↔ z ∈ incomingEnd T) := by
  have h₁ : ‖1 - I * conj z‖ = ‖1 + I * z‖ := by
    rw [← norm_conj]
    simp
  have h₂ : ‖1 + I * conj z‖ = ‖1 - I * z‖ := by
    rw [← norm_conj]
    simp [sub_eq_add_neg]
  simp only [incomingEnd, outgoingEnd, mem_ofPred_eq, h₁, h₂, and_self]

/-- At the vertex `-1` the reflection reverses the coordinate of the strip. -/
theorem conj_corner {z : ℂ} {T : ℝ} (hz : z ∈ puncturedTriangle) (h : I * z ∈ incomingEnd T) :
    I * conj z ∈ incomingEnd T ∧ stripCoordinate (I * conj z) = 1 - stripCoordinate (I * z) := by
  have hw : I * conj z = conj (-(I * z)) := by simp
  refine ⟨?_, ?_⟩
  · rw [hw, conj_mem_end_iff.1]
    simpa only [incomingEnd, outgoingEnd, mem_ofPred_eq, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg] using h
  · have h₁ : I * z ≠ -I := fun h' => hz.2 (Or.inr (Or.inl (by
      linear_combination -I * h' + (z + 1) * I_mul_I)))
    have h₂ : I * z ≠ I := fun h' => by
      rw [incomingEnd, mem_ofPred_eq, h', I_mul_I] at h
      norm_num at h
      linarith [Real.exp_pos (π * T)]
    have hs := one_sub_vertexCoordinate_neg (by simpa using hz.1) h₁ h₂
    rw [vertexCoordinate_zero] at hs
    rw [hw, stripCoordinate_conj]
    linarith

end Disc

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'}

/-- The conjugate family `z ↦ -dF ∘ K z̄ ∘ dF⁻¹`. -/
def reflectFamily (hh : IsAntiBiholomorphic h)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  fun z => conjField hh (K (conj z))

/-- The reflection of the reflected family is the family. -/
theorem reflectFamily_symm_reflectFamily (hh : IsAntiBiholomorphic h)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    reflectFamily hh.symm (reflectFamily hh K) = K := funext fun z =>
  (conjField_symm_conjField hh _).trans (congrArg K (Complex.conj_conj z))

/-- **The conjugate family** with the vertices permuted is the reflected one. -/
theorem rotateFamily_conjTriangleFamily (hh : IsAntiBiholomorphic h)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    rotateFamily (conjTriangleFamily hh K) z = reflectFamily hh K z := by
  have h := triangleFlip_triangleFlip (z := conj z) (by simpa using hz)
  rw [triangleFlip, triangleFlip, Complex.conj_conj] at h
  rw [rotateFamily, conjTriangleFamily, reflectFamily, triangleFlip, h]

/-- The reflected family through the inverse map of symmetric products. -/
theorem intertwines_reflectFamily (hh : IsAntiBiholomorphic h)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (z : ℂ) :
    ModuliTransport.Intertwines (symDiffeomorph hh d).symm (fun _ => reflectFamily hh K z)
      (fun _ x => (-1 : ℝ) • K (conj z) x) :=
  intertwines_conjFamily hh (fun _ _ => K (conj z)) (0, 0)

/-- The reflected family of a smooth one is smooth. -/
theorem contMDiffOn_reflectFamily (hh : IsAntiBiholomorphic h)
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients K x₀) (familyDomain (Fin d → ℂ) x₀)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) =>
        (⟨p.2.1, reflectFamily hh K p.1 p.2.1 p.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)))
      (puncturedTriangle ×ˢ univ) :=
  Scaling.contMDiffOn_of_coefficients_param fun y₀ =>
    FamilyPullback.contDiffOn_coeff (r := conjCLE) conjCLE.contDiff
      (fun _ => conj_mem_puncturedTriangle) (fun z _ => intertwines_reflectFamily hh K z) hK y₀

/-- **Reflection of families is continuous.** -/
theorem tendsto_reflectFamily (hh : IsAntiBiholomorphic h) {ι : Type*} {l : Filter ι}
    {K : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (K i) x₀) (familyDomain (Fin d → ℂ) x₀))
    (hK₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients K₀ x₀) (familyDomain (Fin d → ℂ) x₀))
    (hlim : Tendsto K l (𝓝 K₀)) :
    Tendsto (fun i => reflectFamily hh (K i)) l (𝓝 (reflectFamily hh K₀)) := by
  have hL : ∀ x₀ : SymmetricProductSpace S d, IsSmoothLimit l (familyDomain (Fin d → ℂ) x₀)
      (fun i => familyCoefficients (fun z x => (-1 : ℝ) • K i (conj z) x) x₀)
      (familyCoefficients (fun z x => (-1 : ℝ) • K₀ (conj z) x) x₀) := fun x₀ => by
    have hs := uniqueDiffOn_familyDomain (E := Fin d → ℂ) x₀
    have hm : MapsTo (fun q : ℂ × (Fin d → ℂ) => (conjCLE q.1, q.2))
        (familyDomain (Fin d → ℂ) x₀) (familyDomain (Fin d → ℂ) x₀) := fun q hq =>
      ⟨conj_mem_puncturedTriangle hq.1, hq.2⟩
    exact (((isSmoothLimit_family hK hK₀ hlim x₀).comp hs hs (.const hs
      ((conjCLE.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn) (fun _ => hm)
      hm).comp_left hs isOpen_univ (g := fun A => (-1 : ℝ) • A) (contDiff_const_smul _).contDiffOn
      (fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)).congr
      (fun i q _ => FamilyPullback.coefficients_smul _ _ _ _)
      fun q _ => FamilyPullback.coefficients_smul _ _ _ _
  exact tendsto_family_of_intertwines (φ := (symDiffeomorph hh d).symm)
    (fun i x₀ => (hL x₀).contDiffOn i) (fun x₀ => (hL x₀).contDiffOn_limit)
    (fun i z => intertwines_reflectFamily hh (K i) z) (fun z => intertwines_reflectFamily hh K₀ z)
    (tendsto_of_isSmoothLimit hL)

section Data

variable {a b c α β : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {a' b' c' α' β' : Fin d → Set S'} {B' : Set S'} {V' : Set (SymmetricProductSpace S' d)}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (H : IsConjugateTriple h α β B V g α' β' B' V' g')
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
include H

/-- **The reflected family** is a family over the triangle for `a`, `c`, `b`, with the conjugate
paths. -/
theorem isTriangleFamily_reflectFamily (h₁ : ∃ J, IsNearlySymmetric a' c' B' V' g' J)
    (h₂ : ∃ J, IsNearlySymmetric c' b' B' V' g' J) {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K) :
    IsTriangleFamily a' c' b' B' V' g' (fun s => conjPath H.anti Jac (1 - s))
      (conjPath H.anti Jbc) (fun s => conjPath H.anti Jab (1 - s)) T (reflectFamily H.anti K) := by
  obtain ⟨J₁, h₁, -⟩ := h₁
  obtain ⟨J₂, h₂, -⟩ := h₂
  have hpath : ∀ z ∈ puncturedTriangle,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' fun _ => reflectFamily H.anti K z :=
    fun z hz => H.isNearlySymmetricPathFor_conjPath (hK.2.1 _ (conj_mem_puncturedTriangle hz)).1.2
  have hback : ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (s : ℝ),
      conjField H.anti (J s) = conjPath H.anti J (1 - s) := fun J s =>
    congrArg (fun r => conjField H.anti (J r)) (sub_sub_cancel 1 s).symm
  refine ⟨contMDiffOn_reflectFamily H.anti (contDiffOn_coefficients_family hK.1),
    fun z hz => ⟨⟨h₁, hpath z hz⟩, h₂, hpath z hz⟩, fun z hz he => ?_, fun z hz he => ?_,
    fun z hz he => ?_⟩
  · exact (congrArg (conjField H.anti) ((hK.2.2.2.2 _ (conj_mem_puncturedTriangle hz)
      (conj_mem_end_iff.2.2 he)).trans (congrArg Jac (stripCoordinate_conj z)))).trans (hback _ _)
  · obtain ⟨hend, hs⟩ := conj_corner hz he
    exact congrArg (conjField H.anti) ((hK.2.2.2.1 _ (conj_mem_puncturedTriangle hz) hend).trans
      (congrArg Jbc hs))
  · exact (congrArg (conjField H.anti) ((hK.2.2.1 _ (conj_mem_puncturedTriangle hz)
      (conj_mem_end_iff.1.2 he)).trans (congrArg Jab (stripCoordinate_conj z)))).trans (hback _ _)

/-- Reflection is continuous on the families over the triangle. -/
theorem continuous_reflectFamily {T : ℝ} : Continuous
    fun K : {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac T K} => reflectFamily H.anti K.1 :=
  continuous_iff_continuousAt.2 fun K => tendsto_reflectFamily H.anti
    (fun K => contDiffOn_coefficients_family K.2.1) (contDiffOn_coefficients_family K.2.1)
    continuous_subtype_val.continuousAt

/-- **Generic properties correspond**: a property of the reflected families of those with a generic
property is generic. -/
theorem holdsForGenericTriangleFamily_reflectFamily (h₁ : ∃ J, IsNearlySymmetric a' c' B' V' g' J)
    (h₂ : ∃ J, IsNearlySymmetric c' b' B' V' g' J) (h₃ : ∃ J, IsNearlySymmetric a b B V g J)
    (h₄ : ∃ J, IsNearlySymmetric b c B V g J)
    {P : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    {P' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) → Prop}
    (hP : ∀ K, P K → P' (reflectFamily H.anti K))
    (hgen : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) :
    HoldsForGenericTriangleFamily a' c' b' B' V' g' (fun s => conjPath H.anti Jac (1 - s))
      (conjPath H.anti Jbc) (fun s => conjPath H.anti Jab (1 - s)) P' := fun T hT => by
  obtain ⟨⟨K₀, hK₀⟩, G, hGδ, hGd, hG⟩ := hgen T hT
  have hfwd := fun K hK => isTriangleFamily_reflectFamily H (a := a) (b := b) (c := c) (Jab := Jab)
    (Jbc := Jbc) (Jac := Jac) (T := T) (K := K) h₁ h₂ hK
  have hpath : ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (fun s => conjPath H.anti.symm (fun s => conjPath H.anti J (1 - s)) (1 - s)) = J := fun J =>
    funext fun s => (congrArg (conjField H.anti.symm) (congrArg (conjPath H.anti J)
      (show 1 - (1 - (1 - s)) = 1 - s by ring))).trans
        (congrFun (conjPath_symm_conjPath H.anti J) s)
  have hback := fun K hK => isTriangleFamily_reflectFamily H.symm (a := a') (b := c') (c := b')
    (T := T) (K := K) h₃ h₄ (Jab := fun s => conjPath H.anti Jac (1 - s))
    (Jbc := conjPath H.anti Jbc) (Jac := fun s => conjPath H.anti Jab (1 - s)) hK
  have hmid : conjPath H.anti.symm (conjPath H.anti Jbc) = Jbc := conjPath_symm_conjPath H.anti Jbc
  rw [hpath, hpath, hmid] at hback
  let e : {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) //
      IsTriangleFamily a' c' b' B' V' g' (fun s => conjPath H.anti Jac (1 - s))
        (conjPath H.anti Jbc) (fun s => conjPath H.anti Jab (1 - s)) T K} ≃ₜ
      {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsTriangleFamily a b c B V g Jab Jbc Jac T K} :=
    { toFun := fun K => ⟨reflectFamily H.anti.symm K.1, hback K.1 K.2⟩
      invFun := fun K => ⟨reflectFamily H.anti K.1, hfwd K.1 K.2⟩
      left_inv := fun K => Subtype.ext (reflectFamily_symm_reflectFamily H.anti.symm K.1)
      right_inv := fun K => Subtype.ext (reflectFamily_symm_reflectFamily H.anti K.1)
      continuous_toFun := (continuous_reflectFamily H.symm).subtype_mk _
      continuous_invFun := (continuous_reflectFamily H).subtype_mk _ }
  refine ⟨⟨_, hfwd K₀ hK₀⟩, e ⁻¹' G, hGδ.preimage e.continuous, hGd.preimage e.isOpenMap,
    fun K hK => ?_⟩
  have h := hP _ (hG _ hK)
  rwa [show reflectFamily H.anti (e K).1 = K.1 from
    reflectFamily_symm_reflectFamily H.anti.symm K.1] at h

end Data

end FurtherProofs.FloerNaturality
