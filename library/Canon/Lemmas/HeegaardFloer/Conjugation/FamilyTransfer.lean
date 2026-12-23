/-
The conjugates of families of almost complex structures over the strip.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FloerAnalysis.CONT.FamilyPullback
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.HeegaardFloer.Conjugation.PathTransfer

/-!
# Conjugate families over the strip

An antiholomorphic homeomorphism of surfaces carries a family `K_{s,t}` over the strip to the
family `-dF ∘ K_{1-s,t} ∘ dF⁻¹`.  For the images of the data it carries a family of nearly
symmetric structures in an open set about the complex structure to one of the same kind, the ends
being conjugated.

## Main definitions

* `HeegaardFloer.Conjugation.conjFamily hh K`: the conjugate family.

## Main results

* `HeegaardFloer.Conjugation.isAlmostComplexFamily_conjFamily`: smooth families go to smooth ones.
* `HeegaardFloer.Conjugation.IsConjugateTriple.exists_isStripFamily_conjFamily`: families in an
  open set about the complex structure go to such families with the conjugate ends.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Conjugation

open ModuliTransport FloerAnalysis

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'}

/-- The conjugate of a family over the strip. -/
noncomputable def conjFamily (hh : IsAntiBiholomorphic h)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  fun s t => conjField hh (K (1 - s) t)

/-- At a fixed time the conjugate family is the conjugate path. -/
theorem conjFamily_time (hh : IsAntiBiholomorphic h)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (t : ℝ) :
    (fun s => conjFamily hh K s t) = conjPath hh fun s => K s t :=
  funext fun s => (conjPath_eq_conjField hh (fun r => K r t) s).symm

/-- The conjugate of the conjugate family is the family. -/
theorem conjFamily_symm_conjFamily (hh : IsAntiBiholomorphic h)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    conjFamily hh.symm (conjFamily hh K) = K := by
  funext s t
  have h1 := congrFun (conjPath_symm_conjPath hh fun r => K r t) s
  rwa [← conjFamily_time] at h1

/-- The strip is preserved by the reflection of the first coordinate. -/
theorem mapsTo_reflection :
    MapsTo (fun z : ℝ × ℝ => (1 - z.1, z.2)) (Icc (0 : ℝ) 1 ×ˢ univ) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  fun _ hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, mem_univ _⟩

/-- The conjugate family, seen in the inverse map of symmetric products, is the negative of the
family with the first coordinate reflected. -/
theorem intertwines_conjFamily (hh : IsAntiBiholomorphic h)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) (z : ℝ × ℝ) :
    Intertwines (symDiffeomorph hh d).symm (fun _ => conjFamily hh K z.1 z.2)
      (fun _ x => (-1 : ℝ) • K (1 - z.1) z.2 x) := by
  refine ModuliTransport.Intertwines.symm fun _ x v => ?_
  have h1 := conjPath_symDeriv hh (fun _ => K (1 - z.1) z.2) 0 x v
  show symDeriv h x (((-1 : ℝ) • K (1 - z.1) z.2 x) v) = _
  rw [smul_apply, neg_one_smul]
  exact (map_neg (symDeriv h x) _).trans h1.symm

/-- The coefficients of a smooth family are smooth on the strip times a chart. -/
theorem contDiffOn_coeff_of_isAlmostComplexFamily
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (x₁ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞ (FamilyPullback.coeff (fun z : ℝ × ℝ => K z.1 z.2) x₁)
      ((Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁).target) :=
  contDiffOn_coefficients_family (J := fun z : ℝ × ℝ => K z.1 z.2) hK.2 x₁

/-- **The conjugate of a smooth family is smooth.** -/
theorem isAlmostComplexFamily_conjFamily (hh : IsAntiBiholomorphic h)
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) :
    IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) (conjFamily hh K) := by
  refine ⟨fun s hs t y v => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
    obtain ⟨v, rfl⟩ := surjective_symDeriv hh x v
    have e : ∀ w, conjFamily hh K s t (symHomeomorph h d x) (symDeriv h x w) =
        -symDeriv h x (K (1 - s) t x w) := conjPath_symDeriv hh (fun r => K r t) s x
    refine (congrArg (conjFamily hh K s t (symHomeomorph h d x)) (e v)).trans
      ((map_neg _ _).trans ((congrArg Neg.neg (e _)).trans ?_))
    exact (neg_neg _).trans ((congrArg (symDeriv h x)
      (hK.1 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t x v)).trans (map_neg _ _))
  · exact Scaling.contMDiffOn_of_coefficients_param
      (J := fun z : ℝ × ℝ => conjFamily hh K z.1 z.2) fun y₀ =>
      FamilyPullback.contDiffOn_coeff ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
        mapsTo_reflection (fun z _ => intertwines_conjFamily hh K z)
        (contDiffOn_coeff_of_isAlmostComplexFamily hK) y₀

/-- Conjugation of fields is continuous on the almost complex structures: every open set of
fields has an open set that contains the conjugates of exactly the same structures. -/
theorem exists_isOpen_conjField (hh : IsAntiBiholomorphic h)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))} (hU : IsOpen U) :
    ∃ W : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)), IsOpen W ∧
      ∀ G, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => G) → (G ∈ W ↔ conjField hh G ∈ U) := by
  let A : Type _ := {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => G}
  have hval : Continuous[_, smoothPathTopology 𝓘(ℝ, Fin d → ℂ)]
      fun G : A => ((fun _ => G.1) :
        EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    Continuous.comp (continuous_induced_dom :
      Continuous[smoothFieldTopology 𝓘(ℝ, Fin d → ℂ), smoothPathTopology 𝓘(ℝ, Fin d → ℂ)]
        fun (G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) =>
          ((fun _ => G) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      continuous_subtype_val
  have hι : Continuous fun G : A => (⟨fun _ => G.1, G.2⟩ :
      {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J}) :=
    continuous_induced_rng.2 hval
  have hc : Continuous fun G : A => conjField hh G.1 :=
    continuous_induced_rng.2 ((continuous_conjPath hh).comp hι)
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.1 (hU.preimage hc)
  exact ⟨W, hW, fun G hG => Set.ext_iff.1 hWU ⟨G, hG⟩⟩

namespace IsConjugateTriple

variable {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {a' b' : Fin d → Set S'} {B' : Set S'} {V' : Set (SymmetricProductSpace S' d)}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (H : IsConjugateTriple h a b B V g a' b' B' V' g')
  {J₀ J₁ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J₀' J₁' : ℝ → ∀ x : SymmetricProductSpace S' d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} {T : ℝ}
include H

/-- **A family with given ends goes to a family with the conjugate ends**, in an open set about
the complex structure if the family is in one. -/
theorem exists_isStripFamily_conjFamily
    (h₀ : ∀ r ∈ Icc (0 : ℝ) 1, J₀' r = conjPath H.anti J₀ r)
    (h₁ : ∀ r ∈ Icc (0 : ℝ) 1, J₁' r = conjPath H.anti J₁ r)
    {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} (hU : IsOpen U)
    (hU₀ : complexStructure (SymmetricProductSpace S d) ∈ U)
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : IsStripFamily a b B V g U J₀ J₁ T K) :
    ∃ U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)), IsOpen U' ∧
      complexStructure (SymmetricProductSpace S' d) ∈ U' ∧
        IsStripFamily a' b' B' V' g' U' J₀' J₁' T (conjFamily H.anti K) := by
  obtain ⟨W, hW, hWU⟩ := exists_isOpen_conjField H.anti.symm hU
  have hback : ∀ G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d), conjField H.anti.symm (conjField H.anti G) = G := fun G =>
    congrFun (conjPath_symm_conjPath H.anti fun _ => G) 0
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ =>
      complexStructure (SymmetricProductSpace S' d) :=
    ⟨fun _ _ _ v => funext fun i => by
      show Complex.I * (Complex.I * v i) = -v i
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul],
      (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn⟩
  refine ⟨W, hW, (hWU _ hI).2 ?_,
    isAlmostComplexFamily_conjFamily H.anti hK.1, fun s hs t => ?_⟩
  · rwa [conjField_complexStructure]
  obtain ⟨⟨hn, hm⟩, hlo, hhi⟩ := hK.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ t
  have hn' := H.isNearlySymmetric_conjField hn
  refine ⟨⟨hn', (hWU _ hn'.2.1).2 ?_⟩, fun ht => ?_, fun ht => ?_⟩
  · exact Eq.subst (motive := (· ∈ U)) (hback (K (1 - s) t)).symm hm
  · rw [h₀ s hs, conjPath_eq_conjField, conjFamily, hlo ht]
  · rw [h₁ s hs, conjPath_eq_conjField, conjFamily, hhi ht]

end IsConjugateTriple

end Conjugation
end HeegaardFloer
