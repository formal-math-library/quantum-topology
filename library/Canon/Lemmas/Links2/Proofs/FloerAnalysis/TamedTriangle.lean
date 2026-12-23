/-
Tamed families over the triangle and families of nearly symmetric structures over it.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Family
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Tamed families and nearly symmetric families over the triangle

For three families of smooth attaching circles on a Riemann surface, a family of endomorphisms
over the triangle is one of nearly symmetric structures, for some paths at the vertices and some
corner size, exactly when it is tamed for the three tori and all its members are nearly symmetric
for the data.  So the two notions of a family over the triangle ask the same of the dependence on
the point of the triangle, smoothness and constancy at the ends, and differ only in what they ask
of the single structures.

## Main results

* `Published2.Links.FloerAnalysis.contMDiffOn_of_isTamedTriangleFamily`: a tamed family acts
  smoothly on the tangent bundle over the whole triangle without vertices.
* `Published2.Links.FloerAnalysis.isTriangleFamily_iff`: the comparison for given paths at the
  vertices.
* `Published2.Links.FloerAnalysis.exists_isTriangleFamily_iff`: the comparison for some paths.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.Signs (IsTamedTriangleFamily isTamedTriangleFamily_of_isTriangleFamily
  stripPoint_eq_of_halfPlanePoint)
open FarFloer.ContactIndependence (triangleStrip cornerPoint add_one_ne_zero
  halfPlanePoint_cornerPoint)

noncomputable section

namespace Published2.Links.FloerAnalysis

/-- A point of the closed disc other than `±i` is the point of its strip coordinates. -/
theorem stripPoint_stripCoordinate {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -Complex.I)
    (h₂ : z ≠ Complex.I) :
    HeegaardFloer.stripPoint (stripCoordinate z, stripTime z) = z := by
  have h : ((stripCoordinate z : ℝ) : ℂ) + (stripTime z : ℝ) * Complex.I = stripInv z := by
    refine Complex.ext ?_ ?_
    · simp [re_stripInv, stripCoordinate, halfPlanePoint]
    · have e : stripInv z = -Complex.I * Complex.log (halfPlanePoint z) / Real.pi := by
        rw [stripInv, div_eq_div_iff (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
          Complex.I_ne_zero) (by exact_mod_cast Real.pi_ne_zero)]
        linear_combination ((Real.pi : ℂ) * Complex.log (halfPlanePoint z)) * Complex.I_mul_I
      rw [e, Complex.div_ofReal_im]
      simp [stripTime, halfPlanePoint, Complex.log_re]
  rw [stripPoint_eq_stripMap, h, stripMap_stripInv_of_ne hz h₁ h₂]

/-- The strip coordinates of a point of the closed disc without the vertices lie in the strip
without the origin. -/
theorem stripCoordinate_mem_triangleStrip {z : ℂ} (hz : z ∈ puncturedTriangle) :
    (stripCoordinate z, stripTime z) ∈ triangleStrip := by
  obtain ⟨h₀, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
  refine ⟨⟨stripCoordinate_mem_Icc_of_norm_le h₀ h₁ h₂, mem_univ _⟩, fun h => hz.2 ?_⟩
  have e := stripPoint_stripCoordinate h₀ h₁ h₂
  rw [mem_singleton_iff.1 h, stripPoint_eq_stripMap] at e
  simp only [Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, zero_mul, add_zero,
    stripMap_zero_eq] at e
  simp [← e]

section Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}

/-- A tamed family over the triangle acts smoothly on the tangent bundle over the triangle without
its vertices. -/
theorem contMDiffOn_of_isTamedTriangleFamily (hK : IsTamedTriangleFamily Tα Tβ Tγ K) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun p : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
        (⟨p.2.1, K p.1 p.2.1 p.2.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (puncturedTriangle ×ˢ univ) := by
  have hs : ContDiffOn ℝ ∞ (fun z => (stripCoordinate z, stripTime z)) puncturedTriangle :=
    (contDiffOn_stripCoordinate.mono fun _ => ne_of_mem_puncturedTriangle).prodMk
      (contDiffOn_stripTime.mono fun _ hz => (ne_of_mem_puncturedTriangle hz).2)
  refine Scaling.contMDiffOn_of_coefficients_param fun x₀ => ?_
  refine ((hK.contDiffOn x₀).comp
    (f := fun a : ℂ × (Fin d → ℂ) => ((stripCoordinate a.1, stripTime a.1), a.2))
    ((hs.comp contDiff_fst.contDiffOn fun a ha => ha.1).prodMk contDiff_snd.contDiffOn)
    fun a ha => ⟨stripCoordinate_mem_triangleStrip ha.1, ha.2⟩).congr fun a ha => ?_
  obtain ⟨h₀, h₁, h₂⟩ := ne_of_mem_puncturedTriangle ha.1
  simp only [Function.comp_apply, stripPoint_stripCoordinate h₀ h₁ h₂]

end Manifold

section Symmetric

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {a b c : Fin d → Circle → S}

/-- **Tamed and nearly symmetric families over the triangle.**  For three families of smooth
attaching circles, a family over the triangle is one of nearly symmetric structures with given
paths at the vertices exactly when it is tamed for the three tori, each of its members is nearly
symmetric for the data, and it is the given path at each of the three ends. -/
theorem isTriangleFamily_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K ↔
      IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K ∧
      (∀ z ∈ puncturedTriangle, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g (K z) ∧
        IsNearlySymmetric (range ∘ b) (range ∘ c) B V g (K z)) ∧
      (∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → K z = Jab (stripCoordinate z)) ∧
      (∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
        K z = Jbc (stripCoordinate (Complex.I * z))) ∧
      ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → K z = Jac (stripCoordinate z) :=
  ⟨fun h => ⟨isTamedTriangleFamily_of_isTriangleFamily ha hb hc has hbs hcs h, h.2⟩,
    fun h => ⟨contMDiffOn_of_isTamedTriangleFamily h.1, h.2⟩⟩

/-- **Tamed and nearly symmetric families over the triangle.**  For three families of smooth
attaching circles, a family over the triangle is one of nearly symmetric structures, for some paths
at the vertices and some corner size, exactly when it is tamed for the three tori and each of its
members is nearly symmetric for the data. -/
theorem exists_isTriangleFamily_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    (∃ Jab Jbc Jac T,
        IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K) ↔
      IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K ∧
      ∀ z ∈ puncturedTriangle, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g (K z) ∧
        IsNearlySymmetric (range ∘ b) (range ∘ c) B V g (K z) := by
  refine ⟨fun ⟨_, _, _, _, h⟩ => ⟨isTamedTriangleFamily_of_isTriangleFamily ha hb hc has hbs hcs h,
    h.2.1⟩, fun ⟨hK, hn⟩ => ?_⟩
  obtain ⟨R, hR, hs⟩ := hK.static
  refine ⟨fun s => K (HeegaardFloer.stripPoint (s, -R)),
    fun s => K (HeegaardFloer.stripPoint (cornerPoint (s, -R))),
    fun s => K (HeegaardFloer.stripPoint (s, R)), R,
    (isTriangleFamily_iff ha hb hc has hbs hcs).2 ⟨hK, hn, fun z hz he => ?_, fun z hz he => ?_,
      fun z hz he => ?_⟩⟩
  · obtain ⟨h₀, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
    have h := (hs _ (stripCoordinate_mem_Icc_of_norm_le h₀ h₁ h₂) (stripTime z)
      ((mem_incomingEnd_iff h₁ h₂).1 he).le).1
    rwa [stripPoint_stripCoordinate h₀ h₁ h₂] at h
  · obtain ⟨h₀, -, -⟩ := ne_of_mem_puncturedTriangle hz
    have h₁ : Complex.I * z ≠ -Complex.I := fun h => hz.2 <| by
      simp [show z = -1 by linear_combination -Complex.I * h + (z + 1) * Complex.I_mul_I]
    have h₂ : Complex.I * z ≠ Complex.I := fun h => by
      rw [h, incomingEnd, mem_ofPred_eq, Complex.I_mul_I, add_neg_cancel, norm_zero] at he
      exact he.not_ge (by positivity)
    have h₀' : ‖Complex.I * z‖ ≤ 1 := by simpa using h₀
    have ht := (mem_incomingEnd_iff h₁ h₂).1 he
    have h := (hs _ (stripCoordinate_mem_Icc_of_norm_le h₀' h₁ h₂) (stripTime (Complex.I * z))
      ht.le).2.2
    have ht' : stripTime (Complex.I * z) < 0 := by linarith
    rwa [stripPoint_eq_of_halfPlanePoint (add_one_ne_zero ht') (halfPlanePoint_cornerPoint ht'),
      stripPoint_stripCoordinate h₀' h₁ h₂, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul] at h
  · obtain ⟨h₀, h₁, h₂⟩ := ne_of_mem_puncturedTriangle hz
    have h := (hs _ (stripCoordinate_mem_Icc_of_norm_le h₀ h₁ h₂) (-stripTime z)
      (neg_le_neg ((mem_outgoingEnd_iff h₁ h₂).1 he).le)).2.1
    rwa [neg_neg, stripPoint_stripCoordinate h₀ h₁ h₂] at h

end Symmetric

end Published2.Links.FloerAnalysis

end
