/-
The model of the four-manifold of a surgery triangle which is joined along a circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LatitudeData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Proofs.LatitudeNumbers

/-!
# Two reflections on the four-manifold of a surgery triangle

The closed four-manifold of a surgery triangle, cut along one of its three levels, has two
reflections.  On a suitable model the numbers of solutions on paths from a late datum to its images
under them differ by a bijective map, up to homotopy.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.exists_latitudeModel`: **the model**.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.IsTriangle.IsBundle

open Circuit Join Bordism

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T₀ : MetricFrame (𝓡 4) (Circuit hτ) 4} {F₀ : QuaternionBundle T₀} (hF : h.IsBundle F₀)
  {b : Fin 3 → ℝ} (hb : h.IsTwisted b)
include hF hb

/-- **The model joined along a circle of latitude.**  The numbers of solutions on the paths from a
late datum to its images under the two reflections differ by a bijective map, up to homotopy. -/
theorem exists_latitudeModel {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r r' : Unit → ℕ}
    (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N)) {k : Fin 3}
    {X₀ : Bordism (fun _ : Unit => N k) fun _ : Unit => N k}
    {a : OpenPartialHomeomorph X₀.Space (Circuit hτ)}
    (hX : X₀.IsEmbedded F₀ (between hτ k (k + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling k)))
      (fun _ => lateEnd (neck hτ (h.isFilling k))) a) :
    ∃ (X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k)
      (j : OpenPartialHomeomorph X₀.Space X.Space) (U : X₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m : X.Model),
      X₀.IsIsomorphism X j U ∧ ∀ᶠ β : ℝ in atTop, ∃ (i : Fin 2 → Equiv.Perm X.Space)
        (V : Fin 2 → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (C : Fin 2 → Set X.Space)
        (hi : ∀ l, m.bundle.IsSymmetry (fun _ : ℝ => i l) (fun _ => V l) (C l)),
        (∀ l, IsCompact (C l)) ∧
        (∀ l, Circuit.IsReflection hτ (a ∘ j.symm) (k + 1 + l.castSucc) β (i l)) ∧
        ∃ ρ, ∀ {R}, ρ < R → ∀ {Q : Perturbation m.bundle}, m.ends.IsLateTerm Q R →
          ∀ (σ : SignSystem m.ends Q o₀ r r') {p : Family m.bundle Unit}
            {q : Fin 2 → Family m.bundle Unit} {n : Fin 2 → Module.End ℂ ((N k).Generator →₀ ℂ)},
            p.IsRegularIn m.ends Q (m.ends.slicedData R) 0 → (1, p.term ()) ∈ m.ends.lateData R →
            (∀ l, ((q l).metric (), (q l).term ()) = (hi l).image (p.metric (), p.term ())) →
            (∀ l, IsPathMap σ (m.ends.slicedData R) p (q l) (n l)) →
            ∃ B L : Module.End ℂ ((N k).Generator →₀ ℂ), Function.Bijective B ∧ n 0 - n 1 =
              B + (N k).orientation.differential ∘ₗ L - L ∘ₗ (N k).orientation.differential := by
  let := borel Kirby.ProjectivePlane
  have : BorelSpace Kirby.ProjectivePlane := ⟨rfl⟩
  obtain ⟨X, j, U, m, W, D, hj, hW, hD, hT, hr⟩ := hF.exists_latitudeData hb hX
  refine ⟨X, j, U, m, hj, ?_⟩
  have h0 (l : Fin 2) := hr l.castSucc (by fin_cases l <;> decide)
  filter_upwards [eventually_all.2 fun l => (h0 l).2] with β hβ
  choose i V C K hC hs h1 h2 h3 h4 h5 h6 using hβ
  have hM (U : Set X.Space) (hU : IsClopen U) (hne : U.Nonempty) : ∃ x ∈ U, 0 < W.time x := by
    have := m.exists_time_pos hU hne
    rwa [hW] at this
  obtain ⟨ρ, hρ⟩ := hD.exists_bijective hs hM hT (fun l => (h0 l).1) hC h2 h3 h4 h5 h6 ho₀
    (r := r) (r' := r')
  refine ⟨fun l => i l.rev, fun l => V l.rev, fun l => C l.rev, fun l => hs l.rev,
    fun l => hC l.rev, fun l => ?_, ρ, ?_⟩
  · have h7 : ∀ (k : Fin 3) (l : Fin 2), k + 2 - l.rev.castSucc = k + 1 + l.castSucc := by decide
    exact h7 k l ▸ h1 l.rev
  · rw [hW]
    exact fun {R} hR {Q} hQ σ {p q n} hp hpt hq hn => hρ hR hQ σ (q := fun l => q l.rev)
      (n := fun l => n l.rev) hp hpt (fun l => by simpa only [Fin.rev_rev] using hq l.rev)
        fun l => hn l.rev

end FurtherProofs.InstantonKnot.IsTriangle.IsBundle
