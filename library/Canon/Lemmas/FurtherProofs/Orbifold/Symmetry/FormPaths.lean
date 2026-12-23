/-
Numbers of solutions modulo automorphisms and continuous paths of two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ContinuousForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Numbers of solutions and continuous paths of two-forms

The signs of the solutions on a bordism are given by an orienting two-form.  They do not change
along a continuous path of two-forms without zeros whose squares are not negative.  The forms
between the ends of the path need not be smooth.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsOrbitCount.of_isFormPath`: the ends of a path give **the same
  numbers.**
-/

open scoped Manifold
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {r : ι → ℕ} {r' : κ → ℕ} {c : OrbitEntries S S'}

/-- **The ends of a continuous path of two-forms** give the same numbers. -/
theorem IsOrbitCount.of_isFormPath {T : MetricFrame I M 4} {K : Set M}
    {a : ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} (ha : T.IsFormPath K a) (hK : IsCompact K)
    {j : OpenPartialHomeomorph X.Space M} (hj : X.frame.IsPositive T j) (hjs : j.source = univ)
    (hKj : K ⊆ j.target) {w w' : X.OrientingForm S S'} (hw : w.IsFrom T j (a 0))
    (hw' : w'.IsFrom T j (a 1)) (hc : X.IsOrbitCount r r' w c) : X.IsOrbitCount r r' w' c := by
  obtain ⟨hr, hr', m, v, P, o, h1, h2, h3, h4, hv, h5, ⟨σ, hσ, h6⟩, h7⟩ := hc
  have hm : m.frame.IsPositive X.frame (.refl X.Space) := m.agreesAlong.isPositive.symm
  obtain ⟨v', hv', hV'⟩ := w'.exists_isPartOf m
  refine ⟨hr, hr', m, v', P, o, h1, h2, h3, h4, hv', h5, ⟨σ, ?_, h6⟩, h7⟩
  have hV : m.ends.IsAtEnds (fun e => (normalSigns S S' e).unitForm) v := by
    obtain ⟨u, hu, hU⟩ := w.exists_isPartOf m
    exact hv.eq w.isOrientingForm hm rfl hu ▸ hU
  have h8 {w : X.OrientingForm S S'} {v : m.bundle.TwoForm} {a : M → Matrix (Fin 4) (Fin 4) ℝ}
      (hw : w.IsFrom T j a) (hv : v.IsPartOf X.frame (.refl X.Space) w.toFun) :
      v.IsPartOf T j a := j.refl_trans ▸ hv.trans hw
  exact hσ.of_isFormPath ha hK (j.refl_trans ▸ hm.trans hj) hjs hKj
    (hv.isSmooth w.isOrientingForm hm rfl) (hv'.isSmooth w'.isOrientingForm hm rfl) hV hV'
      (h8 hw hv) (h8 hw' hv') fun e => (Sum.elim N N' e).isRegular

end FurtherProofs.Orbifold.Bordism
