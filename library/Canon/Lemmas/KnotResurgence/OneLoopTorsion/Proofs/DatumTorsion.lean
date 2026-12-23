/-
The one-loop invariant of a geometric Neumann–Zagier datum is a torsion.
-/
import Canon.KnotResurgence.GeometricShape
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.ComplementaryLemmas.CuspLoop.PeripheralFlattening
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Proofs.UpToSign
import Canon.Lemmas.KnotResurgence.Proofs.GeometricShapeUnique

/-!
# The one-loop invariant of a datum as a torsion

The one-loop invariant of a Neumann–Zagier datum is computed from the matrices of the gluing
equations, the shapes and a flattening.  At the shapes of the complete hyperbolic structure it is
the adjoint torsion of the manifold at the chosen peripheral curve, up to sign.  The torsion knows
no triangulation, so neither the quad types, the omitted edge, the order of the equations nor the
flattening matter.

## Main results

* `NeumannZagierDatum.isAdjointTorsion_iff_oneLoop`: the torsions are `± τ`.
* `NeumannZagierDatum.oneLoop_eq_or_eq_neg`: two data of one triangulation and one curve.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus SpineCalculus.OneLoop

namespace NeumannZagierDatum

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} [DecidableEq T.Tet]
  {L : T.CuspLoop} {D : NeumannZagierDatum T.Tet}

/-- The one-loop invariant of a datum of a triangulation is that of the triangulation for the same
edges, curve, shapes and flattening. -/
theorem exists_oneLoopInvariant_eq (hD : T.IsNeumannZagierDatum L D) :
    ∃ (e : T.Tet ≃ T.Edge) (r : Fin 1 ↪ T.Tet), T.oneLoopInvariant e r (fun _ => L) D.z
      (fun t => ![D.f t, 1 - D.f t - D.f'' t, D.f'' t]) = D.oneLoop := by
  obtain ⟨-, -, ⟨e, i₀, hi⟩, -⟩ := hD
  simp only [Equiv.refl_apply] at hi
  let r : Fin 1 ↪ T.Tet := ⟨fun _ => i₀, Function.injective_of_subsingleton _⟩
  refine ⟨e, r, ?_⟩
  have hrow (j : Fin 3) (t : T.Tet) : T.gluingMatrix e r (fun _ => L) j i₀ t = L.cornerCount t j :=
    congrFun (r.injective.extend_apply _ _ (0 : Fin 1)) t
  have hedge (j : Fin 3) {i : T.Tet} (h : i ≠ i₀) (t : T.Tet) :
      T.gluingMatrix e r (fun _ => L) j i t = T.edgeCount (e i) t j :=
    congrFun (Function.extend_apply' _ _ _ fun ⟨_, h'⟩ => h h'.symm) t
  have hA : T.gluingMatrix e r (fun _ => L) 0 - T.gluingMatrix e r (fun _ => L) 1 = D.A :=
    Matrix.ext fun i t => by
      by_cases h : i = i₀
      · rw [(((hi i).2 h).1 t).1, h, Matrix.sub_apply, hrow, hrow]
      · rw [(((hi i).1 h).1 t).1, Matrix.sub_apply, hedge _ h, hedge _ h]
  have hB : T.gluingMatrix e r (fun _ => L) 2 - T.gluingMatrix e r (fun _ => L) 1 = D.B :=
    Matrix.ext fun i t => by
      by_cases h : i = i₀
      · rw [(((hi i).2 h).1 t).2, h, Matrix.sub_apply, hrow, hrow]
      · rw [(((hi i).1 h).1 t).2, Matrix.sub_apply, hedge _ h, hedge _ h]
  rw [oneLoopInvariant, hA, hB, oneLoop, add_comm]
  congr!

/-- **The one-loop invariant is the adjoint torsion, up to sign.**  Here `D` is a datum of an ideal
triangulation of a hyperbolic manifold with one cusp at shapes that give its holonomy, and the
torsion is that at the peripheral curve of the datum.  The torsion depends on the manifold and the
curve alone, so the invariant does not depend on the choices behind the datum. -/
theorem isAdjointTorsion_iff_oneLoop (hD : T.IsNeumannZagierDatum L D) {μ : C(Circle, M)}
    (hμ : Function.Injective μ) (hL : L.Represents μ)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    {x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    (hz : T.IsCompleteShape D.z) (hdev : T.HasDevelopingHolonomy D.z ρ) (τ : ℂ) :
    TriangulationB.IsAdjointTorsion ρ (fun _ : Fin 1 => ⋃ h, T.cuspTorus h) (fun _ => μ) τ ↔
      τ = D.oneLoop ∨ τ = -D.oneLoop := by
  have hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h := fun ⟨b, hb⟩ => by
    obtain ⟨y, δ, d, h1, h2, h3⟩ := hL
    exact hD.2.1.loopClass_ne_zero (ComplementaryLemmas.PeripheralFlattening.loopClass_eq_zero
      (isTorusCusped_of_isOneCusped hD.1).1 ⟨y, δ, d, h1, h2, h3.trans hb⟩)
  obtain ⟨e, r, h⟩ := exists_oneLoopInvariant_eq hD
  obtain ⟨-, ⟨τ₀, hτ₀⟩, hf⟩ := oneLoop_oneCusped hD.1 S hvol x₀ hρ hμ
    (exists_mem_cuspTorus_of_represents hL) hess hL hz hdev e r
  have heq := (hf _ hD.2.2.2).2.2
  rw [h] at heq
  refine ⟨fun hτ => (heq τ hτ).imp Eq.symm fun h' => by rw [h', neg_neg], fun hτ => ?_⟩
  rcases heq τ₀ hτ₀ with h' | h' <;> rcases hτ with rfl | rfl <;> rw [h']
  exacts [hτ₀, hτ₀.neg, hτ₀.neg, by rwa [neg_neg]]

/-- **The one-loop invariant does not depend on the choices.**  Two data of one triangulation at the
shapes of the complete hyperbolic structure have the same one-loop invariant up to sign if their
loops are those of one simple closed curve; the omitted edges, the orders of the equations and the
flattenings may differ. -/
theorem oneLoop_eq_or_eq_neg (hD : T.IsNeumannZagierDatum L D) (hz : T.IsGeometricShape D.z)
    {L' : T.CuspLoop} {D' : NeumannZagierDatum T.Tet} (hD' : T.IsNeumannZagierDatum L' D')
    (hz' : T.IsGeometricShape D'.z) {μ : C(Circle, M)} (hμ : Function.Injective μ)
    (hL : L.Represents μ) (hL' : L'.Represents μ) :
    D'.oneLoop = D.oneLoop ∨ D'.oneLoop = -D.oneLoop := by
  have h := hz.unique hz'
  obtain ⟨hc, -, S, x₀, ρ, hvol, hρ, hdev⟩ := hz
  exact (isAdjointTorsion_iff_oneLoop hD hμ hL S hvol hρ hc hdev _).1
    ((isAdjointTorsion_iff_oneLoop hD' hμ hL' S hvol hρ (h ▸ hc) (h ▸ hdev) _).2 (.inl rfl))

end NeumannZagierDatum
