/-
The degree of a map of plus homology that counts holomorphic triangles.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.HeegaardFloer.CobordismMap.Degree
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.HeegaardFloer.LevelMapDegree

/-!
# The degree of a map that counts triangles

The map of two-handles counts the rigid triangles of a Heegaard triple in the classes that belong to
one `Spin^c` structure.  When `(c₁² - 2 χ - 3 σ) / 4` is the same number for all these classes, the
map is homogeneous of this degree for every family of degrees that has the degrees of cobordisms.

## Main results

* `FloerAnalysis.IsCobordismMap.IsTriangleCount.shiftsDegree`.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer Set

noncomputable section

namespace FloerAnalysis.IsCobordismMap

variable {X X' : BasedThreeManifold} {t : X.SpinClass} {t' : X'.SpinClass}
  {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}

/-- **The degree of a map that counts triangles**: the number `(c₁² - 2 χ - 3 σ) / 4` of the classes
of triangles that it counts. -/
theorem IsTriangleCount.shiftsDegree {deg : DegreeFamily} (hdeg : HasCobordismDegrees deg)
    (ht : HasTorsionChernClass X.orientation t) (ht' : HasTorsionChernClass X'.orientation t')
    (hn : 0 < n.diagram.genus)
    (h0 : n.diagram.gradingIndeterminacy (n.diagram.spinGenerators t) = 0)
    (hl : ∃ M a, IsLiftedGrading deg n'.diagram t' M a)
    {e : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
    (he : HasSameLowerHalf n.diagram n'.diagram e)
    {hd : n.diagram.genus + 1 - 1 = n'.diagram.genus + 1 - 1} {k : ℕ}
    (hT : IsTwoHandleTriple n.diagram.lower n.diagram.upper (pull e hd n'.diagram.upper)
      n.diagram.basepoint k)
    {P : ∀ {x y v : n.diagram.SymProduct}, TriangleClass (torus (range ∘ n.diagram.lower))
      (torus (range ∘ n.diagram.upper)) (torus (range ∘ pull e hd n'.diagram.upper)) x y v → Prop}
    {r : ℚ} (hP : ∀ {x y v} (ψ : TriangleClass (torus (range ∘ n.diagram.lower))
      (torus (range ∘ n.diagram.upper)) (torus (range ∘ pull e hd n'.diagram.upper)) x y v),
      P ψ → HasTriangleShift n.diagram.basepoint k ψ r)
    {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hF : IsTriangleCount e (pull e hd n'.diagram.upper) P F) : ShiftsDegree deg F r := by
  obtain ⟨θ, B, V, η, J₁, h, hθ, -, -, hJ⟩ := hF
  obtain ⟨J₂, hJ₂⟩ := hJ.exists_path
  obtain ⟨K, -, hK⟩ := FloerTheory.TriangleEdges.exists_family hJ₂
  intro q a hq hne
  refine hq.map_of_inducesOnHomology hK (fun x y m hm => ?_) h0 hl hne
  obtain ⟨u, v, ⟨p, σ, rfl, hy⟩, ψ, hψ, hμ, hm, -⟩ :=
    nonempty_of_ncard_ne_zero fun h => hm (by rw [h, Nat.cast_zero])
  rw [hdeg.1 n.diagram n'.diagram t t' e hd _ k x.1 y.1 θ p ψ r (0 - 2 * m) ht ht' x.2 y.2 hn he
    (fun _ _ => rfl) ?_ hT hθ ⟨0, m, (hμ 0).2 rfl, (hm m).2 rfl, rfl⟩ (hP ψ hψ), triangleDegree]
  · push_cast
    ring
  · rw [← hy]
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.trans (finCongr hd), rfl⟩

end FloerAnalysis.IsCobordismMap

end
