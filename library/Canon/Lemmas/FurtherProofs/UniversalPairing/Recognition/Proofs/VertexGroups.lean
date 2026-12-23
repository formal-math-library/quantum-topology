/-
Recognition of a manifold with boundary by the groups of its pieces.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Recognition.Proofs.Rigidity
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Assembly
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds

/-!
# Recognition by the groups of the pieces

Two irreducible three-manifolds have the same incompressible boundary, and their groups act on trees
of tori and map to a common group.  If the edges of the trees are matched there, and the groups of
the vertices are isomorphic relative to the edges and to the boundary, then the manifolds are
equivalent relative to the boundary.

## Main results

* `UniversalPairing.IsDartMatching.equiv`: the equivalence.
-/

open Set Function Metric MulAction BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S}

/-- **Recognition by the groups of the pieces.**  If isomorphisms of the groups of the vertices are
given by a matching of the edges, and respect the peripheral homomorphisms up to conjugation, then
the manifolds are equivalent relative to their boundary. -/
theorem IsDartMatching.equiv [Nonempty S.carrier] [ConnectedSpace A.carrier]
    [ConnectedSpace B.carrier] (hA : Manifold3.IsIrreducible A.carrier)
    (hB : Manifold3.IsIrreducible B.carrier)
    (hS : ∀ x : S.carrier,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {a₀ : A.carrier} {b₀ : B.carrier} {ι : Type*} {s : ι → S.carrier}
    (hs : ∀ x, ∃ k, x ∈ connectedComponent (s k))
    (hinj : ∀ k, Injective (FundamentalGroup.map (boundaryInclusion A) (s k)))
    (g : ∀ k, Path a₀ (boundaryInclusion A (s k))) (d : ∀ k, Path b₀ (boundaryInclusion B (s k)))
    {V V' P : Type*} [MulAction (FundamentalGroup A.carrier a₀) V]
    [MulAction (FundamentalGroup B.carrier b₀) V'] [Group P] {T : SimpleGraph V}
    {T' : SimpleGraph V'} (hT : IsTorusTree (FundamentalGroup A.carrier a₀) T)
    (hT' : IsTorusTree (FundamentalGroup B.carrier b₀) T')
    {i : FundamentalGroup A.carrier a₀ →* P} {j : FundamentalGroup B.carrier b₀ →* P}
    (hj : Injective j) {r : V × V → V' × V' → P → Prop} (h : IsDartMatching i j T T' r) (v : ι → V)
    (hv : ∀ k c, peripheral (boundaryInclusion A) (g k) c • v k = v k)
    (hφ : ∀ w, ∃ (w' : V') (φ : stabilizer (FundamentalGroup A.carrier a₀) w ≃*
        stabilizer (FundamentalGroup B.carrier b₀) w'), RespectsMatching i j T r φ ∧
      ∀ k x, x • v k = w → ∃ y, ∀ c (q : stabilizer (FundamentalGroup A.carrier a₀) w),
        q = x * peripheral (boundaryInclusion A) (g k) c * x⁻¹ →
        φ q = y * peripheral (boundaryInclusion B) (d k) c * y⁻¹) :
    A.Equiv B := by
  obtain ⟨Φ, hΦ⟩ := h.exists_mulEquiv_rel hj hT.isTree (fun x _ _ => hT.smul_adj x) hT.smul_ne
    hT.finite_edges hT'.isTree (fun x _ _ => hT'.smul_adj x)
    (fun k => peripheral (boundaryInclusion A) (g k))
    (fun k => peripheral (boundaryInclusion B) (d k)) v hv hφ
  choose y hy using hΦ
  choose d' hd' using fun k => exists_peripheral_eq_conj (boundaryInclusion B) (d k) (y k)
  exact Quotient.exact (classMk_eq_of_peripheral hA hB hS hs hinj g d' Φ fun k c =>
    (hy k c).trans (hd' k c).symm)

end UniversalPairing
