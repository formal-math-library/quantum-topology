/-
Lemmas only: the triangles of each multiplicity between generators with antichains of domains.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.TriangleAntichain

/-!
# Levels from antichains of domains

A diagram that is admissible for one `Spinᶜ` structure only controls the classes between its
generators: two classes of one index and one multiplicity at the basepoints whose domains are
comparable have one domain.  On sets closed under classes of discs this leaves finitely many discs
and triangles of each multiplicity, so the signed counts obey the Leibniz rule there (Ozsváth and
Szabó, Lemma 4.12 and Theorem 8.12).

## Main results

* `FloerTheory.TriangleLevels.signedLeibniz_of_antichain`: the Leibniz rule.
* `FloerTheory.TriangleLevels.convolve_signedTriangles_comm_of_antichain`: the chain map.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FarFloer.ContactIndependence (TriangleOrientation)
open FloerAnalysis.FlavourLevels (HasDomainAntichain IsClassClosed)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerTheory.TriangleLevels

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1) (m : Fin D.k)

include hij hjl hil hp hp' hJij hJjl hJil hK hk

variable {Gab : Set (D.Generator i j)} {Gbc : Set (D.Generator j l)} {Gac : Set (D.Generator i l)}
  (hab : HasDomainAntichain (D.pair i j hij) Gab) (hab' : IsClassClosed (D.pair i j hij) Gab)
  (hbc : HasDomainAntichain (D.pair j l hjl) Gbc) (hbc' : IsClassClosed (D.pair j l hjl) Gbc)
  (hac : HasDomainAntichain (D.pair i l hil) Gac) (hac' : IsClassClosed (D.pair i l hil) Gac)
  (hanti : ∀ x ∈ Gab, ∀ y ∈ Gbc, ∀ v ∈ Gac, HasTriangleAntichain ∅ x y v)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  (hx : x ∈ Gab) (hy : y ∈ Gbc) (hv : v ∈ Gac)

include hab hab' hbc hbc' hac hac' hanti hx hy hv

variable {oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation {P | (Δ.pairData j l hjl).IsPath P}
    (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)} (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G)
  (hK𝒦 : K ∈ 𝒦)

include hK𝒦

/-- **The signed Leibniz rule between sets with antichains**, with no admissibility of the
diagram. -/
theorem signedLeibniz_of_antichain (n : ℤ) :
    FlavourLevels.convolve (signedDiscs oab (J i j) (D.w m))
        (fun x' v => signedTriangles o K (D.w m) x' y v) x v n +
      (-1) ^ (o.degree x).val * FlavourLevels.convolve (signedDiscs obc (J j l) (D.w m))
        (fun y' v => signedTriangles o K (D.w m) x y' v) y v n =
      FlavourLevels.convolve (fun x v' => signedTriangles o K (D.w m) x y v')
        (signedDiscs oac (J i l) (D.w m)) x v n :=
  signedLeibniz_of_levelEndsAt Δ hij hjl hil hp hp' hJij hJjl hJil hK hk m o hK𝒦
    (levelEndsAt_of_antichain Δ hij hjl hil hp hp' hJij hJjl hJil hK hk m hab hab' hbc hbc' hac
      hac' hanti hx hy hv) n

/-- **Against a cycle of the set the signed triangles are a chain map**, with no admissibility of
the diagram. -/
theorem convolve_signedTriangles_comm_of_antichain
    (hθ : ∀ (y' : D.Generator j l) k, signedDiscs obc (J j l) (D.w m) y y' k = 0) (n : ℤ) :
    FlavourLevels.convolve (signedDiscs oab (J i j) (D.w m))
        (fun x' v => signedTriangles o K (D.w m) x' y v) x v n =
      FlavourLevels.convolve (fun x v' => signedTriangles o K (D.w m) x y v')
        (signedDiscs oac (J i l) (D.w m)) x v n := by
  rw [← signedLeibniz_of_antichain Δ hij hjl hil hp hp' hJij hJjl hJil hK hk m hab hab' hbc hbc'
    hac hac' hanti hx hy hv o hK𝒦 n]
  simp [FlavourLevels.convolve, hθ]

end FloerTheory.TriangleLevels

end
