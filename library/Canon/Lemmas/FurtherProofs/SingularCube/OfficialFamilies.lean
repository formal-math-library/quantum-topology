/-
The official families of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.ExistsOfficialSystem
import Canon.Lemmas.FurtherProofs.SingularCube.ExistsSigns
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialNumbers
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationComplex

/-!
# The official families of a cube of resolutions

The data of a cube of resolutions give maps between the chain groups of its vertices.  They count
the solutions of families of equations between the walls of the last links in the orbifold of all
changes.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isOfficialSystem`: **these
  families.**
-/

open Manifold Metric Set SingularInstanton TranslationFamily
open scoped ContDiff Manifold Quaternion
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem isManifold_sphere : IsManifold (𝓡 3) ∞ S3 := inferInstance

attribute [local instance] isManifold_sphere

private theorem isManifold_cylinder : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × S3) := inferInstance

attribute [local instance] isManifold_cylinder

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {Ψ : (ℝ × S3) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × S3)}
  {χ : (P.Crossing → Fin 2) → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {w : Set S3} {f₀ : R.ground.Space → ℍ[ℝ]}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch}
  [i : MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [j : BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {S : ∀ v, VertexSlice X (R.vertex (raise _ v)) v}
  {g₀ : ∀ v, (R.vertex (raise _ v)).Space → ℍ[ℝ]}

/-- **The official families** between the walls of the last links. -/
theorem SaddleCube.Realization.HasMetrics.exists_isOfficialSystem (h : R.HasMetrics X Ψ χ)
    (hf₁ : R.ground.IsMarkedBy w f₀) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    (hS : ∀ v, (S v).IsLiftedBy w f₀ (R.homeo _) (χ v) (g₀ v)) (hβ : Z.IsBaseClock β)
    (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
      G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
    (hr : 5 ≤ r) (hf : L.IsNeckClock g f) (hL : 3 ≤ L.lower) (hL' : L.upper + 3 ≤ 2 * r)
    (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
    (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
      ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2)) :
    ∃ (p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u))
      (a : ∀ ⦃v z u : lastLinks P.numCrossings 5⦄ (h : u < z) (h' : z < v),
        (p (h.trans h')).Neck (p h') (p h)) (Q c m κ : _),
      IsOfficialSystem X (S := fun v => R.slice (pictures v)) L a Q c m κ ∧
        AreOfficialMaps X m := by
  have hr₀ : 0 < r := by linarith
  have hKp (v : lastLinks P.numCrossings 5) (p : ℝ × S3) :
      (K v).place p = 4 * (r + 4) * (p.1 - (R.withSteps hs).graph v.1 p.2) :=
    congrFun (hK.place_eq v) p
  -- the passages with their orientations, and the necks
  have h1 (v u : lastLinks P.numCrossings 5) (huv : u < v) : Nonempty (Passage (K v) (K u)) :=
    @SaddleCube.Realization.nonempty_passage _ _ _ (R.withSteps hs) c₀ i j _ _ r hr₀ _ _ huv _ _
      (hKp v) (hKp u) (hK.areApart huv)
  have h2 := h.exists_areDataSigns hr₀ hK hS hKm fun v u huv => (h1 v u huv).some
  obtain ⟨Ω, D, c, p, hD⟩ := h2
  have h3 (v z u : lastLinks P.numCrossings 5) (h₁ : u < z) (h₂ : z < v) :
      Nonempty ((p (h₁.trans h₂)).Neck (p h₂) (p h₁)) :=
    (p _).nonempty_neck (p h₂) (p h₁) hr₀ (hK.areApart h₂) (hK.areApart h₁)
  let a ⦃v z u : lastLinks P.numCrossings 5⦄ (h₁ : u < z) (h₂ : z < v) := (h3 v z u h₁ h₂).some
  -- functions which move the pieces
  have h4 := exists_isPieceFunctions X
  obtain ⟨φ, hφ, hφc, hφ'⟩ := h4
  -- the perturbations of the vertices and of the edges
  have h5 := exists_edgeTerms S
  obtain ⟨V₀, Φ, C, x, y, hV₀, hxy⟩ := h5
  let W (s : lastLinks P.numCrossings 5) : Type := TermSpace (R.slice (pictures s.1)).datum
  have h6 : ∃ V : ∀ s, W s, ∀ s, (S s).HasTerms (V (lastLink s)) (Φ s) (C s) :=
    ⟨Equiv.piCongrLeft W lastEquiv V₀, fun s => (congrArg (fun V => (S s).HasTerms V (Φ s) (C s))
      (Equiv.piCongrLeft_apply_apply W lastEquiv V₀ s)).mpr (hV₀ s)⟩
  obtain ⟨V, hV⟩ := h6
  have h7 := FurtherProofs.SingularCube.exists_isOfficialSystem
    (H := fun v => R.slice (pictures v)) (S := S) (R := 4 * (r + 5) + 2) (V := V) (p := p) (a := a)
    (c := c) hK hf (ConeManifold.isLocallyDouble (D := R.equations.surface Z.isSaddleCube 5)) hr hL
    hL' (fun v z u h₁ h₂ => hD.isSign_one h₁ h₂ _ L)
    (fun v => (hD.isSignedBy v).map_differential) hφ hφc (by linarith)
    (fun s => (hV s).isPerturbationSpace) hxy
    (fun R' d hd v u hvu Q hQ hQd hQi hQc τ => (h.exists_pairMember hf₁ hw hβ hG hr₀ hf hK hKm hS
      hV hd le_rfl hvu hQ hQd hQi hQc hφ hφ'
        (isPartition_completion (differing_nonempty hvu) hφ hφc) τ).nonempty)
    (fun R' d hd Q hQ hQd hQi hQc hFe => h.exists_numbers hf₁ hw hβ hG hr₀ hf hK hKm hS hV hd
      le_rfl hD hQ hQd hQi hQc hFe hφ hφc hφ')
  obtain ⟨Q, m, κ, h8⟩ := h7
  exact ⟨p, a, Q, c, m, κ, h8⟩

end FurtherProofs.SingularCube
