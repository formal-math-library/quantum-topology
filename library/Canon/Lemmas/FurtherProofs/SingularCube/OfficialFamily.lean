/-
The families of equations over the passages of a cube are the official ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FamiliesOff
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialClocks
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTerms

/-!
# The official families over passages

The passage between the links of two vertices of a cube of resolutions is isometric to the official
orbifold between these vertices.  A family of equations over the passage is carried to the official
family there.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isFamilyReading_official`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Metric SingularInstanton TranslationFamily
open FurtherProofs.InstantonKnot (Slab formMap)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics

open Orbifold OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem isManifold_cylinder : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × S3) := inferInstance

attribute [local instance] isManifold_cylinder

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {τ : parameterSpace (differing v u)}
  -- the family over the passage
  {Q : Family p.bundle (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  (hQ : ∀ l, p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ l) (Q.metric l))
  -- the official orbifold
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)]
  {T₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T₁}
  {j : p.part ≃ₜ ConeManifold D}
  (hj : (p.frame.stretch (Q.metric (pieceTimes huv.le τ))).IsIsometry T₁ j.toOpenPartialHomeomorph)
  (hjC : (p.frame.stretch (Q.metric (pieceTimes huv.le τ))).IsIdentification T₁
    (j.toOpenPartialHomeomorph.restr {x : p.part | x.1 ∈ changeSet Z}ᶜ))
  (hjΨ : ∀ x : p.part, j x = (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
    (pieceTimes huv.le τ) x.1, (Ψ x.1).2))
  -- the official family
  {Q' : Family F (Times (changes (embed (raise _ v)) (embed (raise _ u))))}
  (hQ' : ∀ l x, (Q'.metric l).toFun (j x) =
    ((Q.rebase (pieceTimes huv.le τ)).metric l).toFun x)
  {φ : P.Crossing → ℍ[ℝ] → ℝ} (hφ : IsPieceFunctions (pieceBall X) φ)
  (hφ' : ∀ i j, ∀ x ∈ pieceBall X j, ∀ᶠ y in 𝓝 x, φ i y = φ i x)
  {w : Set S3} {f₁ : R.ground.Space → ℍ[ℝ]}
  -- the slices of the vertices and their perturbations
  {S : ∀ v : P.Crossing → Fin 2, VertexSlice X (R.vertex (raise _ v)) v}
  {k : ∀ v : P.Crossing → Fin 2, (R.vertex (raise _ v)).Space → ℍ[ℝ]}
  (hS : ∀ v, (S v).IsLiftedBy w f₁ (R.homeo _) (χ v) (k v))
  {V : ∀ v : lastLinks P.numCrossings 5, TermSpace (R.slice (pictures v.1)).datum}
  {Φ : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
  (hV : ∀ v hv, (S v).HasTerms (V ⟨embed (raise _ v), hv⟩) (Φ v) (C v))
  {d : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairTerm P.numCrossings} {T T' : ℝ}
  (hd : ∀ v u, u < v → (d v u).IsFor T' v u) (hT : 4 * (r + 5) + 2 ≤ T)
  (hQd : p.HasCubeTerms
    (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) T V d Q)
  -- the isomorphism of the bundles
  {U U' : p.part → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : p.part → Matrix (Fin 4) (Fin 4) ℝ}
  {b : p.part → FormSpace} (hU : (p.bundle.stretch (Q.metric (pieceTimes huv.le τ))).IsBundleMap F
    j.toOpenPartialHomeomorph U B b) (hUU : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) U U' univ)
  (hB : ∀ x : p.part, x.1 ∉ changeSet Z → B x = 1)
  (hUn : ∀ (a : P.Crossing → Fin 2) (J : Set ℝ),
    (∀ x : p.part, (j x : ℝ × S3).1 ∈ J → x.1 ∈ stillRegion Z.ball (embed (raise _ a))) →
    ∃ n : ℝ × (R.vertex (raise _ a)).Space → ℍ[ℝ],
      ContinuousOn n (J ×ˢ {y | (S a).point y ∈ (X.ball a).arcLink.complement}) ∧
      ∀ x : p.part, ∀ t ∈ J, ∀ y, (S a).point y ∈ (X.ball a).arcLink.complement →
        j x = (t, χ a (R.homeo _ y)) → ‖n (t, y)‖ = 1 ∧ ∀ q,
          U' x (((S a).turn y).symm q) = n (t, y) * q * (n (t, y))⁻¹)
  (hQt : ∀ l A, F.IsConnection A → ∀ x, (Q.rebase (pieceTimes huv.le τ)).term l (fun y =>
      formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y)) + b y) x =
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (Q'.term l A (j x)))

include h hβ hG hr hf hK hKm hQ hjΨ hS hV hd hT hQd hU hUU hB hUn hQt hj hjC hQ' hφ hφ'

/-- **The family over a passage is the official one** near the parameter `τ`. -/
theorem isFamilyReading_official : IsFamilyReading (pairSlices X huv) (pairMetrics X huv)
    (staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u
      (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u))
    φ τ (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (pieceTimes huv.le) Q'
    fun l q => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l (j.symm q).1 := by
  refine ⟨isTrivialisation_pair X hφ huv τ, fun hx => .of_forall fun _ =>
      pairMetrics_add X hφ huv τ _ hx, fun x => ?_, contMDiff_time hr hf hK huv hj, fun x => ?_,
    .of_forall fun l => h.isClock_time hβ hr hf hK huv hQ
      (fun l x hx => hK.toFun_eq_one hf (hQ l) hx) hj hjC hjΨ hQ' l,
    .of_forall fun x => h.moves_or_static hβ hG hr hf hK huv hQ hjΨ hφ hφ' x, fun t₀ => ?_⟩
  · have h1 := hjΨ (j.symm x)
    rw [j.apply_symm_apply] at h1
    exact (congrArg Prod.fst h1).symm
  · obtain ⟨x, rfl⟩ := j.surjective x
    exact (hQ' _ x).trans (MetricFrame.Stretch.relative_toFun_eq_one _ _ rfl)
  · obtain h1 | ⟨N, V, g₁, A₀, m, ρ, c, u₁, U₁, b₁, f₂, Y, h1⟩ :=
      h.isStaticTerm_time hβ hG hr hf hK hKm huv hQ hjΨ hS hV hd hT hQd hU hUU hB hUn hQt t₀
    exacts [.inl h1, .inr ⟨N, V, g₁, A₀, m, ρ, c, u₁, U₁, b₁, f₂, Y, h1⟩]

end FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics
