/-
The official singular connections between two vertices of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FamiliesOff
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallTimes
import Canon.Lemmas.FurtherProofs.SingularCube.MemberSigns
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialBundle
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialClocks
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialFamily
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialIsomorphism
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSystem
import Canon.Lemmas.FurtherProofs.SingularCube.PairEnds

/-!
# The official singular connections of a passage

Between two vertices of a cube of resolutions the official singular connections, with their
equations, are those over the passage between the links of the vertices.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_pairMember`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Metric SingularInstanton TranslationFamily
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem isManifold_cylinder : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × S3) := inferInstance

attribute [local instance] isManifold_cylinder

/-- The smooth maximum of the times of the changes is the last time. -/
private theorem softMax_changes_raise {N : ℕ} {v u : Fin N → Fin 2} (h : u < v)
    (l : Fin N × Fin 5 → ℝ) : softMax (changes (embed (raise _ v)) (embed (raise _ u))) l =
      lastTime (differing v u) (lastPieces l) := by
  have h1 := softMax_changes (lastLink v).2 (lastLink_lt.2 h) l
  rwa [resolution_lastLink, resolution_lastLink] at h1

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {w : Set S3} {f₁ : R.ground.Space → ℍ[ℝ]}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch}
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}

variable [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]

/-- The ends of a passage in the official orbifold. -/
private theorem SaddleCube.Realization.HasMetrics.apply_ends (h : R.HasMetrics X Ψ χ)
    (hr : 0 < r) (hf : L.IsNeckClock g f)
    (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
    (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
      ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    {v u : P.Crossing → Fin 2} (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
    {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
    {τ : parameterSpace (differing v u)}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {j : p.part → ConeManifold D} (hjΨ : ∀ x : p.part, j x = (officialTime Ψ β g f
      ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1, (Ψ x.1).2)) :
    (∀ t y, t < 0 → j ((p.ends.endAt (.inl ())).map (t, y)) =
      (-lastTime (differing v u) (-τ) + (t - 9 / 8), χ v (R.homeo _ y))) ∧
    ∀ t y, 0 < t → j ((p.ends.endAt (.inr ())).map (t, y)) =
      (lastTime (differing v u) τ + 1 + (t + 9 / 8), χ u (R.homeo _ y)) := by
  have h0 : lastPieces (pieceTimes huv.le τ).1 = τ.1 := by
    funext i
    show (if (0 : Fin 5) = 0 then τ.1 i else 0) = τ.1 i
    exact if_pos rfl
  have h0' : lastPieces (-(pieceTimes huv.le τ).1) = -τ.1 := by
    funext i
    exact congrArg Neg.neg (congrFun h0 i)
  refine ⟨fun t y ht => ?_, fun t y ht => ?_⟩
  · obtain ⟨h1, h2⟩ := h.officialTime_inl hr hf hK huv (pieceTimes huv.le τ) hKm (p := p)
      (z := (t, y)) ht
    refine (hjΨ _).trans (Prod.ext (h1.trans ?_) h2)
    rw [softMax_changes_raise huv, h0']
    ring
  · obtain ⟨h1, h2⟩ := h.officialTime_inr hr hf hK huv (pieceTimes huv.le τ) hKm (p := p)
      (z := (t, y)) ht
    refine (hjΨ _).trans (Prod.ext (h1.trans ?_) h2)
    rw [softMax_changes_raise huv, h0]
    ring

/-- **The official singular connections of a passage.** -/
theorem SaddleCube.Realization.HasMetrics.exists_pairMember (h : R.HasMetrics X Ψ χ)
    (hf₁ : R.ground.IsMarkedBy w f₁) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    (hβ : Z.IsBaseClock β)
    (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
      G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
    (hr : 0 < r) (hf : L.IsNeckClock g f)
    (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
    (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
      ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    -- the slices of the vertices and their perturbations
    {S : ∀ v : P.Crossing → Fin 2, VertexSlice X (R.vertex (raise _ v)) v}
    {k : ∀ v : P.Crossing → Fin 2, (R.vertex (raise _ v)).Space → ℍ[ℝ]}
    (hS : ∀ v, (S v).IsLiftedBy w f₁ (R.homeo _) (χ v) (k v))
    {V : ∀ v : lastLinks P.numCrossings 5, TermSpace (R.slice (pictures v.1)).datum}
    {Φ : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
    (hV : ∀ v, (S v).HasTerms (V (lastLink v)) (Φ v) (C v))
    {d : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairTerm P.numCrossings} {T T' : ℝ}
    (hd : ∀ v u, u < v → (d v u).IsFor T' v u) (hT : 4 * (r + 5) + 2 ≤ T)
    -- the passage and the family
    {v u : P.Crossing → Fin 2} (huv : u < v) {p : Passage (K (lastLink v)) (K (lastLink u))}
    {Q : Family p.bundle (Times (changes (lastLink v).1 (lastLink u).1))}
    (hQ : ∀ l, p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
      (cubeClock β f ((R.withSteps hs).place r) _ _ l) (Q.metric l))
    (hQd : p.HasCubeTerms
      (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (S := fun v => R.slice (pictures v)) T V d Q)
    (hQi : Q.IsIn p.ends p.late (p.dataOff (⋃ v, (K v).core)ᶜ))
    (hQc : Q.IsCylindricalAfter p.ends 3)
    -- the functions of the pieces
    {φ ψ : P.Crossing → ℍ[ℝ] → ℝ} (hφ : IsPieceFunctions (pieceBall X) φ)
    (hφ' : ∀ i j, ∀ x ∈ pieceBall X j, ∀ᶠ y in 𝓝 x, φ i y = φ i x)
    (hψ : IsPartition (pieceBall X) (differing v u) ψ) (τ : parameterSpace (differing v u)) :
    ∃ m : PairMember (S v) (S u) huv
      (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u) φ ψ p.ends Q τ,
        m.LiesOver fun x => (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
          (pieceTimes huv.le τ) x.1, (Ψ x.1).2) := by
  let l₀ := pieceTimes huv.le τ
  have h₁ := h.exists_official hβ hG hr hf hK hKm huv (hQ l₀) hψ (hS v) (hS u)
  obtain ⟨D, T₁, F, Y, j, hD, hF, hY₁, hY₀, hj, hjC, hjΨ⟩ := h₁
  have h₂ := h.exists_isCovered_official hr hf hK hKm huv hf₁ hw hψ hS Y hD hF hY₁ hY₀ hj hjΨ
  obtain ⟨U, m, c, hmul, hU, hU₁, hm, hU₀, hUn⟩ := h₂
  let _ : MeasurableSpace (ConeManifold D) := borel _
  have _ : BorelSpace (ConeManifold D) := ⟨rfl⟩
  have h₃ := h.apply_ends hr hf hK hKm huv hjΨ
  -- the walls and the changes
  have hO : IsOpen (⋃ a, (K a).core)ᶜ :=
    (isClosed_iUnion_of_finite fun a => (K a).isCompact_core.isClosed).isOpen_compl
  have hOt : ∀ x : p.part, x.1 ∈ (⋃ a, (K a).core)ᶜ → p.ends.time x ≤ 0 := fun x hx =>
    p.time_le_zero hr.le (fun x hx => Sum.rec (fun _ h => hx (mem_iUnion_of_mem _ h))
      fun _ h => hx (mem_iUnion_of_mem _ h)) hx
  have hC : changeSet Z ⊆ (⋃ a, (K a).core)ᶜ := fun x hx h => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact notMem_core_of_mem_changeSet hr hK hx a ha
  have h₄ := p.livesOn_of_isIn hOt hQi
  have h₅ :=
    exists_vertexFamily p.ends Y (r := max c 0) (by norm_num : (0 : ℝ) ≤ 9 / 8)
      (by norm_num : (0 : ℝ) ≤ 3) hQc l₀ (fun l x hx => h₄.2.2 l x (.inr hx))
      (fun l x => (hQ l₀).isStraight_relative (hQ l) x) hj
      (p.isCompact_preimage hOt isClosed_changeSet hC) hjC
      (fun t y ht => (h₃.1 t y ht).trans (hY₁ (t - 9 / 8) y (by linarith)).symm)
      (fun t y ht => (h₃.2 t y ht).trans (hY₀ (t + 9 / 8) y (by linarith)).symm) hmul hU
      (fun t y ht hy => hU₁ t y (by linarith [le_max_left c 0])
        ((p.ends.endAt (.inl ())).lift_mem_regular_of (by
          show 0 < -1 * t
          linarith [le_max_right c 0]) hy)) hm
      (fun t y ht hy => hU₀ t y (by linarith [le_max_left c 0])
        ((p.ends.endAt (.inr ())).lift_mem_regular_of (by
          show 0 < 1 * t
          linarith [le_max_right c 0]) hy)) (hO.preimage continuous_subtype_val)
      (fun x hx => hC hx) (fun x hx => hOt x (hC hx)) h₄.1 h₄.2.1
      fun x hx l => h₄.2.2 l x (.inl hx)
  obtain ⟨V', B, b, Q', e, hB, hB₁, hV', hQ'c, hQ'm, hQ't, hfield, hsigns⟩ := h₅
  exact ⟨{
    cone := D
    frame := T₁
    bundle := F
    ends := Y
    matrix := fun t x => orthonormalMatrix (pairMetrics X huv τ t x)
    family := Q'
    time := fun l q => officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ l (j.symm q).1
    iso := e
    isStructureOf := hD
    isCobordism := hF
    isReadAt₁ := isReadAt_inl hF fun p hp => (congrArg
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (hY₁ p.1 p.2 hp)).trans
        (Prod.ext (add_comm _ _) ((hS v).point_eq p.2).symm)
    isReadAt₀ := isReadAt_inr hF fun p hp => (congrArg
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) (hY₀ p.1 p.2 hp)).trans
        (Prod.ext (add_comm _ _) ((hS u).point_eq p.2).symm)
    isCylindrical := hQ'c
    isFamilyReading := h.isFamilyReading_official hβ hG hr hf hK hKm huv hQ hj hjC hjΨ hQ'm hφ hφ'
      hS (fun v _ => hV v) hd hT hQd hB (fun y hy _ => hV' _ (lift_mem_regular_iff.2 hy)) hB₁ hUn
        hQ't
    field_mem_iff := hfield
    exists_isTurned := fun hσ => (hsigns hσ).imp fun _ h => ⟨h.1, h.2.1⟩ }, j, V', B, b, hjΨ, hj,
    hB, fun hσ => (hsigns hσ).imp fun _ h => h.2⟩

end FurtherProofs.SingularCube
