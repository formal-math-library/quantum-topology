/-
The complex of all changes with the official maps, from families over another orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedSystems
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialSystem

/-!
# The complex of all changes from copied families

The official maps between the resolutions are the numbers of solutions of families of equations over
an orbifold with walls along the last links only.  The orbifold of all changes contains a copy of
it.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isComplexOf_of_isReplica`: the complex
  of all changes with the official maps.
-/

open scoped Manifold Quaternion ContDiff Topology
open Function Manifold Metric Set
open FurtherProofs.InstantonKnot (Slab lastSign productSign frameSign)
open SingularInstanton (ResolutionCubeData FloerChain floerDifferential cobordismChainMap differing
  IsCubeComplexOf TranslationFamily.quotientSign le_update_one)
open GaugeAnalysis.CubePages (lt_update)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings}

/-- Two signs `κ` and `κ'` of a map whose matrix has changed by the sign `e`. -/
private theorem smul_ofMatrix_eq {G G' : Type*} [Finite G'] {A B : G → G' → ℤ} {e κ κ' : ℤˣ}
    (h : ∀ x y, A x y = e * B x y) (hκ : κ' = κ * e) (a b : ℤ) (c : G →₀ ℤ) :
    (κ * a * b : ℤ) • ofMatrix B c = (κ' * a * b : ℤ) • ofMatrix A c := by
  have h1 : ofMatrix A = (e : ℤ) • ofMatrix B := by
    refine Finsupp.addHom_ext fun x n => Finsupp.ext fun y => ?_
    rw [AddMonoidHom.smul_apply, Finsupp.smul_apply]
    simp [ofMatrix, h, mul_left_comm]
  rw [h1, hκ, AddMonoidHom.smul_apply, smul_smul, Units.val_mul]
  congr 1
  linear_combination -(κ * a * b : ℤ) * Int.units_coe_mul_self e

/-- **The complex of all changes with the official maps** exists, if these are the numbers of
solutions of families between copies of the walls of the last links. -/
theorem SaddleCube.Realization.exists_isComplexOf_of_isReplica {R : Z.Realization 5}
    {X : ResolutionCubeData P o}
    {c : ∀ v : P.Crossing → Fin 2, FloerChain (X.aux v) (X.field v) ≃+ (R.vertex (raise _ v)).Chain}
    {m : ∀ v u : P.Crossing → Fin 2, u < v →
      FloerChain (X.aux v) (X.field v) →+ FloerChain (X.aux u) (X.field u)}
    {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
    [μ : MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
    [hμ : BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) 4} {F : QuaternionBundle T}
    {r b : ℝ} (h : Nonempty (R.vertex 0).Generator)
    {U : Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hT : (R.frame.remodel c₀).IsPositive T (.refl _)) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (R.bundle.remodel c₀).IsCovered F.toMetricBundle (.refl _) U)
    {K : ∀ v : P.Crossing → Fin 6, Wall F (R.slice (pictures v)).datum r}
    (hUK : ∀ v, ∀ x ∈ (K v).core, U x = .refl ℝ ℍ[ℝ])
    (hK : ∀ v (p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (K v).place p = 4 * (r + 4) * (p.1 - R.graph v p.2))
    (hK' : ∀ v (p : ℝ × (R.slice (pictures v)).Space), (K v).map p =
      (R.graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    {H : P.Crossing × Fin 4 → FloerSlice} {J : ∀ z, Wall F (H z).datum r} {Y : CubeParts K J}
    {V : ∀ z, Family (Y.inside z).bundle Unit} {L : Slab r}
    (hb : 3 + 14 * ((P.numCrossings : ℝ) + 1) ≤ b) (hL : b + 7 ≤ L.lower) (hr : L.upper + 2 ≤ r)
    (hV : ∀ z, (Y.inside z).IsComplete (V z) 7)
    (hV' : ∀ z, (V z).HasDimensionsAlong (Y.inside z).ends ⊤ 1)
    (hS : ∀ ⦃z z' v w w' u⦄ (h : IsTriple z z' v w w' u), ∃ (P : Family (Y.passage h.lt).bundle ℝ)
      (hP : WallPart.IsSweep (Y.pairNeck h.happenBetween_first) (Y.pairNeck h.happenBetween_last) L
        (V z) (V z') P b), IsHomologyIso (R.slice (pictures v)).boundary
          (R.slice (pictures u)).boundary (ofMatrix fun x y =>
            (Y.passage h.lt).signs.number hP.isAlmostComplete.isIn.toIsOver univ
              (limits (fun _ => x) fun _ => y)))
    -- the official families over another orbifold
    {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
    {F₀ : QuaternionBundle T₀} {w : ∀ v : lastLinks P.numCrossings 5,
      Wall F₀ (R.slice (pictures v.1)).datum r}
    {p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (w v) (w u)}
    {a : ∀ ⦃v z u : lastLinks P.numCrossings 5⦄ (h : u < z) (h' : z < v),
      (p (h.trans h')).Neck (p h') (p h)}
    {E : ∀ ⦃v u : lastLinks P.numCrossings 5⦄ (h : u < v),
      Family (p h).bundle (Times (changes v.1 u.1))}
    {κ : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → ℤˣ}
    (hE : IsOfficialSystem X (S := fun v => R.slice (pictures v)) L a E c m κ)
    {i : OpenPartialHomeomorph
      (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) M}
    {U' : Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {C : Set (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))} {G' : T.Stretch}
    (hC : F.IsReplica F₀ i U' C G') (hw : ∀ v : lastLinks P.numCrossings 5,
      (K v.1).IsReplica (w v) i C) (hs : ∀ x, x ∈ i.source) (ht : ∀ x, x ∈ i.target) :
    ∃ f c, R.IsComplexOf X f c m := by
  classical
  have hN : (0 : ℝ) ≤ P.numCrossings := Nat.cast_nonneg _
  have hL' := L.lt
  obtain ⟨G, hG, e, he, he'⟩ := CubeParts.exists_isSystem (Y := Y) (B := lastLinks P.numCrossings 5)
    (fun v u h hv k => (Fin.le_def.1 (h k)).trans (hv k)) (fun v hv => hv) hC hw
    (fun _ _ _ _ _ => hs _) (fun _ _ _ _ _ => ht _)
    (ConeManifold.isLocallyDouble (D := R.equations.surface Z.isSaddleCube 5))
    (isClosed_iUnion_of_finite fun v => (w v).isCompact_core.isClosed).isOpen_compl
    (fun x hx h => by
      obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hw v).disjoint_core hx (((hw v).mem_core_iff (hs x)).1 hv))
    (fun x hx v hv => hx (mem_iUnion_of_mem v hv)) le_rfl (by linarith) (by linarith) (by linarith)
    hE.isIn (fun v u h => (hE.isComplete h).isCylindricalAfter)
    (fun v u h => (hE.isComplete h).isComplete.isRegularTo) (by linarith) hE.exists_isJoinedAlong
  let e₀ {v u : P.Crossing → Fin 2} (h : u < v) : ℤˣ := e (lastLink_lt.2 h)
  let κ' (v u : P.Crossing → Fin 2) : ℤˣ := if h : u < v then κ v u * e₀ h else 1
  have hκ' {v u : P.Crossing → Fin 2} (h : u < v) : κ' v u = κ v u * e₀ h := dif_pos h
  refine R.exists_isComplexOf (κ := κ') h hT hU hF hUK hK hK' hG (fun v => (lastLink v).2)
    (by norm_num) hb hL hr hV hV' hS (fun v z u h h' => ?_) hE.map_differential
    (fun v u h d hd x => ?_) hE.edge_eq
  · have h1 := embed_raise_lt.1 h
    have h2 := embed_raise_lt.1 h'
    obtain ⟨χ, hχ, h3⟩ := hE.exists_isSign h1 h2
    refine ⟨e₀ (h1.trans h2) * e₀ h1 * e₀ h2 * χ, he' (v := lastLink v) (z := lastLink z)
      (u := lastLink u) h h' (fun _ => χ) hχ, ?_⟩
    rw [hκ' h1, hκ' h2, hκ' (h1.trans h2)]
    push_cast
    linear_combination (e₀ (h1.trans h2) * e₀ h1 * e₀ h2 : ℤ) * h3
  · exact (hE.map_apply h d hd x).trans
      (smul_ofMatrix_eq (he (lastLink_lt.2 h) (hE.isComplete _)) (hκ' h) _ _ _)

end FurtherProofs.SingularCube
