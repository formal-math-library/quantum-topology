import Canon.Lemmas.LieSuper.VogelCharacter

/-!
# The character of Vogel's algebra multiplies the weight systems

Vogel's algebra `Λ` acts on the closed Jacobi diagrams whose graph is connected, by insertion at a
trivalent vertex. For a simple metrized Lie superalgebra `g` the weight system of every
representation takes on `u · D` the value of the character of `g` at `u` times its value on `D`.

## Main results

* `LieSuperalgebraB.weightSystem_vertexAct_of_isSimple`: `w (u · D) = χ_g(u) * w D`.
* `LieSuperalgebraB.vogelCharacter_eq_iff_tripod`: `χ_g(u)` is the scalar by which the tensor of
  `u` is a multiple of the tensor of the tripod.
-/

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram TangleDiagram

variable {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2}
  {ρ : L →ₗ[K] Matrix κ κ K}

/-- The weight system of a representation on connected graphs on the legs of a closed diagram is
a linear form of the tensor of the graph, whose factors are taken in the order of the legs on the
Wilson loop. -/
theorem exists_linearMap_weightSystem_ofGraph (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (hρ : g.IsRepresentation ε ρ) (D : TangleDiagram Unit) [Nonempty D.L] :
    ∃ Φ : ((Fin (D.legs ()).length → ι) → K) →ₗ[K] K, ∀ x ∈ connSubmodule ℚ D.L,
      g.weightSystem ℚ B ε ρ (TangleSpace.ofGraph (fun _ => SiteKind.circle) D x) =
        Φ (g.diagramTensor ℚ B b _ (Space.relabelLegs ℚ D.legIndex x)) := by
  refine ⟨∑ a, Matrix.supertrace ε (List.ofFn fun i => ρ (b.basis (a i))).prod •
    LinearMap.proj a, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, G, hG, rfl⟩ := hx
    have hl : G.LegLinked := fun v => ⟨Classical.arbitrary D.L, hG.2 _ _⟩
    rw [← Diagram.cls_fin (R := ℚ), TangleSpace.ofGraph_cls _ D G hl,
      weightSystem_of ℚ h b hρ (D.withGraph G hl) (Equiv.refl (Fin n)), Diagram.cls_fin,
      Space.relabelLegs_of, diagramTensor_of_isMetrized ℚ h]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    unfold closedValue
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_comm]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, map_smul, hx, LinearMap.map_smul_of_tower]

variable [IsAlgClosed K]

/-- **The character multiplies the weight systems.** Let `D` be a closed Jacobi diagram whose
graph is connected and `v` a trivalent vertex of `D`. For a simple metrized Lie superalgebra of
finite dimension over an algebraically closed field, the weight system of every representation
takes on `u · D`, the element `u` of `Λ` put in place of `v`, the value of the character at `u`
times its value on `D`. -/
theorem weightSystem_vertexAct_of_isSimple [FiniteDimensional K L] (h : g.IsMetrized B)
    (hs : g.IsSimple) (hρ : g.IsRepresentation ε ρ) (u : Lambda) (D : TangleDiagram Unit)
    (hD : D.graph.Connected) (v : D.V) :
    g.weightSystem ℚ B ε ρ (D.vertexAct v u) =
      g.vogelCharacter B u * g.weightSystem ℚ B ε ρ (TangleSpace.of ℚ _ D) := by
  obtain ⟨d, ⟨w⟩⟩ := nonempty_homogeneousBasis g
  have : Nonempty D.L := ⟨(D.linked_leg v).choose⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_weightSystem_ofGraph h w hρ D
  have h1 : TangleSpace.of ℚ (fun _ => SiteKind.circle) D =
      TangleSpace.ofGraph _ D (D.graph.cls ℚ) := (TangleSpace.ofGraph_cls _ D _ D.linked_leg).symm
  have h2 : D.vertexAct (κ := fun _ => SiteKind.circle) v u =
      TangleSpace.ofGraph _ D (Lambda.act D.L u (D.graph.cls ℚ)) := by
    rw [Lambda.act_cls u D.graph hD v]
    rfl
  have hm : D.graph.cls ℚ ∈ connSubmodule ℚ D.L :=
    Submodule.subset_span ⟨_, _, hD.relabel _, rfl⟩
  rw [h1, h2, hΦ _ (Lambda.act_mem_conn u _), hΦ _ hm, Lambda.relabelLegs_act,
    Space.relabelLegs_cls, Diagram.cls,
    diagramTensor_act_eq_vogelCharacter_smul_of_isSimple h hs w u _ _ _
      ((hD.relabelLegs _).relabel _) (Fintype.card_pos_iff.mpr ⟨v⟩), map_smul, smul_eq_mul]

/-- For a simple metrized Lie superalgebra over an algebraically closed field, in every
homogeneous basis, the value of the character at an element `u` of `Λ` is the scalar `c` for which
the tensor of `u` with three factors is `c` times the tensor of the tripod. -/
theorem vogelCharacter_eq_iff_tripod (h : g.IsMetrized B) (hs : g.IsSimple)
    (b : g.HomogeneousBasis ι) {u : Lambda} {c : K} :
    g.vogelCharacter B u = c ↔ g.diagramTensor ℚ B b 3 (Lambda.val u) =
      c • g.diagramTensor ℚ B b 3 (Diagram.tripod.cls ℚ) := by
  refine ⟨?_, vogelCharacter_eq_of_tripod h hs.1 b⟩
  rintro rfl
  obtain ⟨c, hc⟩ := exists_diagramTensor_val_eq_smul_tripod_of_isSimple h hs b u
  rw [vogelCharacter_eq_of_tripod h hs.1 b hc, hc]

end LieSuperalgebraB
