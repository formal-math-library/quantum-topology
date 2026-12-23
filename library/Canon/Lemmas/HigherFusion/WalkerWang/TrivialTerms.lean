/-
The terms of the Walker–Wang model of the trivial theory.
-/
import Canon.HigherFusion.WalkerWang.HalfSpace
import Canon.Lemmas.FusionTheory.Examples
import Canon.Lemmas.HigherFusion.WalkerWang.BasisState
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.GaugeShift
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Column

/-!
# The terms of the trivial theory

The trivial theory has one state at each site. With exchange one every string is the identity,
so every vertex term and every plaquette term is the unit.

## Main results

* `HigherFusion.WalkerWang.exists_braiding_trivial_one`: the braiding with exchange one.
* `HigherFusion.WalkerWang.vertexTerm_trivial` and `HigherFusion.WalkerWang.plaquetteTerm_trivial`:
  the terms are the unit.
* `HigherFusion.WalkerWang.exists_trivial_state`: so every state, and one exists, has value one
  on all of them.
-/

namespace HigherFusion.WalkerWang

open CombinatorialMapB LatticeConjectures FusionTheory Quantum.Lattice
open LatticeConjectures.PointedLift

set_option synthInstance.maxSize 2000

/-- A sum over the one splitting of the trivial theory. -/
private theorem sum_trivial {a b c : Unit} (f : FusionTheory.trivial.V a b c → ℂ) (z : ℂ)
    (h : ∀ i, f i = z) : ∑ i, f i = z :=
  (Fintype.sum_subsingleton (ι := Unit) _ ()).trans (h _)

/-- The trivial theory has a braiding with exchange one. -/
theorem exists_braiding_trivial_one :
    ∃ B : FusionTheory.trivial.Braiding, ∀ a b c i j, B.R a b c i j = 1 := by
  refine ⟨⟨fun _ _ _ => Matrix.of fun _ _ => 1, ?_, ?_, ?_, ?_⟩, fun _ _ _ _ _ => rfl⟩
  · intro a b c
    ext i j
    rw [Matrix.mul_apply, sum_trivial _ 1 fun k => by simp, Matrix.one_apply]
    exact (if_pos (Subsingleton.elim (α := Unit) i j)).symm
  · intro a b c
    ext i j
    rw [Matrix.mul_apply, sum_trivial _ 1 fun k => by simp, Matrix.one_apply]
    exact (if_pos (Subsingleton.elim (α := Unit) i j)).symm
  · intros
    refine (sum_trivial _ 1 fun i' => sum_trivial _ 1 fun m => ?_).trans ?_
    · exact (by simp : (1 : ℂ) * 1 * 1 = 1)
    · refine ((Fintype.sum_unique _).trans ?_).symm
      refine sum_trivial _ 1 fun g => sum_trivial _ 1 fun h => sum_trivial _ 1 fun g' => ?_
      exact (by simp : (1 : ℂ) * 1 * 1 = 1)
  · intros
    refine (sum_trivial _ 1 fun i' => sum_trivial _ 1 fun m => ?_).trans ?_
    · exact (by simp : star (1 : ℂ) * 1 * star 1 = 1)
    · refine ((Fintype.sum_unique _).trans ?_).symm
      refine sum_trivial _ 1 fun g => sum_trivial _ 1 fun h => sum_trivial _ 1 fun g' => ?_
      exact (by simp : (1 : ℂ) * star 1 * 1 = 1)

/-- The label of the trivial theory lifts to the trivial group. -/
noncomputable def trivialLift (B : FusionTheory.trivial.Braiding)
    (hB : ∀ a b c i j, B.R a b c i j = 1) : PointedLift B PUnit.{1} where
  proj _ := ()
  μ _ _ := 1
  c _ _ := 1
  proj_surjective := fun a => ⟨0, Subsingleton.elim _ a⟩
  proj_zero := rfl
  proj_neg _ := rfl
  nonempty_V _ _ := ⟨()⟩
  eq_proj_add := fun _ _ w _ => Subsingleton.elim w _
  subsingleton_V _ _ _ := inferInstanceAs (Subsingleton Unit)
  qdim_eq_one _ := qdim_trivial _
  c_add_left _ _ _ := (one_mul 1).symm
  c_add_right _ _ _ := (one_mul 1).symm
  F_eq _ _ _ _ _ _ := by
    rw [div_self' ((1 : Circle) * 1), Circle.coe_one]
    rfl
  R_eq _ _ _ _ _ := by
    rw [one_mul, div_one, Circle.coe_one]
    exact hB _ _ _ _ _

variable (S : HalfSpaceLattice)

/-- Every configuration of the trivial theory is admissible at the nodes of its volume. -/
theorem isAdmissibleAt_trivial {X : Finset Site}
    (c : ∀ x : X, Fin (localDim FusionTheory.trivial x)) {x : Node} (hx : Sum.inr x ∈ X) :
    IsAdmissibleAt S FusionTheory.trivial c x :=
  ⟨stateOn FusionTheory.trivial c (Sum.inr x) hx, dif_pos hx,
    fun _ _ _ _ _ _ _ _ _ => Subsingleton.elim (α := Unit × Unit × Unit) _ _⟩

/-- The vertex terms of the trivial theory are the unit. -/
theorem vertexTerm_trivial (x : Node) : vertexTerm S FusionTheory.trivial x = 1 := by
  classical
  rw [vertexTerm, show Matrix.diagonal _ = (1 : Matrix _ _ ℂ) from ?_, map_one]
  refine (congrArg Matrix.diagonal (funext fun c => if_pos ?_)).trans Matrix.diagonal_one
  exact isAdmissibleAt_trivial S c (Finset.mem_insert_self _ _)

variable {D V E F : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type} [Fintype P] [DecidableEq P]

/-- On every graph the plaquette operator of the trivial theory with exchange one is the unit. -/
theorem plaquetteOp_trivial_one (L : PlaquetteCurves Γ P) (B : FusionTheory.trivial.Braiding)
    (hB : ∀ a b c i j, B.R a b c i j = 1) (b : {dir : E → D // Γ.IsBranching dir}) (p : P) :
    L.plaquetteOp FusionTheory.trivial B b p = 1 := by
  classical
  have hloop : ∀ s, L.loopOp FusionTheory.trivial B b p s = 1 := fun s => by
    choose r hr hroot using fun v =>
      (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 L.trivalent v).exists
    set K := trivialLift B hB
    refine ContinuousLinearMap.coe_inj.1 ((EuclideanSpace.basisFun _ ℂ).toBasis.ext fun c => ?_)
    obtain ⟨c', -, he⟩ := K.loopOp_column L b hr hroot p 0 c 0
      ⟨fun _ => Subsingleton.elim (α := Unit) _ _, Subsingleton.elim _ _⟩
    have hphase : K.plaquettePhase L b.1 r (Pi.single p 0) 0 = 0 := by
      have hb : K.bichar = 0 := AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => rfl
      have hw : ∀ l, K.gaugeWeight Γ b.1 r l = 1 := fun l =>
        Finset.prod_eq_one fun v _ => by simp [PointedLift.vertexWeight, K, trivialLift]
      simp [PointedLift.plaquettePhase, PhaseForm.phase, hb, hw]
    rw [hphase, toMul_zero, Circle.coe_one, one_smul] at he
    obtain rfl : c' = c := (K.config_eq_iff b.2 _ _).2 fun _ => Subsingleton.elim (α := Unit) _ _
    simpa [Subsingleton.elim (α := Unit) s (K.proj 0)] using he
  simp [PlaquetteCurves.plaquetteOp, hloop, qdim_trivial]

/-- The plaquette terms of the trivial theory with exchange one are the unit. -/
theorem plaquetteTerm_trivial (B : FusionTheory.trivial.Braiding)
    (hB : ∀ a b c i j, B.R a b c i j = 1) (P : Plaquette) :
    plaquetteTerm S FusionTheory.trivial B P = 1 := by
  classical
  have hB' : ∀ a b c i j, (mirrorBraiding B).R a b c i j = 1 := fun a b c i j => by
    simp [mirrorBraiding, hB]
  have key : ∀ (s : Site) (u v : SiteState FusionTheory.trivial s), u = v := by
    rintro (e | x) u v
    · exact Subsingleton.elim (α := Unit) _ _
    · obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := u
      obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := v
      rfl
  have : Subsingleton (∀ x : plaquetteSites S P, Fin (localDim FusionTheory.trivial x)) :=
    ⟨fun c c' => funext fun x =>
      (Fintype.equivFin (SiteState FusionTheory.trivial x.1)).symm.injective (key x.1 _ _)⟩
  have hm : ∀ i, Sum.inr (visit S P i).node ∈ plaquetteSites S P := fun i =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_insert_self _ _⟩
  unfold plaquetteTerm
  refine (congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) ?_).trans
    (map_one (Matrix.toEuclideanCLM (𝕜 := ℂ)))
  ext c' c
  obtain rfl : c' = c := Subsingleton.elim _ _
  have hadm : ∀ i : Fin (loopLength S P),
      IsAdmissibleAt S FusionTheory.trivial c' (visit S P i).node ∧
        IsAdmissibleAt S FusionTheory.trivial c' (visit S P i).node := fun i =>
    ⟨isAdmissibleAt_trivial S c' (hm i), isAdmissibleAt_trivial S c' (hm i)⟩
  rw [Matrix.one_apply_eq, Matrix.of_apply]
  refine (if_pos hadm).trans ?_
  have h1 := plaquetteOp_trivial_one (plaquetteLoop S P) (mirrorBraiding B) hB'
    (patchBranching S P) ()
  rw [h1, map_one, Matrix.one_apply_eq]

/-- There is a state, and it has value one on every term of the trivial theory. -/
theorem exists_trivial_state {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset Site, VolumeOp (localDim FusionTheory.trivial) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (localDim FusionTheory.trivial) ι)
    (B : FusionTheory.trivial.Braiding) (hB : ∀ a b c i j, B.R a b c i j = 1) :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧
      (∀ x, ω (ι _ (vertexTerm S FusionTheory.trivial x)) = 1) ∧
      ∀ P, ω (ι _ (plaquetteTerm S FusionTheory.trivial B P)) = 1 := by
  have hpos : ∀ s : Site, 0 < localDim FusionTheory.trivial s := fun s => by
    refine Fintype.card_pos_iff.2 ?_
    cases s with
    | inl e => exact ⟨()⟩
    | inr x => exact ⟨⟨(), (), (), ()⟩⟩
  obtain ⟨ω, hω, -⟩ := exists_isState_configuration hι fun s => ⟨0, hpos s⟩
  exact ⟨ω, hω, fun x => by rw [vertexTerm_trivial, map_one, hω.apply_one],
    fun P => by rw [plaquetteTerm_trivial S B hB, map_one, hω.apply_one]⟩

/-- Every operator of a volume of the trivial theory is a scalar. -/
theorem exists_smul_one_trivial {X : Finset Site}
    (a : VolumeOp (localDim FusionTheory.trivial) X) : ∃ c : ℂ, a = c • 1 := by
  have : ∀ s : Site, Subsingleton (Fin (localDim FusionTheory.trivial s)) := fun s => by
    have hs : Subsingleton (SiteState FusionTheory.trivial s) := by
      cases s with
      | inl e => exact inferInstanceAs (Subsingleton Unit)
      | inr x => exact ⟨fun ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ => rfl⟩
    exact Fin.subsingleton_iff_le_one.2 (Fintype.card_le_one_iff_subsingleton.2 hs)
  refine ⟨opMatrix a (fun s => ⟨0, ?_⟩) (fun s => ⟨0, ?_⟩), opMatrix_injective ?_⟩
  iterate 2
    exact Fintype.card_pos_iff.2 (by
      rcases s with ⟨e | x, -⟩
      · exact ⟨()⟩
      · exact ⟨⟨(), (), (), ()⟩⟩)
  ext u v
  obtain rfl : u = v := Subsingleton.elim u v
  simp only [opMatrix, map_smul, map_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]
  exact congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

end HigherFusion.WalkerWang
