import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Diagonal
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.UnitLabels
import Canon.Lemmas.FurtherNotions.LevinWen.Circle
import Canon.Lemmas.FurtherNotions.LevinWen.FixedStates
import Canon.Lemmas.FurtherNotions.LevinWen.Locality

/-!
# Energies of states of the Levin–Wen model

The energies of a configuration on a circle and of one without labels on any graph, in every unitary
fusion category.

## Main results

* `FurtherNotions.LevinWen.latticeHamiltonian_of_not_isStable`: the energies of unstable spins.
* `FurtherNotions.LevinWen.latticeHamiltonian_unlabelled`: the energies of spins at unlabelled links.
* `FurtherNotions.LevinWen.latticeHamiltonian_circle`: the energies of the labels of a circle.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat StringNet FurtherTheory.StringNet CombinatorialMapB
  Supplements.LevinWen
open scoped Classical

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C] {D V E F : Type} [Fintype D]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- A loop around a plaquette, unless it has the colour of the unit object, changes the label of an
unlabelled link with the plaquette on one side alone. -/
theorem finrank_loopColour_unlabelled {p : F} {h : D} (h₁ : Γ.face h = p)
    (h₂ : Γ.face (Γ.flip h) ≠ p) {i : SimpleClass C} (hi : i ≠ SimpleClass.unit ℂ C) :
    Module.finrank ℂ (loopColour o (loopAt p i.out) (fun _ => (SimpleClass.unit ℂ C).out)
      (Γ.edge h) ⟶ (SimpleClass.unit ℂ C).out) = 0 := by
  obtain ⟨u⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have hx : posDart Γ.dual o (Γ.edge h) = h ∨ posDart Γ.dual o (Γ.edge h) = Γ.flip h := by
    have h₀ := (Γ.edge_eq_iff h _).1 (Classical.choose_spec
      (Γ.dual.edge_surjective (Γ.edge h))).symm
    unfold posDart
    split_ifs
    · exact h₀
    · rcases h₀ with h₀ | h₀
      · exact Or.inr (congrArg Γ.flip h₀)
      · exact Or.inl ((congrArg Γ.flip h₀).trans (Γ.flip_flip h))
  rcases hx with hx | hx
  · exact finrank_loopColour_unit_eq_zero hi (by rw [hx]; exact h₁) (by
      rw [← vert_flip_eq_vert_next, hx]
      exact h₂)
  · have e₁ : Γ.dual.vert (posDart Γ.dual o (Γ.edge h)) ≠ p := by
      rw [hx]
      exact h₂
    have e₂ : Γ.dual.vert ((Γ.dual.rot⁻¹ * Γ.dual.flip) (posDart Γ.dual o (Γ.edge h))) = p := by
      rw [← vert_flip_eq_vert_next, hx]
      exact (congrArg Γ.face (Γ.flip_flip h)).trans h₁
    refine (Linear.homCongr ℂ (?_ : _ ≅ i.out) (Iso.refl _)).finrank_eq.trans
      ((SimpleClass.finrank_hom_out ℂ (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := C))
        _ _).trans (if_neg hi))
    exact (((eqToIso (congrArg (fun X : C => (Xᘁ : C)) (loopAt_of_ne e₁ i.out)) ≪≫
      rightDualIso inferInstance exactPairingUnit) ⊗ᵢ u) ⊗ᵢ eqToIso (loopAt_of_eq e₂ i.out)) ≪≫
        (λ_ _ ⊗ᵢ Iso.refl _) ≪≫ λ_ _

variable [Fintype V] [Fintype E] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- If every link carries the unit object, a plaquette at whose corners the spins are stable keeps
the configuration with the amplitude `1 / D`. -/
theorem plaquetteEntry_unlabelled {p : F} {h : D} (h₁ : Γ.face h = p)
    (h₂ : Γ.face (Γ.flip h) ≠ p) {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}
    (hl : ∀ e, (c (Sum.inl e)).down = SimpleClass.unit ℂ C)
    (hc : ∀ v, PlaquetteHasVertex Γ p v → IsStable c v) :
    plaquetteEntry B p c c = (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ := by
  let q : NetIndex C Γ o first := ⟨fun _ => SimpleClass.unit ℂ C, fun v =>
    ⟨0, one_pos.trans_eq (finrank_unit_boundaryWord _ _ v).symm⟩⟩
  have hs : ∀ t, Sees Γ (Sum.inr p) t → c t = wholeConfig q t := by
    rintro (e | v) ⟨w, hw, hs⟩
    · exact ULift.ext _ _ (hl e)
    · obtain rfl : v = w := hs
      have hf : (c (Sum.inr v)).1 = fun _ => SimpleClass.unit ℂ C :=
        funext fun d => (hc v hw d).trans (hl _)
      refine Sigma.ext hf ((Fin.heq_ext_iff (congrArg (fun x =>
        Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x)) hf)).2 ?_)
      refine (Nat.lt_one_iff.1 ((c (Sum.inr v)).2.2.trans_eq ?_)).trans (Nat.lt_one_iff.1
        ((configOfIndex q (Sum.inr v)).2.2.trans_eq ?_)).symm
      · rw [hf]
        exact (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) (vertexWord_edge
          (fun _ => SimpleClass.unit ℂ C) v)).trans (finrank_unit_boundaryWord _ _ v)
      · exact (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) (vertexWord_edge
          (fun _ => SimpleClass.unit ℂ C) v)).trans (finrank_unit_boundaryWord _ _ v)
  rw [plaquetteEntry_congr B hs hs fun t => iff_of_true rfl rfl,
    plaquetteEntry_of_isStable B fun _ _ => rfl, halfConfig_wholeConfig]
  exact plaquetteColumn_self_of_forall_finrank_eq_zero B p q fun i hi =>
    ⟨Γ.edge h, finrank_loopColour_unlabelled h₁ h₂ hi⟩

/-- The diagonal of a plaquette operator is not negative. -/
theorem plaquetteEntry_self_eq_norm (p : F) (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)
    [Fintype F] : plaquetteEntry B p c c = (‖plaquetteEntry B p c c‖ : ℂ) := by
  have h : ((∑ c', Complex.normSq (plaquetteEntry B p c c') : ℝ) : ℂ) = plaquetteEntry B p c c := by
    rw [← sum_plaquetteEntry_mul_self B p c c, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun c' _ => by
      rw [← conj_plaquetteEntry B p c' c, Complex.mul_conj]
  rw [← h, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]

variable [Fintype F] [dec : DecidableEq (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)]
  {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s}

/-- The mean energy of a configuration. -/
theorem latticeHamiltonian_single_self (c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
    (latticeHamiltonian Γ o first B false (EuclideanSpace.single c 1)) c =
      ∑ v, (if IsStable c v then 0 else 1) + ∑ p, (1 - plaquetteEntry B p c c) := by
  have h : ∀ P : Prop, (1 : ℂ) - (if P then 1 else 0) = if P then 0 else 1 := fun P => by
    split_ifs
    exacts [sub_self 1, sub_zero 1]
  rw [latticeHamiltonian_single_apply]
  simp only [true_and, if_true, h]

/-- If an unstable spin is at a corner of every plaquette, the energy is the number of vertices with
other labels than the links there and of plaquettes. -/
theorem latticeHamiltonian_of_not_isStable (hc : ∀ p, ∃ h, Γ.face h = p ∧ ¬ IsStable c (Γ.vert h)) :
    latticeHamiltonian Γ o first B false (EuclideanSpace.single c 1) =
      (∑ v, (if IsStable c v then 0 else 1) + Fintype.card F : ℂ) • EuclideanSpace.single c 1 := by
  have h0 : ∀ p c', plaquetteEntry B p c c' = 0 := fun p c' => plaquetteEntry_eq_zero B fun h' => by
    obtain ⟨h, hp, hh⟩ := hc p
    exact hh (h'.2.2 _ ⟨h, hp, rfl⟩).1
  refine PiLp.ext fun (c' : ∀ s : E ⊕ V, _) => ?_
  rw [PiLp.smul_apply, PiLp.single_apply]
  by_cases h : c' = c
  · rw [h, latticeHamiltonian_single_self, if_pos rfl, smul_eq_mul, mul_one]
    simp [h0]
  · rw [latticeHamiltonian_single_apply, if_neg h, smul_zero]
    simp [h, h0]

/-- **Spins at vertices are local.** If every link carries the unit object, every vertex whose spin
has another label costs the energy one, and a plaquette keeps the configuration with the amplitude
`1 / D` unless such a vertex is one of its corners. -/
theorem latticeHamiltonian_unlabelled (hΓ : ∀ p, ∃ h, Γ.face h = p ∧ Γ.face (Γ.flip h) ≠ p)
    (hl : ∀ e, (c (Sum.inl e)).down = SimpleClass.unit ℂ C) :
    (latticeHamiltonian Γ o first B false (EuclideanSpace.single c 1)) c =
      ∑ v, (if IsStable c v then 0 else 1) +
        ∑ p, (1 - if ∀ h, Γ.face h = p → IsStable c (Γ.vert h) then
          (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim ℂ i.out ^ 2)⁻¹ else 0) := by
  rw [latticeHamiltonian_single_self]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => congrArg _ ?_)
  split_ifs with h
  · obtain ⟨d, h₁, h₂⟩ := hΓ p
    exact plaquetteEntry_unlabelled B h₁ h₂ hl fun v ⟨d, hd, hv'⟩ => hv' ▸ h d hd
  · exact plaquetteEntry_eq_zero B fun h' => h fun d hd => (h'.2.2 _ ⟨d, hd, rfl⟩).1

end General

section Circle

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})
  {o : Orientation loopSphere.dual}
  {first : {a : Fin 1 → Fin 2 // ∀ v, loopSphere.vert (a v) = v}}

/-- **A loop in a circle.** Between unit vectors at the vertex the amplitude has the modulus
`d_i d_j / D`. -/
theorem norm_loopAmplitude_circle (p : Fin 2) (l l' : Fin 1 → SimpleClass C)
    (hl : ∀ e, ¬ PlaquetteHasLink loopSphere p e → l' e = l e)
    (i : ∀ v : {v // PlaquetteHasVertex loopSphere p v}, Fin (Module.finrank ℂ (𝟙_ C ⟶
      boundaryWord loopSphere.dual o (fun v => loopSphere.flip (first.1 v))
        (fun e => (l e).out) v.1)))
    (j : ∀ v : {v // PlaquetteHasVertex loopSphere p v}, Fin (Module.finrank ℂ (𝟙_ C ⟶
      boundaryWord loopSphere.dual o (fun v => loopSphere.flip (first.1 v))
        (fun e => (l' e).out) v.1))) :
    ‖loopAmplitude loopSphere o first p l l' hl (fun v => B.1 _ (i v)) fun v => B.1 _ (j v)‖ =
      (PivotalCategoryB.scalarDim ℂ (l 0).out).re * (PivotalCategoryB.scalarDim ℂ (l' 0).out).re /
        ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2 := by
  have hv : ∀ p v, PlaquetteHasVertex loopSphere p v := by
    unfold PlaquetteHasVertex
    decide
  have h := norm_plaquetteColumn_circle (o := o) (first := first) B p ⟨l, fun v => i ⟨v, hv p v⟩⟩
    ⟨l', fun v => j ⟨v, hv p v⟩⟩
  rw [plaquetteColumn_configOfIndex, dif_pos ⟨hl, fun v h => (h (hv p v)).elim⟩] at h
  exact h

/-- **The energies of a circle.** -/
theorem latticeHamiltonian_circle
    {c : ∀ s : Fin 1 ⊕ Fin 1, SplitEdgeSite C loopSphere o first false s} (hc : IsStable c 0) :
    (latticeHamiltonian loopSphere o first B false (EuclideanSpace.single c 1)) c =
      (2 * (1 - (PivotalCategoryB.scalarDim ℂ (c (Sum.inl 0)).down.out).re ^ 2 /
        ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2) : ℝ) := by
  have hf : ∀ v, IsStable c v := fun v => Subsingleton.elim 0 v ▸ hc
  obtain ⟨q, rfl⟩ := exists_wholeConfig_eq c hf
  have hp : ∀ p, plaquetteEntry B p (wholeConfig q) (wholeConfig q) =
      ((PivotalCategoryB.scalarDim ℂ (q.1 0).out).re ^ 2 /
        ∑ᶠ i : SimpleClass C, (PivotalCategoryB.scalarDim ℂ i.out).re ^ 2 : ℝ) := fun p => by
    rw [plaquetteEntry_self_eq_norm, plaquetteEntry_of_isStable B hf, halfConfig_wholeConfig,
      norm_plaquetteColumn_circle, ← sq]
  rw [latticeHamiltonian_single_self, Finset.sum_eq_zero fun v _ => if_pos (hf v), Fin.sum_univ_two,
    hp, hp, zero_add, ← two_mul]
  push_cast
  rfl

end Circle

end FurtherNotions.LevinWen
