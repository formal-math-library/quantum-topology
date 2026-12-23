import Canon.Lemmas.FurtherNotions.LevinWen.Constraints

/-!
# The states of energy zero of the Levin–Wen model

The states that satisfy every constraint of the Levin–Wen model are those of energy zero. They are
supported on the configurations without defects, and the plaquette operators of string nets fix
them. Every string net of the closed surface is that of exactly one of them.

## Main definitions

* `FurtherNotions.LevinWen.IsFixed`: the vectors that the plaquette operators of string nets fix.

## Main results

* `FurtherNotions.LevinWen.bijective_toClosed_netState`: they are the string nets of the surface.
* `FurtherNotions.LevinWen.exists_isFixed_iff`: they are the states of energy zero.
* `FurtherNotions.LevinWen.mem_groundSpace_latticeHamiltonian_iff`: on the sphere they are the ground
  states.
-/

universe v u

namespace FurtherNotions.LevinWen

open CategoryTheory MonoidalCategory TensorCat DaggerCategory StringNet
  FurtherTheory.StringNet Supplements.LevinWen
open scoped Classical Matrix

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C] {D V E F : Type} [Fintype D]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}

/-- Configurations that show the same labels and spins are equal. -/
theorem halfConfig_injective : Function.Injective
    (halfConfig false : (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) → _) :=
  fun c c' h => funext fun s => by
    rcases s with e | v
    · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
      exact congrFun h (Sum.inl d)
    · exact congrFun h (Sum.inr v)

/-- A configuration of whole links shows no defect if its spins are stable. -/
theorem _root_.Supplements.LevinWen.isNet_halfConfig_iff
    {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} :
    IsNet (halfConfig false c) ↔ ∀ v, IsStable c v :=
  ⟨fun h => h.2, fun h => ⟨linkAgrees_halfConfig c, h⟩⟩

/-- A configuration of half-edges without defects is shown by one of whole links. -/
theorem exists_halfConfig_eq {x : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s} (hx : IsNet x) :
    ∃ c, halfConfig false c = x :=
  ⟨wholeConfig (indexOfConfig ⟨x, hx⟩), (halfConfig_wholeConfig _).trans
    (congrArg Subtype.val ((netEquiv C Γ o first).right_inv ⟨x, hx⟩))⟩

/-- A sum that sees only configurations without defects is one over the configurations of links. -/
theorem sum_halfConfig [Fintype V] [Fintype E] {A : Type*} [AddCommMonoid A]
    (f : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → A) (hf : ∀ x, ¬ IsNet x → f x = 0) :
    ∑ c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s, f (halfConfig false c) = ∑ x, f x :=
  Fintype.sum_of_injective (halfConfig false) halfConfig_injective _ _
    (fun x hx => hf x fun h => hx (exists_halfConfig_eq h)) fun _ => rfl

variable [Fintype V] [Fintype E] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The matrix of the plaquette operator of string nets. -/
noncomputable abbrev netMatrix (p : F) : Matrix (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s)
    (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) ℂ :=
  Matrix.of fun c' c => plaquetteColumn Γ o first B.1
    (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
    (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p c c'

/-- The vector is supported on the configurations without defects, and the plaquette operators of
string nets fix it. -/
def IsFixed (χ : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ) : Prop :=
  (∀ c, ¬ IsNet c → χ c = 0) ∧ ∀ p, netMatrix B p *ᵥ χ = χ

variable {B} in
/-- Multiples of a fixed vector are fixed. -/
theorem IsFixed.smul {χ : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ} (h : IsFixed B χ)
    (t : ℂ) : IsFixed B (t • χ) :=
  ⟨fun c hc => mul_eq_zero_of_right t (h.1 c hc), fun p => by rw [Matrix.mulVec_smul, h.2 p]⟩

/-- **Every string net of the closed surface is that of exactly one fixed vector.** -/
theorem bijective_toClosed_netState :
    Function.Bijective fun a : {a // IsFixed (Γ := Γ) (o := o) (first := first) B a} =>
      toClosed ℂ C Γ.dual o (fun v => Γ.flip (first.1 v))
        (∑ c, a.1 c • netState Γ o first B.1 c) := by
  have hd := scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal
  have hB := fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)
  have hspec := plaquetteMatrix_mulVec_spec (Γ := Γ) (o := o) (first := first) B.1 hd hB
  have hK : ∀ a : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ, (∀ c, ¬ IsNet c → a c = 0) →
      ((∀ p, netMatrix B p *ᵥ a = a) ↔ ∑ c, a c • netState Γ o first B.1 c ∈ ⨅ p, LinearMap.ker
        (plaquette ℂ (C := C) Γ.dual o (fun v => Γ.flip (first.1 v)) p - 1)) := fun a ha => by
    rw [Submodule.mem_iInf]
    refine forall_congr' fun p => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      ← (hspec p a).2]
    exact ⟨fun h => by rw [h], fun h => eq_of_sum_smul_netState_eq B.1 hd hB (hspec p a).1 ha h⟩
  have hbij := bijective_toClosed_comp_subtype_plaquette ℂ (C := C) Γ.dual o
    (fun v => Γ.flip (first.1 v)) fun v => (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans
      (first.2 v)
  refine ⟨fun a a' h => Subtype.ext (eq_of_sum_smul_netState_eq B.1 hd hB a.2.1 a'.2.1 ?_),
    fun y => ?_⟩
  · exact congrArg Subtype.val (hbij.1 (a₁ := ⟨_, (hK a.1 a.2.1).1 a.2.2⟩)
      (a₂ := ⟨_, (hK a'.1 a'.2.1).1 a'.2.2⟩) h)
  · obtain ⟨x, rfl⟩ := hbij.2 y
    obtain ⟨a, ⟨ha, hx⟩, -⟩ := existsUnique_netState B.1 hd hB x.1
    exact ⟨⟨a, ha, (hK a ha).2 (hx ▸ x.2)⟩, congrArg _ hx⟩

/-- On the sphere some fixed vector is not zero. -/
theorem exists_isFixed_ne_zero (hΓ : Γ.HasGenus 0) :
    ∃ χ, IsFixed (o := o) (first := first) B χ ∧ χ ≠ 0 := by
  obtain ⟨y, hy, -⟩ := finrank_eq_one_iff'.1 (finrank_closedSpace_of_hasGenus_zero ℂ (C := C)
    (o := o) (base := ⟨fun v => Γ.flip (first.1 v), fun v =>
      (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)⟩) hΓ.dual)
  obtain ⟨⟨a, ha⟩, rfl⟩ := (bijective_toClosed_netState B).2 y
  exact ⟨a, ha, fun h => hy (by simp [h])⟩

/-- **Without defects the plaquette operators are those of string nets.** -/
theorem _root_.Supplements.LevinWen.plaquetteEntry_of_isStable {p : F}
    {c : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s} (hc : ∀ v, IsStable c v)
    (c' : ∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) :
    plaquetteEntry B p c c' = plaquetteColumn Γ o first B.1
      (scalarDim_re_pos IsUnitarySphericalFusion.isUnitaryPivotal)
      (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W)) p (halfConfig false c)
        (halfConfig false c') := by
  by_cases hc' : ∀ v, IsStable c' v
  · exact (plaquetteColumn_halfConfig B p c c' hc hc').symm
  · rw [(sum_plaquetteColumn_smul_netState B.1 _ _ p _).1 _ (mt isNet_halfConfig_iff.1 hc')]
    by_contra h
    exact hc' fun v => (isStable_iff_of_locallyRelated (locallyRelated_of_ne_zero B h) v).2 (hc v)

/-- **The states that satisfy every constraint** show the string nets that the plaquette operators
fix. -/
theorem forall_constraint_mulVec_iff (ψ : (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) → ℂ) :
    (∀ i, constraint B i *ᵥ ψ = ψ) ↔
      ∃ χ, IsFixed (o := o) (first := first) B χ ∧ ∀ c, ψ c = χ (halfConfig false c) := by
  have hspec := plaquetteMatrix_mulVec_spec (Γ := Γ) (o := o) (first := first) B.1
    (scalarDim_re_pos (C := C) IsUnitarySphericalFusion.isUnitaryPivotal)
    (fun W => linearIndependent_of_comp_dagger (B.1 W) (B.2 W))
  have hmul (χ : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → ℂ)
      (hχ : ∀ x, ¬ IsNet x → χ x = 0) (p c') :
      (constraint B (Sum.inr p) *ᵥ fun c => χ (halfConfig false c)) c' =
        (netMatrix B p *ᵥ χ) (halfConfig false c') := by
    refine (Finset.sum_congr rfl fun c _ => ?_).trans (sum_halfConfig
      (fun x => netMatrix B p (halfConfig false c') x * χ x) fun x hx => by rw [hχ x hx, mul_zero])
    by_cases hc : ∀ v, IsStable c v
    · exact congrArg (· * _) (plaquetteEntry_of_isStable B hc c')
    · have hc' := hχ _ (mt isNet_halfConfig_iff.1 hc)
      exact (mul_eq_zero_of_right _ hc').trans (mul_eq_zero_of_right _ hc').symm
  constructor
  · intro h
    have hs (c) (hc : ¬ IsNet (halfConfig false c)) : ψ c = 0 := by
      by_contra hne
      refine hc (isNet_halfConfig_iff.2 fun v => by_contra fun hv => hne ?_)
      simpa [constraint, Matrix.mulVec_diagonal, hv] using (congrFun (h (Sum.inl v)) c).symm
    let χ := fun x => if hx : IsNet x then ψ (exists_halfConfig_eq hx).choose else 0
    have hχ (x) (hx : ¬ IsNet x) : χ x = 0 := dif_neg hx
    have hψ (c) : ψ c = χ (halfConfig false c) := by
      by_cases hc : IsNet (halfConfig false c)
      · have h₁ : χ (halfConfig false c) = ψ (exists_halfConfig_eq hc).choose := dif_pos hc
        rw [h₁, halfConfig_injective (exists_halfConfig_eq hc).choose_spec]
      · rw [hs c hc, hχ _ hc]
    refine ⟨χ, ⟨hχ, fun p => funext fun x => ?_⟩, hψ⟩
    by_cases hx : IsNet x
    · obtain ⟨c, rfl⟩ := exists_halfConfig_eq hx
      rw [← hmul χ hχ p c, ← hψ c, ← funext hψ]
      exact congrFun (h (Sum.inr p)) c
    · rw [hχ x hx]
      exact (hspec p χ).1 x hx
  · rintro ⟨χ, ⟨hχ, hp⟩, hψ⟩ (v | p)
    · refine funext fun c => ?_
      rw [constraint, Matrix.mulVec_diagonal]
      by_cases hc : IsNet (halfConfig false c)
      · rw [if_pos (isNet_halfConfig_iff.1 hc v), one_mul]
      · rw [hψ, hχ _ hc, mul_zero]
    · refine funext fun c => ?_
      rw [funext hψ]
      exact (hmul χ hχ p c).trans (congrFun (hp p) _)

/-- The states of energy zero show the string nets that the plaquette operators fix. -/
theorem exists_isFixed_iff [Fintype F]
    (ψ : (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s) → ℂ) :
    (∃ χ, IsFixed (o := o) (first := first) B χ ∧ ∀ c, ψ c = χ (halfConfig false c)) ↔
      hamiltonianMatrix Γ o first B *ᵥ ψ = 0 := by
  rw [← forall_constraint_mulVec_iff B, hamiltonianMatrix_mulVec_eq_zero_iff]

/-- On the sphere some state of energy zero is not zero. -/
theorem _root_.Supplements.LevinWen.exists_hamiltonianMatrix_mulVec_eq_zero [Fintype F]
    (hΓ : Γ.HasGenus 0) : ∃ ψ ≠ 0, hamiltonianMatrix Γ o first B *ᵥ ψ = 0 := by
  obtain ⟨χ, hχ, hne⟩ := exists_isFixed_ne_zero (o := o) (first := first) B hΓ
  refine ⟨_, fun h => hne (funext fun x => ?_), (exists_isFixed_iff B _).1 ⟨χ, hχ, fun _ => rfl⟩⟩
  by_cases hx : IsNet x
  · obtain ⟨c, rfl⟩ := exists_halfConfig_eq hx
    exact congrFun h c
  · exact hχ.1 x hx

/-- **On the sphere the ground states have energy zero.** -/
theorem mem_groundSpace_latticeHamiltonian_iff [Fintype F] (hΓ : Γ.HasGenus 0)
    (ψ : EuclideanSpace ℂ (∀ s : E ⊕ V, SplitEdgeSite C Γ o first false s)) :
    ψ ∈ Quantum.groundSpace (latticeHamiltonian Γ o first B false) ↔
      hamiltonianMatrix Γ o first B *ᵥ ψ = 0 :=
  Supplements.Quantum.mem_groundSpace_toEuclideanCLM_iff (posSemidef_hamiltonianMatrix B)
    (exists_hamiltonianMatrix_mulVec_eq_zero B hΓ) ψ

end FurtherNotions.LevinWen
