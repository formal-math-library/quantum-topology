/-
Signed traces of representations, and functors that respect signed flips.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Trace

/-!
# Signed traces

In the category `Rep(G, u)` of representations with the flip signed by a central element `u` of
square one, the trace of an endomorphism `f` is the trace of `f` times the action of `u`. Monoidal
functors that respect the signed flips preserve these traces, so an equivalence takes the action of
`u` to the action of the central element of the other group.

* `FurtherProofs.EmergentFermions.coevaluation_evaluation_eq_trace`: the signed trace.
* `FurtherProofs.EmergentFermions.trace_map`: its invariance.
* `FurtherProofs.EmergentFermions.map_parity`: the parity is preserved.
-/

open CategoryTheory MonoidalCategory TensorProduct Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace FurtherProofs.EmergentFermions

variable {k : Type u} [Field k] {G H : Type u} [Group G] [Group H]

/-- The trace of `y ↦ e (z ⊗ y) • x` is `e (z ⊗ x)`. -/
theorem trace_pairing {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [FiniteDimensional k V] (e : W ⊗[k] V →ₗ[k] k) (t : V ⊗[k] W)
    (h : ∀ v : V, TensorProduct.rid k V (e.lTensor V (TensorProduct.assoc k V W V (t ⊗ₜ v))) = v)
    (g : V →ₗ[k] V) :
    e (TensorProduct.comm k V W (g.rTensor W t)) = LinearMap.trace k V g := by
  let T : V ⊗[k] W →ₗ[k] V →ₗ[k] V := TensorProduct.lift (LinearMap.mk₂ k
    (fun x z => (e ∘ₗ TensorProduct.mk k W V z).smulRight x)
    (fun x y z => by ext; simp) (fun c x z => by ext; simp [smul_comm c])
    (fun x y z => by ext; simp [add_smul])
    (fun c x z => by ext; simp [smul_smul]))
  have hT : ∀ t v, T t v =
      TensorProduct.rid k V (e.lTensor V (TensorProduct.assoc k V W V (t ⊗ₜ v))) := fun t v => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => simp [T]
    | add a b ha hb =>
      rw [map_add, LinearMap.add_apply, ha, hb, add_tmul, map_add, map_add, map_add]
  have h1 : T t = LinearMap.id := LinearMap.ext fun v => (hT t v).trans (h v)
  have h2 : ∀ t, e (TensorProduct.comm k V W (g.rTensor W t)) =
      LinearMap.trace k V (g ∘ₗ T t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      have : g ∘ₗ T (x ⊗ₜ z) = (e ∘ₗ TensorProduct.mk k W V z).smulRight (g x) := by
        ext v
        simp [T]
      rw [this, LinearMap.trace_smulRight]
      simp
    | add a b ha hb => simp only [map_add, ha, hb, LinearMap.comp_add]
  rw [h2, h1, LinearMap.comp_id]

section Parity

/-- The associator of representations acts as that of vector spaces. -/
theorem assoc_apply (X Y Z : FDRep k G) (t : (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    (α_ X Y Z).hom.hom.hom.hom t = TensorProduct.assoc k X.V Y.V Z.V t := by
  have h : (α_ X Y Z).hom.hom.hom.hom = (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ => rfl
  exact LinearMap.congr_fun h t

/-- The right unitor of representations acts as that of vector spaces. -/
theorem rid_apply (X : FDRep k G) (t : X.V ⊗[k] k) :
    (ρ_ X).hom.hom.hom.hom t = TensorProduct.rid k X.V t := by
  have h : (ρ_ X).hom.hom.hom.hom = (TensorProduct.rid k X.V).toLinearMap :=
    TensorProduct.ext' fun _ _ => rfl
  exact LinearMap.congr_fun h t

variable (u : G) (hu : u ∈ Subgroup.center G)

/-- The parity of a tensor product acts on both factors. -/
theorem parity_tensor (X Y : FDRep k G) :
    FDRep.parity u hu (X ⊗ Y) = FDRep.parity u hu X ▷ Y ≫ X ◁ FDRep.parity u hu Y := by
  rw [← MonoidalCategory.tensorHom_def]
  rfl

/-- The parity of the unit is the identity. -/
theorem parity_unit : FDRep.parity u hu (𝟙_ (FDRep k G)) = 𝟙 _ := rfl

/-- Homomorphisms of representations commute with the parity. -/
theorem parity_naturality {X Y : FDRep k G} (f : X ⟶ Y) :
    FDRep.parity u hu X ≫ f = f ≫ FDRep.parity u hu Y :=
  Action.Hom.ext (f.comm u)

/-- The parity is an involution. -/
theorem parity_comp_self (hu2 : u * u = 1) (X : FDRep k G) :
    FDRep.parity u hu X ≫ FDRep.parity u hu X = 𝟙 X :=
  Action.Hom.ext (by
    have h : Action.ρ X u * Action.ρ X u = 1 := by rw [← map_mul, hu2, map_one]
    exact h)

/-- The signed flip after a coevaluation is the flip with the parity on the first factor. -/
theorem coevaluation_superBraiding [NeZero (2 : k)] (hu2 : u * u = 1) {X Y : FDRep k G}
    (t : 𝟙_ (FDRep k G) ⟶ X ⊗ Y) (f : X ⟶ X) :
    t ≫ f ▷ Y ≫ FDRep.superBraiding u hu X Y =
      t ≫ (FDRep.parity u hu X ≫ f) ▷ Y ≫ (β_ X Y).hom := by
  have h0 : t ≫ FDRep.parity u hu X ▷ Y ≫ X ◁ FDRep.parity u hu Y = t := by
    rw [← parity_tensor, ← parity_naturality, parity_unit, Category.id_comp]
  have h1 : t ≫ X ◁ FDRep.parity u hu Y = t ≫ FDRep.parity u hu X ▷ Y := by
    conv_rhs => rw [← h0]
    rw [Category.assoc, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc,
      parity_comp_self u hu hu2, id_whiskerRight, Category.id_comp]
  have hf : f ▷ Y ≫ FDRep.parity u hu X ▷ Y = FDRep.parity u hu X ▷ Y ≫ f ▷ Y := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, parity_naturality]
  have h2 : t ≫ f ▷ Y ≫ (𝟙 (X ⊗ Y) + FDRep.parity u hu X ▷ Y + X ◁ FDRep.parity u hu Y -
      FDRep.parity u hu X ▷ Y ≫ X ◁ FDRep.parity u hu Y) =
      (2 : k) • (t ≫ (FDRep.parity u hu X ≫ f) ▷ Y) := by
    have e1 : t ≫ f ▷ Y ≫ X ◁ FDRep.parity u hu Y = t ≫ FDRep.parity u hu X ▷ Y ≫ f ▷ Y := by
      rw [← whisker_exchange, ← Category.assoc, h1, Category.assoc]
    have e2 : t ≫ f ▷ Y ≫ FDRep.parity u hu X ▷ Y ≫ X ◁ FDRep.parity u hu Y = t ≫ f ▷ Y := by
      rw [← Category.assoc (f ▷ Y), hf, Category.assoc, ← whisker_exchange,
        ← Category.assoc (FDRep.parity u hu X ▷ Y), ← Category.assoc t, h0]
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id, e1, e2, hf,
      comp_whiskerRight, two_smul]
    abel
  rw [FDRep.superBraiding, Linear.comp_smul, Linear.comp_smul, ← Category.assoc (f ▷ Y),
    ← Category.assoc t, h2, Linear.smul_comp, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := k)),
    one_smul, Category.assoc]

/-- The signed dimension of an endomorphism. -/
theorem coevaluation_evaluation_eq_trace [NeZero (2 : k)] (hu2 : u * u = 1) (X Y : FDRep k G)
    [ExactPairing X Y] (f : X ⟶ X) :
    η_ X Y ≫ f ▷ Y ≫ FDRep.superBraiding u hu X Y ≫ ε_ X Y =
      LinearMap.trace k X (f.hom.hom.hom ∘ₗ X.ρ u) • 𝟙 (𝟙_ (FDRep k G)) := by
  have h := coevaluation_superBraiding u hu hu2 (η_ X Y) f
  rw [← Category.assoc (f ▷ Y), ← Category.assoc (η_ X Y), h, Category.assoc, Category.assoc]
  have hz : ∀ v : X, TensorProduct.rid k X ((ε_ X Y).hom.hom.hom.lTensor X
      (TensorProduct.assoc k X Y X ((η_ X Y).hom.hom.hom (1 : k) ⊗ₜ v))) = v := fun v => by
    have h : (X ◁ ε_ X Y).hom.hom.hom ((α_ X Y X).hom.hom.hom.hom
        ((η_ X Y ▷ X).hom.hom.hom ((1 : k) ⊗ₜ[k] v))) =
          (ρ_ X).inv.hom.hom.hom ((λ_ X).hom.hom.hom.hom ((1 : k) ⊗ₜ[k] v)) :=
      congr($(ExactPairing.evaluation_coevaluation X Y).hom.hom.hom ((1 : k) ⊗ₜ[k] v))
    have h' := congrArg (fun t => (ρ_ X).hom.hom.hom.hom t) h
    rw [assoc_apply] at h'
    refine Eq.trans (rid_apply X _).symm (h'.trans ?_)
    exact (congr($((ρ_ X).inv_hom_id).hom.hom.hom ((λ_ X).hom.hom.hom.hom
      ((1 : k) ⊗ₜ[k] v)))).trans (one_smul k v)
  have ht := trace_pairing (ε_ X Y).hom.hom.hom ((η_ X Y).hom.hom.hom (1 : k)) hz
    (f.hom.hom.hom ∘ₗ X.ρ u)
  ext : 3
  exact ht.trans (mul_one _).symm

end Parity

variable {u : G} {hu : u ∈ Subgroup.center G} {v : H} {hv : v ∈ Subgroup.center H}

/-- A monoidal functor that respects the signed flips preserves signed traces. -/
theorem trace_map [NeZero (2 : k)] (hu2 : u * u = 1) (hv2 : v * v = 1) (F : FDRep k G ⥤ FDRep k H)
    [F.Monoidal] [F.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ μ F Y X) {X : FDRep k G} (f : X ⟶ X) :
    LinearMap.trace k (F.obj X) ((F.map f).hom.hom.hom ∘ₗ (F.obj X).ρ v) =
      LinearMap.trace k X (f.hom.hom.hom ∘ₗ X.ρ u) := by
  let Y : FDRep k G := Xᘁ
  let _ := Functor.Monoidal.mapExactPairing F X Y
  have h1 := coevaluation_evaluation_eq_trace u hu hu2 X Y f
  have h2 := coevaluation_evaluation_eq_trace v hv hv2 (F.obj X) (F.obj Y) (F.map f)
  have h3 : η_ (F.obj X) (F.obj Y) ≫ F.map f ▷ F.obj Y ≫
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ ε_ (F.obj X) (F.obj Y) =
      ε F ≫ F.map (η_ X Y ≫ f ▷ Y ≫ FDRep.superBraiding u hu X Y ≫ ε_ X Y) ≫ η F := by
    change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ F.map f ▷ F.obj Y ≫
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ (μ F Y X ≫ F.map (ε_ X Y) ≫ η F) = _
    rw [← Category.assoc (FDRep.superBraiding v hv _ _), ← hF]
    simp only [Category.assoc, Functor.map_comp]
    rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.Monoidal.δ_μ_assoc]
  rw [h1, h2, F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η] at h3
  have h4 := congrArg (fun t : 𝟙_ (FDRep k H) ⟶ 𝟙_ (FDRep k H) => t.hom.hom.hom (1 : k)) h3
  exact (mul_one _).symm.trans (h4.trans (mul_one _))

/-- A linear involution whose trace is at least the dimension is the identity. -/
theorem eq_id_of_trace {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [CharZero k] {J : V →ₗ[k] V} (hJ : J ∘ₗ J = LinearMap.id) {n : ℕ}
    (h : LinearMap.trace k V J = n) :
    n ≤ Module.finrank k V ∧ (Module.finrank k V = n → J = LinearMap.id) := by
  let Q : V →ₗ[k] V := (2 : k)⁻¹ • (LinearMap.id - J)
  have hJ' : J * J = 1 := hJ
  have hQ : IsIdempotentElem Q := by
    change ((2 : k)⁻¹ • (1 - J)) * ((2 : k)⁻¹ • (1 - J)) = (2 : k)⁻¹ • (1 - J)
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hJ', mul_one, mul_one, one_mul]
    have h2 : (2 : k)⁻¹ * 2⁻¹ * 2 = 2⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
    rw [show (1 : V →ₗ[k] V) - J - (J - 1) = (2 : k) • (1 - J) by module, smul_smul, h2]
  have ht : LinearMap.trace k V Q = (2 : k)⁻¹ * (Module.finrank k V - n) := by
    rw [map_smul, map_sub, h, LinearMap.trace_id, smul_eq_mul]
  constructor
  · have hr := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range Q hQ)
    rw [ht] at hr
    have : (Module.finrank k V : k) = n + 2 * Module.finrank k (LinearMap.range Q) := by
      rw [← hr, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      ring
    have h3 : Module.finrank k V = n + 2 * Module.finrank k (LinearMap.range Q) := by
      exact_mod_cast this
    omega
  · intro hn
    rw [hn, sub_self, mul_zero] at ht
    have h0 : Q = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hQ ht
    have h1 : (2 : k) • Q = LinearMap.id - J := by
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    rw [h0, smul_zero] at h1
    exact (sub_eq_zero.1 h1.symm).symm

/-- A monoidal functor that respects the signed flips does not lower dimensions, and takes the
parity to the parity where it keeps the dimension. -/
theorem map_parity [CharZero k] (hu2 : u * u = 1) (hv2 : v * v = 1) (F : FDRep k G ⥤ FDRep k H)
    [F.Monoidal] [F.Linear k]
    (hF : ∀ X Y, μ F X Y ≫ F.map (FDRep.superBraiding u hu X Y) =
      FDRep.superBraiding v hv (F.obj X) (F.obj Y) ≫ μ F Y X) (X : FDRep k G) :
    Module.finrank k X ≤ Module.finrank k (F.obj X) ∧
      (Module.finrank k (F.obj X) = Module.finrank k X →
        F.map (FDRep.parity u hu X) = FDRep.parity v hv (F.obj X)) := by
  have h1 := trace_map hu2 hv2 F hF (FDRep.parity u hu X)
  have h2 : (FDRep.parity u hu X).hom.hom.hom ∘ₗ X.ρ u = LinearMap.id :=
    congr($(parity_comp_self u hu hu2 X).hom.hom.hom)
  rw [h2, LinearMap.trace_id] at h1
  have h3 : F.map (FDRep.parity u hu X) ≫ F.map (FDRep.parity u hu X) = 𝟙 _ := by
    rw [← F.map_comp, parity_comp_self u hu hu2, F.map_id]
  have h4 : (FDRep.parity v hv (F.obj X) ≫ F.map (FDRep.parity u hu X)) ≫
      FDRep.parity v hv (F.obj X) ≫ F.map (FDRep.parity u hu X) = 𝟙 _ := by
    have h5 : FDRep.parity v hv (F.obj X) ≫ F.map (FDRep.parity u hu X) =
        F.map (FDRep.parity u hu X) ≫ FDRep.parity v hv (F.obj X) :=
      Action.Hom.ext ((F.map (FDRep.parity u hu X)).comm v)
    refine (congrArg (fun t => (FDRep.parity v hv (F.obj X) ≫ F.map (FDRep.parity u hu X)) ≫ t)
      h5).trans ?_
    rw [Category.assoc, ← Category.assoc (F.map _), h3, Category.id_comp, parity_comp_self v hv hv2]
  obtain ⟨h6, h7⟩ := eq_id_of_trace (J := (F.map (FDRep.parity u hu X)).hom.hom.hom ∘ₗ
    (F.obj X).ρ v) (congr($(h4).hom.hom.hom)) h1
  refine ⟨h6, fun h => ?_⟩
  have h8 : FDRep.parity v hv (F.obj X) ≫ F.map (FDRep.parity u hu X) = 𝟙 _ := by
    ext : 3
    exact LinearMap.congr_fun (h7 h) _
  rw [← Category.id_comp (F.map _), ← parity_comp_self v hv hv2 (F.obj X), Category.assoc, h8,
    Category.comp_id]

end FurtherProofs.EmergentFermions
