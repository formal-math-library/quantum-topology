/-
Fusion families from L-operators and translations.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.OperatorMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.Intertwines
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyFamily

/-!
# Fusion families from translations

Let `N` be an algebra with L-operators `l W` in `End W ⊗ N`, such as `U` or its completion, and let
`T W` in `End W ⊗ End N` be the translations, which take an element `h` of `N` to `Δᵒᵖ h` with its
first leg on `W` (`IsTranslation`).  Then the matrices `ν_W l⁻¹ T_W l` are a fusion family
(`IsTranslation.isFusionFamily`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherNotions.QuantumDModule

section Group

private theorem fusion_scalars {G : Type*} [Group G] {r s l₁ l₂ n₁ n₂ νT : G}
    (hνT : νT * (s * r) = n₁ * n₂) (hy : r * (l₁ * l₂) = l₂ * l₁ * r) (hr₁ : Commute r n₁)
    (hr₂ : Commute r n₂) (h₁₁ : Commute l₁ n₁) (h₂₁ : Commute l₂ n₁) (h₁₂ : Commute l₁ n₂)
    (h₂₂ : Commute l₂ n₂) (hT : Commute (l₁ * l₂) νT) :
    n₁ * l₁⁻¹ * (n₂ * (l₂⁻¹ * s⁻¹)) = r * (νT * (l₁ * l₂)⁻¹) := by
  have hr : r * νT = n₁ * n₂ * s⁻¹ := by
    have e : νT = n₁ * n₂ * r⁻¹ * s⁻¹ := by rw [← hνT]; group
    rw [e, ← mul_assoc, ← mul_assoc, ← mul_assoc, hr₁.eq, mul_assoc n₁ r, hr₂.eq]
    group
  have hy' : r * (l₁ * l₂)⁻¹ = (l₂ * l₁)⁻¹ * r := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hy]; group
  have hn : Commute (l₂ * l₁)⁻¹ (n₁ * n₂) :=
    ((h₂₁.mul_left h₁₁).mul_right (h₂₂.mul_left h₁₂)).inv_left
  symm
  calc r * (νT * (l₁ * l₂)⁻¹) = r * (l₁ * l₂)⁻¹ * νT := by rw [← hT.inv_left.eq, mul_assoc]
    _ = (l₂ * l₁)⁻¹ * (n₁ * n₂ * s⁻¹) := by rw [hy', mul_assoc, hr]
    _ = n₁ * n₂ * (l₂ * l₁)⁻¹ * s⁻¹ := by rw [← mul_assoc, hn.eq]
    _ = n₁ * (n₂ * l₁⁻¹) * l₂⁻¹ * s⁻¹ := by group
    _ = n₁ * (l₁⁻¹ * n₂) * l₂⁻¹ * s⁻¹ := by rw [h₁₂.inv_left.eq]
    _ = _ := by group

private theorem fusion_abstract {G : Type*} [Group G] {M : Type*} [Monoid M] (p : G →* Mˣ)
    {r s l₁ l₂ n₁ n₂ νT : G} {T₁ T₂ : M}
    (hνT : νT * (s * r) = n₁ * n₂) (hy : r * (l₁ * l₂) = l₂ * l₁ * r) (hr₁ : Commute r n₁)
    (hr₂ : Commute r n₂) (h₁₁ : Commute l₁ n₁) (h₂₁ : Commute l₂ n₁) (h₁₂ : Commute l₁ n₂)
    (h₂₂ : Commute l₂ n₂) (hT : Commute (l₁ * l₂) νT)
    (hT₁L : SemiconjBy T₁ (p l₂).val (p (s * l₂)).val)
    (hT₂L : T₂ * (p l₁).val = (p (r * l₁)).val * T₂) (hn₂T : Commute (p n₂).val T₁) :
    (p (n₁ * l₁⁻¹)).val * T₁ * (p l₁).val * (p r).val *
        ((p (n₂ * l₂⁻¹)).val * T₂ * (p l₂).val) =
      (p r).val * ((p (νT * (l₁ * l₂)⁻¹)).val * (T₁ * T₂) * (p (l₁ * l₂)).val) := by
  have hT₁L' : T₁ * (p l₂⁻¹).val = (p (l₂⁻¹ * s⁻¹)).val * T₁ := by
    have h := hT₁L.units_inv_right
    rw [← map_inv p, ← map_inv p, mul_inv_rev] at h
    exact h
  have hmid : l₁ * r * (n₂ * l₂⁻¹) = n₂ * (l₂⁻¹ * (r * l₁)) := by
    have e : l₂⁻¹ * (r * l₁) = l₁ * r * l₂⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← hy]; group
    rw [e, ← mul_assoc (l₁ * r), mul_assoc l₁, hr₂.eq, ← mul_assoc, h₁₂.eq]
    group
  calc (p (n₁ * l₁⁻¹)).val * T₁ * (p l₁).val * (p r).val *
        ((p (n₂ * l₂⁻¹)).val * T₂ * (p l₂).val)
      = (p (n₁ * l₁⁻¹)).val * T₁ * (p (l₁ * r * (n₂ * l₂⁻¹))).val * T₂ * (p l₂).val := by
        simp only [map_mul, Units.val_mul, mul_assoc]
    _ = (p (n₁ * l₁⁻¹)).val * (T₁ * (p n₂).val) * (p l₂⁻¹).val * ((p (r * l₁)).val * T₂) *
          (p l₂).val := by
        simp only [hmid, map_mul, Units.val_mul, mul_assoc]
    _ = (p (n₁ * l₁⁻¹)).val * (p n₂).val * (T₁ * (p l₂⁻¹).val) * (T₂ * (p l₁).val) *
          (p l₂).val := by
        rw [← hn₂T.eq, ← hT₂L]; simp only [mul_assoc]
    _ = (p (n₁ * l₁⁻¹ * (n₂ * (l₂⁻¹ * s⁻¹)))).val * (T₁ * T₂) * (p (l₁ * l₂)).val := by
        rw [hT₁L']; simp only [map_mul, Units.val_mul, mul_assoc]
    _ = _ := by
        rw [fusion_scalars hνT hy hr₁ hr₂ h₁₁ h₂₁ h₁₂ h₂₂ hT]
        simp only [map_mul, Units.val_mul, mul_assoc]

private theorem cross_scalars {G : Type*} [Group G] {r s l₁ l₂ m₁ n : G}
    (hy : r * (l₁ * l₂) = l₂ * l₁ * r) (hx : l₂ * s * m₁ = m₁ * s * l₂) (hr : Commute r n)
    (hs : Commute s n) (hl : Commute l₁ n) (hm : Commute m₁ n) :
    s * (m₁ * l₁) * r * (n * l₂⁻¹) = n * l₂⁻¹ * (m₁ * s * (r * l₁)) := by
  have h : l₂⁻¹ * (m₁ * s * (r * l₁)) = s * (m₁ * l₁) * r * l₂⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul]
    calc m₁ * s * (r * l₁) = m₁ * s * (r * (l₁ * l₂)) * l₂⁻¹ := by group
      _ = m₁ * s * l₂ * l₁ * r * l₂⁻¹ := by rw [hy]; group
      _ = l₂ * (s * (m₁ * l₁) * r * l₂⁻¹) := by rw [← hx]; group
  have hc : Commute (s * (m₁ * l₁) * r) n := (hs.mul_left (hm.mul_left hl)).mul_left hr
  rw [← mul_assoc _ n, hc.eq, mul_assoc n l₂⁻¹, h, mul_assoc n]

private theorem cross_abstract {G : Type*} [Group G] {M : Type*} [Monoid M] (p : G →* Mˣ)
    {r s l₁ l₂ m₁ n : G} {T : M} (hy : r * (l₁ * l₂) = l₂ * l₁ * r)
    (hy' : s * (l₂ * l₁) = l₁ * l₂ * s) (hx : l₂ * s * m₁ = m₁ * s * l₂) (hr : Commute r n)
    (hs : Commute s n) (hl : Commute l₁ n) (hm : Commute m₁ n)
    (hTm : SemiconjBy T (p m₁).val (p (m₁ * s)).val)
    (hTl : SemiconjBy T (p l₁).val (p (r * l₁)).val) :
    (p s).val * (p (m₁ * l₁)).val * (p r).val * ((p (n * l₂⁻¹)).val * T * (p l₂).val) =
      (p (n * l₂⁻¹)).val * T * (p l₂).val * (p s).val * (p (m₁ * l₁)).val * (p s⁻¹).val := by
  have hT : T * (p (m₁ * l₁)).val = (p (m₁ * s * (r * l₁))).val * T := by
    have h := hTm.mul_right hTl
    rwa [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul] at h
  have h₁ : l₂ * s * (m₁ * l₁) * s⁻¹ = m₁ * l₁ * l₂ := by
    calc l₂ * s * (m₁ * l₁) * s⁻¹ = l₂ * s * m₁ * l₁ * s⁻¹ := by group
      _ = m₁ * (s * (l₂ * l₁)) * s⁻¹ := by rw [hx]; group
      _ = _ := by rw [hy']; group
  calc (p s).val * (p (m₁ * l₁)).val * (p r).val * ((p (n * l₂⁻¹)).val * T * (p l₂).val)
      = (p (s * (m₁ * l₁) * r * (n * l₂⁻¹))).val * T * (p l₂).val := by
        simp only [map_mul, Units.val_mul, mul_assoc]
    _ = (p (n * l₂⁻¹)).val * (T * (p (m₁ * l₁)).val) * (p l₂).val := by
        rw [cross_scalars hy hx hr hs hl hm, hT]
        simp only [map_mul, Units.val_mul, mul_assoc]
    _ = (p (n * l₂⁻¹)).val * T * (p (l₂ * s * (m₁ * l₁) * s⁻¹)).val := by
        rw [h₁]
        simp only [map_mul, Units.val_mul, mul_assoc]
    _ = _ := by simp only [map_mul, Units.val_mul, mul_assoc]

end Group

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {N : Type*} [Ring N] [Algebra k N]

/-- L-operators and translations of an algebra. -/
structure IsTranslation (l : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] N)ˣ)
    (T : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] Module.End k N) : Prop where
  /-- The L-operator of the trivial module. -/
  lop_trivial : l (FDRep.trivial k U) 𝓡.trivial_mem = 1
  /-- The L-operators are natural. -/
  lop_natural : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
    IsRepHom V.ρ W.ρ f → Intertwines f (l V hV).val (l W hW).val
  /-- The L-operator of a tensor product. -/
  lop_tensor : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    (l (V.tensor W) (𝓡.tensor_mem V W hV hW)).val =
      firstLeg k V.V W.V N (l V hV).val * secondLeg k V.V W.V N (l W hW).val
  /-- The translation of the trivial module. -/
  trivial : T (FDRep.trivial k U) 𝓡.trivial_mem = 1
  /-- The translations are natural. -/
  natural : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
    IsRepHom V.ρ W.ρ f → Intertwines f (T V hV) (T W hW)
  /-- The translation of a tensor product. -/
  tensor : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    firstLeg k V.V W.V _ (T V hV) * secondLeg k V.V W.V _ (T W hW) =
      T (V.tensor W) (𝓡.tensor_mem V W hV hW)
  /-- A translation past an L-operator costs `R`. -/
  move : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    secondLeg k V.V W.V _ (T W hW) * leftMul k _ N (firstLeg k V.V W.V N (l V hV).val) =
      leftMul k _ N ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V N (l V hV).val) *
        secondLeg k V.V W.V _ (T W hW)

variable {𝓡}

/-- The matrix `ν_W l⁻¹ T_W l`. -/
def differential (l : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] N)ˣ)
    (T : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] Module.End k N) (W : Hopf.FDRep k U)
    (hW : 𝓡.category W) : Module.End k W.V ⊗[k] Module.End k N :=
  leftMul k W.V N ((𝓡.ribbon W hW).val ⊗ₜ[k] 1 * (l W hW)⁻¹.val) * T W hW *
    leftMul k W.V N (l W hW).val

section Legs

variable {X E F : Type*} [Ring X] [Algebra k X] [AddCommGroup E] [Module k E] [AddCommGroup F]
  [Module k F]

/-- A scalar matrix on the second factor commutes with the matrices on the first. -/
theorem commute_secondLeg_scalar (g : Module.End k F) (t : Module.End k E ⊗[k] X) :
    Commute (secondLeg k E F X (g ⊗ₜ[k] 1)) (firstLeg k E F X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | tmul f u =>
    simp only [firstLeg_tmul, secondLeg_tmul, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] u) (TensorProduct.ext' fun _ _ => rfl)

/-- A scalar matrix on the first factor commutes with the matrices on the second. -/
theorem commute_firstLeg_scalar (f : Module.End k E) (t : Module.End k F ⊗[k] X) :
    Commute (firstLeg k E F X (f ⊗ₜ[k] 1)) (secondLeg k E F X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | tmul g u =>
    simp only [firstLeg_tmul, secondLeg_tmul, commute_iff_eq,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] u) (TensorProduct.ext' fun _ _ => rfl)

/-- The Yang–Baxter equation with the two factors exchanged. -/
theorem flip_yangBaxter {r : Module.End k (F ⊗[k] E)} {a : Module.End k F ⊗[k] X}
    {b : Module.End k E ⊗[k] X} (h : r ⊗ₜ[k] 1 * (firstLeg k F E X a * secondLeg k F E X b) =
      secondLeg k F E X b * firstLeg k F E X a * r ⊗ₜ[k] 1) :
    (TensorProduct.comm k F E).conj r ⊗ₜ[k] 1 * (secondLeg k E F X a * firstLeg k E F X b) =
      firstLeg k E F X b * secondLeg k E F X a * (TensorProduct.comm k F E).conj r ⊗ₜ[k] 1 := by
  have h' := congrArg (conjLeg X (TensorProduct.comm k F E)) h
  rwa [map_mul, map_mul, map_mul, map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at h'

variable (X) in
/-- The action of the ribbon element as a unit over `X`. -/
def ribbonUnit (W : Hopf.FDRep k U) (hW : 𝓡.category W) : (Module.End k W.V ⊗[k] X)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft :
    Module.End k W.V →ₐ[k] Module.End k W.V ⊗[k] X).toMonoidHom (𝓡.ribbon W hW)

variable (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- `Δ(ν) R₂₁ R = ν ⊗ ν`, over an algebra. -/
theorem ribbonUnit_tensor : ribbonUnit X (V.tensor W) (𝓡.tensor_mem V W hV hW) *
    (scalarUnit X (𝓡.rMatrixSwap V W hV hW) * scalarUnit X (𝓡.rMatrix V W hV hW)) =
      Units.map (firstLeg k V.V W.V X).toMonoidHom (ribbonUnit X V hV) *
        Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonUnit X W hW) := by
  refine Units.ext ?_
  change (𝓡.ribbon (V.tensor W) _).val ⊗ₜ[k] (1 : X) *
      ((𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1) =
    firstLeg k V.V W.V X ((𝓡.ribbon V hV).val ⊗ₜ[k] 1) *
      secondLeg k V.V W.V X ((𝓡.ribbon W hW).val ⊗ₜ[k] 1)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, firstLeg_tmul,
    secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  refine congrArg₂ (· ⊗ₜ[k] ·) ((𝓡.ribbon_tensor V W hV hW).trans ?_) (by simp)
  exact TensorProduct.ext' fun _ _ => rfl

/-- `R` commutes with `ν ⊗ 1`. -/
theorem commute_scalarUnit_firstLeg : Commute (scalarUnit X (𝓡.rMatrix V W hV hW))
    (Units.map (firstLeg k V.V W.V X).toMonoidHom (ribbonUnit X V hV)) := Units.ext <| by
  change (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : X) *
      firstLeg k V.V W.V X ((𝓡.ribbon V hV).val ⊗ₜ[k] 1) =
    firstLeg k V.V W.V X ((𝓡.ribbon V hV).val ⊗ₜ[k] 1) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1
  rw [firstLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (· ⊗ₜ[k] _)
    (𝓡.rMatrix_natural_left V W hV hW hV (𝓡.ribbon_isRepHom V hV)).symm

/-- `R` commutes with `1 ⊗ ν`. -/
theorem commute_scalarUnit_secondLeg : Commute (scalarUnit X (𝓡.rMatrix V W hV hW))
    (Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonUnit X W hW)) := Units.ext <| by
  change (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : X) *
      secondLeg k V.V W.V X ((𝓡.ribbon W hW).val ⊗ₜ[k] 1) =
    secondLeg k V.V W.V X ((𝓡.ribbon W hW).val ⊗ₜ[k] 1) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1
  rw [secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (· ⊗ₜ[k] _)
    (𝓡.rMatrix_natural_right V W hV hW hW (𝓡.ribbon_isRepHom W hW)).symm

/-- `R₂₁` commutes with `1 ⊗ ν`. -/
theorem commute_swap_secondLeg : Commute (scalarUnit X (𝓡.rMatrixSwap V W hV hW))
    (Units.map (secondLeg k V.V W.V X).toMonoidHom (ribbonUnit X W hW)) := Units.ext <| by
  change (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : X) *
      secondLeg k V.V W.V X ((𝓡.ribbon W hW).val ⊗ₜ[k] 1) =
    secondLeg k V.V W.V X ((𝓡.ribbon W hW).val ⊗ₜ[k] 1) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1
  rw [secondLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (· ⊗ₜ[k] _)
    (𝓡.rMatrixSwap_natural_right V W hV hW hW (𝓡.ribbon_isRepHom W hW)).symm

end Legs

section Differential

variable (l : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] N)ˣ)
  (T : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] Module.End k N)
  (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The matrix `ν_V l⁻¹ T_V l` on the first of two factors. -/
theorem firstLeg_differential : firstLeg k V.V W.V _ (differential l T V hV) =
    (Units.map (leftMul k _ N).toMonoidHom
        (Units.map (firstLeg k V.V W.V N).toMonoidHom (ribbonUnit N V hV) *
          (Units.map (firstLeg k V.V W.V N).toMonoidHom (l V hV))⁻¹)).val *
      firstLeg k V.V W.V _ (T V hV) *
      (Units.map (leftMul k _ N).toMonoidHom
        (Units.map (firstLeg k V.V W.V N).toMonoidHom (l V hV))).val := by
  rw [differential, map_mul, map_mul]
  refine congrArg₂ (· * ·) (congrArg (· * _) ?_) (map_id_firstLeg (Algebra.lmul k N) _).symm
  refine (map_id_firstLeg (Algebra.lmul k N) _).symm.trans ?_
  rw [map_mul (firstLeg k V.V W.V N)]
  rfl

/-- The matrix `ν_W l⁻¹ T_W l` on the second of two factors. -/
theorem secondLeg_differential : secondLeg k V.V W.V _ (differential l T W hW) =
    (Units.map (leftMul k _ N).toMonoidHom
        (Units.map (secondLeg k V.V W.V N).toMonoidHom (ribbonUnit N W hW) *
          (Units.map (secondLeg k V.V W.V N).toMonoidHom (l W hW))⁻¹)).val *
      secondLeg k V.V W.V _ (T W hW) *
      (Units.map (leftMul k _ N).toMonoidHom
        (Units.map (secondLeg k V.V W.V N).toMonoidHom (l W hW))).val := by
  rw [differential, map_mul, map_mul]
  refine congrArg₂ (· * ·) (congrArg (· * _) ?_) (map_id_secondLeg (Algebra.lmul k N) _).symm
  refine (map_id_secondLeg (Algebra.lmul k N) _).symm.trans ?_
  rw [map_mul (secondLeg k V.V W.V N)]
  rfl

end Differential

namespace IsTranslation

variable {l : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] N)ˣ}
  {T : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] Module.End k N} (h : IsTranslation 𝓡 l T)
  (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

include h

/-- The ribbon element commutes with the L-operators. -/
theorem commute_ribbonUnit : Commute (ribbonUnit N W hW) (l W hW) := Units.ext <| by
  have e := h.lop_natural W W hW hW _ (𝓡.ribbon_isRepHom W hW)
  rw [Intertwines, llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at e
  exact e

/-- The Yang–Baxter equation of the L-operators. -/
theorem yangBaxter : (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        (firstLeg k V.V W.V N (l V hV).val * secondLeg k V.V W.V N (l W hW).val) =
      secondLeg k V.V W.V N (l W hW).val * firstLeg k V.V W.V N (l V hV).val *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  have e := rMatrix_mul_of_intertwines V W hV hW (h.lop_natural (V.tensor W) (W.tensor V)
    (𝓡.tensor_mem V W hV hW) (𝓡.tensor_mem W V hW hV) _ (𝓡.isRepHom_braidingEquiv V W hV hW))
  refine (congrArg (_ * ·) (h.lop_tensor V W hV hW).symm).trans (e.trans (congrArg (· * _) ?_))
  exact (congrArg _ (h.lop_tensor W V hW hV)).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (conjLeg_comm_firstLeg _) (conjLeg_comm_secondLeg _)))

/-- A translation on the first factor past an L-operator on the second costs `R₂₁`. -/
theorem move_first :
    firstLeg k V.V W.V _ (T V hV) * leftMul k _ N (secondLeg k V.V W.V N (l W hW).val) =
      leftMul k _ N ((𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V N (l W hW).val) *
        firstLeg k V.V W.V _ (T V hV) := by
  have e := congrArg (conjLeg (Module.End k N) (TensorProduct.comm k W.V V.V)) (h.move W V hW hV)
  rw [map_mul, map_mul, conjLeg_leftMul, conjLeg_leftMul, map_mul, conjLeg_comm_firstLeg,
    conjLeg_comm_secondLeg] at e
  exact e

/-- The fusion of the matrices `ν_W l⁻¹ T_W l`. -/
theorem fusion_differential :
    firstLeg k V.V W.V _ (differential l T V hV) *
        ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1) *
        secondLeg k V.V W.V _ (differential l T W hW) =
      ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1) *
        differential l T (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  let p : (Module.End k (V.V ⊗[k] W.V) ⊗[k] N)ˣ →*
      (Module.End k (V.V ⊗[k] W.V) ⊗[k] Module.End k N)ˣ := Units.map (leftMul k _ N).toMonoidHom
  set l₁ := Units.map (firstLeg k V.V W.V N).toMonoidHom (l V hV)
  set l₂ := Units.map (secondLeg k V.V W.V N).toMonoidHom (l W hW)
  set n₁ := Units.map (firstLeg k V.V W.V N).toMonoidHom (ribbonUnit N V hV)
  set n₂ := Units.map (secondLeg k V.V W.V N).toMonoidHom (ribbonUnit N W hW)
  have hlT : l₁ * l₂ = l (V.tensor W) (𝓡.tensor_mem V W hV hW) :=
    Units.ext (h.lop_tensor V W hV hW).symm
  have hcT : Commute (l₁ * l₂) (ribbonUnit N (V.tensor W) (𝓡.tensor_mem V W hV hW)) := by
    rw [hlT]
    exact (h.commute_ribbonUnit _ _).symm
  have hn₂T : Commute (p n₂).val (firstLeg k V.V W.V _ (T V hV)) := by
    have e : (p n₂).val = secondLeg k V.V W.V (Module.End k N) ((𝓡.ribbon W hW).val ⊗ₜ[k] 1) :=
      (map_id_secondLeg (Algebra.lmul k N) _).trans (congrArg _ (leftMul_tmul_one _))
    rw [e]
    exact commute_secondLeg_scalar _ _
  have h₃ : differential l T (V.tensor W) (𝓡.tensor_mem V W hV hW) =
      (p (ribbonUnit N (V.tensor W) (𝓡.tensor_mem V W hV hW) * (l₁ * l₂)⁻¹)).val *
        (firstLeg k V.V W.V _ (T V hV) * secondLeg k V.V W.V _ (T W hW)) *
          (p (l₁ * l₂)).val := by
    rw [differential, h.tensor, hlT]
    rfl
  have key := fusion_abstract p (ribbonUnit_tensor V W hV hW)
    (Units.ext (h.yangBaxter V W hV hW) : scalarUnit N (𝓡.rMatrix V W hV hW) * (l₁ * l₂) =
      l₂ * l₁ * scalarUnit N (𝓡.rMatrix V W hV hW))
    (commute_scalarUnit_firstLeg V W hV hW) (commute_scalarUnit_secondLeg V W hV hW)
    ((h.commute_ribbonUnit V hV).symm.map _)
    ((Units.ext (commute_firstLeg_scalar _ _) : Commute n₁ l₂).symm)
    ((Units.ext (commute_secondLeg_scalar _ _) : Commute n₂ l₁).symm)
    ((h.commute_ribbonUnit W hW).symm.map _) hcT (h.move_first V W hV hW) (h.move V W hV hW) hn₂T
  rw [firstLeg_differential, secondLeg_differential, h₃, ← leftMul_tmul_one]
  exact key

/-- **The matrices `ν_W l⁻¹ T_W l` are a fusion family.** -/
theorem isFusionFamily : 𝓡.IsFusionFamily (differential l T) where
  trivial := by
    have e : (𝓡.ribbon (FDRep.trivial k U) 𝓡.trivial_mem).val ⊗ₜ[k] (1 : N) = 1 :=
      congrArg (· ⊗ₜ[k] (1 : N)) (𝓡.ribbon_trivial 𝓡.trivial_mem)
    rw [differential, h.lop_trivial, h.trivial, inv_one, Units.val_one, mul_one, mul_one, map_one,
      mul_one]
    exact (congrArg (leftMul k k N) e).trans (map_one _)
  natural V W hV hW f hf := by
    have hl := h.lop_natural V W hV hW f hf
    have e : ∀ {Y : Module.End k V.V ⊗[k] N} {Z : Module.End k W.V ⊗[k] N}, Intertwines f Y Z →
        Intertwines f (leftMul k V.V N Y) (leftMul k W.V N Z) := fun {Y Z} hYZ => by
      have e : ∀ {E F : Type _} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
          (g : E →ₗ[k] F) (t : E ⊗[k] N),
          g.rTensor (Module.End k N) ((Algebra.lmul k N).toLinearMap.lTensor E t) =
            (Algebra.lmul k N).toLinearMap.lTensor F (g.rTensor N t) := fun g t => by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          LinearMap.lTensor_comp_rTensor]
      unfold Intertwines at hYZ ⊢
      rw [leftMul, leftMul, map_id_eq_lTensor, map_id_eq_lTensor, e, e, hYZ]
    exact ((e ((Intertwines.of_comp (𝓡.ribbon_natural V W hV hW f hf)).mul hl.inv)).mul
      (h.natural V W hV hW f hf)).mul (e hl)
  fusion := h.fusion_differential

/-- **The matrices `ν_W l⁻¹ T_W l` and the left multiplication by `l⁻_W l_W` are crossed**, for
L-operators `l⁻` of `R₂₁`. -/
theorem isCrossed {m : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] N)ˣ}
    (hx : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      secondLeg k V.V W.V N (l W hW).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          firstLeg k V.V W.V N (m V hV).val =
        firstLeg k V.V W.V N (m V hV).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V N (l W hW).val)
    (hT : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      secondLeg k V.V W.V _ (T W hW) * leftMul k _ N (firstLeg k V.V W.V N (m V hV).val) =
        leftMul k _ N (firstLeg k V.V W.V N (m V hV).val *
          (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1) * secondLeg k V.V W.V _ (T W hW)) :
    𝓡.IsCrossed (differential l T)
      fun W hW => leftMul k W.V N ((m W hW).val * (l W hW).val) := fun V W hV hW => by
  let p : (Module.End k (V.V ⊗[k] W.V) ⊗[k] N)ˣ →*
      (Module.End k (V.V ⊗[k] W.V) ⊗[k] Module.End k N)ˣ := Units.map (leftMul k _ N).toMonoidHom
  set l₁ := Units.map (firstLeg k V.V W.V N).toMonoidHom (l V hV)
  set l₂ := Units.map (secondLeg k V.V W.V N).toMonoidHom (l W hW)
  set m₁ := Units.map (firstLeg k V.V W.V N).toMonoidHom (m V hV)
  set n := Units.map (secondLeg k V.V W.V N).toMonoidHom (ribbonUnit N W hW)
  set r := scalarUnit N (𝓡.rMatrix V W hV hW)
  set s := scalarUnit N (𝓡.rMatrixSwap V W hV hW)
  have hb : firstLeg k V.V W.V _ (leftMul k V.V N ((m V hV).val * (l V hV).val)) =
      (p (m₁ * l₁)).val := by
    refine (map_id_firstLeg (Algebra.lmul k N) _).symm.trans ?_
    rw [map_mul (firstLeg k V.V W.V N)]
    rfl
  have key := cross_abstract p (r := r) (s := s) (l₁ := l₁) (l₂ := l₂) (m₁ := m₁) (n := n)
    (Units.ext (h.yangBaxter V W hV hW))
    (Units.ext (flip_yangBaxter (h.yangBaxter W V hW hV)))
    (Units.ext (hx V W hV hW)) (commute_scalarUnit_secondLeg V W hV hW)
    (commute_swap_secondLeg V W hV hW)
    ((Units.ext (commute_secondLeg_scalar _ _) : Commute n l₁).symm)
    ((Units.ext (commute_secondLeg_scalar _ _) : Commute n m₁).symm) (hT V W hV hW)
    (h.move V W hV hW)
  have e : ∀ g : Module.End k (V.V ⊗[k] W.V), g ⊗ₜ[k] (1 : Module.End k N) =
      leftMul k _ N (g ⊗ₜ[k] 1) := fun g => (leftMul_tmul_one g).symm
  have hA := secondLeg_differential l T V W hW
  exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (e _) hb) (e _)) hA).trans
    (key.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) hA (e _)) hb) (e _)).symm)

/-- `D_q(U)` acts on an algebra with L-operators and translations. -/
theorem exists_action {m : ∀ W, 𝓡.category W → (Module.End k W.V ⊗[k] N)ˣ}
    (hx : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      secondLeg k V.V W.V N (l W hW).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          firstLeg k V.V W.V N (m V hV).val =
        firstLeg k V.V W.V N (m V hV).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V N (l W hW).val)
    (hT : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      secondLeg k V.V W.V _ (T W hW) * leftMul k _ N (firstLeg k V.V W.V N (m V hV).val) =
        leftMul k _ N (firstLeg k V.V W.V N (m V hV).val *
          (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1) * secondLeg k V.V W.V _ (T W hW))
    (hm : 𝓡.IsFusionFamily fun W hW => (m W hW).val * (l W hW).val) :
    ∃ φ : 𝓡.EllipticDouble →ₐ[k] Module.End k N, ∀ (W : Hopf.FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matB 𝓡 W hW) =
        leftMul k W.V N ((m W hW).val * (l W hW).val) := by
  obtain ⟨φ, hφ⟩ := EllipticDouble.exists_algHom h.isFusionFamily (hm.map (Algebra.lmul k N))
    (h.isCrossed hx hT)
  exact ⟨φ, fun W hW => (hφ W hW).2⟩

end IsTranslation

end FurtherNotions.QuantumDModule

end
