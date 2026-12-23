import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Lifting

/-!
# Kodaira–Spencer classes of families of torsors

Lifts of a derivation of the parameters to the two charts of a family of torsors differ over the
overlap by a row of the adjoint bundle: the Kodaira–Spencer class of the derivation. The class is
defined along maps of families, so that it can be taken at a point of the parameters with values in
a field.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.IsKodairaSpencer`: the class.

## Main results

* `SatakeTheory.CoarseFunctor.IsTorsorDerivation.exists_derivation`: a derivation along a map of
  torsors extends to the target.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.IsKodairaSpencer.extend`: so do the classes.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.isKodairaSpencer_zero_iff`: the classes of zero are
  the coboundaries.
-/

noncomputable section

open TensorProduct Module TrivSqZeroExt
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.CoarseFunctor (IsTorsorDerivation paramDerivation paramDerivation_map
  rTensor_smul_param)

universe u

namespace SatakeTheory.CoarseFunctor.IsTorsorDerivation

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {g : AffineTorsor.Hom ψ P P'} {δ : P →ₗ[k] P'}

/-- **A derivation along a map of torsors extends to the target.** -/
theorem exists_derivation {D : Derivation k B' B'}
    (h : IsTorsorDerivation g ((D : B' →ₗ[k] B') ∘ₗ ψ.toLinearMap) δ) :
    ∃ δ' : Derivation k P'.A P'.A, P'.IsConnectionOver D δ' ∧ ∀ a, δ' (g.toAlgHom a) = δ a := by
  let ι : B' →ₐ[k] P'.A := IsScalarTower.toAlgHom k B' P'.A
  have h1 : δ 1 = 0 := by simpa using h.leibniz 1 1
  let u : P.A →ₐ[k] DualNumber P'.A :=
    AlgHom.ofLinearMap
      ((inlAlgHom k P'.A P'.A).toLinearMap ∘ₗ g.toAlgHom.toLinearMap +
        (inrHom P'.A P'.A).restrictScalars k ∘ₗ δ)
      (by ext <;> simp [h1]) fun a b ↦ by
        ext
        · simp
        · simp [h.leibniz, mul_comm, add_comm]
  let v : B' →ₐ[k] DualNumber P'.A :=
    AlgHom.ofLinearMap
      ((inlAlgHom k P'.A P'.A).toLinearMap ∘ₗ ι.toLinearMap +
        (inrHom P'.A P'.A).restrictScalars k ∘ₗ (ι.toLinearMap ∘ₗ D.toLinearMap))
      (by ext <;> simp) fun a b ↦ by ext <;> simp [mul_comm]
  obtain ⟨G, ⟨hGf, hGb⟩, -⟩ := g.existsUnique_algHom u v fun b ↦ by
    ext
    · simp [u, v, ι, g.map_algebraMap]
    · simp [u, v, ι, h.apply_algebraMap]
  have hf : ∀ a, G (g.toAlgHom a) = u a := fun a ↦ DFunLike.congr_fun hGf a
  have hb : ∀ b, G (algebraMap B' P'.A b) = v b := fun b ↦ DFunLike.congr_fun hGb b
  have hfst : ∀ x, (G x).fst = x :=
    DFunLike.congr_fun (f := (fstHom k P'.A P'.A).comp G) (g := AlgHom.id k P'.A)
      (g.algHom_ext (fun a ↦ by simp [hf, u]) fun b ↦ by simp [hb, v, ι])
  let δ' : Derivation k P'.A P'.A :=
    Derivation.mk' ((sndHom P'.A P'.A).restrictScalars k ∘ₗ G.toLinearMap)
      fun a b ↦ by simp [hfst, mul_comm]
  have hδf : ∀ a, δ' (g.toAlgHom a) = δ a := fun a ↦ by
    show (G (g.toAlgHom a)).snd = _
    rw [hf]
    simp [u]
  have hδb : ∀ b, δ' (algebraMap B' P'.A b) = algebraMap B' P'.A (D b) := fun b ↦ by
    show (G (algebraMap B' P'.A b)).snd = _
    rw [hb]
    simp [v, ι, Algebra.algebraMap_eq_smul_one]
  refine ⟨δ', ⟨LinearMap.ext fun x ↦ ?_, hδb⟩, hδf⟩
  have hr : ∀ z w : P'.A ⊗[k] H, δ'.toLinearMap.rTensor H (z * w) =
      z * δ'.toLinearMap.rTensor H w + w * δ'.toLinearMap.rTensor H z := fun z w ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]; abel
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, mul_add, hp, hq]; abel
      | tmul a' b' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm b' b]
  show δ'.toLinearMap.rTensor H (P'.coaction.coact x) = P'.coaction.coact (δ' x)
  induction x using g.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul b a =>
    have hb' : ∀ b, P'.coaction.coact (algebraMap B' P'.A b) = algebraMap B' P'.A b ⊗ₜ 1 :=
      fun b ↦ RightComodule.mem_invariants.mp (P'.isTorsor.isInvariantOver b)
    have key : δ'.toLinearMap.rTensor H (g.toAlgHom.toLinearMap.rTensor H (P.coaction.coact a)) =
        P'.coaction.coact (δ a) := by
      rw [← h.isEquivariant.apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      exact congrArg (fun φ : P →ₗ[k] P' ↦ φ.rTensor H (P.coaction.coact a)) (LinearMap.ext hδf)
    have hfa : P'.coaction.coact (g.toAlgHom a) =
        g.toAlgHom.toLinearMap.rTensor H (P.coaction.coact a) := (g.isEquivariant.apply a).symm
    rw [P'.isAlgebraCoaction.coact_mul, hr, hb', LinearMap.rTensor_tmul, hfa, key,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, P'.isAlgebraCoaction.coact_mul,
      P'.isAlgebraCoaction.coact_mul, Derivation.coeFn_coe, hδb, hδf, hb', hb', hfa]

end SatakeTheory.CoarseFunctor.IsTorsorDerivation

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {n : ℕ} {d : Fin n → Fin n → H}
  {b : Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]

/-- `κ` is a **Kodaira–Spencer class** of the derivation `w` of the parameters along a map of
families: lifts of `w` to the charts differ by `κ` on the overlap. -/
def Hom.IsKodairaSpencer (h : Hom f T T') (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (w : R →ₗ[k] R') (κ : T'.P.rows fun i l ↦ antipode k (d l i)) : Prop :=
  ∃ (δ₀ : T.P₀ →ₗ[k] T'.P₀) (δ₁ : T.P₁ →ₗ[k] T'.P₁) (ε₀ ε₁ : T.P →ₗ[k] T'.P),
    IsTorsorDerivation h.hom₀ (w.rTensor C.A₀) δ₀ ∧
    IsTorsorDerivation h.hom₁ (w.rTensor C.A₁) δ₁ ∧
    IsTorsorDerivation h.homOverlap (w.rTensor C.A) ε₀ ∧
    IsTorsorDerivation h.homOverlap (w.rTensor C.A) ε₁ ∧
    (∀ a, ε₀ (T.ι₀.toAlgHom a) = T'.ι₀.toAlgHom (δ₀ a)) ∧
    (∀ a, ε₁ (T.ι₁.toAlgHom a) = T'.ι₁.toAlgHom (δ₁ a)) ∧
    ∀ a, ε₀ a = ε₁ a + T'.P.rowDerivation hb κ (h.map a)

variable {h : Hom f T T'} {hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j}
  {w w' : R →ₗ[k] R'} {κ κ' : T'.P.rows fun i l ↦ antipode k (d l i)}

/-- Kodaira–Spencer classes add up. -/
theorem Hom.IsKodairaSpencer.add (hκ : h.IsKodairaSpencer hb w κ)
    (hκ' : h.IsKodairaSpencer hb w' κ') : h.IsKodairaSpencer hb (w + w') (κ + κ') := by
  obtain ⟨δ₀, δ₁, ε₀, ε₁, h₀, h₁, g₀, g₁, e₀, e₁, e⟩ := hκ
  obtain ⟨δ₀', δ₁', ε₀', ε₁', h₀', h₁', g₀', g₁', e₀', e₁', e'⟩ := hκ'
  simp only [Hom.IsKodairaSpencer, LinearMap.rTensor_add]
  refine ⟨_, _, _, _, h₀.add h₀', h₁.add h₁', g₀.add g₀', g₁.add g₁', fun a ↦ ?_, fun a ↦ ?_,
    fun a ↦ ?_⟩
  · simp [e₀, e₀']
  · simp [e₁, e₁']
  · simp [e, e', map_add]
    abel

omit [Algebra.FiniteType k H] in
/-- A derivation along a map of families extends to the target on each chart. -/
theorem exists_isTorsorDerivation_id {A : Type u} [CommRing A] [Algebra k A]
    {D : Derivation k R' R'} {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    {g : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A)) P P'} {δ : P →ₗ[k] P'}
    (h : IsTorsorDerivation g (((D : R' →ₗ[k] R') ∘ₗ f.toLinearMap).rTensor A) δ)
    {ψ : R' ⊗[k] A →ₐ[k] R' ⊗[k] A} {i : AffineTorsor.Hom ψ P' P'} (hi : ∀ a, i.toAlgHom a = a) :
    ∃ δ' : P' →ₗ[k] P', IsTorsorDerivation i ((D : R' →ₗ[k] R').rTensor A) δ' ∧
      ∀ a, δ' (g.toAlgHom a) = δ a := by
  obtain ⟨δ', hc, hδ'⟩ := IsTorsorDerivation.exists_derivation (D := paramDerivation D A) (g := g)
    (δ := δ) (by
      convert h using 1
      rw [LinearMap.rTensor_comp]
      rfl)
  exact ⟨δ', ⟨fun a b ↦ by simp [hi], hc.isEquivariant, hc.apply_algebraMap⟩, hδ'⟩

omit [Algebra.FiniteType k H] in
/-- Derivations of two torsors that agree on the image of a torsor agree. -/
theorem apply_eq_of_hom {B B₀ B' : Type u} [CommRing B] [Algebra k B] [CommRing B₀] [Algebra k B₀]
    [CommRing B'] [Algebra k B'] {ι : B₀ →ₐ[k] B'} {φ : B →ₐ[k] B₀} {P : AffineTorsor k H B}
    {P₀ : AffineTorsor k H B₀} {P' : AffineTorsor k H B'} {i : AffineTorsor.Hom ι P₀ P'}
    (g : AffineTorsor.Hom φ P P₀) {χ₀ : B₀ →ₐ[k] B₀} {χ : B' →ₐ[k] B'}
    {j₀ : AffineTorsor.Hom χ₀ P₀ P₀} {j : AffineTorsor.Hom χ P' P'} (hj₀ : ∀ a, j₀.toAlgHom a = a)
    (hj : ∀ a, j.toAlgHom a = a) {d₀ : B₀ →ₗ[k] B₀} {d : B' →ₗ[k] B'}
    (hd : ∀ b, d (ι b) = ι (d₀ b)) {δ₀ : P₀ →ₗ[k] P₀} {δ : P' →ₗ[k] P'}
    (h₀ : IsTorsorDerivation j₀ d₀ δ₀) (h : IsTorsorDerivation j d δ)
    (he : ∀ a, δ (i.toAlgHom (g.toAlgHom a)) = i.toAlgHom (δ₀ (g.toAlgHom a))) (x : P₀) :
    δ (i.toAlgHom x) = i.toAlgHom (δ₀ x) := by
  induction x using g.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul b a =>
    rw [map_mul, i.map_algebraMap, h.leibniz, h₀.leibniz, hj, hj, hj₀, hj₀, h.apply_algebraMap,
      h₀.apply_algebraMap, he, hd, map_add, map_mul, map_mul, i.map_algebraMap, i.map_algebraMap]

/-- A Kodaira–Spencer class of a derivation that extends to the target. -/
theorem Hom.IsKodairaSpencer.extend {h : Hom f T T'} {D : Derivation k R' R'}
    {κ : T'.P.rows fun i l ↦ antipode k (d l i)}
    (hκ : h.IsKodairaSpencer hb ((D : R' →ₗ[k] R') ∘ₗ f.toLinearMap) κ) :
    (Hom.id T').IsKodairaSpencer hb D κ := by
  obtain ⟨δ₀, δ₁, ε₀, ε₁, h₀, h₁, g₀, g₁, e₀, e₁, e⟩ := hκ
  obtain ⟨δ₀', h₀', f₀⟩ := exists_isTorsorDerivation_id h₀ (i := (Hom.id T').hom₀) fun _ ↦ rfl
  obtain ⟨δ₁', h₁', f₁⟩ := exists_isTorsorDerivation_id h₁ (i := (Hom.id T').hom₁) fun _ ↦ rfl
  obtain ⟨ε₀', g₀', j₀⟩ := exists_isTorsorDerivation_id g₀ (i := (Hom.id T').homOverlap) fun _ ↦ rfl
  obtain ⟨ε₁', g₁', j₁⟩ := exists_isTorsorDerivation_id g₁ (i := (Hom.id T').homOverlap) fun _ ↦ rfl
  refine ⟨δ₀', δ₁', ε₀', ε₁', h₀', h₁', g₀', g₁', fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · refine apply_eq_of_hom h.hom₀ (fun _ ↦ rfl) (fun _ ↦ rfl) (paramDerivation_map D C.i₀) h₀' g₀'
      (fun a ↦ ?_) a
    rw [f₀, ← e₀, ← j₀]
    exact congrArg ε₀' (DFunLike.congr_fun h.comm₀ a).symm
  · refine apply_eq_of_hom h.hom₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (paramDerivation_map D C.i₁) h₁' g₁'
      (fun a ↦ ?_) a
    rw [f₁, ← e₁, ← j₁]
    exact congrArg ε₁' (DFunLike.congr_fun h.comm₁ a).symm
  · have hid : ∀ a, (Hom.id T').homOverlap.toAlgHom a = a := fun _ ↦ rfl
    change ε₀' a = ε₁' a + T'.P.rowDerivation hb κ a
    induction a using h.homOverlap.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]; abel
    | mul b a =>
      rw [g₀'.leibniz, g₁'.leibniz, Derivation.leibniz, j₀, j₁, e, g₀'.apply_algebraMap,
        g₁'.apply_algebraMap, hid, hid, smul_eq_mul, smul_eq_mul,
        show T'.P.rowDerivation hb κ (algebraMap _ _ b) = 0 from
          AffineTorsor.formDerivation_algebraMap _ b,
        show h.homOverlap.toAlgHom a = h.map a from rfl]
      ring

/-- Kodaira–Spencer classes are linear over the parameters of the target. -/
theorem Hom.IsKodairaSpencer.smul {h : Hom f T T'} {w : R →ₗ[k] R'}
    {κ : T'.P.rows fun i l ↦ antipode k (d l i)} (hκ : h.IsKodairaSpencer hb w κ) (r : R') :
    h.IsKodairaSpencer hb (r • w) (r • κ) := by
  obtain ⟨δ₀, δ₁, ε₀, ε₁, h₀, h₁, g₀, g₁, e₀, e₁, e⟩ := hκ
  simp only [Hom.IsKodairaSpencer, rTensor_smul_param]
  refine ⟨_, _, _, _, h₀.smul _, h₁.smul _, g₀.smul _, g₁.smul _, fun a ↦ ?_, fun a ↦ ?_,
    fun a ↦ ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, e₀, smul_eq_mul, smul_eq_mul, map_mul,
      T'.ι₀.map_algebraMap]
    simp
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, e₁, smul_eq_mul, smul_eq_mul, map_mul,
      T'.ι₁.map_algebraMap]
    simp
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, e, smul_eq_mul, smul_eq_mul, mul_add]
    exact congrArg _ (T'.P.rowDerivation_smul hb (r ⊗ₜ[k] 1) κ (h.map a)).symm

/-- An equivariant derivation of a torsor over zero is that of a row. -/
theorem exists_rowDerivation_eq {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    {χ : B →ₐ[k] B} {j : AffineTorsor.Hom χ P P} (hj : ∀ a, j.toAlgHom a = a) {δ : P →ₗ[k] P}
    (h : IsTorsorDerivation j 0 δ) (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    ∃ v, ∀ a, δ a = P.rowDerivation hb v a := by
  have h₀ : P.IsConnectionOver (0 : Derivation k B B) 0 :=
    ⟨LinearMap.ext fun a ↦ by simp, fun b ↦ by simp⟩
  obtain ⟨v, hv, -⟩ := h₀.existsUnique_row hb
    (δ' := Derivation.mk' δ fun a b ↦ by simpa [hj] using h.leibniz a b)
    ⟨h.isEquivariant, h.apply_algebraMap⟩
  exact ⟨v, fun a ↦ by simpa using DFunLike.congr_fun hv a⟩

/-- A row is determined by its derivation. -/
theorem rowDerivation_injective {B : Type u} [CommRing B] [Algebra k B] (P : AffineTorsor k H B)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) :
    Function.Injective (P.rowDerivation hb) := fun v w h ↦ by
  have h₀ : P.IsConnectionOver (0 : Derivation k B B) 0 :=
    ⟨LinearMap.ext fun a ↦ by simp, fun b ↦ by simp⟩
  exact (h₀.existsUnique_row hb (h₀.add_row hb v)).unique rfl (by rw [h])

/-- The derivation of a row after a map of torsors. -/
theorem isTorsorDerivation_rowDerivation {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] {ψ : B →ₐ[k] B'} {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
    (g : AffineTorsor.Hom ψ P P') (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) (v) :
    IsTorsorDerivation g 0 ((P'.rowDerivation hb v).toLinearMap ∘ₗ g.toAlgHom.toLinearMap) where
  leibniz a b := by simp
  isEquivariant := by
    have h₀ : P'.IsConnectionOver (0 : Derivation k B' B') 0 :=
      ⟨LinearMap.ext fun a ↦ by simp, fun b ↦ by simp⟩
    have := (h₀.add_row hb v).isEquivariant
    rw [zero_add] at this
    exact this.comp g.isEquivariant
  apply_algebraMap b := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, g.map_algebraMap]
    exact (AffineTorsor.formDerivation_algebraMap _ (ψ b)).trans (by simp)

/-- The classes of zero are the coboundaries. -/
theorem Hom.isKodairaSpencer_zero_iff {h : Hom f T T'}
    {κ : T'.P.rows fun i l ↦ antipode k (d l i)} :
    h.IsKodairaSpencer hb 0 κ ↔ κ ∈ LinearMap.range (T'.cech (fun i l ↦ antipode k (d l i)) 0) := by
  constructor
  · intro hκ
    obtain ⟨δ₀, δ₁, ε₀, ε₁, h₀, h₁, g₀, g₁, e₀, e₁, e⟩ := Hom.IsKodairaSpencer.extend (D := 0)
      (hκ := by simpa using hκ)
    have h0 (A : Type u) [CommRing A] [Algebra k A] :
        ((0 : Derivation k R' R') : R' →ₗ[k] R').rTensor A = 0 := LinearMap.rTensor_zero A
    rw [h0] at h₀ h₁ g₀ g₁
    obtain ⟨v₀, hv₀⟩ := exists_rowDerivation_eq (fun _ ↦ rfl) h₀ hb
    obtain ⟨v₁, hv₁⟩ := exists_rowDerivation_eq (fun _ ↦ rfl) h₁ hb
    obtain ⟨w₀, hw₀⟩ := exists_rowDerivation_eq (fun _ ↦ rfl) g₀ hb
    obtain ⟨w₁, hw₁⟩ := exists_rowDerivation_eq (fun _ ↦ rfl) g₁ hb
    have hbase (v) (x : R' ⊗[k] C.A) : T'.P.rowDerivation hb v (algebraMap _ T'.P.A x) = 0 :=
      AffineTorsor.formDerivation_algebraMap _ x
    have k₀ : w₀ = T'.ι₀.mapRows v₀ := rowDerivation_injective _ hb (T'.ι₀.derivation_ext
      (fun a ↦ by rw [← hw₀, e₀, hv₀, T'.ι₀.apply_rowDerivation]) fun x ↦ by rw [hbase, hbase])
    have k₁ : w₁ = T'.ι₁.mapRows v₁ := rowDerivation_injective _ hb (T'.ι₁.derivation_ext
      (fun a ↦ by rw [← hw₁, e₁, hv₁, T'.ι₁.apply_rowDerivation]) fun x ↦ by rw [hbase, hbase])
    refine ⟨(v₀, v₁), rowDerivation_injective _ hb (Derivation.ext fun a ↦ ?_)⟩
    have := e a
    rw [hw₀, hw₁, k₀, k₁] at this
    simp [cech, this]
    rfl
  · rintro ⟨⟨v₀, v₁⟩, rfl⟩
    simp only [Hom.IsKodairaSpencer, LinearMap.rTensor_zero]
    refine ⟨_, _, _, _, isTorsorDerivation_rowDerivation h.hom₀ hb v₀,
      isTorsorDerivation_rowDerivation h.hom₁ hb v₁,
      isTorsorDerivation_rowDerivation h.homOverlap hb (T'.ι₀.mapRows v₀),
      isTorsorDerivation_rowDerivation h.homOverlap hb (T'.ι₁.mapRows v₁), fun a ↦ ?_, fun a ↦ ?_,
      fun a ↦ ?_⟩
    · exact (congrArg _ (DFunLike.congr_fun h.comm₀ a)).trans
        (T'.ι₀.apply_rowDerivation hb v₀ _).symm
    · exact (congrArg _ (DFunLike.congr_fun h.comm₁ a)).trans
        (T'.ι₁.apply_rowDerivation hb v₁ _).symm
    · simp [cech, Hom.homOverlap]

end ClassicalLanglands.BunG.TwoChartTorsor
