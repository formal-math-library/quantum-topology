/-
The leading part of the coproduct of the lowering modes, read through the antipode.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Triangular
import Canon.Lemmas.GarsideBaxter.Transfer.DualModule

/-!
# The coproduct of the lowering modes up to lower terms

Let `F : V → Hom(W, T)` be linear, think of `v ↦ (w ↦ v ⊗ w)`, and suppose that the generators
`k^μ`, `e_o` of the Borel algebra act through `F` by maps `h ↦ X ∘ h ∘ σ(b)`, `X` an operator of
the coproduct and `σ` the antipode action.  Then every element of the Borel algebra acts by such a
sum.  For the lowering modes the only term in which `X` does not go strictly down a given
filtration is `h ↦ h ∘ σ(g)`: this holds along the adjoint module of `e_0 k_θ` up to one leading
term, and the brackets with `h_{i,1}` carry it to all modes.

## Main declarations

* `GarsideBaxter.Transfer.shiftOps`, `twoSided`, `CoproductData`.
* `GarsideBaxter.Transfer.CoproductData.act_sub_mem`.
-/
open Module QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK toLoop_cHalf act loweringPart lowerWord)

namespace GarsideBaxter.Transfer

section Filtration

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {T : Type*} [AddCommGroup T] [Module ℂ T]
  (N : ℤ → Submodule ℂ T)

/-- The operators moving a filtration by at least `d`. -/
def shiftOps (d : ℤ) : Submodule ℂ (End ℂ T) where
  carrier := {X | ∀ a, ∀ t ∈ N a, X t ∈ N (a + d)}
  add_mem' hX hY a t ht := add_mem (hX a t ht) (hY a t ht)
  zero_mem' a t _ := by simp
  smul_mem' c _ hX a t ht := Submodule.smul_mem _ c (hX a t ht)

variable {N}

/-- Shifts add under composition. -/
theorem mul_mem_shiftOps {d d' : ℤ} {X Y : End ℂ T} (hX : X ∈ shiftOps N d)
    (hY : Y ∈ shiftOps N d') : X * Y ∈ shiftOps N (d + d') := fun a t ht => by
  rw [show a + (d + d') = a + d' + d by ring]
  exact hX _ _ (hY a t ht)

/-- The identity does not shift. -/
theorem one_mem_shiftOps : (1 : End ℂ T) ∈ shiftOps N 0 := fun a t ht => by simpa using ht

/-- A larger shift is a shift. -/
theorem shiftOps_anti (hN : Antitone N) {d d' : ℤ} (h : d ≤ d') :
    shiftOps N d' ≤ shiftOps N d :=
  fun _ hX a t ht => hN (by omega : a + d ≤ a + d') (hX a t ht)

variable (W)

/-- The map `h ↦ X ∘ h ∘ a` on the maps from `W`. -/
noncomputable def twoSided (X : End ℂ T) (a : (End ℂ W)ᵐᵒᵖ) : End ℂ (W →ₗ[ℂ] T) :=
  (LinearMap.llcomp ℂ W T T X).comp (LinearMap.lcomp ℂ T a.unop)

variable (N) in
/-- The span of the maps `h ↦ X ∘ h ∘ a` with `X` shifting by at least `d`. -/
noncomputable def lowerSpan (d : ℤ) : Submodule ℂ (End ℂ (W →ₗ[ℂ] T)) :=
  Submodule.span ℂ {Φ | ∃ X ∈ shiftOps N d, ∃ a, Φ = twoSided W X a}

variable {W}

/-- The value of `twoSided`. -/
@[simp]
theorem twoSided_apply (X : End ℂ T) (a : (End ℂ W)ᵐᵒᵖ) (h : W →ₗ[ℂ] T) (w : W) :
    twoSided W X a h w = X (h (a.unop w)) := rfl

/-- The two sides multiply separately. -/
theorem twoSided_mul (X Y : End ℂ T) (a b : (End ℂ W)ᵐᵒᵖ) :
    twoSided W X a * twoSided W Y b = twoSided W (X * Y) (a * b) :=
  LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

/-- `twoSided` is additive on the right. -/
theorem twoSided_add_right (X : End ℂ T) (a b : (End ℂ W)ᵐᵒᵖ) :
    twoSided W X (a + b) = twoSided W X a + twoSided W X b :=
  LinearMap.ext fun h => LinearMap.ext fun w => by simp

/-- `twoSided` is homogeneous on the right. -/
theorem twoSided_smul_right (c : ℂ) (X : End ℂ T) (a : (End ℂ W)ᵐᵒᵖ) :
    twoSided W X (c • a) = c • twoSided W X a :=
  LinearMap.ext fun h => LinearMap.ext fun w => by simp

/-- `twoSided` respects differences on the right. -/
theorem twoSided_sub_right (X : End ℂ T) (a b : (End ℂ W)ᵐᵒᵖ) :
    twoSided W X (a - b) = twoSided W X a - twoSided W X b :=
  LinearMap.ext fun h => LinearMap.ext fun w => by simp

/-- Two identities give the identity. -/
@[simp]
theorem twoSided_one_one : twoSided W (1 : End ℂ T) 1 = 1 := rfl

/-- A two-sided map with a shifting operator lies in the lower span. -/
theorem twoSided_mem_lowerSpan {d : ℤ} {X : End ℂ T} (hX : X ∈ shiftOps N d)
    (a : (End ℂ W)ᵐᵒᵖ) : twoSided W X a ∈ lowerSpan W N d :=
  Submodule.subset_span ⟨X, hX, a, rfl⟩

/-- Shifts add under composition of two-sided maps. -/
theorem mul_mem_lowerSpan {d d' : ℤ} {Φ Ψ : End ℂ (W →ₗ[ℂ] T)} (hΦ : Φ ∈ lowerSpan W N d)
    (hΨ : Ψ ∈ lowerSpan W N d') : Φ * Ψ ∈ lowerSpan W N (d + d') := by
  have h := Submodule.mul_mem_mul hΦ hΨ
  rw [lowerSpan, lowerSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨X, hX, a, rfl⟩, _, ⟨Y, hY, b, rfl⟩, rfl⟩
  change twoSided W X a * twoSided W Y b ∈ _
  rw [twoSided_mul]
  exact twoSided_mem_lowerSpan (mul_mem_shiftOps hX hY) _

/-- A larger shift is a shift. -/
theorem lowerSpan_anti (hN : Antitone N) {d d' : ℤ} (h : d ≤ d') :
    lowerSpan W N d' ≤ lowerSpan W N d :=
  Submodule.span_mono fun _ ⟨X, hX, a, e⟩ => ⟨X, shiftOps_anti hN h hX, a, e⟩

end Filtration

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {T : Type*} [AddCommGroup T] [Module ℂ T] {F : V →ₗ[ℂ] W →ₗ[ℂ] T}

/-- `Φ` gives `F (u v)` from `F v`. -/
def Intertwines (F : V →ₗ[ℂ] W →ₗ[ℂ] T) (u : QuantumLoop C q) (Φ : End ℂ (W →ₗ[ℂ] T)) : Prop :=
  u ∈ borel C q ∧ ∀ v : V, F (act C q V u v) = Φ (F v)

/-- Intertwining is multiplicative. -/
theorem Intertwines.mul {u u' : QuantumLoop C q} {Φ Φ' : End ℂ (W →ₗ[ℂ] T)}
    (h : Intertwines F u Φ) (h' : Intertwines F u' Φ') : Intertwines F (u * u') (Φ * Φ') :=
  ⟨mul_mem h.1 h'.1, fun v => by
    rw [Borel.act_mul h.1 h'.1, End.mul_apply, h.2, h'.2, End.mul_apply]⟩

/-- Intertwining is additive. -/
theorem Intertwines.add {u u' : QuantumLoop C q} {Φ Φ' : End ℂ (W →ₗ[ℂ] T)}
    (h : Intertwines F u Φ) (h' : Intertwines F u' Φ') : Intertwines F (u + u') (Φ + Φ') :=
  ⟨add_mem h.1 h'.1, fun v => by
    rw [Borel.act_add h.1 h'.1, LinearMap.add_apply, map_add, h.2, h'.2, LinearMap.add_apply]⟩

/-- Intertwining respects differences. -/
theorem Intertwines.sub {u u' : QuantumLoop C q} {Φ Φ' : End ℂ (W →ₗ[ℂ] T)}
    (h : Intertwines F u Φ) (h' : Intertwines F u' Φ') : Intertwines F (u - u') (Φ - Φ') :=
  ⟨sub_mem h.1 h'.1, fun v => by
    rw [Borel.act_sub h.1 h'.1, LinearMap.sub_apply, map_sub, h.2, h'.2, LinearMap.sub_apply]⟩

/-- Intertwining is homogeneous. -/
theorem Intertwines.smul (c : ℂ) {u : QuantumLoop C q} {Φ : End ℂ (W →ₗ[ℂ] T)}
    (h : Intertwines F u Φ) : Intertwines F (c • u) (c • Φ) :=
  ⟨Subalgebra.smul_mem _ h.1 c, fun v => by
    rw [Borel.act_smul c h.1, LinearMap.smul_apply, map_smul, h.2, LinearMap.smul_apply]⟩

/-- The identity intertwines `1`. -/
theorem intertwines_one : Intertwines (C := C) (q := q) F 1 1 :=
  ⟨one_mem _, fun v => by rw [Borel.act_one]; rfl⟩

/-- The data of the coproduct along `F`: the operators `E o`, `K μ` of the generators, the map
`σ` in the place of the antipode, the scalars `c o` of the spectral point, and the filtration
`N`. -/
structure CoproductData (F : V →ₗ[ℂ] W →ₗ[ℂ] T)
    (p : {p : List I × I // IsHighestRootPath C p.1 p.2})
    (σ : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ) (N : ℤ → Submodule ℂ T) (E : Option I → End ℂ T)
    (K : (I → ℤ) → End ℂ T) (c : Option I → ℂ) : Prop where
  K_zero : K 0 = 1
  K_mul : ∀ μ ν, K μ * K ν = K (μ + ν)
  intertwines_torus : ∀ μ, Intertwines F (torus C q μ : QuantumLoop C q)
    (twoSided W (K μ) (σ (torus C q μ : QuantumLoop C q)))
  intertwines_node : ∀ o, Intertwines F (Borel.nodeLetter (q := q) p o : QuantumLoop C q)
    (c o • twoSided W (E o) 1 +
      twoSided W (K (Loop.affineRoot C o)) (σ (Borel.nodeLetter (q := q) p o : QuantumLoop C q)))
  anti : Antitone N
  E_mem : ∀ o, E o ∈ shiftOps N (-∑ i, Loop.affineRoot C o i)
  K_mem : ∀ μ, K μ ∈ shiftOps N 0

variable {p : {p : List I × I // IsHighestRootPath C p.1 p.2}}
  {σ : QuantumLoop C q →ₐ[ℂ] (End ℂ W)ᵐᵒᵖ} {N : ℤ → Submodule ℂ T} {E : Option I → End ℂ T}
  {K : (I → ℤ) → End ℂ T} {c : Option I → ℂ}

variable (F σ N) in
/-- The elements `y` of root `β` whose coproduct is `1 ⊗ σ(y)`, one leading term that shifts by
`-ht β` and lower terms. -/
def shapeSpace (β : I → ℤ) : Submodule ℂ (QuantumLoop C q) where
  carrier := {y | ∃ Φ, ∃ X ∈ shiftOps N (-∑ i, β i), Intertwines F y Φ ∧
    Φ - twoSided W 1 (σ y) -
        twoSided W X (σ (torus C q (-β) : QuantumLoop C q)) ∈
      lowerSpan W N (-(∑ i, β i) + 1)}
  zero_mem' := by
    refine ⟨0, 0, zero_mem _, ⟨zero_mem _, fun v => by rw [Borel.act_zero]; simp⟩, ?_⟩
    have h0 : ∀ a, twoSided W (0 : End ℂ T) a = 0 := fun a =>
      LinearMap.ext fun h => LinearMap.ext fun w => rfl
    have h1 : twoSided W (1 : End ℂ T) 0 = 0 :=
      LinearMap.ext fun h => LinearMap.ext fun w => by simp
    rw [map_zero, h1, h0]
    convert zero_mem (lowerSpan W N (-(∑ i, β i) + 1)) using 1
    abel
  add_mem' := by
    rintro y y' ⟨Φ, X, hX, h, hr⟩ ⟨Φ', X', hX', h', hr'⟩
    refine ⟨Φ + Φ', X + X', add_mem hX hX', h.add h', ?_⟩
    convert add_mem hr hr' using 1
    rw [map_add, twoSided_add_right]
    refine LinearMap.ext fun g => LinearMap.ext fun w => ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, twoSided_apply]
    abel
  smul_mem' := by
    rintro c y ⟨Φ, X, hX, h, hr⟩
    refine ⟨c • Φ, c • X, Submodule.smul_mem _ c hX, h.smul c, ?_⟩
    convert Submodule.smul_mem _ c hr using 1
    rw [map_smul, twoSided_smul_right]
    refine LinearMap.ext fun g => LinearMap.ext fun w => ?_
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, twoSided_apply, smul_sub]

namespace CoproductData

variable (D : CoproductData F p σ N E K c)
include D

/-- `e_0 k_θ` has the shape. -/
theorem lowerWord_mem_shapeSpace :
    lowerWord C q p.1.1 p.1.2 ∈ shapeSpace F σ N (-pathSum p.1.1 p.1.2) := by
  have hroot : Loop.affineRoot C (none : Option I) = -pathSum p.1.1 p.1.2 := by
    rw [p.2.2]; rfl
  have hEK : (Borel.nodeLetter (q := q) p none : QuantumLoop C q) *
      (torus C q (pathSum p.1.1 p.1.2) : QuantumLoop C q) = lowerWord C q p.1.1 p.1.2 := by
    rw [Borel.lowerWord_eq_eZero_mul, kTheta_one]
    rfl
  have h := (D.intertwines_node none).mul (D.intertwines_torus (pathSum p.1.1 p.1.2))
  rw [add_mul, smul_mul_assoc, twoSided_mul, twoSided_mul, one_mul, D.K_mul, ← map_mul, hEK,
    hroot, neg_add_cancel, D.K_zero] at h
  refine ⟨_, c none •
    (E none * K (pathSum p.1.1 p.1.2)),
    Submodule.smul_mem _ _ ?_, h, ?_⟩
  · have := mul_mem_shiftOps (D.E_mem none) (D.K_mem (pathSum p.1.1 p.1.2))
    rwa [hroot, add_zero] at this
  · have hs : ∀ (c : ℂ) X a, twoSided W (c • X : End ℂ T) a = c • twoSided W X a :=
      fun c X a => LinearMap.ext fun g => LinearMap.ext fun w => rfl
    rw [neg_neg, hs]
    convert zero_mem (lowerSpan W N _) using 1
    abel

/-- The raising adjoint operators carry the shape one root up. -/
theorem adE_mem_shapeSpace (hc1 : ∀ i, c (some i) = 1) (i : I) {β : I → ℤ} {y : QuantumLoop C q}
    (hy : y ∈ shapeSpace F σ N β) :
    Adjoint.adE (toLoop C q) i y ∈ shapeSpace F σ N (β + Pi.single i 1) := by
  obtain ⟨Φ, X, hX, hΦ, hR⟩ := hy
  set d : ℤ := -∑ a, β a with hd
  have hd' : (-∑ a, (β + Pi.single i 1 : I → ℤ) a) = d - 1 := by
    simp [hd, Finset.sum_add_distrib]; ring
  set K₁ := K (Pi.single i (1 : ℤ))
  set K' := K (((-1 : ℤˣ) : ℤ) • Pi.single i (1 : ℤ))
  set E₁ := E (some i)
  have hKK : K₁ * K' = 1 := by
    rw [D.K_mul, Units.val_neg, Units.val_one, neg_one_smul, add_neg_cancel, D.K_zero]
  set e : QuantumLoop C q := toLoop C q (x C q 1 i 0)
  set k' : QuantumLoop C q := toLoop C q (k C q (-1) i)
  set κ := σ (torus C q (-β) : QuantumLoop C q)
  have hEd : E₁ ∈ shiftOps N (-1) := by
    have := D.E_mem (some i)
    simpa [Loop.affineRoot] using this
  set ΦE := twoSided W E₁ 1 + twoSided W K₁ (σ e)
  have hΦE : Intertwines F e ΦE := by
    obtain ⟨hb, hv⟩ := D.intertwines_node (some i)
    have he : (Borel.nodeLetter (q := q) p (some i) : QuantumLoop C q) = e := rfl
    refine ⟨he ▸ hb, fun v => ?_⟩
    have h := hv v
    rw [he] at h
    rw [h]
    simp only [ΦE, Loop.affineRoot, hc1 i, one_smul]
    rfl
  set ΦK := twoSided W K' (σ k')
  have hΦK : Intertwines F k' ΦK := by
    have h := D.intertwines_torus ((((-1 : ℤˣ)) : ℤ) • Loop.affineRoot C (some i))
    rw [← nodeK_eq_torus] at h
    exact h
  have hy' : Adjoint.adE (toLoop C q) i y = (e * y - y * e) * k' := Adjoint.adE_apply _ i y
  rw [hy']
  refine ⟨(ΦE * Φ - Φ * ΦE) * ΦK, (E₁ * X - X * E₁) * K', ?_,
    ((hΦE.mul hΦ).sub (hΦ.mul hΦE)).mul hΦK,
    ?_⟩
  · rw [hd', show d - 1 = d - 1 + 0 by ring]
    refine mul_mem_shiftOps (sub_mem ?_ ?_) (D.K_mem _)
    · rw [show d - 1 = -1 + d by ring]; exact mul_mem_shiftOps hEd hX
    · rw [sub_eq_add_neg d]; exact mul_mem_shiftOps hX hEd
  · rw [hd', sub_add_cancel]
    set R := Φ - twoSided W 1 (σ y) - twoSided W X κ with hRdef
    have hκ : σ (torus C q (-(β + Pi.single i 1)) : QuantumLoop C q) = κ * σ k' := by
      rw [← map_mul, show k' = (nodeK C q (-1) (some i) : QuantumLoop C q) from rfl,
        ← Subalgebra.coe_mul, nodeK_eq_torus, torus_mul_torus]
      congr 3
      ext a
      simp [Loop.affineRoot]
      ring
    have hΦeq : Φ = twoSided W 1 (σ y) + twoSided W X κ + R := by rw [hRdef]; abel
    have hmain : (ΦE * Φ - Φ * ΦE) * ΦK - twoSided W 1 (σ ((e * y - y * e) * k')) -
        twoSided W ((E₁ * X - X * E₁) * K')
          (σ (torus C q (-(β + Pi.single i 1)) : QuantumLoop C q)) =
        twoSided W (K₁ * X * K') (σ e * κ * σ k') - twoSided W (X * K₁ * K') (κ * σ e * σ k') +
          (ΦE * R - R * ΦE) * ΦK := by
      rw [hΦeq, hκ]
      simp only [ΦE, ΦK, mul_add, add_mul, sub_mul, twoSided_mul, one_mul, mul_one,
        map_mul, map_sub, twoSided_sub_right, hKK, mul_assoc]
      refine LinearMap.ext fun g => LinearMap.ext fun w => ?_
      simp only [LinearMap.sub_apply, LinearMap.add_apply, twoSided_apply]
      abel
    rw [hmain]
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
    · refine twoSided_mem_lowerSpan ?_ _
      have := mul_mem_shiftOps (mul_mem_shiftOps (D.K_mem (Pi.single i 1)) hX)
        (D.K_mem (((-1 : ℤˣ) : ℤ) • Pi.single i 1))
      rwa [zero_add, add_zero] at this
    · refine twoSided_mem_lowerSpan ?_ _
      have := mul_mem_shiftOps (mul_mem_shiftOps hX (D.K_mem (Pi.single i 1)))
        (D.K_mem (((-1 : ℤˣ) : ℤ) • Pi.single i 1))
      rwa [add_zero, add_zero] at this
    · have hEs : ΦE ∈ lowerSpan W N (-1) := add_mem (twoSided_mem_lowerSpan hEd _)
        (lowerSpan_anti D.anti (by norm_num) (twoSided_mem_lowerSpan (D.K_mem _) _))
      have hKs : ΦK ∈ lowerSpan W N 0 := twoSided_mem_lowerSpan (D.K_mem _) _
      have h1 := mul_mem_lowerSpan hEs hR
      have h2 := mul_mem_lowerSpan hR hEs
      rw [show -1 + (d + 1) = d by ring] at h1
      rw [show d + 1 + -1 = d by ring] at h2
      have := mul_mem_lowerSpan (sub_mem h1 h2) hKs
      rwa [add_zero] at this

variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (hc1 : ∀ i, c (some i) = 1)
include hC hind hq hc1

/-- The iterated brackets of the `x⁻_{j,1}` have the shape of their roots. -/
theorem lowerWord_mem_shapeSpace_of_word (l : List I) (j : I) :
    lowerWord C q l j ∈ shapeSpace F σ N (-pathSum l j) := by
  set π : QuantumAffine C q →ₐ[ℂ] QuantumLoop C q := toLoop C q
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  set A : (I → ℤ) → Submodule ℂ (QuantumLoop C q) := fun β =>
    Adjoint.weight π β ⊓ shapeSpace F σ N β
  have hwt : ∀ l j, lowerWord C q l j ∈ Adjoint.weight π (-pathSum l j) := fun l j =>
    Adjoint.part_le_weight toLoop_cHalf hC hq' _
      (Adjoint.foldr_mem_part_neg toLoop_cHalf hC hq' l j)
  have hAE : ∀ i, ∀ y ∈ ⨆ β, A β, Adjoint.adE π i y ∈ ⨆ β, A β := fun i y hy =>
    (iSup_le fun β u hu => Submodule.mem_iSup_of_mem (β + Pi.single i 1)
      ⟨(chevalleyTriples π).adRaise_mem i hu.1, D.adE_mem_shapeSpace hc1 i hu.2⟩ :
      (⨆ β, A β) ≤ (⨆ β, A β).comap (Adjoint.adE π i)) hy
  have hbase : lowerWord C q p.1.1 p.1.2 ∈ ⨆ β, A β :=
    Submodule.mem_iSup_of_mem _ ⟨hwt _ _, D.lowerWord_mem_shapeSpace⟩
  have hmem : lowerWord C q l j ∈ ⨆ β, A β :=
    Adjoint.foldr_x_mem_of_adE_stable toLoop_cHalf hC hq' hind p.2 _ hAE hbase l j
  rw [iSup_split_single A (-pathSum l j), Submodule.mem_sup] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have hb' : b ∈ ⨆ (γ : I → ℤ) (_ : γ ≠ -pathSum l j), Adjoint.weight π γ :=
    (iSup₂_mono fun γ _ => inf_le_left :
      (⨆ (γ : I → ℤ) (_ : γ ≠ -pathSum l j), A γ) ≤ _) hb
  have hbw : b ∈ Adjoint.weight π (-pathSum l j) := by
    rw [← add_sub_cancel_left a b, hab]
    exact sub_mem (hwt l j) ha.1
  have hzero : b = 0 :=
    Submodule.disjoint_def.1 (Adjoint.iSupIndep_weight π hC hq' (-pathSum l j)) b hbw hb'
  rw [← hab, hzero, add_zero]
  exact ha.2

/-- The lowering generators are `1 ⊗ σ` up to lower terms. -/
theorem exists_intertwines_xMinus (j : I) {r : ℤ} (hr : 1 ≤ r) :
    ∃ Φ, Intertwines F (toLoop C q (x C q (-1) j r)) Φ ∧
      Φ - twoSided W 1 (σ (toLoop C q (x C q (-1) j r))) ∈ lowerSpan W N 1 := by
  have hq' := Borel.not_isOfFinOrder_qPow (C := C) hq
  have hsum : ∑ a, (Pi.single j 1 : I → ℤ) a = 1 := by simp
  have hps : pathSum ([] : List I) j = Pi.single j 1 := by
    ext a; simp [pathSum, Pi.single_apply]
  have hx := D.lowerWord_mem_shapeSpace_of_word hC hind hq hc1 [] j
  rw [hps] at hx
  change toLoop C q (x C q (-1) j 1) ∈ _ at hx
  have hh := D.adE_mem_shapeSpace hc1 j hx
  rw [neg_add_cancel, Adjoint.adE_x toLoop_cHalf hq'] at hh
  obtain ⟨H, XH, hXH, hH, hHR⟩ := hh
  simp only [Pi.zero_apply, Finset.sum_const_zero, neg_zero, zero_add, torus_zero,
    Subalgebra.coe_one, map_one] at hXH hHR
  obtain ⟨n, rfl⟩ := Int.le.dest hr
  clear hr
  induction n with
  | zero =>
    obtain ⟨Φ, X, hX, hΦ, hR⟩ := hx
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hsum, neg_neg] at hX hR
    refine ⟨Φ, by simpa using hΦ, ?_⟩
    have h2 := add_mem (lowerSpan_anti (W := W) D.anti (by norm_num : (1 : ℤ) ≤ 1 + 1) hR)
      (twoSided_mem_lowerSpan hX (σ (torus C q (Pi.single j 1) : QuantumLoop C q)))
    rwa [sub_add_cancel] at h2
  | succ n ih =>
    obtain ⟨Φ, hΦ, hR⟩ := ih
    set r : ℤ := 1 + (n : ℤ)
    set x₀ : QuantumLoop C q := toLoop C q (x C q (-1) j r)
    set hl : QuantumLoop C q := toLoop C q (h C q j ⟨1, one_ne_zero⟩)
    obtain ⟨c, hc, hrel⟩ : ∃ c : ℂ, c ≠ 0 ∧
        hl * x₀ - x₀ * hl = c • toLoop C q (x C q (-1) j (r + 1)) := by
      refine ⟨((-1 : ℤ) : ℂ) * qInt (qPow C q j) 2,
        mul_ne_zero (by norm_num) (_root_.QuantumAffine.qInt_ne_zero (hq' j) two_ne_zero), ?_⟩
      have := map_h_commutator_x (π := toLoop C q) toLoop_cHalf (-1) j j
        (⟨1, one_ne_zero⟩ : {r : ℤ // r ≠ 0}) r
      rw [C.cartan_diag] at this
      simp only [Int.cast_one, inv_one, mul_one, one_mul, Units.val_neg, Units.val_one] at this
      rwa [add_comm (1 : ℤ)] at this
    refine ⟨c⁻¹ • (H * Φ - Φ * H), ?_, ?_⟩
    · have := ((hH.mul hΦ).sub (hΦ.mul hH)).smul c⁻¹
      rw [hrel, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
      rwa [show 1 + ((n + 1 : ℕ) : ℤ) = r + 1 by push_cast; ring]
    · rw [show 1 + ((n + 1 : ℕ) : ℤ) = r + 1 by push_cast; ring]
      set RH := H - twoSided W 1 (σ hl) - twoSided W XH 1 with hRHdef
      set RX := Φ - twoSided W 1 (σ x₀) with hRXdef
      have e1 : H = twoSided W 1 (σ hl) + twoSided W XH 1 + RH := by rw [hRHdef]; abel
      have e2 : Φ = twoSided W 1 (σ x₀) + RX := by rw [hRXdef]; abel
      have hσ : σ (toLoop C q (x C q (-1) j (r + 1))) = c⁻¹ • (σ hl * σ x₀ - σ x₀ * σ hl) := by
        rw [← map_mul σ, ← map_mul σ, ← map_sub σ, hrel, map_smul, smul_smul, inv_mul_cancel₀ hc,
          one_smul]
      have hmain : c⁻¹ • (H * Φ - Φ * H) -
          twoSided W 1 (σ (toLoop C q (x C q (-1) j (r + 1)))) =
          c⁻¹ • (H * RX - RX * H + (RH * twoSided W 1 (σ x₀) - twoSided W 1 (σ x₀) * RH)) := by
        have hcore : H * Φ - Φ * H - twoSided W 1 (σ hl * σ x₀ - σ x₀ * σ hl) =
            H * RX - RX * H + (RH * twoSided W 1 (σ x₀) - twoSided W 1 (σ x₀) * RH) := by
          conv_lhs => rw [e2]
          rw [e1]
          simp only [mul_add, add_mul, twoSided_mul, one_mul, mul_one, twoSided_sub_right]
          abel
        rw [hσ, twoSided_smul_right]
        exact (smul_sub c⁻¹ _ _).symm.trans (congrArg (c⁻¹ • ·) hcore)
      rw [hmain]
      have h1 : twoSided W 1 (σ x₀) ∈ lowerSpan W N 0 :=
        twoSided_mem_lowerSpan one_mem_shiftOps _
      have hH0 : H ∈ lowerSpan W N 0 := by
        rw [e1]
        exact add_mem (add_mem (twoSided_mem_lowerSpan one_mem_shiftOps _)
          (twoSided_mem_lowerSpan hXH _)) (lowerSpan_anti D.anti zero_le_one hHR)
      refine Submodule.smul_mem _ _ (add_mem (sub_mem ?_ ?_) (sub_mem ?_ ?_))
      · simpa using mul_mem_lowerSpan hH0 hR
      · simpa using mul_mem_lowerSpan hR hH0
      · simpa using mul_mem_lowerSpan hHR h1
      · simpa using mul_mem_lowerSpan h1 hHR

/-- **The coproduct of the lowering part.** If the filtration is everything in degree `m`, then
`F (g v) w ≡ F v (σ(g) w)` in degree `m + 1` for `g` in the lowering part. -/
theorem act_sub_mem {m : ℤ} (hm : N m = ⊤) {g : QuantumLoop C q}
    (hg : g ∈ loweringPart C q) (v : V) (w : W) :
    F (act C q V g v) w - F v ((σ g).unop w) ∈ N (m + 1) := by
  obtain ⟨Φ, hΦ, hR⟩ : ∃ Φ, Intertwines F g Φ ∧
      Φ - twoSided W 1 (σ g) ∈ lowerSpan W N 1 := by
    induction hg using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨j, r, hr, rfl⟩ | ⟨l, j, rfl⟩
      · exact D.exists_intertwines_xMinus hC hind hq hc1 j hr
      · obtain ⟨Φ, X, hX, hΦ, hR⟩ := D.lowerWord_mem_shapeSpace_of_word hC hind hq hc1 l j
        have hpos : 1 ≤ -∑ a, (-pathSum l j) a := by
          have h1 : (0 : I → ℤ) ≤ pathSum l j := fun a => by
            simp only [pathSum, Pi.zero_apply]; positivity
          have h2 : 1 ≤ pathSum l j j := by simp [pathSum]
          simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_neg]
          exact h2.trans (Finset.single_le_sum (fun a _ => h1 a) (Finset.mem_univ j))
        refine ⟨Φ, hΦ, ?_⟩
        have h2 := add_mem (lowerSpan_anti (W := W) D.anti (by omega) hR)
          (lowerSpan_anti (W := W) D.anti hpos (twoSided_mem_lowerSpan hX
            (σ (torus C q (- -pathSum l j) : QuantumLoop C q))))
        simpa using h2
    | algebraMap c =>
      refine ⟨c • 1, ?_, ?_⟩
      · rw [Algebra.algebraMap_eq_smul_one]
        exact intertwines_one.smul c
      · rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, twoSided_smul_right, twoSided_one_one]
        convert zero_mem (lowerSpan W N 1) using 1
        exact sub_self _
    | add a b _ _ ha hb =>
      obtain ⟨Φ, hΦ, hR⟩ := ha
      obtain ⟨Φ', hΦ', hR'⟩ := hb
      refine ⟨Φ + Φ', hΦ.add hΦ', ?_⟩
      rw [map_add, twoSided_add_right, add_sub_add_comm]
      exact add_mem hR hR'
    | mul a b _ _ ha hb =>
      obtain ⟨Φ, hΦ, hR⟩ := ha
      obtain ⟨Φ', hΦ', hR'⟩ := hb
      refine ⟨Φ * Φ', hΦ.mul hΦ', ?_⟩
      set A := twoSided W (1 : End ℂ T) (σ a)
      set B := twoSided W (1 : End ℂ T) (σ b)
      have hA : A ∈ lowerSpan W N 0 := twoSided_mem_lowerSpan one_mem_shiftOps _
      have hB : B ∈ lowerSpan W N 0 := twoSided_mem_lowerSpan one_mem_shiftOps _
      rw [map_mul, show twoSided W (1 : End ℂ T)
          (σ a * σ b) = A * B by rw [twoSided_mul, one_mul],
        show Φ * Φ' - A * B = A * (Φ' - B) + (Φ - A) * B + (Φ - A) * (Φ' - B) by
          simp only [mul_sub, sub_mul]; abel]
      refine add_mem (add_mem ?_ ?_) ?_
      · simpa using mul_mem_lowerSpan hA hR'
      · simpa using mul_mem_lowerSpan hR hB
      · exact lowerSpan_anti D.anti (by norm_num) (mul_mem_lowerSpan hR hR')
  suffices key : ∀ Ψ ∈ lowerSpan W N 1, ∀ h : W →ₗ[ℂ] T, Ψ h w ∈ N (m + 1) by
    have h1 := key _ hR (F v)
    rwa [LinearMap.sub_apply, ← hΦ.2, LinearMap.sub_apply, twoSided_apply, End.one_apply] at h1
  intro Ψ hΨ h
  induction hΨ using Submodule.span_induction with
  | mem Ψ hΨ =>
    obtain ⟨X, hX, a, rfl⟩ := hΨ
    exact hX m _ (hm ▸ Submodule.mem_top)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul c a _ ha => exact Submodule.smul_mem _ c ha

end CoproductData

end GarsideBaxter.Transfer
