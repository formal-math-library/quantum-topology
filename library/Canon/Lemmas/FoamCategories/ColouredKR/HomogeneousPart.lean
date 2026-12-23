import Canon.Lemmas.FoamCategories.ColouredKR.KoszulLift
import Canon.Lemmas.FoamCategories.ColouredKR.RowWeights

/-!
# Homogeneous parts of maps of factorizations of webs

The part of a given parity and degree of a map that commutes with the differentials still
commutes with them, and likewise for homotopies and for linearity over the ring of the boundary.
So a homogeneous map of the rings of two webs that takes the ideal of the rows into that of the
second extends to a morphism of its degree, and a morphism that does not lower sizes and sends
everything into the ideal of the rows at the empty set is null-homotopic.

## Main results

* `FoamCat.MarkedWeb.exists_isMorphism_of_map`: the morphism.
* `FoamCat.MarkedWeb.isNullHomotopic_of_mem`: the homotopy.
-/

open MvPolynomial

namespace FoamCat

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' W'' : MarkedWeb B col} {k : Type} [CommRing k] {N : ℕ}

variable (W k) in
/-- The projection to the elements of a parity and a degree. -/
noncomputable def pieceProjection (N : ℕ) (ε : ZMod 2) (j : ℤ) : W.Space k →ₗ[k] W.Space k :=
  Finsupp.lsum k fun S => if (S.card : ZMod 2) = ε then
    Finsupp.lsingle S ∘ₗ weightedHomogeneousComponent varDegree (j - W.genDegree N S) else 0

/-- The coefficients of a projection. -/
theorem pieceProjection_apply (ε : ZMod 2) (j : ℤ) (x : W.Space k) (S : Finset (Fin W.numRows)) :
    W.pieceProjection k N ε j x S = if (S.card : ZMod 2) = ε then
      weightedHomogeneousComponent varDegree (j - W.genDegree N S) (x S) else 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
    split_ifs <;> simp
  | single T c =>
    rw [pieceProjection, Finsupp.lsum_single]
    by_cases h : T = S
    · subst h
      split_ifs <;> simp
    · split_ifs <;> simp [h]

/-- Projections land in their piece. -/
theorem pieceProjection_mem (ε : ZMod 2) (j : ℤ) (x : W.Space k) :
    W.pieceProjection k N ε j x ∈ W.piece k N ε j := fun S => by
  rw [pieceProjection_apply]
  split_ifs with h
  · exact ⟨fun hne => absurd h hne, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩
  · exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k varDegree _⟩

/-- A projection fixes its piece and kills the other pieces. -/
theorem pieceProjection_of_mem {ε ε' : ZMod 2} {j j' : ℤ} {x : W.Space k}
    (hx : x ∈ W.piece k N ε' j') :
    W.pieceProjection k N ε j x = if ε = ε' ∧ j = j' then x else 0 := by
  ext1 S
  rw [pieceProjection_apply]
  split_ifs with h₁ h₂ h₂
  · rw [h₂.2, (hx S).2.weightedHomogeneousComponent_same]
  · rw [Finsupp.zero_apply]
    by_cases hε : ε = ε'
    · exact (hx S).2.weightedHomogeneousComponent_ne _
        fun e => h₂ ⟨hε, sub_left_inj.1 e⟩
    · rw [(hx S).1 fun e => hε (h₁ ▸ e), map_zero]
  · exact ((hx S).1 fun e => h₁ (e.trans h₂.1.symm)).symm
  · rw [Finsupp.zero_apply]

/-- Maps that agree on all pieces are equal. -/
theorem ext_piece {M : Type*} [AddCommMonoid M] [Module k M] {f g : W.Space k →ₗ[k] M}
    (h : ∀ ε j, ∀ x ∈ W.piece k N ε j, f x = g x) : f = g := by
  refine Finsupp.lhom_ext fun S p => ?_
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
    exact h _ (W.genDegree N S + Finsupp.weight varDegree μ) _ (single_mem_piece rfl
      (isWeightedHomogeneous_monomial _ _ _ (add_sub_cancel_left _ _).symm))
  | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]

/-- Projections commute with homogeneous maps. -/
theorem pieceProjection_map {T : W.Space k →ₗ[k] W'.Space k} {ε₁ : ZMod 2} {δ : ℤ}
    (hT : IsHomogeneous N T ε₁ δ) (ε : ZMod 2) (j : ℤ) (x : W.Space k) :
    W'.pieceProjection k N (ε + ε₁) (j + δ) (T x) = T (W.pieceProjection k N ε j x) := by
  refine LinearMap.congr_fun (ext_piece (N := N)
    (f := W'.pieceProjection k N (ε + ε₁) (j + δ) ∘ₗ T) (g := T ∘ₗ W.pieceProjection k N ε j)
    fun ε' j' y hy => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, pieceProjection_of_mem (hT ε' j' y hy),
    pieceProjection_of_mem hy]
  simp only [add_left_inj]
  split_ifs <;> simp

/-- The part of parity `ε` and degree `δ` of a map. -/
noncomputable def component (N : ℕ) (ε : ZMod 2) (δ : ℤ) (f : W.Space k →ₗ[k] W'.Space k) :
    W.Space k →ₗ[k] W'.Space k :=
  Finsupp.lsum k fun S => (MvPolynomial.basisMonomials W.Var k).constr k fun μ =>
    W'.pieceProjection k N ((S.card : ZMod 2) + ε)
      (W.genDegree N S + Finsupp.weight varDegree μ + δ) (f (Finsupp.single S (monomial μ 1)))

/-- The part of a map on an element of a piece. -/
theorem component_of_mem (ε : ZMod 2) (δ : ℤ) (f : W.Space k →ₗ[k] W'.Space k) {ε' : ZMod 2}
    {j : ℤ} {x : W.Space k} (hx : x ∈ W.piece k N ε' j) :
    component N ε δ f x = W'.pieceProjection k N (ε' + ε) (j + δ) (f x) := by
  refine piece_induction (P := fun y =>
      component N ε δ f y = W'.pieceProjection k N (ε' + ε) (j + δ) (f y))
    (by simp) (fun y z hy hz => by simp only [map_add, hy, hz]) (fun S p hS hp => ?_) hx
  rw [p.as_sum, Finsupp.single_finsetSum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw := hp (MvPolynomial.mem_support_iff.1 hμ)
  rw [show monomial μ (p.coeff μ) = p.coeff μ • monomial μ (1 : k) by
      rw [smul_monomial, smul_eq_mul, mul_one],
    ← Finsupp.smul_single, map_smul, map_smul, map_smul, component, Finsupp.lsum_single,
    show monomial μ (1 : k) = MvPolynomial.basisMonomials W.Var k μ by
      rw [coe_basisMonomials],
    Module.Basis.constr_basis, coe_basisMonomials, hS, hw, add_sub_cancel]

/-- The part of a map is homogeneous. -/
theorem isHomogeneous_component (ε : ZMod 2) (δ : ℤ) (f : W.Space k →ₗ[k] W'.Space k) :
    IsHomogeneous N (component N ε δ f) ε δ := fun _ _ x hx => by
  rw [component_of_mem ε δ f hx]
  exact pieceProjection_mem _ _ _

/-- A homogeneous map is its part. -/
theorem component_eq_self {ε : ZMod 2} {δ : ℤ} {f : W.Space k →ₗ[k] W'.Space k}
    (hf : IsHomogeneous N f ε δ) : component N ε δ f = f :=
  ext_piece fun ε' j x hx => by
    rw [component_of_mem ε δ f hx, pieceProjection_of_mem (hf ε' j x hx), if_pos ⟨rfl, rfl⟩]

/-- The part of a sum. -/
theorem component_add (ε : ZMod 2) (δ : ℤ) (f g : W.Space k →ₗ[k] W'.Space k) :
    component N ε δ (f + g) = component N ε δ f + component N ε δ g :=
  ext_piece fun ε' j x hx => by
    rw [LinearMap.add_apply, component_of_mem ε δ _ hx, component_of_mem ε δ _ hx,
      component_of_mem ε δ _ hx, LinearMap.add_apply, map_add]

/-- The part of a composite with a homogeneous map first. -/
theorem component_comp_right {T : W.Space k →ₗ[k] W'.Space k} {ε₁ : ZMod 2} {δ₁ : ℤ}
    (hT : IsHomogeneous N T ε₁ δ₁) (ε : ZMod 2) (δ : ℤ) (f : W'.Space k →ₗ[k] W''.Space k) :
    component N (ε₁ + ε) (δ₁ + δ) (f ∘ₗ T) = component N ε δ f ∘ₗ T :=
  ext_piece fun ε' j x hx => by
    rw [component_of_mem _ _ _ hx, LinearMap.comp_apply, LinearMap.comp_apply,
      component_of_mem ε δ f (hT ε' j x hx), add_assoc, add_assoc]

/-- The part of a composite with a homogeneous map last. -/
theorem component_comp_left {T : W'.Space k →ₗ[k] W''.Space k} {ε₁ : ZMod 2} {δ₁ : ℤ}
    (hT : IsHomogeneous N T ε₁ δ₁) (ε : ZMod 2) (δ : ℤ) (f : W.Space k →ₗ[k] W'.Space k) :
    component N (ε + ε₁) (δ + δ₁) (T ∘ₗ f) = T ∘ₗ component N ε δ f :=
  ext_piece fun ε' j x hx => by
    rw [component_of_mem _ _ _ hx, LinearMap.comp_apply, LinearMap.comp_apply,
      component_of_mem ε δ f hx, ← pieceProjection_map hT, add_assoc, add_assoc]

/-- Composites of homogeneous maps. -/
theorem IsHomogeneous.comp {g : W'.Space k →ₗ[k] W''.Space k}
    {f : W.Space k →ₗ[k] W'.Space k} {ε ε' : ZMod 2} {δ δ' : ℤ} (hg : IsHomogeneous N g ε' δ')
    (hf : IsHomogeneous N f ε δ) : IsHomogeneous N (g ∘ₗ f) (ε + ε') (δ + δ') :=
  fun ε₀ j x hx => by
    rw [← add_assoc, ← add_assoc]
    exact hg _ _ _ (hf ε₀ j x hx)

/-- Multiplication by a homogeneous polynomial. -/
theorem isHomogeneous_smul {p : MvPolynomial W.Var k} {e : ℤ}
    (hp : IsWeightedHomogeneous varDegree p e) :
    IsHomogeneous N ((LinearMap.lsmul (MvPolynomial W.Var k) (W.Space k) p).restrictScalars k)
      0 e := fun ε j x hx S => by
  rw [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, Finsupp.smul_apply, smul_eq_mul,
    add_zero]
  refine ⟨fun h => by simp [(hx S).1 h], ?_⟩
  convert hp.mul (hx S).2 using 1
  ring

/-- The part of a map over the ring of the boundary is linear over that ring. -/
theorem IsBoundaryLinear.component {f : W.Space k →ₗ[k] W'.Space k} (hf : IsBoundaryLinear f)
    (ε : ZMod 2) (δ : ℤ) : IsBoundaryLinear (MarkedWeb.component N ε δ f) := by
  intro q x
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_smul, hp, hq]
  | monomial μ c =>
    set e := Finsupp.weight (varDegree : W.BoundaryVar → ℤ) μ with he
    have hq : IsWeightedHomogeneous (varDegree : W.BoundaryVar → ℤ) (monomial μ c) e :=
      isWeightedHomogeneous_monomial _ _ _ he.symm
    have hp : ∀ V : MarkedWeb B col,
        IsWeightedHomogeneous varDegree (V.boundaryInclusion k (monomial μ c)) e := fun V => by
      rw [show V.boundaryInclusion k =
          aeval (fun v : W.BoundaryVar => (X ⟨Sum.inl v.1, v.2⟩ : MvPolynomial V.Var k)) from
        algHom_ext fun v => by simp [boundaryInclusion]]
      exact isWeightedHomogeneous_aeval (u := (varDegree : W.BoundaryVar → ℤ))
        (g := fun v : W.BoundaryVar => (X ⟨Sum.inl v.1, v.2⟩ : MvPolynomial V.Var k))
        (fun v => isWeightedHomogeneous_X k varDegree (⟨Sum.inl v.1, v.2⟩ : V.Var)) hq
    have hT := isHomogeneous_smul (N := N) (hp W)
    have hT' := isHomogeneous_smul (N := N) (hp W')
    have h : f ∘ₗ (LinearMap.lsmul _ (W.Space k)
          (W.boundaryInclusion k (monomial μ c))).restrictScalars k =
        (LinearMap.lsmul _ (W'.Space k)
          (W'.boundaryInclusion k (monomial μ c))).restrictScalars k ∘ₗ f :=
      LinearMap.ext fun y => hf _ y
    have h' := congrArg (MarkedWeb.component N ((0 : ZMod 2) + ε) (e + δ)) h
    rw [component_comp_right hT, show ((0 : ZMod 2) + ε) = ε + 0 by rw [zero_add, add_zero],
      show e + δ = δ + e from add_comm e δ, component_comp_left hT'] at h'
    exact LinearMap.congr_fun h' x

variable (W k) in
/-- The ring of all segments is free over that of the boundary. -/
theorem free_boundary :
    letI := (W.boundaryInclusion k).toRingHom.toAlgebra
    Module.Free (MvPolynomial W.BoundaryVar k) (MvPolynomial W.Var k) := by
  let _ := (W.boundaryInclusion k).toRingHom.toAlgebra
  let e : MvPolynomial W.Var k ≃ₐ[k]
      MvPolynomial W.InnerVar (MvPolynomial W.BoundaryVar k) :=
    (renameEquiv k W.varSplit).trans (sumAlgEquiv k W.InnerVar W.BoundaryVar)
  have hs : ∀ v : W.BoundaryVar, W.varSplit ⟨Sum.inl v.1, v.2⟩ = Sum.inr v := fun _ => rfl
  have hC : (e : MvPolynomial W.Var k →ₐ[k] _).comp (W.boundaryInclusion k) =
      IsScalarTower.toAlgHom k (MvPolynomial W.BoundaryVar k)
        (MvPolynomial W.InnerVar (MvPolynomial W.BoundaryVar k)) := by
    ext v : 1
    simp [e, boundaryInclusion, hs]
  let e' : MvPolynomial W.Var k ≃ₗ[MvPolynomial W.BoundaryVar k]
      MvPolynomial W.InnerVar (MvPolynomial W.BoundaryVar k) :=
    { e.toLinearEquiv with
      map_smul' := fun q x => by
        show e (W.boundaryInclusion k q * x) = q • e x
        rw [map_mul, Algebra.smul_def]
        exact congrArg (· * e x) (AlgHom.congr_fun hC q) }
  exact Module.Free.of_equiv e'.symm

/-- **Extension.** A homogeneous map of the rings over that of the boundary that takes the ideal
of the rows into that of the second web is the value at the empty sets of a morphism of its
degree that does not lower sizes. -/
theorem exists_isMorphism_of_map {w : MvPolynomial W.BoundaryVar k}
    (hexact : Koszul.IsExact (W'.rowRight k))
    (hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w)
    (hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w)
    (j : ℤ) (f₀ : MvPolynomial W.Var k →ₗ[k] MvPolynomial W'.Var k)
    (hlin : ∀ q p, f₀ (W.boundaryInclusion k q * p) = W'.boundaryInclusion k q * f₀ p)
    (hdeg : ∀ p e, IsWeightedHomogeneous varDegree p e →
      IsWeightedHomogeneous varDegree (f₀ p) (e + j + W.shift - W'.shift))
    (hI : ∀ p ∈ Ideal.span (Set.range (W.rowRight k)),
      f₀ p ∈ Ideal.span (Set.range (W'.rowRight k))) :
    ∃ f : W.Space k →ₗ[k] W'.Space k, IsMorphism N f j ∧
      (∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x)) ∧ ∀ x, f x ∅ = f₀ (x ∅) := by
  let _ := (W.boundaryInclusion k).toRingHom.toAlgebra
  let _ := (W'.boundaryInclusion k).toRingHom.toAlgebra
  have := W.free_boundary k
  have : IsScalarTower k (MvPolynomial W.BoundaryVar k) (MvPolynomial W.Var k) :=
    IsScalarTower.of_algebraMap_eq fun c => ((W.boundaryInclusion k).commutes c).symm
  have : IsScalarTower k (MvPolynomial W.BoundaryVar k) (MvPolynomial W'.Var k) :=
    IsScalarTower.of_algebraMap_eq fun c => ((W'.boundaryInclusion k).commutes c).symm
  let f₀R : MvPolynomial W.Var k →ₗ[MvPolynomial W.BoundaryVar k] MvPolynomial W'.Var k :=
    { toFun := f₀, map_add' := f₀.map_add, map_smul' := hlin }
  obtain ⟨F, hF, hF0, hcomm⟩ := Koszul.exists_morphism (R := MvPolynomial W.BoundaryVar k)
    (a := W.rowLeft k N) (b := W.rowRight k) (a' := W'.rowLeft k N) hexact hW hW' f₀R hI
  let F' : W.Space k →ₗ[k] W'.Space k := F.restrictScalars k
  have hlinF : IsBoundaryLinear F' := fun q x => by
    have h := F.map_smul q x
    convert h using 1
    · exact congrArg F (Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl)
    · exact Finsupp.ext fun S => by simp [F', Algebra.smul_def]; rfl
  refine ⟨component N 0 j F', ⟨hlinF.component 0 j, isHomogeneous_component 0 j F', ?_⟩,
    fun i x hx S hS => ?_, fun x => ?_⟩
  · have hD := W.isHomogeneous_differential k N
    have hD' := W'.isHomogeneous_differential k N
    rw [← component_comp_right hD, ← component_comp_left hD', add_comm (1 : ZMod 2) 0,
      add_comm ((N : ℤ) + 1) j]
    exact congrArg _ (LinearMap.ext hcomm)
  · classical
    rw [← x.sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTi : T.card = i := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hT (hx T h)
    induction x T using MvPolynomial.induction_on' with
    | monomial μ c =>
      rw [component_of_mem 0 j F' (single_mem_piece (j := W.genDegree N T + _) rfl
        (isWeightedHomogeneous_monomial _ μ c (add_sub_cancel_left _ _).symm)),
        pieceProjection_apply, show F' (Finsupp.single T (monomial μ c)) S = 0 from hF i _
          (fun U hU => Finsupp.single_eq_of_ne fun e => hU (e ▸ hTi)) S hS, map_zero, ite_self]
    | add p q hp hq => rw [Finsupp.single_add, map_add, Finsupp.add_apply, hp, hq, add_zero]
  · refine LinearMap.congr_fun (ext_piece (N := N) (f := Finsupp.lapply ∅ ∘ₗ component N 0 j F')
      (g := f₀ ∘ₗ Finsupp.lapply ∅) fun ε i y hy => ?_) x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, component_of_mem 0 j F' hy,
      Finsupp.lapply_apply, Finsupp.lapply_apply, pieceProjection_apply,
      show F' y ∅ = f₀ (y ∅) from hF0 y, add_zero, Finset.card_empty, Nat.cast_zero]
    split_ifs with hε
    · refine IsWeightedHomogeneous.weightedHomogeneousComponent_same ?_
      convert hdeg _ _ (hy ∅).2 using 1
      simp [genDegree]
      ring
    · rw [(hy ∅).1 (by simpa using hε), map_zero]

/-- **Null-homotopy.** A morphism that does not lower sizes and sends everything into the ideal
of the rows at the empty set is null-homotopic. -/
theorem isNullHomotopic_of_mem {w : MvPolynomial W.BoundaryVar k}
    (hexact : Koszul.IsExact (W'.rowRight k))
    (hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w)
    (hW' : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w)
    {j : ℤ} {f : W.Space k →ₗ[k] W'.Space k} (hlin : IsBoundaryLinear f)
    (hhom : IsHomogeneous N f 0 j)
    (hcomm : f ∘ₗ (W.differential k N).restrictScalars k =
      (W'.differential k N).restrictScalars k ∘ₗ f)
    (hf : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x))
    (hI : ∀ x, Koszul.InCard 0 x → f x ∅ ∈ Ideal.span (Set.range (W'.rowRight k))) :
    IsNullHomotopic N f j := by
  let _ := (W.boundaryInclusion k).toRingHom.toAlgebra
  let _ := (W'.boundaryInclusion k).toRingHom.toAlgebra
  have := W.free_boundary k
  have : IsScalarTower k (MvPolynomial W.BoundaryVar k) (MvPolynomial W.Var k) :=
    IsScalarTower.of_algebraMap_eq fun c => ((W.boundaryInclusion k).commutes c).symm
  have : IsScalarTower k (MvPolynomial W.BoundaryVar k) (MvPolynomial W'.Var k) :=
    IsScalarTower.of_algebraMap_eq fun c => ((W'.boundaryInclusion k).commutes c).symm
  let fR : W.Space k →ₗ[MvPolynomial W.BoundaryVar k] W'.Space k :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun q x => by
        rw [show q • x = W.boundaryInclusion k q • x from
            Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl, hlin]
        exact Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl }
  obtain ⟨H, hH⟩ := Koszul.exists_nullHomotopy (R := MvPolynomial W.BoundaryVar k)
    (a := W.rowLeft k N) (b := W.rowRight k) (a' := W'.rowLeft k N) hexact hW hW' fR hf hI
    (LinearMap.congr_fun hcomm)
  let H' : W.Space k →ₗ[k] W'.Space k := H.restrictScalars k
  have hlinH : IsBoundaryLinear H' := fun q x => by
    have h := H.map_smul q x
    convert h using 1
    · exact congrArg H (Finsupp.ext fun S => by simp [Algebra.smul_def]; rfl)
    · exact Finsupp.ext fun S => by simp [H', Algebra.smul_def]; rfl
  refine ⟨component N 1 (j - (N + 1)) H', hlinH.component _ _, isHomogeneous_component _ _ _, ?_⟩
  have hD := W.isHomogeneous_differential k N
  have hD' := W'.isHomogeneous_differential k N
  rw [← component_comp_right hD, ← component_comp_left hD', show (1 : ZMod 2) + 1 = 0 from rfl,
    show (N : ℤ) + 1 + (j - (N + 1)) = j by ring, show j - (N + 1) + ((N : ℤ) + 1) = j by ring,
    ← component_add]
  conv_lhs => rw [← component_eq_self hhom]
  exact congrArg _ (LinearMap.ext hH)

end MarkedWeb

end FoamCat
