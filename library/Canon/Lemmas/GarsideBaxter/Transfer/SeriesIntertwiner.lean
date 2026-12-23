/-
The series of the R-matrix intertwines the coproduct and the opposite coproduct.
-/
import Canon.Lemmas.GarsideBaxter.Loop.BorelPair
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.GarsideBaxter.Transfer.Basic
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor
import Canon.Lemmas.GarsideBaxter.Transfer.TensorTrace
import Canon.Lemmas.GarsideBaxter.Loop.TypeOneLetters
import Canon.Lemmas.GarsideBaxter.Transfer.DualRestrict
import Canon.Lemmas.GarsideBaxter.Transfer.Hexagon
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The R-matrix series as an intertwiner

On `V ⊗ W` the coproduct and the opposite coproduct, with the first factor twisted by `τ_a`, depend
polynomially on `a`.  With these polynomials the series `L(z) = ∑_m θ_m q^{-t} z^m` intertwines
every element of the Borel algebra: the elements for which it does form a subalgebra that contains
the generators.

## Main statements

* `GarsideBaxter.Transfer.coproductEnd`, `opCoproductEnd`, `rSeries`.
* `GarsideBaxter.Transfer.tensor_hom_ext`: maps that agree on tensors of weight vectors.
* `GarsideBaxter.Transfer.IsNodeCoproduct`, `exists_isNodeCoproduct`.
* `GarsideBaxter.Transfer.exists_rSeries_intertwines`: **the intertwining property**.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (scaleBorel comulGen generatorMap eNought PathsProportional)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] (W : TypeOneModule C q)

/-- The coproduct on `V(a) ⊗ W`. -/
noncomputable def coproductEnd (a : ℂˣ) : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  (pairEnd V W).comp ((Algebra.TensorProduct.map (scaleBorel a).toAlgHom (borel C q).val).comp Δ)

/-- The opposite coproduct on `V(a) ⊗ W`. -/
noncomputable def opCoproductEnd (a : ℂˣ) : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  (pairEnd V W).comp ((Algebra.TensorProduct.map (scaleBorel a).toAlgHom (borel C q).val).comp
    ((Algebra.TensorProduct.comm ℂ (borel C q) (borel C q)).toAlgHom.comp Δ))

/-- The series `∑_m θ_m T z^m`, `T` standing for the operator `q^{-t}`. -/
noncomputable def rSeries (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q)
    (T : End ℂ (V ⊗[ℂ] W)) : PowerSeries (End ℂ (V ⊗[ℂ] W)) :=
  PowerSeries.mk fun m => thetaMode V W Θ m * T

variable {Δ V W}

/-- `τ_a` fixes `k^μ`. -/
theorem scaleBorel_torus (a : ℂˣ) (μ : I → ℤ) : scaleBorel a (torus C q μ) = torus C q μ :=
  Subtype.ext <| by
    rw [Borel.coe_scaleBorel]
    simp only [torus, kWeight]
    rw [Borel.scaleLoop_toLoop, Borel.scaleAffine_kMonomial]

/-- `τ_a` on the generators of the nodes. -/
theorem scaleBorel_nodeE {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) (a : ℂˣ) (o : Option I) :
    scaleBorel a (nodeE C q e₀ o) = (a : ℂ) ^ (if o = none then 1 else 0) • nodeE C q e₀ o := by
  obtain ⟨l, j, -, ⟨c, hc⟩, -, -⟩ :=
    isNodeZeroPair_iff.1 hp
  refine Subtype.ext ?_
  rw [Borel.coe_scaleBorel, Subalgebra.coe_smul]
  cases o with
  | none =>
    rw [if_pos rfl, pow_one, nodeE, hc, map_smul, Borel.scaleLoop_toLoop, Borel.scaleAffine_eZero,
      map_smul, smul_comm]
  | some i =>
    rw [if_neg (Option.some_ne_none i), pow_zero, one_smul]
    simp [nodeE, QuantumAffine.Borel.e]

/-- The generators of the nodes and the torus generate the Borel algebra. -/
theorem adjoin_nodeE_eq_top (hpath : PathsProportional C q) {e₀ : borel C q}
    {f₀ : QuantumLoop C q} (hp : IsNodeZeroPair C q e₀ f₀) :
    Algebra.adjoin ℂ (Set.range (nodeE C q e₀) ∪ Set.range (torus C q)) = ⊤ := by
  obtain ⟨l, j, hlj, ⟨c, hc⟩, -, -⟩ :=
    isNodeZeroPair_iff.1 hp
  rw [eq_top_iff, ← Borel.adjoin_node_eq_top (C := C) (q := q) hpath
    (⟨(l, j), hlj⟩ : {p : List I × I // IsHighestRootPath C p.1 p.2})]
  refine Algebra.adjoin_le ?_
  rintro _ (⟨o, rfl⟩ | ⟨μ, rfl⟩)
  · cases o with
    | none =>
      have h : Borel.nodeLetter (q := q) ⟨(l, j), hlj⟩ none = ((c⁻¹ : ℂˣ) : ℂ) • e₀ :=
        Subtype.ext <| by
          rw [Subalgebra.coe_smul, hc, smul_smul, Units.inv_mul, one_smul]
          rfl
      rw [SetLike.mem_coe, h]
      have he : e₀ ∈ Algebra.adjoin ℂ (Set.range (nodeE C q e₀) ∪ Set.range (torus C q)) :=
        Algebra.subset_adjoin (Or.inl ⟨none, rfl⟩)
      exact Subalgebra.smul_mem _ he _
    | some i => exact Algebra.subset_adjoin (Or.inl ⟨some i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)

omit [Fintype I] [DecidableEq I] [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] in
/-- Maps out of `V ⊗ W` that agree on the tensors of members of a spanning family and of weight
vectors are equal. -/
theorem tensor_hom_ext {ι M : Type*} [AddCommGroup M] [Module ℂ M] {p : ι → Submodule ℂ V}
    (htop : ⨆ i, p i = ⊤) {f g : V ⊗[ℂ] W →ₗ[ℂ] M}
    (h : ∀ i, ∀ v ∈ p i, ∀ z, ∀ w ∈ QuantumAffine.weightSpace C q W z,
      f (v ⊗ₜ w) = g (v ⊗ₜ w)) : f = g := by
  refine TensorProduct.ext' fun v w => ?_
  have hv : v ∈ ⨆ i, p i := htop ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem i v hv =>
    have hw : w ∈ ⨆ z, QuantumAffine.weightSpace C q W z := W.typeOne.2.symm ▸ Submodule.mem_top
    induction hw using Submodule.iSup_induction' with
    | mem z w hw => exact h i v hv z w hw
    | zero => simp
    | add a b _ _ ha hb => simp only [tmul_add, map_add, ha, hb]
  | zero => simp
  | add a b _ _ ha hb => simp only [add_tmul, map_add, ha, hb]

variable {h : ℂ} {T : End ℂ (V ⊗[ℂ] W)}
  (hT : ∀ (y z : I → ℤ),
    ∀ v ∈ QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y),
    ∀ w ∈ QuantumAffine.weightSpace C q W z,
      T (v ⊗ₜ w) = Complex.exp (-h * (weightPairing C y z : ℂ)) • (v ⊗ₜ w))
  (htop : ⨆ y : I → ℤ,
    QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y) = ⊤)

/-- The value of a monomial in the `k_i` on a weight vector of a module over the Borel algebra. -/
theorem torus_smul_of_mem {y : I → ℤ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y))
    (μ : I → ℤ) : torus C q μ • v = ((q ^ C.form μ y : ℂˣ) : ℂ) • v := by
  induction μ using torus_induction with
  | h0 => simp [CartanDatum.form]
  | hadd μ ν hμ hν =>
    rw [← torus_mul_torus, mul_smul, hν, smul_comm, hμ, smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    simp [CartanDatum.form, add_mul, Finset.sum_add_distrib, add_comm]
  | hsingle i s =>
    have hone : torus C q (Pi.single i 1) • v = ((q ^ ((C.d i : ℤ) * y i) : ℂˣ) : ℂ) • v := by
      have h := nodeK_eq_torus (C := C) (q := q) 1 (some i)
      simp only [Units.val_one, one_smul, Loop.affineRoot, nodeK] at h
      rw [← h, Borel.mem_weightSpace_iff.1 hv i, QuantumAffine.Borel.weightCharacter, zpow_mul,
        zpow_natCast]
      rfl
    have hsc : ∀ n : ℤ, C.form (n • Pi.single i 1) y = n * ((C.d i : ℤ) * y i) := fun n => by
      rw [← Pi.single_smul, smul_eq_mul, mul_one, CartanDatum.form, Finset.sum_eq_single i
        (fun j _ hj => by simp [hj]) (by simp)]
      simp [mul_comm]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [hsc, Units.val_one, one_smul, one_mul, hone]
    · rw [hsc, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_one_mul]
      calc torus C q (-Pi.single i 1) • v
          = torus C q (-Pi.single i 1) • (((q ^ (-((C.d i : ℤ) * y i)) : ℂˣ) : ℂ) •
              (torus C q (Pi.single i 1) • v)) := by
            rw [hone, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
              Units.val_one, one_smul]
        _ = _ := by
          rw [smul_comm, ← mul_smul, torus_mul_torus, neg_add_cancel, torus_zero, one_smul]

/-- An element of weight `γ` of the Borel algebra moves the weights of a module by `γ`. -/
theorem smul_mem_weightSpace_add {γ : I → ℤ} {b : borel C q}
    (hb : (b : QuantumLoop C q) ∈ adWeight C (qPow C q) (Borel.loopK C q) γ) {y : I → ℤ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V (QuantumAffine.Borel.weightCharacter C q y)) :
    b • v ∈ QuantumAffine.Borel.weightSpace C q V
      (QuantumAffine.Borel.weightCharacter C q (y + C.toWeight γ)) := by
  convert smul_mem_weightSpace hb hv using 2
  funext i
  simp [QuantumAffine.Borel.weightCharacter, Borel.rootWeight_apply, zpow_add, mul_comm]

include hT htop in
/-- `q^{-t}` commutes with `k^μ ⊗ k^μ`. -/
theorem commute_cartan_torus (μ : I → ℤ) :
    Commute T (pairEnd V W (torus C q μ ⊗ₜ (torus C q μ : QuantumLoop C q))) := by
  refine tensor_hom_ext htop fun y v hv z w hw => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, hT y z v hv w hw, map_smul, pairEnd_tmul,
    torus_smul_of_mem hv,
    show W.loopEnd (torus C q _ : QuantumLoop C q) w = _ from Loop.torus_smul hw _,
    ← TensorProduct.smul_tmul', map_smul,
    TensorProduct.tmul_smul, map_smul, hT y z v hv w hw]
  simp only [smul_smul]
  congr 1
  ring

include hT htop in
/-- `q^{-t}` past `b ⊗ 1`, `b` of weight `γ`. -/
theorem cartan_mul_left (hC : C.IsFiniteType) (hh : Complex.exp h = q) {γ : I → ℤ}
    {b : borel C q}
    (hb : (b : QuantumLoop C q) ∈ adWeight C (qPow C q) (Borel.loopK C q) γ) :
    T * pairEnd V W (b ⊗ₜ (1 : QuantumLoop C q)) =
      pairEnd V W (b ⊗ₜ (torus C q (-γ) : QuantumLoop C q)) * T := by
  refine tensor_hom_ext htop fun y v hv z w hw => ?_
  rw [Module.End.mul_apply, pairEnd_tmul, map_one, Module.End.one_apply,
    hT _ _ _ (smul_mem_weightSpace_add hb hv) _ hw, Module.End.mul_apply, hT y z v hv w hw,
    map_smul, pairEnd_tmul,
    show W.loopEnd (torus C q _ : QuantumLoop C q) w = _ from Loop.torus_smul hw _,
    TensorProduct.tmul_smul, smul_smul,
    weightPairing_add_left, Rat.cast_add, mul_add, Complex.exp_add,
    exp_weightPairing_toWeight hC hh]
  congr 4
  simp only [CartanDatum.form, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

include hT htop in
/-- `q^{-t}` past `k^γ ⊗ x`, `x` of weight `γ`. -/
theorem cartan_mul_right (hC : C.IsFiniteType) (hh : Complex.exp h = q) {γ : I → ℤ}
    {x : QuantumLoop C q} (hx : x ∈ adWeight C (qPow C q) (Borel.loopK C q) γ) :
    T * pairEnd V W (torus C q γ ⊗ₜ x) = pairEnd V W ((1 : borel C q) ⊗ₜ x) * T := by
  refine tensor_hom_ext htop fun y v hv z w hw => ?_
  have hexp : Complex.exp (-h * (weightPairing C y (C.toWeight γ) : ℂ)) =
      ((q ^ (-C.form γ y) : ℂˣ) : ℂ) := by
    rw [weightPairing_toWeight_right hC, Rat.cast_intCast, mul_comm, mul_neg, ← neg_mul,
      ← Int.cast_neg, Complex.exp_int_mul, hh, Units.val_zpow_eq_zpow_val, CartanDatum.form]
    congr 3
    funext i
    ring
  rw [Module.End.mul_apply, pairEnd_tmul, torus_smul_of_mem hv, ← TensorProduct.smul_tmul',
    map_smul, hT _ _ _ hv _ (loopEnd_mem_weightSpace hx hw), Module.End.mul_apply,
    hT y z v hv w hw, map_smul, pairEnd_tmul, one_smul, smul_smul, weightPairing_add_right,
    Rat.cast_add, mul_add, Complex.exp_add, hexp, mul_left_comm, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, mul_one]

/-- The coproduct on the generators of the nodes and on the torus. -/
structure IsNodeCoproduct (e₀ : borel C q) (Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q) :
    Prop where
  /-- The monomials in the `k_i` are group-like. -/
  map_torus : ∀ μ, Δ (torus C q μ) = torus C q μ ⊗ₜ torus C q μ
  /-- The coproduct of `e_o`. -/
  map_nodeE : ∀ o, Δ (nodeE C q e₀ o) =
    nodeE C q e₀ o ⊗ₜ 1 + nodeK C q 1 o ⊗ₜ nodeE C q e₀ o

/-- The Borel algebra has a coproduct of that kind. -/
theorem exists_isNodeCoproduct (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (hp : IsNodeZeroPair C q e₀ f₀) : ∃ Δ, IsNodeCoproduct e₀ Δ := by
  obtain ⟨Δ, hΔ⟩ := GarsideBaxter.Borel.exists_coproduct hC hind hq
  obtain ⟨l, j, hlj, ⟨c, hc⟩, -, -⟩ :=
    isNodeZeroPair_iff.1 hp
  refine ⟨Δ, torus_induction ?_ (fun μ ν hμ hν => ?_) fun i s => ?_, fun o => ?_⟩
  · rw [torus_zero, map_one]
    rfl
  · rw [← torus_mul_torus, map_mul, hμ, hν, Algebra.TensorProduct.tmul_mul_tmul]
  · rw [show torus C q ((s : ℤ) • Pi.single i 1) = QuantumAffine.Borel.k C q s i from
      (nodeK_eq_torus (C := C) (q := q) s (some i)).symm]
    exact hΔ (.inl (s, i))
  · cases o with
    | some i => exact hΔ (.inr (.inl i))
    | none =>
      have he : nodeE C q e₀ none = (c : ℂ) • eNought C q ⟨(l, j), hlj⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_smul, nodeE, hc]; rfl)
      have h : Δ (eNought C q ⟨(l, j), hlj⟩) = _ := hΔ (.inr (.inr ⟨(l, j), hlj⟩))
      rw [he, map_smul, h, comulGen, smul_add, smul_tmul', TensorProduct.tmul_smul]
      rfl

/-- The value of a polynomial with coefficients in an algebra at a complex number. -/
noncomputable def evalCentral {A : Type*} [Ring A] [Algebra ℂ A] (a : ℂ) : Polynomial A →+* A :=
  Polynomial.eval₂RingHom' (RingHom.id A) (algebraMap ℂ A a) fun x => (Algebra.commutes a x).symm

/-- The evaluation of a constant. -/
@[simp]
theorem evalCentral_C {A : Type*} [Ring A] [Algebra ℂ A] (a : ℂ) (x : A) :
    evalCentral a (Polynomial.C x) = x :=
  Polynomial.eval₂_C _ _

/-- The evaluation of the variable. -/
@[simp]
theorem evalCentral_X {A : Type*} [Ring A] [Algebra ℂ A] (a : ℂ) :
    evalCentral a (Polynomial.X : Polynomial A) = algebraMap ℂ A a :=
  Polynomial.eval₂_X _ _

include hT htop in
/-- **The intertwining property.** For every `x` there are polynomials `p`, `p'` whose values at
`a` are the coproduct and the opposite coproduct of `x` on `V(a) ⊗ W`, with `L(z) p = p' L(z)`. -/
theorem exists_rSeries_intertwines (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hh : Complex.exp h = q) {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ)
    (hΔ : IsNodeCoproduct e₀ Δ) (x : borel C q) :
    ∃ p p' : Polynomial (End ℂ (V ⊗[ℂ] W)),
      (∀ a : ℂˣ, evalCentral (a : ℂ) p = coproductEnd Δ V W a x) ∧
      (∀ a : ℂˣ, evalCentral (a : ℂ) p' = opCoproductEnd Δ V W a x) ∧
      rSeries V W Θ T * (p : PowerSeries (End ℂ (V ⊗[ℂ] W))) =
        (p' : PowerSeries (End ℂ (V ⊗[ℂ] W))) * rSeries V W Θ T := by
  have hop : ∀ b c : borel C q,
      ((Algebra.TensorProduct.comm ℂ (borel C q) (borel C q)).toAlgHom) (b ⊗ₜ c) = c ⊗ₜ b :=
    fun b c => rfl
  let S : Subalgebra ℂ (borel C q) :=
    { carrier := {x | ∃ p p' : Polynomial (End ℂ (V ⊗[ℂ] W)),
        (∀ a : ℂˣ, evalCentral (a : ℂ) p = coproductEnd Δ V W a x) ∧
        (∀ a : ℂˣ, evalCentral (a : ℂ) p' = opCoproductEnd Δ V W a x) ∧
        rSeries V W Θ T * (p : PowerSeries (End ℂ (V ⊗[ℂ] W))) =
          (p' : PowerSeries (End ℂ (V ⊗[ℂ] W))) * rSeries V W Θ T}
      mul_mem' := by
        rintro x y ⟨p, p', h1, h2, h3⟩ ⟨r, r', g1, g2, g3⟩
        exact ⟨p * r, p' * r', fun a => by rw [map_mul, map_mul, h1, g1],
          fun a => by rw [map_mul, map_mul, h2, g2], by
            rw [Polynomial.coe_mul, Polynomial.coe_mul, ← mul_assoc, h3, mul_assoc, g3, mul_assoc]⟩
      add_mem' := by
        rintro x y ⟨p, p', h1, h2, h3⟩ ⟨r, r', g1, g2, g3⟩
        exact ⟨p + r, p' + r', fun a => by rw [map_add, map_add, h1, g1],
          fun a => by rw [map_add, map_add, h2, g2], by
            rw [Polynomial.coe_add, Polynomial.coe_add, mul_add, add_mul, h3, g3]⟩
      algebraMap_mem' := fun c => by
        refine ⟨Polynomial.C (algebraMap ℂ _ c), Polynomial.C (algebraMap ℂ _ c), fun a => by simp,
          fun a => by simp, ?_⟩
        rw [Polynomial.coe_C]
        ext m : 1
        simp [Algebra.commutes] }
  suffices ⊤ ≤ S from this Algebra.mem_top
  rw [← adjoin_nodeE_eq_top (GarsideBaxter.Borel.pathsProportional hC hind hq)
    (rMatrix_nodePair hΘ)]
  refine Algebra.adjoin_le ?_
  rintro _ (⟨o, rfl⟩ | ⟨μ, rfl⟩)
  · set γ := Loop.affineRoot C o with hγ
    set e := nodeE C q e₀ o
    have he : (e : QuantumLoop C q) ∈ adWeight C (qPow C q) (Borel.loopK C q) γ :=
      nodeE_mem_adWeight (rMatrix_nodePair hΘ) o
    have hK : nodeK C q 1 o = torus C q γ := by
      rw [nodeK_eq_torus, Units.val_one, one_smul]
    have hK' : nodeK C q (-1) o = torus C q (-γ) := by
      rw [nodeK_eq_torus, Units.val_neg, Units.val_one, neg_one_smul]
    have hrel : ∀ m m', (∀ δ : Option I → ℕ, (δ + Pi.single o 1 : Option I → ℕ) none = m ↔
        δ none = m') →
        thetaMode V W Θ m * T * pairEnd V W (nodeK C q 1 o ⊗ₜ (e : QuantumLoop C q)) +
          thetaMode V W Θ m' * T * pairEnd V W (e ⊗ₜ (1 : QuantumLoop C q)) =
        pairEnd V W ((1 : borel C q) ⊗ₜ (e : QuantumLoop C q)) * (thetaMode V W Θ m * T) +
          pairEnd V W (e ⊗ₜ (nodeK C q 1 o : QuantumLoop C q)) * (thetaMode V W Θ m' * T) := by
      intro m m' hm
      rw [mul_assoc, mul_assoc, hK, cartan_mul_right hT htop hC hh he,
        cartan_mul_left hT htop hC hh he, ← hK', ← mul_assoc, ← mul_assoc, ← add_mul,
        relation_finsum hC hq hΘ o m m' hm, add_mul, mul_assoc, mul_assoc, hK]
    have hΔ1 : ∀ a : ℂˣ, coproductEnd Δ V W a e =
        ((a : ℂ) ^ (if o = none then 1 else 0)) • pairEnd V W (e ⊗ₜ (1 : QuantumLoop C q)) +
          pairEnd V W (nodeK C q 1 o ⊗ₜ (e : QuantumLoop C q)) := fun a => by
      rw [coproductEnd, AlgHom.comp_apply, AlgHom.comp_apply, hΔ.map_nodeE, map_add, map_add,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
        scaleBorel_nodeE (rMatrix_nodePair hΘ), map_one, hK, scaleBorel_torus,
          ← TensorProduct.smul_tmul',
        map_smul]
      rfl
    have hΔ2 : ∀ a : ℂˣ, opCoproductEnd Δ V W a e =
        pairEnd V W ((1 : borel C q) ⊗ₜ (e : QuantumLoop C q)) +
          ((a : ℂ) ^ (if o = none then 1 else 0)) •
            pairEnd V W (e ⊗ₜ (nodeK C q 1 o : QuantumLoop C q)) := fun a => by
      rw [opCoproductEnd, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hΔ.map_nodeE,
        map_add, hop, hop, map_add, map_add, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
          scaleBorel_nodeE (rMatrix_nodePair hΘ), map_one,
        ← TensorProduct.smul_tmul', map_smul]
      rfl
    cases o with
    | some i =>
      refine ⟨Polynomial.C (pairEnd V W (e ⊗ₜ (1 : QuantumLoop C q)) +
          pairEnd V W (nodeK C q 1 (some i) ⊗ₜ (e : QuantumLoop C q))),
        Polynomial.C (pairEnd V W ((1 : borel C q) ⊗ₜ (e : QuantumLoop C q)) +
          pairEnd V W (e ⊗ₜ (nodeK C q 1 (some i) : QuantumLoop C q))),
        fun a => by rw [evalCentral_C, hΔ1, if_neg (Option.some_ne_none i), pow_zero, one_smul],
        fun a => by rw [evalCentral_C, hΔ2, if_neg (Option.some_ne_none i), pow_zero, one_smul], ?_⟩
      rw [Polynomial.coe_C, Polynomial.coe_C]
      ext m : 1
      rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, rSeries, PowerSeries.coeff_mk, mul_add,
        add_mul, add_comm]
      exact hrel m m fun δ => by simp
    | none =>
      refine ⟨Polynomial.C (pairEnd V W (nodeK C q 1 none ⊗ₜ (e : QuantumLoop C q))) +
          Polynomial.X * Polynomial.C (pairEnd V W (e ⊗ₜ (1 : QuantumLoop C q))),
        Polynomial.C (pairEnd V W ((1 : borel C q) ⊗ₜ (e : QuantumLoop C q))) +
          Polynomial.X * Polynomial.C (pairEnd V W (e ⊗ₜ (nodeK C q 1 none : QuantumLoop C q))),
        fun a => by rw [map_add, map_mul, evalCentral_C, evalCentral_C, evalCentral_X,
          ← Algebra.smul_def, hΔ1, if_pos rfl, pow_one, add_comm],
        fun a => by rw [map_add, map_mul, evalCentral_C, evalCentral_C, evalCentral_X,
          ← Algebra.smul_def, hΔ2, if_pos rfl, pow_one], ?_⟩
      rw [Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul,
        Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_C, Polynomial.coe_X,
        mul_add, add_mul, ← mul_assoc, ← PowerSeries.X_mul]
      ext m : 1
      cases m with
      | zero =>
        simp only [map_add, mul_assoc, PowerSeries.coeff_zero_X_mul, add_zero,
          PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, rSeries, PowerSeries.coeff_mk]
        rw [hK, cartan_mul_right hT htop hC hh he, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * T) (thetaMode_zero_commute hC hq hΘ).eq
      | succ m =>
        simp only [map_add, mul_assoc, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, rSeries, PowerSeries.coeff_mk]
        simpa only [mul_assoc] using hrel (m + 1) m fun δ => by simp
  · refine ⟨Polynomial.C (pairEnd V W (torus C q μ ⊗ₜ (torus C q μ : QuantumLoop C q))),
      Polynomial.C (pairEnd V W (torus C q μ ⊗ₜ (torus C q μ : QuantumLoop C q))), fun a => ?_,
      fun a => ?_, ?_⟩
    · rw [evalCentral_C, coproductEnd, AlgHom.comp_apply, AlgHom.comp_apply, hΔ.map_torus,
        Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, scaleBorel_torus]
      rfl
    · rw [evalCentral_C, opCoproductEnd, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
        hΔ.map_torus, hop, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, scaleBorel_torus]
      rfl
    · rw [Polynomial.coe_C]
      ext m : 1
      rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul, rSeries, PowerSeries.coeff_mk]
      have hcomm : Commute (thetaMode V W Θ m)
          (pairEnd V W (torus C q μ ⊗ₜ (torus C q μ : QuantumLoop C q))) :=
        by
          rw [thetaMode, finsum_mem_eq_sum _ (finite_pairEnd_ne_zero hC hq hΘ m)]
          exact Commute.sum_left _ _ _ fun β _ =>
            ((commute_torus_tmul_torus hΘ μ β).map (pairEnd V W)).symm
      exact (hcomm.mul_left (commute_cartan_torus hT htop μ)).eq

end GarsideBaxter.Transfer
