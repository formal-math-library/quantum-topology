/-
The lowest coefficients at the points with a simple fibre.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ClassicalObjects
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.FrobeniusBasis
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.InvertibleBottom
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestFunctions
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestGenerated
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LowestPower
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SimplePoint

/-!
# The lowest coefficients at the points with a simple fibre

Let a coefficient of lowest weight on `G` vanish at the image of a point of `G ^ (2 g)` under the
moment map.  Then so does the one of weight `-2ρ`, so the lowest coefficient of the matrix of the
boundary on an object of lowest degree `-2ρ` is nilpotent in the fibre of the moduli algebra at
this point.  It commutes with the algebra up to the torus.  If the fibre is simple it vanishes
there, and with it all coefficients at the lowest linear form on an object that the `E_i` generate,
which is not possible as the matrix is invertible.

* `FurtherTheorems.PuncturedSurface.apply_momentMap_ne_zero_of_isSimplePoint`: no coefficient of
  lowest weight vanishes at a point with a simple fibre.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization ShortProofs
open ChainFactorization.ClassicalCharacterVariety
open FurtherTheory.CharacterVariety (handleUnit momentMatrix_eq)

noncomputable section

namespace FurtherTheorems.PuncturedSurface

/-- An ideal of the source of a map with central image generates a two-sided ideal. -/
theorem isTwoSided_map {Z A F : Type*} [CommRing Z] [Ring A] [FunLike F Z A] [RingHomClass F Z A]
    {f : F} (hf : ∀ z a, f z * a = a * f z) (I : Ideal Z) : (I.map f).IsTwoSided :=
  ⟨fun {a} b ha => by
    induction ha using Submodule.span_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add a a' _ _ h h' => rw [add_mul]; exact add_mem h h'
    | smul c a _ h => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c h
    | mem a h =>
      obtain ⟨z, hz, rfl⟩ := h
      rw [hf]
      exact Ideal.mul_mem_left _ b (Ideal.mem_map_of_mem f hz)⟩

/-- A nilpotent element of a simple fibre that commutes with the algebra up to its elements
vanishes. -/
theorem IsSimplePoint.mem_of_pow_mem {K Z A : Type*} [CommRing K] [CommRing Z] [Algebra K Z]
    [Ring A] [Algebra K A] {f : Z →ₐ[K] A} {x : Z →ₐ[K] K} (h : IsSimplePoint f x)
    (hf : ∀ z a, f z * a = a * f z) {s : A} (hs : ∀ a, ∃ b, s * a = b * s) {n : ℕ}
    (hn : s ^ n ∈ (RingHom.ker x).map f) : s ∈ (RingHom.ker x).map f := by
  have hJ : ((RingHom.ker x).map f).IsTwoSided := isTwoSided_map hf _
  set J := (RingHom.ker x).map f
  have hmem : ∀ a, a ∈ J ⊔ Ideal.span {s} ↔ ∃ b, a - b * s ∈ J := fun a => by
    constructor
    · intro ha
      obtain ⟨j, hj, t, ht, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ht
      exact ⟨b, by rwa [add_sub_cancel_right]⟩
    · rintro ⟨b, hb⟩
      rw [← sub_add_cancel a (b * s)]
      exact add_mem (Ideal.mem_sup_left hb)
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self s)))
  refine h.2 (J ⊔ Ideal.span {s}) ⟨fun {a} c ha => ?_⟩ (fun z hz => ?_) (fun htop => h.1 ?_)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  · obtain ⟨b, hb⟩ := (hmem a).1 ha
    obtain ⟨c', hc'⟩ := hs c
    refine (hmem _).2 ⟨b * c', ?_⟩
    rw [mul_assoc, ← hc', ← mul_assoc, ← sub_mul]
    exact hJ.mul_mem_of_left c hb
  · exact Ideal.mem_sup_left (Ideal.mem_map_of_mem f hz)
  · obtain ⟨b, hb⟩ := (hmem 1).1 ((Ideal.eq_top_iff_one _).1 htop)
    rw [Ideal.eq_top_iff_one]
    have key : ∀ m, 1 - b ^ m * s ^ m ∈ J := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : 1 - b ^ (m + 1) * s ^ (m + 1) =
            (1 - b ^ m * s ^ m) + b ^ m * ((1 - b * s) * s ^ m) := by
          rw [pow_succ, pow_succ']
          noncomm_ring
        rw [h1]
        exact add_mem ih (Ideal.mul_mem_left _ _ (hJ.mul_mem_of_left _ hb))
    have h1 := add_mem (key n) (Ideal.mul_mem_left _ (b ^ n) hn)
    rwa [sub_add_cancel] at h1

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The lowest coefficient of the matrix of the boundary commutes with the moduli algebra up to its
torus. -/
theorem coef_momentMatrix_mul (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    {V : FreeLusztigRep G ℂ q} {m : Λ →+ ℤ} {x : Λ} (hm : ∀ y, D.bicharacter x y = q ^ m y)
    (hx : IsBottom V x) {v : V.obj.V} (hv : v ∈ V.obj.weight x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (a : moduliAlgebra D g) :
    coef (momentMatrix D g V) v φ * a =
      surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m))
        (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) a) *
          coef (momentMatrix D g V) v φ := by
  have h : coef (momentMatrix D g V * _) v φ = coef (_ * momentMatrix D g V) v φ :=
    congrArg (fun X => coef X v φ) (momentMatrix_mul_braidHom V D hq hD
      (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) a))
  rwa [coef_mul_eq_rightCoef, applyMatrix_braidHom_bottom hq hD hm hx hv, rightCoef_tmul,
    (surfaceAct_K_neg m a).1,
    rightCoef_eq_mul fun w => coef_braidHom_bottom hq hD hm hx hφ w _] at h

/-- The action of `E_i` on the products of the moduli algebra. -/
theorem surfaceAct_E_mul (i : I) (a b : moduliAlgebra D g) :
    surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) (a * b) =
      surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) a *
          surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i)) b +
        a * surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) b := by
  rw [surfaceAct, (moduliAlgebra.action D g).act_mul, RestrictedUq.comul_E_one]
  simp [TensorProduct.add_tmul]

/-- The torus of the quantum group acts on the products of the moduli algebra. -/
theorem surfaceAct_K_mul (m : Λ →+ ℤ) (a b : moduliAlgebra D g) :
    surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) (a * b) =
      surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a *
        surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) b := by
  rw [surfaceAct, (moduliAlgebra.action D g).act_mul, RestrictedUq.comul_K]
  simp

/-- The entries on transparent objects are fixed by the torus and killed by the `E_i`. -/
theorem surfaceAct_transparent {t : moduliAlgebra D g} (ht : t ∈ transparentSubalgebra D g) :
    (∀ m, surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) t = t) ∧
      ∀ i, surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) t = 0 := by
  induction ht using Algebra.adjoin_induction with
  | algebraMap c =>
    have h1 := (moduliAlgebra.action D g).act_one
    refine ⟨fun m => ?_, fun i => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, surfaceAct, h1, RestrictedUq.counit_K, one_smul]
    · rw [Algebra.algebraMap_eq_smul_one, map_smul, surfaceAct, h1, RestrictedUq.counit_E,
        if_neg one_ne_zero, zero_smul, smul_zero]
  | add a b _ _ ha hb =>
    exact ⟨fun m => by rw [map_add, ha.1, hb.1], fun i => by rw [map_add, ha.2, hb.2, add_zero]⟩
  | mul a b _ _ ha hb =>
    exact ⟨fun m => by rw [surfaceAct_K_mul, ha.1, hb.1], fun i => by
      rw [surfaceAct_E_mul, ha.2, hb.2, zero_mul, mul_zero, add_zero]⟩
  | mem t ht =>
    obtain ⟨l, V, hV, ξ, rfl⟩ := ht
    have : Module.Finite ℂ V.obj.V := V.property.1
    obtain ⟨hE, -, hK⟩ : (∀ i, V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) = 0) ∧
        (∀ i, V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) = 0) ∧
          ∀ m, V.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q m) = 1 := by
      have h := fun v => V.obj.mem_smallInvariants.1 (hV.ge (Submodule.mem_top (x := v)))
      exact ⟨fun i => LinearMap.ext fun v => (h v).1 i, fun i => LinearMap.ext fun v => (h v).2.1 i,
        fun m => LinearMap.ext fun v => (h v).2.2 m⟩
    have hX := fun h => (isInvariantMatrix_loopMatrix (D := D) l V).act_entriesOf_eq ξ h
    refine ⟨fun m => (hX _).trans ?_, fun i => (hX _).trans ?_⟩
    · have h : conjMap V.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q m) = LinearMap.id :=
        LinearMap.ext fun e => by
          simp [conjMap, conjPair, RestrictedUq.comul_K, RestrictedUq.antipode_K, hK]
      rw [h, LinearMap.comp_id]
    · have h : conjMap V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1) = 0 :=
        LinearMap.ext fun e => by
          simp [conjMap, conjPair, RestrictedUq.comul_E_one, RestrictedUq.antipode_E_one, hE]
      rw [h, LinearMap.comp_zero, map_zero]

/-- A linear form of lowest degree vanishes after `E_i`. -/
theorem form_comp_opE_eq_zero {V : FreeLusztigRep G ℂ q} {x : Λ} (hx : IsBottom V x)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (i : I) :
    φ ∘ₗ opE V i = 0 := V.obj.linearMap_ext fun y u hu => by
  have h := V.obj.E_mem i 1 y u hu
  rw [one_smul] at h
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases hy : y + G.root i = x
  · have h0 := hx (Finsupp.single i 1) (Finsupp.single_nonneg.2 zero_le_one)
      (Finsupp.single_ne_zero.2 one_ne_zero)
    rw [Finsupp.linearCombination_single, one_smul, ← hy, add_sub_cancel_right] at h0
    rw [h0, Submodule.mem_bot] at hu
    rw [hu, map_zero, map_zero]
  · exact hφ _ hy _ h

/-- `E_i` moves the coefficients of the matrix of the boundary at a linear form of lowest degree. -/
theorem surfaceAct_E_coef_momentMatrix {V : FreeLusztigRep G ℂ q} {x : Λ} (hx : IsBottom V x)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (i : I)
    (v : V.obj.V) :
    surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) (coef (momentMatrix D g V) v φ) =
      coef (momentMatrix D g V) (opE V i v) φ := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  refine ((isInvariantMatrix_momentMatrix D g V).act_entriesOf_eq _ _).trans ?_
  congr 1
  refine LinearMap.ext fun e => ?_
  have h := fun u => LinearMap.congr_fun (form_comp_opE_eq_zero hx hφ i) u
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp [conjMap, conjPair, RestrictedUq.comul_E_one, RestrictedUq.antipode_E_one,
    HopfAlgebra.antipode_one, h]

/-- An ideal stable under the `E_i` that contains the lowest coefficient of the matrix of the
boundary on an object that the `E_i` generate is everything. -/
theorem eq_top_of_coef_momentMatrix_mem {J : Ideal (moduliAlgebra D g)} [J.IsTwoSided]
    (hJ : ∀ i, ∀ a ∈ J, surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) a ∈ J)
    {V : FreeLusztigRep G ℂ q} {x : Λ} (hx : IsBottom V x) {v : V.obj.V}
    (hgen : ∀ N : Submodule ℂ V.obj.V, v ∈ N → (∀ i, ∀ w ∈ N, opE V i w ∈ N) → N = ⊤)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (h1 : φ v = 1)
    (h : coef (momentMatrix D g V) v φ ∈ J) : J = ⊤ := by
  have hN : ((J.restrictScalars ℂ).comap ((coefLin (momentMatrix D g V)).flip φ)) = ⊤ :=
    hgen _ h fun i w hw =>
      (congrArg (· ∈ J) (surfaceAct_E_coef_momentMatrix hx hφ i w)).mp (hJ i _ hw)
  have hmem : ∀ u, coef (momentMatrix D g V) u φ ∈ J := fun u => hN.ge (Submodule.mem_top (x := u))
  have hu := (List.ofFn fun i : Fin g => handleUnit D i V).prod.isUnit
  rw [← momentMatrix_eq] at hu
  obtain ⟨M, hM⟩ := hu.exists_right_inv
  have h2 : coef (momentMatrix D g V * M) v φ ∈ J := by
    rw [coef_mul_eq_rightCoef]
    generalize applyMatrix M v = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact J.zero_mem
    | tmul u a => exact J.mul_mem_right a (hmem u)
    | add s t hs ht => rw [map_add]; exact J.add_mem hs ht
  rwa [hM, coef_one, h1, map_one, ← Ideal.eq_top_iff_one] at h2

section Frobenius

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- The ideals generated by functions on `G ^ (2 g)` are stable under the torus and the `E_i`. -/
theorem surfaceAct_mem_map (hFr : IsFrobeniusMap D g Fr)
    {J : Ideal (FramedRing (ClassicalFunctions G) g)} {a : moduliAlgebra D g} (ha : a ∈ J.map Fr) :
    (∀ m, surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a ∈ J.map Fr) ∧
      ∀ i, surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) a ∈ J.map Fr := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨fun m => by rw [map_add]; exact add_mem (ha.1 m) (hb.1 m), fun i => by
      rw [map_add]; exact add_mem (ha.2 i) (hb.2 i)⟩
  | smul c a _ ha =>
    exact ⟨fun m => by
      rw [smul_eq_mul, surfaceAct_K_mul]
      exact Ideal.mul_mem_left _ _ (ha.1 m), fun i => by
        rw [smul_eq_mul, surfaceAct_E_mul]
        exact add_mem (Ideal.mul_mem_left _ _ (ha.1 _)) (Ideal.mul_mem_left _ _ (ha.2 i))⟩
  | mem a ha =>
    obtain ⟨z, hz, rfl⟩ := ha
    have h := surfaceAct_transparent (range_le_transparentSubalgebra hFr ⟨z, rfl⟩)
    exact ⟨fun m => (congrArg (· ∈ J.map Fr) (h.1 m)).mpr (Ideal.mem_map_of_mem Fr hz), fun i =>
      (congrArg (· ∈ J.map Fr) (h.2 i)).mpr (zero_mem _)⟩

/-- The powers of a coefficient of lowest weight. -/
theorem IsLowestCoefficient.pow_succ {x : Λ} {c : ClassicalFunctions G}
    (hc : IsLowestCoefficient x c) (n : ℕ) : IsLowestCoefficient ((n + 1) • x) (c ^ (n + 1)) := by
  induction n with
  | zero => rwa [zero_add, one_smul, pow_one]
  | succ n ih =>
    rw [_root_.pow_succ, succ_nsmul]
    exact ih.mul hc

/-- **At a point with a simple fibre no lowest coefficient vanishes** on the moment map. -/
theorem apply_momentMap_ne_zero_of_isSimplePoint (hD : D.qRoot ^ orderOf q = 1)
    (hFr : IsFrobeniusMap D g Fr)
    {x : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ} (hx : IsSimplePoint Fr x) {y : Λ}
    {c : ClassicalFunctions G} (hc : IsLowestCoefficient y c) :
    x (momentMap (ClassicalFunctions G) g c) ≠ 0 := by
  intro h0
  have hq := hFr.1
  have hZ : ∀ z a, Fr z * a = a * Fr z := fun z a => (Subalgebra.mem_center_iff.1
    (transparentSubalgebra_le_center hq (RibbonDatum.bicharacter_nsmul_left hD)
      (range_le_transparentSubalgebra hFr ⟨z, rfl⟩)) a).symm
  -- the coefficient of a regular weight with small values also vanishes
  let ν : I →₀ ℤ := -(Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm G.cartan.twoRho
  let r : Λ := Finsupp.linearCombination ℤ G.root ν
  have hr : ∀ i, G.coroot i r = -2 := fun i => by
    change G.coroot i (Finsupp.linearCombination ℤ G.root (-_)) = -2
    rw [map_neg, Finsupp.linearCombination_eq_fintype_linearCombination_apply,
      Fintype.linearCombination_apply, map_neg, G.coroot_sum_twoRho_smul_root]
  obtain ⟨c₀, hc₀⟩ := exists_isLowestCoefficient (x := r) fun i => by rw [hr]; norm_num
  have h1 : x (momentMap (ClassicalFunctions G) g c₀) = 0 := by
    let n : ℕ := (∑ i, |G.coroot i y|).toNat
    have hn : ∀ i, |G.coroot i y| ≤ n := fun i =>
      (Finset.single_le_sum (fun j _ => abs_nonneg (G.coroot j y)) (Finset.mem_univ i)).trans
        (Int.self_le_toNat _)
    obtain ⟨d, hd⟩ := exists_isLowestCoefficient (x := (n + 1) • r - y) fun i => by
      have := (neg_le_abs (G.coroot i y)).trans (hn i)
      rw [map_sub, map_nsmul, hr, nsmul_eq_mul]
      push_cast
      linarith
    have h := hc.mul hd
    rw [add_sub_cancel] at h
    have h2 := congrArg (fun f => x (momentMap (ClassicalFunctions G) g f))
      ((hc₀.pow_succ n).unique h)
    simp only [map_pow, map_mul, h0, zero_mul] at h2
    exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 h2
  obtain ⟨V, v, hV, hv, hv0, hgen⟩ := exists_isBottom_generated hq (x := r)
    (fun i => by rw [hr]; norm_num) fun i => by
      have h2 := hq.one_lt
      obtain ⟨m, hm⟩ := hq.odd
      rw [hr]
      omega
  obtain ⟨φ, hφ, hφ1⟩ := exists_form_eq_one hv hv0
  have := isTwoSided_map hZ (RingHom.ker x)
  refine hx.1 (eq_top_of_coef_momentMatrix_mem (fun i a ha => (surfaceAct_mem_map hFr ha).2 i)
    hV hgen hφ hφ1 (hx.mem_of_pow_mem hZ (n := orderOf q) (fun a => ⟨_, coef_momentMatrix_mul hq hD
      (fun z => (bicharacter_linearCombination D z ν).2) hV hv hφ a⟩) ?_))
  rw [coef_momentMatrix_pow hD hFr (hV.isLowestVector hv) hφ hφ1 hc₀]
  exact Ideal.mem_map_of_mem Fr h1

end Frobenius

end FurtherTheorems.PuncturedSurface

end
