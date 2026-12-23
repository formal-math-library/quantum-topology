/-
The dimension with all variables at zero is bounded by that over the polynomial ring.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.MinusVariables
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Putting the variables to zero

Let a square-zero matrix over a polynomial ring in `a` variables over a field have homology of
finite dimension `N`.  Putting one variable to zero at most doubles the dimension, as every class
of the quotient goes to one class of the complex with the classes coming from it as kernel; so with
all variables at zero the homology has dimension at most `2 ^ a * N`.  For a graded matrix the
dimensions of the graded pieces add up to at most this.  Neither a homotopy nor a grading is
needed for the first bound.

## Main results

* `Grid.finrank_specialised_le`: the bound.
* `Grid.sum_finrank_specialisedHomology_le`: the graded pieces.
-/

open Finset MonomialGenerators MvPolynomial SubquotientHomology Module

namespace Grid

variable {K : Type*} [Field K] {σ ι : Type*} [Fintype σ] [Fintype ι]

omit [Fintype σ] in
/-- One variable at zero at most doubles the dimension. -/
theorem finrank_homologyIn_killVar_le [DecidableEq ι] {Z : Finset ι} {j : ι} (hj : j ∉ Z)
    {d d' : ((σ × (ι → ℕ)) →₀ K) →ₗ[K] ((σ × (ι → ℕ)) →₀ K)}
    (hdd : d ∘ₗ d = 0) (hUd : mulVar K σ j ∘ₗ d = d ∘ₗ mulVar K σ j)
    (hπd : killVar K σ j ∘ₗ d = d' ∘ₗ killVar K σ j)
    (hd : ∀ c ∈ piece K (fun _ => (0 : ℤ)) Z 0, d c ∈ piece K (fun _ => (0 : ℤ)) Z 0)
    [Module.Finite K (homologyIn d (piece K (fun _ => (0 : ℤ)) Z 0)
      (piece K (fun _ => (0 : ℤ)) Z 0))] :
    Module.Finite K (homologyIn d' (piece K (fun _ => (0 : ℤ)) (insert j Z) 0)
      (piece K (fun _ => (0 : ℤ)) (insert j Z) 0)) ∧
    finrank K (homologyIn d' (piece K (fun _ => (0 : ℤ)) (insert j Z) 0)
      (piece K (fun _ => (0 : ℤ)) (insert j Z) 0)) ≤
      2 * finrank K (homologyIn d (piece K (fun _ => (0 : ℤ)) Z 0)
        (piece K (fun _ => (0 : ℤ)) Z 0)) := by
  set P := piece K (fun _ : σ × (ι → ℕ) => (0 : ℤ)) Z 0 with hP
  set P' := piece K (fun _ : σ × (ι → ℕ) => (0 : ℤ)) (insert j Z) 0 with hP'
  let U := mulVar K σ j
  let π := killVar K σ j
  let g : ((σ × (ι → ℕ)) →₀ K) →ₗ[K] ((σ × (ι → ℕ)) →₀ K) :=
    Finsupp.lcomapDomain _ (injective_addSingle j)
  have hgU : ∀ f, g (U f) = f := fun f => Finsupp.ext fun p => mulVar_apply_add j f p
  have hU : ∀ f, U f ∈ P → f ∈ P := fun f hf => by
    have := mem_piece_of_mulVar_mem (w := (0 : ℤ)) (fun _ => by simp) hf
    rwa [sub_zero] at this
  have hU' : ∀ f ∈ P, U f ∈ P := fun f hf => by
    rw [hP, mem_piece] at hf ⊢
    intro p hp
    refine ⟨fun i hi => ?_, rfl⟩
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    classical
    have hsupp := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hp)
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hsupp
    simp [hij, (hf q (Finsupp.mem_support_iff.1 hq)).1 i hi]
  have hfix : ∀ c ∈ P', π c = c := fun c hc =>
    killVar_eq_self j c fun p hp => (mem_piece.1 hc p hp).1 j (mem_insert_self j Z)
  have hsub : ∀ c ∈ P', c ∈ P := fun c hc => mem_piece.2 fun p hp =>
    ⟨fun i hi => (mem_piece.1 hc p hp).1 i (mem_insert_of_mem hi), rfl⟩
  have hker : ∀ c, π c = 0 → U (g c) = c := fun c hc => by
    have h : c ∈ LinearMap.range U := (ker_killVar j).le hc
    obtain ⟨f, rfl⟩ := h
    rw [hgU]
  have hπd' : ∀ c, π (d c) = d' (π c) := fun c => LinearMap.congr_fun hπd c
  have hUd' : ∀ c, U (d c) = d (U c) := fun c => LinearMap.congr_fun hUd c
  have hdd' : ∀ c, d (d c) = 0 := fun c => LinearMap.congr_fun hdd c
  have hα : ∀ c ∈ cyclesIn d P, π c ∈ cyclesIn d' P' := fun c hc => by
    obtain ⟨h0, hc⟩ := mem_cyclesIn.1 hc
    exact mem_cyclesIn.2 ⟨by rw [← hπd', h0, map_zero],
      (map_killVar_piece j).le (Submodule.mem_map_of_mem hc)⟩
  have hβ : ∀ c ∈ cyclesIn d' P', (g ∘ₗ d) c ∈ cyclesIn d P ∧ U (g (d c)) = d c := fun c hc => by
    obtain ⟨h0, hc⟩ := mem_cyclesIn.1 hc
    have hk : U (g (d c)) = d c := hker _ (by rw [hπd', hfix c hc, h0])
    refine ⟨mem_cyclesIn.2 ⟨mulVar_injective j ?_, hU _ ?_⟩, hk⟩
    · show U (d (g (d c))) = U 0
      rw [hUd', hk, hdd', map_zero]
    · rw [LinearMap.comp_apply, hk]
      exact hd _ (hsub c hc)
  let α : homologyIn d P P →ₗ[K] homologyIn d' P' P' :=
    mapIn d d' P P P' P' π hα fun c _ b hb hbc =>
      ⟨π b, (map_killVar_piece j).le (Submodule.mem_map_of_mem hb), by rw [← hπd', hbc]⟩
  let β : homologyIn d' P' P' →ₗ[K] homologyIn d P P :=
    mapIn d' d P' P' P P (g ∘ₗ d) (fun c hc => (hβ c hc).1) fun c hc b hb hbc => by
      have hc' := (mem_cyclesIn.1 hc).2
      have hk : U (g (d b - c)) = d b - c := hker _ (by
        rw [map_sub, hπd', hfix b hb, hfix c hc', hbc, sub_self])
      refine ⟨-g (d b - c), Submodule.neg_mem _ (hU _ ?_), mulVar_injective j ?_⟩
      · rw [hk]
        exact Submodule.sub_mem _ (hd _ (hsub b hb)) (hsub c hc')
      · show U (d (-g (d b - c))) = U (g (d c))
        rw [hUd', map_neg U, hk, (hβ c hc).2, map_neg, map_sub, hdd', zero_sub, neg_neg]
  have hle : LinearMap.ker β ≤ LinearMap.range α := by
    intro x hx
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker, mapIn_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨b, hb, hbc⟩ := mem_boundariesIn.1 hx
    have hcP := hsub c (mem_cyclesIn.1 hc).2
    refine ⟨Submodule.Quotient.mk ⟨c - U b, mem_cyclesIn.2 ⟨?_,
      Submodule.sub_mem _ hcP (hU' b hb)⟩⟩, ?_⟩
    · rw [map_sub, ← hUd', hbc]
      show d c - U (g (d c)) = 0
      rw [(hβ c hc).2, sub_self]
    · rw [mapIn_mk]
      congr 1
      refine Subtype.ext ?_
      show π (c - U b) = c
      have : π (U b) = 0 := (ker_killVar j).ge (LinearMap.mem_range_self U b)
      rw [map_sub, this, sub_zero, hfix c (mem_cyclesIn.1 hc).2]
  have : Module.Finite K (LinearMap.ker β) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hfin : Module.Finite K (homologyIn d' P' P') :=
    ⟨Submodule.fg_of_fg_map_of_fg_inf_ker β
      (Module.Finite.iff_fg.1 (Module.Finite.of_injective
        ((⊤ : Submodule K (homologyIn d' P' P')).map β).subtype Subtype.coe_injective))
      (by rw [top_inf_eq]; exact Module.Finite.iff_fg.1 inferInstance)⟩
  refine ⟨hfin, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker β
  have h2 := Submodule.finrank_le (LinearMap.range β)
  have h3 := Submodule.finrank_mono hle
  have h4 := α.finrank_range_le
  omega

/-- The polynomial vectors as combinations of monomial generators. -/
theorem exists_linearEquiv_generators :
    ∃ Φ : (σ → MvPolynomial ι K) ≃ₗ[K] ((σ × (ι → ℕ)) →₀ K),
      (∀ (D : Matrix σ σ (MvPolynomial ι K)) v, Φ (Matrix.vecMul v D) = polyOp D (Φ v)) ∧
      ∀ v x m, Φ v (x, m) = coeff (Finsupp.equivFunOnFinite.symm m) (v x) := by
  classical
  let Φ : (σ → MvPolynomial ι K) →ₗ[K] ((σ × (ι → ℕ)) →₀ K) :=
    ∑ y, generatorMap y 0 ∘ₗ LinearMap.proj y
  have hΦ : ∀ v, Φ v = polyOp (Matrix.of fun (_ : Unit) => v) (Finsupp.single ((), 0) 1) :=
    fun v => by simp [Φ, polyOp_single, LinearMap.sum_apply]
  let Ψ : ((σ × (ι → ℕ)) →₀ K) →ₗ[K] (σ → MvPolynomial ι K) :=
    Finsupp.linearCombination K fun p =>
      Pi.single p.1 (monomial (Finsupp.equivFunOnFinite.symm p.2) 1)
  have hΦs : ∀ x (P : MvPolynomial ι K), Φ (Pi.single x P) = generatorMap x 0 P := fun x P => by
    rw [LinearMap.sum_apply, Fintype.sum_eq_single x fun y hy => by simp [hy]]
    simp
  have h1 : Φ ∘ₗ Ψ = LinearMap.id := polyOp_ext fun x m => by
    simp [Ψ, hΦs, generatorMap_monomial]
  have h2 : Ψ ∘ₗ Φ = LinearMap.id := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext fun P => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_single, hΦs, LinearMap.id_apply]
    induction P using MvPolynomial.induction_on' with
    | monomial e c =>
      rw [generatorMap_monomial, Finsupp.linearCombination_single, zero_add,
        Finsupp.equivFunOnFinite_symm_coe, ← Pi.single_smul, smul_monomial, smul_eq_mul, mul_one]
    | add p q hp hq => rw [map_add, map_add, hp, hq, Pi.single_add]
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ h1 h2, fun D v => ?_, fun v x m => ?_⟩
  · show Φ _ = polyOp D (Φ v)
    rw [hΦ, hΦ, ← LinearMap.comp_apply, ← polyOp_mul]
    congr 2
  · show Φ v (x, m) = _
    have hgen : ∀ (y : σ) (P : MvPolynomial ι K), generatorMap y (0 : ι → ℕ) P (x, m) =
        if y = x then coeff (Finsupp.equivFunOnFinite.symm m) P else 0 := fun y P => by
      induction P using MvPolynomial.induction_on' with
      | monomial e c =>
        rw [generatorMap_monomial, zero_add, Finsupp.single_apply, coeff_monomial]
        simp only [Prod.mk.injEq]
        have : (⇑e = m) ↔ e = Finsupp.equivFunOnFinite.symm m :=
          ⟨fun h => by rw [← h, Finsupp.equivFunOnFinite_symm_coe], fun h => by rw [h]; simp⟩
        by_cases hy : y = x <;> simp [hy, this]
      | add p q hp hq => rw [map_add, Finsupp.add_apply, hp, hq, coeff_add]; split_ifs <;> simp
    simp [Φ, LinearMap.sum_apply, hgen]

/-- **Variables at zero**: the dimension is at most `2 ^ a` times that over the ring. -/
theorem finrank_specialised_le (D : Matrix σ σ (MvPolynomial ι K)) (hDD : D * D = 0)
    [Module.Finite K (↥(LinearMap.ker (D.vecMulLinear.restrictScalars K)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars K)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars K)).subtype)] :
    finrank K (homologyIn (D.map constantCoeff).vecMulLinear ⊤ ⊤) ≤ 2 ^ Fintype.card ι *
      finrank K (↥(LinearMap.ker (D.vecMulLinear.restrictScalars K)) ⧸
        (LinearMap.range (D.vecMulLinear.restrictScalars K)).comap
          (LinearMap.ker (D.vecMulLinear.restrictScalars K)).subtype) := by
  classical
  let P : Finset ι → Submodule K ((σ × (ι → ℕ)) →₀ K) := fun Z => piece K (fun _ => (0 : ℤ)) Z 0
  let d : Finset ι → _ := fun Z => polyOp (D.map (killHom Z))
  let H : Finset ι → Type _ := fun Z => homologyIn (d Z) (P Z) (P Z)
  have hd : ∀ Z, ∀ c ∈ P Z, d Z c ∈ P Z := fun Z c hc => by
    have hz : (D.map (killHom Z)).map (killHom Z) = D.map (killHom Z) := by
      ext x y; simp [killHom_killHom]
    rw [mem_piece]
    intro p hp
    refine ⟨fun i hi => ?_, rfl⟩
    by_contra h
    have h0 : killVar K σ i (d Z c) = d Z c := by
      have hc0 : killVar K σ i c = c :=
        killVar_eq_self i c fun q hq => (mem_piece.1 hc q hq).1 i hi
      conv_rhs => rw [← hc0]
      show (killVar K σ i ∘ₗ d Z) c = _
      rw [killVar_comp_polyOp]
      show polyOp ((D.map (killHom Z)).map (killHom {i})) _ = _
      congr 2
      ext x y
      rw [Matrix.map_apply, Matrix.map_apply, killHom_killHom, union_comm, ← insert_eq,
        insert_eq_of_mem hi]
    rw [← h0, killVar_apply, if_neg h] at hp
    exact hp rfl
  have hP : P ∅ = ⊤ := eq_top_iff.2 fun c _ => mem_piece.2 fun _ _ => ⟨by simp, rfl⟩
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_linearEquiv_generators (K := K) (σ := σ) (ι := ι)
  have hd0 : d ∅ = polyOp D := congrArg polyOp (by
    ext x y
    simp [killHom])
  obtain ⟨e0⟩ := nonempty_homologyIn_map Φ.toLinearMap Φ.injective
    (D.vecMulLinear.restrictScalars K) (d ∅)
    (LinearMap.ext fun v => by rw [hd0]; exact (hΦ D v).symm) ⊤ ⊤
  rw [Submodule.map_top, LinearEquiv.range, ← hP] at e0
  have hq : (LinearMap.ker (D.vecMulLinear.restrictScalars K)) =
      cyclesIn (D.vecMulLinear.restrictScalars K) ⊤ := (inf_top_eq _).symm
  let e1 : (↥(LinearMap.ker (D.vecMulLinear.restrictScalars K)) ⧸
      (LinearMap.range (D.vecMulLinear.restrictScalars K)).comap
        (LinearMap.ker (D.vecMulLinear.restrictScalars K)).subtype) ≃ₗ[K]
      homologyIn (D.vecMulLinear.restrictScalars K) ⊤ ⊤ :=
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hq) (by
      ext z
      rw [Submodule.map_equiv_eq_comap_symm, mem_boundariesIn]
      exact ⟨fun ⟨b, hb⟩ => ⟨b, trivial, hb⟩, fun ⟨b, _, hb⟩ => ⟨b, hb⟩⟩)
  have key : ∀ Z, Module.Finite K (H Z) ∧ finrank K (H Z) ≤ 2 ^ Z.card * finrank K (H ∅) := by
    intro Z
    induction Z using Finset.induction_on with
    | empty => exact ⟨Module.Finite.equiv (e1.trans e0), by simp⟩
    | insert j Z hj ih =>
      obtain ⟨hfin, hle⟩ := ih
      have hkill : killVar K σ j ∘ₗ d Z = d (insert j Z) ∘ₗ killVar K σ j := by
        simp only [d]
        rw [killVar_comp_polyOp]
        congr 2
        ext x y
        rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, killHom_killHom, insert_eq,
          union_comm]
      obtain ⟨h1, h2⟩ := finrank_homologyIn_killVar_le (d := d Z) (d' := d (insert j Z)) hj
        (by simp only [d]; rw [← polyOp_mul, ← Matrix.map_mul, hDD,
              Matrix.map_zero _ (map_zero _), polyOp_zero])
        (mulVar_comp_polyOp _ j) hkill (hd Z)
      refine ⟨h1, h2.trans ?_⟩
      rw [card_insert_of_notMem hj, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left 2 hle
  have hkC : ∀ Q : MvPolynomial ι K, killHom univ Q = C (constantCoeff Q) := fun Q => by
    have h : (killHom univ : MvPolynomial ι K →+* MvPolynomial ι K) = C.comp constantCoeff :=
      ringHom_ext (fun r => by simp [killHom]) (fun i => by simp [killHom])
    rw [h]; rfl
  let f : (σ → K) →ₗ[K] ((σ × (ι → ℕ)) →₀ K) :=
    Φ.toLinearMap ∘ₗ (Algebra.linearMap K (MvPolynomial ι K)).compLeft σ
  have hf : ∀ v x m, f v (x, m) = if m = 0 then v x else 0 := fun v x m => by
    show Φ (fun y => C (v y)) (x, m) = _
    rw [hΦc, coeff_C]
    refine if_congr ⟨fun h => funext fun i => ?_, fun h => Finsupp.ext fun i => ?_⟩ rfl rfl
    · simpa using (DFunLike.congr_fun h i).symm
    · simp [h]
  have hfinj : Function.Injective f := fun u v h => funext fun x => by
    simpa [hf] using DFunLike.congr_fun h (x, 0)
  have hcomm : d univ ∘ₗ f = f ∘ₗ (D.map constantCoeff).vecMulLinear := LinearMap.ext fun v => by
    show polyOp (D.map (killHom univ)) (Φ fun y => C (v y)) =
      Φ fun y => C (Matrix.vecMul v (D.map constantCoeff) y)
    rw [← hΦ]
    congr 1
    funext y
    simp [Matrix.vecMul, dotProduct, hkC, map_sum]
  have hrange : (⊤ : Submodule K (σ → K)).map f = P univ := by
    refine le_antisymm ?_ fun c hc => ⟨fun x => c (x, 0), trivial, Finsupp.ext fun ⟨x, m⟩ => ?_⟩
    · rintro _ ⟨v, -, rfl⟩
      refine mem_piece.2 fun ⟨x, m⟩ hp => ⟨fun i _ => ?_, rfl⟩
      rw [hf] at hp
      split_ifs at hp with hm
      · simp [hm]
      · exact absurd rfl hp
    · rw [hf]
      split_ifs with hm
      · rw [hm]
      · by_contra h
        exact hm (funext fun i => (mem_piece.1 hc _ (Ne.symm h)).1 i (mem_univ i))
  obtain ⟨e⟩ := nonempty_homologyIn_map f hfinj _ (d univ) hcomm ⊤ ⊤
  rw [hrange] at e
  refine (e.finrank_eq.trans_le (key univ).2).trans (le_of_eq ?_)
  rw [card_univ, (e1.trans e0).finrank_eq]

omit [Fintype ι] in
/-- **The graded pieces.** -/
theorem sum_finrank_specialisedHomology_le (D : Matrix σ σ (MvPolynomial ι K)) (M A : σ → ℤ)
    (hdeg : ∀ x y, constantCoeff (D x y) ≠ 0 → M y - A y = M x - A x - 1 ∧ A y = A x)
    (B : Finset (ℤ × ℤ)) :
    ∑ p ∈ B, finrank K (SpecialisedHomology D M A p) ≤
      finrank K (homologyIn (D.map constantCoeff).vecMulLinear ⊤ ⊤) := by
  classical
  let deg : σ → ℤ × ℤ := fun x => (M x - A x, A x)
  let d₀ := (D.map constantCoeff).vecMulLinear
  let pr : ℤ × ℤ → (σ → K) →ₗ[K] (σ → K) := fun q =>
    { toFun := fun v x => if deg x = q then v x else 0
      map_add' := fun u v => by funext x; by_cases h : deg x = q <;> simp [h]
      map_smul' := fun c v => by funext x; by_cases h : deg x = q <;> simp [h] }
  have hpr : ∀ q v, d₀ (pr (q.1 + 1, q.2) v) = pr q (d₀ v) := fun q v => by
    funext y
    show ∑ x, (if deg x = (q.1 + 1, q.2) then v x else 0) * _ =
      if deg y = q then ∑ x, v x * _ else 0
    simp only [Matrix.map_apply, ite_mul, zero_mul]
    split_ifs with hy
    · refine sum_congr rfl fun x _ => ?_
      split_ifs with hx
      · rfl
      · by_contra h
        have := hdeg x y (right_ne_zero_of_mul (Ne.symm h))
        simp only [deg, Prod.ext_iff] at hx hy
        omega
    · refine sum_eq_zero fun x _ => ?_
      split_ifs with hx
      · by_contra h
        have := hdeg x y (right_ne_zero_of_mul h)
        simp only [deg, Prod.ext_iff] at hx hy
        omega
      · rfl
  have hmem : ∀ q v, pr q v ∈ CochainComplex.coordinatePiece (k := K) deg q := fun q v x hx => by
    by_contra h
    exact hx (if_neg h)
  let π : (q : {q // q ∈ B}) → homologyIn d₀ ⊤ ⊤ →ₗ[K] SpecialisedHomology D M A q.1 := fun q =>
    mapIn d₀ d₀ ⊤ ⊤ _ _ (pr q.1)
      (fun c hc => mem_cyclesIn.2 ⟨by
        have := hpr (q.1.1 - 1, q.1.2) c
        rw [sub_add_cancel] at this
        rw [this, (mem_cyclesIn.1 hc).1, map_zero], hmem _ _⟩)
      fun c _ b _ hbc => ⟨pr (q.1.1 + 1, q.1.2) b, hmem _ _, by rw [hpr, hbc]⟩
  have hsurj : Function.Surjective (LinearMap.pi π) := fun z => by
    choose c hc using fun q => Submodule.Quotient.mk_surjective _ (z q)
    refine ⟨Submodule.Quotient.mk ⟨∑ q, (c q : σ → K), mem_cyclesIn.2 ⟨?_, trivial⟩⟩,
      funext fun q => ?_⟩
    · rw [map_sum]
      exact sum_eq_zero fun q _ => (mem_cyclesIn.1 (c q).2).1
    · rw [← hc q, LinearMap.pi_apply, mapIn_mk]
      congr 1
      refine Subtype.ext (funext fun x => ?_)
      show (if deg x = q.1 then (∑ r, (c r : σ → K)) x else 0) = (c q : σ → K) x
      have hsupp : ∀ r : {r // r ∈ B}, (c r : σ → K) x ≠ 0 → deg x = r.1 := fun r h =>
        (mem_cyclesIn.1 (c r).2).2 x h
      split_ifs with h
      · rw [Finset.sum_apply, Fintype.sum_eq_single q fun r hr => ?_]
        by_contra h0
        exact hr (Subtype.ext ((hsupp r h0).symm.trans h))
      · by_contra h0
        exact h (hsupp q (Ne.symm h0))
  have := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [finrank_pi_fintype, Finset.sum_coe_sort B
    (fun q => finrank K (SpecialisedHomology D M A q))] at this

end Grid
