/-
The BV Laplacian in Darboux coordinates, and its square.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Laplacian
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation

/-!
# The BV Laplacian in Darboux coordinates

Let `(V, b)` be odd symplectic and let `x i`, `ξ i` be a Darboux basis of `V`: conjugate vectors
pair to `ε i = ±1` and all other pairs of basis vectors pair to zero.  On formal functions the
Laplacian is `∑ ε i ∂/∂xᵢ ∂/∂ξᵢ`, whatever the basis.  It raises degrees by one, keeps the formal
functions and squares to zero.

## Main results

* `FurtherNotions.OddSymplectic.IsDarbouxBasis.exists_gradedBasis`
* `FurtherNotions.OddSymplectic.IsDarbouxBasis.laplacian_eq`
* `FurtherNotions.OddSymplectic.IsDarbouxBasis.laplacian_mul`
* `FurtherNotions.OddSymplectic.laplacian_mem`, `FurtherNotions.OddSymplectic.hasDegree_laplacian`
* `FurtherNotions.OddSymplectic.laplacian_laplacian`
-/

open Module BVBFV

universe u w

noncomputable section

namespace FurtherNotions.OddSymplectic

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- A family of conjugate vectors `x i`, `ξ i` of degrees with sum `-1` is a **Darboux basis** of
`V` with signs `ε i`: the vectors span `V`, the vectors `x i` and `ξ i` pair to `ε i`, and all
other pairs of these vectors pair to zero. -/
structure IsDarbouxBasis (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) {ι : Type*} [DecidableEq ι]
    {deg deg' : ι → ℤ} (x : ∀ i, V (deg i)) (ξ : ∀ i, V (deg' i)) (ε : ι → ℝ) : Prop where
  /-- The degrees of conjugate vectors. -/
  degree : ∀ i, deg i + deg' i = -1
  /-- The signs. -/
  sign : ∀ i, ε i = 1 ∨ ε i = -1
  /-- Conjugate vectors pair to the signs. -/
  pairing : ∀ i j, b (deg i) (deg' j) (x i) (ξ j) = if i = j then ε i else 0
  /-- The vectors `x i` pair to zero among themselves. -/
  pairing_left : ∀ i j, b (deg i) (deg j) (x i) (x j) = 0
  /-- The vectors `ξ i` pair to zero among themselves. -/
  pairing_right : ∀ i j, b (deg' i) (deg' j) (ξ i) (ξ j) = 0
  /-- Together the vectors span `V`. -/
  span : ∀ g, Submodule.span ℝ {v : V g | ∃ i, (⟨g, v⟩ : Σ g, V g) = ⟨deg i, x i⟩ ∨
    (⟨g, v⟩ : Σ g, V g) = ⟨deg' i, ξ i⟩} = ⊤

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {deg deg' : ι → ℤ} {x : ∀ i, V (deg i)}
  {ξ : ∀ i, V (deg' i)} {ε : ι → ℝ}

omit [Fintype ι] in
/-- **A Darboux basis is a graded basis**: its vectors are those of some graded basis. -/
theorem IsDarbouxBasis.exists_gradedBasis (h : IsDarbouxBasis b x ξ ε) (hb : IsOddSymplectic b) :
    ∃ e : GradedBasis V, ∀ g v, v ∈ Set.range (e g) ↔ ∃ i,
      (⟨g, v⟩ : Σ g, V g) = ⟨deg i, x i⟩ ∨ (⟨g, v⟩ : Σ g, V g) = ⟨deg' i, ξ i⟩ := by
  suffices H : ∀ g, ∃ e : Basis (Fin (finrank ℝ (V g))) ℝ (V g), ∀ v, v ∈ Set.range e ↔ ∃ i,
      (⟨g, v⟩ : Σ g, V g) = ⟨deg i, x i⟩ ∨ (⟨g, v⟩ : Σ g, V g) = ⟨deg' i, ξ i⟩ by
    choose e he using H
    exact ⟨e, he⟩
  intro g
  have := hb.1 g
  set S : Set (V g) := {v | ∃ i, (⟨g, v⟩ : Σ g, V g) = ⟨deg i, x i⟩ ∨
    (⟨g, v⟩ : Σ g, V g) = ⟨deg' i, ξ i⟩}
  set P : (Σ g, V g) → (Σ g, V g) → ℝ := fun p q => b p.1 q.1 p.2 q.2
  have hP : ∀ i j, P ⟨deg i, x i⟩ ⟨deg' j, ξ j⟩ = if i = j then ε i else 0 := h.pairing
  have hP' : ∀ i j, P ⟨deg' i, ξ i⟩ ⟨deg j, x j⟩ = if j = i then ε j else 0 := fun i j =>
    (hb.2.2.2.1 _ _ _ _).trans (h.pairing j i)
  have hε : ∀ i, ε i ≠ 0 := fun i => by rcases h.sign i with hi | hi <;> simp [hi]
  have hdual : ∀ v ∈ S, ∃ φ : V g →ₗ[ℝ] ℝ, φ v ≠ 0 ∧ ∀ w ∈ S, w ≠ v → φ w = 0 := by
    rintro v ⟨i, hi | hi⟩
    · refine ⟨(b g (deg' i)).flip (ξ i), ?_, ?_⟩
      · show P ⟨g, v⟩ ⟨deg' i, ξ i⟩ ≠ 0
        rw [hi, hP, if_pos rfl]
        exact hε i
      · rintro w ⟨j, hj | hj⟩ hw <;> show P ⟨g, w⟩ ⟨deg' i, ξ i⟩ = 0 <;> rw [hj]
        · rw [hP, if_neg]
          rintro rfl
          exact hw (sigma_mk_injective (hj.trans hi.symm))
        · exact h.pairing_right j i
    · refine ⟨(b g (deg i)).flip (x i), ?_, ?_⟩
      · show P ⟨g, v⟩ ⟨deg i, x i⟩ ≠ 0
        rw [hi, hP', if_pos rfl]
        exact hε i
      · rintro w ⟨j, hj | hj⟩ hw <;> show P ⟨g, w⟩ ⟨deg i, x i⟩ = 0 <;> rw [hj]
        · exact h.pairing_left j i
        · rw [hP', if_neg]
          rintro rfl
          exact hw (sigma_mk_injective (hj.trans hi.symm))
  have hli : LinearIndependent ℝ ((↑) : S → V g) := by
    refine linearIndependent_iff'.2 fun s c hc v hv => ?_
    obtain ⟨φ, hφ, hφ'⟩ := hdual v v.2
    have := congrArg φ hc
    rw [map_sum, map_zero, Finset.sum_eq_single v (fun w _ hw => by
      rw [map_smul, hφ' w w.2 (Subtype.coe_ne_coe.2 hw), smul_zero]) (fun h => (h hv).elim),
      map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hφ
  set c : Basis S ℝ (V g) := Basis.mk hli (by rw [Subtype.range_coe]; exact (h.span g).ge)
  have : Finite S := hli.finite
  refine ⟨c.reindex (Finite.equivFinOfCardEq (finrank_eq_nat_card_basis c).symm), fun v => ?_⟩
  rw [Basis.range_reindex, Basis.coe_mk, Subtype.range_coe]
  rfl

/-- The derivative along a vector, in a Darboux basis. -/
theorem IsDarbouxBasis.insertion_eq (h : IsDarbouxBasis b x ξ ε) (hb : IsOddSymplectic b)
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) (g : ℤ) (v : V g) :
    insertion (leftPoint B v) G =
      ∑ i, algebraMap ℝ R (ε i * b g (deg' i) v (ξ i)) • insertion (leftPoint B (x i)) G +
        ∑ i, algebraMap ℝ R (ε i * b g (deg i) v (x i)) • insertion (leftPoint B (ξ i)) G := by
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases h.sign i with hi | hi <;> simp [hi]
  have hlin := isLinearMap_insertion hG g
  have hv : v ∈ Submodule.span ℝ {v : V g | ∃ i, (⟨g, v⟩ : Σ g, V g) = ⟨deg i, x i⟩ ∨
    (⟨g, v⟩ : Σ g, V g) = ⟨deg' i, ξ i⟩} := h.span g ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j, hj | hj⟩ := hv
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hj
      obtain rfl := eq_of_heq hj
      simp [h.pairing, h.pairing_left, hsq]
    · obtain ⟨rfl, hj⟩ := Sigma.mk.inj_iff.1 hj
      obtain rfl := eq_of_heq hj
      simp [hb.2.2.2.1 (deg' j) (deg _), h.pairing, h.pairing_right, hsq]
  | zero => simpa using hlin.map_zero
  | add v w _ _ hv hw =>
    rw [show insertion (leftPoint B (v + w)) G = _ from hlin.map_add v w]
    simp only [hv, hw, map_add, LinearMap.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
    abel
  | smul a v _ hv =>
    rw [show insertion (leftPoint B (a • v)) G = _ from hlin.map_smul a v]
    simp only [hv, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;>
      rw [algebraMap_smul, algebraMap_smul, smul_smul, mul_left_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- Derivatives along conjugate vectors commute. -/
theorem insertion_conjugate_comm {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) {g h : ℤ} (hgh : g + h = -1)
    (v : V g) (w : V h) :
    insertion (leftPoint B w) (insertion (leftPoint B v) f) =
      insertion (leftPoint B v) (insertion (leftPoint B w) f) := by
  rw [insertion_insertion_comm hf, show koszulSign R
    (((GradedSpace.ofDegrees V).prod B).degree (leftPoint B v).1)
    (((GradedSpace.ofDegrees V).prod B).degree (leftPoint B w).1) = 1 from
      koszulSign_of_even_mul ?_, one_smul]
  show Even (g * h)
  rw [show g * h = -(g * (g + 1)) by rw [show h = -1 - g by omega]; ring]
  exact (Int.even_mul_succ_self g).neg

/-- The derivatives along the vectors dual to a basis of `V g`, weighted by the pairings with a
vector `y`, add up to the derivative along `y`. -/
theorem sum_pairing_insertion_dualVector (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) {g h : ℤ} {κ : Type*}
    [Fintype κ] (c : Basis κ ℝ (V g)) (y : V h) :
    ∑ i, algebraMap ℝ R (b g h (c i) y) • insertion (leftPoint B (dualVector b g (c.coord i))) f =
      if g + h = -1 then insertion (leftPoint B y) f else 0 := by
  split_ifs with hgh
  · rw [← insertion_leftPoint_sum (isLinearMap_insertion hf (-1 - g)),
      ← hb.leftPoint_dualVector_pairing B hgh y, ← hb.sum_coord_smul_dualVector c (b h g y)]
    simp only [hb.2.2.2.1 g h]
  · simp [hb.2.2.1 g h hgh]

/-- **The BV Laplacian in Darboux coordinates** is `∑ ε i ∂/∂xᵢ ∂/∂ξᵢ`. -/
theorem IsDarbouxBasis.laplacian_eq (h : IsDarbouxBasis b x ξ ε) (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    laplacian b f = ∑ i, algebraMap ℝ R (ε i) •
      insertion (leftPoint B (x i)) (insertion (leftPoint B (ξ i)) f) := by
  set s : Finset ℤ := hb.2.1.toFinset ∪ Finset.univ.image deg ∪
    Finset.univ.image deg'
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  have hs : hb.2.1.toFinset ⊆ s := fun g hg => by simp only [s, Finset.mem_union]; tauto
  have hd : ∀ i, deg i ∈ s := fun i => by simp [s]
  have hd' : ∀ i, deg' i ∈ s := fun i => by simp [s]
  rw [laplacian_eq_sum hb hs]
  have hins : ∀ {κ : Type _} [Fintype κ] (z : ((GradedSpace.ofDegrees V).prod B).Point)
      (a : κ → R) (F : κ → List ((GradedSpace.ofDegrees V).prod B).Point → R),
      ∑ i, a i • insertion z (F i) = insertion z (∑ i, a i • F i) := fun z a F => by
    funext l
    simp [insertion]
  have key : ∀ g, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
      insertion (leftPoint B (Basis.ofVectorSpace ℝ (V g) i))
        (insertion (leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) f) =
      ∑ j, ((if g = deg j then algebraMap ℝ R (ε j) •
          insertion (leftPoint B (x j)) (insertion (leftPoint B (ξ j)) f) else 0) +
        if g = deg' j then algebraMap ℝ R (ε j) •
          insertion (leftPoint B (x j)) (insertion (leftPoint B (ξ j)) f) else 0) := by
    intro g
    rw [finsum_eq_sum_of_fintype]
    simp only [h.insertion_eq hb (insertion_mem hf _) g, map_mul, mul_smul]
    rw [Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_comm (f := fun i j => _ • _ • insertion (leftPoint B (ξ j)) _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, ← Finset.smul_sum, hins, hins,
      sum_pairing_insertion_dualVector hb hf, sum_pairing_insertion_dualVector hb hf]
    have hj := h.degree j
    have h0 : ∀ z : ((GradedSpace.ofDegrees V).prod B).Point,
        insertion z (0 : List ((GradedSpace.ofDegrees V).prod B).Point → R) = 0 := fun _ => rfl
    congr 1
    · by_cases hg : g = deg j
      · rw [if_pos hg, if_pos (by omega)]
      · rw [if_neg hg, if_neg (by omega), h0, smul_zero]
    · by_cases hg : g = deg' j
      · rw [if_pos hg, if_pos (by omega), insertion_conjugate_comm hf hj]
      · rw [if_neg hg, if_neg (by omega), h0, smul_zero]
  simp only [key]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' s, Finset.sum_ite_eq' s, if_pos (hd j),
    if_pos (hd' j), ← two_smul R, smul_smul]
  rw [show algebraMap ℝ R 2⁻¹ * 2 = 1 by
    rw [show (2 : R) = algebraMap ℝ R 2 from (map_ofNat _ 2).symm, ← map_mul]
    norm_num, one_smul]

/-- **The Laplacian of a product**: the failure of the Leibniz rule is the antibracket
`∑ ± ε i (∂f/∂ξᵢ ∂g/∂xᵢ ± ∂f/∂xᵢ ∂g/∂ξᵢ)`, a derivation in each factor. -/
theorem IsDarbouxBasis.laplacian_mul (h : IsDarbouxBasis b x ξ ε) (hb : IsOddSymplectic b)
    {f g : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R)
    (hg : g ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) {m : ℤ} (hm : HasDegree m f) :
    laplacian b (mul f g) = mul (laplacian b f) g + koszulSign R 1 m • mul f (laplacian b g) +
      ∑ i, algebraMap ℝ R (ε i) • (koszulSign R (deg i) m •
          mul (insertion (leftPoint B (ξ i)) f) (insertion (leftPoint B (x i)) g) +
        koszulSign R (deg' i) m •
          mul (insertion (leftPoint B (x i)) f) (insertion (leftPoint B (ξ i)) g)) := by
  let mulRightHom : (List ((GradedSpace.ofDegrees V).prod B).Point → R) →ₗ[R]
      (List ((GradedSpace.ofDegrees V).prod B).Point → R) :=
    { toFun := fun f => mul f g
      map_add' := fun f f' => add_mul' f f' g
      map_smul' := fun c f => smul_mul' c f g }
  have hL : mul (laplacian b f) g = ∑ i, algebraMap ℝ R (ε i) •
      mul (insertion (leftPoint B (x i)) (insertion (leftPoint B (ξ i)) f)) g := by
    show mulRightHom _ = _
    rw [h.laplacian_eq hb hf, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul mulRightHom _ _
  have hR : mul f (laplacian b g) = ∑ i, algebraMap ℝ R (ε i) •
      mul f (insertion (leftPoint B (x i)) (insertion (leftPoint B (ξ i)) g)) := by
    show mulLeftHom f _ = _
    rw [h.laplacian_eq hb hg, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (mulLeftHom f) _ _
  rw [hL, hR, h.laplacian_eq hb (mul_mem hf hg), Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht := twist_of_hasDegree hm
  have hi := h.degree i
  rw [insertion_insertion_mul, twist_twist, ht, ht, twist_insertion_of_twist ht,
    show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B (ξ i)).1 = deg' i from rfl,
    show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B (x i)).1 = deg i from rfl, hi,
    koszulSign_neg_one, koszulSign_add_right, koszulSign_of_even_mul (a := deg i) (c := deg' i) ?_,
    one_mul, show insertion (leftPoint B (x i)) (koszulSign R (deg' i) m • f) =
      koszulSign R (deg' i) m • insertion (leftPoint B (x i)) f from rfl]
  · simp only [BVBFV.smul_mul', smul_add, smul_comm (koszulSign R 1 m)]
    abel
  · rw [show deg' i = -1 - deg i by omega,
      show deg i * (-1 - deg i) = -(deg i * (deg i + 1)) by ring]
    exact (Int.even_mul_succ_self _).neg

/-- The Laplacian of a formal function is a formal function. -/
theorem laplacian_mem (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    laplacian b f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  rw [laplacian_eq_sum hb subset_rfl]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
  rw [finsum_eq_sum_of_fintype]
  exact Submodule.sum_mem _ fun i _ => insertion_mem (insertion_mem hf _) _

/-- The Laplacian raises degrees by one. -/
theorem hasDegree_laplacian {f : List ((GradedSpace.ofDegrees V).prod B).Point → R} {m : ℤ}
    (hf : HasDegree m f) : HasDegree (m + 1) (laplacian b f) := by
  intro l hl
  simp only [laplacian]
  rw [finsum_eq_zero_of_forall_eq_zero fun g => finsum_eq_zero_of_forall_eq_zero fun i => hf _ ?_,
    smul_zero]
  rw [listDegree_cons, listDegree_cons]
  show -1 - g + (g + _) ≠ m
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- Two pairs of entries of odd total degree anticommute. -/
theorem apply_pairs_comm {W : GradedSpace.{u}} {f : List W.Point → R}
    (hf : f ∈ formalFunctionals W R) {p q r t : W.Point} (hpq : W.degree p.1 + W.degree q.1 = -1)
    (hrt : W.degree r.1 + W.degree t.1 = -1) (l : List W.Point) :
    f (p :: q :: r :: t :: l) = -f (r :: t :: p :: q :: l) := by
  have h1 := hf.2.2 [p] (t :: l) q r
  have h2 := hf.2.2 [] (q :: t :: l) p r
  have h3 := hf.2.2 [r, p] l q t
  have h4 := hf.2.2 [r] (q :: l) p t
  simp only [List.cons_append, List.nil_append] at h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  have hs : koszulSign R (W.degree p.1 + W.degree q.1) (W.degree r.1 + W.degree t.1) = -1 := by
    rw [hpq, hrt]; simp [koszulSign]
  rw [koszulSign_add_left, koszulSign_add_right, koszulSign_add_right] at hs
  linear_combination f (r :: t :: p :: q :: l) * hs

/-- **The Laplacian squares to zero** on formal functions. -/
theorem laplacian_laplacian (hb : IsOddSymplectic b)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    laplacian b (laplacian b f) = 0 := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  funext l
  rw [laplacian_apply hb subset_rfl]
  simp only [laplacian_apply hb subset_rfl f, finsum_eq_sum_of_fintype]
  simp only [← Finset.smul_sum]
  rw [smul_smul]
  set s := hb.2.1.toFinset
  set P : ∀ g : ℤ, Basis.ofVectorSpaceIndex ℝ (V g) → ((GradedSpace.ofDegrees V).prod B).Point :=
    fun g i => leftPoint B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))
  set Q : ∀ g : ℤ, Basis.ofVectorSpaceIndex ℝ (V g) → ((GradedSpace.ofDegrees V).prod B).Point :=
    fun g i => leftPoint B (Basis.ofVectorSpace ℝ (V g) i)
  have hPQ : ∀ g i, ((GradedSpace.ofDegrees V).prod B).degree (P g i).1 +
      ((GradedSpace.ofDegrees V).prod B).degree (Q g i).1 = -1 := fun g i => by
    show -1 - g + g = -1
    ring
  set S : Finset (Σ g, Basis.ofVectorSpaceIndex ℝ (V g)) := s.sigma fun _ => Finset.univ
  have hsigma : ∀ F : (Σ g, Basis.ofVectorSpaceIndex ℝ (V g)) → R,
      ∑ g ∈ s, ∑ i, F ⟨g, i⟩ = ∑ a ∈ S, F a := fun F =>
    (Finset.sum_sigma s (fun _ => Finset.univ) F).symm
  set T := ∑ g ∈ s, ∑ i, ∑ h ∈ s, ∑ j, f (P h j :: Q h j :: P g i :: Q g i :: l)
  have hT' : T = ∑ a ∈ S, ∑ c ∈ S,
      f (P c.1 c.2 :: Q c.1 c.2 :: P a.1 a.2 :: Q a.1 a.2 :: l) := by
    rw [← hsigma fun a => ∑ c ∈ S, f (P c.1 c.2 :: Q c.1 c.2 :: P a.1 a.2 :: Q a.1 a.2 :: l)]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ =>
      hsigma fun c => f (P c.1 c.2 :: Q c.1 c.2 :: P g i :: Q g i :: l)
  have hT : T = -T := by
    rw [hT']
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      apply_pairs_comm hf (hPQ a.1 a.2) (hPQ c.1 c.2) l
  have h2 : (2 : ℝ) • T = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 hT
  have h0 : T = 0 := by simpa using congrArg (fun z => (2⁻¹ : ℝ) • z) h2
  show _ • T = 0
  rw [h0, smul_zero]

end FurtherNotions.OddSymplectic
