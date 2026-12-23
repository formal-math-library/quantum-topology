/-
The lowest degree of the 2-morphisms from `F_i ^ p E_i ^ p` to an identity 1-morphism in the
2-category of Khovanov and Lauda.
-/
import Canon.Lemmas.Bicategory.GradedLowest
import Canon.Lemmas.KacMoody.Gamma.Finiteness
import Canon.Lemmas.KLR.NilHeckeBottom

/-!
# The lowest 2-morphisms from `F_i ^ p E_i ^ p` to an identity 1-morphism

In the 2-category `U` of Khovanov and Lauda over any commutative ring, the 2-morphisms from
the word `F_i ^ p E_i ^ p` at the weight `a` to the empty word vanish in the degrees below
`d_i p (1 + ⟨h_i, a⟩)`, and those of this degree are the multiples of one of them: the
crossings of the longest permutation of the strands of `E_i ^ p`, followed by the nested caps.

* `KacMoody.exists_halfDegree_replicate`: the arrows of Rouquier's category `B` from `i ^ p` to
  itself vanish in the degrees below `-(p (p - 1) / 2) (i · i)` and are the multiples of one
  arrow in this degree.
* `KacMoody.Spanning.exists_bottom_replicate_of_star`: the statement for a 2-category presented
  with the generators of `U`, from the spanning of the 2-morphisms from `F_b E_x` to the empty
  word by the normal forms (`KacMoody.Spanning.Star`). In a normal form, the dots and crossings
  on `E_i ^ p` have degree at least `-(p (p - 1) / 2) (i · i)`, the nested caps have degree
  `d_i (p (1 + ⟨h_i, a⟩) + p (p - 1))`, and the bubbles are scalars up to endomorphisms of
  positive degree of the empty word.
* `KacMoody.U.isLowest_replicate_F_E`: the statement in `U` with its grading, in the form
  `CategoryTheory.Bicategory.Grading.IsLowest`.
-/

universe u v w u₁ u₂ u₃ u₄

open CategoryTheory PresentedBicategory

namespace PresentedBicategory.Hom₂

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {gdeg : G → ℤ} {R : X → List L → List L → Set (PreCell k L G)} {a : X} {x y : List L}
  (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
    ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n)

/-- The homogeneous component of degree `n` of a 2-morphism has degree `n`. -/
theorem proj_mem_degree (f : Hom₂ k act reg dom cod R a x y) (n : ℤ) :
    proj gdeg hR a x y n f ∈ degree gdeg R a x y n := by
  have hf : f ∈ ⨆ n, degree gdeg R a x y n := by
    rw [iSup_degree]
    exact Submodule.mem_top
  induction hf using Submodule.iSup_induction' with
  | mem m f hf =>
    rw [proj_of_mem_degree hR hf]
    split_ifs with h
    · exact h ▸ hf
    · exact zero_mem _
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add f g _ _ ih ih' =>
    rw [map_add]
    exact add_mem ih ih'

/-- If the 2-morphisms from `x` to the empty word vanish in the degrees below `N`, the
component of degree `N` of a sum of composites with endomorphisms of positive degree of the
empty word is zero. -/
theorem proj_eq_zero_of_mem_posIdeal {N : ℤ}
    (hvan : ∀ n < N, ∀ ξ : Hom₂ k act reg dom cod R a x [], ξ ∈ degree gdeg R a x [] n → ξ = 0)
    {f : Hom₂ k act reg dom cod R a x []} (hf : f ∈ posIdeal gdeg R a x) :
    proj gdeg hR a x [] N f = 0 := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨m, π, η, hm, hπ, rfl⟩ := hf
    rw [proj_comp hR η hπ, hvan (N - m) (by omega) _ (proj_mem_degree hR η _), zero_comp]
  | zero => exact map_zero _
  | add f f' _ _ ih ih' => rw [map_add, ih, ih', add_zero]
  | neg f _ ih => rw [map_neg, ih, neg_zero]

end PresentedBicategory.Hom₂

namespace KacMoody

section Half

open KLRAlgebra

variable {I : Type u} {k : Type w} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
  (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]

/-- The arrows of Rouquier's category `B` from the word `s ^ p` to itself, for a colour `s`
with `s · s > 0`, vanish in the degrees below `-(p (p - 1) / 2) (s · s)`, and those of this
degree are the multiples of one of them. -/
theorem exists_halfDegree_replicate (hc : ∀ s t, c s t = c t s) (s : I) (hpos : 0 < c s s)
    (p : ℕ) :
    ∃ t₀ ∈ halfDegree Q c (List.replicate p s) (List.replicate p s) (-(p.choose 2 * c s s)),
      (∀ n < -((p.choose 2 : ℤ) * c s s),
        halfDegree Q c (List.replicate p s) (List.replicate p s) n = ⊥) ∧
      ∀ t ∈ halfDegree Q c (List.replicate p s) (List.replicate p s) (-(p.choose 2 * c s s)),
        ∃ r : k, t = r • t₀ := by
  have hcard : Multiset.card ((List.replicate p s : List I) : Multiset I) = p := by simp
  have hν : ∀ j ∈ ((List.replicate p s : List I) : Multiset I), j = s := fun j hj =>
    List.eq_of_mem_replicate (Multiset.mem_coe.1 hj)
  obtain ⟨w₀, hw₀g, hvan, hspan⟩ :=
    exists_grading_le_span_singleton_of_forall_eq Q c hν hpos
  rw [hcard] at hw₀g hvan hspan
  have hidem : wordIdem Q ((List.replicate p s : List I) : Multiset I) (List.replicate p s) =
      1 := by
    rw [wordIdem_of_eq rfl]
    exact idem_eq_one_of_forall_eq Q (fun a ha b hb => (hν a ha).trans (hν b hb).symm) _
  obtain ⟨t₀, ht₀⟩ := exists_homKLR_eq (Q := Q)
    (ν := ((List.replicate p s : List I) : Multiset I)) (y := List.replicate p s)
    (z := List.replicate p s) rfl rfl w₀
  rw [hidem, one_mul, mul_one] at ht₀
  have hinj := homKLR_injective (Q := Q) (ν := ((List.replicate p s : List I) : Multiset I))
    (y := List.replicate p s) (z := List.replicate p s) rfl rfl
  refine ⟨t₀, mem_halfDegree_of_homKLR_mem_grading c hc rfl rfl (ht₀ ▸ hw₀g),
    fun n hn => ?_, fun t ht => ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun η hη => hinj ?_
    have h1 := homKLR_mem_grading (ν := ((List.replicate p s : List I) : Multiset I)) c hη
    rw [hvan n hn, Submodule.mem_bot] at h1
    rw [h1, map_zero]
  · have h1 := hspan
      (homKLR_mem_grading (ν := ((List.replicate p s : List I) : Multiset I)) c ht)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨r, hinj (by rw [map_smul, ht₀, hr])⟩

end Half

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {Q : I → I → MvPolynomial (Fin 2) k}

/-- The weight reached from `a` by the word `E_i ^ p`. -/
theorem wordAct_Eword_replicate (a : X) (i : I) (p : ℕ) :
    wordAct (act α) (Eword (List.replicate p i)) a = a + p • α i := by
  induction p with
  | zero => simp [wordAct_nil]
  | succ p ih =>
    rw [List.replicate_succ, Eword_cons, wordAct_cons, ih, act, add_assoc, succ_nsmul]
    simp

section Caps

variable (C : QuantumGroup.CartanDatum I) {h : I → X →+ ℤ}

/-- The nested caps from `F_i ^ p E_i ^ p` at the weight `a` to the empty word act by a
homogeneous 2-morphism of degree `d_i (p (1 + ⟨h_i, a⟩) + p (p - 1))`. -/
theorem exists_actsOn_capsOp_replicate (hα : ∀ i j, h i (α j) = C.cartan i j) (a : X) (i : I)
    (p : ℕ) :
    ∃ κ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [],
      κ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
          ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) []
          ((C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2)) ∧
        ActsOn (capsOp a (List.replicate p i))
          ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [] κ := by
  induction p with
  | zero =>
    refine ⟨Hom₂.one R a [], ?_, actsOn_one []⟩
    have h0 : (C.d i : ℤ) * (((0 : ℕ) : ℤ) * (1 + h i a) + 2 * ((0 : ℕ).choose 2 : ℕ)) = 0 := by
      simp
    rw [h0]
    exact Hom₂.one_mem_degree a []
  | succ p ih =>
    obtain ⟨κ, hκ, hact⟩ := ih
    have hm : whisk k (Fword (List.replicate p i)).reverse (Eword (List.replicate p i))
        (gen k α (wordAct (act α) (Eword (List.replicate p i)) a) [] (Gen.lcounit i) []) ∈
        cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a
          ((Fword (i :: List.replicate p i)).reverse ++ Eword (i :: List.replicate p i))
          ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) :=
      Hom₂.whisk_mem_cells_of_eq (Fword (List.replicate p i)).reverse
        (Eword (List.replicate p i)) rfl (by simp) (by simp)
        (gen_lcounit_mem_cells _ [] i [])
    have hdeg := whisk_mem_homogeneousPart (Fword (List.replicate p i)).reverse
      (Eword (List.replicate p i))
      (gen_lcounit_mem_homogeneousPart (k := k) (α := α) (C := C) (h := h)
        (wordAct (act α) (Eword (List.replicate p i)) a) [] i [])
    have hch : (p + 1).choose 2 = p + p.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    have e : (C.d i : ℤ) * (1 + h i (wordAct (act α) []
          (wordAct (act α) (Eword (List.replicate p i)) a))) +
        (C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2) =
        (C.d i : ℤ) * (((p + 1 : ℕ) : ℤ) * (1 + h i a) + 2 * ((p + 1).choose 2 : ℕ)) := by
      rw [wordAct_nil, wordAct_Eword_replicate, map_add, map_nsmul, hα, C.cartan_diag, hch]
      push_cast
      ring
    refine ⟨Hom₂.comp (Hom₂.mk R _ hm) κ,
      e ▸ Hom₂.comp_mem_degree (Hom₂.mk_mem_degree hm hdeg) hκ, ?_⟩
    change ActsOn (capsOp a (i :: List.replicate p i)) _ _ _
    rw [capsOp_cons]
    refine ActsOn.mul (actsOn_of_rep hm ?_ fun g =>
      P_Zlcounit a (Fword (List.replicate p i)) [] i (Eword (List.replicate p i)) _ (by simp) g)
      hact
    rw [rep_whisk_gen k α a _ (Fword (List.replicate p i)).reverse (Eword (List.replicate p i))
      [] [] (Gen.lcounit i) rfl, List.reverse_reverse]
    rfl

end Caps

section Bottom

variable {h : I → X →+ ℤ} {c : X → I → kˣ} [HasLeftRel α h Q c R]
  (C : QuantumGroup.CartanDatum I) (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)

include c hQ0 hQs hR in
/-- **The lowest 2-morphisms from `F_i ^ p E_i ^ p` to the empty word.** If the 2-morphisms
from the words `F_b E_x` over the weight `a` to the empty word are spanned by the normal forms,
then those from `F_i ^ p E_i ^ p` vanish in the degrees below `d_i p (1 + ⟨h_i, a⟩)`, and those
of this degree are the multiples of one of them. -/
theorem exists_bottom_replicate_of_star (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hRh : ∀ a x y ρ, ρ ∈ R a x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n)
    (hQ : KLRAlgebra.IsHomogeneous C.pairing Q) {a : X} (hstar : Star k α R a) (i : I)
    (p : ℕ) :
    ∃ ξ₀ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [],
      ξ₀ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) []
        ((C.d i : ℤ) * (p * (1 + h i a))) ∧
      (∀ n < (C.d i : ℤ) * (p * (1 + h i a)),
        ∀ ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
          ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [],
        ξ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
          ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [] n → ξ = 0) ∧
      ∀ ξ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) []
        ((C.d i : ℤ) * (p * (1 + h i a))), ∃ r : k, ξ = r • ξ₀ := by
  classical
  have : Fact (KLRAlgebra.IsHomogeneous C.pairing Q) := ⟨hQ⟩
  have hpos : 0 < C.pairing i i := by
    have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    positivity
  obtain ⟨t₀, ht₀, hvanB, hcycB⟩ :=
    exists_halfDegree_replicate (Q := Q) C.pairing C.symm i hpos p
  obtain ⟨κ, hκd, hκ⟩ := exists_actsOn_capsOp_replicate (k := k) (R := R) C hα a i p
  have hN : -((p.choose 2 : ℤ) * C.pairing i i) +
      (C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2) = (C.d i : ℤ) * (p * (1 + h i a)) := by
    rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    ring
  rw [← hN]
  -- the composite of the lift of an arrow of `B` with the caps, as a linear map
  let Ψ : HalfHom Q (List.replicate p i) (List.replicate p i) →ₗ[k]
      Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [] :=
    { toFun := fun t => Hom₂.comp (posLift hQ0 hQs hR a (Fword (List.replicate p i))
        (List.replicate p i) (List.replicate p i) t) κ
      map_add' := fun t t' => by rw [map_add, Hom₂.add_comp]
      map_smul' := fun r t => by
        rw [map_smul, Hom₂.smul_comp]
        rfl }
  have hΨ : ∀ t, Ψ t = Hom₂.comp (posLift hQ0 hQs hR a (Fword (List.replicate p i))
      (List.replicate p i) (List.replicate p i) t) κ := fun _ => rfl
  have hΨdeg : ∀ t ∈ halfDegree Q C.pairing (List.replicate p i) (List.replicate p i)
      (-((p.choose 2 : ℤ) * C.pairing i i)),
      Ψ t ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) []
        (-((p.choose 2 : ℤ) * C.pairing i i) +
          (C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2)) := fun t ht =>
    Hom₂.comp_mem_degree (posLift_mem_degree hQ0 hQs hR C h a _ ht) hκd
  have hvan : ∀ n < -((p.choose 2 : ℤ) * C.pairing i i) +
      (C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2),
      ∀ ξ : Hom₂ k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [],
      ξ ∈ Hom₂.degree (Gen.deg C h (leftDeg C h)) R a
        ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) [] n → ξ = 0 := by
    intro n hn ξ hξ
    obtain ⟨N, t, β, hβ, rfl⟩ := exists_eq_sum_comp_of_star C hQ0 hQs hR hstar
      (List.replicate p i) (List.replicate p i) hκ ξ
    refine Hom₂.eq_zero_of_mem_degree_of_mem_degreeGE hRh hξ ?_ hn
    exact Submodule.sum_mem _ fun j _ => (hβ j).degreeGE _ _ _
      (Hom₂.comp_mem_degreeGE (posLift_mem_degreeGE hQ0 hQs hR C h a _ hvanB (t j)) hκd)
  refine ⟨Ψ t₀, hΨdeg t₀ ht₀, hvan, fun ξ hξ => ?_⟩
  obtain ⟨N, t, β, hβ, hξeq⟩ := exists_eq_sum_comp_of_star C hQ0 hQs hR hstar
    (List.replicate p i) (List.replicate p i) hκ ξ
  choose r hr using fun j => (hβ j).scalar
  -- up to composites with endomorphisms of positive degree, `ξ` is `Ψ` of an arrow of `B`
  have h1 : ξ - Ψ (∑ j, r j • t j) ∈ Hom₂.posIdeal (Gen.deg C h (leftDeg C h)) R a
      ((Fword (List.replicate p i)).reverse ++ Eword (List.replicate p i)) := by
    rw [hξeq, map_sum, ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    exact hr j _ (Ψ (t j))
  -- its component of the lowest degree vanishes
  have h2 := Hom₂.proj_eq_zero_of_mem_posIdeal hRh hvan h1
  rw [map_sub, Hom₂.proj_of_mem_degree hRh hξ, if_pos rfl, hΨ, Hom₂.proj_comp hRh _ hκd,
    sub_eq_zero] at h2
  obtain ⟨t', ht', ht'eq⟩ := proj_posLift_mem hQ0 hQs hR C h hRh a
    (Fword (List.replicate p i)) (∑ j, r j • t j)
    (-((p.choose 2 : ℤ) * C.pairing i i) +
      (C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2) -
      (C.d i : ℤ) * (p * (1 + h i a) + 2 * p.choose 2))
  rw [add_sub_cancel_right] at ht'
  obtain ⟨s, hs⟩ := hcycB t' ht'
  refine ⟨s, ?_⟩
  rw [h2, ← ht'eq, hs, map_smul, Hom₂.smul_comp]
  rfl

end Bottom

end Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} {α : I → X}
  {h : I → X →+ ℤ}

/-- **The lowest 2-morphisms from `F_i ^ p E_i ^ p` to an identity 1-morphism of `U`.** In the
2-category `U` of Khovanov and Lauda over a commutative ring, for a homogeneous symmetric
matrix `Q` in which the coefficient of `u ^ (-a_ij)` of `Q_ij` is a unit, let `w` be the
1-morphism `F_i ^ p E_i ^ p` from a weight `lam` to itself. The 2-morphisms from `w` to the
identity 1-morphism have the lowest degree `d_i p (1 + ⟨h_i, lam⟩)`: they vanish below it, and
those of this degree are the multiples of one of them. -/
theorem U.isLowest_replicate_F_E [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k}
    (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
    (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    (i : I) (p : ℕ) (lam : U k α h Q c) (w : lam ⟶ lam)
    (hw : w.1 = List.replicate p (-1, i) ++ List.replicate p (1, i)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Bicategory.Grading.IsLowest k w (𝟙 lam) ((C.d i : ℤ) * (p * (1 + h i lam.as))) := by
  have : HasLeftRel α h Q c (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) :=
    ⟨fun _ _ _ => Set.subset_union_right⟩
  have key := Spanning.exists_bottom_replicate_of_star
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) C hQ0
    (fun s t => hQsymm t s) (fun _ _ _ => Set.subset_union_left) hα
    (fun lam x y _ hρ _ => hρ.elim
      (coreRel_homogeneous (leftDeg C h) hα (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ0
        lam x y) (extendedRel_homogeneous hα c lam x y))
    (isHomogeneous_of_isWeightedHomogeneous C hQ) (U.star c C hα hQ0 hQ hQsymm ht lam.as) i p
  have hw' : w.1 = (Spanning.Fword (List.replicate p i)).reverse ++
      Spanning.Eword (List.replicate p i) := by
    rw [hw]
    simp [Spanning.Fword, Spanning.Eword]
  rw [← hw'] at key
  obtain ⟨ξ₀, hξ₀, hvan, hcyc⟩ := key
  exact ⟨fun n hn => (AddSubgroup.eq_bot_iff_forall _).2 fun ξ hξ => hvan n hn ξ hξ, ξ₀, hξ₀,
    hcyc⟩

end KacMoody
