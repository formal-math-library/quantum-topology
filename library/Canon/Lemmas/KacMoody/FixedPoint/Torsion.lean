/-
The identity 2-morphisms of the Kac–Moody 2-categories of `sl₂` are not torsion.
-/
import Canon.Lemmas.KacMoody.FixedPoint.Inverse
import Canon.Lemmas.KacMoody.Brundan.LeftRel
import Canon.Lemmas.KacMoody.Brundan.LeftDuality
import Canon.Lemmas.KacMoody.Brundan.CyclicCrossing
import Canon.Lemmas.KacMoody.Brundan.Curls
import Canon.Lemmas.KacMoody.Brundan.PhiChi

/-!
# The identities of the Kac–Moody 2-categories of `sl₂` are not torsion

For `sl₂` (one index, weights `ℤ`, simple root `2`, simple coroot the identity, `Q = 0`), every
word in `E` and `F` with every base weight has a path in the fixed-point model
(`Canon.Lemmas.KacMoody.FixedPoint.Model`) on a large enough set of points
(`KacMoody.FixedPoint.exists_isPath`). Since the model satisfies the relations of Rouquier's
2-category `KacMoody.A`, no multiple of the empty diagram of a word by a scalar with non-zero
image in an infinite field is a relation of `A`
(`KacMoody.FixedPoint.smul_one_notMem_rel`). The substitution `KacMoody.imgUA` of Brundan's
theorem sends the relations of the 2-category `KacMoody.U` of Khovanov and Lauda to relations
of `A` over every commutative ring (`KacMoody.subst_imgUA_mem_rel_of_cartanDatum`), so no such
multiple of an identity 2-morphism of `U` vanishes.  Over an integral domain `r • 𝟙 f ≠ 0` for
every 1-morphism `f` and every scalar `r ≠ 0` (`KacMoody.U.sl2_smul_id_ne_zero`), by the field of
rational functions; `KacMoody.U.sl2_zsmul_id_ne_zero` is the case of the integers.
-/

universe u v w

namespace KacMoody

open PresentedBicategory CategoryTheory

/-- The substitution along `KacMoody.imgUA` sends all the relations of the 2-category of
Khovanov and Lauda to relations of Rouquier's 2-category, over every commutative ring `k`, for
parameters as in Brundan's theorem. -/
theorem subst_imgUA_mem_rel_of_cartanDatum {I : Type u} {X : Type v} [AddCommGroup X]
    (C : QuantumGroup.CartanDatum I) (α : I → X) (h : I → X →+ ℤ)
    (hα : ∀ i j, h i (α j) = C.cartan i j) (k : Type w) [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1)
    (c : X → I → kˣ) (hc : ∀ lam i j, c (lam + α j) i = t i j * c lam i)
    (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (hρc : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => by rw [hα, C.cartan_diag]
  have hc' : ∀ i lam, c (lam + α i) i = c lam i := fun i lam => by rw [hc, ht₁, one_mul]
  have H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e) :=
    subst_imgUA_imgAU_extra_sub_mem_rel_of
      (fun i j lam => subst_imgUA_imgAU_psi_sub_mem_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc i j lam)
      (fun i lam n => A.subst_imgUA_imgAU_phi_sub_mem_rel k α h c Q lam i n)
      (fun i lam n => A.subst_imgUA_imgAU_chi_sub_mem_rel k α h c Q lam i n)
  exact subst_imgUA_mem_rel (Q := Q)
    (subst_imgUA_mem_rel_of_mem_extendedRel_of
      (fun lam i => subst_imgUA_lunit_lcounit_sub_mem_rel Q hQ₀ (hα' i) (hc' i) lam)
      (fun lam i => subst_imgUA_lunit_lcounit_sub_mem_rel' Q hQ₀ (hα' i) (hc' i) lam)
      (fun lam i => subst_imgUA_cyclic_dot_mem_rel_of Q hQ₀ (hα' i) (hc' i) lam)
      (fun lam i j => subst_imgUA_cyclic_cross_mem_rel C hα hQ₀ hQsymm hQ t ht ht₁ c hc lam i j)
      (fun lam i => A.subst_imgUA_rightCurl_mem_rel k α h c Q lam i)
      (fun lam i => A.subst_imgUA_leftCurl_mem_rel k α h c Q lam i)
      H3)
    lam x y ρ hρ hρc

namespace FixedPoint

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A subset with at least as many elements, and at least as many elements outside, as a word
has letters is the last subset of a chain of the word. -/
theorem exists_isChain (w : List (Letter (Fin 1))) (S : Finset ι) (h1 : w.length ≤ S.card)
    (h2 : S.card + w.length ≤ Fintype.card ι) :
    ∃ c s, IsChain stepLabel w (c :: s) ∧ (c :: s).getLast? = some S ∧
      S.card ≤ c.card + w.length ∧ c.card ≤ S.card + w.length := by
  induction w with
  | nil => exact ⟨S, [], isChain_nil S, rfl, by simp, by simp⟩
  | cons l w ih =>
    simp only [List.length_cons] at h1 h2
    obtain ⟨c, s, hc, hlast, hb1, hb2⟩ := ih (by omega) (by omega)
    obtain ⟨e, i⟩ := l
    rcases Int.units_eq_one_or e with rfl | rfl
    · have hlt : c.card < Fintype.card ι := by omega
      obtain ⟨a, ha⟩ : ∃ a, a ∉ c := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        exact (Finset.card_lt_iff_ne_univ c).1 hlt (Finset.eq_univ_iff_forall.2 hall)
      refine ⟨insert a c, c :: s,
        ⟨_, _, s, rfl, (stepLabel_E i _ _).2 ⟨a, ha, rfl⟩, hc⟩, ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_cons]
        exact hlast
      · rw [Finset.card_insert_of_notMem ha]
        simp only [List.length_cons]
        omega
      · rw [Finset.card_insert_of_notMem ha]
        simp only [List.length_cons]
        omega
    · have hpos : 0 < c.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
      refine ⟨c.erase a, c :: s, ⟨_, _, s, rfl,
        (stepLabel_F i _ _).2 ⟨a, Finset.notMem_erase a c, (Finset.insert_erase ha).symm⟩, hc⟩,
        ?_, ?_, ?_⟩
      · rw [List.getLast?_cons_cons]
        exact hlast
      · rw [Finset.card_erase_of_mem ha]
        simp only [List.length_cons]
        omega
      · rw [Finset.card_erase_of_mem ha]
        simp only [List.length_cons]
        omega

/-- Every word with every base weight has a path in the fixed-point model on a large enough
set of points. -/
theorem exists_isPath (w : List (Letter (Fin 1))) (lam : ℤ) :
    ∃ (N : ℕ) (s : List (Finset (Fin N))), IsPath okLabel stepLabel lam w s := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, s₀ = w.length + lam.natAbs := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 2 * s₀ - lam := ⟨(2 * (s₀ : ℤ) - lam).toNat, by omega⟩
  have hle : s₀ ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨c, s, hc, hlast, -, -⟩ := exists_isChain w S (by omega)
    (by rw [Fintype.card_fin]; omega)
  refine ⟨N, c :: s, hc, S, hlast, ?_⟩
  simp only [okLabel, Fintype.card_fin, hS]
  omega

end Existence

section Relations

variable (k : Type w) [CommRing k] (K : Type*) [Field K] [Infinite K] [Algebra k K]

/-- In Rouquier's 2-category of `sl₂` over a ring `k` with a map to an infinite field `K`, no
multiple of the empty diagram of a word by a scalar with non-zero image in `K` is a
relation. -/
theorem smul_one_notMem_rel (lam : ℤ) (x : List (Letter (Fin 1))) {r : k}
    (hr : algebraMap k K r ≠ 0) :
    r • (1 : PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (InvGen coroot))) ∉
      A.rel root coroot k (fun _ _ => 0) lam x x := by
  obtain ⟨N, s, hs⟩ := exists_isPath x lam
  have ht : Function.Injective (fun i : Fin N => Infinite.natEmbedding K i) :=
    (Infinite.natEmbedding K).injective.comp Fin.val_injective
  exact smul_one_notMem_ideal_of_isPath okLabel_step (loc_mem _)
    (fun b x y ρ hρ _ s' hs' => hρ.elim (fun h => pathOp_coreRel k ht b x y h s' hs')
      (fun h => pathOp_invRel k ht b x y h s' hs')) hs hr

/-- In the 2-category of Khovanov and Lauda of `sl₂` with all bubble parameters `1`, over a
ring `k` with a map to an infinite field `K`, no multiple of the empty diagram of a word by a
scalar with non-zero image in `K` is a relation. -/
theorem smul_one_notMem_rel_U (lam : ℤ) (x : List (Letter (Fin 1))) {r : k}
    (hr : algebraMap k K r ≠ 0) :
    r • (1 : PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (LeftGen (Fin 1) ℤ))) ∉
      U.rel root coroot k (fun _ _ => 0) (fun _ _ => 1) lam x x := by
  intro h
  have hR := subst_imgUA_mem_rel_of_cartanDatum
    (⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => Nat.one_pos, fun _ _ => rfl⟩ : QuantumGroup.CartanDatum (Fin 1))
    root coroot (fun _ _ => rfl) k (fun _ _ => 0) (fun _ => rfl) (fun _ _ => by simp)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ _ => 1)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => rfl) (fun _ _ => 1)
    (fun _ _ _ => by simp)
  have h' := subst_mem_ideal (imgUA_mem_cells k root coroot (fun _ _ => 1)) hR h
  rw [map_smul, map_one] at h'
  exact smul_one_notMem_rel k K lam x hr h'

/-- The identity 2-morphisms of the 2-category presented by the generators and relations of
the 2-category of Khovanov and Lauda of `sl₂` with all bubble parameters `1` are not killed by
a scalar with non-zero image in `K`. -/
theorem smul_id_ne_zero_U
    {a b : PresentedBicategory k (act root) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (fun lam x y => coreRel k root (fun _ _ => 0) lam x y ∪
        extendedRel k root coroot (fun _ _ => 1) lam x y)} (f : a ⟶ b) {r : k}
    (hr : algebraMap k K r ≠ 0) : r • 𝟙 f ≠ 0 := by
  intro h0
  rw [id_eq_cell, ← cell_smul, cell_eq_zero_iff] at h0
  exact smul_one_notMem_rel_U k K a.as f.1 hr h0

end Relations

end FixedPoint

open Polynomial in
/-- In the 2-category of Khovanov and Lauda of `sl₂` over an integral domain, with all bubble
parameters `1`, the identity 2-morphism of a 1-morphism is not killed by a non-zero scalar. -/
theorem U.sl2_smul_id_ne_zero {k : Type w} [CommRing k] [IsDomain k]
    {a b : U k FixedPoint.root FixedPoint.coroot (fun _ _ => 0) (fun _ _ => 1)}
    (f : a ⟶ b) {r : k} (hr : r ≠ 0) : r • 𝟙 f ≠ 0 :=
  have : Infinite (FractionRing k[X]) := .of_injective _ (IsFractionRing.injective k[X] _)
  FixedPoint.smul_id_ne_zero_U k (FractionRing k[X]) f (by simpa using hr)

/-- In the 2-category of Khovanov and Lauda of `sl₂` over the integers, with all bubble
parameters `1`, the identity 2-morphisms are not torsion: `m • 𝟙 f ≠ 0` for every 1-morphism
`f` and every integer `m ≠ 0`. -/
theorem U.sl2_zsmul_id_ne_zero
    (a b : U ℤ (fun _ : Fin 1 => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (fun _ _ => 0)
      (fun _ _ => 1)) (f : a ⟶ b) (m : ℤ) (hm : m ≠ 0) : m • 𝟙 f ≠ 0 := by
  rw [← int_smul_eq_zsmul inferInstance]
  exact U.sl2_smul_id_ne_zero f hm

end KacMoody
