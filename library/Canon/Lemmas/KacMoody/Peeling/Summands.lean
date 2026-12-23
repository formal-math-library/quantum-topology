/-
Summands of the words that begin or end with a power of a letter.
-/
import Canon.Lemmas.Bicategory.ShiftedSumRetract
import Canon.Lemmas.KacMoody.Canonical.LocalIdempotent
import Canon.Lemmas.KacMoody.Lauda.WordRetract
import Canon.Lemmas.KacMoody.Peeling.Adjoint
import Canon.Lemmas.KacMoody.Peeling.Powers
import Canon.Lemmas.KacMoody.Peeling.Words

/-!
# Summands of words with a power in front

* `Supplements.exists_iso_biproduct_isLocalRing`: every object of the completed category of
  shifted words is a sum of objects with local endomorphism rings.
* `Supplements.front_mem_or_sub_mem`: the product of a summand of a word with local endomorphism
  ring and a divided power `E_i^(r)` has local endomorphism ring up to composites through words with
  `E_i^(r+1)` in front.
* `Supplements.back_mem_or_sub_mem`: the same for `F_i^(r)` at the end.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents KTheory
  PresentedBicategory KacMoody KacMoody.U

namespace Supplements

section Image

universe w' v' u'

variable {B : Type u'} [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)] {a b : B}

/-- The 1-morphisms as objects of the completed category. -/
noncomputable abbrev completion (a b : B) : (a ⟶ b) ⥤ Karoubi (Mat_ (a ⟶ b)) :=
  Mat_.embedding (a ⟶ b) ⋙ toKaroubi (Mat_ (a ⟶ b))

/-- The image of an idempotent as a summand. -/
theorem exists_karOfIdem_retract (f : a ⟶ b) (c : f ⟶ f) (hc : c ≫ c = c) :
    ∃ (i : karOfIdem f c hc ⟶ (completion a b).obj f)
      (p : (completion a b).obj f ⟶ karOfIdem f c hc),
        i ≫ p = 𝟙 _ ∧ p ≫ i = (completion a b).map c := by
  refine ⟨⟨matOfMap c, ?_⟩, ⟨matOfMap c, ?_⟩, Karoubi.hom_ext _ _ ?_, Karoubi.hom_ext _ _ ?_⟩
  · change matOfMap c ≫ matOfMap c ≫ 𝟙 (matOf f) = matOfMap c
    rw [Category.comp_id, matOfMap_comp, hc]
  · change 𝟙 (matOf f) ≫ matOfMap c ≫ matOfMap c = matOfMap c
    rw [Category.id_comp, matOfMap_comp, hc]
  · change matOfMap c ≫ matOfMap c = matOfMap c
    rw [matOfMap_comp, hc]
  · change matOfMap c ≫ matOfMap c = matOfMap c
    rw [matOfMap_comp, hc]

/-- In a graded linear bicategory whose 2-morphisms have degrees bounded below and are
finite-dimensional modulo those divisible by endomorphisms of positive degree of an identity, every
formal sum of summands of shifted 1-morphisms is a sum of objects with local endomorphism rings. -/
theorem exists_iso_biproduct_isLocalRing_of_divisible [Grading B] (k : Type*) [Field k]
    [∀ a b : B, Linear k (a ⟶ b)]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
          0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η})
    {a b : Shifted B} (P : Karoubi (Mat_ (a ⟶ b))) :
    ∃ (n : ℕ) (S : Fin n → Karoubi (Mat_ (a ⟶ b))), (∀ i, IsLocalRing (End (S i))) ∧
      Nonempty (P ≅ ⨁ S) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := Shifted.homLinear hdeg
  let : Linear k (Karoubi (Mat_ (a ⟶ b))) := Karoubi.linear k
  exact exists_iso_biproduct_isLocalRing_end_of_nil k
    (Shifted.exists_nil_submodule_end k hdeg hbdd fun f g n => by
      obtain ⟨S, hS⟩ := hfin f g n
      exact Grading.exists_finset_sub_mem_divisible hdeg S hS) P

end Image

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hQsymm ht in
/-- Every object of the completed category of shifted words is a sum of objects with local
endomorphism rings. -/
theorem exists_iso_biproduct_isLocalRing :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} (P : Karoubi (Mat_ (a ⟶ b))),
      ∃ (n : ℕ) (S : Fin n → Karoubi (Mat_ (a ⟶ b))), (∀ i, IsLocalRing (End (S i))) ∧
        Nonempty (P ≅ ⨁ S) := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro a b P
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  exact exists_iso_biproduct_isLocalRing_of_divisible k (U.smul_mem_grading_deg C hα hQ0 hQ) hfd.1
    hfd.2 P

/-- Scalars pass between the factors of a horizontal composite. -/
theorem hcomp_smul {a b d : U k α h Q c} {f : a ⟶ b} {g : b ⟶ d} (x : f ⟶ f) (y : g ⟶ g) (z : k) :
    hcomp₂B x (z • y) = hcomp₂B (z • x) y := by
  have h1 : f ◁ (z • y) = z • f ◁ y := by
    have H := fun r (η θ : g ⟶ g) => (U k α h Q c).str.2.2.2.2.1 f r η θ
    have h0 : f ◁ (0 : g ⟶ g) = 0 := by simpa using H 1 0 0
    simpa [h0] using H z y 0
  have h2 : (z • x) ▷ g = z • x ▷ g := by
    have H := fun r (η θ : f ⟶ f) => (U k α h Q c).str.2.2.2.2.2 r η θ g
    have h0 : (0 : f ⟶ f) ▷ g = 0 := by simpa using H 1 0 0
    simpa [h0] using H z x 0
  rw [hcomp₂B, hcomp₂B, h1, h2, Linear.comp_smul, Linear.smul_comp]

/-- Scalars pass out of the corner of a 2-endomorphism. -/
theorem comp_smul_comp {a b : U k α h Q c} {f : a ⟶ b} (e x : f ⟶ f) (z : k) :
    e ≫ (z • x) ≫ e = z • (e ≫ x ≫ e) := by
  rw [Linear.smul_comp, Linear.comp_smul]

include hQsymm ht in
/-- The degrees of the 2-endomorphisms of a 1-morphism are bounded below. -/
theorem exists_forall_deg_eq_bot {a b : U k α h Q c} (f : a ⟶ b) :
    ∃ N : ℤ, ∀ d < N, (grading k α h Q c C hα hQ0 hQ).deg f f d = ⊥ := by
  obtain ⟨N, hN⟩ := U.exists_forall_degreeSubmodule_eq_bot C hα hQ0 hQ hQsymm ht f f
  refine ⟨N, fun d hd => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_⟩
  have hx' : x ∈ U.degreeSubmodule C hα hQ0 hQ f f d := hx
  rwa [hN d hd, Submodule.mem_bot] at hx'

/-- The 2-endomorphisms of the product of a shifted word `g` and a power `E_i^r` are sums of
horizontal composites of 2-endomorphisms of opposite degrees, up to sums of composites through words
with `E_i^(r+1)` in front. -/
theorem exists_sub_eq_of_front (i : I) (r : ℕ) (nu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} (g : a ⟶ Shifted.mk (obj k α h Q c nu))
      (p : Shifted.mk (obj k α h Q c nu) ⟶ b), p.1.1 = List.replicate r (1, i) →
      ∀ x : g ≫ p ⟶ g ≫ p, ∃ y ∈ oppositeDegrees g.1 p.1,
        ∃ z ∈ sumsThrough (fun z => List.replicate (r + 1) (1, i) <+: z.1.1) (g ≫ p) (g ≫ p),
          x.1 - y = z.1 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro a b g p hp
  obtain ⟨⟨q, hq, ⟨adj⟩⟩, -⟩ := exists_adjoints_replicate C hα hQ0 hQ 1 i r p hp
  refine exists_sub_eq_of_adjoint adj (isSumRetract_sorted C hα hQ0 hQ {i} (p ≫ q) ?_) ?_
  · intro x hx
    have hx' : x ∈ q.1.1 ++ p.1.1 := hx
    rw [hq, hp, List.mem_append, List.mem_replicate, List.mem_replicate] at hx'
    rcases hx' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · rintro ⟨⟨⟨z, hz⟩, t'⟩, hsort⟩
    rcases eq_nil_or_of_isSortedWord C hα hsort hz with h0 | ⟨⟨w', h0⟩, -⟩
    · left
      obtain rfl : z = [] := h0
      exact ⟨t', rfl⟩
    · right
      obtain rfl : z = (1, i) :: w' := h0
      refine ⟨w' ++ g.1.1, ?_⟩
      change _ = p.1.1 ++ ((1, i) :: w' ++ g.1.1)
      rw [hp, List.replicate_succ']
      simp

/-- The 2-endomorphisms of the product of a power `F_i^r` and a shifted word `g` are sums of
horizontal composites of 2-endomorphisms of opposite degrees, up to sums of composites through words
with `F_i^(r+1)` at the end. -/
theorem exists_sub_eq_of_back (i : I) (r : ℕ) (nu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} (g : Shifted.mk (obj k α h Q c nu) ⟶ b)
      (p : a ⟶ Shifted.mk (obj k α h Q c nu)), p.1.1 = List.replicate r (-1, i) →
      ∀ x : p ≫ g ⟶ p ≫ g, ∃ y ∈ oppositeDegrees p.1 g.1,
        ∃ z ∈ sumsThrough (fun z => List.replicate (r + 1) (-1, i) <:+ z.1.1) (p ≫ g) (p ≫ g),
          x.1 - y = z.1 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro a b g p hp
  obtain ⟨-, q, hq, ⟨adj⟩⟩ := exists_adjoints_replicate C hα hQ0 hQ (-1) i r p hp
  refine exists_sub_eq_of_adjoint' adj (isSumRetract_sorted C hα hQ0 hQ {i} (q ≫ p) ?_) ?_
  · intro x hx
    have hx' : x ∈ p.1.1 ++ q.1.1 := hx
    rw [hq, hp, List.mem_append, List.mem_replicate, List.mem_replicate] at hx'
    rcases hx' with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  · rintro ⟨⟨⟨z, hz⟩, t'⟩, hsort⟩
    rcases eq_nil_or_of_isSortedWord C hα hsort hz with h0 | ⟨-, w', h0⟩
    · left
      obtain rfl : z = [] := h0
      exact ⟨t', rfl⟩
    · right
      obtain rfl : z = w' ++ [(-1, i)] := h0
      refine ⟨g.1.1 ++ w', ?_⟩
      change _ = (g.1.1 ++ (w' ++ [(-1, i)])) ++ p.1.1
      rw [hp, List.replicate_succ]
      simp

/-- The shifted idempotent of a divided power. -/
def shiftedDivIdem (s : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) (t : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    (Shifted.shift (word k α h Q c s lam mu hw) t : (Shifted.mk (obj k α h Q c lam) :
      Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu)) ⟶
        Shifted.shift (word k α h Q c s lam mu hw) t :=
  letI := grading k α h Q c C hα hQ0 hQ
  ⟨divIdem k α h Q c s lam mu hw, Grading.mem_of_eq (sub_self t).symm
    (divIdem_mem_deg k α h Q c C hα hQ0 hQ s lam mu hw)⟩

include hQsymm ht in
/-- An idempotent of the product of a shifted word with local corner and a divided power `E_i^(r)`,
or its complement, is a sum of composites through words with `E_i^(r+1)` in front. -/
theorem front_mem_or_sub_mem (i : I) (r : ℕ) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a : Shifted (U k α h Q c)} {nu mu : X} (hw : nu + QuantumGroup.Udot.wtDiv α [(1, i, r)] = mu)
      (g : a ⟶ Shifted.mk (obj k α h Q c nu)) (t : ℤ) {ε : g ⟶ g}, ε ≫ ε = ε →
      (∀ x ∈ Grading.deg g.1 g.1 0, ε.1 ≫ x ≫ ε.1 = x →
        (∃ y ∈ Grading.deg g.1 g.1 0, ε.1 ≫ y ≫ ε.1 = y ∧ x ≫ y = ε.1) ∨
          ∃ y ∈ Grading.deg g.1 g.1 0, ε.1 ≫ y ≫ ε.1 = y ∧ (ε.1 - x) ≫ y = ε.1) →
      ∀ x : g ≫ Shifted.shift (word k α h Q c [(1, i, r)] nu mu hw) t ⟶
          g ≫ Shifted.shift (word k α h Q c [(1, i, r)] nu mu hw) t, x ≫ x = x →
        hcomp₂B ε (shiftedDivIdem c C hα hQ0 hQ [(1, i, r)] nu mu hw t) ≫ x ≫
            hcomp₂B ε (shiftedDivIdem c C hα hQ0 hQ [(1, i, r)] nu mu hw t) = x →
          x ∈ sumsThrough (fun z => List.replicate (r + 1) (1, i) <+: z.1.1) _ _ ∨
            hcomp₂B ε (shiftedDivIdem c C hα hQ0 hQ [(1, i, r)] nu mu hw t) - x ∈
              sumsThrough (fun z => List.replicate (r + 1) (1, i) <+: z.1.1) _ _ := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro a nu mu hw g t ε hε hloc x hx hcx
  have hS := exists_sub_eq_of_front c C hα hQ0 hQ i r nu g
    (Shifted.shift (word k α h Q c [(1, i, r)] nu mu hw) t) (by simp [U.word, divHom, plainWord])
  obtain ⟨hneg, hzero⟩ := divIdem_corner c C hα hQ0 hQ hQsymm ht 1 i r nu mu hw
  have hbdd := exists_forall_deg_eq_bot c C hα hQ0 hQ hQsymm ht g.1
  have hε0 : ε.1 ∈ Grading.deg g.1 g.1 0 := Grading.mem_of_eq (sub_self _) ε.2
  have hε1 : ε.1 ≫ ε.1 = ε.1 := congrArg Subtype.val hε
  have he0 := divIdem_mem_deg k α h Q c C hα hQ0 hQ [(1, i, r)] nu mu hw
  have he := divIdem_comp_self k α h Q c hQ0 [(1, i, r)] nu mu hw
  have hc : (hcomp₂B ε (shiftedDivIdem c C hα hQ0 hQ [(1, i, r)] nu mu hw t)).1 =
    hcomp₂B ε.1 (divIdem k α h Q c [(1, i, r)] nu mu hw) := rfl
  refine mem_sumsThrough_or_of_left hS hbdd hε0 hε1 hloc he0 he hneg (fun w hw x hx hεx => ?_) hc
    hx hcx
  obtain ⟨z, hz⟩ := hzero w hw
  exact ⟨z • x, U.smul_mem_grading_deg C hα hQ0 hQ z hx,
    (comp_smul_comp c ε.1 x z).trans (congrArg (z • ·) hεx),
    (congrArg (hcomp₂B x) hz).trans (hcomp_smul c x _ z)⟩

include hQsymm ht in
/-- An idempotent of the product of a divided power `F_i^(r)` and a shifted word with local corner,
or its complement, is a sum of composites through words with `F_i^(r+1)` at the end. -/
theorem back_mem_or_sub_mem (i : I) (r : ℕ) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {b : Shifted (U k α h Q c)} {lam nu : X}
      (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, r)] = nu)
      (g : Shifted.mk (obj k α h Q c nu) ⟶ b) (t : ℤ) {ε : g ⟶ g}, ε ≫ ε = ε →
      (∀ x ∈ Grading.deg g.1 g.1 0, ε.1 ≫ x ≫ ε.1 = x →
        (∃ y ∈ Grading.deg g.1 g.1 0, ε.1 ≫ y ≫ ε.1 = y ∧ x ≫ y = ε.1) ∨
          ∃ y ∈ Grading.deg g.1 g.1 0, ε.1 ≫ y ≫ ε.1 = y ∧ (ε.1 - x) ≫ y = ε.1) →
      ∀ x : Shifted.shift (word k α h Q c [(-1, i, r)] lam nu hw) t ≫ g ⟶
          Shifted.shift (word k α h Q c [(-1, i, r)] lam nu hw) t ≫ g, x ≫ x = x →
        hcomp₂B (shiftedDivIdem c C hα hQ0 hQ [(-1, i, r)] lam nu hw t) ε ≫ x ≫
            hcomp₂B (shiftedDivIdem c C hα hQ0 hQ [(-1, i, r)] lam nu hw t) ε = x →
          x ∈ sumsThrough (fun z => List.replicate (r + 1) (-1, i) <:+ z.1.1) _ _ ∨
            hcomp₂B (shiftedDivIdem c C hα hQ0 hQ [(-1, i, r)] lam nu hw t) ε - x ∈
              sumsThrough (fun z => List.replicate (r + 1) (-1, i) <:+ z.1.1) _ _ := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro b lam nu hw g t ε hε hloc x hx hcx
  have hS := exists_sub_eq_of_back c C hα hQ0 hQ i r nu g
    (Shifted.shift (word k α h Q c [(-1, i, r)] lam nu hw) t) (by simp [U.word, divHom, plainWord])
  obtain ⟨hneg, hzero⟩ := divIdem_corner c C hα hQ0 hQ hQsymm ht (-1) i r lam nu hw
  have hbdd := exists_forall_deg_eq_bot c C hα hQ0 hQ hQsymm ht g.1
  have hε0 : ε.1 ∈ Grading.deg g.1 g.1 0 := Grading.mem_of_eq (sub_self _) ε.2
  have hε1 : ε.1 ≫ ε.1 = ε.1 := congrArg Subtype.val hε
  have he0 := divIdem_mem_deg k α h Q c C hα hQ0 hQ [(-1, i, r)] lam nu hw
  have he := divIdem_comp_self k α h Q c hQ0 [(-1, i, r)] lam nu hw
  have hc : (hcomp₂B (shiftedDivIdem c C hα hQ0 hQ [(-1, i, r)] lam nu hw t) ε).1 =
    hcomp₂B (divIdem k α h Q c [(-1, i, r)] lam nu hw) ε.1 := rfl
  refine mem_sumsThrough_or_of_right hS hbdd hε0 hε1 hloc he0 he hneg (fun w hw x hx hεx => ?_) hc
    hx hcx
  obtain ⟨z, hz⟩ := hzero w hw
  exact ⟨z • x, U.smul_mem_grading_deg C hα hQ0 hQ z hx,
    (comp_smul_comp c ε.1 x z).trans (congrArg (z • ·) hεx),
    (congrArg (hcomp₂B · x) hz).trans (hcomp_smul c _ x z).symm⟩

end Supplements
