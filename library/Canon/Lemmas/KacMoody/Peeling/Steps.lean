/-
Classes of summands of words with a power of a letter in front or at the end.
-/
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.KacMoody.Peeling.Summands

/-!
# Classes of summands of words with a power in front

* `Supplements.shiftedDivClass`: the class of a shifted divided power.
* `Supplements.front_step`: the class of an indecomposable summand of a word with `E_i^r` in front
  is a product with `E_i^(r)`, up to the class of a summand of words with `E_i^(r+1)` in front.
* `Supplements.back_step`: the same for `F_i^r` at the end.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents KTheory
  PresentedBicategory KacMoody KacMoody.U

namespace Supplements

/-- An object with local endomorphism ring that is a summand of `z` is a summand of the image of one
of the idempotents through which the identity of `z` is a sum of composites. -/
theorem exists_retract_image {D C : Type*} [Category* D] [Preadditive D] [Category* C]
    [Preadditive C] (F : D ⥤ C) [F.Additive] {z : D} {κ : Type} [Fintype κ] {z' : κ → D}
    {c : ∀ j, z' j ⟶ z' j} {u : ∀ j, z ⟶ z' j} {v : ∀ j, z' j ⟶ z}
    (h : ∑ j, u j ≫ c j ≫ v j = 𝟙 z) {X : κ → C} (i : ∀ j, X j ⟶ F.obj (z' j))
    (p : ∀ j, F.obj (z' j) ⟶ X j) (hpi : ∀ j, p j ≫ i j = F.map (c j)) {P : C}
    (hP : IsLocalRing (End P)) (a : P ⟶ F.obj z) (r : F.obj z ⟶ P) (har : a ≫ r = 𝟙 P) :
    ∃ (j : κ) (a' : P ⟶ X j) (r' : X j ⟶ P), a' ≫ r' = 𝟙 P := by
  refine exists_retract_of_isSumRetract hP ⟨κ, inferInstance, id, fun j => a ≫ F.map (u j) ≫ p j,
    fun j => i j ≫ F.map (v j) ≫ r, ?_⟩
  calc ∑ j, (a ≫ F.map (u j) ≫ p j) ≫ i j ≫ F.map (v j) ≫ r =
        a ≫ F.map (∑ j, u j ≫ c j ≫ v j) ≫ r := by
        simp only [F.map_sum, F.map_comp, Preadditive.comp_sum, Preadditive.sum_comp,
          Category.assoc, ← hpi]
    _ = 𝟙 P := by rw [h, F.map_id, Category.id_comp, har]

section Hcomp

universe w' v' u'

variable {B : Type u'} [Bicategory.{w', v'} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] {a b d : B}

/-- An object with local endomorphism ring that is a summand of `g ≫ p` is a summand of a product of
images of idempotents through which the identities of `g` and `p` are sums of composites. -/
theorem exists_retract_hcomp {g : a ⟶ b} {p : b ⟶ d} {τ κ : Type} [Fintype τ] [Fintype κ]
    {g' : τ → (a ⟶ b)} {ε : ∀ l, g' l ⟶ g' l} (hε : ∀ l, ε l ≫ ε l = ε l)
    {u : ∀ l, g ⟶ g' l} {v : ∀ l, g' l ⟶ g} (huv : ∑ l, u l ≫ ε l ≫ v l = 𝟙 g)
    {p' : κ → (b ⟶ d)} {e : ∀ j, p' j ⟶ p' j} (he : ∀ j, e j ≫ e j = e j)
    {s : ∀ j, p ⟶ p' j} {t : ∀ j, p' j ⟶ p} (hst : ∑ j, s j ≫ e j ≫ t j = 𝟙 p)
    {P : Karoubi (Mat_ (a ⟶ d))} (hP : IsLocalRing (End P))
    (a₁ : P ⟶ (completion a d).obj (g ≫ p)) (r₁ : (completion a d).obj (g ≫ p) ⟶ P)
    (h₁ : a₁ ≫ r₁ = 𝟙 P) :
    ∃ (l : τ) (j : κ) (Y : Karoubi (Mat_ (a ⟶ d))) (i : Y ⟶ (completion a d).obj (g' l ≫ p' j))
      (q : (completion a d).obj (g' l ≫ p' j) ⟶ Y) (a₂ : P ⟶ Y) (r₂ : Y ⟶ P),
      i ≫ q = 𝟙 Y ∧ q ≫ i = (completion a d).map (hcomp₂B (ε l) (e j)) ∧ a₂ ≫ r₂ = 𝟙 P ∧
        (SplitK0.of Y : (SplitGrothendieck.mk a : SplitGrothendieck B) ⟶ SplitGrothendieck.mk d) =
          SplitGrothendieck.classOfIdem (g' l) (ε l) (hε l) ≫
            SplitGrothendieck.classOfIdem (p' j) (e j) (he j) := by
  have hc (l : τ) (j : κ) : hcomp₂B (ε l) (e j) ≫ hcomp₂B (ε l) (e j) = hcomp₂B (ε l) (e j) := by
    rw [← hcomp₂_comp, hε, he]
  have hsum : ∑ x : τ × κ, hcomp₂B (u x.1) (s x.2) ≫ hcomp₂B (ε x.1) (e x.2) ≫
      hcomp₂B (v x.1) (t x.2) = 𝟙 (g ≫ p) := by
    simp only [← hcomp₂_comp, Fintype.sum_prod_type, ← hcomp₂_sum_right, ← hcomp₂_sum_left, huv,
      hst, hcomp₂_idB]
  choose i q hiq hqi using fun x : τ × κ => exists_karOfIdem_retract _ _ (hc x.1 x.2)
  obtain ⟨⟨l, j⟩, a₂, r₂, h₂⟩ := exists_retract_image (completion a d) hsum i q hqi hP a₁ r₁ h₁
  exact ⟨l, j, _, i (l, j), q (l, j), a₂, r₂, hiq _, hqi _, h₂,
    (SplitGrothendieck.classOfIdem_comp _ _ (hε l) _ _ (he j)).symm⟩

end Hcomp

/-- The corner of an idempotent of degree zero of a shifted 1-morphism is local when that of the
idempotent of the shifted 1-morphism is. -/
theorem isLocal_corner_val {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : Shifted B} {g : a ⟶ b} {ε : g ⟶ g}
    (h : ∀ x : g ⟶ g, ε ≫ x ≫ ε = x → (∃ y, ε ≫ y ≫ ε = y ∧ x ≫ y = ε) ∨
      ∃ y, ε ≫ y ≫ ε = y ∧ (ε - x) ≫ y = ε) (x : g.1 ⟶ g.1) (hx : x ∈ Grading.deg g.1 g.1 0)
    (hεx : ε.1 ≫ x ≫ ε.1 = x) :
    (∃ y ∈ Grading.deg g.1 g.1 0, ε.1 ≫ y ≫ ε.1 = y ∧ x ≫ y = ε.1) ∨
      ∃ y ∈ Grading.deg g.1 g.1 0, ε.1 ≫ y ≫ ε.1 = y ∧ (ε.1 - x) ≫ y = ε.1 :=
  (h ⟨x, Grading.mem_of_eq (sub_self _).symm hx⟩ (Subtype.ext hεx)).imp
    (fun ⟨y, h1, h2⟩ => ⟨y.1, Grading.mem_of_eq (sub_self _) y.2, congrArg Subtype.val h1,
      congrArg Subtype.val h2⟩)
    (fun ⟨y, h1, h2⟩ => ⟨y.1, Grading.mem_of_eq (sub_self _) y.2, congrArg Subtype.val h1,
      congrArg Subtype.val h2⟩)

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

/-- The identity of a word of powers is a sum of composites through shifts of its divided power. -/
theorem exists_sum_shiftedDivIdem (s : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) (t : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℤ)
      (u : ∀ j, (Shifted.shift (word k α h Q c s lam mu hw) t : (Shifted.mk (obj k α h Q c lam) :
        Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu)) ⟶
          Shifted.shift (word k α h Q c s lam mu hw) (d j))
      (v : ∀ j, (Shifted.shift (word k α h Q c s lam mu hw) (d j) :
        (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu)) ⟶
          Shifted.shift (word k α h Q c s lam mu hw) t),
      ∑ j, u j ≫ shiftedDivIdem c C hα hQ0 hQ s lam mu hw (d j) ≫ v j = 𝟙 _ := by
  let _ := grading k α h Q c C hα hQ0 hQ
  obtain ⟨κ, _, d, p, q, hp, hq, h⟩ := U.isSumOfShifts_divIdem k α h Q c C hα hQ0 hQ s lam mu hw
  refine ⟨κ, inferInstance, fun j => t - d j, fun j => ⟨p j, Grading.mem_of_eq (by ring) (hp j)⟩,
    fun j => ⟨q j, Grading.mem_of_eq (by ring) (hq j)⟩, Subtype.ext ?_⟩
  rw [AddSubgroup.val_finsetSum]
  exact h

/-- The shifted idempotent of a divided power is an idempotent. -/
theorem shiftedDivIdem_comp_self (s : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) (t : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    shiftedDivIdem c C hα hQ0 hQ s lam mu hw t ≫ shiftedDivIdem c C hα hQ0 hQ s lam mu hw t =
      shiftedDivIdem c C hα hQ0 hQ s lam mu hw t :=
  Subtype.ext (divIdem_comp_self k α h Q c hQ0 s lam mu hw)

/-- The class of a shifted divided power. -/
noncomputable def shiftedDivClass (s : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α s = mu) (t : ℤ) :
    letI := grading k α h Q c C hα hQ0 hQ
    (SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
      SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu)) :=
  letI := grading k α h Q c C hα hQ0 hQ
  SplitGrothendieck.classOfIdem _ (shiftedDivIdem c C hα hQ0 hQ s lam mu hw t)
    (shiftedDivIdem_comp_self c C hα hQ0 hQ s lam mu hw t)

/-- A word with a power of a letter in front is a composite with that power. -/
theorem exists_eq_comp_power (s : ℤˣ) (i : I) (r : ℕ) {lam mu : X} :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu),
      List.replicate r (s, i) <+: z.1.1 →
      ∃ (nu : X) (hw : nu + QuantumGroup.Udot.wtDiv α [(s, i, r)] = mu)
        (g : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
          Shifted.mk (obj k α h Q c nu)),
        z = g ≫ Shifted.shift (word k α h Q c [(s, i, r)] nu mu hw) 0 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  rintro ⟨⟨z, hz⟩, t⟩ ⟨w', hw'⟩
  obtain rfl : List.replicate r (s, i) ++ w' = z := hw'
  have hwp : plainWord [(s, i, r)] = List.replicate r (s, i) := by simp [plainWord]
  have hw : wordAct (act α) w' lam + QuantumGroup.Udot.wtDiv α [(s, i, r)] = mu := by
    rw [← wordAct_plainWord, hwp, ← wordAct_append]
    exact hz
  exact ⟨_, hw, Shifted.shift (homMk w' rfl) t,
    Prod.ext (Subtype.ext (congrArg (· ++ w') hwp.symm)) (add_zero t).symm⟩

/-- A word with a power of a letter at the end is a composite with that power. -/
theorem exists_eq_power_comp (s : ℤˣ) (i : I) (r : ℕ) {lam mu : X} :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶ Shifted.mk (obj k α h Q c mu),
      List.replicate r (s, i) <:+ z.1.1 →
      ∃ (nu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(s, i, r)] = nu)
        (g : (Shifted.mk (obj k α h Q c nu) : Shifted (U k α h Q c)) ⟶
          Shifted.mk (obj k α h Q c mu)),
        z = Shifted.shift (word k α h Q c [(s, i, r)] lam nu hw) 0 ≫ g := by
  let _ := grading k α h Q c C hα hQ0 hQ
  rintro ⟨⟨z, hz⟩, t⟩ ⟨w', hw'⟩
  obtain rfl : w' ++ List.replicate r (s, i) = z := hw'
  have hwp : plainWord [(s, i, r)] = List.replicate r (s, i) := by simp [plainWord]
  have hw : wordAct (act α) w' (lam + QuantumGroup.Udot.wtDiv α [(s, i, r)]) = mu := by
    rw [← wordAct_plainWord, hwp, ← wordAct_append]
    exact hz
  exact ⟨_, rfl, Shifted.shift (homMk w' hw) t,
    Prod.ext (Subtype.ext (congrArg (w' ++ ·) hwp.symm)) (zero_add t).symm⟩

include hQsymm ht in
/-- The identity of a shifted word is a sum of idempotents with local corners. -/
theorem exists_local_idempotents_word :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ {a b : Shifted (U k α h Q c)} (g : a ⟶ b), ∃ (n : ℕ) (ε : Fin n → (g ⟶ g)),
      (∀ j, ε j ≫ ε j = ε j) ∧ ∑ j, ε j = 𝟙 g ∧ ∀ j, ∀ x ∈ Grading.deg g.1 g.1 0,
        (ε j).1 ≫ x ≫ (ε j).1 = x →
          (∃ y ∈ Grading.deg g.1 g.1 0, (ε j).1 ≫ y ≫ (ε j).1 = y ∧ x ≫ y = (ε j).1) ∨
            ∃ y ∈ Grading.deg g.1 g.1 0, (ε j).1 ≫ y ≫ (ε j).1 = y ∧
              ((ε j).1 - x) ≫ y = (ε j).1 := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro a b g
  obtain ⟨n, S, hS, ⟨φ⟩⟩ := exists_iso_biproduct_isLocalRing c C hα hQ0 hQ hQsymm ht
    ((completion _ _).obj g)
  obtain ⟨ε, hε, hsum, hloc⟩ := exists_local_idempotents (completion _ _) hS φ
  exact ⟨n, ε, hε, hsum, fun j => isLocal_corner_val (hloc j)⟩

include hQsymm ht in
/-- A summand `P` of a word with `E_i^r` in front is a summand of words with `E_i^(r+1)` in front,
or its class differs from a product with the divided power `E_i^(r)` by that of such a summand. -/
theorem front_step (i : I) (r : ℕ) (lam mu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (P : Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu)))), IsLocalRing (End P) →
      IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu) // List.replicate r (1, i) <+: z.1.1} =>
          (completion _ _).obj z.1) P →
      IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu) // List.replicate (r + 1) (1, i) <+: z.1.1} =>
          (completion _ _).obj z.1) P ∨
      ∃ P', IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu) // List.replicate (r + 1) (1, i) <+: z.1.1} =>
          (completion _ _).obj z.1) P' ∧
        ∃ (nu : X) (hw : nu + QuantumGroup.Udot.wtDiv α [(1, i, r)] = mu) (t : ℤ)
          (x : (SplitGrothendieck.mk (Shifted.mk (obj k α h Q c lam)) :
            SplitGrothendieck (Shifted (U k α h Q c))) ⟶
              SplitGrothendieck.mk (Shifted.mk (obj k α h Q c nu))),
          SplitK0.of P + SplitK0.of P' =
            x ≫ shiftedDivClass c C hα hQ0 hQ [(1, i, r)] nu mu hw t := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P hP hsum
  obtain ⟨⟨z, hz⟩, a₁, r₁, h₁⟩ := exists_retract_of_isSumRetract hP hsum
  obtain ⟨nu, hw, g, rfl⟩ := exists_eq_comp_power c C hα hQ0 hQ 1 i r z hz
  obtain ⟨n, ε, hεε, hεsum, hεloc⟩ := exists_local_idempotents_word c C hα hQ0 hQ hQsymm ht g
  obtain ⟨κ, _, d, u, v, huv⟩ := exists_sum_shiftedDivIdem c C hα hQ0 hQ [(1, i, r)] nu mu hw 0
  have H := exists_retract_hcomp (ε := ε) hεε
    (u := fun _ => 𝟙 g) (v := ε) (by simpa only [Category.id_comp, hεε] using hεsum)
    (e := fun j => shiftedDivIdem c C hα hQ0 hQ [(1, i, r)] nu mu hw (d j))
    (fun j => shiftedDivIdem_comp_self c C hα hQ0 hQ [(1, i, r)] nu mu hw (d j)) (s := u) (t := v)
    huv hP a₁ r₁ h₁
  obtain ⟨l, j, Y, i', p', a₂, r₂, H⟩ := H
  have h3 := isSumRetract_or_exists_complement (completion _ _) (front_mem_or_sub_mem c C hα
    hQ0 hQ hQsymm ht i r hw g (d j) (hεε l) (hεloc l)) i' p' H.1 H.2.1 a₂ r₂ H.2.2.1
  refine h3.imp_right ?_
  rintro ⟨P', h4, h5⟩
  refine ⟨P', h5, nu, hw, d j, SplitGrothendieck.classOfIdem g (ε l) (hεε l), ?_⟩
  exact h4.symm.trans H.2.2.2

include hQsymm ht in
/-- A summand `P` of a word with `F_i^r` at the end is a summand of words with `F_i^(r+1)` at the
end, or its class differs from a product with the divided power `F_i^(r)` by that of such a summand.
-/
theorem back_step (i : I) (r : ℕ) (lam mu : X) :
    letI := grading k α h Q c C hα hQ0 hQ
    ∀ (P : Karoubi (Mat_ ((Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu)))), IsLocalRing (End P) →
      IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu) // List.replicate r (-1, i) <:+ z.1.1} =>
          (completion _ _).obj z.1) P →
      IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu) // List.replicate (r + 1) (-1, i) <:+ z.1.1} =>
          (completion _ _).obj z.1) P ∨
      ∃ P', IsSumRetract (fun z : {z : (Shifted.mk (obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
        Shifted.mk (obj k α h Q c mu) // List.replicate (r + 1) (-1, i) <:+ z.1.1} =>
          (completion _ _).obj z.1) P' ∧
        ∃ (nu : X) (hw : lam + QuantumGroup.Udot.wtDiv α [(-1, i, r)] = nu) (t : ℤ)
          (x : (SplitGrothendieck.mk (Shifted.mk (obj k α h Q c nu)) :
            SplitGrothendieck (Shifted (U k α h Q c))) ⟶
              SplitGrothendieck.mk (Shifted.mk (obj k α h Q c mu))),
          SplitK0.of P + SplitK0.of P' =
            shiftedDivClass c C hα hQ0 hQ [(-1, i, r)] lam nu hw t ≫ x := by
  let _ := grading k α h Q c C hα hQ0 hQ
  intro P hP hsum
  obtain ⟨⟨z, hz⟩, a₁, r₁, h₁⟩ := exists_retract_of_isSumRetract hP hsum
  obtain ⟨nu, hw, g, rfl⟩ := exists_eq_power_comp c C hα hQ0 hQ (-1) i r z hz
  obtain ⟨n, ε, hεε, hεsum, hεloc⟩ := exists_local_idempotents_word c C hα hQ0 hQ hQsymm ht g
  obtain ⟨κ, _, d, u, v, huv⟩ := exists_sum_shiftedDivIdem c C hα hQ0 hQ [(-1, i, r)] lam nu hw 0
  have H := exists_retract_hcomp
    (ε := fun j => shiftedDivIdem c C hα hQ0 hQ [(-1, i, r)] lam nu hw (d j))
    (fun j => shiftedDivIdem_comp_self c C hα hQ0 hQ [(-1, i, r)] lam nu hw (d j)) (u := u) (v := v)
    huv (e := ε) hεε (s := fun _ => 𝟙 g) (t := ε)
    (by simpa only [Category.id_comp, hεε] using hεsum) hP a₁ r₁ h₁
  obtain ⟨j, l, Y, i', p', a₂, r₂, H⟩ := H
  have h3 := isSumRetract_or_exists_complement (completion _ _) (back_mem_or_sub_mem c C hα
    hQ0 hQ hQsymm ht i r hw g (d j) (hεε l) (hεloc l)) i' p' H.1 H.2.1 a₂ r₂ H.2.2.1
  refine h3.imp_right ?_
  rintro ⟨P', h4, h5⟩
  refine ⟨P', h5, nu, hw, d j, SplitGrothendieck.classOfIdem g (ε l) (hεε l), ?_⟩
  exact h4.symm.trans H.2.2.2

end Supplements
