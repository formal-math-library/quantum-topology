/-
The colour matrices of foams between brick webs through exponents.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovieWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyFoam

/-!
# The gauge of the weights of stacks of steps

Every family of heights is joined with the family of the empty web by raising and lowering the
heights of single pigments at single bricks.  So the colour matrix of a foam between brick webs and
its matrix of signed powers are the same up to factors that depend on the families alone.

* `GlFoam.Brick.IsHeightFamily.exists_closer`: a pigment whose height comes closer to zero.
* `GlFoam.Brick.Joins`: families joined by a coloured foam with exponents.
* `GlFoam.Brick.IsGauge`, `GlFoam.Brick.exists_gauge`: the factors.
* `GlFoam.Brick.IsGauge.colourVector_stack`: the colour vectors of stacks.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)
open Triangulation FoamBetween
open scoped Matrix

variable {N : ℕ} {H H' H'' : ℤ × ℤ →₀ ℤ}

/-- A height other than zero has a highest or lowest brick at which a second height is lowest or
highest. -/
theorem exists_top {g : ℤ × ℤ →₀ ℤ} (hg : g ≠ 0) (H : ℤ × ℤ →₀ ℤ) :
    ∃ (p : ℤ × ℤ) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧ 0 < σ * g p ∧ (∀ q, σ * g q ≤ σ * g p) ∧
      ∀ q, g q = g p → σ * H p ≤ σ * H q := by
  obtain ⟨p₀, hp₀⟩ := Finsupp.ne_iff.1 hg
  obtain ⟨σ, hσ, h₀⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * g p₀ := by
    rcases lt_or_gt_of_ne hp₀ with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  obtain ⟨p₁, -, h₁⟩ := g.support.exists_max_image (fun q => σ * g q)
    ⟨p₀, Finsupp.mem_support_iff.2 hp₀⟩
  have hpos := h₀.trans_le (h₁ p₀ (Finsupp.mem_support_iff.2 hp₀))
  have hmem : ∀ q, g q = g p₁ → q ∈ g.support := fun q hq =>
    Finsupp.mem_support_iff.2 fun h => by rw [← hq, h, mul_zero] at hpos; exact hpos.false
  obtain ⟨p, hp, h₂⟩ := (g.support.filter fun q => g q = g p₁).exists_min_image (fun q => σ * H q)
    ⟨p₁, Finset.mem_filter.2 ⟨hmem _ rfl, rfl⟩⟩
  have e := (Finset.mem_filter.1 hp).2
  refine ⟨p, σ, hσ, e ▸ hpos, fun q => ?_, fun q hq => h₂ q (Finset.mem_filter.2
    ⟨hmem q (hq.trans e), hq.trans e⟩)⟩
  rw [e]
  by_cases hq : q ∈ g.support
  · exact h₁ q hq
  · rw [Finsupp.notMem_support_iff.1 hq, mul_zero]
    exact hpos.le

/-- Where all pigments step to one side, every pigment follows the rule of signs. -/
theorem sign_rule_of_side {ι : Type*} [Fintype ι] {x : ι → ℤ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hx : ∀ a, 0 ≤ ρ * x a ∧ ρ * x a ≤ 1) {J : ℤ} (hJ : ∑ a, x a = J) (a : ι) :
    x a = 0 ∨ x a = J.sign := by
  have key := sign_rule_of_nonneg hx (J := ρ * J) (by rw [← hJ, Finset.mul_sum]) a
  rw [Int.sign_mul] at key
  rcases hρ with rfl | rfl
  · simpa using key
  · rw [show (-1 : ℤ).sign = -1 from rfl] at key
    omega

/-- A family other than zero stays one when one of its heights comes closer to zero by one at a
suitable brick. -/
theorem IsHeightFamily.exists_closer {b : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily H b) {i : Fin N}
    (hi : b i ≠ 0) : ∃ (p : ℤ × ℤ) (σ : ℤ), (σ = 1 ∨ σ = -1) ∧ 0 < σ * b i p ∧
      IsHeightFamily (H + single p (-σ)) fun a =>
        b a + single p ((Pi.single i (-σ) : Fin N → ℤ) a) := by
  obtain ⟨p, σ, hσ, hpos, hmax, hmin⟩ := exists_top hi H
  refine ⟨p, σ, hσ, hpos, hb.add_single (by simp) fun a s hs => ?_⟩
  have hsum : ∑ a, jump (b a + single p ((Pi.single i (-σ) : Fin N → ℤ) a)) s =
      jump (H + single p (-σ)) s := by
    rw [← jump_sum, Finset.sum_add_distrib, hb.1, ← Finsupp.single_finsetSum]
    simp
  have hrule := fun a => hb.2 a s
  have hne := leftBrick_ne_rightBrick s
  obtain ⟨q, τ, hτ, hqp, hj⟩ : ∃ (q : ℤ × ℤ) (τ : ℤ), (τ = 1 ∨ τ = -1) ∧ q ≠ p ∧
      ∀ g : ℤ × ℤ →₀ ℤ, jump g s = τ * (g p - g q) := by
    rcases hs with rfl | rfl
    · exact ⟨rightBrick s, 1, Or.inl rfl, hne.symm, fun g => by simp [jump]⟩
    · exact ⟨leftBrick s, -1, Or.inr rfl, hne, fun g => by simp [jump]⟩
  have hx : ∀ a, jump (b a + single p ((Pi.single i (-σ) : Fin N → ℤ) a)) s =
      τ * (b a p - b a q) + τ * if a = i then -σ else 0 := fun a => by
    rw [hj]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hqp,
      Pi.single_apply]
    ring
  have hsgn : ∀ z : ℤ, 0 < z ∧ z.sign = 1 ∨ z = 0 ∧ z.sign = 0 ∨ z < 0 ∧ z.sign = -1 := fun z => by
    rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inr (Or.inr ⟨h, Int.sign_eq_neg_one_of_neg h⟩)
    · exact Or.inr (Or.inl ⟨h, by simp [h]⟩)
    · exact Or.inl ⟨h, Int.sign_eq_one_of_pos h⟩
  have hi' := hrule i
  have hm := hmax q
  by_cases hq : b i q = b i p
  · refine sign_rule_of_side (ρ := -(τ * σ)) ?_ (fun a => ?_) hsum a
    · rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
    · have ha := hrule a
      have hm' := hmin q hq
      rw [hx]
      rcases hsgn (jump H s) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at ha hi' <;>
        rw [hj] at ha hi' h <;> split_ifs with hai <;> (try subst hai) <;>
        rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> omega
  · refine sign_rule_of_side (ρ := τ * σ) ?_ (fun a => ?_) hsum a
    · rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
    · have ha := hrule a
      rw [hx]
      rcases hsgn (jump H s) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at ha hi' <;>
        rw [hj] at ha hi' h <;> split_ifs with hai <;> (try subst hai) <;>
        rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> omega

/-- Two families of heights are joined by a coloured foam with exponents. -/
def Joins (b : HeightFamily H N) (a : HeightFamily H' N) : Prop :=
  ∃ (F : FoamBetween (web H) (web H')) (c : Colouring N F.toFoam) (s : ℤ) (q : Fin N → Fin N → ℤ),
    F.bottomPigments c = familyColouring H b.1 ∧ F.topPigments c = familyColouring H' a.1 ∧
      HasExponents F c b.1 a.1 s q

/-- Joining foams are stacked. -/
theorem Joins.trans {b : HeightFamily H N} {m : HeightFamily H' N} {a : HeightFamily H'' N}
    (h : Joins b m) (h' : Joins m a) : Joins b a := by
  obtain ⟨F, x, s, q, hb, hm, hx⟩ := h
  obtain ⟨G, y, s', q', hm', ha, hy⟩ := h'
  obtain ⟨e₁, e₂⟩ := F.restrict_glueColouring G x y (hm.trans hm'.symm)
  refine ⟨F.stack G, F.glueColouring G x y (hm.trans hm'.symm), s + s', q + q', ?_, ?_, ?_⟩
  · rw [bottomPigments_stack, e₁, hb]
  · rw [topPigments_stack, e₂, ha]
  · exact HasExponents.stack (m := m.1) (by rwa [e₁]) (by rwa [e₂]) (by rw [e₁, hm])

/-- Families are joined when one pigment is raised or lowered by one at a brick. -/
theorem joins_single {b : HeightFamily H N} {a : HeightFamily H' N} {p : ℤ × ℤ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin N)
    (ha : ∀ x, a.1 x = b.1 x + single p ((Pi.single i ε : Fin N → ℤ) x)) : Joins b a := by
  have hH : H' = H + single p (ε * (1 : ℕ)) := by
    rw [← a.2.1, ← b.2.1, Finset.sum_congr rfl fun x _ => ha x, Finset.sum_add_distrib,
      ← Finsupp.single_finsetSum]
    simp
  obtain ⟨P, h, hP⟩ : ∃ P : Fin 6 → ℝ × ℝ, IsPolygonStep (web H) (web H') 1 P (hexCentre p) ∧
      ((P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1)) := by
    subst hH
    rcases hε with rfl | rfl
    · exact ⟨_, by simpa using isPolygonStep_raise H p one_pos, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, by simpa using isPolygonStep_lower H p one_pos, Or.inr ⟨rfl, rfl⟩⟩
  have hne : ∀ x, a.1 x p ≠ b.1 x p ↔ x = i := fun x => by
    rw [ha x]
    rcases hε with rfl | rfl <;> by_cases hx : x = i <;> simp [hx]
  obtain ⟨c, hb, hc, -⟩ := exists_step (ε := ε) h 1 (fun g u v => by
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(netFlow_add_single g p u v).1, (netFlow_add_single g p u v).2]) b a
    (by simp only [hne, Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton])
    fun x => by
      conv_lhs => rw [ha x]
      simp only [hne, Pi.single_apply]
  exact ⟨_, c, _, _, hb, hc, hasExponents_step h 1 hP hH hb hc⟩

/-- The family of the empty web. -/
theorem isHeightFamily_zero : IsHeightFamily 0 (0 : Fin N → ℤ × ℤ →₀ ℤ) :=
  ⟨by simp, fun i s => Or.inl (by simp [jump])⟩

/-- The family of the empty web is joined with itself. -/
theorem joins_zero :
    Joins (⟨0, isHeightFamily_zero⟩ : HeightFamily 0 N) ⟨0, isHeightFamily_zero⟩ := by
  obtain ⟨F, hF⟩ : ∃ F : FoamBetween (web 0) (web 0), F.numTriangles = 0 := by
    rw [web_zero]
    exact ⟨Witness.emptyBetween, rfl⟩
  have hT : IsEmpty (Fin F.numTriangles) := ⟨fun t => absurd t.isLt (by omega)⟩
  have hf : IsEmpty (Facet F.vertex) := ⟨by rintro ⟨t⟩; exact isEmptyElim t⟩
  have hE : IsEmpty (Fin (web 0).numEdges) := by
    rw [web_zero]
    exact Fin.isEmpty
  have hm : ∀ A : Finset (Fin F.numTriangles), eulerChar F.vertex A = 0 := fun A => by
    rw [Finset.eq_empty_of_isEmpty A]
    simp [eulerChar]
  refine ⟨F, ⟨fun f => isEmptyElim f, fun f => isEmptyElim f, fun s => isEmptyElim s.1⟩, 0, 0,
    funext fun e => hE.elim e, funext fun e => hE.elim e, ⟨fun _ t => isEmptyElim t, 0, fun j =>
      ⟨⟨fun t => isEmptyElim t, fun s => isEmptyElim s.1, fun s => isEmptyElim s.1⟩,
        fun e => hE.elim e, fun e => hE.elim e⟩, fun i => ?_, ?_⟩, fun i j => ?_⟩
  · simp [hm]
  · simp [hm, PlaneWeb.eulerOf]
  · simp [hm]

/-- **Every family is joined with the one of the empty web.** -/
theorem joins_empty (b : HeightFamily H N) : Joins (⟨0, isHeightFamily_zero⟩ : HeightFamily 0 N) b ∧
    Joins b (⟨0, isHeightFamily_zero⟩ : HeightFamily 0 N) := by
  suffices key : ∀ (S : Finset (ℤ × ℤ)) (n : ℕ) (H : ℤ × ℤ →₀ ℤ) (b : HeightFamily H N),
      (∀ i, ∀ q ∉ S, b.1 i q = 0) → ∑ i, ∑ q ∈ S, (b.1 i q).natAbs = n →
        Joins (⟨0, isHeightFamily_zero⟩ : HeightFamily 0 N) b ∧
          Joins b (⟨0, isHeightFamily_zero⟩ : HeightFamily 0 N) from
    key (Finset.univ.biUnion fun i => (b.1 i).support) _ H b (fun i q hq => by
      by_contra h
      exact hq (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.2 h⟩)) rfl
  intro S n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H b hS hn
    by_cases hb : b.1 = 0
    · obtain ⟨b, hb'⟩ := b
      obtain rfl : b = 0 := hb
      obtain rfl : H = 0 := by rw [← hb'.1]; simp
      exact ⟨joins_zero, joins_zero⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    obtain ⟨p, σ, hσ, hpos, h'⟩ := b.2.exists_closer hi
    have hp : p ∈ S := by
      by_contra hp
      rw [hS i p hp, mul_zero] at hpos
      exact hpos.false
    set b' : HeightFamily (H + single p (-σ)) N := ⟨_, h'⟩ with hb'
    have hlt : (b'.1 i p).natAbs < (b.1 i p).natAbs := by
      simp only [hb', Finsupp.add_apply, Finsupp.single_eq_same, Pi.single_eq_same]
      rcases hσ with rfl | rfl <;> omega
    have hle : ∀ a q, (b'.1 a q).natAbs ≤ (b.1 a q).natAbs := fun a q => by
      by_cases h : a = i ∧ q = p
      · rw [h.1, h.2]
        exact hlt.le
      · refine (congrArg Int.natAbs ?_).le
        rcases not_and_or.1 h with h | h <;> simp [hb', h]
    obtain ⟨h₁, h₂⟩ := ih _ (hn ▸ Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun q _ =>
        hle a q) ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun q _ => hle i q) ⟨p, hp, hlt⟩⟩) _ b'
      (fun a q hq => by
        have := hle a q
        rw [hS a q hq] at this
        simpa using this) rfl
    refine ⟨h₁.trans (joins_single (p := p) hσ i fun x => ?_),
      (joins_single (p := p) (ε := -σ) (by omega) i fun x => rfl).trans h₂⟩
    rw [hb']
    simp only [Pi.single_apply]
    split_ifs <;> simp

/-- Signed powers have no zeros. -/
theorem signedPower_ne_zero (s : ℤ) (q : Fin N → Fin N → ℤ) : signedPower s q ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Finset.prod_ne_zero_iff.2 fun _ hx =>
    zpow_ne_zero _ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hx).2.ne))

/-- Quotients of signed powers. -/
theorem signedPower_div (s s' : ℤ) (q q' : Fin N → Fin N → ℤ) :
    signedPower s q / signedPower s' q' = signedPower (s - s') (q - q') := by
  rw [div_eq_iff (signedPower_ne_zero _ _), ← signedPower_add, sub_add_cancel, sub_add_cancel]

/-- Signed powers have values different from zero where the variables are different. -/
theorem isSpecialUnit_signedPower {L : Type*} [Field L] {φ : MvPolynomial (Fin N) ℤ →+* L}
    (hφ : Function.Injective fun i : Fin N => φ (MvPolynomial.X i)) (s : ℤ)
    (q : Fin N → Fin N → ℤ) : IsSpecialUnit φ (signedPower s q) :=
  (IsSpecialUnit.neg_one.zpow _).mul (IsSpecialUnit.prod _ fun _ hx =>
    (isSpecialUnit_sub hφ (Finset.mem_filter.1 hx).2.ne).zpow _)

/-- The weight of a closed coloured stack is a product over its halves, also if the empty web is
given by another name.  A lower half is a signed power or zero. -/
theorem exists_halves (N : ℕ) {Γ₀ : PlaneWeb} (h : Γ₀ = PlaneWeb.empty) :
    ∃ (l : ∀ (Γ : PlaneWeb) (X : FoamBetween Γ₀ Γ), Colouring N X.toFoam → RatFunInt N)
      (u : ∀ (Γ : PlaneWeb) (Y : FoamBetween Γ Γ₀), Colouring N Y.toFoam → RatFunInt N),
      (∀ (Γ : PlaneWeb) (X : FoamBetween Γ₀ Γ) (Y : FoamBetween Γ Γ₀)
        (c : Colouring N (X.stack Y).toFoam),
          c.colourWeight = l Γ X (X.lowerColouring Y c) * u Γ Y (X.upperColouring Y c)) ∧
      (∀ (Γ Γ' : PlaneWeb) (X : FoamBetween Γ₀ Γ) (F : FoamBetween Γ Γ')
        (c : Colouring N (X.stack F).toFoam),
          l Γ' (X.stack F) c =
            l Γ X (X.lowerColouring F c) * transferWeight F (X.upperColouring F c)) ∧
      ∀ (Γ : PlaneWeb) (X : FoamBetween Γ₀ Γ) (c : Colouring N X.toFoam), l Γ X c ≠ 0 →
        ∃ s q, l Γ X c = signedPower s q := by
  subst h
  refine ⟨fun _ X => lowerWeight X, fun _ Y => upperWeight Y,
    fun _ X Y c => colourWeight_stack X Y c, fun _ _ X F c => lowerWeight_stack X F c,
    fun _ X c hc => ?_⟩
  have hw : ∀ {α : Type} [DecidableEq α] {F : Foam α} (c : Colouring N F), c.colourWeight =
      signedPower c.sign fun i j => eulerChar F.vertex (c.bichrome i j) / 2 := fun {α _ F} c => by
    rw [Colouring.colourWeight, signedPower, div_eq_mul_inv, Colouring.denominator,
      ← Finset.prod_inv_distrib]
    simp only [zpow_neg]
    rfl
  have hγ := (lowerWeight_ne_zero_iff X c).1 hc
  have h : lowerWeight X c = _ := dif_pos hγ
  rw [hw, hw, signedPower_div] at h
  exact ⟨_, _, h⟩

/-- **The gauge.**  The transfer weight of a coloured foam between brick webs is the signed power of
its exponents up to factors of the families below and above, which are signed powers. -/
theorem exists_gauge_weight (N : ℕ) : ∃ g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H N → RatFunInt N,
    (∀ H b, ∃ s q, g H b = signedPower s q) ∧ ∀ (H H' : ℤ × ℤ →₀ ℤ)
      (F : FoamBetween (web H) (web H')) (c : Colouring N F.toFoam) (b : HeightFamily H N)
      (a : HeightFamily H' N) (s : ℤ) (q : Fin N → Fin N → ℤ),
        F.bottomPigments c = familyColouring H b.1 → F.topPigments c = familyColouring H' a.1 →
          HasExponents F c b.1 a.1 s q →
            transferWeight F c = g H b * signedPower s q / g H' a := by
  obtain ⟨l, u, hclosed, hstack, hpow⟩ := exists_halves N web_zero
  have hX := fun (H : ℤ × ℤ →₀ ℤ) (b : HeightFamily H N) => (joins_empty b).1
  have hY := fun (H : ℤ × ℤ →₀ ℤ) (b : HeightFamily H N) => (joins_empty b).2
  choose X x sx qx _ hx hxe using hX
  choose Y y sy qy hy _ hye using hY
  have key : ∀ (H : ℤ × ℤ →₀ ℤ) (b : HeightFamily H N) (X' : FoamBetween (web 0) (web H))
      (x' : Colouring N X'.toFoam) (s : ℤ) (q : Fin N → Fin N → ℤ),
      X'.topPigments x' = familyColouring H b.1 → HasExponents X' x' 0 b.1 s q →
        l _ X' x' * u _ (Y H b) (y H b) = signedPower s q * signedPower (sy H b) (qy H b) :=
    fun H b X' x' s q ht he => by
      obtain ⟨e₁, e₂⟩ := X'.restrict_glueColouring (Y H b) x' (y H b) (ht.trans (hy H b).symm)
      have h := hclosed _ X' (Y H b) (X'.glueColouring (Y H b) x' (y H b) (ht.trans (hy H b).symm))
      rw [e₁, e₂] at h
      rw [← h, ← signedPower_add]
      exact HasExponents.colourWeight_eq (HasExponents.stack (m := b.1) (by rwa [e₁])
        (by rw [e₂]; exact hye H b) (by rw [e₁, ht]))
  have hne : ∀ H b, l _ (X H b) (x H b) ≠ 0 := fun H b h => by
    have := key H b (X H b) (x H b) _ _ (hx H b) (hxe H b)
    rw [h, zero_mul] at this
    exact mul_ne_zero (signedPower_ne_zero _ _) (signedPower_ne_zero _ _) this.symm
  refine ⟨fun H b => signedPower (sx H b) (qx H b) / l _ (X H b) (x H b), fun H b => ?_,
    fun H H' F c b a s q hb ha he => ?_⟩
  · obtain ⟨s, q, h⟩ := hpow _ _ _ (hne H b)
    exact ⟨_, _, by beta_reduce; rw [h, signedPower_div]⟩
  obtain ⟨e₁, e₂⟩ := (X H b).restrict_glueColouring F (x H b) c ((hx H b).trans hb.symm)
  have k₁ := key H' a ((X H b).stack F)
    ((X H b).glueColouring F (x H b) c ((hx H b).trans hb.symm)) (sx H b + s) (qx H b + q)
    (by rw [topPigments_stack, e₂, ha]) (HasExponents.stack (m := b.1) (by rw [e₁]; exact hxe H b)
      (by rwa [e₂]) (by rw [e₁, hx]))
  have k₂ := key H' a (X H' a) (x H' a) _ _ (hx H' a) (hxe H' a)
  rw [hstack, e₁, e₂, signedPower_add] at k₁
  have hu : u _ (Y H' a) (y H' a) ≠ 0 := fun h => by
    rw [h, mul_zero] at k₂
    exact mul_ne_zero (signedPower_ne_zero _ _) (signedPower_ne_zero _ _) k₂.symm
  rw [eq_div_iff (div_ne_zero (signedPower_ne_zero _ _) (hne H' a)), div_mul_eq_mul_div,
    mul_div_assoc', div_eq_div_iff (hne H' a) (hne H b)]
  refine mul_right_cancel₀ hu ?_
  linear_combination signedPower (sx H' a) (qx H' a) * k₁ -
    signedPower (sx H b) (qx H b) * signedPower s q * k₂

/-- Factors of the families between which the colour matrices of foams between brick webs are their
matrices of weights. -/
structure IsGauge (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H N → RatFunInt N) : Prop where
  /-- The factors are signed powers. -/
  exists_eq : ∀ H b, ∃ s q, g H b = signedPower s q
  /-- They turn matrices of weights into colour matrices. -/
  colourMatrix_eq : ∀ {H H' : ℤ × ℤ →₀ ℤ} {F : FoamBetween (web H) (web H')}
    {W : Matrix (HeightFamily H N) (HeightFamily H' N) (RatFunInt N)}, HasWeights F W →
      ∀ b a, colourMatrix N F (familyColouring H b.1) (familyColouring H' a.1) =
        g H b * W b a / g H' a

/-- **The gauge of the colour matrices.**  The colour matrix of a foam between brick webs is its
matrix of weights up to factors of the families. -/
theorem exists_gauge (N : ℕ) :
    ∃ g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H N → RatFunInt N, IsGauge g := by
  obtain ⟨g, hg, h⟩ := exists_gauge_weight N
  refine ⟨g, hg, fun {H H' F W} hW b a => ?_⟩
  obtain ⟨s, q, hE, hW⟩ := hW
  unfold endsSum at hW
  rw [hW, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨hb, ha⟩ := ((@Finset.mem_filter _ _ (_) _ _).1 hc).2
  rw [h H H' F c b a _ _ hb ha (hE c b a hb ha)]
  ring

variable {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H N → RatFunInt N}

/-- The factors have no zeros. -/
theorem IsGauge.ne_zero (hg : IsGauge g) (b : HeightFamily H N) : g H b ≠ 0 := by
  obtain ⟨s, q, h⟩ := hg.exists_eq H b
  exact h ▸ signedPower_ne_zero s q

/-- The factors have values different from zero where the variables are different. -/
theorem IsGauge.isSpecialUnit (hg : IsGauge g) {L : Type*} [Field L]
    {φ : MvPolynomial (Fin N) ℤ →+* L}
    (hφ : Function.Injective fun i : Fin N => φ (MvPolynomial.X i)) (b : HeightFamily H N) :
    IsSpecialUnit φ (g H b) := by
  obtain ⟨s, q, h⟩ := hg.exists_eq H b
  exact h ▸ isSpecialUnit_signedPower hφ s q

/-- A colour vector lives on the families of heights. -/
theorem sum_colourVector_mul (F : FoamBetween PlaneWeb.empty (web H))
    (f : (Fin (web H).numEdges → Finset (Fin N)) → RatFunInt N) :
    ∑ γ, colourVector N F γ * f γ =
      ∑ b : HeightFamily H N, colourVector N F (familyColouring H b.1) *
        f (familyColouring H b.1) := by
  refine (Fintype.sum_of_injective (fun b : HeightFamily H N => familyColouring H b.1)
    (fun _ _ => familyColouring_injective) _ _ (fun γ hγ => ?_) fun b => rfl).symm
  refine mul_eq_zero_of_left (colourVector_eq_zero F fun h => hγ ?_) _
  obtain ⟨b, hb⟩ := exists_familyColouring_eq h.isColouring
  exact ⟨b, hb⟩

/-- **Colour vectors through weights.**  With a gauge the colour vector of a stack is that of the
lower foam times the matrix of weights of the upper one. -/
theorem IsGauge.colourVector_stack (hg : IsGauge g) (F : FoamBetween PlaneWeb.empty (web H))
    {S : FoamBetween (web H) (web H')}
    {W : Matrix (HeightFamily H N) (HeightFamily H' N) (RatFunInt N)} (hS : HasWeights S W) :
    (fun a => colourVector N (F.stack S) (familyColouring H' a.1) * g H' a) =
      (fun b => colourVector N F (familyColouring H b.1) * g H b) ᵥ* W := by
  funext a
  refine (congrArg (· * g H' a) ((congrFun (FoamBetween.colourVector_stack F S) _).trans
    (sum_colourVector_mul F fun γ => colourMatrix N S γ (familyColouring H' a.1)))).trans ?_
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [hg.colourMatrix_eq hS b a, mul_assoc, div_mul_cancel₀ _ (hg.ne_zero a), mul_assoc]

end Brick

end GlFoam
