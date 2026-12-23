/-
Khovanov's rules for the evaluation of pre-foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovPreFoam
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The rules for the evaluation of pre-foams

Khovanov defines the evaluation of pre-foams by rules for closed surfaces, disjoint unions,
surgeries on circles inside a facet, and theta foams.

## Main definitions

* `KhovanovFoam.PreFoam.Surgery`: a surgery on a circle inside a facet.
* `KhovanovFoam.PreFoam.IsEvaluation`: the rules.

## Main results

* `KhovanovFoam.PreFoam.isEvaluation_value`: the evaluation satisfies the rules.
* `KhovanovFoam.PreFoam.IsEvaluation.eq_value`: the rules determine it.
-/

namespace KhovanovFoam

namespace PreFoam

/-- Rule (1): a pre-foam without singular circles, a closed surface with dots, evaluates to the
product of the values of its components. -/
theorem value_of_isEmpty (P : PreFoam) [IsEmpty P.Circle] :
    P.value = ∏ f, surfaceValue (P.genus f) (P.dots f) := by
  simp [value, cutDots]

/-- The disjoint union of two pre-foams. -/
def union (P Q : PreFoam) : PreFoam where
  Facet := P.Facet ⊕ Q.Facet
  Circle := P.Circle ⊕ Q.Circle
  genus := Sum.elim P.genus Q.genus
  dots := Sum.elim P.dots Q.dots
  annulus := Sum.elim (fun C i => .inl (P.annulus C i)) fun C i => .inr (Q.annulus C i)

/-- Rule (2): the evaluation is multiplicative under disjoint unions. -/
theorem value_union (P Q : PreFoam) : (P.union Q).value = P.value * Q.value := by
  classical
  let eF : (P.union Q).Facet ≃ P.Facet ⊕ Q.Facet := Equiv.refl _
  let eC : (P.union Q).Circle ≃ P.Circle ⊕ Q.Circle := Equiv.refl _
  have hC : ∀ g : P.Circle ⊕ Q.Circle → ℤ, ∏ C, g (eC C) =
      (∏ C, g (.inl C)) * ∏ C, g (.inr C) := fun g => by
    rw [← Fintype.prod_sum_type, eC.prod_comp]
  have hF : ∀ g : P.Facet ⊕ Q.Facet → ℤ, ∏ f, g (eF f) =
      (∏ f, g (.inl f)) * ∏ f, g (.inr f) := fun g => by
    rw [← Fintype.prod_sum_type, eF.prod_comp]
  have hcut : ∀ (n : (P.union Q).Circle → Fin 3 → Fin 3) (f : (P.union Q).Facet),
      (P.union Q).cutDots n f = Sum.elim (P.cutDots fun C => n (eC.symm (.inl C)))
        (Q.cutDots fun C => n (eC.symm (.inr C))) (eF f) := by
    intro n f
    have hS : ∀ g : P.Circle ⊕ Q.Circle → ℕ, ∑ C, g (eC C) =
        (∑ C, g (.inl C)) + ∑ C, g (.inr C) := fun g => by
      rw [← Fintype.sum_sum_type, eC.sum_comp]
    refine (hS fun C => ∑ i, if (P.union Q).annulus C i = f then 2 - (n C i : ℕ) else 0).trans ?_
    rcases f with f | f
    · simp only [union, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq, if_false,
        Finset.sum_const_zero, add_zero]
      rfl
    · simp only [union, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, if_false,
        Finset.sum_const_zero, zero_add]
      rfl
  rw [value, value, value, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.arrowCongr eC (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow P.Circle Q.Circle (Fin 3 → Fin 3))) _ _ fun n => ?_
  let u : P.Facet ⊕ Q.Facet → ℤ := fun f => surfaceValue (Sum.elim P.genus Q.genus f)
    (Sum.elim P.dots Q.dots f + Sum.elim (P.cutDots fun C => n (eC.symm (.inl C)))
      (Q.cutDots fun C => n (eC.symm (.inr C))) f)
  refine (congrArg₂ (· * ·) (hC fun C => -thetaValue fun i => n (eC.symm C) i)
    ((Finset.prod_congr rfl fun f _ => by rw [hcut]; rfl).trans (hF u))).trans ?_
  exact mul_mul_mul_comm _ _ _ _

/-- The theta foam whose discs carry `n 0`, `n 1` and `n 2` dots, in their cyclic order. -/
def theta (n : Fin 3 → ℕ) : PreFoam where
  Facet := Fin 3
  Circle := Unit
  genus _ := 0
  dots := n
  annulus _ i := i

/-- Rule (4): the values of the theta foams. -/
theorem value_theta (n : Fin 3 → ℕ) : (theta n).value = thetaValue n := by
  classical
  let eF : (theta n).Facet ≃ Fin 3 := Equiv.refl _
  let eC : (theta n).Circle ≃ Unit := Equiv.refl _
  have hcut : ∀ (m : (theta n).Circle → Fin 3 → Fin 3) (f : (theta n).Facet),
      (theta n).cutDots m f = 2 - (m (eC.symm ()) (eF f) : ℕ) := by
    intro m f
    have hS : ∀ g : Unit → ℕ, ∑ C, g (eC C) = g () := fun g => by
      rw [eC.sum_comp]
      simp
    refine (hS fun C => ∑ i, if (theta n).annulus C i = f then 2 - (m C i : ℕ) else 0).trans ?_
    exact Finset.sum_eq_single (eF f) (fun i _ hi => if_neg hi) (by simp) |>.trans (if_pos rfl)
  have hsum : (theta n).value = ∑ m : Fin 3 → Fin 3, (-thetaValue fun i => m i) *
      ∏ i, surfaceValue 0 (n i + (2 - (m i : ℕ))) := by
    refine Fintype.sum_equiv ((Equiv.arrowCongr eC (Equiv.refl _)).trans (Equiv.funUnique Unit _))
      _ _ fun m => ?_
    refine congrArg₂ (· * ·) ?_ ?_
    · refine (Fintype.prod_equiv eC _ (fun _ => -thetaValue fun i => m (eC.symm ()) i)
        fun _ => rfl).trans ?_
      simp
    · exact Fintype.prod_equiv eF _ _ fun f => by rw [hcut]; rfl
  have hsurf : ∀ (a : ℕ) (b : Fin 3), surfaceValue 0 (a + (2 - (b : ℕ))) =
      if (b : ℕ) = a then -1 else 0 := by
    intro a b
    have hb := b.isLt
    simp only [surfaceValue, true_and, zero_ne_one, false_and, if_false]
    exact if_congr (by omega) rfl rfl
  rw [hsum]
  simp only [hsurf, Fin.prod_univ_three]
  by_cases hn : ∀ i, n i < 3
  · rw [Finset.sum_eq_single fun i => ⟨n i, hn i⟩]
    · simp
    · intro m _ hm
      obtain ⟨i, hi⟩ : ∃ i, (m i : ℕ) ≠ n i := by
        by_contra hcon
        push Not at hcon
        exact hm (funext fun i => Fin.ext (hcon i))
      fin_cases i <;> simp_all
    · simp
  · push Not at hn
    obtain ⟨i, hi⟩ := hn
    have h0 : thetaValue n = 0 := by
      have key : ∀ a : Fin 3 → ℕ, (∀ i, a i < 3) → n ≠ a := fun a ha e => by
        have := ha i
        rw [← e] at this
        omega
      rw [thetaValue, if_neg, if_neg]
      · rintro (e | e | e) <;> exact key _ (by decide) e
      · rintro (e | e | e) <;> exact key _ (by decide) e
    rw [h0]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm : (m i : ℕ) ≠ n i := by
      have := (m i).isLt
      omega
    fin_cases i <;> simp_all

/-- A pre-foam with `a` more dots on the facet `f` and `b` more on the facet `g`. -/
noncomputable def addDots (P : PreFoam) (f g : P.Facet) (a b : ℕ) : PreFoam where
  Facet := P.Facet
  Circle := P.Circle
  genus := P.genus
  dots h := open Classical in P.dots h + (if h = f then a else 0) + if h = g then b else 0
  annulus := P.annulus

/-- The pre-foam `Q` arises from `P` by surgery on a circle inside a facet: the facet is cut along
the circle, and the two boundary circles that arise are filled with discs.  When the circle
separates the facet, two facets arise, which share its genus, dots and annuli; otherwise the genus
drops by one. -/
structure Surgery (P Q : PreFoam) where
  /-- The facet of `P` from which a facet of `Q` comes. -/
  facet : Q.Facet → P.Facet
  /-- The singular circles stay. -/
  circle : Q.Circle ≃ P.Circle
  /-- The facet with the first disc. -/
  fst : Q.Facet
  /-- The facet with the second disc. -/
  snd : Q.Facet
  surjective : Function.Surjective facet
  /-- The annuli stay. -/
  annulus_eq : ∀ C i, facet (Q.annulus C i) = P.annulus (circle C) i
  /-- The facets with the two discs come from one facet. -/
  facet_snd : facet snd = facet fst
  /-- Other facets stay apart. -/
  eq_of_facet_eq : ∀ f g, facet f = facet g → f = g ∨ f = fst ∧ g = snd ∨ f = snd ∧ g = fst
  /-- Other facets keep their genus and their dots. -/
  other : ∀ f, f ≠ fst → f ≠ snd → P.genus (facet f) = Q.genus f ∧ P.dots (facet f) = Q.dots f
  /-- A circle that does not separate its facet. -/
  handle : fst = snd → P.genus (facet fst) = Q.genus fst + 1 ∧ P.dots (facet fst) = Q.dots fst
  /-- A circle that separates its facet. -/
  neck : fst ≠ snd → P.genus (facet fst) = Q.genus fst + Q.genus snd ∧
    P.dots (facet fst) = Q.dots fst + Q.dots snd

theorem surfaceValue_neck (g g' d d' : ℕ) : -surfaceValue (g + g') (d + d') =
    surfaceValue g d * surfaceValue g' (d' + 2) +
      surfaceValue g (d + 1) * surfaceValue g' (d' + 1) +
        surfaceValue g (d + 2) * surfaceValue g' d' := by
  unfold surfaceValue
  rcases g with _ | _ | g <;> rcases g' with _ | _ | g' <;> rcases d with _ | _ | _ | d <;>
    rcases d' with _ | _ | _ | d' <;> simp <;> omega

theorem surfaceValue_handle (g d : ℕ) :
    -surfaceValue (g + 1) d = 3 * surfaceValue g (d + 2) := by
  unfold surfaceValue
  rcases g with _ | _ | g <;> rcases d with _ | d <;> simp

namespace Surgery

variable {P Q : PreFoam} (e : Surgery P Q)

open Classical in
/-- The dots that the facets of `P` receive when the boundary circles are cut off. -/
theorem cutDots_eq (n : Q.Circle → Fin 3 → Fin 3) (f : P.Facet) :
    P.cutDots (fun C => n (e.circle.symm C)) f = ∑ g with e.facet g = f, Q.cutDots n g := by
  unfold cutDots
  rw [← e.circle.sum_comp]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Equiv.symm_apply_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
    true_and, e.annulus_eq]

open Classical in
/-- A product over the facets of `P`, apart from the one that is cut. -/
theorem prod_other (u : P.Facet → ℤ) : ∏ f ∈ Finset.univ.erase (e.facet e.fst), u f =
    ∏ g ∈ (Finset.univ.erase e.fst).erase e.snd, u (e.facet g) := by
  symm
  refine Finset.prod_bij (fun g _ => e.facet g) (fun g hg => ?_) (fun g hg g' hg' he => ?_)
    (fun f hf => ?_) fun _ _ => rfl
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hg ⊢
    intro he
    rcases e.eq_of_facet_eq _ _ he with h | h | h
    · exact hg.2 h
    · exact hg.2 h.1
    · exact hg.1 h.1
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hg hg'
    rcases e.eq_of_facet_eq _ _ he with h | h | h
    · exact h
    · exact absurd h.1 hg.2
    · exact absurd h.1 hg.1
  · obtain ⟨g, rfl⟩ := e.surjective f
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hf ⊢
    exact ⟨g, ⟨fun h => hf (by rw [h, e.facet_snd]), fun h => hf (by rw [h])⟩, rfl⟩

open Classical in
theorem cutDots_facet (n : Q.Circle → Fin 3 → Fin 3) {f : Q.Facet} (h : f ≠ e.fst)
    (h' : f ≠ e.snd) :
    P.cutDots (fun C => n (e.circle.symm C)) (e.facet f) = Q.cutDots n f := by
  rw [e.cutDots_eq]
  refine Finset.sum_eq_single_of_mem f (by simp) fun g hg hgf => absurd ?_ hgf
  rcases e.eq_of_facet_eq g f (by simpa using hg) with h₁ | h₁ | h₁
  · exact h₁
  · exact absurd h₁.2 h'
  · exact absurd h₁.2 h

open Classical in
theorem filter_facet_fst :
    Finset.univ.filter (fun g => e.facet g = e.facet e.fst) = {e.fst, e.snd} := by
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h => ?_, ?_⟩
  · rcases e.eq_of_facet_eq _ _ h with h₁ | h₁ | h₁
    exacts [.inl h₁, .inl h₁.1, .inr h₁.1]
  · rintro (rfl | rfl)
    exacts [rfl, e.facet_snd]

open Classical in
/-- A product over the facets of the pre-foam with more dots on the two discs. -/
theorem prod_addDots (n : Q.Circle → Fin 3 → Fin 3) (a b : ℕ) :
    ∏ f, surfaceValue (Q.genus f) ((Q.addDots e.fst e.snd a b).dots f + Q.cutDots n f) =
      (if e.fst = e.snd then
        surfaceValue (Q.genus e.fst) (Q.dots e.fst + Q.cutDots n e.fst + (a + b))
      else surfaceValue (Q.genus e.fst) (Q.dots e.fst + Q.cutDots n e.fst + a) *
        surfaceValue (Q.genus e.snd) (Q.dots e.snd + Q.cutDots n e.snd + b)) *
      ∏ f ∈ (Finset.univ.erase e.fst).erase e.snd,
        surfaceValue (Q.genus f) (Q.dots f + Q.cutDots n f) := by
  have hR : ∏ f ∈ (Finset.univ.erase e.fst).erase e.snd,
      surfaceValue (Q.genus f) ((Q.addDots e.fst e.snd a b).dots f + Q.cutDots n f) =
      ∏ f ∈ (Finset.univ.erase e.fst).erase e.snd,
        surfaceValue (Q.genus f) (Q.dots f + Q.cutDots n f) := by
    refine Finset.prod_congr rfl fun f hf => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hf
    simp [addDots, hf.1, hf.2]
  rw [← hR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ e.fst)]
  split_ifs with h
  · rw [← h, Finset.erase_idem]
    congr 2
    simp only [addDots, if_true]
    omega
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm h, Finset.mem_univ e.snd⟩),
      ← mul_assoc]
    congr 2 <;> congr 1 <;> simp only [addDots, if_true, h, Ne.symm h, if_false] <;> omega

open Classical in
/-- The surgery formula for the facets, when the numbers of dots are given. -/
theorem neg_prod (n : Q.Circle → Fin 3 → Fin 3) :
    -∏ f, surfaceValue (P.genus f) (P.dots f + P.cutDots (fun C => n (e.circle.symm C)) f) =
      ∏ f, surfaceValue (Q.genus f) ((Q.addDots e.fst e.snd 0 2).dots f + Q.cutDots n f) +
      ∏ f, surfaceValue (Q.genus f) ((Q.addDots e.fst e.snd 1 1).dots f + Q.cutDots n f) +
      ∏ f, surfaceValue (Q.genus f) ((Q.addDots e.fst e.snd 2 0).dots f + Q.cutDots n f) := by
  have hR : ∏ f ∈ Finset.univ.erase (e.facet e.fst),
      surfaceValue (P.genus f) (P.dots f + P.cutDots (fun C => n (e.circle.symm C)) f) =
      ∏ f ∈ (Finset.univ.erase e.fst).erase e.snd,
        surfaceValue (Q.genus f) (Q.dots f + Q.cutDots n f) := by
    rw [e.prod_other]
    refine Finset.prod_congr rfl fun f hf => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hf
    rw [e.cutDots_facet n hf.2 hf.1, (e.other f hf.2 hf.1).1, (e.other f hf.2 hf.1).2]
  rw [e.prod_addDots, e.prod_addDots, e.prod_addDots, ← add_mul, ← add_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (e.facet e.fst)), hR, ← neg_mul,
    e.cutDots_eq, e.filter_facet_fst]
  congr 1
  split_ifs with h
  · rw [← h, Finset.pair_eq_singleton, Finset.sum_singleton, (e.handle h).1, (e.handle h).2,
      surfaceValue_handle]
    ring
  · rw [Finset.sum_pair h, (e.neck h).1, (e.neck h).2, add_add_add_comm, surfaceValue_neck,
      add_zero, add_zero]

/-- Rule (3): the evaluation of a pre-foam is minus the sum of those of the three pre-foams that
arise by surgery on a circle in a facet, with two more dots on the two discs. -/
theorem neg_value :
    -P.value = (Q.addDots e.fst e.snd 0 2).value + (Q.addDots e.fst e.snd 1 1).value +
      (Q.addDots e.fst e.snd 2 0).value := by
  classical
  have hP : P.value = ∑ n : Q.Circle → Fin 3 → Fin 3, (∏ C, -thetaValue fun i => n C i) *
      ∏ f, surfaceValue (P.genus f) (P.dots f + P.cutDots (fun C => n (e.circle.symm C)) f) := by
    refine (Fintype.sum_equiv (Equiv.arrowCongr e.circle (Equiv.refl _)) _ _ fun n => ?_).symm
    refine congrArg₂ (· * ·) ?_ rfl
    exact Fintype.prod_equiv e.circle _ _ fun C => by
      rw [Equiv.arrowCongr_apply]
      simp
  have hQ : ∀ a b, (Q.addDots e.fst e.snd a b).value = ∑ n : Q.Circle → Fin 3 → Fin 3,
      (∏ C, -thetaValue fun i => n C i) * ∏ f, surfaceValue (Q.genus f)
        ((Q.addDots e.fst e.snd a b).dots f + Q.cutDots n f) := fun a b => rfl
  rw [hP, hQ, hQ, hQ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_neg, e.neg_prod, mul_add, mul_add]

end Surgery

/-- An isomorphism of pre-foams. -/
structure Iso (P Q : PreFoam) where
  /-- The bijection of the facets. -/
  facet : P.Facet ≃ Q.Facet
  /-- The bijection of the singular circles. -/
  circle : P.Circle ≃ Q.Circle
  genus_facet : ∀ f, Q.genus (facet f) = P.genus f
  dots_facet : ∀ f, Q.dots (facet f) = P.dots f
  annulus_circle : ∀ C i, Q.annulus (circle C) i = facet (P.annulus C i)

/-- Isomorphic pre-foams have the same evaluation. -/
theorem Iso.value_eq {P Q : PreFoam} (e : Iso P Q) : P.value = Q.value := by
  classical
  refine Fintype.sum_equiv (Equiv.arrowCongr e.circle (Equiv.refl _)) _ _ fun n =>
    congrArg₂ (· * ·) (Fintype.prod_equiv e.circle _ _ fun C => by simp [Equiv.arrowCongr_apply])
      (Fintype.prod_equiv e.facet _ _ fun f => ?_)
  rw [e.genus_facet, e.dots_facet]
  congr 2
  refine Fintype.sum_equiv e.circle _ _ fun C => Finset.sum_congr rfl fun i _ => ?_
  rw [e.annulus_circle, e.facet.injective.eq_iff]
  simp [Equiv.arrowCongr_apply]

/-- Khovanov's rules for the evaluation of pre-foams. -/
structure IsEvaluation (F : PreFoam → ℤ) : Prop where
  eq_of_iso : ∀ {P Q : PreFoam}, Iso P Q → F P = F Q
  of_isEmpty : ∀ (P : PreFoam) [IsEmpty P.Circle],
    F P = ∏ f, surfaceValue (P.genus f) (P.dots f)
  union : ∀ P Q : PreFoam, F (P.union Q) = F P * F Q
  surgery : ∀ {P Q : PreFoam} (e : Surgery P Q), -F P = F (Q.addDots e.fst e.snd 0 2) +
    F (Q.addDots e.fst e.snd 1 1) + F (Q.addDots e.fst e.snd 2 0)
  theta : ∀ n, F (theta n) = thetaValue n

/-- The evaluation satisfies the rules. -/
theorem isEvaluation_value : IsEvaluation value where
  eq_of_iso e := e.value_eq
  of_isEmpty P _ := P.value_of_isEmpty
  union := value_union
  surgery e := e.neg_value
  theta := value_theta

/-- The `i`-th annulus at the singular circle `C` lies in a disc. -/
def IsCap (P : PreFoam) (x : P.Circle × Fin 3) : Prop :=
  P.genus (P.annulus x.1 x.2) = 0 ∧ ∀ y : P.Circle × Fin 3,
    P.annulus y.1 y.2 = P.annulus x.1 x.2 → y = x

open Classical in
/-- The facets that meet at the singular circles after the annulus `x` is cut off. -/
noncomputable def cutAnnulus (P : PreFoam) (x y : P.Circle × Fin 3) : Option P.Facet :=
  if y = x then none else some (P.annulus y.1 y.2)

/-- The pre-foam in which the annulus `x` is cut off from its facet. -/
noncomputable def cutOff (P : PreFoam) (x : P.Circle × Fin 3) : PreFoam where
  Facet := Option P.Facet
  Circle := P.Circle
  genus f := f.elim 0 P.genus
  dots f := f.elim 0 P.dots
  annulus C i := P.cutAnnulus x (C, i)

/-- The surgery on the circle parallel to a boundary circle of a facet. -/
noncomputable def surgeryCutOff (P : PreFoam) (x : P.Circle × Fin 3) : Surgery P (P.cutOff x) where
  facet f := f.getD (P.annulus x.1 x.2)
  circle := Equiv.refl _
  fst := some (P.annulus x.1 x.2)
  snd := none
  surjective f := ⟨some f, rfl⟩
  annulus_eq C i := by
    change (P.cutAnnulus x (C, i)).getD _ = P.annulus C i
    unfold cutAnnulus
    split_ifs with h
    · rw [← h]
      rfl
    · rfl
  facet_snd := rfl
  eq_of_facet_eq f g h := by
    rcases f with _ | f <;> rcases g with _ | g
    exacts [.inl rfl, .inr (.inr ⟨rfl, congrArg some h.symm⟩),
      .inr (.inl ⟨congrArg some h, rfl⟩), .inl (congrArg some h)]
  other f h h' := by
    rcases f with _ | f
    · exact absurd rfl h'
    · exact ⟨rfl, rfl⟩
  handle h := by cases h
  neck _ := ⟨rfl, rfl⟩

theorem isCap_cutOff {P : PreFoam} {x y : P.Circle × Fin 3} (h : y ≠ x → P.IsCap y) :
    (P.cutOff x).IsCap y := by
  change (P.cutAnnulus x y).elim 0 P.genus = 0 ∧
    ∀ z : P.Circle × Fin 3, P.cutAnnulus x z = P.cutAnnulus x y → z = y
  unfold cutAnnulus
  split_ifs with hy
  · refine ⟨rfl, fun z hz => ?_⟩
    split_ifs at hz with hz'
    rw [hz', hy]
  · refine ⟨(h hy).1, fun z hz => ?_⟩
    split_ifs at hz
    exact (h hy).2 z (Option.some_injective _ hz)

/-- What remains of a pre-foam all of whose annuli lie in discs when the theta foam at a singular
circle is taken away. -/
def removeTheta (P : PreFoam) (h : ∀ x, P.IsCap x) (C : P.Circle) : PreFoam where
  Facet := {f // ∀ i, P.annulus C i ≠ f}
  Circle := {C' // C' ≠ C}
  genus f := P.genus f
  dots f := P.dots f
  annulus C' i :=
    ⟨P.annulus C' i, fun j e => C'.2 (congrArg Prod.fst ((h (C, j)).2 (C'.1, i) e.symm))⟩

/-- A pre-foam all of whose annuli lie in discs splits off a theta foam. -/
noncomputable def isoRemoveTheta (P : PreFoam) (h : ∀ x, P.IsCap x) (C : P.Circle) :
    Iso ((PreFoam.theta fun i => P.dots (P.annulus C i)).union (P.removeTheta h C)) P where
  facet := Equiv.ofBijective (Sum.elim (P.annulus C) Subtype.val) <| by
    refine ⟨Function.Injective.sumElim (fun i j e => ?_) Subtype.val_injective fun i f => f.2 i,
      fun f => ?_⟩
    · exact congrArg Prod.snd ((h (C, j)).2 (C, i) e)
    · by_cases hf : ∃ i, P.annulus C i = f
      · exact ⟨.inl hf.choose, hf.choose_spec⟩
      · exact ⟨.inr ⟨f, not_exists.1 hf⟩, rfl⟩
  circle := Equiv.ofBijective (Sum.elim (fun _ => C) Subtype.val) <| by
    refine ⟨Function.Injective.sumElim (fun _ _ _ => rfl) Subtype.val_injective
      fun _ C' => C'.2.symm, fun C' => ?_⟩
    by_cases hC : C' = C
    · exact ⟨.inl (), hC.symm⟩
    · exact ⟨.inr ⟨C', hC⟩, rfl⟩
  genus_facet f := by
    rcases f with i | f
    · exact (h (C, i)).1
    · rfl
  dots_facet f := by
    rcases f with i | f <;> rfl
  annulus_circle C' i := by
    rcases C' with C' | C' <;> rfl

/-- The rules determine the evaluation. -/
theorem IsEvaluation.eq_value {F : PreFoam → ℤ} (hF : IsEvaluation F) : F = value := by
  suffices h : ∀ m (P : PreFoam), {x | ¬ P.IsCap x}.ncard = m → F P = P.value from
    funext fun P => h _ P rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P hm
  by_cases h : ∀ x, P.IsCap x
  · clear hm ih
    suffices H : ∀ m (P : PreFoam), (∀ x, P.IsCap x) → Nat.card P.Circle = m → F P = P.value from
      H _ P h rfl
    clear h P m
    intro m
    induction m with
    | zero =>
      intro P h hP
      have : IsEmpty P.Circle :=
        (Nat.card_eq_zero.1 hP).resolve_right fun h => h.not_finite inferInstance
      rw [hF.of_isEmpty, P.value_of_isEmpty]
    | succ m ih =>
      intro P h hP
      obtain ⟨C⟩ : Nonempty P.Circle := (Nat.card_pos_iff.1 (by omega)).1
      rw [← hF.eq_of_iso (P.isoRemoveTheta h C), ← (P.isoRemoveTheta h C).value_eq, hF.union,
        value_union, hF.theta, value_theta, ih]
      · refine fun x => ⟨(h (x.1.1, x.2)).1, fun y hy => ?_⟩
        have hyx := (h (x.1.1, x.2)).2 (y.1.1, y.2) (congrArg Subtype.val hy)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hyx)) (congrArg Prod.snd hyx :)
      · classical
        have hC : Nat.card (Option {C' // C' ≠ C}) = m + 1 :=
          (Nat.card_congr (Equiv.optionSubtypeNe C)).trans hP
        rw [Finite.card_option] at hC
        exact Nat.succ_injective hC
  · push Not at h
    obtain ⟨x, hx⟩ := h
    have key : ∀ a b, F ((P.cutOff x).addDots (P.surgeryCutOff x).fst (P.surgeryCutOff x).snd a b) =
        ((P.cutOff x).addDots (P.surgeryCutOff x).fst (P.surgeryCutOff x).snd a b).value := by
      intro a b
      refine ih _ ?_ _ rfl
      rw [← hm]
      exact Set.ncard_lt_ncard ⟨fun y hy hcap => hy (isCap_cutOff fun _ => hcap),
        fun hsub => hsub hx (isCap_cutOff fun h => absurd rfl h)⟩
    rw [← neg_inj, hF.surgery (P.surgeryCutOff x), (P.surgeryCutOff x).neg_value, key, key, key]

end PreFoam

end KhovanovFoam
