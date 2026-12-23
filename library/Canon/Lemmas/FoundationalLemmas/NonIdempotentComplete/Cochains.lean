import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin

/-!
# Cochains on a simplex with values in maps of differential modules over two elements

A differential module is a vector space `V` over the field with two elements with an endomorphism
`d` of square zero.  A cochain on a finite linearly ordered set with values in the linear maps
`V → W` assigns a map to every subset.  The differential adds the differentials of `V` and `W` to
the sum over the faces of a subset, the product cuts a subset at each of its members, and a
monotone map pulls a cochain back, to zero on the subsets on which it is not injective.  With
these operations the cochains form a differential graded category, up to signs, which vanish over
two elements.

## Main results

* `FoundationalLemmas.DifferentialModules.total_cut`: the Leibniz rule.
* `FoundationalLemmas.DifferentialModules.cut_assoc`: the product is associative.
* `FoundationalLemmas.DifferentialModules.total_pull`, `pull_cut`: pulling back commutes with the
  differential and the product.
* `FoundationalLemmas.DifferentialModules.total_total`: the differential squares to zero.
-/

noncomputable section

namespace FoundationalLemmas.DifferentialModules

/-- A finite-dimensional vector space over two elements of even dimension with a differential. -/
structure EvenModule where
  /-- The underlying space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module (ZMod 2) carrier]
  [finiteDimensional : FiniteDimensional (ZMod 2) carrier]
  /-- The differential. -/
  d : carrier →ₗ[ZMod 2] carrier
  /-- The differential squares to zero. -/
  d_comp_d : d ∘ₗ d = 0
  /-- The dimension is even. -/
  even_finrank : Even (Module.finrank (ZMod 2) carrier)

attribute [local instance] EvenModule.addCommGroup EvenModule.module
  EvenModule.finiteDimensional

/-- Composition is additive in the map that comes second. -/
theorem sum_comp {ι : Type*} {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] (s : Finset ι)
    (f : ι → (V →ₗ[ZMod 2] W)) (g : U →ₗ[ZMod 2] V) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g := by
  ext x
  simp

/-- Composition is additive in the map that comes first. -/
theorem comp_sum {ι : Type*} {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W] (s : Finset ι)
    (f : ι → (U →ₗ[ZMod 2] V)) (g : V →ₗ[ZMod 2] W) :
    g ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ₗ f i := by
  ext x
  simp

variable {α β γ : Type} [LinearOrder α] [LinearOrder β] [LinearOrder γ] {W X Y Z : EvenModule}

/-- A cochain on `α` with values in linear maps. -/
abbrev Cochain (α : Type) (X Y : EvenModule) : Type :=
  Finset α → (X.carrier →ₗ[ZMod 2] Y.carrier)

/-- The differential of a cochain. -/
def total (a : Cochain α X Y) : Cochain α X Y := fun S =>
  Y.d ∘ₗ a S + a S ∘ₗ X.d + ∑ j ∈ S, a (S.erase j)

/-- The product of cochains: a subset is cut at each of its members. -/
def cut (b : Cochain α Y Z) (a : Cochain α X Y) : Cochain α X Z := fun S =>
  ∑ p ∈ S, b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p ≤ ·))

/-- A linear map as a cochain on the points. -/
def atPoints (f : X.carrier →ₗ[ZMod 2] Y.carrier) : Cochain α X Y := fun S =>
  if S.card = 1 then f else 0

/-- A cochain pulled back along a map. -/
def pull (θ : α → β) (a : Cochain β X Y) : Cochain α X Y := fun S =>
  if (S.image θ).card = S.card then a (S.image θ) else 0

/-- **The differential squares to zero.** -/
theorem total_total (a : Cochain α X Y) (S : Finset α) : total (total a) S = 0 := by
  have hX : ∀ m : X.carrier →ₗ[ZMod 2] Y.carrier, (m ∘ₗ X.d) ∘ₗ X.d = 0 := fun m => by
    rw [LinearMap.comp_assoc, X.d_comp_d, LinearMap.comp_zero]
  have hY : ∀ m : X.carrier →ₗ[ZMod 2] Y.carrier, Y.d ∘ₗ Y.d ∘ₗ m = 0 := fun m => by
    rw [← LinearMap.comp_assoc, Y.d_comp_d, LinearMap.zero_comp]
  have hsum : ∑ j ∈ S, ∑ i ∈ S.erase j, a ((S.erase j).erase i) = 0 := by
    rw [Finset.sum_sigma']
    refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ?_) (fun p hp _ h => ?_)
      (fun p hp => ?_) fun p _ => rfl
    · rw [Finset.erase_right_comm]
      exact ZModModule.add_self _
    · simp only [Finset.mem_sigma, Finset.mem_erase] at hp
      exact hp.2.1 (congrArg Sigma.fst h)
    · simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
  simp only [total, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc,
    Finset.sum_add_distrib, hsum, hY, X.d_comp_d, LinearMap.comp_zero]
  simp only [comp_sum, sum_comp]
  abel_nf
  simp [two_smul, ZModModule.add_self]

/-- Cutting before and after each member, the two sums differ by the two extreme cuts. -/
theorem sum_cuts {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (S : Finset α)
    (F : Finset α → Finset α → M) :
    ∑ p ∈ S, (F (S.filter (· < p)) (S.filter (p ≤ ·)) +
        F (S.filter (· ≤ p)) (S.filter (p < ·))) = F ∅ S + F S ∅ := by
  induction S using Finset.induction_on_max generalizing F with
  | empty => simp [ZModModule.add_self]
  | insert m T hm ih =>
    have hmT : m ∉ T := fun h => lt_irrefl m (hm m h)
    have e₁ : (insert m T).filter (· < m) = T := by
      rw [Finset.filter_insert, if_neg (lt_irrefl m)]
      exact Finset.filter_true_of_mem hm
    have e₂ : (insert m T).filter (m ≤ ·) = {m} := by
      rw [Finset.filter_insert, if_pos le_rfl,
        Finset.filter_false_of_mem fun x hx => (hm x hx).not_ge]
      simp
    have e₃ : (insert m T).filter (· ≤ m) = insert m T := Finset.filter_true_of_mem fun x hx =>
      (Finset.mem_insert.1 hx).elim le_of_eq fun h => (hm x h).le
    have e₄ : (insert m T).filter (m < ·) = ∅ := Finset.filter_false_of_mem fun x hx =>
      (Finset.mem_insert.1 hx).elim (fun h => h ▸ lt_irrefl m) fun h => (hm x h).not_gt
    rw [Finset.sum_insert hmT, e₁, e₂, e₃, e₄]
    have hstep : ∀ p ∈ T,
        F ((insert m T).filter (· < p)) ((insert m T).filter (p ≤ ·)) +
          F ((insert m T).filter (· ≤ p)) ((insert m T).filter (p < ·)) =
        F (T.filter (· < p)) (insert m (T.filter (p ≤ ·))) +
          F (T.filter (· ≤ p)) (insert m (T.filter (p < ·))) := fun p hp => by
      simp only [Finset.filter_insert, if_neg (hm p hp).not_gt, if_neg (hm p hp).not_ge,
        if_pos (hm p hp), if_pos (hm p hp).le]
    rw [Finset.sum_congr rfl hstep, ih fun L R => F L (insert m R)]
    rw [show (insert m ∅ : Finset α) = {m} by simp]
    abel_nf
    simp [two_smul, ZModModule.add_self]

/-- **The Leibniz rule.** -/
theorem total_cut (b : Cochain α Y Z) (a : Cochain α X Y) (hb : b ∅ = 0) (ha : a ∅ = 0)
    (S : Finset α) : total (cut b a) S = cut (total b) a S + cut b (total a) S := by
  have hsplit : ∀ p ∈ S, (S.filter (· ≤ p)) = insert p (S.filter (· < p)) ∧
      (S.filter (p ≤ ·)) = insert p (S.filter (p < ·)) := fun p hp => by
    constructor <;> ext x <;> simp only [Finset.mem_insert, Finset.mem_filter]
    · exact ⟨fun h => (eq_or_lt_of_le h.2).imp id fun h' => ⟨h.1, h'⟩,
        fun h => h.elim (fun e => ⟨e ▸ hp, e.le⟩) fun h' => ⟨h'.1, h'.2.le⟩⟩
    · exact ⟨fun h => (eq_or_lt_of_le h.2).imp Eq.symm fun h' => ⟨h.1, h'⟩,
        fun h => h.elim (fun e => ⟨e ▸ hp, e.ge⟩) fun h' => ⟨h'.1, h'.2.le⟩⟩
  have hlow : ∀ p ∈ S, (∑ j ∈ S.filter (· ≤ p), b ((S.filter (· ≤ p)).erase j)) ∘ₗ
      a (S.filter (p ≤ ·)) = b (S.filter (· < p)) ∘ₗ a (S.filter (p ≤ ·)) +
        ∑ j ∈ S.filter (· < p), b ((S.erase j).filter (· ≤ p)) ∘ₗ
          a ((S.erase j).filter (p ≤ ·)) := fun p hp => by
    have hmem : p ∉ S.filter (· < p) := by simp
    rw [sum_comp, (hsplit p hp).1, Finset.sum_insert hmem, Finset.erase_insert hmem,
      ← (hsplit p hp).1]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem (s := S.filter (p ≤ ·))
      (fun h => ((Finset.mem_filter.1 hj).2).not_ge (Finset.mem_filter.1 h).2)]
  have hhigh : ∀ p ∈ S, b (S.filter (· ≤ p)) ∘ₗ
      (∑ j ∈ S.filter (p ≤ ·), a ((S.filter (p ≤ ·)).erase j)) =
        b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p < ·)) +
          ∑ j ∈ S.filter (p < ·), b ((S.erase j).filter (· ≤ p)) ∘ₗ
            a ((S.erase j).filter (p ≤ ·)) := fun p hp => by
    have hmem : p ∉ S.filter (p < ·) := by simp
    rw [comp_sum, (hsplit p hp).2, Finset.sum_insert hmem, Finset.erase_insert hmem,
      ← (hsplit p hp).2]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem (s := S.filter (· ≤ p))
      (fun h => ((Finset.mem_filter.1 hj).2).not_ge (Finset.mem_filter.1 h).2)]
  let T : α → α → (X.carrier →ₗ[ZMod 2] Z.carrier) := fun p j =>
    b ((S.erase j).filter (· ≤ p)) ∘ₗ a ((S.erase j).filter (p ≤ ·))
  have hcuts : ∑ p ∈ S, (b (S.filter (· < p)) ∘ₗ a (S.filter (p ≤ ·)) +
      b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p < ·))) = 0 := by
    rw [sum_cuts S fun L R => b L ∘ₗ a R, hb, ha, LinearMap.zero_comp, LinearMap.comp_zero,
      add_zero]
  have hswap : ∑ j ∈ S, cut b a (S.erase j) =
      ∑ p ∈ S, (∑ j ∈ S.filter (· < p), T p j + ∑ j ∈ S.filter (p < ·), T p j) := by
    simp only [cut]
    rw [Finset.sum_comm' (t' := S) (s' := fun p => S.erase p)]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_union (Finset.disjoint_filter.2 fun x _ h => h.not_gt)]
      refine Finset.sum_congr ?_ fun j _ => rfl
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, ne_iff_lt_or_gt]
      tauto
    · intro x y
      simp only [Finset.mem_erase]
      exact ⟨fun h => ⟨⟨Ne.symm h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, Ne.symm h.1.1, h.2⟩⟩
  have hterm : ∀ p ∈ S, total b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p ≤ ·)) +
      b (S.filter (· ≤ p)) ∘ₗ total a (S.filter (p ≤ ·)) =
      (Z.d ∘ₗ (b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p ≤ ·))) +
        (b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p ≤ ·))) ∘ₗ X.d) +
      ((b (S.filter (· < p)) ∘ₗ a (S.filter (p ≤ ·)) +
          b (S.filter (· ≤ p)) ∘ₗ a (S.filter (p < ·))) +
        (∑ j ∈ S.filter (· < p), T p j + ∑ j ∈ S.filter (p < ·), T p j)) := fun p hp => by
    simp only [total, LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_assoc,
      hlow p hp, hhigh p hp, T]
    abel_nf
    simp [two_smul, ZModModule.add_self]
  change Z.d ∘ₗ cut b a S + cut b a S ∘ₗ X.d + ∑ j ∈ S, cut b a (S.erase j) =
    (∑ p ∈ S, _) + ∑ p ∈ S, _
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hcuts, zero_add, hswap]
  simp only [cut, comp_sum, sum_comp]

/-- **The product is associative.** -/
theorem cut_assoc (c : Cochain α Y Z) (b : Cochain α X Y) (a : Cochain α W X) :
    cut (cut c b) a = cut c (cut b a) := by
  funext S
  simp only [cut, sum_comp, comp_sum]
  rw [Finset.sum_comm' (t' := S) (s' := fun p => S.filter (p ≤ ·))]
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => ?_
    have hpq : p ≤ q := (Finset.mem_filter.1 hq).2
    have e₁ : (S.filter (· ≤ q)).filter (· ≤ p) = S.filter (· ≤ p) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h.trans hpq, h⟩⟩
    have e₂ : (S.filter (· ≤ q)).filter (p ≤ ·) = (S.filter (p ≤ ·)).filter (· ≤ q) :=
      Finset.filter_comm _ _ _
    have e₃ : (S.filter (p ≤ ·)).filter (q ≤ ·) = S.filter (q ≤ ·) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨hpq.trans h, h⟩⟩
    rw [e₁, e₂, e₃, LinearMap.comp_assoc]
  · intro x y
    simp only [Finset.mem_filter]
    tauto

/-- The product with a map on the points, on the left. -/
theorem atPoints_cut (f : Y.carrier →ₗ[ZMod 2] Z.carrier) (a : Cochain α X Y) (ha : a ∅ = 0) :
    cut (atPoints f) a = fun S => f ∘ₗ a S := by
  funext S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [cut, ha]
  have hmin : ∀ p ∈ S, (S.filter (· ≤ p)).card = 1 ↔ p = S.min' hS := fun p hp => by
    constructor
    · intro h
      by_contra hne
      exact absurd h (ne_of_gt (Finset.one_lt_card.2
        ⟨p, by simp [hp], S.min' hS, by simp [S.min'_mem hS, S.min'_le p hp], hne⟩))
    · rintro rfl
      refine Finset.card_eq_one.2 ⟨S.min' hS, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm h.2 (S.min'_le x h.1), by
        rintro rfl; exact ⟨S.min'_mem hS, le_rfl⟩⟩
  simp only [cut, atPoints]
  rw [Finset.sum_eq_single (S.min' hS)]
  · rw [if_pos ((hmin _ (S.min'_mem hS)).2 rfl),
      Finset.filter_true_of_mem fun x hx => S.min'_le x hx]
  · intro p hp hne
    rw [if_neg (fun h => hne ((hmin p hp).1 h)), LinearMap.zero_comp]
  · exact fun h => absurd (S.min'_mem hS) h

/-- The product with a map on the points, on the right. -/
theorem cut_atPoints (b : Cochain α Y Z) (f : X.carrier →ₗ[ZMod 2] Y.carrier) (hb : b ∅ = 0) :
    cut b (atPoints f) = fun S => b S ∘ₗ f := by
  funext S
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [cut, hb]
  have hmax : ∀ p ∈ S, (S.filter (p ≤ ·)).card = 1 ↔ p = S.max' hS := fun p hp => by
    constructor
    · intro h
      by_contra hne
      exact absurd h (ne_of_gt (Finset.one_lt_card.2
        ⟨p, by simp [hp], S.max' hS, by simp [S.max'_mem hS, S.le_max' p hp], hne⟩))
    · rintro rfl
      refine Finset.card_eq_one.2 ⟨S.max' hS, ?_⟩
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => le_antisymm (S.le_max' x h.1) h.2, by
        rintro rfl; exact ⟨S.max'_mem hS, le_rfl⟩⟩
  simp only [cut, atPoints]
  rw [Finset.sum_eq_single (S.max' hS)]
  · rw [if_pos ((hmax _ (S.max'_mem hS)).2 rfl),
      Finset.filter_true_of_mem fun x hx => S.le_max' x hx]
  · intro p hp hne
    rw [if_neg (fun h => hne ((hmax p hp).1 h)), LinearMap.comp_zero]
  · exact fun h => absurd (S.max'_mem hS) h

/-- A chain map on the points is a cycle. -/
theorem total_atPoints {f : X.carrier →ₗ[ZMod 2] Y.carrier} (hf : Y.d ∘ₗ f = f ∘ₗ X.d)
    (S : Finset α) : total (atPoints f) S = 0 := by
  have herase : ∀ j ∈ S, (S.erase j).card = 1 ↔ S.card = 2 := fun j hj => by
    rw [Finset.card_erase_of_mem hj]
    omega
  simp only [total, atPoints]
  rw [Finset.sum_congr rfl fun j hj => if_congr (herase j hj) rfl rfl]
  by_cases h1 : S.card = 1
  · simp [h1, hf, ZModModule.add_self]
  · by_cases h2 : S.card = 2
    · simp [h2, two_nsmul, ZModModule.add_self]
    · simp [h1, h2]

/-- **Pulling back commutes with the product.** -/
theorem pull_cut {θ : α → β} (hθ : Monotone θ) (b : Cochain β Y Z) (a : Cochain β X Y) :
    pull θ (cut b a) = cut (pull θ b) (pull θ a) := by
  funext S
  by_cases hS : Set.InjOn θ S
  · have hsub : ∀ P : α → Prop, ∀ [DecidablePred P], Set.InjOn θ (S.filter P) := fun P _ =>
      hS.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    simp only [pull, cut, Finset.card_image_of_injOn hS, if_true, Finset.sum_image hS,
      Finset.card_image_of_injOn (hsub _)]
    refine Finset.sum_congr rfl fun p hp => ?_
    congr 2 <;> rw [Finset.filter_image] <;> congr 1 <;> refine Finset.filter_congr fun x hx => ?_
    · exact ⟨fun h => le_of_not_gt fun hlt =>
        (ne_of_gt hlt) (hS hx hp (le_antisymm h (hθ hlt.le))), fun h => hθ h⟩
    · exact ⟨fun h => le_of_not_gt fun hlt =>
        (ne_of_gt hlt) (hS hp hx (le_antisymm h (hθ hlt.le))), fun h => hθ h⟩
  · have h₀ : (S.image θ).card ≠ S.card := fun h => hS (Finset.card_image_iff.1 h)
    simp only [pull, cut, if_neg h₀]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    by_cases hl : Set.InjOn θ (S.filter (· ≤ p))
    · rw [if_neg (c := ((S.filter (p ≤ ·)).image θ).card = _) ?_, LinearMap.comp_zero]
      intro h
      have hr := Finset.card_image_iff.1 h
      refine hS fun x hx y hy hxy => ?_
      wlog hle : x ≤ y generalizing x y with H
      · exact (H y hy x hx hxy.symm (le_of_not_ge hle)).symm
      rcases le_total y p with hy' | hy'
      · exact hl (by simp [Finset.mem_coe.1 hx, hle.trans hy'])
          (by simp [Finset.mem_coe.1 hy, hy']) hxy
      rcases le_total p x with hx' | hx'
      · exact hr (by simp [Finset.mem_coe.1 hx, hx'])
          (by simp [Finset.mem_coe.1 hy, hx'.trans hle]) hxy
      have hp' : θ x = θ p := le_antisymm (hθ hx') (hxy ▸ hθ hy')
      have e₁ : x = p := hl (by simp [Finset.mem_coe.1 hx, hx']) (by simp [hp]) hp'
      exact e₁.trans (hr (by simp [hp]) (by simp [Finset.mem_coe.1 hy, hy']) (hp'.symm.trans hxy))
    · rw [if_neg fun h => hl (Finset.card_image_iff.1 h), LinearMap.zero_comp]

/-- **Pulling back commutes with the differential.** -/
theorem total_pull (θ : α → β) (a : Cochain β X Y) : total (pull θ a) = pull θ (total a) := by
  funext S
  by_cases hS : Set.InjOn θ S
  · simp only [pull, total, Finset.card_image_of_injOn hS, if_true, Finset.sum_image hS]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hj' : (S.erase j).image θ = (S.image θ).erase (θ j) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨e ▸ fun h => hx.1 (hS hx.2 hj h), x, hx.2, e⟩,
        fun ⟨hy, x, hx, e⟩ => ⟨x, ⟨fun h => hy (h ▸ e.symm), hx⟩, e⟩⟩
    rw [if_pos (Finset.card_image_of_injOn
      (hS.mono (Finset.coe_subset.2 (Finset.erase_subset j S)))), hj']
  · have h₀ : (S.image θ).card ≠ S.card := fun h => hS (Finset.card_image_iff.1 h)
    obtain ⟨i, hi, j, hj, hij, hne⟩ : ∃ i ∈ S, ∃ j ∈ S, θ i = θ j ∧ i ≠ j := by
      by_contra h
      push Not at h
      exact hS fun x hx y hy hxy => h x hx y hy hxy
    simp only [pull, total, if_neg h₀, LinearMap.comp_zero, LinearMap.zero_comp, zero_add]
    have hothers : ∀ k ∈ S, k ≠ i → k ≠ j →
        (if ((S.erase k).image θ).card = (S.erase k).card then a ((S.erase k).image θ) else 0)
          = 0 := fun k _ hki hkj => if_neg fun h => hne <| Finset.card_image_iff.1 h
            (by simp [hi, Ne.symm hki]) (by simp [hj, Ne.symm hkj]) hij
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨Ne.symm hne, hj⟩), Finset.sum_eq_zero, add_zero]
    · have him : ∀ k k', k ∈ S → k' ∈ S → θ k = θ k' → k ≠ k' →
          (S.erase k).image θ = S.image θ := fun k k' _ hk' e ne => by
        refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.erase_subset _ _)) ?_
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        rcases eq_or_ne x k with rfl | h
        · exact Finset.mem_image.2 ⟨k', Finset.mem_erase.2 ⟨Ne.symm ne, hk'⟩, e.symm⟩
        · exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨h, hx⟩, rfl⟩
      rw [him i j hi hj hij hne, him j i hj hi hij.symm (Ne.symm hne),
        Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hj]
      exact ZModModule.add_self _
    · exact fun k hk => hothers k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
        (Finset.mem_erase.1 (Finset.mem_of_mem_erase hk)).1 (Finset.mem_erase.1 hk).1

omit [LinearOrder α] in
/-- Pulling back along a composite. -/
theorem pull_pull (θ : α → β) (φ : β → γ) (a : Cochain γ X Y) :
    pull θ (pull φ a) = pull (φ ∘ θ) a := by
  funext S
  simp only [pull, Finset.image_image]
  by_cases h : (S.image θ).card = S.card
  · simp only [h, if_true]
  · rw [if_neg h, if_neg]
    intro h'
    refine h (Finset.card_image_of_injOn fun x hx y hy e => ?_)
    exact Finset.card_image_iff.1 h' hx hy (congrArg φ e)

/-- Pulling back along the identity. -/
theorem pull_id (a : Cochain α X Y) : pull id a = a := by
  funext S
  simp [pull]

omit [LinearOrder α] in
/-- Pulling back a map on the points. -/
theorem pull_atPoints (θ : α → β) (f : X.carrier →ₗ[ZMod 2] Y.carrier) :
    pull θ (atPoints f) = (atPoints f : Cochain α X Y) := by
  funext S
  simp only [pull, atPoints]
  by_cases h : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    simp
  · split_ifs with h₁ h₂
    · exact absurd (h₁ ▸ h₂) h
    · rfl
    · rfl

omit [LinearOrder α] in
/-- Pulling back preserves vanishing on the empty set. -/
theorem pull_empty (θ : α → β) {a : Cochain β X Y} (ha : a ∅ = 0) : pull θ a ∅ = 0 := by
  simp [pull, ha]

/-- The product vanishes on the empty set. -/
theorem cut_empty (b : Cochain α Y Z) (a : Cochain α X Y) : cut b a ∅ = 0 := by
  simp [cut]

end FoundationalLemmas.DifferentialModules

end
