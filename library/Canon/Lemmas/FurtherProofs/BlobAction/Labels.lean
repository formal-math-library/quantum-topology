/-
Integral chains of a preorder act on chains with labels.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Fillings
import Canon.Lemmas.FurtherProofs.BlobAction.Resolution

/-!
# Labelled chains

Let `L` be a functor on a preorder `K` with values in complexes and `π : P → K` a monotone map.  The
resolution of the pullback of `L` to `P` consists of decreasing lists in `P` with labels in the
value of `L` at the image of the last member.  A map of integral chains that keeps the lower bounds
of lists acts on labelled lists without looking at the labels.

## Main definitions

* `FurtherProofs.BlobAction.Coefficients.comp`: the pullback of a functor.
* `FurtherProofs.BlobAction.label`: a list with a label.
* `FurtherProofs.BlobAction.act`: the action of a map of chains on labelled chains.

## Main results

* `FurtherProofs.BlobAction.dChains_act`: chain maps act by chain maps.
* `FurtherProofs.BlobAction.dChains_act_add_act`: homotopies act by homotopies.
-/

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction

open Finsupp OrderChains

variable {k : Type u} [CommRing k] {K : Type v} [Preorder K] {P : Type v} [Preorder P]

namespace Coefficients

variable (L : Coefficients.{u, v, w} k K) (π : P →o K)

/-- The pullback of a functor along a monotone map. -/
def comp : Coefficients.{u, v, w} k P where
  X n p := L.X n (π p)
  res n _ _ h := L.res n (π.monotone h)
  d n p := L.d n (π p)
  res_self n _ h x := L.res_self n (π.monotone h) x
  res_res n _ _ _ h h' x := L.res_res n (π.monotone h) (π.monotone h') x
  d_res n _ _ h x := L.d_res n (π.monotone h) x
  d_d n p x := L.d_d n (π p) x

/-- The map from a value of a functor to a value of its pullback. -/
def toComp (n : ℕ) {w₀ : K} {p : P} (h : w₀ ≤ π p) : L.X n w₀ →ₗ[k] (L.comp π).X n p :=
  L.res n h

/-- A value of a pullback as a value of the functor. -/
def ofComp (n : ℕ) (p : P) : (L.comp π).X n p →ₗ[k] L.X n (π p) :=
  LinearMap.id

variable {L π}

theorem toComp_ofComp (n : ℕ) (p : P) (x : (L.comp π).X n p) :
    L.toComp π n le_rfl (L.ofComp π n p x) = x :=
  L.res_self n le_rfl x

theorem ofComp_toComp (n : ℕ) {w₀ : K} {p : P} (h : w₀ ≤ π p) (x : L.X n w₀) :
    L.ofComp π n p (L.toComp π n h x) = L.res n h x := rfl

theorem comp_res (n : ℕ) {w₀ : K} {p q : P} (h : w₀ ≤ π p) (hpq : p ≤ q) (x : L.X n w₀) :
    (L.comp π).res n hpq (L.toComp π n h x) = L.toComp π n (h.trans (π.monotone hpq)) x :=
  L.res_res n h (π.monotone hpq) x

theorem toComp_res (n : ℕ) {w₀ w₁ : K} {p : P} (h : w₀ ≤ w₁) (h' : w₁ ≤ π p) (x : L.X n w₀) :
    L.toComp π n h' (L.res n h x) = L.toComp π n (h.trans h') x :=
  L.res_res n h h' x

theorem comp_d (n : ℕ) {w₀ : K} {p : P} (h : w₀ ≤ π p) (x : L.X (n + 1) w₀) :
    (L.comp π).d n p (L.toComp π (n + 1) h x) = L.toComp π n h (L.d n w₀ x) :=
  L.d_res n h x

end Coefficients

section Label

variable (L : Coefficients.{u, v, w} k K) (π : P →o K) (S : Set P) (w₀ : K)

open scoped Classical in
/-- The chain with the members of a list and a label at the end. -/
def label : ∀ (n : ℕ) (_ : List P) (p : P), (∀ i, L.X i w₀) →ₗ[k] (L.comp π).chains S n p
  | n, [], p =>
    if h : w₀ ≤ π p then (L.comp π).coeff S n p ∘ₗ L.toComp π n h ∘ₗ LinearMap.proj n else 0
  | 0, _ :: _, _ => 0
  | n + 1, q :: l, p =>
    if h : q ∈ S ∧ q ≤ p then (L.comp π).cons n h.1 h.2 ∘ₗ label n l q else 0

/-- The labelled chains of a chain. -/
def labelChain (n : ℕ) (p : P) (x : ∀ i, L.X i w₀) :
    (List P →₀ ℤ) →ₗ[ℤ] (L.comp π).chains S n p :=
  linearCombination ℤ fun l => label L π S w₀ n l p x

/-- The differential of a label, up to signs. -/
def labelD : (∀ i, L.X i w₀) →ₗ[k] ∀ i, L.X i w₀ :=
  LinearMap.pi fun i => (-1 : k) ^ i • L.d i w₀ ∘ₗ LinearMap.proj (i + 1)

variable {L π S w₀}

theorem label_nil (n : ℕ) {p : P} (h : w₀ ≤ π p) (x : ∀ i, L.X i w₀) :
    label L π S w₀ n [] p x = (L.comp π).coeff S n p (L.toComp π n h (x n)) := by
  cases n <;> rw [label, dif_pos h] <;> rfl

theorem label_cons (n : ℕ) {p q : P} (hq : q ∈ S) (h : q ≤ p) (l : List P) (x : ∀ i, L.X i w₀) :
    label L π S w₀ (n + 1) (q :: l) p x = (L.comp π).cons n hq h (label L π S w₀ n l q x) := by
  rw [label, dif_pos ⟨hq, h⟩]
  rfl

theorem labelChain_single (n : ℕ) (p : P) (l : List P) (x : ∀ i, L.X i w₀) :
    labelChain L π S w₀ n p x (single l 1) = label L π S w₀ n l p x := by
  rw [labelChain, linearCombination_single, one_smul]

theorem labelChain_cone (n : ℕ) {p q : P} (hq : q ∈ S) (h : q ≤ p) (z : List P →₀ ℤ)
    (x : ∀ i, L.X i w₀) : labelChain L π S w₀ (n + 1) p x (cone q z) =
      (L.comp π).cons n hq h (labelChain L π S w₀ n q x z) :=
  LinearMap.congr_fun (f := labelChain L π S w₀ (n + 1) p x ∘ₗ cone q)
    (g := ((L.comp π).cons n hq h).toAddMonoidHom.toIntLinearMap ∘ₗ labelChain L π S w₀ n q x)
    (OrderChains.hom_ext fun l => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_single, labelChain_single,
        labelChain_single, label_cons n hq h]
      rfl) z

theorem labelChain_zero_cone (p q : P) (z : List P →₀ ℤ) (x : ∀ i, L.X i w₀) :
    labelChain L π S w₀ 0 p x (cone q z) = 0 :=
  LinearMap.congr_fun (f := labelChain L π S w₀ 0 p x ∘ₗ cone q) (g := 0)
    (OrderChains.hom_ext fun l => by
      rw [LinearMap.comp_apply, cone_single, labelChain_single]; rfl) z

theorem resChains_label (n : ℕ) {p q : P} (h : q ≤ p) (hw : w₀ ≤ π q) {l : List P}
    (hl : ∀ a ∈ l, a ∈ S ∧ a ≤ q) (x : ∀ i, L.X i w₀) :
    (L.comp π).resChains S n h (label L π S w₀ n l q x) = label L π S w₀ n l p x := by
  cases l with
  | nil =>
    rw [label_nil n hw, label_nil n (hw.trans (π.monotone h)), Coefficients.resChains_coeff,
      Coefficients.comp_res]
  | cons a l =>
    obtain ⟨ha, haq⟩ := hl a List.mem_cons_self
    cases n with
    | zero => exact map_zero _
    | succ n =>
      rw [label_cons n ha haq, label_cons n ha (haq.trans h), Coefficients.resChains_cons]

theorem labelD_apply (x : ∀ i, L.X i w₀) (i : ℕ) :
    labelD L w₀ x i = (-1 : k) ^ i • L.d i w₀ (x (i + 1)) := rfl

/-- **The differential of a labelled chain.** -/
theorem dChains_label (n : ℕ) {p : P} (hw : w₀ ≤ π p) {m : ℕ} {l : List P}
    (hl : l ∈ listsOver π S w₀ p m) (x : ∀ i, L.X i w₀) :
    (L.comp π).dChains S n p (label L π S w₀ (n + 1) l p x) =
      labelChain L π S w₀ n p x (faces l) +
        (-1 : k) ^ n • label L π S w₀ n l p (labelD L w₀ x) := by
  induction l generalizing n p m with
  | nil =>
    rw [label_nil _ hw, label_nil _ hw, Coefficients.dChains_coeff, Coefficients.comp_d,
      labelD_apply, map_smul, map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
    exact (zero_add _).symm
  | cons q l ih =>
    obtain rfl : l.length + 1 = m := hl.2.1
    obtain ⟨hS, hq, hwq, hl'⟩ := cons_mem_listsOver.1 hl
    have hl'' : ∀ a ∈ l, a ∈ S ∧ a ≤ q := fun a ha => ⟨(hl'.2.2 a ha).1, (hl'.2.2 a ha).2.1⟩
    rw [label_cons n hS hq, faces, map_sub, labelChain_single]
    cases n with
    | zero =>
      rw [Coefficients.dChains_cons_zero, resChains_label 0 hq hwq hl'', labelChain_zero_cone]
      exact (by simp [label])
    | succ n =>
      rw [Coefficients.dChains_cons_succ, resChains_label _ hq hwq hl'', ih n hwq hl',
        labelChain_cone n hS hq, label_cons n hS hq, map_add, map_smul, pow_succ, mul_neg_one,
        neg_smul]
      abel

theorem dChains_labelChain (n : ℕ) {p : P} (hw : w₀ ≤ π p) {m : ℕ} {z : List P →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ (listsOver π S w₀ p m)) (x : ∀ i, L.X i w₀) :
    (L.comp π).dChains S n p (labelChain L π S w₀ (n + 1) p x z) =
      labelChain L π S w₀ n p x (boundary z) +
        (-1 : k) ^ n • labelChain L π S w₀ n p (labelD L w₀ x) z :=
  apply_eq (f := ((L.comp π).dChains S n p).toAddMonoidHom.toIntLinearMap ∘ₗ
      labelChain L π S w₀ (n + 1) p x)
    (g := labelChain L π S w₀ n p x ∘ₗ boundary +
      (-1 : k) ^ n • labelChain L π S w₀ n p (labelD L w₀ x))
    (fun l hl => by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, labelChain_single,
        boundary_single]
      exact dChains_label n hw hl x) hz

/-- A labelled chain only depends on the part of the label of complementary degree, and labels may
be moved to larger elements. -/
theorem label_congr {w₁ : K} (h : w₀ ≤ w₁) {n : ℕ} {p : P} (hw : w₁ ≤ π p) {m : ℕ} {l : List P}
    (hl : l ∈ listsOver π S w₁ p m) {x : ∀ i, L.X i w₀} {x' : ∀ i, L.X i w₁}
    (hx : ∀ i, i + m = n → x' i = L.res i h (x i)) :
    label L π S w₁ n l p x' = label L π S w₀ n l p x := by
  induction l generalizing n p m with
  | nil =>
    obtain rfl : 0 = m := hl.2.1
    rw [label_nil _ hw, label_nil _ (h.trans hw), hx n rfl, Coefficients.toComp_res]
  | cons q l ih =>
    obtain rfl : l.length + 1 = m := hl.2.1
    obtain ⟨hS, hq, hwq, hl'⟩ := cons_mem_listsOver.1 hl
    cases n with
    | zero => rfl
    | succ n =>
      rw [label_cons n hS hq, label_cons n hS hq,
        ih hwq hl' fun i hi => hx i (congrArg (· + 1) hi)]

theorem labelChain_congr {w₁ : K} (h : w₀ ≤ w₁) {n : ℕ} {p : P} (hw : w₁ ≤ π p) {m : ℕ}
    {z : List P →₀ ℤ} (hz : z ∈ supported ℤ ℤ (listsOver π S w₁ p m)) {x : ∀ i, L.X i w₀}
    {x' : ∀ i, L.X i w₁} (hx : ∀ i, i + m = n → x' i = L.res i h (x i)) :
    labelChain L π S w₁ n p x' z = labelChain L π S w₀ n p x z :=
  apply_eq (fun l hl => by
    rw [labelChain_single, labelChain_single, label_congr h hw hl hx]) hz

theorem labelChain_eq_zero {n : ℕ} {p : P} (hw : w₀ ≤ π p) {m : ℕ} (hm : n < m) {z : List P →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ (listsOver π S w₀ p m)) (x : ∀ i, L.X i w₀) :
    labelChain L π S w₀ n p x z = 0 := by
  have h0 : labelChain L π S w₀ n p (0 : ∀ i, L.X i w₀) = 0 :=
    OrderChains.hom_ext fun l => by rw [labelChain_single, map_zero, LinearMap.zero_apply]
  rw [labelChain_congr (x := 0) le_rfl hw hz fun i hi => by omega, h0, LinearMap.zero_apply]

theorem label_single (n : ℕ) (p : P) (x : (L.comp π).X n p) :
    label L π S (π p) n [] p (Pi.single n (L.ofComp π n p x)) = (L.comp π).coeff S n p x := by
  rw [label_nil n le_rfl, Pi.single_eq_same, Coefficients.toComp_ofComp]

/-- Linear maps on labelled chains agree if they do on labelled lists. -/
theorem chains_hom_ext {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ} {p : P}
    {f g : (L.comp π).chains S n p →ₗ[k] M}
    (h : ∀ m ≤ n, ∀ w₀ ≤ π p, ∀ l ∈ listsOver π S w₀ p m, ∀ x : ∀ i, L.X i w₀,
      f (label L π S w₀ n l p x) = g (label L π S w₀ n l p x)) : f = g := by
  induction n generalizing p with
  | zero =>
    refine LinearMap.ext fun x => ?_
    have hx : label L π S (π p) 0 [] p (Pi.single 0 (L.ofComp π 0 p x)) = x := label_single 0 p x
    exact hx ▸ h 0 le_rfl (π p) le_rfl [] (nil_mem_listsOver _ _ _ _) _
  | succ n ih =>
    refine (L.comp π).hom_ext (fun x => ?_) fun q hS hq y => ?_
    · have := h 0 (n + 1).zero_le (π p) le_rfl [] (nil_mem_listsOver _ _ _ _)
        (Pi.single (n + 1) (L.ofComp π (n + 1) p x))
      rwa [label_single] at this
    · refine LinearMap.congr_fun (ih (f := f ∘ₗ (L.comp π).cons n hS hq)
        (g := g ∘ₗ (L.comp π).cons n hS hq) fun m hm w₀ hw l hl x => ?_) y
      have := h (m + 1) (Nat.succ_le_succ hm) w₀ (hw.trans (π.monotone hq)) (q :: l)
        (cons_mem_listsOver.2 ⟨hS, hq, hw, hl⟩) x
      rwa [label_cons n hS hq] at this

end Label

section Act

variable {P₁ P₂ : Type v} [Preorder P₁] [Preorder P₂] (L : Coefficients.{u, v, w} k K)
  (π₁ : P₁ →o K) (π₂ : P₂ →o K) (S₁ : Set P₁) (S₂ : Set P₂)
  (θ : (List P₁ →₀ ℤ) →ₗ[ℤ] List P₂ →₀ ℤ) (M : ℕ) (V : P₂)

/-- The labelled chains that a map of chains assigns to a list. -/
def actCoeff (n : ℕ) (l : List P₁) (q : P₁) :
    (L.comp π₁).X n q →ₗ[k] (L.comp π₂).chains S₂ M V :=
  linearCombination ℤ (fun l' => label L π₂ S₂ (π₁ q) M l' V) (θ (single l 1)) ∘ₗ
    LinearMap.single k (fun i => L.X i (π₁ q)) n ∘ₗ L.ofComp π₁ n q

/-- The action of a map of chains on labelled chains: it changes the chains and keeps the labels. -/
def act : ∀ (n : ℕ) (_ : List P₁) (q : P₁),
    (L.comp π₁).chains S₁ n q →ₗ[k] (L.comp π₂).chains S₂ M V
  | 0, l, q => actCoeff L π₁ π₂ S₂ θ M V 0 l q
  | n + 1, l, q => (L.comp π₁).desc (actCoeff L π₁ π₂ S₂ θ M V (n + 1) l q)
      fun q' _ _ => act n (l ++ [q']) q'

variable {L π₁ π₂ S₁ S₂ θ M V}

theorem actCoeff_apply {n m : ℕ} {l : List P₁} {q : P₁} (hV : π₁ q ≤ π₂ V)
    (hθ : θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ (π₁ q) V m)) (hM : n + m = M)
    {w₀ : K} (hw : w₀ ≤ π₁ q) (x : ∀ i, L.X i w₀) :
    actCoeff L π₁ π₂ S₂ θ M V n l q (L.toComp π₁ n hw (x n)) =
      labelChain L π₂ S₂ w₀ M V x (θ (single l 1)) := by
  classical
  have h1 : actCoeff L π₁ π₂ S₂ θ M V n l q (L.toComp π₁ n hw (x n)) =
      labelChain L π₂ S₂ (π₁ q) M V (Pi.single n (L.res n hw (x n))) (θ (single l 1)) := by
    rw [actCoeff, LinearMap.comp_apply, LinearMap.comp_apply, Coefficients.ofComp_toComp,
      labelChain, linearCombination_apply, linearCombination_apply, Finsupp.sum, Finsupp.sum,
      LinearMap.sum_apply]
    rfl
  rw [h1]
  refine labelChain_congr hw hV hθ fun i hi => ?_
  obtain rfl : i = n := by omega
  rw [Pi.single_eq_same]

theorem act_coeff (n : ℕ) (l : List P₁) (q : P₁) (y : (L.comp π₁).X n q) :
    act L π₁ π₂ S₁ S₂ θ M V n l q ((L.comp π₁).coeff S₁ n q y) =
      actCoeff L π₁ π₂ S₂ θ M V n l q y := by
  cases n with
  | zero => rfl
  | succ n => exact (L.comp π₁).desc_coeff _ _ y

theorem act_cons (n : ℕ) (l : List P₁) {q q' : P₁} (hS : q' ∈ S₁) (hq : q' ≤ q)
    (y : (L.comp π₁).chains S₁ n q') :
    act L π₁ π₂ S₁ S₂ θ M V (n + 1) l q ((L.comp π₁).cons n hS hq y) =
      act L π₁ π₂ S₁ S₂ θ M V n (l ++ [q']) q' y :=
  (L.comp π₁).desc_cons _ _ hS hq y

/-- **The action on labelled lists.** -/
theorem act_label {V₁ : P₁} (hV : π₁ V₁ ≤ π₂ V) {e N : ℕ}
    (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V (m + e)))
    {n m₀ m : ℕ} {l₀ l : List P₁} {q : P₁} (hq : q ≤ V₁)
    (hl₀ : l₀ ∈ listsOver π₁ S₁ (π₁ q) V₁ m₀) (hlast : ∀ a ∈ l₀, q ≤ a) {w₀ : K} (hw : w₀ ≤ π₁ q)
    (hl : l ∈ listsOver π₁ S₁ w₀ q m) (hN : m₀ + m ≤ N) (hM : n + m₀ + e = M)
    (x : ∀ i, L.X i w₀) :
    act L π₁ π₂ S₁ S₂ θ M V n l₀ q (label L π₁ S₁ w₀ n l q x) =
      labelChain L π₂ S₂ w₀ M V x (θ (single (l₀ ++ l) 1)) := by
  induction l generalizing n m₀ m l₀ q with
  | nil =>
    obtain rfl : 0 = m := hl.2.1
    rw [label_nil n hw, act_coeff, List.append_nil]
    exact actCoeff_apply ((π₁.monotone hq).trans hV)
      (hθ m₀ hN _ (π₁.monotone hq) l₀ hl₀) (by omega) hw x
  | cons q' l ih =>
    obtain rfl : l.length + 1 = m := hl.2.1
    obtain ⟨hS, hq', hwq, hl'⟩ := cons_mem_listsOver.1 hl
    have hl₁ : l₀ ++ [q'] ∈ listsOver π₁ S₁ (π₁ q') V₁ (m₀ + 1) :=
      append_mem_listsOver hq (π₁.monotone hq') hl₀ hlast
        (cons_mem_listsOver.2 ⟨hS, hq', le_rfl, nil_mem_listsOver _ _ _ _⟩)
    have hlast' : ∀ a ∈ l₀ ++ [q'], q' ≤ a := fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact hq'.trans (hlast a ha)
      · exact (List.mem_singleton.1 ha).ge
    cases n with
    | zero =>
      rw [labelChain_eq_zero ((hw.trans (π₁.monotone hq)).trans hV) (by omega)
        (hθ _ hN _ (hw.trans (π₁.monotone hq)) _ (append_mem_listsOver hq hw hl₀ hlast hl))]
      exact map_zero _
    | succ n =>
      rw [label_cons n hS hq', act_cons, ih (hq'.trans hq) hl₁ hlast' hwq hl' (by omega) (by omega),
        List.append_assoc, List.singleton_append]

theorem act_labelChain {V₁ : P₁} (hV : π₁ V₁ ≤ π₂ V) {e N : ℕ}
    (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V (m + e)))
    {n m : ℕ} {z : List P₁ →₀ ℤ} {w₀ : K} (hw : w₀ ≤ π₁ V₁)
    (hz : z ∈ supported ℤ ℤ (listsOver π₁ S₁ w₀ V₁ m)) (hN : m ≤ N) (hM : n + e = M)
    (x : ∀ i, L.X i w₀) :
    act L π₁ π₂ S₁ S₂ θ M V n [] V₁ (labelChain L π₁ S₁ w₀ n V₁ x z) =
      labelChain L π₂ S₂ w₀ M V x (θ z) :=
  apply_eq (f := (act L π₁ π₂ S₁ S₂ θ M V n [] V₁).toAddMonoidHom.toIntLinearMap ∘ₗ
      labelChain L π₁ S₁ w₀ n V₁ x) (g := labelChain L π₂ S₂ w₀ M V x ∘ₗ θ)
    (fun l hl => by
      simp only [LinearMap.comp_apply, labelChain_single]
      exact act_label hV hθ le_rfl
        ⟨List.Pairwise.nil, rfl, fun _ h => absurd h List.not_mem_nil⟩
        (fun _ h => absurd h List.not_mem_nil) hw hl ((Nat.zero_add m).le.trans hN) hM x) hz

section Differential

variable {V₁ : P₁} {e N : ℕ} (hV : π₁ V₁ ≤ π₂ V)
  (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
    θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V (m + e)))
include hV hθ

theorem dChains_act_label {n m : ℕ} (hm : m ≤ N) (hM : n + e = M) {w₀ : K} (hw : w₀ ≤ π₁ V₁)
    {l : List P₁} (hl : l ∈ listsOver π₁ S₁ w₀ V₁ m) (x : ∀ i, L.X i w₀) :
    (L.comp π₂).dChains S₂ M V
        (act L π₁ π₂ S₁ S₂ θ (M + 1) V (n + 1) [] V₁ (label L π₁ S₁ w₀ (n + 1) l V₁ x)) =
      labelChain L π₂ S₂ w₀ M V x (boundary (θ (single l 1))) +
        (-1 : k) ^ M • labelChain L π₂ S₂ w₀ M V (labelD L w₀ x) (θ (single l 1)) := by
  rw [← labelChain_single, act_labelChain hV hθ hw (single_mem_supported ℤ 1 hl) hm (by omega),
    dChains_labelChain M (hw.trans hV) (hθ m hm w₀ hw l hl)]

theorem act_dChains_label {n m : ℕ} (hm : m ≤ N) (hM : n + e = M) {w₀ : K} (hw : w₀ ≤ π₁ V₁)
    {l : List P₁} (hl : l ∈ listsOver π₁ S₁ w₀ V₁ m) (x : ∀ i, L.X i w₀) :
    act L π₁ π₂ S₁ S₂ θ M V n [] V₁
        ((L.comp π₁).dChains S₁ n V₁ (label L π₁ S₁ w₀ (n + 1) l V₁ x)) =
      labelChain L π₂ S₂ w₀ M V x (θ (boundary (single l 1))) +
        (-1 : k) ^ n • labelChain L π₂ S₂ w₀ M V (labelD L w₀ x) (θ (single l 1)) := by
  have hz := single_mem_supported ℤ (1 : ℤ) hl
  rw [← labelChain_single, dChains_labelChain n hw hz, map_add, map_smul,
    act_labelChain hV hθ hw hz hm hM]
  cases m with
  | zero =>
    have h0 : boundary (single l (1 : ℤ)) = 0 := by
      rw [boundary_single, List.eq_nil_of_length_eq_zero hl.2.1, faces]
    rw [h0, map_zero, map_zero, map_zero, map_zero]
  | succ m =>
    rw [act_labelChain hV hθ hw (boundary_mem_listsOver hz) (m.le_succ.trans hm) hM]

end Differential

variable {V₁ : P₁} {N : ℕ}

/-- Chain maps act by chain maps. -/
theorem dChains_act (hV : π₁ V₁ ≤ π₂ V)
    (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V m))
    (hd : ∀ l, boundary (θ (single l 1)) = θ (boundary (single l 1))) {n : ℕ} (hn : n + 1 ≤ N)
    (y : (L.comp π₁).chains S₁ (n + 1) V₁) :
    (L.comp π₂).dChains S₂ n V (act L π₁ π₂ S₁ S₂ θ (n + 1) V (n + 1) [] V₁ y) =
      act L π₁ π₂ S₁ S₂ θ n V n [] V₁ ((L.comp π₁).dChains S₁ n V₁ y) := by
  refine LinearMap.congr_fun
    (f := (L.comp π₂).dChains S₂ n V ∘ₗ act L π₁ π₂ S₁ S₂ θ (n + 1) V (n + 1) [] V₁)
    (g := act L π₁ π₂ S₁ S₂ θ n V n [] V₁ ∘ₗ (L.comp π₁).dChains S₁ n V₁)
    (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  exact (dChains_act_label (e := 0) hV hθ (hm.trans hn) rfl hw hl x).trans
    (hd l ▸ (act_dChains_label (e := 0) hV hθ (hm.trans hn) rfl hw hl x).symm)

/-- Homotopies act by homotopies. -/
theorem dChains_act_add_act (hV : π₁ V₁ ≤ π₂ V)
    (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V (m + 1)))
    {f g : (List P₁ →₀ ℤ) →ₗ[ℤ] List P₂ →₀ ℤ}
    (hf : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      f (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V m))
    (hg : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      g (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V m))
    (hd : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      boundary (θ (single l 1)) + θ (boundary (single l 1)) = f (single l 1) - g (single l 1))
    {n : ℕ} (hn : n + 1 ≤ N) (y : (L.comp π₁).chains S₁ (n + 1) V₁) :
    (L.comp π₂).dChains S₂ (n + 1) V (act L π₁ π₂ S₁ S₂ θ (n + 2) V (n + 1) [] V₁ y) +
      act L π₁ π₂ S₁ S₂ θ (n + 1) V n [] V₁ ((L.comp π₁).dChains S₁ n V₁ y) =
    act L π₁ π₂ S₁ S₂ f (n + 1) V (n + 1) [] V₁ y -
      act L π₁ π₂ S₁ S₂ g (n + 1) V (n + 1) [] V₁ y := by
  refine LinearMap.congr_fun
    (f := (L.comp π₂).dChains S₂ (n + 1) V ∘ₗ act L π₁ π₂ S₁ S₂ θ (n + 2) V (n + 1) [] V₁ +
      act L π₁ π₂ S₁ S₂ θ (n + 1) V n [] V₁ ∘ₗ (L.comp π₁).dChains S₁ n V₁)
    (g := act L π₁ π₂ S₁ S₂ f (n + 1) V (n + 1) [] V₁ -
      act L π₁ π₂ S₁ S₂ g (n + 1) V (n + 1) [] V₁)
    (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  have h1 := dChains_act_label (n := n) (e := 1) hV hθ (hm.trans hn) rfl hw hl x
  have h2 := act_dChains_label (n := n) (e := 1) hV hθ (hm.trans hn) rfl hw hl x
  have h3 := act_labelChain (e := 0) hV hf hw (single_mem_supported ℤ (1 : ℤ) hl) (hm.trans hn)
    (M := n + 1) (n := n + 1) rfl x
  have h4 := act_labelChain (e := 0) hV hg hw (single_mem_supported ℤ (1 : ℤ) hl) (hm.trans hn)
    (M := n + 1) (n := n + 1) rfl x
  rw [labelChain_single] at h3 h4
  refine (congrArg₂ (· + ·) h1 h2).trans (.trans ?_ (congrArg₂ (· - ·) h3 h4).symm)
  rw [← map_sub, ← hd m (hm.trans hn) w₀ hw l hl, map_add, pow_succ, mul_neg_one, neg_smul]
  abel

theorem dChains_act_zero (hV : π₁ V₁ ≤ π₂ V)
    (hθ : ∀ w₀ ≤ π₁ V₁, θ (single [] 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V 1))
    {f g : (List P₁ →₀ ℤ) →ₗ[ℤ] List P₂ →₀ ℤ}
    (hf : ∀ w₀ ≤ π₁ V₁, f (single [] 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V 0))
    (hg : ∀ w₀ ≤ π₁ V₁, g (single [] 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V 0))
    (hd : boundary (θ (single [] 1)) = f (single [] 1) - g (single [] 1))
    (y : (L.comp π₁).chains S₁ 0 V₁) :
    (L.comp π₂).dChains S₂ 0 V (act L π₁ π₂ S₁ S₂ θ 1 V 0 [] V₁ y) =
      act L π₁ π₂ S₁ S₂ f 0 V 0 [] V₁ y - act L π₁ π₂ S₁ S₂ g 0 V 0 [] V₁ y := by
  refine LinearMap.congr_fun
    (f := (L.comp π₂).dChains S₂ 0 V ∘ₗ act L π₁ π₂ S₁ S₂ θ 1 V 0 [] V₁)
    (g := act L π₁ π₂ S₁ S₂ f 0 V 0 [] V₁ - act L π₁ π₂ S₁ S₂ g 0 V 0 [] V₁)
    (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  have hnil : ∀ m ≤ 0, ∀ l : List P₁, ∀ w₀, l ∈ listsOver π₁ S₁ w₀ V₁ m → m = 0 ∧ l = [] :=
    fun m hm l w₀ hl => ⟨Nat.le_zero.1 hm, List.eq_nil_of_length_eq_zero
      (hl.2.1.trans (Nat.le_zero.1 hm))⟩
  obtain ⟨rfl, rfl⟩ := hnil m hm l w₀ hl
  have hz := single_mem_supported ℤ (1 : ℤ) hl
  have h1 := act_labelChain (L := L) (M := 1) (n := 0) (e := 1) (N := 0) hV
    (fun m hm w₀ hw l hl => by
      obtain ⟨rfl, rfl⟩ := hnil m hm l w₀ hl
      exact hθ w₀ hw) hw hz le_rfl rfl x
  have h2 := act_labelChain (L := L) (M := 0) (n := 0) (e := 0) (N := 0) hV
    (fun m hm w₀ hw l hl => by
      obtain ⟨rfl, rfl⟩ := hnil m hm l w₀ hl
      exact hf w₀ hw) hw hz le_rfl rfl x
  have h3 := act_labelChain (L := L) (M := 0) (n := 0) (e := 0) (N := 0) hV
    (fun m hm w₀ hw l hl => by
      obtain ⟨rfl, rfl⟩ := hnil m hm l w₀ hl
      exact hg w₀ hw) hw hz le_rfl rfl x
  rw [labelChain_single] at h1 h2 h3
  refine (congrArg ((L.comp π₂).dChains S₂ 0 V) h1).trans
    (.trans ?_ (congrArg₂ (· - ·) h2 h3).symm)
  rw [dChains_labelChain 0 (hw.trans hV) (hθ w₀ hw), hd, map_sub,
    labelChain_eq_zero (hw.trans hV) Nat.one_pos (hθ w₀ hw), smul_zero, add_zero]

/-- The action of a composite. -/
theorem act_act {P₃ : Type v} [Preorder P₃] {π₃ : P₃ →o K} {S₃ : Set P₃} {V₃ : P₃}
    {θ' : (List P₂ →₀ ℤ) →ₗ[ℤ] List P₃ →₀ ℤ} (hV : π₁ V₁ ≤ π₂ V) (hV₃ : π₂ V ≤ π₃ V₃)
    (hθ : ∀ m ≤ N, ∀ w₀ ≤ π₁ V₁, ∀ l ∈ listsOver π₁ S₁ w₀ V₁ m,
      θ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ S₂ w₀ V m))
    (hθ' : ∀ m ≤ N, ∀ w₀ ≤ π₂ V, ∀ l ∈ listsOver π₂ S₂ w₀ V m,
      θ' (single l 1) ∈ supported ℤ ℤ (listsOver π₃ S₃ w₀ V₃ m))
    {n : ℕ} (hn : n ≤ N) (y : (L.comp π₁).chains S₁ n V₁) :
    act L π₂ π₃ S₂ S₃ θ' n V₃ n [] V (act L π₁ π₂ S₁ S₂ θ n V n [] V₁ y) =
      act L π₁ π₃ S₁ S₃ (θ' ∘ₗ θ) n V₃ n [] V₁ y := by
  refine LinearMap.congr_fun
    (f := act L π₂ π₃ S₂ S₃ θ' n V₃ n [] V ∘ₗ act L π₁ π₂ S₁ S₂ θ n V n [] V₁)
    (g := act L π₁ π₃ S₁ S₃ (θ' ∘ₗ θ) n V₃ n [] V₁) (chains_hom_ext fun m hm w₀ hw l hl x => ?_) y
  have hz := single_mem_supported ℤ (1 : ℤ) hl
  have h1 := act_labelChain (M := n) (e := 0) hV hθ hw hz (hm.trans hn) rfl x
  have h2 := act_labelChain (M := n) (e := 0) hV₃ hθ' (hw.trans hV)
    (hθ m (hm.trans hn) w₀ hw l hl) (hm.trans hn) rfl x
  have h3 := act_labelChain (M := n) (e := 0) (hV.trans hV₃) (θ := θ' ∘ₗ θ)
    (fun m hm w₀ hw l hl => apply_mem (hθ' m hm w₀ (hw.trans hV)) (hθ m hm w₀ hw l hl)) hw hz
    (hm.trans hn) rfl x
  rw [labelChain_single] at h1 h3
  exact ((congrArg _ h1).trans h2).trans h3.symm

end Act

end FurtherProofs.BlobAction

end
