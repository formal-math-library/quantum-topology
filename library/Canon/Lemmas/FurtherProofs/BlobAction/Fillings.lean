/-
Fillings of chains of a preorder inside carriers that shrink with the degree.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.OrderChains

/-!
# Fillings in carriers

Maps of chains of preorders, and homotopies between them, are constructed one degree after the
other, if the cycles over each element of the source bound over the same elements of a preorder `K`:
the image of a list keeps the lower bound of the list in `K`.  They are given by integral chains
that depend on the lists only, so they extend to chains with labels in any functor on `K`.

## Main results

* `OrderChains.exists_extension`: maps of chains and homotopies inside acyclic carriers.
* `OrderChains.exists_homotopy`: let `π : P → K` and `c : P → P` be monotone maps with `π ∘ c = π`,
  and let `𝒮` be a family of parts of `P`.  If each member `S` of `𝒮` contains another one, the
  cycles of which bound in `S` over the same elements of `K`, then, up to a given degree, the
  inclusion into `S` of the chains of some member of `𝒮` is homotopic to `c`.
-/

open Finsupp

namespace OrderChains

variable {P Q K : Type*} [Preorder P] [Preorder Q] [Preorder K]

/-- The decreasing lists of `m` members of `S` over `w` and below `p`. -/
def listsOver (π : P → K) (S : Set P) (w : K) (p : P) (m : ℕ) : Set (List P) :=
  {l | l.Pairwise (· ≥ ·) ∧ l.length = m ∧ ∀ a ∈ l, a ∈ S ∧ a ≤ p ∧ w ≤ π a}

theorem listsOver_mono {π : P → K} {S S' : Set P} (hS : S ⊆ S') {w w' : K} (hw : w' ≤ w) (p : P)
    (m : ℕ) : listsOver π S w p m ⊆ listsOver π S' w' p m :=
  fun _ hl => ⟨hl.1, hl.2.1, fun a ha =>
    ⟨hS (hl.2.2 a ha).1, (hl.2.2 a ha).2.1, hw.trans (hl.2.2 a ha).2.2⟩⟩

theorem nil_mem_listsOver (π : P → K) (S : Set P) (w : K) (p : P) : [] ∈ listsOver π S w p 0 :=
  ⟨List.Pairwise.nil, rfl, fun _ h => absurd h List.not_mem_nil⟩

theorem cons_mem_listsOver {π : P →o K} {S : Set P} {w : K} {p q : P} {m : ℕ} {l : List P} :
    q :: l ∈ listsOver π S w p (m + 1) ↔ q ∈ S ∧ q ≤ p ∧ w ≤ π q ∧ l ∈ listsOver π S w q m := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hS, hp, hw⟩ := h3 q List.mem_cons_self
    obtain ⟨hq, hl⟩ := List.pairwise_cons.1 h1
    exact ⟨hS, hp, hw, hl, Nat.succ_injective h2, fun a ha =>
      ⟨(h3 a (List.mem_cons_of_mem q ha)).1, hq a ha, (h3 a (List.mem_cons_of_mem q ha)).2.2⟩⟩
  · rintro ⟨hS, hp, hw, h1, h2, h3⟩
    refine ⟨List.pairwise_cons.2 ⟨fun a ha => (h3 a ha).2.1, h1⟩, congrArg (· + 1) h2,
      fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨hS, hp, hw⟩
    · exact ⟨(h3 a ha).1, (h3 a ha).2.1.trans hp, (h3 a ha).2.2⟩

theorem append_mem_listsOver {π : P →o K} {S : Set P} {w : K} {p q : P} {m m' : ℕ} {l l' : List P}
    (hq : q ≤ p) (hw : w ≤ π q) (hl : l ∈ listsOver π S (π q) p m) (h : ∀ a ∈ l, q ≤ a)
    (hl' : l' ∈ listsOver π S w q m') : l ++ l' ∈ listsOver π S w p (m + m') := by
  refine ⟨List.pairwise_append.2 ⟨hl.1, hl'.1, fun a ha b hb => (hl'.2.2 b hb).2.1.trans (h a ha)⟩,
    by rw [List.length_append, hl.2.1, hl'.2.1], fun a ha => ?_⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact ⟨(hl.2.2 a ha).1, (hl.2.2 a ha).2.1, hw.trans (hl.2.2 a ha).2.2⟩
  · exact ⟨(hl'.2.2 a ha).1, (hl'.2.2 a ha).2.1.trans hq, (hl'.2.2 a ha).2.2⟩

theorem boundary_mem_listsOver {π : P → K} {S : Set P} {w : K} {p : P} {m : ℕ} {z : List P →₀ ℤ}
    (hz : z ∈ supported ℤ ℤ (listsOver π S w p (m + 1))) :
    boundary z ∈ supported ℤ ℤ (listsOver π S w p m) :=
  apply_mem (fun l hl => by
    rw [boundary_single]
    refine supported_mono (fun l' hl' => ?_) (faces_mem_supported l)
    exact ⟨hl.1.sublist hl'.1, Nat.succ_injective (hl'.2.trans hl.2.1), fun a ha =>
      hl.2.2 a (hl'.1.subset ha)⟩) hz

/-- The cycles of `S'` over `w` bound in `S` over `w` if the inclusions of the finite parts of `S'`
are joined to constant maps. -/
theorem exists_filling {π : P → K} {S S' : Set P} {w : K} {V : P}
    (h : ∀ s : Finset P, (∀ a ∈ s, a ∈ S' ∧ a ≤ V ∧ w ≤ π a) →
      ∃ j : {a // a ∈ s} →o {a // a ∈ S ∧ a ≤ V ∧ w ≤ π a}, (∀ a, (j a : P) = a) ∧
        ∃ r, Relation.EqvGen (· ≤ ·) j (OrderHom.const _ r))
    {m : ℕ} {z : List P →₀ ℤ} (hz : z ∈ supported ℤ ℤ (listsOver π S' w V m))
    (hdz : boundary z = 0) :
    ∃ y ∈ supported ℤ ℤ (listsOver π S w V (m + 1)), boundary y = z := by
  obtain ⟨y, hy, hdy⟩ := exists_boundary_eq (T := {a | a ∈ S ∧ a ≤ V ∧ w ≤ π a})
    (supported_mono (fun l hl => hl.1) hz) hdz fun s hs => h s fun a ha => by
      obtain ⟨l, hl, hal⟩ := hs a ha
      exact (hz hl).2.2 a hal
  have hy' : map Subtype.val y ∈ supported ℤ ℤ
      {l : List P | l.Pairwise (· ≥ ·) ∧ ∀ a ∈ l, a ∈ S ∧ a ≤ V ∧ w ≤ π a} :=
    apply_mem (fun l hl => by
      rw [map_single]
      refine single_mem_supported ℤ 1 ⟨List.pairwise_map.2 hl, fun a ha => ?_⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact b.2) hy
  obtain ⟨y', hy', hdy'⟩ := exists_boundary_eq_of_length (m := m) hy'
    (hdy ▸ supported_mono (fun l hl => hl.2.1) hz)
  refine ⟨y', supported_mono ?_ hy', hdy'.trans hdy⟩
  exact fun l hl => ⟨hl.1.1, hl.2, hl.1.2⟩

/-- Cycles bound if their members have lower bounds. -/
theorem exists_filling_of_lowerBound {π : P → K} {S S' : Set P} (hS : S' ⊆ S) {w : K} {V : P}
    (h : ∀ s : Finset P, (∀ a ∈ s, a ∈ S' ∧ a ≤ V ∧ w ≤ π a) →
      ∃ r, (r ∈ S ∧ r ≤ V ∧ w ≤ π r) ∧ ∀ a ∈ s, r ≤ a)
    {m : ℕ} {z : List P →₀ ℤ} (hz : z ∈ supported ℤ ℤ (listsOver π S' w V m))
    (hdz : boundary z = 0) :
    ∃ y ∈ supported ℤ ℤ (listsOver π S w V (m + 1)), boundary y = z := by
  refine exists_filling (fun s hs => ?_) hz hdz
  obtain ⟨r, hr, hrs⟩ := h s hs
  exact ⟨⟨fun a => ⟨a, hS (hs a a.2).1, (hs a a.2).2⟩, fun _ _ h => h⟩, fun _ => rfl, ⟨r, hr⟩,
    .symm _ _ (.rel _ _ fun a => hrs a a.2)⟩

/-- **Acyclic carriers.**  If the cycles over each element bound, then maps of chains and homotopies
that keep the lower bounds of lists can be constructed one degree after the other. -/
theorem exists_extension {π₁ : P →o K} {π₂ : Q → K} {S₁ : Set P} {S₂ : ℕ → Set Q} {V₁ : P} {V₂ : Q}
    {e N : ℕ} (hfill : ∀ w ∈ S₁, w ≤ V₁ → ∀ m < N,
      ∀ z ∈ supported ℤ ℤ (listsOver π₂ (S₂ m) (π₁ w) V₂ (m + e)), boundary z = 0 →
        ∃ y ∈ supported ℤ ℤ (listsOver π₂ (S₂ (m + 1)) (π₁ w) V₂ (m + e + 1)), boundary y = z)
    {u : ℤ} {γ : (List P →₀ ℤ) →ₗ[ℤ] List Q →₀ ℤ}
    (hγ : ∀ m < N, ∀ w, ∀ l ∈ listsOver π₁ S₁ w V₁ (m + 1),
      γ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ (S₂ m) w V₂ (m + e)) ∧
      boundary (γ (single l 1)) + u • γ (boundary (single l 1)) = 0)
    {y₀ : List Q →₀ ℤ} (hy₀ : ∀ w, y₀ ∈ supported ℤ ℤ (listsOver π₂ (S₂ 0) w V₂ e))
    (hdy₀ : boundary y₀ = γ (single [] 1)) :
    ∃ Φ : (List P →₀ ℤ) →ₗ[ℤ] List Q →₀ ℤ, Φ (single [] 1) = y₀ ∧
      ∀ m ≤ N, ∀ w, ∀ l ∈ listsOver π₁ S₁ w V₁ m,
        Φ (single l 1) ∈ supported ℤ ℤ (listsOver π₂ (S₂ m) w V₂ (m + e)) ∧
        boundary (Φ (single l 1)) = u • Φ (boundary (single l 1)) + γ (single l 1) := by
  classical
  induction N with
  | zero =>
    refine ⟨linearCombination ℤ fun _ => y₀, by rw [linearCombination_single, one_smul],
      fun m hm w l hl => ?_⟩
    obtain rfl := Nat.le_zero.1 hm
    obtain rfl := List.eq_nil_of_length_eq_zero hl.2.1
    rw [linearCombination_single, one_smul, boundary_single, faces, map_zero, smul_zero, zero_add,
      zero_add]
    exact ⟨hy₀ w, hdy₀⟩
  | succ N ih =>
    obtain ⟨Φ, h0, hΦ⟩ := ih (fun w hw hwV m hm => hfill w hw hwV m (hm.trans N.lt_succ_self))
      fun m hm => hγ m (hm.trans N.lt_succ_self)
    -- the chain that has to be filled
    let z : List P → List Q →₀ ℤ := fun l => u • Φ (boundary (single l 1)) + γ (single l 1)
    have hz : ∀ w, ∀ l ∈ listsOver π₁ S₁ w V₁ (N + 1),
        z l ∈ supported ℤ ℤ (listsOver π₂ (S₂ N) w V₂ (N + e)) ∧ boundary (z l) = 0 :=
      fun w l hl => by
        obtain ⟨h1, h2⟩ := hγ N N.lt_succ_self w l hl
        have hf := boundary_mem_listsOver (single_mem_supported ℤ (1 : ℤ) hl)
        refine ⟨add_mem (Submodule.smul_mem _ u
          (apply_mem (fun l' h => (hΦ N le_rfl w l' h).1) hf)) h1, ?_⟩
        have h := apply_eq (f := boundary ∘ₗ Φ) (g := u • Φ ∘ₗ boundary + γ)
          (fun l' h => (hΦ N le_rfl w l' h).2) hf
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
        rw [boundary_boundary, map_zero, smul_zero, zero_add] at h
        simp only [z]
        rw [map_add, map_smul, h, add_comm, h2]
    have hy : ∀ l, ∃ y : List Q →₀ ℤ, ∀ w, l ∈ listsOver π₁ S₁ w V₁ (N + 1) →
        y ∈ supported ℤ ℤ (listsOver π₂ (S₂ (N + 1)) w V₂ (N + 1 + e)) ∧ boundary y = z l :=
      fun l => by
        by_cases h : ∃ w, l ∈ listsOver π₁ S₁ w V₁ (N + 1)
        · obtain ⟨w₀, hl⟩ := h
          have hne : l ≠ [] := List.ne_nil_of_length_eq_add_one hl.2.1
          have hlast : ∀ a ∈ l, l.getLast hne ≤ a := fun a ha => by
            have h := hl.1
            rw [← List.dropLast_append_getLast hne] at h ha
            rcases List.mem_append.1 ha with ha | ha
            · exact (List.pairwise_append.1 h).2.2 a ha _ (List.mem_singleton_self _)
            · exact (List.mem_singleton.1 ha).ge
          obtain ⟨h1, h2⟩ := hz (π₁ (l.getLast hne)) l ⟨hl.1, hl.2.1, fun a ha =>
            ⟨(hl.2.2 a ha).1, (hl.2.2 a ha).2.1, π₁.monotone (hlast a ha)⟩⟩
          obtain ⟨hS, hV, -⟩ := hl.2.2 _ (List.getLast_mem hne)
          obtain ⟨y, hy, hdy⟩ := hfill _ hS hV N N.lt_succ_self _ h1 h2
          rw [add_right_comm] at hy
          exact ⟨y, fun w hw => ⟨supported_mono (listsOver_mono subset_rfl
            (hw.2.2 _ (List.getLast_mem hne)).2.2 V₂ _) hy, hdy⟩⟩
        · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ h⟩
    choose y hy using hy
    set Φ' := linearCombination ℤ fun l => if l.length ≤ N then Φ (single l 1) else y l with hΦ'
    have hΦ'l : ∀ l, Φ' (single l 1) = if l.length ≤ N then Φ (single l 1) else y l := fun l => by
      rw [hΦ', linearCombination_single, one_smul]
    refine ⟨Φ', (hΦ'l []).trans ((if_pos N.zero_le).trans h0), fun m hm w l hl => ?_⟩
    have hΦf : Φ' (boundary (single l 1)) = Φ (boundary (single l 1)) := by
      rw [boundary_single]
      refine apply_eq (fun l' h => ?_) (faces_mem_supported l)
      rw [hΦ'l, if_pos (by have := h.2; have := hl.2.1; omega)]
    rw [hΦf, hΦ'l]
    split_ifs with h
    · exact hΦ m (hl.2.1 ▸ h) w l hl
    · obtain rfl : N + 1 = m := by have := hl.2.1; omega
      exact hy l w hl

/-- **Fillings in carriers.** -/
theorem exists_homotopy {π : P →o K} {V : P} (c : P →o P) (hc : ∀ a, π (c a) = π a) (hcV : c V ≤ V)
    {𝒮 : Set (Set P)} (hc𝒮 : ∀ S ∈ 𝒮, ∀ a ∈ S, c a ∈ S)
    (hfill : ∀ S ∈ 𝒮, ∃ S' ∈ 𝒮, S' ⊆ S ∧ ∀ a ∈ S', a ≤ V → ∀ m,
      ∀ z ∈ supported ℤ ℤ (listsOver π S' (π a) V m), boundary z = 0 →
        ∃ y ∈ supported ℤ ℤ (listsOver π S (π a) V (m + 1)), boundary y = z)
    (N : ℕ) {S : Set P} (hS : S ∈ 𝒮) :
    ∃ S' ∈ 𝒮, S' ⊆ S ∧ ∃ θ : (List P →₀ ℤ) →ₗ[ℤ] List P →₀ ℤ,
      ∀ m ≤ N, ∀ w, ∀ l ∈ listsOver π S' w V m,
        θ (single l 1) ∈ supported ℤ ℤ (listsOver π S w V (m + 1)) ∧
        boundary (θ (single l 1)) + θ (boundary (single l 1)) =
          single l 1 - map c (single l 1) := by
  choose! f hf hfS hfill using hfill
  let T (j : ℕ) : Set P := f^[j] S
  have hT (j : ℕ) : T j ∈ 𝒮 ∧ T (j + 1) = f (T j) := ⟨by
    induction j with
    | zero => exact hS
    | succ j ih =>
      rw [show T (j + 1) = f (T j) from Function.iterate_succ_apply' f j S]
      exact hf _ ih, Function.iterate_succ_apply' f j S⟩
  have hTS : Antitone T := antitone_nat_of_succ_le fun j => (hT j).2 ▸ hfS _ (hT j).1
  have hγ : ∀ m, ∀ w, ∀ l ∈ listsOver π (T N) w V m,
      single l 1 - map c (single l 1) ∈ supported ℤ ℤ (listsOver π (T N) w V m) := by
    intro m w l hl
    refine sub_mem (single_mem_supported ℤ 1 hl) ?_
    rw [map_single]
    refine single_mem_supported ℤ 1 ⟨hl.1.map c fun _ _ h => c.monotone h,
      (List.length_map c).trans hl.2.1, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, h2, h3⟩ := hl.2.2 b hb
    exact ⟨hc𝒮 _ (hT N).1 b h1, (c.monotone h2).trans hcV, (hc b).symm ▸ h3⟩
  obtain ⟨θ, -, hθ⟩ := exists_extension (π₁ := π) (π₂ := π) (S₁ := T N) (S₂ := fun m => T (N - m))
    (V₁ := V) (V₂ := V) (e := 1) (N := N) (fun w hw hwV m hm z hz hdz => by
      have h : N - m = N - (m + 1) + 1 := by omega
      rw [h, (hT _).2] at hz
      refine hfill _ (hT _).1 w ?_ hwV _ z hz hdz
      exact (hT _).2 ▸ hTS (h ▸ Nat.sub_le N m) hw) (u := -1) (γ := LinearMap.id - map c)
    (fun m _ w l hl => ⟨supported_mono (listsOver_mono (hTS (Nat.sub_le N m)) le_rfl V _)
      (hγ _ w l hl), by simp [← boundary_map]⟩) (y₀ := 0) (fun w => zero_mem _) (by simp)
  refine ⟨T N, (hT N).1, hTS N.zero_le, θ, fun m hm w l hl => ?_⟩
  obtain ⟨h1, h2⟩ := hθ m hm w l hl
  refine ⟨supported_mono (listsOver_mono (hTS (Nat.zero_le _)) le_rfl V _) h1, ?_⟩
  rw [h2, neg_one_smul, neg_add_cancel_comm]
  rfl

end OrderChains
