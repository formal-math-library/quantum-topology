import Canon.Lemmas.BarNatan.JonesWenzl.CapZigzag
import Canon.Lemmas.FoamCategories.Kirby.PlanarExchange
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.ProjectorWeight
import Canon.Lemmas.Links3.TemperleyLieb.TensorMatrix
import Canon.Lemmas.TemperleyLieb.CapSpan
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.VertexModel

/-!
# The standard modules of the presented Temperley–Lieb algebra

The braid group acts on a standard module of the Temperley–Lieb algebra that is given by generators
and relations. This module is a quotient of the algebra by a left ideal. For every loop value it is
the standard module of the algebra of diagrams, whose elements are the combinations of diagrams in
which an arc between two bottom points counts as zero.

## Main results

* `exists_standardModule_equiv`: the two standard modules with `k` arcs on `n ≥ 2k` strands agree.
* `subsingleton_standardModule`: on fewer strands the module of the presented algebra is zero.
* `nonempty_standardModule_equiv`: a standard module has the diagrams without an arc between two
  bottom points as a basis.
-/

noncomputable section

namespace Published2.Links.JonesPath

open CategoryTheory TemperleyLiebB TemperleyLieb
open Published3.TemperleyLieb (exists_capAt_comp exists_comp_cupAt loops_capAt loops_cupAt)

universe u

variable {R : Type u} [CommRing R] (δ : R)

/-- The Temperley–Lieb algebra given by generators and relations is the algebra of diagrams: each
generator goes to the diagram with an arc between two neighbouring bottom points and one between
the top points above them. -/
theorem exists_algEquiv (n : ℕ) :
    ∃ φ : TemperleyLieb R δ n ≃ₐ[R] TL R δ n,
      ∀ (i : ℕ) (hi : i + 1 < n), φ (e R δ n ⟨i, by omega⟩) = TL.gen R δ i hi := by
  let f : TemperleyLieb R δ n →ₐ[R] TL R δ n :=
    Model.lift δ n (fun i => TL.gen R δ (i : ℕ) (by omega))
      (fun i => TL.gen_mul_self (i : ℕ) _)
      (fun i j hij => TL.gen_mul_gen_mul_gen (i : ℕ) (j : ℕ) _ _ (by omega))
      (fun i j hij => TL.gen_mul_gen_comm (i : ℕ) (j : ℕ) _ hij)
  have hf (i) : f (e R δ n i) = TL.gen R δ (i : ℕ) (by omega) := Model.lift_e ..
  obtain ⟨g, hg⟩ := TL.exists_algHom_of_relations (k := R) (δ := δ) (n := n)
    (fun i => if hi : i < n - 1 then e R δ n ⟨i, hi⟩ else 0)
    (fun i hi => by
      rw [dif_pos (by omega : i < n - 1)]
      exact e_sq _ _ _)
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact e_triple _ _ (by simp only; omega))
    (fun i j hi hj hij => by
      rw [dif_pos (by omega : i < n - 1), dif_pos (by omega : j < n - 1)]
      exact e_comm _ _ (by simp only; omega))
  have hgf : g.comp f = AlgHom.id R _ := by
    refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    change g (f (e R δ n i)) = e R δ n i
    rw [hf, hg i (by omega), dif_pos i.2]
  have hfg : f.comp g = AlgHom.id R _ := by
    refine AlgHom.ext_of_adjoin_eq_top TL.adjoin_gen_eq_top ?_
    rintro x ⟨i, hi, rfl⟩
    rw [AlgHom.comp_apply, hg i hi, dif_pos (by omega : i < n - 1), hf, AlgHom.id_apply]
  exact ⟨AlgEquiv.ofAlgHom f g hfg hgf, fun i hi => hf _⟩

/-- A generator above a cap on the first two points can be moved below the cap, two places to the
right. -/
theorem capAt_gen {m i : ℕ} (hi : i + 1 < m) :
    compose δ (Finsupp.single (Diagram.capAt 0 (Nat.zero_le m)) (1 : R))
        (Finsupp.single (Diagram.cupCap i hi) 1) =
      compose δ (Finsupp.single (Diagram.cupCap (i + 2) (by omega)) (1 : R))
        (Finsupp.single (Diagram.capAt 0 (Nat.zero_le m)) 1) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hi' : i ≤ m := by omega
  obtain ⟨h₁, l₁⟩ := Diagram.capAt_comp_cupAt i hi'
  obtain ⟨h₂, l₂⟩ := Diagram.capAt_comp_cupAt (i + 2) (show i + 2 ≤ m + 2 by omega)
  obtain ⟨h₃, l₃, l₃'⟩ := FoamCat.capAt_comp_capAt (Nat.zero_le i) hi'
  obtain ⟨h₄, l₄, l₄'⟩ := FoamCat.capAt_comp_cupAt_of_le (Nat.zero_le i) hi'
  have e₁ : compose δ (Finsupp.single (Diagram.capAt i hi') (1 : R))
      (Finsupp.single (Diagram.cupAt i hi') 1) = Finsupp.single (Diagram.cupCap i hi) 1 := by
    rw [compose_single_single, h₁, l₁, pow_zero, one_mul, one_mul]
  have e₂ : compose δ (Finsupp.single (Diagram.capAt (i + 2) (n := m + 2) (by omega)) (1 : R))
      (Finsupp.single (Diagram.cupAt (i + 2) (n := m + 2) (by omega)) 1) =
        Finsupp.single (Diagram.cupCap (i + 2) (by omega)) 1 := by
    rw [compose_single_single, h₂, l₂, pow_zero, one_mul, one_mul]
  have e₃ : compose δ (Finsupp.single (Diagram.capAt 0 (Nat.zero_le (m + 2))) (1 : R))
      (Finsupp.single (Diagram.capAt i hi') 1) =
        compose δ (Finsupp.single (Diagram.capAt (i + 2) (n := m + 2) (by omega)) 1)
          (Finsupp.single (Diagram.capAt 0 (Nat.zero_le m)) 1) := by
    rw [compose_single_single, compose_single_single, h₃, l₃, l₃']
  have e₄ : compose δ (Finsupp.single (Diagram.capAt 0 (Nat.zero_le m)) (1 : R))
      (Finsupp.single (Diagram.cupAt i hi') 1) =
        compose δ (Finsupp.single (Diagram.cupAt (i + 2) (n := m + 2) (by omega)) 1)
          (Finsupp.single (Diagram.capAt 0 (Nat.zero_le (m + 2))) 1) := by
    rw [compose_single_single, compose_single_single, h₄, l₄, l₄']
  rw [← e₁, ← e₂, ← compose_assoc, e₃, compose_assoc, e₄, compose_assoc]

/-- A cup below a cap at a neighbouring place is straightened. -/
theorem cupAt_capAt {i j m : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hij : j + 1 = i ∨ i + 1 = j) :
    compose δ (Finsupp.single (Diagram.cupAt j hj) (1 : R))
      (Finsupp.single (Diagram.capAt i hi) 1) = Finsupp.single (Diagram.id m) 1 := by
  obtain ⟨h, l⟩ := BarNatan.cupAt_comp_capAt hi hj hij
  rw [compose_single_single, h, l, pow_zero, one_mul, one_mul]

/-- A diagram without bottom points stands above a cup. -/
theorem exists_cupAt_above (n : ℕ) (d : Diagram 0 n) : n = 0 ∨ ∃ y : Diagram 2 n →₀ R,
    compose δ (Finsupp.single (Diagram.cupAt 0 (Nat.zero_le 0)) 1) y = Finsupp.single d 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact .inl hn
    right
    obtain ⟨a, ha⟩ : ∃ a, d.1 (Sum.inr ⟨0, hn⟩) = Sum.inr a := by
      rcases h : d.1 (Sum.inr ⟨0, hn⟩) with a | a
      · exact a.elim0
      · exact ⟨a, rfl⟩
    obtain ⟨j, hj, hd⟩ := d.2.exists_inr_succ ha
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    have hjn : j ≤ n := by omega
    obtain ⟨b, rfl⟩ := exists_comp_cupAt hjn d hd
    have hb : compose δ (Finsupp.single b (1 : R)) (Finsupp.single (Diagram.cupAt j hjn) 1) =
        Finsupp.single (b.comp (Diagram.cupAt j hjn)) 1 := by
      rw [compose_single_single, loops_cupAt, pow_zero, one_mul, one_mul]
    rcases ih n (by omega) b with rfl | ⟨y, hy⟩
    · obtain rfl : j = 0 := by omega
      obtain rfl : b = Diagram.id 0 := Subtype.ext (funext fun x => x.elim (·.elim0) (·.elim0))
      exact ⟨Finsupp.single (Diagram.id 2) 1, by rw [compose_id_right, ← hb, compose_id_left]⟩
    · exact ⟨compose δ y (Finsupp.single (Diagram.cupAt j hjn) 1), by
        rw [← compose_assoc, hy, hb]⟩

/-- The combination `c` of diagrams has `k` cups and the combination `c'` has `k` caps, both beside
`m` strands: `c` above `c'` is the product of the first `k` even generators, a generator above `c'`
can be moved below it, every combination stands above `c`, and `c'` can be cancelled from below. -/
structure IsCaps (k : ℕ) {m n : ℕ} (c : Diagram m n →₀ R) (c' : Diagram n m →₀ R) : Prop where
  cupCap_eq (φ : TemperleyLieb R δ n ≃ₐ[R] TL R δ n)
    (hφ : ∀ (i : ℕ) (hi : i + 1 < n), φ (e R δ n ⟨i, by omega⟩) = TL.gen R δ i hi) :
    φ (cupCap R δ n k) = compose δ c' c
  move (i : ℕ) (hi : i + 1 < m) (hi' : 2 * k + i + 1 < n) :
    compose δ c' (Finsupp.single (Diagram.cupCap i hi) 1) =
      compose δ (Finsupp.single (Diagram.cupCap (2 * k + i) hi') 1) c'
  exists_above (y : Diagram m n →₀ R) : ∃ w : Diagram n n →₀ R, compose δ c w = y
  exists_below (hm : 1 ≤ m) :
    ∃ b : Diagram m n →₀ R, compose δ b c' = Finsupp.single (Diagram.id m) 1
  injective : Function.Injective fun y : Diagram m n →₀ R => compose δ c' y

variable {δ} in
/-- One cup and one cap more. -/
theorem IsCaps.succ {k m n : ℕ} (hn : n = m + 2 + 2 * k) {c : Diagram (m + 2) n →₀ R}
    {c' : Diagram n (m + 2) →₀ R} (h : IsCaps δ k c c') :
    IsCaps δ (k + 1) (compose δ (Finsupp.single (Diagram.cupAt 0 (Nat.zero_le m)) 1) c)
      (compose δ c' (Finsupp.single (Diagram.capAt 0 (Nat.zero_le m)) 1)) where
  cupCap_eq φ hφ := by
    have hcap : compose δ (Finsupp.single (Diagram.capAt 0 (Nat.zero_le m)) (1 : R))
        (Finsupp.single (Diagram.cupAt 0 (Nat.zero_le m)) 1) =
          Finsupp.single (Diagram.cupCap 0 (by omega)) 1 := by
      obtain ⟨h, l⟩ := Diagram.capAt_comp_cupAt 0 (Nat.zero_le m)
      rw [compose_single_single, h, l, pow_zero, one_mul, one_mul]
    rw [compose_assoc, ← compose_assoc δ _ _ c, hcap, ← compose_assoc,
      h.move 0 (by omega) (by omega), compose_assoc, cupCap_succ δ n (by omega)]
    exact (map_mul φ _ _).trans
      (congrArg₂ (fun x y : TL R δ n => x * y) (h.cupCap_eq φ hφ) (hφ _ _))
  move i hi hi' := by
    rw [compose_assoc, capAt_gen, ← compose_assoc, h.move (i + 2) (by omega) (by omega),
      compose_assoc]
    have h : ∀ (j j' : ℕ) (hj : j + 1 < n) (hj' : j' + 1 < n), j = j' →
        Diagram.cupCap j hj = Diagram.cupCap j' hj' := by
      rintro j _ hj hj' rfl
      rfl
    rw [h (2 * k + (i + 2)) (2 * (k + 1) + i) (by omega) hi' (by omega)]
  exists_above y := by
    obtain ⟨y', hy'⟩ : ∃ y' : Diagram (m + 2) n →₀ R,
        compose δ (Finsupp.single (Diagram.cupAt 0 (Nat.zero_le m)) 1) y' = y := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · induction y using Finsupp.induction_linear with
        | zero => exact ⟨0, map_zero _⟩
        | add x y hx hy =>
          obtain ⟨x', rfl⟩ := hx
          obtain ⟨y', rfl⟩ := hy
          exact ⟨x' + y', map_add _ _ _⟩
        | single d r =>
          obtain ⟨y, hy⟩ := (exists_cupAt_above δ n d).resolve_left (by omega)
          exact ⟨r • y, by rw [map_smul, hy, Finsupp.smul_single, smul_eq_mul, mul_one]⟩
      · exact ⟨compose δ (Finsupp.single (Diagram.capAt 1 hm) 1) y, by
          rw [← compose_assoc, cupAt_capAt δ hm (Nat.zero_le m) (.inl rfl), compose_id_left]⟩
    obtain ⟨w, rfl⟩ := h.exists_above y'
    exact ⟨w, (compose_assoc δ _ _ _).trans hy'⟩
  exists_below hm := by
    obtain ⟨b, hb⟩ := h.exists_below (by omega)
    exact ⟨compose δ (Finsupp.single (Diagram.cupAt 1 hm) 1) b, by
      rw [compose_assoc, ← compose_assoc δ b, hb, compose_id_left,
        cupAt_capAt δ (Nat.zero_le m) hm (.inr rfl)]⟩
  injective := by
    have h' := h.injective.comp (ProjectorWeight.compose_capAt_injective δ (m := n)
      (Nat.zero_le m))
    refine fun y y' hy => h' ?_
    exact (compose_assoc δ _ _ _).symm.trans (Eq.trans hy (compose_assoc δ _ _ _))

/-- The caps and the cups exist. -/
theorem exists_isCaps (k : ℕ) : ∀ {m n : ℕ}, n = m + 2 * k →
    ∃ (c : Diagram m n →₀ R) (c' : Diagram n m →₀ R), IsCaps δ k c c' := by
  induction k with
  | zero =>
    rintro _ n rfl
    refine ⟨Finsupp.single (Diagram.id n) 1, Finsupp.single (Diagram.id n) 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro φ _
      have h : cupCap R δ n 0 = 1 := by
        rw [cupCap, dif_pos (by omega), List.ofFn_zero, List.prod_nil]
      rw [compose_id_left, h]
      exact map_one φ
    · intro i hi hi'
      have h : ∀ (j : ℕ) (hj : j + 1 < n), i = j → Diagram.cupCap i hi = Diagram.cupCap j hj := by
        rintro j hj rfl
        rfl
      rw [compose_id_left, h (2 * 0 + i) hi' (by omega)]
      exact (compose_id_right δ _).symm
    · exact fun y => ⟨y, compose_id_left δ y⟩
    · exact fun _ => ⟨_, compose_id_left δ _⟩
    · intro y y' hy
      simpa only [compose_id_left] using hy
  | succ k ih =>
    rintro m n hn
    obtain ⟨c, c', h⟩ := ih (m := m + 2) (n := n) (by omega)
    exact ⟨_, _, h.succ (by omega)⟩

/-- The two-sided ideal generated by the product `f_{k+1}` of the first `k + 1` even generators, as
the left ideal generated by the elements `f_{k+1} y`. -/
def cupIdeal (n k : ℕ) : Submodule (TemperleyLieb R δ n) (TemperleyLieb R δ n) :=
  Submodule.span _ (Set.range fun y => cupCap R δ n (k + 1) * y)

/-- The left ideal generated by the elements `f_{k+1} y` is also a right ideal. -/
theorem mul_mem_cupIdeal {n k : ℕ} {x : TemperleyLieb R δ n} (hx : x ∈ cupIdeal δ n k)
    (y : TemperleyLieb R δ n) : x * y ∈ cupIdeal δ n k := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact Submodule.subset_span ⟨z * y, (mul_assoc _ _ _).symm⟩
  | zero => exact (zero_mul y).symm ▸ Submodule.zero_mem _
  | add u v _ _ hu hv => exact (add_mul u v y).symm ▸ Submodule.add_mem _ hu hv
  | smul a u _ hu => exact (mul_assoc a u y).symm ▸ Submodule.smul_mem _ a hu

/-- The generators from the place `2k` on commute with `f_k`. -/
theorem commute_cupCap_of_le {n k j : ℕ} (hj : 2 * k ≤ j) (hn : j < n - 1) :
    Commute (cupCap R δ n k) (e R δ n ⟨j, hn⟩) := by
  unfold cupCap
  split_ifs with h
  · refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact e_comm δ n (by simp only; omega)
  · exact Commute.zero_left _

/-- The product of `f_k` with a generator from the place `2k` on lies in the ideal generated by
`f_{k+1}`. -/
theorem cupCap_mul_e_mem {n k : ℕ} (i : ℕ) (hn : 2 * k + i < n - 1) :
    cupCap R δ n k * e R δ n ⟨2 * k + i, hn⟩ ∈ cupIdeal δ n k := by
  induction i with
  | zero =>
    exact Submodule.subset_span ⟨1, (mul_one _).trans (cupCap_succ δ n (by omega))⟩
  | succ i ih =>
    have h := e_triple δ n (i := ⟨2 * k + (i + 1), hn⟩) (j := ⟨2 * k + i, by omega⟩)
      (Or.inr rfl)
    rw [← h, ← mul_assoc, ← mul_assoc, (commute_cupCap_of_le δ (by omega) hn).eq, mul_assoc (e ..)]
    exact mul_mem_cupIdeal δ (Submodule.smul_mem _ _ (ih (by omega))) _

variable {δ}

/-- The diagrams with an arc between two bottom points, above the caps, lie in the ideal. -/
theorem exists_mem_cupIdeal {k m n : ℕ} (hn : n = m + 2 * k) {c : Diagram m n →₀ R}
    {c' : Diagram n m →₀ R} (H : IsCaps δ k c c') {φ : TemperleyLieb R δ n ≃ₐ[R] TL R δ n}
    (hφ : ∀ (i : ℕ) (hi : i + 1 < n), φ (e R δ n ⟨i, by omega⟩) = TL.gen R δ i hi)
    {d : Diagram m n} {a a' : Fin m} (ha : d.1 (Sum.inl a) = Sum.inl a') :
    ∃ u ∈ cupIdeal δ n k, φ u = compose δ c' (Finsupp.single d 1) := by
  obtain ⟨i, hi, hd⟩ := d.2.exists_inl_succ ha
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have him : i ≤ m := by omega
  obtain ⟨b, rfl⟩ := exists_capAt_comp him d hd
  clear ha hd hi
  have hcap (i : ℕ) (hi : i ≤ m) : Finsupp.single ((Diagram.capAt i hi).comp b) (1 : R) =
      compose δ (Finsupp.single (Diagram.capAt i hi) 1) (Finsupp.single b 1) := by
    rw [compose_single_single, loops_capAt, pow_zero, one_mul, one_mul]
  let ψ : TemperleyLieb R δ n ≃ₗ[R] (Diagram n n →₀ R) := φ.toLinearEquiv
  have hψ (x y) : ψ (x * y) = compose δ (ψ y) (ψ x) := map_mul φ x y
  change ∃ u ∈ cupIdeal δ n k, ψ u = _
  induction i with
  | zero =>
    have H' := H.succ hn
    obtain ⟨w, hw⟩ := H'.exists_above (Finsupp.single b 1)
    obtain ⟨w, rfl⟩ := ψ.surjective w
    have h : ψ (cupCap R δ n (k + 1)) = _ := H'.cupCap_eq φ hφ
    refine ⟨w * cupCap R δ n (k + 1), ?_, ?_⟩
    · exact Submodule.smul_mem _ w (Submodule.subset_span ⟨1, mul_one _⟩)
    · simp only [hψ, h, hcap, ← hw, compose_assoc]
  | succ i ih =>
    obtain ⟨u, hu, hd⟩ := ih (by omega)
    have h₁ : Finsupp.single ((Diagram.capAt (i + 1) him).comp b) (1 : R) =
        compose δ (Finsupp.single (Diagram.cupCap (i + 1) (by omega)) 1)
          (Finsupp.single ((Diagram.capAt i (by omega)).comp b) 1) := by
      obtain ⟨h, l⟩ := Diagram.capAt_comp_cupAt (i + 1) him
      have h₂ : Finsupp.single (Diagram.cupCap (i + 1) (by omega)) (1 : R) =
          compose δ (Finsupp.single (Diagram.capAt (i + 1) him) 1)
            (Finsupp.single (Diagram.cupAt (i + 1) him) 1) := by
        rw [compose_single_single, h, l, pow_zero, one_mul, one_mul]
      rw [h₂, hcap, hcap, compose_assoc, ← compose_assoc δ (Finsupp.single (Diagram.cupAt _ _) 1),
        cupAt_capAt δ _ him (.inr rfl), compose_id_left]
    refine ⟨u * e R δ n ⟨2 * k + (i + 1), by omega⟩, mul_mem_cupIdeal δ hu _, ?_⟩
    have h₂ : ψ (e R δ n ⟨2 * k + (i + 1), by omega⟩) = Finsupp.single (Diagram.cupCap _ _) 1 :=
      hφ _ (by omega)
    rw [hψ, hd, h₁, h₂, ← compose_assoc, ← compose_assoc, H.move (i + 1) (by omega) (by omega)]

/-- A combination `c` of diagrams with `n - 2k` bottom and `n` top points such that every
combination of such diagrams arises by stacking an element of the algebra on `c`, and such that the
elements that are divided out in the standard module are those for which only diagrams with an arc
between two bottom points arise. -/
theorem exists_cup {n k : ℕ} (hk : 2 * k ≤ n) {φ : TemperleyLieb R δ n ≃ₐ[R] TL R δ n}
    (hφ : ∀ (i : ℕ) (hi : i + 1 < n), φ (e R δ n ⟨i, by omega⟩) = TL.gen R δ i hi) :
    ∃ c : TLCat.obj R δ (n - 2 * k) ⟶ TLCat.obj R δ n, (∀ y, ∃ x, c ≫ φ x = y) ∧
      ∀ x, x ∈ standardIdeal R δ n k ↔ c ≫ φ x ∈ capSubmodule R δ (n - 2 * k) n := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 * k := ⟨n - 2 * k, by omega⟩
  obtain rfl : n - 2 * k = m := by omega
  obtain ⟨c, c', H⟩ := exists_isCaps δ k hm
  let ψ : TemperleyLieb R δ n ≃ₗ[R] (Diagram n n →₀ R) := φ.toLinearEquiv
  have hψ (x y) : ψ (x * y) = compose δ (ψ y) (ψ x) := map_mul φ x y
  have hψ' (i : ℕ) (hi : i + 1 < n) : ψ (e R δ n ⟨i, by omega⟩) =
    Finsupp.single (Diagram.cupCap i hi) 1 := hφ i hi
  have h₂ : ψ (cupCap R δ n k) = compose δ c' c := H.cupCap_eq φ hφ
  refine ⟨c, fun y => ?_, fun x => ?_⟩
  · obtain ⟨w, hw⟩ := H.exists_above y
    exact ⟨ψ.symm w, (congrArg (compose δ c) (ψ.apply_symm_apply w)).trans hw⟩
  rw [mem_capSubmodule_iff]
  change x * cupCap R δ n k ∈ cupIdeal δ n k ↔ compose δ c (ψ x) ∈ capSpan R (n - 2 * k) n
  constructor
  · intro h
    have key (b : Diagram (n - 2 * k) n →₀ R) (z) (hz : z ∈ cupIdeal δ n k) :
        compose δ b (ψ z) ∈ capSpan R (n - 2 * k) n := by
      induction hz using Submodule.span_induction with
      | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add, map_add]; exact Submodule.add_mem _ hy hz
      | smul a z _ hz =>
        rw [smul_eq_mul, hψ, ← compose_assoc]
        exact compose_mem_capSpan δ hz _
      | mem z hz =>
        obtain ⟨y, rfl⟩ := hz
        by_cases hk' : 2 * (k + 1) ≤ n
        · -- the composite passes through fewer points
          obtain ⟨a, a', ha⟩ := exists_isCaps δ (k + 1) (m := n - 2 * (k + 1)) (n := n)
            (by omega)
          have hb : ψ (cupCap R δ n (k + 1)) = compose δ a' a := ha.cupCap_eq φ hφ
          have h0 : compose δ b (compose δ (ψ y) a') ∈
              capSpan R (n - 2 * k) (n - 2 * (k + 1)) := fun d _ =>
            Diagram.not_isMonic_of_lt d (by omega)
          have e := compose_mem_capSpan δ h0 a
          rwa [compose_assoc, compose_assoc, ← hb, ← hψ] at e
        · have h0 : cupCap R δ n (k + 1) = 0 := dif_neg hk'
          simp only [h0, zero_mul, map_zero]
          exact Submodule.zero_mem _
    have e₁ : ψ (x * cupCap R δ n k) = compose δ c' (compose δ c (ψ x)) := by
      rw [hψ, h₂, compose_assoc]
    rcases Nat.eq_zero_or_pos (n - 2 * k) with h0 | h0
    · -- no strand is left, and the ideal is zero
      have hI : cupIdeal δ n k = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨y, rfl⟩
        have h1 : cupCap R δ n (k + 1) = 0 := dif_neg (by omega)
        exact (congrArg (· * y) h1).trans (zero_mul y)
      rw [hI, Submodule.mem_bot] at h
      rw [h, map_zero] at e₁
      have e₂ : compose δ c (ψ x) = 0 := H.injective (e₁.symm.trans (map_zero _).symm)
      rw [e₂]
      exact Submodule.zero_mem _
    · obtain ⟨b, hb⟩ := H.exists_below h0
      have e := key b _ h
      rwa [e₁, ← compose_assoc, hb, compose_id_left] at e
  · intro h
    have hmul {u : TemperleyLieb R δ n} (hu : u ∈ cupIdeal δ n k) (r : R) :
        r • u ∈ cupIdeal δ n k := by
      rw [← one_mul u, ← smul_mul_assoc]
      exact Submodule.smul_mem _ _ hu
    have key (y : Diagram (n - 2 * k) n →₀ R) (hy : y ∈ capSpan R (n - 2 * k) n) :
        ψ.symm (compose δ c' y) ∈ cupIdeal δ n k := by
      have hy' : y ∈ Submodule.span R
          ((fun d => Finsupp.single d (1 : R)) '' {d | ¬ d.IsMonic}) := by
        rw [← Finsupp.supported_eq_span_single]
        exact hy
      clear hy
      induction hy' using Submodule.span_induction with
      | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [map_add, map_add]; exact Submodule.add_mem _ hy hz
      | smul r y _ hy => rw [map_smul, map_smul]; exact hmul hy r
      | mem y hy =>
        obtain ⟨d, hd, rfl⟩ := hy
        obtain ⟨a, a', ha⟩ := (Diagram.not_isMonic_iff d).1 hd
        obtain ⟨u, hu, hd⟩ := exists_mem_cupIdeal hm H hφ ha
        rwa [← hd, show φ u = ψ u from rfl, LinearEquiv.symm_apply_apply]
    have e := key _ h
    rwa [← compose_assoc, ← h₂, ← hψ, LinearEquiv.symm_apply_apply] at e

/-- **The two standard modules agree**, for `2k ≤ n` and every loop value: the quotient of the
presented algebra on which the braid group acts is the standard module of the algebra of diagrams,
and the isomorphism respects the actions of the two algebras. -/
theorem exists_standardModule_equiv {n k : ℕ} (hk : 2 * k ≤ n) :
    ∃ (φ : TemperleyLieb R δ n ≃ₐ[R] TL R δ n)
      (ψ : TemperleyLieb.StandardModule R δ n k ≃+ TemperleyLiebB.StandardModule R δ n k),
      (∀ (i : ℕ) (hi : i + 1 < n), φ (e R δ n ⟨i, by omega⟩) = TL.gen R δ i hi) ∧
        ∀ x v, ψ (x • v) = φ x • ψ v := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv δ n
  obtain ⟨c, hc, hmem⟩ := exists_cup hk hφ
  let σ : TemperleyLieb R δ n →+* End (TLCat.obj R δ n) := φ.toRingEquiv.toRingHom
  let θ : TemperleyLieb R δ n →ₛₗ[σ] (TLCat.obj R δ (n - 2 * k) ⟶ TLCat.obj R δ n) :=
    { toFun := fun x => c ≫ σ x
      map_add' := fun x y => by rw [map_add, Preadditive.comp_add]
      map_smul' := fun x y => by rw [smul_eq_mul, map_mul, End.mul_def, End.smul_right,
        Category.assoc] }
  let ψ := Submodule.mapQ (standardIdeal R δ n k) (capSubmodule R δ (n - 2 * k) n) θ
    fun x hx => (hmem x).1 hx
  have hψ : Function.Bijective ψ := by
    constructor
    · refine (injective_iff_map_eq_zero ψ).2 fun v hv => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (Submodule.Quotient.mk_eq_zero _).2
        ((hmem x).2 ((Submodule.Quotient.mk_eq_zero _).1 hv))
    · intro v
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      obtain ⟨x, rfl⟩ := hc y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  exact ⟨φ, AddEquiv.ofBijective ψ hψ, hφ, fun x v => ψ.map_smulₛₗ x v⟩

/-- On fewer than `2k` strands the standard module with `k` arcs of the presented algebra is zero.
-/
theorem subsingleton_standardModule {n k : ℕ} (hk : n < 2 * k) :
    Subsingleton (TemperleyLieb.StandardModule R δ n k) := by
  have h : cupCap R δ n k = 0 := dif_neg (by omega)
  refine Submodule.Quotient.subsingleton_iff.2 ((Submodule.eq_top_iff').2 fun x => ?_)
  change x * cupCap R δ n k ∈ cupIdeal δ n k
  rw [h, mul_zero]
  exact Submodule.zero_mem _

/-- The standard module with `k` arcs on `n` strands has a basis indexed by the diagrams with
`n - 2k` bottom and `n` top points without an arc between two bottom points. -/
theorem nonempty_standardModule_equiv {n k : ℕ} (hk : 2 * k ≤ n) :
    Nonempty (TemperleyLieb.StandardModule R δ n k ≃ₗ[R] (MonicDiagram (n - 2 * k) n → R)) := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv δ n
  obtain ⟨c, hc, hmem⟩ := exists_cup hk hφ
  let θ : TemperleyLieb R δ n →ₗ[R] (MonicDiagram (n - 2 * k) n → R) :=
    LinearMap.pi fun d => (Finsupp.lapply d.1 : (Diagram (n - 2 * k) n →₀ R) →ₗ[R] R) ∘ₗ
      compose δ c ∘ₗ φ.toLinearMap
  have hker : LinearMap.ker θ = (standardIdeal R δ n k).restrictScalars R := by
    ext x
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, hmem, mem_capSubmodule_iff]
    refine ⟨fun h d hd hm => Finsupp.mem_support_iff.1 hd (congrFun h ⟨d, hm⟩), fun h => ?_⟩
    exact funext fun d => Finsupp.notMem_support_iff.1 fun hd => h hd d.2
  have hsurj : Function.Surjective θ := by
    intro y
    let z : Diagram (n - 2 * k) n →₀ R := Finsupp.equivFunOnFinite.symm fun d =>
      if h : d.IsMonic then y ⟨d, h⟩ else 0
    obtain ⟨x, hx⟩ := hc z
    replace hx : compose δ c (φ x) = z := hx
    exact ⟨x, funext fun d => (DFunLike.congr_fun hx d.1).trans (dif_pos d.2)⟩
  exact ⟨(Submodule.Quotient.restrictScalarsEquiv R (standardIdeal R δ n k)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ θ.quotKerEquivOfSurjective hsurj⟩

end Published2.Links.JonesPath
