import Canon.GarsideBaxter.DualArtin
import Canon.Lemmas.Coxeter.ArtinTits
import Canon.Lemmas.GarsideBaxter.Artin.Hurwitz
import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization

/-!
# The map from the Artin group to the dual Artin group

For a Coxeter element `w` the simple reflections lie in `[1, w]`, their generators in the dual
Artin group satisfy the braid relations, and they generate it by Hurwitz transitivity. Conversely
a function on the reflections of `[1, w]` with constant product on reduced factorisations of `w`
extends to the dual Artin group.

* `GarsideBaxter.DualArtinGroup.exists_braidGroupHom_surjective`: the map and its surjectivity.
* `GarsideBaxter.DualArtinGroup.exists_hom_of_prod_eq`: maps out of the dual Artin group.
-/

namespace GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- The members of a reduced factorisation of `w` lie in `[1, w]`. -/
theorem IsReducedFactorization.mem_reflectionInterval {L : List W}
    (h : IsReducedFactorization cs w L) {r : W} (hr : r ∈ L) : r ∈ reflectionInterval cs w := by
  have hb := h.isReflectionBelow hr
  rw [GarsideBaxter.mem_reflectionInterval, hb.isReflection.inv,
    reflectionLength_of_isReflection hb.isReflection]
  have := hb.length_mul
  omega

/-- A reduced factorisation is a word in the reflections of the interval. -/
theorem IsReducedFactorization.exists_map_val {L : List W} (h : IsReducedFactorization cs w L) :
    ∃ L' : List (IntervalReflection cs w), L'.map Subtype.val = L :=
  ⟨L.pmap (fun r hr => ⟨r, h.isReflection r hr, h.mem_reflectionInterval hr⟩) fun _ hr => hr,
    by simp⟩

/-- A reflection in the interval begins some reduced factorisation of `w`. -/
theorem exists_isReducedFactorization_cons (r : IntervalReflection cs w) :
    ∃ L, IsReducedFactorization cs w (r.1 :: L) := by
  obtain ⟨L, hL⟩ := exists_isReducedFactorization cs (r.1 * w)
  refine ⟨L, IsReflectionBelow.cons ⟨r.2.1, ?_⟩ hL⟩
  have h := (GarsideBaxter.mem_reflectionInterval cs).1 r.2.2
  rw [reflectionLength_of_isReflection r.2.1, r.2.1.inv] at h
  omega

/-- Replacing the first two letters by a pair with the same product keeps a factorisation
reduced. -/
theorem IsReducedFactorization.replace_pair {a b c d : W} {q : List W}
    (h : IsReducedFactorization cs w (a :: b :: q)) (hc : cs.IsReflection c)
    (hd : cs.IsReflection d) (e : a * b = c * d) :
    IsReducedFactorization cs w (c :: d :: q) where
  isReflection := List.forall_mem_cons.2 ⟨hc, List.forall_mem_cons.2
    ⟨hd, fun t ht => h.isReflection t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))⟩⟩
  prod_eq := by rw [← h.prod_eq]; simp only [List.prod_cons, ← mul_assoc, e]
  length_eq := by simpa using h.length_eq

/-- The two kinds of neighbours in the chain of conjugates of a pair by its product have the
product of the pair as their product. -/
theorem mul_conj_pow_eq {G : Type*} [Group G] (x y : G) (k : ℕ) :
    (x * y)⁻¹ ^ k * x * (x * y) ^ k * ((x * y)⁻¹ ^ k * y * (x * y) ^ k) = x * y ∧
      (x * y)⁻¹ ^ k * y * (x * y) ^ k * ((x * y)⁻¹ ^ (k + 1) * x * (x * y) ^ (k + 1)) = x * y := by
  have hc : ((x * y) ^ k)⁻¹ * (x * y) * (x * y) ^ k = x * y := by
    rw [mul_assoc, (Commute.self_pow (x * y) k).eq, inv_mul_cancel_left]
  constructor
  · conv_rhs => rw [← hc]
    rw [inv_pow]
    simp only [mul_assoc, mul_inv_cancel_left]
  · conv_rhs => rw [← hc]
    rw [pow_succ (x * y)⁻¹, pow_succ' (x * y), inv_pow]
    simp [mul_assoc]

namespace DualArtinGroup

/-- Two reduced factorisations of `w` give the same element of the dual Artin group. -/
theorem prod_map_of_eq {L L' : List (IntervalReflection cs w)}
    (h : IsReducedFactorization cs w (L.map Subtype.val))
    (h' : IsReducedFactorization cs w (L'.map Subtype.val)) :
    (L.map (of cs w)).prod = (L'.map (of cs w)).prod := by
  have hp : intervalWordProd cs L = w := h.prod_eq
  have hl : L.length = reflectionLength cs w := by simpa using h.length_eq
  have hl' : L'.length = reflectionLength cs w := by simpa using h'.length_eq
  exact prod_of_eq cs (hp.trans h'.prod_eq.symm)
    (by rw [hp]; exact self_mem_reflectionInterval cs w)
    (by rw [hp, hl]) (by omega)

/-- Two pairs with equal products that begin reduced factorisations give equal products of
generators. -/
theorem of_mul_of_eq {a b c d : IntervalReflection cs w} {q : List W}
    (h : IsReducedFactorization cs w (a.1 :: b.1 :: q)) (e : a.1 * b.1 = c.1 * d.1) :
    of cs w a * of cs w b = of cs w c * of cs w d := by
  have h' := h.replace_pair c.2.1 d.2.1 e
  obtain ⟨L, hL⟩ := h.exists_map_val
  obtain _ | ⟨a', _ | ⟨b', q'⟩⟩ := L
  · simp at hL
  · simp at hL
  simp only [List.map_cons, List.cons.injEq, Subtype.val_inj] at hL
  obtain ⟨rfl, rfl, rfl⟩ := hL
  have := prod_map_of_eq (L := a' :: b' :: q') (L' := c :: d :: q') h h'
  simpa [← mul_assoc] using this

/-- A function on the reflections of the interval with constant product on the reduced
factorisations of `w` extends to the dual Artin group. -/
theorem exists_hom_of_prod_eq {G : Type*} [Group G] (f : IntervalReflection cs w → G) (P : G)
    (hf : ∀ L : List (IntervalReflection cs w),
      IsReducedFactorization cs w (L.map Subtype.val) → (L.map f).prod = P) :
    ∃ ψ : DualArtinGroup cs w →* G, ∀ r, ψ (of cs w r) = f r := by
  suffices hrel : ∀ x ∈ dualArtinRelators cs w, FreeGroup.lift f x = 1 from
    ⟨PresentedGroup.toGroup hrel, fun r => PresentedGroup.toGroup.of hrel⟩
  rintro x ⟨l, l', he, hu, hlen, hlen', rfl⟩
  obtain ⟨v, hv⟩ := exists_isReducedFactorization cs ((intervalWordProd cs l)⁻¹ * w)
  have hadd := (GarsideBaxter.mem_reflectionInterval cs).1 hu
  have hfull : ∀ m : List (IntervalReflection cs w),
      intervalWordProd cs m = intervalWordProd cs l → m.length = l.length →
      IsReducedFactorization cs w (m.map Subtype.val ++ v) := fun m hm hml => by
    refine ⟨fun t ht => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 ht
        exact r.2.1
      · exact hv.isReflection t ht
    · rw [List.prod_append, hv.prod_eq, show (m.map Subtype.val).prod = _ from hm,
        mul_inv_cancel_left]
    · rw [List.length_append, List.length_map, hml, hv.length_eq, ← hlen, hadd]
  obtain ⟨L, hL⟩ := (hfull l rfl rfl).exists_map_val
  obtain ⟨L₁, L₂, rfl, hL₁, hL₂⟩ := List.map_eq_append_iff.1 hL
  subst hL₂
  obtain rfl : L₁ = l := List.map_injective_iff.2 Subtype.val_injective hL₁
  have h1 := hf (L₁ ++ L₂) (by simpa using hfull L₁ rfl rfl)
  have h2 := hf (l' ++ L₂) (by simpa using hfull l' he.symm hlen')
  rw [List.map_append, List.prod_append] at h1 h2
  simp only [map_mul, map_inv, map_list_prod, List.map_map, mul_inv_eq_one]
  simpa [Function.comp_def] using mul_right_cancel (h1.trans h2.symm)

variable [Finite B] {l : List B} (hl : l.Nodup) (hw : cs.wordProd l = w)

include hl hw

/-- The word is a reduced factorisation of its product. -/
theorem isReducedFactorization_map_simple : IsReducedFactorization cs w (l.map cs.simple) :=
  ⟨fun t ht => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht; exact cs.isReflection_simple i, hw,
    by rw [List.length_map, ← hw, reflectionLength_wordProd cs hl]⟩

/-- Of two letters of the word the earlier and the later begin a reduced factorisation. -/
theorem exists_factorization_pair {i j : B} {p m r : List B}
    (he : l = p ++ i :: (m ++ j :: r)) :
    ∃ q, IsReducedFactorization cs w (cs.simple i :: cs.simple j :: q) := by
  have h0 := isReducedFactorization_map_simple hl hw
  subst he
  refine ⟨(p.map fun x => (cs.simple i * cs.simple j)⁻¹ * cs.simple x *
      (cs.simple i * cs.simple j)) ++
    ((m.map fun x => (cs.simple j)⁻¹ * cs.simple x * cs.simple j) ++ r.map cs.simple), ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.mem_map]
    rintro t (rfl | rfl | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩ | ⟨x, -, rfl⟩)
    any_goals exact cs.isReflection_simple _
    · simpa using (cs.isReflection_simple x).conj (cs.simple i * cs.simple j)⁻¹
    · simpa using (cs.isReflection_simple x).conj (cs.simple j)⁻¹
  · have hc : ∀ (g : W) (ω : List B),
        (ω.map fun x => g⁻¹ * cs.simple x * g).prod = g⁻¹ * (ω.map cs.simple).prod * g := by
      intro g ω
      induction ω with
      | nil => simp
      | cons x ω ih =>
        rw [List.map_cons, List.prod_cons, ih]
        simp [mul_assoc]
    rw [← h0.prod_eq]
    simp only [List.prod_cons, List.prod_append, hc, List.map_append, List.map_cons]
    simp [mul_assoc]
  · rw [← h0.length_eq]
    simp only [List.length_cons, List.length_append, List.length_map]
    omega

omit [Finite B] hl hw in
/-- **Braid relations.** The generators of two reflections that begin a reduced factorisation
and whose product has order dividing `m` satisfy the braid relation of length `m`. -/
theorem of_braid_relation {s t : IntervalReflection cs w} {q : List W}
    (h : IsReducedFactorization cs w (s.1 :: t.1 :: q)) {m : ℕ} (hm : (s.1 * t.1) ^ m = 1) :
    (if Even m then 1 else of cs w t) * (of cs w s * of cs w t) ^ (m / 2) =
      (if Even m then 1 else of cs w s) * (of cs w t * of cs w s) ^ (m / 2) := by
  set g := s.1 * t.1 with hg
  set c := of cs w s * of cs w t with hc
  have hsq : s.1 * s.1 = 1 := s.2.1.mul_self
  have htq : t.1 * t.1 = 1 := t.2.1.mul_self
  have hgi : g⁻¹ = t.1 * s.1 := by rw [hg, mul_inv_rev, s.2.1.inv, t.2.1.inv]
  have key : ∀ k : ℕ, ∃ a b : IntervalReflection cs w,
      a.1 = g⁻¹ ^ k * s.1 * g ^ k ∧ b.1 = g⁻¹ ^ k * t.1 * g ^ k ∧
        IsReducedFactorization cs w (a.1 :: b.1 :: q) ∧
        of cs w a = c⁻¹ ^ k * of cs w s * c ^ k ∧ of cs w b = c⁻¹ ^ k * of cs w t * c ^ k := by
    intro k
    induction k with
    | zero => exact ⟨s, t, by simp, by simp, h, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨a, b, ha, hb, hab, ha', hb'⟩ := ih
      have hrefl : ∀ {u : W}, cs.IsReflection u → ∀ n : ℕ,
          cs.IsReflection (g⁻¹ ^ n * u * g ^ n) := fun hu n => by
        simpa using hu.conj (g⁻¹ ^ n)
      have eW : a.1 * b.1 = b.1 * (g⁻¹ ^ (k + 1) * s.1 * g ^ (k + 1)) := by
        rw [ha, hb, hg, (mul_conj_pow_eq s.1 t.1 k).1, (mul_conj_pow_eq s.1 t.1 k).2]
      have h1 := hab.replace_pair b.2.1 (hrefl s.2.1 (k + 1)) eW
      obtain ⟨a', ha''⟩ : ∃ a' : IntervalReflection cs w,
          a'.1 = g⁻¹ ^ (k + 1) * s.1 * g ^ (k + 1) :=
        ⟨⟨_, hrefl s.2.1 (k + 1), h1.mem_reflectionInterval (by simp)⟩, rfl⟩
      have eW' : b.1 * (g⁻¹ ^ (k + 1) * s.1 * g ^ (k + 1)) =
          a'.1 * (g⁻¹ ^ (k + 1) * t.1 * g ^ (k + 1)) := by
        rw [hb, ha'', hg, (mul_conj_pow_eq s.1 t.1 k).2, (mul_conj_pow_eq s.1 t.1 (k + 1)).1]
      have h2 := h1.replace_pair a'.2.1 (hrefl t.2.1 (k + 1)) eW'
      obtain ⟨b', hb''⟩ : ∃ b' : IntervalReflection cs w,
          b'.1 = g⁻¹ ^ (k + 1) * t.1 * g ^ (k + 1) :=
        ⟨⟨_, hrefl t.2.1 (k + 1), h2.mem_reflectionInterval (by simp)⟩, rfl⟩
      have e1 : of cs w a * of cs w b = of cs w b * of cs w a' :=
        of_mul_of_eq hab (ha''.symm ▸ eW)
      have h1' : IsReducedFactorization cs w (b.1 :: a'.1 :: q) := ha''.symm ▸ h1
      have e2 : of cs w b * of cs w a' = of cs w a' * of cs w b' :=
        of_mul_of_eq h1' (by rw [ha'', hb'']; exact ha'' ▸ eW')
      have ec : of cs w a * of cs w b = c := by
        rw [ha', hb', hc]
        exact (mul_conj_pow_eq _ _ k).1
      have ea : of cs w a' = c⁻¹ ^ (k + 1) * of cs w s * c ^ (k + 1) := by
        refine mul_left_cancel (a := of cs w b) ?_
        rw [← e1, ec, hb', hc]
        exact (mul_conj_pow_eq _ _ k).2.symm
      refine ⟨a', b', ha'', hb'', by rw [hb'']; exact h2, ea, ?_⟩
      refine mul_left_cancel (a := of cs w a') ?_
      rw [← e2, ← e1, ec, ea, hc]
      exact (mul_conj_pow_eq _ _ (k + 1)).1.symm
  have hconj : ∀ k : ℕ, g⁻¹ ^ k * s.1 = s.1 * g ^ k ∧ g⁻¹ ^ k * t.1 = t.1 * g ^ k := by
    have h1 : SemiconjBy s.1 g g⁻¹ := by
      rw [SemiconjBy, hgi, hg, ← mul_assoc, hsq, one_mul, mul_assoc, hsq, mul_one]
    have h2 : SemiconjBy t.1 g g⁻¹ := by
      rw [SemiconjBy, hgi, hg, mul_assoc t.1 s.1, ← mul_assoc]
    exact fun k => ⟨(h1.pow_right k).eq.symm, (h2.pow_right k).eq.symm⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · obtain ⟨a, b, ha, -, -, ha', -⟩ := key k
    have has : a = s := Subtype.ext (by
      rw [ha, (hconj k).1, mul_assoc, ← pow_add, ← two_mul, hm, mul_one])
    rw [has, inv_pow, mul_assoc, eq_inv_mul_iff_mul_eq] at ha'
    simp only [even_two_mul, if_true, one_mul, Nat.mul_div_cancel_left _ two_pos]
    have hconj' : SemiconjBy (of cs w s) (of cs w t * of cs w s) c := by
      simp [SemiconjBy, hc, mul_assoc]
    rw [← mul_right_inj (of cs w s), (hconj'.pow_right k).eq]
    exact ha'.symm
  · obtain ⟨a, b, -, hb, -, -, hb'⟩ := key k
    have hbs : b = s := Subtype.ext (by
      have hg2 : g ^ (2 * k) = g⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← pow_succ])
      rw [hb, (hconj k).2, mul_assoc, ← pow_add, ← two_mul, hg2, hgi, ← mul_assoc, htq, one_mul])
    rw [hbs, inv_pow, mul_assoc, eq_inv_mul_iff_mul_eq] at hb'
    have hconj' : SemiconjBy (of cs w s) (of cs w t * of cs w s) c := by
      simp [SemiconjBy, hc, mul_assoc]
    simp only [Nat.not_even_bit1, if_false, show (2 * k + 1) / 2 = k by omega]
    rw [← hb', (hconj'.pow_right k).eq]

/-- The simple reflections of the word lie in `[1, w]`. -/
theorem simple_mem_reflectionInterval {i : B} (hi : i ∈ l) :
    cs.simple i ∈ reflectionInterval cs w :=
  (isReducedFactorization_map_simple hl hw).mem_reflectionInterval (List.mem_map_of_mem hi)

/-- A family of generators satisfies the braid relation of an ordered pair of letters. -/
theorem braidWord_prod_eq (hS : ∀ i, cs.simple i ∈ reflectionInterval cs w) {i j : B}
    {p m r : List B} (he : l = p ++ i :: (m ++ j :: r)) :
    ((CoxeterSystem.braidWord M i j).map
        fun x => of cs w ⟨cs.simple x, cs.isReflection_simple x, hS x⟩).prod =
      ((CoxeterSystem.braidWord M j i).map
        fun x => of cs w ⟨cs.simple x, cs.isReflection_simple x, hS x⟩).prod := by
  obtain ⟨q, hq⟩ := exists_factorization_pair hl hw he
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, CoxeterMatrix.prod_map_alternatingWord,
    CoxeterMatrix.prod_map_alternatingWord, M.symmetric j i]
  exact of_braid_relation (s := ⟨_, cs.isReflection_simple i, hS i⟩)
    (t := ⟨_, cs.isReflection_simple j, hS j⟩) hq
    (cs.simple_mul_simple_pow i j)

/-- **The map from the Artin group.** For a Coxeter element the assignment of `[s]` to a standard
generator is a surjective homomorphism. -/
theorem exists_braidGroupHom_surjective (hmem : ∀ i, i ∈ l) :
    ∃ φ : M.BraidGroup →* DualArtinGroup cs w,
      (∀ i, φ (M.braidGenerator i) = of cs w
        ⟨cs.simple i, cs.isReflection_simple i, simple_mem_reflectionInterval hl hw (hmem i)⟩) ∧
      Function.Surjective φ := by
  set hS := fun i => simple_mem_reflectionInterval hl hw (hmem i)
  set f : B → DualArtinGroup cs w :=
    fun i => of cs w ⟨cs.simple i, cs.isReflection_simple i, hS i⟩ with hf
  have hrel : ∀ x ∈ M.braidRelationsSet, FreeGroup.lift f x = 1 := by
    rintro x ⟨⟨i, j⟩, rfl⟩
    have key : ((CoxeterSystem.braidWord M i j).map f).prod =
        ((CoxeterSystem.braidWord M j i).map f).prod := by
      by_cases hij : i = j
      · rw [hij]
      obtain ⟨p, r, he⟩ := List.append_of_mem (hmem i)
      rcases List.mem_append.1 (he ▸ hmem j : j ∈ p ++ i :: r) with hj | hj
      · obtain ⟨p', m', rfl⟩ := List.append_of_mem hj
        exact (braidWord_prod_eq hl hw hS (p := p') (m := m') (r := r) (by simp [he])).symm
      · obtain hj | hj := List.mem_cons.1 hj
        · exact absurd hj.symm hij
        · obtain ⟨m', r', rfl⟩ := List.append_of_mem hj
          exact braidWord_prod_eq hl hw hS he
    simp only [Function.uncurry, CoxeterMatrix.braidRelation, map_mul, map_inv, map_list_prod,
      List.map_map, mul_inv_eq_one]
    simpa [Function.comp_def] using key
  refine ⟨PresentedGroup.toGroup hrel, fun i => PresentedGroup.toGroup.of hrel, ?_⟩
  set K := (PresentedGroup.toGroup hrel).range
  suffices hK : ∀ r, of cs w r ∈ K by
    intro x
    obtain ⟨y, hy⟩ : x ∈ K := PresentedGroup.induction_on x fun z => by
      induction z using FreeGroup.induction_on with
      | C1 => exact one_mem K
      | of r => exact hK r
      | inv_of r h => rw [map_inv]; exact K.inv_mem h
      | mul u v hu hv => rw [map_mul]; exact K.mul_mem hu hv
    exact ⟨y, hy⟩
  -- The reduced factorisations with all generators in `K` are closed under Hurwitz moves.
  have hmove : ∀ L L' : List W, Braid.HurwitzReach L L' → IsReducedFactorization cs w L →
      ((∀ r : IntervalReflection cs w, r.1 ∈ L → of cs w r ∈ K) ↔
        ∀ r : IntervalReflection cs w, r.1 ∈ L' → of cs w r ∈ K) := by
    intro L L' h
    refine HurwitzReach.induction (h := h) (motive := fun x y => IsReducedFactorization cs w x →
      ((∀ r : IntervalReflection cs w, r.1 ∈ x → of cs w r ∈ K) ↔
        ∀ r : IntervalReflection cs w, r.1 ∈ y → of cs w r ∈ K)) ?_ ?_ ?_ ?_
    · exact fun x _ => Iff.rfl
    · intro p q a b hfact
      have hfact' : IsReducedFactorization cs w (p ++ (a * b * a⁻¹) :: a :: q) := by
        have he := HurwitzReach.move p q a b
        exact ⟨(HurwitzReach.forall_mem_iff (fun g x => cs.isReflection_conj_iff g x) he).1
            hfact.isReflection,
          he.prod_eq.trans hfact.prod_eq, he.length_eq.trans hfact.length_eq⟩
      obtain ⟨L, hL⟩ := hfact.exists_map_val
      obtain ⟨L', hL'⟩ := hfact'.exists_map_val
      have hmain := prod_map_of_eq (hL.symm ▸ hfact) (hL'.symm ▸ hfact')
      obtain ⟨P, Q, rfl, hP, hQ⟩ := List.map_eq_append_iff.1 hL
      obtain ⟨A, Q₁, rfl, hA, hQ₁⟩ := List.map_eq_cons_iff.1 hQ
      obtain ⟨A', Q₂, rfl, hA', hQ₂⟩ := List.map_eq_cons_iff.1 hQ₁
      obtain ⟨P', R, rfl, hP', hR⟩ := List.map_eq_append_iff.1 hL'
      obtain ⟨C, R₁, rfl, hC, hR₁⟩ := List.map_eq_cons_iff.1 hR
      obtain ⟨C', R₂, rfl, hC', hR₂⟩ := List.map_eq_cons_iff.1 hR₁
      obtain rfl : P' = P := List.map_injective_iff.2 Subtype.val_injective (hP'.trans hP.symm)
      obtain rfl : R₂ = Q₂ := List.map_injective_iff.2 Subtype.val_injective (hR₂.trans hQ₂.symm)
      obtain rfl : C' = A := Subtype.ext (hC'.trans hA.symm)
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        mul_left_cancel_iff] at hmain
      rw [← mul_assoc, ← mul_assoc, mul_right_cancel_iff] at hmain
      rw [← hC, ← hA', ← hA]
      simp only [List.mem_append, List.mem_cons]
      constructor <;> intro hall r hr
      · rcases hr with hr | hr | hr | hr
        · exact hall r (Or.inl hr)
        · obtain rfl : r = C := Subtype.ext hr
          have h1 := K.mul_mem (K.mul_mem (hall C' (Or.inr (Or.inl rfl)))
            (hall A' (Or.inr (Or.inr (Or.inl rfl))))) (K.inv_mem (hall C' (Or.inr (Or.inl rfl))))
          rwa [hmain, mul_inv_cancel_right] at h1
        · exact hall r (Or.inr (Or.inl hr))
        · exact hall r (Or.inr (Or.inr (Or.inr hr)))
      · rcases hr with hr | hr | hr | hr
        · exact hall r (Or.inl hr)
        · exact hall r (Or.inr (Or.inr (Or.inl hr)))
        · obtain rfl : r = A' := Subtype.ext hr
          have h1 := K.mul_mem (K.inv_mem (hall C' (Or.inr (Or.inr (Or.inl rfl)))))
            (K.mul_mem (hall C (Or.inr (Or.inl rfl))) (hall C' (Or.inr (Or.inr (Or.inl rfl)))))
          rwa [← hmain, inv_mul_cancel_left] at h1
        · exact hall r (Or.inr (Or.inr (Or.inr hr)))
    · intro x y hxy ih hy
      exact (ih ⟨(HurwitzReach.forall_mem_iff (fun g z => cs.isReflection_conj_iff g z) hxy).2
          hy.isReflection,
        hxy.prod_eq.symm.trans hy.prod_eq, hxy.length_eq.symm.trans hy.length_eq⟩).symm
    · intro x y z hxy ih ih' hx
      exact (ih hx).trans (ih'
        ⟨(HurwitzReach.forall_mem_iff (fun g u => cs.isReflection_conj_iff g u) hxy).1
            hx.isReflection,
          hxy.prod_eq.trans hx.prod_eq, hxy.length_eq.trans hx.length_eq⟩)
  intro r
  obtain ⟨L, hL⟩ := exists_isReducedFactorization_cons r
  have he := hurwitzReach_map_simple cs hl hL.isReflection (hL.prod_eq.trans hw.symm)
    (by rw [hL.length_eq, ← hw, reflectionLength_wordProd cs hl])
  refine (hmove _ _ he hL).2 ?_ r List.mem_cons_self
  intro r' hr'
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hr'
  obtain rfl : r' = ⟨cs.simple i, cs.isReflection_simple i, hS i⟩ := Subtype.ext hi.symm
  exact ⟨M.braidGenerator i, PresentedGroup.toGroup.of hrel⟩

end DualArtinGroup

end GarsideBaxter
