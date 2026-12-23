import Canon.Lemmas.TemperleyLieb.ProjectorWeight
import Canon.Lemmas.TemperleyLieb.NegligibleIdeal

/-!
# Projector weights and Jones–Wenzl idempotents

A projector weight (`TemperleyLiebB.IsProjectorWeight`) is a weight on the pairings of the `2 N`
end points of a strip; a Jones–Wenzl idempotent (`TemperleyLiebB.IsJonesWenzlIdempotent`) is an
element of the Temperley–Lieb algebra on `N` strands.  An element of the algebra is compared with
its weight, which sends a diagram to its coefficient and every other map to zero.

* `Published2.Links.ProjectorWeight.isProjectorWeight_weight`: the weight of a Jones–Wenzl
  idempotent is a projector weight, for every loop value in every commutative ring.
* `Published2.Links.ProjectorWeight.isProjectorWeight_iff`: over a field, when the Chebyshev
  values `Δ 0, …, Δ (N - 1)` at the loop value do not vanish, the projector weights are exactly
  the weights of the Jones–Wenzl idempotents.
* `Published2.Links.ProjectorWeight.isProjectorWeight_one_of_zero`: at the loop value `0` there
  are other projector weights, already on two strands.
-/

namespace Published2.Links.ProjectorWeight

open TemperleyLiebB Sum StateCircles CategoryTheory

section Ring

variable {K : Type*} [CommRing K] {N : ℕ}

open Classical in
/-- A combination of diagrams as a weight on all maps of the `2 N` end points: the weight of a
diagram is its coefficient, and a map that is no diagram has weight zero. -/
noncomputable def weight (x : Diagram N N →₀ K) (κ : Fin N ⊕ Fin N → Fin N ⊕ Fin N) : K :=
  if h : IsDiagram κ then x ⟨κ, h⟩ else 0

variable (δ : K) (x : Diagram N N →₀ K)

/-- The weight of a diagram is its coefficient. -/
theorem weight_val (d : Diagram N N) : weight x d.1 = x d :=
  dif_pos d.2

variable {x} in
/-- Only diagrams have a weight. -/
theorem isDiagram_of_weight_ne_zero {κ : Fin N ⊕ Fin N → Fin N ⊕ Fin N}
    (h : weight x κ ≠ 0) : IsDiagram κ :=
  not_not.1 fun hκ => h (dif_neg hκ)

/-- Closing up the weight of a combination of diagrams is closing up the combination. -/
theorem sum_weight_mul (P : Fin N ⊕ Fin N → Fin N ⊕ Fin N) :
    ∑ κ, weight x κ * δ ^ numCircles κ P = pairSum δ P x := by
  rw [pairSum_eq_sum]
  refine (Fintype.sum_of_injective (fun d : Diagram N N => d.1) Subtype.val_injective _ _
    (fun κ hκ => ?_) fun d => ?_).symm
  · have : weight x κ = 0 := by
      by_contra h
      exact hκ ⟨⟨κ, isDiagram_of_weight_ne_zero h⟩, rfl⟩
    rw [this, zero_mul]
  · rw [weight_val]

/-- A combination of diagrams above a cap is zero only for the zero combination. -/
theorem compose_capAt_injective {n m j : ℕ} (hj : j ≤ n) :
    Function.Injective fun x : Diagram n m →₀ K =>
      compose δ (Finsupp.single (Diagram.capAt j hj) 1) x := by
  have hcomp : Function.Injective fun d : Diagram n m => (Diagram.capAt j hj).comp d := by
    intro d d' h
    obtain ⟨-, h₂, -⟩ := capAtPartner_stack_spec hj d.isPairing
    obtain ⟨-, h₂', -⟩ := capAtPartner_stack_spec hj d'.isPairing
    refine Subtype.ext (funext fun x => sumMap_skipTwo_id_injective (j := j) ?_)
    rw [← h₂, ← h₂']
    exact congrArg (fun e : Diagram (n + 2) m => e.1 (Sum.map (skipTwo j) id x)) h
  have hmap : compose δ (Finsupp.single (Diagram.capAt j hj) (1 : K)) =
      Finsupp.lmapDomain K K fun d : Diagram n m => (Diagram.capAt j hj).comp d := by
    refine Finsupp.lhom_ext fun d r => ?_
    have h₃ : (Diagram.capAt j hj).loops d = 0 := (capAtPartner_stack_spec hj d.isPairing).2.2
    rw [compose_single_single, h₃, pow_zero, mul_one, one_mul, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  rw [hmap]
  exact Finsupp.mapDomain_injective hcomp

variable {δ x}

/-- If every generator below a combination of diagrams gives zero, then so does every closing
with a turn-back at the bottom. -/
theorem pairSum_eq_zero_of_apply_inl
    (hx : ∀ (j : ℕ) (hj : j + 1 < N), compose δ (Finsupp.single (Diagram.cupCap j hj) 1) x = 0)
    {P : Fin N ⊕ Fin N → Fin N ⊕ Fin N} (hP : IsPairing P ∅) {j : ℕ} (hj : j + 1 < N)
    (hPj : P (inl ⟨j, by omega⟩) = inl ⟨j + 1, hj⟩) : pairSum δ P x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hjn : j ≤ n := by omega
  have hPj' : P (inl ⟨j + 1, hj⟩) = inl ⟨j, by omega⟩ := by rw [← hPj, hP.1]
  have hmap : ∀ v : Fin n ⊕ Fin (n + 2), ∃ y,
      P (Sum.map (skipTwo j) id v) = Sum.map (skipTwo j) id y := by
    intro v
    rcases sumMap_skipTwo_id_cases hjn (P (Sum.map (skipTwo j) id v)) with h | h | ⟨y, hy⟩
    · have := congrArg P h
      rw [hP.1, hPj] at this
      exact absurd this (sumMap_skipTwo_id_ne_right hjn v)
    · have := congrArg P h
      rw [hP.1, hPj'] at this
      exact absurd this (sumMap_skipTwo_id_ne_left hjn v)
    · exact ⟨y, hy⟩
  choose g hg using hmap
  have hgP : IsPairing g ∅ := ⟨fun v => sumMap_skipTwo_id_injective (j := j) (by
    rw [← hg, ← hg, hP.1]), fun v => by
      simp only [Set.mem_empty_iff_false, iff_false]
      intro e
      exact (Set.notMem_empty _) ((hP.2 _).1 ((hg v).trans (congrArg _ e)))⟩
  obtain ⟨h₁, h₂, h₃⟩ := capAtPartner_stack_spec hjn hgP
  have hst : (stack (capAtPartner j hjn) g).1 = P := by
    funext v
    rcases sumMap_skipTwo_id_cases hjn v with rfl | rfl | ⟨y, rfl⟩
    · rw [h₁, hPj]
    · have hst := (isPairing_stack (isPairing_capAtPartner hjn) hgP).1
      rw [hPj', ← h₁, hst]
    · rw [h₂, hg]
  have hcup : compose δ (Finsupp.single (Diagram.cupAt j hjn) (1 : K)) x = 0 := by
    refine compose_capAt_injective δ hjn ?_
    simp only [map_zero]
    rw [← compose_assoc, compose_capAt_cupAt]
    exact hx j hj
  have key := pairSum_compose_single_left δ (Diagram.cupAt j hjn) x hgP
  rw [hcup, map_zero, show flipPartner (Diagram.cupAt j hjn).1 = capAtPartner j hjn from
    flipPartner_flipPartner _, h₃, hst, pow_zero, one_mul] at key
  exact key.symm

/-- If every generator below or above a combination of diagrams gives zero, then so does every
closing with a turn-back. -/
theorem pairSum_eq_zero_of_isTurnback
    (hx : ∀ (j : ℕ) (hj : j + 1 < N), compose δ (Finsupp.single (Diagram.cupCap j hj) 1) x = 0 ∧
      compose δ x (Finsupp.single (Diagram.cupCap j hj) 1) = 0)
    {P : Fin N ⊕ Fin N → Fin N ⊕ Fin N} (hP : IsPairing P ∅) {a b : Fin N ⊕ Fin N}
    (hab : IsTurnback a b) (hPab : P a = b) : pairSum δ P x = 0 := by
  have bottom : ∀ z : Diagram N N →₀ K,
      (∀ (j : ℕ) (hj : j + 1 < N), compose δ (Finsupp.single (Diagram.cupCap j hj) 1) z = 0) →
      ∀ Q, IsPairing Q ∅ → ∀ i j : Fin N, ((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) →
        Q (inl i) = inl j → pairSum δ Q z = 0 := by
    intro z hz Q hQ i j hij hQij
    rcases hij with h | h
    · refine pairSum_eq_zero_of_apply_inl hz hQ (j := i) (h ▸ j.isLt) ?_
      rw [show (⟨(i : ℕ), _⟩ : Fin N) = i from rfl, hQij]
      exact congrArg inl (Fin.ext h)
    · refine pairSum_eq_zero_of_apply_inl hz hQ (j := j) (h ▸ i.isLt) ?_
      rw [show (⟨(j : ℕ), _⟩ : Fin N) = j from rfl, ← hQij, hQ.1]
      exact congrArg inl (Fin.ext h)
  obtain ⟨i, j, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
  · exact bottom x (fun j hj => (hx j hj).1) P hP i j hij hPab
  · rw [← flipLin_flipLin x, pairSum_flipLin]
    refine bottom (flipLin x) (fun j hj => ?_) _ (isPairing_flipPartner hP) i j hij
      (by simp [flipPartner, hPab])
    have h := congrArg flipLin (hx j hj).2
    rwa [flipLin_compose, flipLin_single, Diagram.flip_cupCap, map_zero] at h

/-- **The coefficients of a Jones–Wenzl idempotent are a projector weight**, over every
commutative ring and for every loop value. -/
theorem isProjectorWeight_weight {f : TL K δ N} (hf : IsJonesWenzlIdempotent f) :
    IsProjectorWeight δ (weight ((TL.basis K δ N).repr f)) := by
  have heps : TL.eps K δ N f = 1 := ((isInternalClasp_iff_isJonesWenzlIdempotent f).2 hf).1
  refine ⟨?_, fun κ h => isDiagram_of_weight_ne_zero h, fun κ h hne => ?_,
    fun P hP a b hab hPab => ?_⟩
  · exact (weight_val _ (Diagram.id N)).trans heps
  · obtain ⟨i, hi, harc⟩ := Diagram.exists_inr_succ_of_ne_id
      (a := ⟨κ, isDiagram_of_weight_ne_zero h⟩) fun e => hne (congrArg Subtype.val e)
    exact ⟨_, _, ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩, harc⟩
  · rw [sum_weight_mul]
    exact pairSum_eq_zero_of_isTurnback (fun j hj => ⟨(hf.2.2 j hj).2, (hf.2.2 j hj).1⟩)
      hP hab hPab

end Ring

section Field

variable {K : Type*} [Field K] {δ : K} {N : ℕ}

/-- The identity of `N` strands is a sum of morphisms that factor through Jones–Wenzl elements on
at most `N` strands. -/
theorem id_mem_span (δ : K) (N : ℕ) : 𝟙 (TLCat.obj K δ N) ∈
    ThroughIdempotents.span (TLCat.obj K δ)
      (fun a b => (⊥ : Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b)).toAddSubgroup)
      (fun j => (jonesWenzl K δ j : TLCat.obj K δ j ⟶ TLCat.obj K δ j)) (N + 1) N := by
  refine id_mem_span_of_wenzl (fun a b => ⊥) (fun {a b c} x y hx => ?_)
    (fun {a b c} x y hy => ?_) (fun {a b} x hx => ?_) (fun j => jonesWenzl K δ j)
    (fun j : ℕ => (Polynomial.Chebyshev.S K j).eval δ *
      Ring.inverse ((Polynomial.Chebyshev.S K (j + 1)).eval δ))
    rfl rfl (fun _ => rfl) (N + 1) N (fun h => absurd h (by omega))
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, Limits.zero_comp]
  · rw [Submodule.mem_bot] at hy ⊢
    rw [hy, Limits.comp_zero]
  · rw [Submodule.mem_bot] at hx ⊢
    rw [hx, map_zero]

/-- The morphisms that factor through an endomorphism `p` of `N` strands. -/
noncomputable def through (p : TLCat.obj K δ N ⟶ TLCat.obj K δ N) (a b : ℕ) :
    Submodule K (TLCat.obj K δ a ⟶ TLCat.obj K δ b) :=
  Submodule.span K {y | ∃ (u : TLCat.obj K δ a ⟶ TLCat.obj K δ N)
    (v : TLCat.obj K δ N ⟶ TLCat.obj K δ b), y = u ≫ p ≫ v}

section Through

variable (p : TLCat.obj K δ N ⟶ TLCat.obj K δ N) {a b c : ℕ}

/-- Composing on the right keeps the factorisation. -/
theorem comp_mem_through_right (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
    (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c) (hx : x ∈ through p a b) : x ≫ y ∈ through p a c := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, v ≫ y, by simp only [Category.assoc]⟩
  | zero => rw [Limits.zero_comp]; exact zero_mem _
  | add x x' _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | smul r x _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r h

/-- Composing on the left keeps the factorisation. -/
theorem comp_mem_through_left (x : TLCat.obj K δ a ⟶ TLCat.obj K δ b)
    (y : TLCat.obj K δ b ⟶ TLCat.obj K δ c) (hy : y ∈ through p b c) : x ≫ y ∈ through p a c := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, v, rfl⟩ := hy
    exact Submodule.subset_span ⟨x ≫ u, v, by simp only [Category.assoc]⟩
  | zero => rw [Limits.comp_zero]; exact zero_mem _
  | add y y' _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
  | smul r y _ h => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r h

end Through

/-- A negligible combination of diagrams is a multiple of the Jones–Wenzl element, if the
Jones–Wenzl elements on fewer strands are not negligible. -/
theorem exists_eq_smul_jonesWenzl
    (hΔ : ∀ j : ℕ, j < N → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (p : TLCat.obj K δ N ⟶ TLCat.obj K δ N) (hp : p = jonesWenzl K δ N)
    (x : TLCat.obj K δ N ⟶ TLCat.obj K δ N) (hx : IsNegligible K δ x) : ∃ c : K, x = c • p := by
  have hunit : ∀ j ≤ N, ∀ i : ℕ, i < j → IsUnit ((Polynomial.Chebyshev.S K i).eval δ) :=
    fun j hj i hi => (hΔ i (hi.trans_le hj)).isUnit
  have hid : 𝟙 (TLCat.obj K δ N) ∈ ThroughIdempotents.span (TLCat.obj K δ)
      (fun a b => (through p a b).toAddSubgroup)
      (fun j => (jonesWenzl K δ j : TLCat.obj K δ j ⟶ TLCat.obj K δ j)) N N := by
    obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 (id_mem_span δ N)
    rw [← hyz]
    refine add_mem ?_ ?_
    · refine (AddSubgroup.closure_le _).2 ?_ hy
      rintro y ⟨j, u, v, hj, -, rfl⟩
      rcases hj.lt_or_eq with h | rfl
      · exact ThroughIdempotents.mem_span_of_mem_gens ⟨j, u, v, hj, h, rfl⟩
      · exact ThroughIdempotents.mem_span_of_mem (Submodule.subset_span ⟨u, v, by rw [hp]⟩)
    · have hz' : z = 0 := (Submodule.mem_bot K).1 hz
      rw [hz']
      exact zero_mem _
  have hmem : x ∈ through p N N := by
    refine mem_of_isNegligible_of_id_mem_span (through p) (comp_mem_through_right p)
      (comp_mem_through_left p) (fun j => jonesWenzl K δ j) N
      (fun h3 => ?_) (fun j hj i hi => ?_) (fun j hj => ?_) hid hid x hx
    · have h := hΔ 1 (by omega)
      rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
    · exact ⟨gen_mul_jonesWenzl (hunit j hj.le) i hi, jonesWenzl_mul_gen (hunit j hj.le) i hi⟩
    · rw [markovTrace_jonesWenzl j (hunit j hj.le)]
      exact hΔ j hj
  clear hx
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, v, rfl⟩ := hx
    have hu : u ≫ p = TL.eps K δ N u • p := by
      rw [hp]
      exact jonesWenzl_mul (hunit N le_rfl) u
    have hv : p ≫ v = TL.eps K δ N v • p := by
      rw [hp]
      exact mul_jonesWenzl (hunit N le_rfl) v
    exact ⟨TL.eps K δ N v * TL.eps K δ N u, by rw [hv, Linear.comp_smul, hu, smul_smul]⟩
  | zero => exact ⟨0, (zero_smul K _).symm⟩
  | add x x' _ _ h h' =>
    obtain ⟨c, rfl⟩ := h
    obtain ⟨c', rfl⟩ := h'
    exact ⟨c + c', (add_smul c c' _).symm⟩
  | smul r x _ h =>
    obtain ⟨c, rfl⟩ := h
    exact ⟨r * c, smul_smul r c _⟩

/-- Two combinations of diagrams with coefficient `1` at the vertical strands, one of them the
Jones–Wenzl element, are equal if every closing by another diagram gives zero for both. -/
theorem eq_jonesWenzl_of_pairSum
    (hΔ : ∀ j : ℕ, j < N → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (f p : Diagram N N →₀ K) (hp : p = jonesWenzl K δ N) (hf : f (Diagram.id N) = 1)
    (h : ∀ d : Diagram N N, d ≠ Diagram.id N → pairSum δ d.1 f = 0 ∧ pairSum δ d.1 p = 0) :
    f = p := by
  have hunit : ∀ i : ℕ, i < N → IsUnit ((Polynomial.Chebyshev.S K i).eval δ) :=
    fun i hi => (hΔ i hi).isUnit
  have hpid : p (Diagram.id N) = 1 := by
    rw [hp]
    exact eps_jonesWenzl δ N
  obtain ⟨x, hxf⟩ : ∃ x, x = f - p := ⟨_, rfl⟩
  have hx : x (Diagram.id N) = 0 := by rw [hxf, Finsupp.sub_apply, hf, hpid, sub_self]
  have hsingle : ∀ d : Diagram N N, pairSum δ Sum.swap (compose δ (Finsupp.single d 1) x) =
      if d = Diagram.id N then pairSum δ Sum.swap x else 0 := by
    intro d
    split_ifs with hd
    · rw [hd, compose_id_left]
    · obtain ⟨e₁, e₂⟩ := stack_idPartner_right (isPairing_flipPartner d.isPairing)
      have k := pairSum_compose_single_left δ d x (κ := idPartner N) (isPairing_idPartner N)
      rw [e₁, e₂, pow_zero, one_mul] at k
      have hd' : d.flip ≠ Diagram.id N := fun e => hd (by
        rw [← Diagram.flip_flip d, e, Diagram.flip_id])
      refine k.trans ?_
      rw [hxf, map_sub]
      exact (congrArg₂ _ (h _ hd').1 (h _ hd').2).trans (sub_self 0)
  have hall : ∀ y : Diagram N N →₀ K, pairSum δ Sum.swap (compose δ y x) =
      y (Diagram.id N) * pairSum δ Sum.swap x := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' =>
      rw [map_add, LinearMap.add_apply, map_add, hy, hy', Finsupp.add_apply, add_mul]
    | single d r =>
      rw [show Finsupp.single d r = r • Finsupp.single d (1 : K) by simp, map_smul,
        LinearMap.smul_apply, map_smul, hsingle, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp
  have htr : pairSum δ Sum.swap x = 0 := by
    have h₁ : compose δ p x = x (Diagram.id N) • p := by
      rw [hp]
      exact mul_jonesWenzl hunit x
    have h₂ := hall p
    rw [h₁, hx, zero_smul, map_zero, hpid, one_mul] at h₂
    exact h₂.symm
  obtain ⟨c, hc⟩ : ∃ c : K, x = c • p := exists_eq_smul_jonesWenzl hΔ p hp x
    ((isNegligible_iff _).2 fun y => by
      refine (markovTrace_eq_pairSum δ N (compose δ y x)).trans ((hall y).trans ?_)
      rw [htr, mul_zero])
  rw [hc, Finsupp.smul_apply, hpid, smul_eq_mul, mul_one] at hx
  rw [hx, zero_smul, hxf] at hc
  exact sub_eq_zero.1 hc

/-- **Projector weights are the coefficients of Jones–Wenzl idempotents.**  Over a field, when
the Chebyshev values `Δ 0, …, Δ (N - 1)` at the loop value do not vanish, a weight acts as a
projector on `N` strands exactly when it is the coefficient function of a Jones–Wenzl idempotent
of the Temperley–Lieb algebra on `N` strands. -/
theorem isProjectorWeight_iff
    (hΔ : ∀ j : ℕ, j < N → (Polynomial.Chebyshev.S K j).eval δ ≠ 0)
    (w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → K) :
    IsProjectorWeight δ w ↔
      ∃ f : TL K δ N, IsJonesWenzlIdempotent f ∧ w = weight ((TL.basis K δ N).repr f) := by
  have hunit : ∀ i : ℕ, i < N → IsUnit ((Polynomial.Chebyshev.S K i).eval δ) :=
    fun i hi => (hΔ i hi).isUnit
  have hp := isJonesWenzlIdempotent_jonesWenzl hunit
  refine ⟨fun hw => ⟨jonesWenzl K δ N, hp, ?_⟩, fun ⟨f, hf, h⟩ => h ▸ isProjectorWeight_weight hf⟩
  let f : Diagram N N →₀ K := Finsupp.equivFunOnFinite.symm fun d => w d.1
  have hwf : w = weight f := by
    funext κ
    by_cases h : IsDiagram κ
    · exact (weight_val f ⟨κ, h⟩).symm
    · exact (not_not.1 fun h' => h (hw.isDiagram κ h')).trans
        (not_not.1 fun h' => h (isDiagram_of_weight_ne_zero h')).symm
  have hdiag : ∀ v, IsProjectorWeight δ (weight v) → ∀ d : Diagram N N, d ≠ Diagram.id N →
      pairSum δ d.1 v = 0 := by
    intro v hv d hd
    obtain ⟨i, hi, harc⟩ := Diagram.exists_inr_succ_of_ne_id hd
    rw [← sum_weight_mul]
    exact hv.killed d.1 d.isPairing _ _
      ⟨⟨i, by omega⟩, ⟨i + 1, hi⟩, Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩ harc
  rw [hwf]
  refine congrArg weight (eq_jonesWenzl_of_pairSum hΔ f _ rfl hw.swap fun d hd => ⟨?_, ?_⟩)
  · exact hdiag f (hwf ▸ hw) d hd
  · exact hdiag _ (isProjectorWeight_weight hp) d hd

end Field

/-- **The condition on the loop value cannot be left out.**  At the loop value `0` every closing
vanishes, so that the vertical strands alone are a projector weight on two strands, although they
are no Jones–Wenzl idempotent. -/
theorem isProjectorWeight_one_of_zero (K : Type*) [CommRing K] [Nontrivial K] :
    IsProjectorWeight (0 : K) (weight ((TL.basis K 0 2).repr 1)) ∧
      ¬ ∃ f : TL K (0 : K) 2, IsJonesWenzlIdempotent f ∧
        weight ((TL.basis K 0 2).repr 1) = weight ((TL.basis K 0 2).repr f) := by
  have hone : (TL.basis K (0 : K) 2).repr 1 = Finsupp.single (Diagram.id 2) 1 := rfl
  refine ⟨⟨?_, fun κ h => isDiagram_of_weight_ne_zero h, fun κ h hne => ?_,
    fun P _ _ _ _ _ => ?_⟩, ?_⟩
  · rw [hone]
    exact (weight_val _ (Diagram.id 2)).trans (Finsupp.single_eq_same)
  · refine absurd ?_ h
    rw [hone]
    refine (weight_val _ ⟨κ, isDiagram_of_weight_ne_zero h⟩).trans (Finsupp.single_eq_of_ne ?_)
    exact fun e => hne (congrArg Subtype.val e)
  · have hpos : numCircles (Diagram.id 2).1 P ≠ 0 :=
      (Nat.card_pos (α := Quotient (circleSetoid (Diagram.id 2).1 P))).ne'
    rw [sum_weight_mul, hone, pairSum_single, zero_pow hpos, mul_zero]
  · rintro ⟨f, hf, h⟩
    have hf₁ : 1 = f := (TL.basis K (0 : K) 2).repr.injective (Finsupp.ext fun d => by
      rw [← weight_val, ← weight_val, h])
    have h₁ := (hf.2.2 0 (by omega)).1
    rw [← hf₁, mul_one] at h₁
    exact (TL.basis K (0 : K) 2).ne_zero _ h₁

end Published2.Links.ProjectorWeight
