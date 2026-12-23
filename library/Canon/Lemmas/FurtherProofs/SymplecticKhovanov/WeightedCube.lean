/-
A triangular complex on the enhanced states of a diagram with dots and a weight has Khovanov
homology.
-/
import Canon.Lemmas.Khovanov.MarkedCube
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Collapse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.CollapsedGrading
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.MinimalModel

/-!
# Complexes on the enhanced states with a weight

Over a field of characteristic zero, let `d` be a differential on the functions on the enhanced
states of a diagram whose entries go to strictly larger states. Let the arcs of the diagram act by
endomorphisms that commute with `d` and mark circles, up to terms in larger states. Let `b` commute
with `d` as well and let every marking raise the weight, the diagonal of `b`, by the same `w ≠ 0`.
If no edge of the cube has zero entries only, then the weight is the quantum degree, up to a scale
and a constant. So `d` is conjugate to its part that keeps this degree, a sum over the edges of the
cube, and this part is the Khovanov differential up to scalars.

## Main results

* `SymplecticKhovanov.nonempty_gradedCohomology_equiv_directSum_homology_of_weight`: such a complex
  has Khovanov homology, with one grading left.
-/

open scoped DirectSum
open EmbeddedKahler KhovanovB Function Finset FurtherProofs.SymplecticKhovanov

namespace SymplecticKhovanov

variable {K : Type*} [Field K] {P : Diagram.PD}

section States

variable {s t : P.State}

/-- The number of crossings with the second smoothing grows with the state. -/
theorem card_lt_card_of_lt (h : s < t) :
    (univ.filter fun c => s c = true).card < (univ.filter fun c => t c = true).card := by
  obtain ⟨hle, c, hc⟩ := Pi.lt_def.1 h
  have hc' : s c = false ∧ t c = true := by
    revert hc
    cases s c <;> cases t c <;> simp
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2
    ⟨c, by simp [hc'], by simp [hc']⟩)
  have := hle k
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  rw [hk] at this
  exact top_le_iff.1 this

/-- A state that is larger by one crossing. -/
theorem exists_eq_update_of_lt (h : s < t) (hc : (univ.filter fun c => t c = true).card =
    (univ.filter fun c => s c = true).card + 1) : ∃ c, s c = false ∧ t = update s c true := by
  obtain ⟨hle, c, hcc⟩ := Pi.lt_def.1 h
  have hc' : s c = false ∧ t c = true := by
    revert hcc
    cases s c <;> cases t c <;> simp
  refine ⟨c, hc'.1, ?_⟩
  have hu : update s c true ≤ t := update_le_iff.2 ⟨hc'.2.ge, fun k _ => hle k⟩
  by_contra hne
  have h1 := card_lt_card_of_lt (lt_of_le_of_ne hu (Ne.symm hne))
  have h2 := card_lt_card_of_lt (show s < update s c true from lt_update_self_iff.2 (by
    rw [hc'.1]; exact Bool.false_lt_true))
  omega

/-- Changing one crossing raises the number of crossings with the second smoothing by one. -/
theorem card_update {k : P.Crossing} (hk : s k = false) :
    (univ.filter fun i => update s k true i = true).card =
      (univ.filter fun i => s i = true).card + 1 := by
  have h : ((univ.filter fun i => update s k true i = true).card : ℤ) =
      (univ.filter fun i => s i = true).card + 1 :=
    CubeDegree.height_of_update (Circ := P.Circle) (x := ⟨s, fun _ => false⟩)
      (y := ⟨update s k true, fun _ => false⟩) hk rfl
  exact_mod_cast h

/-- Between the two states of an edge there is no other state. -/
theorem not_lt_of_lt_update {k : P.Crossing} (hk : s k = false) (h : s < t) :
    ¬t < update s k true := fun h' => by
  have := card_lt_card_of_lt h
  have := card_lt_card_of_lt h'
  have := card_update hk
  omega

end States

/-- The degree of an enhanced state by its marked circles. -/
theorem qDegree_eq (x : EnhancedState P) : x.qDegree = Fintype.card (P.Circle x.state) -
    2 * (univ.filter fun C => x.label C = true).card + x.height := by
  have h := Finset.card_filter_add_card_filter_not (s := univ) fun C => x.label C = true
  simp only [Bool.not_eq_true, Finset.card_univ] at h
  simp only [EnhancedState.qDegree]
  omega

section Weight

variable {d b : Module.End K (EnhancedState P → K)} {w : K} {c : P.State → K}
  (hd : ∀ x y, d (Pi.single x 1) y ≠ 0 → x.state < y.state ∧
    y.height - y.qDegree = x.height - x.qDegree + 1)
  (hb : ∀ x y, b (Pi.single x 1) y ≠ 0 → x = y ∨ x.state < y.state ∧
    y.height - y.qDegree = x.height - x.qDegree)
  (hbd : b * d = d * b)

include hd hb hbd in
/-- The weights at the two ends of an edge are equal. -/
theorem weight_eq_of_edge {x y : EnhancedState P} (h : d (Pi.single x 1) y ≠ 0)
    (hxy : y.height = x.height + 1) : b (Pi.single x 1) x = b (Pi.single y 1) y := by
  have hlt : ∀ {x y : EnhancedState P}, x.state < y.state → x.height < y.height := fun h =>
    Nat.cast_lt.2 (card_lt_card_of_lt h)
  have h1 : b (d (Pi.single x 1)) y = d (b (Pi.single x 1)) y :=
    congrFun (DFunLike.congr_fun hbd (Pi.single x 1)) y
  rw [apply_eq_sum b, apply_eq_sum d, Finset.sum_eq_single y, Finset.sum_eq_single x] at h1
  · exact (mul_left_cancel₀ h (h1.trans (mul_comm _ _))).symm
  · intro z _ hz
    by_contra h0
    have h2 := hlt ((hb x z (left_ne_zero_of_mul h0)).resolve_left hz.symm).1
    have h3 := hlt (hd z y (right_ne_zero_of_mul h0)).1
    omega
  · simp
  · intro z _ hz
    by_contra h0
    have h2 := hlt (hd x z (left_ne_zero_of_mul h0)).1
    have h3 := hlt ((hb z y (right_ne_zero_of_mul h0)).resolve_left hz).1
    omega
  · simp

variable (hbx : ∀ x, b (Pi.single x 1) x =
    c x.state + w * (univ.filter fun C => x.label C = true).card)
  (hne : ∀ s k, s k = false → ∃ ℓ ℓ', d (Pi.single ⟨s, ℓ⟩ 1) ⟨update s k true, ℓ'⟩ ≠ 0)

include hd hb hbd hbx hne in
/-- The weight of an enhanced state is a multiple of its degree, up to a constant. -/
theorem exists_weight_eq [CharZero K] :
    ∃ γ : K, ∀ x, b (Pi.single x 1) x = γ - w / 2 * x.qDegree := by
  let γ (x : EnhancedState P) : K := b (Pi.single x 1) x + w / 2 * x.qDegree
  have h₁ : ∀ s ℓ ℓ', γ ⟨s, ℓ⟩ = γ ⟨s, ℓ'⟩ := by
    have h : ∀ x : EnhancedState P, γ x =
        c x.state + w / 2 * ((Fintype.card (P.Circle x.state) : ℤ) + x.height : ℤ) := fun x => by
      simp only [γ, hbx, qDegree_eq]
      push_cast
      ring
    intro s ℓ ℓ'
    rw [h, h]
    rfl
  have h₂ : ∀ s k, s k = false → ∀ ℓ ℓ', γ ⟨s, ℓ⟩ = γ ⟨update s k true, ℓ'⟩ := by
    intro s k hk ℓ ℓ'
    obtain ⟨ℓ₁, ℓ₂, h⟩ := hne s k hk
    have h3 : (⟨update s k true, ℓ₂⟩ : EnhancedState P).height =
        (⟨s, ℓ₁⟩ : EnhancedState P).height + 1 := by
      simp only [EnhancedState.height, card_update hk, Nat.cast_add, Nat.cast_one]
    have h4 := (hd _ _ h).2
    have h5 := weight_eq_of_edge hd hb hbd h h3
    rw [h₁ s ℓ ℓ₁, h₁ _ ℓ' ℓ₂]
    simp only [γ, h5]
    congr 3
    omega
  have h₃ : ∀ (n : ℕ) s, (univ.filter fun k => s k = true).card = n → ∀ ℓ,
      γ ⟨s, ℓ⟩ = γ ⟨fun _ => false, fun _ => false⟩ := by
    intro n
    induction n with
    | zero =>
      intro s hs ℓ
      obtain rfl : s = fun _ => false := funext fun k => by
        simpa using Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hs) (mem_univ k)
      exact h₁ _ _ _
    | succ n ih =>
      intro s hs ℓ
      obtain ⟨k, hk⟩ : ∃ k, s k = true := by
        by_contra! h
        simp [h] at hs
      obtain ⟨s₀, hs₀, rfl⟩ : ∃ s₀ : P.State, s₀ k = false ∧ s = update s₀ k true :=
        ⟨update s k false, update_self .., by rw [update_idem, ← hk, update_eq_self]⟩
      refine (h₂ s₀ k hs₀ (fun _ => false) ℓ).symm.trans (ih s₀ ?_ _)
      have h := card_update hs₀
      omega
  exact ⟨_, fun x => eq_sub_of_add_eq (h₃ _ x.state rfl x.label)⟩

variable {X : P.Edge → Module.End K (EnhancedState P → K)}
  (hX : ∀ e x y, X e (Pi.single x 1) y ≠ 0 → x.state ≤ y.state)
  (hXx : ∀ e s ℓ ℓ', X e (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
    if ℓ (P.circleOf s e) = false ∧ ℓ' = update ℓ (P.circleOf s e) true then 1 else 0)
  (hXd : ∀ e, X e * d = d * X e)

include hd hX hXx hXd in
/-- The entries of the differential along an edge commute with the markings. -/
theorem markCommutes_of_edge {s : P.State} {k : P.Crossing} (hk : s k = false) (e : P.Edge) :
    CubeCommutes.MarkCommutes (P.circleOf s) (P.circleOf (update s k true))
      (fun ℓ ℓ' => d (Pi.single ⟨s, ℓ⟩ 1) ⟨update s k true, ℓ'⟩) e := by
  intro ℓ ℓ'
  have h1 : X e (d (Pi.single ⟨s, ℓ⟩ 1)) ⟨update s k true, ℓ'⟩ =
      d (X e (Pi.single ⟨s, ℓ⟩ 1)) ⟨update s k true, ℓ'⟩ :=
    congrFun (DFunLike.congr_fun (hXd e) (Pi.single ⟨s, ℓ⟩ 1)) _
  rw [apply_eq_sum (X e), apply_eq_sum d] at h1
  have h2 : ∀ z : EnhancedState P, d (Pi.single ⟨s, ℓ⟩ 1) z *
      X e (Pi.single z 1) ⟨update s k true, ℓ'⟩ ≠ 0 →
      ℓ' (P.circleOf _ e) = true ∧
        z = ⟨update s k true, update ℓ' (P.circleOf _ e) false⟩ := by
    rintro ⟨t, ℓ''⟩ h0
    obtain rfl : t = update s k true := by_contra fun hne => not_lt_of_lt_update hk
      (hd _ _ (left_ne_zero_of_mul h0)).1 ((hX _ _ _ (right_ne_zero_of_mul h0)).lt_of_ne hne)
    have h3 := right_ne_zero_of_mul h0
    rw [hXx] at h3
    obtain ⟨h4, rfl⟩ := (ite_ne_right_iff.1 h3).1
    exact ⟨update_self .., by rw [update_idem, ← h4, update_eq_self]⟩
  have h3 : ∀ z : EnhancedState P, X e (Pi.single ⟨s, ℓ⟩ 1) z *
      d (Pi.single z 1) ⟨update s k true, ℓ'⟩ ≠ 0 →
      ℓ (P.circleOf _ e) = false ∧ z = ⟨s, update ℓ (P.circleOf _ e) true⟩ := by
    rintro ⟨t, ℓ''⟩ h0
    obtain rfl : s = t := by_contra fun hne => not_lt_of_lt_update hk
      ((hX _ _ _ (left_ne_zero_of_mul h0)).lt_of_ne hne) (hd _ _ (right_ne_zero_of_mul h0)).1
    have h4 := left_ne_zero_of_mul h0
    rw [hXx] at h4
    obtain ⟨h5, rfl⟩ := (ite_ne_right_iff.1 h4).1
    exact ⟨h5, rfl⟩
  convert h1 using 1
  · split_ifs with h
    · rw [Finset.sum_eq_single _ (fun z _ hz => by_contra fun h0 => hz (h2 z h0).2) (by simp), hXx,
        if_pos ⟨update_self .., ((update_idem ..).trans (update_eq_self_iff.2 h.symm)).symm⟩,
        mul_one]
    · exact (Finset.sum_eq_zero fun z _ => by_contra fun h0 => h (h2 z h0).1).symm
  · split_ifs with h
    · rw [Finset.sum_eq_single _ (fun z _ hz => by_contra fun h0 => hz (h3 z h0).2) (by simp), hXx,
        if_pos ⟨h, rfl⟩, one_mul]
    · exact (Finset.sum_eq_zero fun z _ => by_contra fun h0 => h (h3 z h0).1).symm

include hd hb hbd hbx hne hX hXx hXd in
/-- Complexes with dots and a weight have Khovanov homology, if every marking is known to raise the
diagonal of the weight by `w`. -/
theorem nonempty_gradedCohomology_equiv_of_weight [CharZero K] (hw : w ≠ 0) (hdd : d * d = 0)
    (o : P.Orientation) {C : ℤ → Submodule K (EnhancedState P → K)}
    (hC : ∀ k f, f ∈ C k ↔ ∀ x, f x ≠ 0 → x.homologicalDegree o - x.quantumDegree o = k) (k : ℤ) :
    Nonempty (gradedCohomology d C k ≃ₗ[K] ⨁ i : ℤ, homology K P o i (i - k)) := by
  obtain ⟨γ, hγ⟩ := exists_weight_eq hd hb hbd hbx hne
  have hlt : ∀ {x y : EnhancedState P}, x.state < y.state → x.height < y.height := fun h =>
    Nat.cast_lt.2 (card_lt_card_of_lt h)
  have hdq : ∀ {x y}, d (Pi.single x 1) y ≠ 0 → x.qDegree ≤ y.qDegree := fun {x y} h => by
    have := hlt (hd x y h).1
    have := (hd x y h).2
    omega
  have hbq : ∀ {x y}, b (Pi.single x 1) y ≠ 0 → x = y ∨ x.qDegree < y.qDegree := fun {x y} h => by
    refine (hb x y h).imp id fun h' => ?_
    have := hlt h'.1
    omega
  have h₁ : ∀ n, ∀ v ∈ fromWeight K EnhancedState.qDegree n,
      d v ∈ fromWeight K EnhancedState.qDegree n := fun n v hv y hy => by
    rw [apply_eq_sum]
    refine Finset.sum_eq_zero fun x _ => by_contra fun h => left_ne_zero_of_mul h (hv x ?_)
    exact (hdq (right_ne_zero_of_mul h)).trans_lt hy
  have h₂ : ∀ n, ∀ v ∈ fromWeight K EnhancedState.qDegree n,
      b v ∈ fromWeight K EnhancedState.qDegree n := fun n v hv y hy => by
    rw [apply_eq_sum]
    refine Finset.sum_eq_zero fun x _ => by_contra fun h => left_ne_zero_of_mul h (hv x ?_)
    rcases hbq (right_ne_zero_of_mul h) with rfl | h'
    exacts [hy, h'.trans hy]
  have h₃ : ∀ n : ℤ, ∀ v ∈ fromWeight K EnhancedState.qDegree n,
      ((b - algebraMap K _ (γ - w / 2 * n)) ^ 1 : Module.End K (EnhancedState P → K)) v ∈
        fromWeight K EnhancedState.qDegree (n + 1) := by
    intro n v hv y hy
    have h4 : b v y = v y * (γ - w / 2 * y.qDegree) := by
      rw [apply_eq_sum, Finset.sum_eq_single y, hγ]
      · intro x _ hx
        by_contra h
        have h5 := (hbq (right_ne_zero_of_mul h)).resolve_left hx
        exact left_ne_zero_of_mul h (hv x (by omega))
      · simp
    rw [pow_one, LinearMap.sub_apply, Pi.sub_apply, h4]
    rcases (Int.lt_add_one_iff.1 hy).lt_or_eq with h | rfl
    · simp [hv y h]
    · rw [Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨u, hu, huP⟩ := exists_conj_keepWeight h₁ h₂ h₃ (fun x y hxy h => hxy (by
    have := mul_left_cancel₀ (div_ne_zero hw two_ne_zero) (sub_right_injective h)
    exact_mod_cast this)) hbd
  -- the part of the differential that keeps the degree is a marked cube
  set d₀ := keepWeight EnhancedState.qDegree d
  let M : EnhancedState P → EnhancedState P → K := fun x y =>
    if x.qDegree = y.qDegree then d (Pi.single x 1) y else 0
  have hM : ∀ x y, M x y ≠ 0 → d (Pi.single x 1) y ≠ 0 ∧ x.qDegree = y.qDegree := fun x y h =>
    ⟨fun h0 => h (by simp [M, h0]), by_contra fun h0 => h (if_neg h0)⟩
  have hd₀ : d₀ = Matrix.vecMulLinear (Matrix.of M) := by
    refine LinearMap.ext fun v => funext fun y => ?_
    change d (weightPart K EnhancedState.qDegree y.qDegree v) y = ∑ x, v x * M x y
    rw [apply_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [weightPart, M, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp
  have hsupp : ∀ x y, M x y ≠ 0 → ∃ i, x.state i = false ∧ y.state = update x.state i true := by
    intro x y h
    obtain ⟨h4, h5⟩ := hM x y h
    refine exists_eq_update_of_lt (hd x y h4).1 ?_
    have h6 := (hd x y h4).2
    simp only [EnhancedState.height] at h6
    omega
  have hedge : ∀ s i (hi : s i = false) ℓ ℓ',
      M ⟨s, ℓ⟩ ⟨update s i true, ℓ'⟩ = d (Pi.single ⟨s, ℓ⟩ 1) ⟨update s i true, ℓ'⟩ := by
    intro s i hi ℓ ℓ'
    refine ite_eq_left_iff.2 fun h => ?_
    by_contra h0
    have h4 := (hd _ _ (Ne.symm h0)).2
    have h5 : (⟨update s i true, ℓ'⟩ : EnhancedState P).height =
        (⟨s, ℓ⟩ : EnhancedState P).height + 1 := by
      simp only [EnhancedState.height, card_update hi, Nat.cast_add, Nat.cast_one]
    omega
  have hsq : ∀ x z, ∑ y, M x y * M y z = 0 := by
    intro x z
    have h4 : d₀ (d₀ (Pi.single x 1)) = 0 := by
      apply u.injective
      rw [← hu, ← hu, ← Module.End.mul_apply, hdd, map_zero, LinearMap.zero_apply]
    have h5 := congrFun h4 z
    rw [hd₀] at h5
    simpa [Matrix.vecMul, dotProduct] using h5
  obtain ⟨a, ha, hanti, hMa⟩ := exists_scalars_of_marked M hsupp
    (fun x y h => (hM x y h).2.symm) (fun s i hi e => by
      simpa only [hedge s i hi] using markCommutes_of_edge hd hX hXx hXd hi e)
    (fun s i hi => by simpa only [hedge s i hi] using hne s i hi) hsq
  obtain ⟨μ, hμ⟩ := exists_vertexScaling_intertwines a ha hanti
  have ha₀ : scaledDifferential a = d₀ := by
    rw [hd₀, scaledDifferential]
    congr 2
    funext x y
    exact (hMa x y).symm
  -- the two conjugations keep the grading
  have hC₁ : ∀ k, (C k).map (u : (EnhancedState P → K) →ₗ[K] (EnhancedState P → K)) = C k := by
    refine fun k => huP _ (fun v hv => (hC k _).2 fun y hy => ?_) fun n v hv => (hC k _).2
      fun y hy => (hC k v).1 hv y fun h0 => hy (by simp [weightPart, h0])
    rw [apply_eq_sum] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [← (hC k v).1 hv x (left_ne_zero_of_mul hx), homologicalDegree_eq_height,
      homologicalDegree_eq_height, quantumDegree_eq_qDegree, quantumDegree_eq_qDegree,
      ← height_eq_cube, ← height_eq_cube, ← qDegree_eq_cube, ← qDegree_eq_cube]
    rcases hb x y (right_ne_zero_of_mul hx) with rfl | h
    · rfl
    · have := h.2
      omega
  obtain ⟨e₁⟩ := SeidelSmith.nonempty_gradedCohomology_equiv (D := d₀) (D' := d) (C := C) (C' := C)
    u hu (fun k v => by
      conv_lhs => rw [← hC₁ k]
      exact u.injective.mem_set_image) k
  obtain ⟨e₂⟩ := SeidelSmith.nonempty_gradedCohomology_equiv (D := d₀) (D' := differential K P)
    (C := C) (C' := C) (vertexScaling μ) (fun v => by rw [hμ, ha₀]) (fun k v => by
      simp [hC]) k
  obtain ⟨e₃⟩ := nonempty_gradedCohomology_equiv_directSum_homology o hC k
  exact ⟨(e₁.symm.trans e₂).trans e₃⟩

end Weight

/-- On one state the weight grows by `w` with every marking. -/
theorem weight_on_state {b : Module.End K (EnhancedState P → K)}
    {X : P.Edge → Module.End K (EnhancedState P → K)} {w : K}
    (hb : ∀ x y, b (Pi.single x 1) y ≠ 0 → x.state ≤ y.state ∧
      y.height - y.qDegree = x.height - x.qDegree)
    (hX : ∀ e x y, X e (Pi.single x 1) y ≠ 0 → x.state ≤ y.state)
    (hXx : ∀ e s ℓ ℓ', X e (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
      if ℓ (P.circleOf s e) = false ∧ ℓ' = update ℓ (P.circleOf s e) true then 1 else 0)
    (hbX : ∀ e s, ∀ ℓ ℓ' : P.Circle s → Bool, (b * X e - X e * b) (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
      w * X e (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩) (s : P.State) (ℓ ℓ' : P.Circle s → Bool) :
    b (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ = if ℓ' = ℓ then b (Pi.single ⟨s, fun _ => false⟩ 1)
      ⟨s, fun _ => false⟩ + w * (univ.filter fun C => ℓ C = true).card else 0 := by
  induction hn : (univ.filter fun C => ℓ C = true).card generalizing ℓ ℓ' with
  | zero =>
    obtain rfl : ℓ = fun _ => false := funext fun C => by
      simpa using Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hn) (mem_univ C)
    split_ifs with h
    · simp [h]
    · by_contra h0
      have h1 := (hb _ _ h0).2
      have h2 : (⟨s, ℓ'⟩ : EnhancedState P).qDegree = Fintype.card (P.Circle s) -
        2 * (univ.filter fun C => ℓ' C = true).card + EnhancedState.height ⟨s, ℓ'⟩ := qDegree_eq _
      have h3 := qDegree_eq (⟨s, fun _ => false⟩ : EnhancedState P)
      have h4 : (⟨s, ℓ'⟩ : EnhancedState P).height =
        (⟨s, fun _ => false⟩ : EnhancedState P).height := rfl
      have h5 : (univ.filter fun C => ℓ' C = true).card = 0 := by
        simp only [Bool.false_eq_true, Finset.filter_false, Finset.card_empty] at h3
        omega
      exact h (funext fun C => by
        simpa using Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h5) (mem_univ C))
  | succ n ih =>
    obtain ⟨A, hA⟩ : ∃ A, ℓ A = true := by
      by_contra! h
      simp [h] at hn
    obtain ⟨e, rfl⟩ := P.circleOf_surjective s A
    set ℓ₀ := update ℓ (P.circleOf s e) false
    have hℓ : update ℓ₀ (P.circleOf s e) true = ℓ :=
      (update_idem ..).trans (update_eq_self_iff.2 hA.symm)
    have hn₀ : (univ.filter fun C => ℓ₀ C = true).card = n := by
      have h : (univ.filter fun C => ℓ₀ C = true) =
          (univ.filter fun C => ℓ C = true).erase (P.circleOf s e) := by
        ext C
        by_cases hC : C = P.circleOf s e
        · simp [hC, ℓ₀]
        · simp [hC, ℓ₀]
      rw [h, Finset.card_erase_of_mem (by simp [hA]), hn, Nat.add_sub_cancel]
    have h₁ := hbX e s ℓ₀ ℓ'
    rw [LinearMap.sub_apply, Pi.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      apply_eq_sum b, apply_eq_sum (X e) (b _), Finset.sum_eq_single ⟨s, ℓ⟩,
      Finset.sum_eq_single ⟨s, ℓ₀⟩] at h₁
    · rw [hXx, hXx, if_pos ⟨update_self .., hℓ.symm⟩, one_mul, ih ℓ₀ ℓ₀ hn₀, if_pos rfl, hℓ] at h₁
      have h₂ : ℓ₀ (P.circleOf s e) = false := update_self ..
      simp only [h₂, true_and] at h₁
      split_ifs at h₁ ⊢ with h
      · push_cast
        linear_combination h₁
      · simpa using h₁
    · rintro ⟨t, ℓ''⟩ - hz
      by_contra h
      obtain rfl : s = t := le_antisymm (a := s) (b := t) (hb _ _ (left_ne_zero_of_mul h)).1
        (hX _ _ _ (right_ne_zero_of_mul h))
      have h' := left_ne_zero_of_mul h
      rw [ih ℓ₀ ℓ'' hn₀] at h'
      exact hz (by rw [(ite_ne_right_iff.1 h').1])
    · simp
    · rintro ⟨t, ℓ''⟩ - hz
      by_contra h
      obtain rfl : s = t := le_antisymm (a := s) (b := t) (hX _ _ _ (left_ne_zero_of_mul h))
        (hb _ _ (right_ne_zero_of_mul h)).1
      have h' := left_ne_zero_of_mul h
      rw [hXx] at h'
      exact hz (by rw [(ite_ne_right_iff.1 h').1.2, hℓ])
    · simp

/-- **Complexes with dots and a weight have Khovanov homology.** -/
theorem nonempty_gradedCohomology_equiv_directSum_homology_of_weight [CharZero K]
    (o : P.Orientation) (deg : EnhancedState P → ℤ) {d b : Module.End K (EnhancedState P → K)}
    {X : P.Edge → Module.End K (EnhancedState P → K)} {w : K} (hw : w ≠ 0)
    (hdeg : ∀ x, deg x = x.homologicalDegree o - x.quantumDegree o)
    (hd : ∀ x y, d (Pi.single x 1) y ≠ 0 → x.state < y.state ∧ deg y = deg x + 1)
    (hb : ∀ x y, b (Pi.single x 1) y ≠ 0 → x.state ≤ y.state ∧ deg y = deg x)
    (hX : ∀ e x y, X e (Pi.single x 1) y ≠ 0 → x.state ≤ y.state)
    (hXx : ∀ e s, ∀ ℓ ℓ' : P.Circle s → Bool, X e (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
      if ℓ (P.circleOf s e) = false ∧ ℓ' = update ℓ (P.circleOf s e) true then 1 else 0)
    (hbX : ∀ e s, ∀ ℓ ℓ' : P.Circle s → Bool, (b * X e - X e * b) (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩ =
      w * X e (Pi.single ⟨s, ℓ⟩ 1) ⟨s, ℓ'⟩)
    (hdd : d * d = 0) (hbd : Commute b d) (hXd : ∀ e, Commute (X e) d)
    (hne : ∀ s k, s k = false → ∃ ℓ ℓ', d (Pi.single ⟨s, ℓ⟩ 1) ⟨update s k true, ℓ'⟩ ≠ 0)
    {C : ℤ → Submodule K (EnhancedState P → K)}
    (hC : ∀ k f, f ∈ C k ↔ ∀ x, f x ≠ 0 → deg x = k) (k : ℤ) :
    Nonempty (gradedCohomology d C k ≃ₗ[K] ⨁ i : ℤ, homology K P o i (i - k)) := by
  have h : ∀ x : EnhancedState P, deg x = x.height - x.qDegree +
      ((univ.filter fun c => P.sign o c = -1).card - (univ.filter fun c => P.sign o c = 1).card) :=
    fun x => by
      rw [hdeg, homologicalDegree_eq_height, quantumDegree_eq_qDegree, height_eq_cube,
        qDegree_eq_cube]
      ring
  have hb' : ∀ x y, b (Pi.single x 1) y ≠ 0 → x.state ≤ y.state ∧
      y.height - y.qDegree = x.height - x.qDegree := fun x y h' =>
    ⟨(hb x y h').1, by have := (hb x y h').2; rw [h, h] at this; omega⟩
  have hbs := weight_on_state hb' hX hXx hbX
  refine nonempty_gradedCohomology_equiv_of_weight (b := b) (w := w)
    (c := fun s => b (Pi.single ⟨s, fun _ => false⟩ 1) ⟨s, fun _ => false⟩) (fun x y h' =>
    ⟨(hd x y h').1, ?_⟩) ?_ hbd.eq (fun x => (hbs ..).trans (if_pos rfl)) hne hX hXx
    (fun e => (hXd e).eq) hw hdd o (fun k f => by simp only [hC, hdeg]) k
  · have := (hd x y h').2
    rw [h, h] at this
    omega
  · rintro ⟨s, ℓ⟩ ⟨t, ℓ'⟩ h'
    refine or_iff_not_imp_left.2 fun hne => ⟨lt_of_le_of_ne (hb' _ _ h').1 ?_, (hb' _ _ h').2⟩
    rintro (rfl : s = t)
    rw [hbs] at h'
    exact hne (by rw [(ite_ne_right_iff.1 h').1])

end SymplecticKhovanov
