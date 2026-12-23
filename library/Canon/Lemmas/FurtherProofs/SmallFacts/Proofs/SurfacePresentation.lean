/-
The loops of the standard surface present its fundamental group.
-/
import Canon.Bridge.Proofs.Waldhausen.PuncturedPlane

/-!
# The presentation of the group of the standard surface

The two planes of symmetry cut the standard surface into four quarters.  Labels of the quarters
near each point, with values in a group, give a homomorphism of the fundamental group, so every
tuple that satisfies the relation of the surface is the image of the loops.  In particular the loops
present the fundamental group.

## Main results

* `FurtherProofs.SmallFacts.exists_hom_of_labels`
* `FurtherProofs.SmallFacts.exists_hom_of_relation`
* `FurtherProofs.SmallFacts.bijective_presentation`
-/

open Set Filter Function Topology
open scoped unitInterval Manifold
open Path.Homotopic.Quotient (mk)
open Canon.StandardSurface Canon.CharacterVariety.HandlebodyDensity Canon.HandlebodyProfile
open Canon.RegularFunction

namespace FurtherProofs.SmallFacts

/-- Labels of the members of a closed cover that change near each point by one factor give a
homomorphism of the fundamental group: its value at a loop that goes out in one member and comes
back in another is the quotient of their labels at the turning point. -/
theorem exists_hom_of_labels {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {X ι G : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [LocallyPathConnectedSpace X] [Group G] {Q : ι → Set X}
    (hQ : ∀ x, ∃ q, x ∈ Q q) (l : X → ι → G)
    (hl : ∀ x, ∀ᶠ p in 𝓝 x, ∀ q, p ∈ Q q → x ∈ Q q ∧
      ∀ q', p ∈ Q q' → (l p q)⁻¹ * l p q' = (l x q)⁻¹ * l x q')
    {x₀ : X} (h₀ : ∀ q, l x₀ q = 1) :
    ∃ f : FundamentalGroup X x₀ →* G, ∀ (q q' : ι) (p : X) (γ γ' : Path x₀ p),
      range γ ⊆ Q q → range γ' ⊆ Q q' →
        f (FundamentalGroup.fromPath ((mk γ').trans (mk γ).symm)) = (l p q)⁻¹ * l p q' := by
  choose k hk using hQ
  choose N hN hxN hNl hsc using fun x =>
    Canon.PathClass.exists_isSimplyConnected_nhd_of_model J x (hl x)
  obtain ⟨Ψ, hΨ, hloc⟩ := Canon.exists_pathValue_of_cover (U := N) hN (fun x => ⟨x, hxN x⟩)
    (fun x _ => ⟨univ, univ_mem, fun a p _ =>
      have := (hsc x).simplyConnectedSpace
      SimplyConnectedSpace.paths_homotopic p (Path.refl a)⟩)
    (fun x a b _ => (l x (k b))⁻¹ * l x (k a)) (fun x a b c γ δ => by group)
    (fun x y a b a' b' p p' h => by
      have hc : IsLocallyConstant fun t => l x (k (p t)) * (l y (k (p t)))⁻¹ :=
        IsLocallyConstant.iff_eventually_eq _ |>.2 fun t => by
          filter_upwards [(continuous_subtype_val.comp p.continuous).continuousAt.eventually
            (hl (p t))] with s hs
          have h1 := hNl x (p t).2 (k (p s)) (hs _ (hk _)).1
          have h2 := hNl y (h t ▸ (p' t).2) (k (p s)) (hs _ (hk _)).1
          have h3 := (h1.2 _ (hk (p t))).symm.trans (h2.2 _ (hk (p t)))
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul] at h3
          exact h3.symm
      have h0 := hc.apply_eq_of_preconnectedSpace 0 1
      have ha : (a : X) = a' := by simpa using h 0
      have hb : (b : X) = b' := by simpa using h 1
      simp only [Path.source, Path.target] at h0
      rw [← ha, ← hb, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_inv_eq_iff_eq_mul]
      exact h0)
  have key (q : ι) (a b : X) (γ : Path a b) (hγ : range γ ⊆ Q q) :
      Ψ a b (mk γ) = ((l b (k b))⁻¹ * l b q) * ((l a q)⁻¹ * l a (k a)) := by
    let γ' : Path (⟨a, hγ ⟨0, γ.source⟩⟩ : Q q) ⟨b, hγ ⟨1, γ.target⟩⟩ :=
      { toFun := fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    refine Canon.PathClass.induction_of_local (X := Q q) (U := fun x => Subtype.val ⁻¹' N x)
      (fun x => (hN x).preimage continuous_subtype_val) (fun y => ⟨y, hxN y⟩)
      (R := fun a b γ => Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) =
        ((l b (k b))⁻¹ * l b q) * ((l a q)⁻¹ * l a (k a))) (fun a b c γ δ h h' => ?_)
      (fun x a b γ h => ?_) (mk γ')
    · induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
      induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
      rw [← Path.Homotopic.Quotient.mk_map] at h h'
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
        Path.Homotopic.Quotient.mk_trans]
      exact (hΨ _ _ _ _ _).trans ((congrArg₂ (· * ·) h' h).trans (by group))
    · let p : Path (⟨a, h ⟨0, γ.source⟩⟩ : N x) ⟨b, h ⟨1, γ.target⟩⟩ :=
        { toFun := fun t => ⟨γ t, h ⟨t, rfl⟩⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      have e := hloc x _ _ (mk p)
      rw [← Path.Homotopic.Quotient.mk_map] at e ⊢
      refine e.trans ?_
      rw [(hNl x (h ⟨1, γ.target⟩) _ (hk b)).2 q b.2, (hNl x (h ⟨0, γ.source⟩) q a.2).2 _ (hk a)]
      group
  refine ⟨MonoidHom.mk' (fun γ => Ψ x₀ x₀ γ) fun γ δ => hΨ _ _ _ δ γ, fun q q' p γ γ' hγ hγ' => ?_⟩
  show Ψ _ _ _ = _
  rw [hΨ, key q' _ _ γ' hγ', ← Path.Homotopic.Quotient.mk_symm, key q _ _ γ.symm
    (by rwa [Path.symm_range])]
  simp [h₀]

/-- The label of a quarter at a point, from those of the crossings of the axis on the upper and on
the lower sheet and of the equator. -/
private def cornerLabel {G : Type*} [Group G] (a b c : G) (q : Bool × Bool) : G :=
  (if q.2 then 1 else c) * if q.1 then 1 else if q.2 then a else b

/-- The quotients of the labels only see the crossings between the two quarters. -/
private theorem cornerLabel_eq {G : Type*} [Group G] {a b c a' b' c' : G} {q q' : Bool × Bool}
    (h1 : q.1 ≠ q'.1 → a = a' ∧ b = b') (h2 : q.2 ≠ q'.2 → (q.1 = true ∨ q'.1 = true) → c = c')
    (h3 : q.2 ≠ q'.2 → q.1 = false ∧ q'.1 = false → a⁻¹ * (c * b) = a'⁻¹ * (c' * b')) :
    (cornerLabel a b c q)⁻¹ * cornerLabel a b c q' =
      (cornerLabel a' b' c' q)⁻¹ * cornerLabel a' b' c' q' := by
  obtain ⟨s, t⟩ := q
  obtain ⟨s', t'⟩ := q'
  cases s <;> cases s' <;> cases t <;> cases t' <;> simp_all [cornerLabel, mul_assoc]
  simpa [mul_assoc] using congrArg (·⁻¹) h3

/-- A number with both signs is zero. -/
private theorem eq_zero_of_sign {s s' : Bool} (h : s ≠ s') {y : ℝ} (h1 : 0 ≤ sign s * y)
    (h2 : 0 ≤ sign s' * y) : y = 0 := by
  cases s <;> cases s' <;> simp [sign] at h h1 h2 <;> linarith

/-- The number of holes to the left of a point. -/
private theorem exists_leftNumber (g : ℕ) : ∃ n : ℝ → ℕ, ∀ x m,
    n x = m ↔ m ≤ g ∧ (m = 0 ∨ 3 * (m : ℝ) < x) ∧ (m = g ∨ x ≤ 3 * ((m : ℝ) + 1)) := by
  have h (x : ℝ) : ∃ m : ℕ, m ≤ g ∧ (m = 0 ∨ 3 * (m : ℝ) < x) ∧
      (m = g ∨ x ≤ 3 * ((m : ℝ) + 1)) := by
    induction g with
    | zero => exact ⟨0, le_rfl, .inl rfl, .inl rfl⟩
    | succ g ih =>
      obtain ⟨m, hm, h1, h2⟩ := ih
      by_cases h : x ≤ 3 * ((m : ℝ) + 1)
      · exact ⟨m, hm.trans g.le_succ, h1, .inr h⟩
      · obtain rfl := h2.resolve_right h
        exact ⟨m + 1, le_rfl, .inr (by push_cast; linarith), .inl rfl⟩
  choose n hn using h
  refine ⟨n, fun x m => ⟨fun e => e ▸ hn x, fun ⟨hm, h1, h2⟩ => ?_⟩⟩
  obtain ⟨hm', h1', h2'⟩ := hn x
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have h3 : ((n x : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    linarith [h1.resolve_left (by omega), h2'.resolve_left (by omega)]
  · have h3 : (m : ℝ) + 1 ≤ n x := by exact_mod_cast hlt
    linarith [h1'.resolve_left (by omega), h2.resolve_left (by omega)]

/-- The loops of the standard surface take all values that satisfy its relation. -/
theorem exists_hom_of_relation {G : Type*} [Group G] {g : ℕ} {P : Tuple G} (hP : P.Relation g) :
    ∃ f : FundamentalGroup (Surface g) (base g) →* G, ∀ k < g,
      f ((loops g).x k) = P.x k ∧ f ((loops g).s k) = P.s k := by
  classical
  obtain ⟨n, hn⟩ := exists_leftNumber g
  let A (m : ℕ) : G := (prefixProd P.x m)⁻¹
  let B (m : ℕ) : G := (prefixProd P.y m)⁻¹
  let c (p : Surface g) : G := if h : ∃ i : Fin g, factor g (some i) (incl p) = 0 then
    (P.s h.choose)⁻¹ else if incl p 1 < 0 then A (n (incl p 0)) * (B (n (incl p 0)))⁻¹ else 1
  let l (p : Surface g) : Bool × Bool → G :=
    cornerLabel (A (n (incl p 0))) (B (n (incl p 0))) (c p)
  have hA0 : A 0 = 1 := by simp [A, prefixProd_zero]
  have hB0 : B 0 = 1 := by simp [B, prefixProd_zero]
  have hAB : A g = B g := by simp only [A, B, hP.symm]
  have hlpc : LocallyPathConnectedSpace (Surface g) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  -- the labels across the circles
  let u (k : Option (Fin g)) : G := k.elim 1 fun i => (P.s i)⁻¹
  let w (k : Option (Fin g)) : G := k.elim 1 fun i => (A i)⁻¹ * (P.s i)⁻¹ * B i
  have hc {i : Fin g} {p : Surface g} (h : factor g (some i) (incl p) = 0) : c p = (P.s i)⁻¹ := by
    have h' : ∃ i : Fin g, factor g (some i) (incl p) = 0 := ⟨i, h⟩
    have e : h'.choose = i := by
      by_contra hne
      have := half_le_factor (k := some i) (l := some h'.choose) (q := incl p) (by rw [h]; norm_num)
        (by simpa using Ne.symm hne)
      rw [h'.choose_spec] at this
      norm_num at this
    simp only [c, dif_pos h', e]
  have hnone {p : Surface g} (h : factor g none (incl p) = 0) :
      ¬∃ i : Fin g, factor g (some i) (incl p) = 0 := fun ⟨i, hi⟩ => by
    have := half_le_factor (k := some i) (l := none) (q := incl p) (by rw [hi]; norm_num) (by simp)
    rw [h] at this
    norm_num at this
  have hu {k : Option (Fin g)} {p : Surface g} (h : factor g k (incl p) = 0)
      (h1 : 0 ≤ incl p 1) : c p = u k := by
    cases k with
    | some i => exact hc h
    | none => simp [c, u, hnone h, h1.not_gt]
  have hw {k : Option (Fin g)} {p : Surface g} (h : factor g k (incl p) = 0)
      (h1 : incl p 1 ≤ 0) : (A (n (incl p 0)))⁻¹ * c p * B (n (incl p 0)) = w k := by
    cases k with
    | some i =>
      rw [hc h]
      simp only [factor] at h
      have hx : |incl p 0 - 3 * ((i : ℕ) + 1)| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        nlinarith [sq_nonneg (incl p 1)]
      obtain ⟨hx1, hx2⟩ := abs_le.1 hx
      obtain h' | h' : n (incl p 0) = i ∨ n (incl p 0) = i + 1 := by
        rcases le_or_gt (incl p 0) (3 * (((i : ℕ) : ℝ) + 1)) with h3 | h3
        · exact .inl ((hn _ _).2 ⟨i.2.le, .inr (by linarith), .inr h3⟩)
        · exact .inr ((hn _ _).2
            ⟨i.2, .inr (by push_cast; linarith), .inr (by push_cast; linarith)⟩)
      · rw [h']
        rfl
      · rw [h']
        simp only [A, B, w, Option.elim_some, prefixProd_succ, Tuple.y]
        group
    | none =>
      rcases h1.lt_or_eq with h1 | h1
      · simp only [c, dif_neg (hnone h), if_pos h1, w, Option.elim_none]
        group
      · simp only [c, dif_neg (hnone h), h1, lt_irrefl, if_false, w, Option.elim_none, mul_one]
        have h' : n (incl p 0) = 0 ∨ n (incl p 0) = g := by
          have hg : (0 : ℝ) ≤ g := g.cast_nonneg
          have h2 : incl p 0 = -(3 * (g : ℝ) + 2) ∨ incl p 0 = 3 * (g : ℝ) + 2 := by
            simp only [factor, h1] at h
            rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show incl p 0 ^ 2 = (3 * (g : ℝ) + 2) ^ 2 by
              linarith) with h | h
            exacts [.inr h, .inl h]
          rcases h2 with h2 | h2
          · exact .inl ((hn _ _).2 ⟨g.zero_le, .inl rfl, .inr (by simp; linarith)⟩)
          · exact .inr ((hn _ _).2 ⟨le_rfl, .inr (by linarith), .inl rfl⟩)
        rcases h' with h' | h' <;> simp [h', hA0, hB0, hAB]
  have hcont (j : Fin 3) : Continuous fun p : Surface g => incl p j := by
    have := isEmbedding_incl (f := regular g) |>.continuous
    fun_prop
  have hclosed (q : Bool × Bool) : IsClosed (quarter g q) :=
    (isClosed_le continuous_const (continuous_const.mul (hcont 1))).inter
      (isClosed_le continuous_const (continuous_const.mul (hcont 2)))
  have hcov (p : Surface g) : ∃ q, p ∈ quarter g q := by
    refine ⟨(decide (0 ≤ incl p 1), decide (0 ≤ incl p 2)), ?_, ?_⟩ <;> simp only [sign] <;>
      split_ifs with h <;> simp at h <;> linarith
  have hl (x : Surface g) : ∀ᶠ p in 𝓝 x, ∀ q, p ∈ quarter g q → x ∈ quarter g q ∧
      ∀ q', p ∈ quarter g q' → (l p q)⁻¹ * l p q' = (l x q)⁻¹ * l x q' := by
    have h0 : ∀ᶠ p in 𝓝 x, ∀ q, p ∈ quarter g q → x ∈ quarter g q := eventually_all.2 fun q => by
      by_cases hx : x ∈ quarter g q
      · exact .of_forall fun _ _ => hx
      · filter_upwards [(hclosed q).isOpen_compl.mem_nhds hx] with p hp h using absurd h hp
    have h1 : ∀ᶠ p in 𝓝 x, incl x 1 = 0 → n (incl p 0) = n (incl x 0) := by
      by_cases hx : incl x 1 = 0
      · obtain ⟨hm, h3, h4⟩ := (hn (incl x 0) _).1 rfl
        have h5 : ∀ᶠ p in 𝓝 x, n (incl x 0) = 0 ∨ 3 * (n (incl x 0) : ℝ) < incl p 0 := h3.elim
          (fun h => .of_forall fun _ => .inl h)
          fun h => ((hcont 0).continuousAt.eventually (lt_mem_nhds h)).mono fun _ => .inr
        have h6 : ∀ᶠ p in 𝓝 x, n (incl x 0) = g ∨ incl p 0 ≤ 3 * ((n (incl x 0) : ℝ) + 1) := by
          by_cases hg : n (incl x 0) = g
          · exact .of_forall fun _ => .inl hg
          · have h := factor_incl_nonneg x (some ⟨_, lt_of_le_of_ne hm hg⟩)
            simp only [factor, hx] at h
            have h7 := lt_of_le_of_ne (h4.resolve_left hg) fun e => by
              rw [sub_eq_zero.2 e] at h
              norm_num at h
            exact ((hcont 0).continuousAt.eventually (gt_mem_nhds h7)).mono fun _ h => .inr h.le
        filter_upwards [h5, h6] with p h5 h6 _ using (hn _ _).2 ⟨hm, h5, h6⟩
      · exact .of_forall fun _ h => absurd h hx
    have h2 : ∀ᶠ p in 𝓝 x, incl p 2 = 0 →
        ∃ k, factor g k (incl p) = 0 ∧ factor g k (incl x) = 0 := by
      by_cases hx : incl x 2 = 0
      · obtain ⟨k, hk⟩ := (height_eq_zero_iff x).1 hx
        have h3 : Continuous fun p : Surface g => factor g k (incl p) :=
          (contDiff_factor g k).continuous.comp isEmbedding_incl.continuous
        filter_upwards [h3.continuousAt.eventually
          (gt_mem_nhds (show factor g k (incl x) < 1 / 2 by rw [hk]; norm_num))] with p hp h
        obtain ⟨k', hk'⟩ := (height_eq_zero_iff p).1 h
        obtain rfl : k = k' := by
          by_contra hne
          have := half_le_factor hp hne
          rw [hk'] at this
          norm_num at this
        exact ⟨k, hk', hk⟩
      · filter_upwards [(hcont 2).continuousAt.eventually (isOpen_ne.mem_nhds hx)] with p hp h
          using absurd h hp
    filter_upwards [h0, h1, h2] with p h0 h1 h2 q hq
    refine ⟨h0 q hq, fun q' hq' => ?_⟩
    have hx := h0 q hq
    have hx' := h0 q' hq'
    obtain ⟨s, τ⟩ := q
    obtain ⟨s', τ'⟩ := q'
    simp only [quarter, mem_ofPred_eq] at hq hq' hx hx'
    have e1 (h : s ≠ s') : n (incl p 0) = n (incl x 0) := h1 (eq_zero_of_sign h hx.1 hx'.1)
    have e2 (h : τ ≠ τ') : ∃ k, factor g k (incl p) = 0 ∧ factor g k (incl x) = 0 :=
      h2 (eq_zero_of_sign h hq.2 hq'.2)
    refine cornerLabel_eq (fun h => ?_) (fun h hs => ?_) fun h ⟨hs, hs'⟩ => ?_
    · rw [e1 h]
      exact ⟨rfl, rfl⟩
    · obtain ⟨k, hk, hk'⟩ := e2 h
      rcases hs with rfl | rfl
      · rw [hu hk (by simpa [sign] using hq.1), hu hk' (by simpa [sign] using hx.1)]
      · rw [hu hk (by simpa [sign] using hq'.1), hu hk' (by simpa [sign] using hx'.1)]
    · obtain ⟨k, hk, hk'⟩ := e2 h
      obtain rfl : s = false := hs
      rw [← mul_assoc, ← mul_assoc, hw hk (by simpa [sign] using hq.1),
        hw hk' (by simpa [sign] using hx.1)]
  obtain ⟨f, hf⟩ := exists_hom_of_labels (𝓡 2) hcov l hl (x₀ := base g) fun q => by
    have h : factor g none (incl (base g)) = 0 := by simp [factor]; ring
    have h' : n (incl (base g) 0) = 0 :=
      (hn _ _).2 ⟨g.zero_le, .inl rfl, .inr (by simp; linarith [g.cast_nonneg (α := ℝ)])⟩
    have h1 : c (base g) = 1 := hu h (by simp)
    simp only [l, h', h1, hA0, hB0, cornerLabel, ite_self, mul_one]
  have hcross (q q' : Bool × Bool) (k : ℕ) : f (crossing g q q' k) =
      (l (rightEnd g k) q)⁻¹ * l (rightEnd g k) q' :=
    hf q q' _ _ _ (range_subset_iff.2 (joinedIn_base (rightEnd_mem k q)).somePath_mem)
      (range_subset_iff.2 (joinedIn_base (rightEnd_mem k q')).somePath_mem)
  have hr {k : ℕ} (hk : k ≤ g) : incl (rightEnd g k) = !₂[3 * (k : ℝ) + 2, 0, 0] := by
    have h1 : -(3 * (g : ℝ) + 2) ≤ 3 * (k : ℝ) + 2 := by
      linarith [g.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]
    rw [rightEnd, incl_lift true (inRegion_segment hk h1 (.inr (by linarith)) le_rfl),
      Real.sqrt_eq_zero'.2 (profile_rightEnd_nonpos k), mul_zero]
  have hnr {k : ℕ} (hk : k ≤ g) : n (incl (rightEnd g k) 0) = k :=
    (hn _ _).2 ⟨hk, .inr (by simp [hr hk]), .inr (by simp [hr hk]; linarith)⟩
  refine ⟨f, fun k hk => ⟨?_, ?_⟩⟩
  · simp only [loops, upperLoop, map_mul, map_inv, hcross, l, cornerLabel, hnr hk.le, hnr hk, A,
      prefixProd_succ]
    simp
  · have h := hc (i := ⟨k, hk⟩) (p := rightEnd g k) (by simp [factor, hr hk.le]; ring)
    simp only [loops, arcLoop, map_inv, hcross, l, cornerLabel, h]
    simp

/-- The loops of the standard surface present its fundamental group. -/
theorem bijective_presentation (g : ℕ) : Bijective (presentation g) := by
  obtain ⟨f, hf⟩ := exists_hom_of_relation (relation_universalTuple (g := g))
  have h : f.comp (presentation g) = MonoidHom.id _ := PresentedGroup.ext fun x => by
    rw [MonoidHom.comp_apply, presentation, representationOfTuple, PresentedGroup.toGroup.of]
    refine (congrFun (Tuple.standard_map f g (loops g)) x).symm.trans ?_
    rw [Tuple.standard_congr (fun k hk => (hf k hk).1) fun k hk => (hf k hk).2, universalTuple,
      standard_ofStandard]
    rfl
  exact ⟨LeftInverse.injective (DFunLike.congr_fun h), presentation_surjective⟩

end FurtherProofs.SmallFacts
