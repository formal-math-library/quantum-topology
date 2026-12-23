/-
The subtrees at two neighbouring nodes with a common fibre may be exchanged.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry

/-!
# The exchange of subtrees

Two pairs of pants times the circle whose fibres are matched make the product of the circle and a
sphere with four holes.  A half turn of a disc with two of the holes shows that this sphere can be
cut in another way, so the four subtrees may be distributed differently to the two nodes:
`GraphManifold.ClosedCode.Realises.exchange`.

The sphere with four holes is the union of the pair of pants `holedAnnulus 1` and its image under
`z ↦ 4 / z`, which is a half turn about `2`.  The circles about `2` that are invariant under it are
those on which `Re z / (|z|² + 4)` is constant.
-/

open Topology Manifold3 Set Function Complex

noncomputable section

universe u v

namespace FurtherProofs.GraphManifold

/-! ### Glued spaces -/

section

variable {A B N X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  {f : A → X} {g : B → X} {a : N → A} {b : N → B}

/-- The pieces of a glued space may be replaced by homeomorphic ones. -/
theorem IsGluedAlong.comp_homeomorph {A' B' N' : Type*} [TopologicalSpace A'] [TopologicalSpace B']
    (h : IsGluedAlong f g a b) (e : A' ≃ₜ A) (e' : B' ≃ₜ B) (σ : N' ≃ N) {a' : N' → A'}
    {b' : N' → B'} (ha : ∀ y, e (a' y) = a (σ y)) (hb : ∀ y, e' (b' y) = b (σ y)) :
    IsGluedAlong (f ∘ e) (g ∘ e') a' b' where
  left := h.left.comp e.isClosedEmbedding
  right := h.right.comp e'.isClosedEmbedding
  cover := by rw [e.surjective.range_comp, e'.surjective.range_comp, h.cover]
  eq_iff x z := by
    simp_rw [comp_apply, h.eq_iff, ← σ.exists_congr_right, ← ha, ← hb, e.injective.eq_iff,
      e'.injective.eq_iff]

/-- The product of a glued space and another space is glued from the products. -/
theorem IsGluedAlong.prod {Z : Type*} [TopologicalSpace Z] (h : IsGluedAlong f g a b) :
    IsGluedAlong (Prod.map f (id : Z → Z)) (Prod.map g id) (Prod.map a id) (Prod.map b id) where
  left := h.left.prodMap .id
  right := h.right.prodMap .id
  cover := by rw [range_prodMap, range_prodMap, ← union_prod, h.cover, range_id, univ_prod_univ]
  eq_iff x z := by
    simp [Prod.ext_iff, h.eq_iff]
    grind

/-- Let `X` be glued from two pieces `A` and `B`, and let `Y` be glued from `X` and two further
pieces, which are attached to `A` and to `B` away from their common seam.  Then `Y` is glued from
the space made of `A` and the first of these pieces and that made of `B` and the second. -/
theorem IsGluedAlong.exists_regroup (h : IsGluedAlong f g a b) {S T M₁ M₂ N₁ N₂ Y : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace M₁] [TopologicalSpace M₂]
    [TopologicalSpace Y] {p₁ : A → M₁} {q₁ : S → M₁} {n₁ : N₁ → A} {s : N₁ → S}
    (h₁ : IsGluedAlong p₁ q₁ n₁ s) {p₂ : B → M₂} {q₂ : T → M₂} {n₂ : N₂ → B} {t : N₂ → T}
    (h₂ : IsGluedAlong p₂ q₂ n₂ t) {i : X → Y} {j : S ⊕ T → Y}
    (hY : IsGluedAlong i j (Sum.elim (f ∘ n₁) (g ∘ n₂)) (Sum.map s t)) (hn₁ : ∀ x y, a x ≠ n₁ y)
    (hn₂ : ∀ x y, b x ≠ n₂ y) :
    ∃ (e₁ : M₁ → Y) (e₂ : M₂ → Y), IsGluedAlong e₁ e₂ (p₁ ∘ a) (p₂ ∘ b) := by
  obtain ⟨e₁, he₁, hp₁, hq₁⟩ := h₁.exists_isClosedEmbedding (hY.left.comp h.left)
    (hY.right.comp .inl) fun x z => by simp [hY.eq_iff, h.left.injective.eq_iff]
  obtain ⟨e₂, he₂, hp₂, hq₂⟩ := h₂.exists_isClosedEmbedding (hY.left.comp h.right)
    (hY.right.comp .inr) fun x z => by simp [hY.eq_iff, h.right.injective.eq_iff]
  refine ⟨e₁, e₂, he₁, he₂, eq_univ_of_forall fun x => ?_, fun x z => ⟨?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ | ⟨x | x, rfl⟩ := hY.cover.superset (mem_univ x)
    · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := h.cover.superset (mem_univ x)
      exacts [.inl ⟨_, hp₁ x⟩, .inr ⟨_, hp₂ x⟩]
    exacts [.inl ⟨_, hq₁ x⟩, .inr ⟨_, hq₂ x⟩]
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := h₁.cover.superset (mem_univ x) <;>
      obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := h₂.cover.superset (mem_univ z) <;> intro hxz
    · rw [hp₁, hp₂] at hxz
      obtain ⟨y, rfl, rfl⟩ := (h.eq_iff x z).1 (hY.left.injective hxz)
      exact ⟨y, rfl, rfl⟩
    · rw [hp₁, hq₂] at hxz
      obtain ⟨y | y, hx, hz⟩ := (hY.eq_iff _ _).1 hxz
      · exact absurd hz Sum.inr_ne_inl
      · obtain ⟨y', -, hy⟩ := (h.eq_iff _ _).1 hx
        exact absurd hy.symm (hn₂ _ _)
    · rw [hq₁, hp₂] at hxz
      obtain ⟨y | y, hx, hz⟩ := (hY.eq_iff _ _).1 hxz.symm
      · obtain ⟨y', hy, -⟩ := (h.eq_iff _ _).1 hx.symm
        exact absurd hy.symm (hn₁ _ _)
      · exact absurd hz Sum.inl_ne_inr
    · rw [hq₁, hq₂] at hxz
      exact absurd (hY.right.injective hxz) Sum.inl_ne_inr
  · rintro ⟨y, rfl, rfl⟩
    exact (hp₁ _).trans ((congrArg i ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩)).trans (hp₂ _).symm)

end

/-! ### The half turn of the sphere with four holes -/

/-- The sphere with four holes: the pair of pants and its image under `z ↦ 4 / z`, which meet in the
outer circle of the pair of pants. -/
private def fourHoled : Set ℂ :=
  {z | z ∈ holedAnnulus 1 ∨ 4 / z ∈ holedAnnulus 1}

/-- The function that is constant on the circles about `2` invariant under `z ↦ 4 / z`. -/
private def level (z : ℂ) : ℝ :=
  z.re / (‖z‖ ^ 2 + 4)

/-- The amount of turning, which is `1` near `2` and dies out before the holes that stay fixed. -/
private def amount (z : ℂ) : ℝ :=
  max 0 (min 1 (60 * level z - 5))

/-- The map that turns each of the invariant circles about `2` by the amount given there, for
`e = 1`, and its inverse for `e = -1`. -/
private def turn (e : ℝ) (z : ℂ) : ℂ :=
  (2 * (1 - amount z) * z - 4 * I * (e * amount z)) /
    (2 * (1 - amount z) - I * (e * amount z) * z)

private theorem re_pos_of_amount {z : ℂ} (h : amount z ≠ 0) : 0 < z.re := by
  by_contra! h'
  have h1 : level z ≤ 0 := div_nonpos_of_nonpos_of_nonneg h' (by positivity)
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

private theorem turn_aux {e : ℝ} (he : e ≠ 0) (z : ℂ) :
    (2 * (1 - amount z) - I * (e * amount z) * z : ℂ) ≠ 0 := by
  intro h
  by_cases h0 : amount z = 0
  · simp [h0] at h
  · have := congrArg im h
    simp [h0, he, (re_pos_of_amount h0).ne'] at this

private theorem turn_mul {e : ℝ} (he : e ≠ 0) (z : ℂ) :
    turn e z * (2 * (1 - amount z) - I * (e * amount z) * z) =
      2 * (1 - amount z) * z - 4 * I * (e * amount z) :=
  div_mul_cancel₀ _ (turn_aux he z)

private theorem turn_of_zero {e : ℝ} {z : ℂ} (h : amount z = 0) : turn e z = z := by
  simp [turn, h]

private theorem turn_of_one {z : ℂ} (h : amount z = 1) : turn 1 z = 4 / z := by
  simp [turn, h, mul_comm _ I, mul_div_mul_left _ _ I_ne_zero]

private theorem amount_turn {e : ℝ} (he : e ≠ 0) (z : ℂ) : amount (turn e z) = amount z := by
  by_cases h0 : amount z = 0
  · rw [turn_of_zero h0]
  have h1 := congrArg re (turn_mul he z)
  have h2 := congrArg im (turn_mul he z)
  simp at h1 h2
  have h : level (turn e z) = level z := by
    rw [level, level, div_eq_div_iff (by positivity) (by positivity), Complex.sq_norm,
      Complex.sq_norm, normSq_apply, normSq_apply]
    refine mul_left_cancel₀ (mul_ne_zero he h0) ?_
    linear_combination (z.im - (turn e z).im) * h1 + ((turn e z).re - z.re) * h2
  rw [amount, h, amount]

private theorem turn_neg_turn {e : ℝ} (he : e ≠ 0) (z : ℂ) : turn (-e) (turn e z) = z := by
  have h := turn_aux (neg_ne_zero.2 he) (turn e z)
  rw [amount_turn he] at h
  rw [turn, amount_turn he, div_eq_iff h]
  refine mul_right_cancel₀ (turn_aux he z) ?_
  push_cast
  linear_combination (2 * (1 - amount z) - z * I * (e * amount z)) * turn_mul he z

private theorem continuous_turn {e : ℝ} (he : e ≠ 0) : Continuous (turn e) := by
  have h : Continuous level :=
    continuous_re.div (by fun_prop) fun z => ne_of_gt (by positivity)
  have h' : Continuous amount := by
    unfold amount
    fun_prop
  exact Continuous.div (by fun_prop) (by fun_prop) (turn_aux he)

private theorem ne_zero_of_mem {z : ℂ} (hz : z ∈ holedAnnulus 1) : z ≠ 0 :=
  norm_pos_iff.1 (by linarith [(mem_pants.1 hz).1])

private theorem amount_div {z : ℂ} (hz : z ≠ 0) : amount (4 / z) = amount z := by
  have h : (4 / z).re = 4 * z.re / ‖z‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [div_re]
  have h' : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [amount, amount, level, level, h, norm_div, Complex.norm_ofNat]
  congr 4
  field_simp
  ring

/-- The hole about `3 / 4` makes a half turn. -/
private theorem amount_of_norm_sub_le {z : ℂ} (hz : ‖z - 3 / 4‖ ≤ 1 / 4) : amount z = 1 := by
  have h1 := (abs_re_le_norm _).trans hz
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, normSq_apply] at hz
  norm_num [abs_le] at h1 hz
  have h2 : 1 / 10 ≤ level z := by
    rw [level, div_le_div_iff₀ (by norm_num) (by positivity), Complex.sq_norm, normSq_apply]
    nlinarith
  rw [amount, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The hole about `0` stays fixed. -/
private theorem amount_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : amount z = 0 := by
  have h : level z ≤ 1 / 12 := by
    rw [level, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [re_le_norm z, sq_nonneg ‖z‖]
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem mem_fourHoled {z : ℂ} (h0 : amount z ≠ 0) (h1 : amount z ≠ 1) :
    z ∈ fourHoled := by
  have key {w : ℂ} (hw : amount w = amount z) (hw' : ‖w‖ ≤ 2) : w ∈ holedAnnulus 1 :=
    mem_pants.2 ⟨le_of_not_ge fun h => h0 (hw ▸ amount_of_norm_le h), hw',
      le_of_not_ge fun h => h1 (hw ▸ amount_of_norm_sub_le h)⟩
  obtain h | h := le_or_gt ‖z‖ 2
  · exact .inl (key rfl h)
  · refine .inr (key (amount_div (norm_pos_iff.1 (by linarith))) ?_)
    rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (by linarith)]
    linarith

/-- The half turn about `2`, which exchanges two of the four holes. -/
private def halfTurn : fourHoled ≃ₜ fourHoled :=
  Homeomorph.subtype
    { toFun := turn 1
      invFun := turn (-1)
      left_inv := turn_neg_turn one_ne_zero
      right_inv z := by simpa using turn_neg_turn (neg_ne_zero.2 one_ne_zero) z
      continuous_toFun := continuous_turn one_ne_zero
      continuous_invFun := continuous_turn (neg_ne_zero.2 one_ne_zero) } fun z => by
    change _ ↔ turn 1 z ∈ fourHoled
    by_cases h0 : amount z = 0
    · rw [turn_of_zero h0]
    by_cases h1 : amount z = 1
    · rw [turn_of_one h1]
      change _ ∨ _ ↔ _ ∨ _
      simp [or_comm]
    · exact iff_of_true (mem_fourHoled h0 h1)
        (mem_fourHoled (by rwa [amount_turn one_ne_zero]) (by rwa [amount_turn one_ne_zero]))

/-! ### The sphere with four holes made of two pairs of pants -/

/-- The first pair of pants in the sphere with four holes. -/
private def firstPants (p : holedAnnulus 1) : fourHoled :=
  ⟨p, .inl p.2⟩

/-- The second pair of pants in the sphere with four holes. -/
private def secondPants (p : holedAnnulus 1) : fourHoled :=
  ⟨4 / p, .inr (by rw [div_div_cancel₀ (by norm_num)]; exact p.2)⟩

private theorem isGluedAlong_fourHoled :
    IsGluedAlong firstPants secondPants (boundaryCircle 1 0 ∘ Inv.inv) (boundaryCircle 1 0) where
  left := Continuous.isClosedEmbedding (by unfold firstPants; fun_prop)
    fun p q h => Subtype.ext (congrArg (fun z : fourHoled => (z : ℂ)) h)
  right := by
    refine Continuous.isClosedEmbedding (Continuous.subtype_mk
      (continuous_const.div continuous_subtype_val fun p => ne_zero_of_mem p.2) _) fun p q h => ?_
    have h' := congrArg (fun z : fourHoled => 4 / (z : ℂ)) h
    exact Subtype.ext (by simpa [secondPants, div_div_cancel₀] using h')
  cover := eq_univ_of_forall fun z => z.2.imp (fun h => ⟨⟨z, h⟩, rfl⟩) fun h =>
    ⟨⟨4 / z, h⟩, Subtype.ext (div_div_cancel₀ (by norm_num))⟩
  eq_iff p q := by
    constructor
    · intro h
      have h1 : (p : ℂ) = 4 / q := congrArg (fun z : fourHoled => (z : ℂ)) h
      have h2 := (mem_pants.1 p.2).2.1
      have h3 := mem_pants.1 q.2
      rw [h1, norm_div, Complex.norm_ofNat, div_le_iff₀ (by linarith)] at h2
      have h4 : ‖(q / 2 : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_ofNat]
        linarith
      obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = q / 2 := ⟨⟨_, mem_sphere_zero_iff_norm.2 h4⟩, rfl⟩
      refine ⟨u, Subtype.ext ?_, Subtype.ext ?_⟩
      · change (p : ℂ) = boundaryCircle 1 0 u⁻¹
        rw [h1, boundaryCircle_zero, Circle.coe_inv, hu]
        field_simp
        norm_num
      · rw [boundaryCircle_zero, hu]
        ring
    · rintro ⟨u, rfl, rfl⟩
      refine Subtype.ext ?_
      change (boundaryCircle 1 0 u⁻¹ : ℂ) = 4 / boundaryCircle 1 0 u
      rw [boundaryCircle_zero, boundaryCircle_zero, Circle.coe_inv]
      field_simp
      norm_num

/-- **The sphere with four holes times the circle.**  It is glued from two pairs of pants times the
circle along matching fibres, and it has a homeomorphism that exchanges the torus `2` of the first
and the torus `1` of the second and keeps the other two boundary tori. -/
private theorem exists_fourHoled : ∃ (E : Type) (_ : TopologicalSpace E)
    (k k' : holedAnnulus 1 × Circle → E) (h : E ≃ₜ E),
    IsGluedAlong k k' (pantsTorus 0 ∘ fibreGluing.homeo) (pantsTorus 0) ∧ ∀ x,
      h (k (pantsTorus 1 x)) = k (pantsTorus 1 x) ∧ h (k (pantsTorus 2 x)) = k' (pantsTorus 1 x) ∧
        h (k' (pantsTorus 1 x)) = k (pantsTorus 2 x) ∧
          h (k' (pantsTorus 2 x)) = k' (pantsTorus 2 x) := by
  obtain ⟨σ, hσ⟩ := exists_pants_perm (.swap 1 2)
  refine ⟨fourHoled × Circle, inferInstance, Prod.map firstPants id, Prod.map (secondPants ∘ σ) id,
    halfTurn.prodCongr (.refl _), ?_, fun x => ?_⟩
  · have h : pantsTorus 0 ∘ fibreGluing.homeo = Prod.map (boundaryCircle 1 0 ∘ Inv.inv) id := by
      funext x
      change pantsTorus 0 (Torus.monomialMap fibreGluing.1 x) = pantsTorus 0 (x.1⁻¹, x.2)
      simp [fibreGluing, Torus.monomialMap_apply]
    rw [h]
    exact (isGluedAlong_fourHoled.comp_homeomorph (.refl _) σ (.refl _) (fun _ => rfl) (hσ 0)).prod
  have h1 : amount (boundaryCircle 1 1 x.1) = 0 := amount_of_norm_le (by
    simp [boundaryCircle_one, Circle.norm_coe, -Circle.coe_inv])
  have h2 : amount (boundaryCircle 1 2 x.1) = 1 := amount_of_norm_sub_le (by
    simp [boundaryCircle_two, Circle.norm_coe, -Circle.coe_inv])
  have h (p : holedAnnulus 1) : amount (4 / p) = amount p := amount_div (ne_zero_of_mem p.2)
  have e1 : σ (boundaryCircle 1 1 x.1) = boundaryCircle 1 2 x.1 := hσ 1 x.1
  have e2 : σ (boundaryCircle 1 2 x.1) = boundaryCircle 1 1 x.1 := hσ 2 x.1
  refine ⟨Prod.ext (Subtype.ext (turn_of_zero h1)) rfl, Prod.ext (Subtype.ext ?_) rfl,
    Prod.ext (Subtype.ext ?_) rfl, Prod.ext (Subtype.ext ?_) rfl⟩
  · refine (turn_of_one h2).trans ?_
    rw [← e1]
    rfl
  · change turn 1 (4 / σ (boundaryCircle 1 1 x.1)) = boundaryCircle 1 2 x.1
    rw [e1, turn_of_one (by rw [h, h2]), div_div_cancel₀ (by norm_num)]
  · change turn 1 (4 / σ (boundaryCircle 1 2 x.1)) = 4 / σ (boundaryCircle 1 2 x.1)
    rw [e2, turn_of_zero (by rw [h, h1])]

/-! ### The exchange -/

private theorem pantsTorus_ne_nodeSeam {A B : Gluing} (x : Circle × Circle)
    (y : Circle × Circle ⊕ Circle × Circle) : pantsTorus 0 x ≠ nodeSeam A B y := by
  intro h
  obtain y | y := y
  · exact pantsCircle_ne (i := 0) (j := 1) (by decide) _ _ (congrArg Prod.fst h)
  · exact pantsCircle_ne (i := 0) (j := 2) (by decide) _ _ (congrArg Prod.fst h)

/-- Two pairs of pants times the circle with matching fibres and four trees make a space of the
closed tree with two nodes. -/
private theorem realises_of_isGluedAlong {E : Type v} {X : Type u} [TopologicalSpace E]
    [TopologicalSpace X] {k k' : holedAnnulus 1 × Circle → E}
    (hE : IsGluedAlong k k' (pantsTorus 0 ∘ fibreGluing.homeo) (pantsTorus 0)) {A B C D : Gluing}
    {q r s t : Code} {S T R Q : Type v} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace R] [TopologicalSpace Q] {fs : Circle × Circle → S} {ft : Circle × Circle → T}
    {fr : Circle × Circle → R} {fq : Circle × Circle → Q} (hs : s.Realises S fs)
    (ht : t.Realises T ft) (hr : r.Realises R fr) (hq : q.Realises Q fq) {i : E → X}
    {j : (S ⊕ T) ⊕ (R ⊕ Q) → X}
    (h : IsGluedAlong i j (Sum.elim (k ∘ nodeSeam A B) (k' ∘ nodeSeam C D))
      (Sum.map (Sum.map fs ft) (Sum.map fr fq))) :
    (⟨.node A s B t, fibreGluing, .node C r D q⟩ : ClosedCode).Realises X := by
  have h₁ := isGluedAlong_gluedSpace (isClosedEmbedding_nodeSeam A B)
    (isClosedEmbedding_sumMap hs.compact.2.2 ht.compact.2.2)
  have h₂ := isGluedAlong_gluedSpace (isClosedEmbedding_nodeSeam C D)
    (isClosedEmbedding_sumMap hr.compact.2.2 hq.compact.2.2)
  obtain ⟨e₁, e₂, he⟩ := hE.exists_regroup h₁ h₂ h (fun _ => pantsTorus_ne_nodeSeam _)
    fun _ => pantsTorus_ne_nodeSeam _
  exact he.realises_closedCode (h₁.realises_node hs ht) (h₂.realises_node hr hq)

/-- **The subtrees at two nodes with common fibre may be exchanged**: the two pairs of pants make a
sphere with four holes, which can be cut in another way. -/
theorem ClosedCode.Realises.exchange {A B C D : Gluing} {q r s t : Code} {Y : Type u}
    [TopologicalSpace Y]
    (h : (⟨.node A s B t, fibreGluing, .node C r D q⟩ : ClosedCode).Realises Y) :
    (⟨.node A s C r, fibreGluing, .node B t D q⟩ : ClosedCode).Realises Y := by
  obtain ⟨E, _, k, k', e, hE, he⟩ := exists_fourHoled
  obtain ⟨S, _, fs, hs⟩ := s.exists_realises
  obtain ⟨T, _, ft, ht⟩ := t.exists_realises
  obtain ⟨R, _, fr, hr⟩ := r.exists_realises
  obtain ⟨Q, _, fq, hq⟩ := q.exists_realises
  have hN : IsClosedEmbedding (Sum.elim (k ∘ nodeSeam A B) (k' ∘ nodeSeam C D)) := by
    have h₁ := hE.left.comp (isClosedEmbedding_nodeSeam A B)
    have h₂ := hE.right.comp (isClosedEmbedding_nodeSeam C D)
    refine h₁.sumElim h₂ (h₁.injective.sumElim h₂.injective fun y y' hy => ?_)
    obtain ⟨x, hx, -⟩ := (hE.eq_iff _ _).1 hy
    exact pantsTorus_ne_nodeSeam _ _ hx.symm
  have hX := isGluedAlong_gluedSpace hN (isClosedEmbedding_sumMap
    (isClosedEmbedding_sumMap hs.compact.2.2 ht.compact.2.2)
    (isClosedEmbedding_sumMap hr.compact.2.2 hq.compact.2.2))
  obtain ⟨d⟩ := (realises_of_isGluedAlong hE hs ht hr hq hX).nonempty_homeomorph h
  refine (realises_of_isGluedAlong hE hs hr ht hq (hX.comp_homeomorph e
    (.sumSumSumComm S R T Q) (.sumSumSumComm _ _ _ _) ?_ ?_)).congr d
  · rintro ((y | y) | (y | y))
    exacts [(he _).1, (he _).2.1, (he _).2.2.1, (he _).2.2.2]
  · rintro ((y | y) | (y | y)) <;> rfl

end FurtherProofs.GraphManifold
