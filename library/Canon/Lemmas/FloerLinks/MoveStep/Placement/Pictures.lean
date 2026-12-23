/-
Systems of arcs as pictures of tangles.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightChains

/-!
# Pictures of the arcs of a tangle

A system of arcs pictures the numbered arcs of a tangle when its multiple points are those of the
crossings in the disc, with their signs and in the order of the segments.

## Main definitions and results

* `FloerLinks.MovePlacement.IsArcPicture`: such systems.
* `FloerLinks.MovePlacement.exists_isArcPicture`: chains give pictures.
* `FloerLinks.MovePlacement.IsArcPicture.dilate`: pictures may be scaled into another disc.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The over segment of a crossing for `true`, the under segment for `false`. -/
def branch (D : DrawnDiagram) (x : Fin D.numCrossings) : Bool → Fin D.numEdges
  | true => D.overEdge x
  | false => D.underEdge x

/-- The first parameter of a pair for `true`, the second for `false`. -/
def branchTime {a : ℕ} (p : (Fin a × ℝ) × Fin a × ℝ) : Bool → Fin a × ℝ
  | true => p.1
  | false => p.2

theorem branch_injective (D : DrawnDiagram) {x y : Fin D.numCrossings} {b b' : Bool}
    (h : branch D x b = branch D y b') : x = y ∧ b = b' := by
  cases b <;> cases b'
  · exact ⟨Sum.inr_injective (D.crossing_injective (a₁ := .inr x) (a₂ := .inr y) h), rfl⟩
  · exact absurd (D.crossing_injective (a₁ := .inr x) (a₂ := .inl y) h) Sum.inr_ne_inl
  · exact absurd (D.crossing_injective (a₁ := .inl x) (a₂ := .inr y) h) Sum.inl_ne_inr
  · exact ⟨Sum.inl_injective (D.crossing_injective (a₁ := .inl x) (a₂ := .inl y) h), rfl⟩

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {a : ℕ} {L : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges}

/-- The arcs `γ` picture the numbered arcs: their multiple points are `p x` for the crossings
`x ≥ m`, the over branch first, with the signs of these crossings, on the right arcs and in the
order of their segments. -/
structure IsArcPicture (h : IsArcIndex D U L g) (m : ℕ) (c : ℝ × ℝ) (r : ℝ)
    (γ : Fin a → ℝ → ℝ × ℝ) (p : Fin D.numCrossings → (Fin a × ℝ) × Fin a × ℝ) : Prop where
  arcs : IsArcs c r γ (p '' {x | m ≤ (x : ℕ)})
  turn : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → (IsLeftTurn γ (p x) ↔ D.IsPositive x)
  arc : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → ∀ b,
    ∃ k < L (branchTime (p x) b).1, g (branchTime (p x) b).1 k = branch D x b
  order : ∀ x y : Fin D.numCrossings, m ≤ (x : ℕ) → m ≤ (y : ℕ) → ∀ b b' i k k',
    k < L i → k' < L i → g i k = branch D x b → g i k' = branch D y b' →
    ((branchTime (p x) b).2 < (branchTime (p y) b').2 ↔ k < k')

theorem EdgeChain.time_lt_time (C : EdgeChain D) {k k' : ℕ} (hk' : k' < C.length) (h : k < k')
    {s s' : ℝ} (hs : s < C.hi k) (hs' : C.lo k' ≤ s') : C.time k s < C.time k' s' := by
  have hk : k < C.length := h.trans hk'
  obtain ⟨-, hlt, -⟩ := C.lo_lt_hi hk
  obtain ⟨-, hlt', -⟩ := C.lo_lt_hi hk'
  refine div_lt_div_of_pos_right ?_ (Nat.cast_pos.2 C.length_pos)
  have h₁ : (s - C.lo k) / (C.hi k - C.lo k) < 1 :=
    (div_lt_one (sub_pos.2 hlt)).2 (by linarith)
  have h₂ : 0 ≤ (s' - C.lo k') / (C.hi k' - C.lo k') :=
    div_nonneg (sub_nonneg.2 hs') (sub_pos.2 hlt').le
  have h₃ : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
  linarith

open IsChainSystem in
/-- **Chains give pictures.**  If the chains run through the arcs from their `o`-th segment on,
whole segments of them, and only crossings in the disc are met, they picture the arcs. -/
theorem exists_isArcPicture (h : IsArcIndex D U L g) (ha : 0 < a) {m : ℕ} (hD : FitsDisc D U m)
    {c : ℝ × ℝ} {r : ℝ} {C : Fin a → EdgeChain D} (hC : IsChainSystem D c r C) (o : ℕ)
    (hlen : ∀ i k, k < L i → k + o < (C i).length ∧ (C i).edge (k + o) = g i k ∧
      (C i).lo (k + o) = 0 ∧ (C i).hi (k + o) = 1)
    (honly : ∀ x : Fin D.numCrossings, ∀ i k s j l t, Runs C i k s → Runs C j l t →
      (C i).edge k = D.overEdge x → (C j).edge l = D.underEdge x →
      edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t → m ≤ (x : ℕ)) :
    ∃ p, IsArcPicture h m c r (fun i => (C i).path) p ∧
      p '' {x | m ≤ (x : ℕ)} = crossingTimes C := by
  classical
  have hex : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) →
      ∃ i k s j l t, k < L i ∧ l < L j ∧ s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 ∧
        g i k = D.overEdge x ∧ g j l = D.underEdge x ∧
        edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t := by
    intro x hx
    obtain ⟨ho, hu⟩ := hD.2.2.2 x hx
    obtain ⟨i, k, hk, hik⟩ := h.cover _ ho
    obtain ⟨j, l, hl, hjl⟩ := h.cover _ hu
    obtain ⟨-, z, hz, hz'⟩ := D.crosses x
    rw [openSegment_eq_image_lineMap] at hz hz'
    obtain ⟨s, hs, rfl⟩ := hz
    obtain ⟨t, ht, e⟩ := hz'
    exact ⟨i, k, s, j, l, t, hk, hl, hs, ht, hik, hjl, e.symm⟩
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  choose! I K S J L' T hk hl hs ht hik hjl he using hex
  have hrunO : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → Runs C (I x) (K x + o) (S x) ∧
      Runs C (J x) (L' x + o) (T x) ∧ (C (I x)).edge (K x + o) = D.overEdge x ∧
      (C (J x)).edge (L' x + o) = D.underEdge x := by
    intro x hx
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hlen _ _ (hk x hx)
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hlen _ _ (hl x hx)
    refine ⟨⟨a₁, ?_⟩, ⟨b₁, ?_⟩, a₂.trans (hik x hx), b₂.trans (hjl x hx)⟩
    · rw [a₃, a₄]; exact Ioo_subset_Icc_self (hs x hx)
    · rw [b₃, b₄]; exact Ioo_subset_Icc_self (ht x hx)
  set p : Fin D.numCrossings → (Fin a × ℝ) × Fin a × ℝ := fun x =>
    if m ≤ (x : ℕ) then
      ((I x, (C (I x)).time (K x + o) (S x)), J x, (C (J x)).time (L' x + o) (T x))
    else ((⟨0, ha⟩, 0), ⟨0, ha⟩, 0) with hp
  have hpval : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → p x =
      ((I x, (C (I x)).time (K x + o) (S x)), J x, (C (J x)).time (L' x + o) (T x)) :=
    fun x hx => if_pos hx
  have himage : p '' {x | m ≤ (x : ℕ)} = crossingTimes C := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hrunO x hx
      exact ⟨x, _, _, _, _, _, _, h₁, h₂, h₃, h₄, he x hx, hpval x hx⟩
    · rintro ⟨x, i, k, s, j, l, t, hr, hr', hx, hx', e, rfl⟩
      have hmx := honly x i k s j l t hr hr' hx hx' e
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hrunO x hmx
      obtain ⟨rfl, rfl⟩ := param_eq_of_det (D.crosses x).1 e (he x hmx)
      obtain rfl := hC.edge_inj i (I x) k hr.1 _ h₁.1 (hx.trans h₃.symm)
      obtain rfl := (C _).edge_inj k hr.1 _ h₁.1 (hx.trans h₃.symm)
      obtain rfl := hC.edge_inj j (J x) l hr'.1 _ h₂.1 (hx'.trans h₄.symm)
      obtain rfl := (C _).edge_inj l hr'.1 _ h₂.1 (hx'.trans h₄.symm)
      exact ⟨x, hmx, hpval x hmx⟩
  refine ⟨p, ⟨himage ▸ hC.isArcs, fun x hx => ?_, fun x hx b => ?_,
    fun x y hx hy b b' i k k' hik' hjk' e e' => ?_⟩, himage⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hrunO x hx
    rw [hpval x hx]
    exact hC.isLeftTurn_iff h₁ h₂ h₃ h₄ (he x hx)
  · cases b <;> rw [hpval x hx]
    exacts [⟨L' x, hl x hx, hjl x hx⟩, ⟨K x, hk x hx, hik x hx⟩]
  · have key : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → ∀ b i k, k < L i →
        g i k = branch D x b → ∃ s ∈ Ioo (0 : ℝ) 1,
          branchTime (p x) b = (i, (C i).time (k + o) s) := by
      intro x hx b i k hki ek
      rw [hpval x hx]
      cases b
      · obtain ⟨rfl, rfl⟩ := h.inj i (J x) k hki _ (hl x hx) (ek.trans (hjl x hx).symm)
        exact ⟨_, ht x hx, rfl⟩
      · obtain ⟨rfl, rfl⟩ := h.inj i (I x) k hki _ (hk x hx) (ek.trans (hik x hx).symm)
        exact ⟨_, hs x hx, rfl⟩
    obtain ⟨s, hs₁, es⟩ := key x hx b i k hik' e
    obtain ⟨s', hs', es'⟩ := key y hy b' i k' hjk' e'
    obtain ⟨hlen₁, -, hlo, hhi⟩ := hlen i k hik'
    obtain ⟨hlen₂, -, hlo', hhi'⟩ := hlen i k' hjk'
    rcases lt_trichotomy k k' with hlt | rfl | hlt
    · refine iff_of_true ?_ hlt
      rw [es, es']
      exact (C i).time_lt_time hlen₂ (by omega) (hhi ▸ hs₁.2) (hlo' ▸ hs'.1.le)
    · obtain ⟨rfl, rfl⟩ := branch_injective D (e.symm.trans e')
      simp
    · refine iff_of_false ?_ hlt.asymm
      rw [es, es']
      exact ((C i).time_lt_time hlen₁ (by omega) (hhi' ▸ hs'.2) (hlo ▸ hs₁.1.le)).asymm

/-- The dilation that takes the disc of radius `r` about `c` to that of radius `r'` about `c'`. -/
def dilate (c c' : ℝ × ℝ) (r r' : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := c' + (r' / r) • (x - c)

theorem planeVector_dilate (c c' : ℝ × ℝ) (r r' : ℝ) (x : ℝ × ℝ) :
    planeVector c' (dilate c c' r r' x) = ((r' / r : ℝ) : ℂ) * planeVector c x := by
  apply Complex.ext <;> simp [planeVector, dilate]

theorem norm_planeVector_dilate {c c' : ℝ × ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (x : ℝ × ℝ) :
    ‖planeVector c' (dilate c c' r r' x)‖ = r' / r * ‖planeVector c x‖ := by
  rw [planeVector_dilate, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hr' hr)]

theorem dilate_injective {c c' : ℝ × ℝ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    Function.Injective (dilate c c' r r') := fun x y e => by
  simpa using smul_right_injective _ (div_pos hr' hr).ne' (add_left_cancel e)

/-- A scaled picture is a picture. -/
theorem IsArcPicture.dilate {h : IsArcIndex D U L g} {m : ℕ} {c c' : ℝ × ℝ} {r r' : ℝ}
    {γ : Fin a → ℝ → ℝ × ℝ} {p : Fin D.numCrossings → (Fin a × ℝ) × Fin a × ℝ}
    (hp : IsArcPicture h m c r γ p) (hr' : 0 < r') :
    IsArcPicture h m c' r' (fun i u => dilate c c' r r' (γ i u)) p := by
  obtain ⟨⟨hr, hcont, hends, hlt, hmeet, hmem, hcross⟩, hturn, harc, hord⟩ := hp
  have hq := div_pos hr' hr
  have hst : ∀ q v w, IsStraightAt γ q v w →
      IsStraightAt (fun i u => MovePlacement.dilate c c' r r' (γ i u)) q
        ((r' / r) • v) ((r' / r) • w) := by
    rintro q v w ⟨δ, hδ, hu⟩
    refine ⟨δ, hδ, fun u hu' => ⟨?_, ?_⟩⟩
    · simp only [MovePlacement.dilate, (hu u hu').1]; module
    · simp only [MovePlacement.dilate, (hu u hu').2]; module
  have hdet : ∀ v w : ℝ × ℝ, det2 ((r' / r) • v) ((r' / r) • w) = (r' / r) ^ 2 * det2 v w :=
    fun v w => by simp [det2]; ring
  refine ⟨⟨hr', fun i => ?_, fun i => ?_, fun i u hu => ?_,
      fun i j s hs t ht e => hmeet i j s hs t ht (dilate_injective hr hr' e),
      fun q hq => ?_, fun q hqm => ?_⟩, fun x hx => ?_, harc, hord⟩
  · have := hcont i
    unfold MovePlacement.dilate
    fun_prop
  · rw [norm_planeVector_dilate hr hr', norm_planeVector_dilate hr hr', (hends i).1, (hends i).2]
    constructor <;> field_simp
  · rw [norm_planeVector_dilate hr hr']
    calc r' / r * ‖planeVector c (γ i u)‖ < r' / r * r := by
          exact mul_lt_mul_of_pos_left (hlt i u hu) hq
      _ = r' := by field_simp
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hmem q hq
    exact ⟨h₁, h₂, h₃, by simp only [h₄]⟩
  · obtain ⟨v, w, hvw, hne⟩ := hcross q hqm
    exact ⟨_, _, hst q v w hvw, by rw [hdet]; exact mul_ne_zero (pow_ne_zero _ hq.ne') hne⟩
  · obtain ⟨v, w, hvw, hne⟩ := hcross _ ⟨x, hx, rfl⟩
    rw [← hturn x hx]
    constructor
    · rintro ⟨v', w', ⟨δ, hδ, hu⟩, hpos⟩
      refine ⟨(r / r') • v', (r / r') • w', ⟨δ, hδ, fun u hu' => ?_⟩, ?_⟩
      · obtain ⟨e₁, e₂⟩ := hu u hu'
        simp only at e₁ e₂
        have hinv : r' / r * (r / r') = 1 := by field_simp
        constructor <;> apply dilate_injective (c := c) (c' := c') hr hr'
        · rw [e₁]; simp only [MovePlacement.dilate]
          match_scalars <;> field_simp
        · rw [e₂]; simp only [MovePlacement.dilate]
          match_scalars <;> field_simp
      · have : det2 ((r / r') • v') ((r / r') • w') = (r / r') ^ 2 * det2 v' w' := by
          simp [det2]; ring
        rw [this]; positivity
    · rintro ⟨v', w', hvw', hpos⟩
      exact ⟨_, _, hst _ v' w' hvw', by rw [hdet]; positivity⟩

end FloerLinks.MovePlacement

end
