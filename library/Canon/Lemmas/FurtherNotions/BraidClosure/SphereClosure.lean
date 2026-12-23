import Canon.Export.FiniteType.FramedBraidClosure
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Braid.ClosureFraming
import Canon.Lemmas.Export.FiniteType.CrossingLinking
import Canon.Lemmas.FurtherNotions.BraidClosure.LabelledClosure

/-!
# Closures of braids in the 3-sphere, component by component

A closure in the 3-sphere is determined by the braid and the component through each position, up to
isotopy component by component. Conjugate braids have the same closures, the positions moved by the
permutation of the conjugating braid, and so have a braid and its stabilisations. The figure-eight
knot and the torus knots are closures.

* `FurtherNotions.BraidClosure.isotopicB_of_isBraidClosureThrough`: uniqueness.
* `FurtherNotions.BraidClosure.isBraidClosureThrough_conj_iff`: conjugate braids.
* `FurtherNotions.BraidClosure.isBraidClosureThrough_stabilise_iff`: stabilisations.
* `FurtherNotions.BraidClosure.isBraidClosureThrough_figureEight_iff`,
  `FurtherNotions.BraidClosure.isBraidClosureThrough_torusKnot_iff`: two examples.
-/

open Braid Export
open scoped Manifold
open Metric (sphere)

namespace FurtherNotions.BraidClosure

variable {n m : ℕ} {β : BraidGroup n} {g : Fin n → Fin m}
  {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The cycles of a word are those of its braid. -/
theorem sameCycle_strandPerm_iff {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = β) (a b : Fin n) :
    (strandPerm w).SameCycle a b ↔ (BraidGroup.toPerm n β).SameCycle a b := by
  rw [strandPerm_eq_toPerm_inv, hw, Equiv.Perm.sameCycle_inv]

/-- A closure in the 3-sphere is the image of a labelled closure of every word of the braid, with
any slots on the components. -/
theorem exists_isLabelledClosure (h : IsBraidClosureThrough β g L)
    {w : List (Fin (n - 1) × Bool)} (hw : BraidGroup.mk n (FreeGroup.mk w) = β)
    {f : Fin m → Fin n} (hf : ∀ c, g (f c) = c) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      IsLabelledClosure w f K ∧ L.IsotopicB K.toSphere := by
  obtain ⟨w₀, f₀, K, hw₀, hK, hi, hg⟩ := h
  refine ⟨K, isLabelledClosure_of_mk_eq (hw₀.trans hw.symm)
    (isLabelledClosure_of_sameCycle ⟨K, hK, .refl K⟩ fun c => ?_), hi⟩
  rw [sameCycle_strandPerm_iff hw₀]
  simpa only [hf] using hg (f c)

/-- A labelled closure gives a closure in the 3-sphere. -/
theorem isBraidClosureThrough_of_isLabelledClosure {w : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = β) {f : Fin m → Fin n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hK : IsLabelledClosure w f K)
    (hi : L.IsotopicB K.toSphere)
    (hg : ∀ p, (BraidGroup.toPerm n β).SameCycle (f (g p)) p) : IsBraidClosureThrough β g L := by
  obtain ⟨K', hK', hi'⟩ := hK
  exact ⟨w, f, K', hw, hK', hi.trans (Knot.Link.IsotopicB.toSphere hi'.symm), hg⟩

/-- Two positions lie on one component exactly when they lie in one cycle. -/
theorem apply_eq_iff (h : IsBraidClosureThrough β g L) (p q : Fin n) :
    g p = g q ↔ (BraidGroup.toPerm n β).SameCycle p q := by
  obtain ⟨w, f, K, hw, hK, -, hg⟩ := h
  refine ⟨fun e => (hg p).symm.trans (e ▸ hg q), fun hpq => ?_⟩
  exact (hK.1 q).unique ((sameCycle_strandPerm_iff hw _ _).2 ((hg p).trans hpq))
    ((sameCycle_strandPerm_iff hw _ _).2 (hg q))

/-- Every component passes through a position. -/
theorem exists_rightInverse (h : IsBraidClosureThrough β g L) :
    ∃ f : Fin m → Fin n, ∀ c, g (f c) = c := by
  obtain ⟨w, f, K, hw, hK, -, hg⟩ := h
  exact ⟨f, fun c => (hK.1 (f c)).unique ((sameCycle_strandPerm_iff hw _ _).2 (hg (f c)))
    (Equiv.Perm.SameCycle.refl _ _)⟩

/-- **The closure of a braid is unique**: two closures with the same components through the
positions are isotopic, component by component. -/
theorem isotopicB_of_isBraidClosureThrough (h : IsBraidClosureThrough β g L)
    (h' : IsBraidClosureThrough β g L') : L.IsotopicB L' := by
  obtain ⟨f, hf⟩ := exists_rightInverse h
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨K, hK, hi⟩ := exists_isLabelledClosure h rfl hf
  obtain ⟨K', hK', hi'⟩ := exists_isLabelledClosure h' rfl hf
  exact hi.trans ((Knot.Link.IsotopicB.toSphere
    (isotopicB_of_isLabelledClosure hK hK')).trans hi'.symm)

/-- The cycles of a conjugate braid. -/
theorem sameCycle_conj_iff (α : BraidGroup n) (a b : Fin n) :
    (BraidGroup.toPerm n (α⁻¹ * β * α)).SameCycle a b ↔
      (BraidGroup.toPerm n β).SameCycle (BraidGroup.toPerm n α a) (BraidGroup.toPerm n α b) := by
  have h := Equiv.Perm.sameCycle_conj (f := BraidGroup.toPerm n β)
    (g := (BraidGroup.toPerm n α)⁻¹) (x := a) (y := b)
  rw [inv_inv] at h
  rw [map_mul, map_mul, map_inv, h]

/-- Conjugation moves the positions of a closure by the permutation of the conjugating braid. -/
theorem isBraidClosureThrough_conj (h : IsBraidClosureThrough β g L) (α : BraidGroup n) :
    IsBraidClosureThrough (α⁻¹ * β * α) (g ∘ BraidGroup.toPerm n α) L := by
  obtain ⟨w, f, K, hw, hK, hi, hg⟩ := h
  obtain ⟨x, hx⟩ := BraidGroup.mk_surjective n (α⁻¹ * β * α)
  obtain ⟨w₀, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  have hf : ∀ k : Fin n, ∃! c : Fin m,
      (strandPerm w₀).SameCycle ((BraidGroup.toPerm n α)⁻¹ (f c)) k := by
    intro k
    simp only [sameCycle_strandPerm_iff hx, sameCycle_conj_iff, Equiv.Perm.coe_inv,
      Equiv.apply_symm_apply]
    simpa only [sameCycle_strandPerm_iff hw] using hK.1 (BraidGroup.toPerm n α k)
  have hK₀ := ClosedBraid.isClosedBraidFrom_closedBraid w₀ _ hf
  refine ⟨w₀, _, _, hx, hK₀, hi.trans (Knot.Link.IsotopicB.toSphere
    (isotopicB_of_conj hK (by rw [hx, hw]) hK₀)), fun p => ?_⟩
  rw [sameCycle_conj_iff, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  exact hg _

/-- **Conjugate braids have the same closures**, the positions moved by the permutation of the
conjugating braid. -/
theorem isBraidClosureThrough_conj_iff (α : BraidGroup n) :
    IsBraidClosureThrough (α⁻¹ * β * α) (g ∘ BraidGroup.toPerm n α) L ↔
      IsBraidClosureThrough β g L := by
  refine ⟨fun h => ?_, fun h => isBraidClosureThrough_conj h α⟩
  have h' := isBraidClosureThrough_conj h α⁻¹
  have e : α⁻¹⁻¹ * (α⁻¹ * β * α) * α⁻¹ = β := by group
  have e' : (g ∘ BraidGroup.toPerm n α) ∘ BraidGroup.toPerm n α⁻¹ = g := by
    funext p
    simp
  rwa [e, e'] at h'

/-- Closures are invariant under isotopy. -/
theorem isBraidClosureThrough_of_isotopicB (h : IsBraidClosureThrough β g L)
    (hi : L'.IsotopicB L) : IsBraidClosureThrough β g L' := by
  obtain ⟨w, f, K, hw, hK, hi', hg⟩ := h
  exact ⟨w, f, K, hw, hK, hi.trans hi', hg⟩

/-- **The component maps of the closures of a braid** are the maps onto the numbers of the
components that tell the cycles of the permutation apart. -/
theorem exists_isBraidClosureThrough_iff :
    (∃ L, IsBraidClosureThrough β g L) ↔ Function.Surjective g ∧
      ∀ p q, g p = g q ↔ (BraidGroup.toPerm n β).SameCycle p q := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨f, hf⟩ := exists_rightInverse h
    exact ⟨fun c => ⟨f c, hf c⟩, apply_eq_iff h⟩
  · rintro ⟨hs, hg⟩
    obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
    choose f hf using hs
    have hf' : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (f c) k := fun k => by
      simp only [sameCycle_strandPerm_iff rfl, ← hg, hf]
      exact existsUnique_eq
    exact ⟨_, w, f, _, rfl, ClosedBraid.isClosedBraidFrom_closedBraid w f hf',
      Knot.Link.IsotopicB.refl _, fun p => (hg _ _).1 (hf _)⟩

/-- The stabilisations of a labelled braid. -/
theorem isLabelledStabilisation_snoc {ι : Type*} (β : BraidGroup n) (g : Fin n → ι) {i : Fin n}
    (hi : i.val + 1 = n) (b : Bool) :
    IsLabelledStabilisation (⟨n, β, g⟩ : (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n + 1, BraidGroup.inclSucc n β *
        (if b then BraidGroup.σ (n := n + 1) i else (BraidGroup.σ (n := n + 1) i)⁻¹),
        Fin.snoc (α := fun _ => ι) g (g i)⟩ := by
  cases b
  exacts [⟨i, hi, .inr rfl⟩, ⟨i, hi, .inl rfl⟩]

/-- **A stabilisation of a braid has the closures of the braid**, the new position on the component
of the last old one. -/
theorem isBraidClosureThrough_stabilise (h : IsBraidClosureThrough β g L) {i : Fin n}
    (hi : i.val + 1 = n) (b : Bool) :
    IsBraidClosureThrough (BraidGroup.inclSucc n β *
        (if b then BraidGroup.σ (n := n + 1) i else (BraidGroup.σ (n := n + 1) i)⁻¹))
      (Fin.snoc (α := fun _ => Fin m) g (g i)) L := by
  have hconst := (isLabelledStabilisation_snoc β g hi b).forall_toPerm_iff.1 fun k =>
    (apply_eq_iff h _ _).2 ⟨-1, by simp⟩
  dsimp only at hconst
  obtain ⟨f, hf⟩ := exists_rightInverse h
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  obtain ⟨K, ⟨K₀, hK₀, hi₀⟩, hK⟩ := exists_isLabelledClosure h rfl hf
  obtain ⟨K', hK', hi'⟩ := hK₀.exists_isotopic_stabilised i hi b
  have hw := BraidGroup.mk_map_liftLetter_append w i b
  refine ⟨_, _, K', hw, hK', hK.trans (Knot.Link.IsotopicB.toSphere (hi₀.symm.trans hi')),
    fun p => ?_⟩
  obtain ⟨c, hc, -⟩ := hK'.1 p
  rw [sameCycle_strandPerm_iff hw] at hc
  have h1 := labelling_eq_of_sameCycle hconst hc
  rw [Fin.snoc_castSucc, hf] at h1
  rwa [← h1]

/-- A link closes a stabilisation of a braid only if it closes the braid. -/
theorem isBraidClosureThrough_stabilise_iff {i : Fin n} (hi : i.val + 1 = n) (b : Bool) :
    IsBraidClosureThrough (BraidGroup.inclSucc n β *
        (if b then BraidGroup.σ (n := n + 1) i else (BraidGroup.σ (n := n + 1) i)⁻¹))
      (Fin.snoc (α := fun _ => Fin m) g (g i)) L ↔ IsBraidClosureThrough β g L := by
  refine ⟨fun h => ?_, fun h => isBraidClosureThrough_stabilise h hi b⟩
  have hg := (isLabelledStabilisation_snoc β g hi b).forall_toPerm_iff.2 fun k =>
    (apply_eq_iff h _ _).2 ⟨-1, by simp⟩
  have hβ := (isLabelledStabilisation_snoc β
    (Quotient.mk (Equiv.Perm.SameCycle.setoid (BraidGroup.toPerm n β))) hi b).forall_toPerm_iff.1
      fun k => Quotient.sound (s := Equiv.Perm.SameCycle.setoid _) ⟨-1, by simp⟩
  dsimp only at hg hβ
  obtain ⟨L₀, h₀⟩ : ∃ L, IsBraidClosureThrough β g L := by
    refine exists_isBraidClosureThrough_iff.2 ⟨fun c => ?_, fun p q =>
      ⟨fun hpq => ?_, labelling_eq_of_sameCycle hg⟩⟩
    · obtain ⟨f, hf⟩ := exists_rightInverse h
      obtain ⟨p, hc⟩ : ∃ p, Fin.snoc (α := fun _ => Fin m) g (g i) p = c := ⟨f c, hf c⟩
      induction p using Fin.lastCases with
      | last => exact ⟨i, by rwa [Fin.snoc_last] at hc⟩
      | cast k => exact ⟨k, by rwa [Fin.snoc_castSucc] at hc⟩
    · have h1 := labelling_eq_of_sameCycle hβ ((apply_eq_iff h p.castSucc q.castSucc).1 (by
        rwa [Fin.snoc_castSucc, Fin.snoc_castSucc]))
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
      exact Quotient.exact h1
  exact isBraidClosureThrough_of_isotopicB h₀
    (isotopicB_of_isBraidClosureThrough h (isBraidClosureThrough_stabilise h₀ hi b))

/-- A labelled stabilisation keeps the closures. -/
theorem isBraidClosureThrough_iff_of_isLabelledStabilisation
    {x y : (n : ℕ) × BraidGroup n × (Fin n → Fin m)} (h : IsLabelledStabilisation x y) :
    IsBraidClosureThrough y.2.1 y.2.2 L ↔ IsBraidClosureThrough x.2.1 x.2.2 L := by
  obtain ⟨n, β, g⟩ := x
  obtain ⟨i, hi, rfl | rfl⟩ := h
  exacts [isBraidClosureThrough_stabilise_iff hi true, isBraidClosureThrough_stabilise_iff hi false]

/-- **Markov's theorem, easy direction.** Braids that are joined by labelled Markov moves have the
same closures. -/
theorem isBraidClosureThrough_iff_of_lMarkovEquiv
    {x y : (n : ℕ) × BraidGroup n × (Fin n → Fin m)} (h : LMarkovEquiv x y) :
    IsBraidClosureThrough x.2.1 x.2.2 L ↔ IsBraidClosureThrough y.2.1 y.2.2 L := by
  induction h with
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y h =>
    rcases h with ⟨α, rfl⟩ | h | h
    exacts [(isBraidClosureThrough_conj_iff α).symm,
      (isBraidClosureThrough_iff_of_isLabelledStabilisation h).symm,
      isBraidClosureThrough_iff_of_isLabelledStabilisation h]

/-! ### Knots -/

/-- A knot that closes a braid in space closes it in the 3-sphere, all positions lying on it. -/
theorem isBraidClosureThrough_of_isClosure {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosure β K) : IsBraidClosureThrough β (fun _ => 0) K.toSphere := by
  obtain ⟨w, K', hw, ⟨f, hf⟩, hi⟩ := h
  refine ⟨w, f, K', hw, hf, (Knot.Link.IsotopicB.toSphere hi).symm, fun p => ?_⟩
  obtain ⟨c, hc, -⟩ := hf.1 p
  rw [sameCycle_strandPerm_iff hw] at hc
  rwa [Subsingleton.elim 0 c]

/-- **The closures of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` on three strands are the figure-eight knots.** -/
theorem isBraidClosureThrough_figureEight_iff
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsBraidClosureThrough (BraidGroup.σ 0 * (BraidGroup.σ 1)⁻¹ * BraidGroup.σ 0 *
        (BraidGroup.σ 1)⁻¹ : BraidGroup 3) (fun _ => 0) L ↔
      L.IsotopicB Knot.figureEight.toSphere := by
  have h := isBraidClosureThrough_of_isClosure ClosedBraid.isClosure_figureEight
  exact ⟨fun hL => isotopicB_of_isBraidClosureThrough hL h, isBraidClosureThrough_of_isotopicB h⟩

/-- **The closures of the torus braid on `p` strands with `q` twists are the torus knots**, for
coprime `p` and `q`. -/
theorem isBraidClosureThrough_torusKnot_iff {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q)
    (h : Int.gcd q p = 1) {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsBraidClosureThrough (torusBraid p q) (fun _ => 0) L ↔
      L.IsotopicB (Knot.torusKnot q p h) := by
  obtain ⟨K, hK, e⟩ := exists_isClosure_torusBraid p q hp hq h
  have h := isBraidClosureThrough_of_isClosure hK
  rw [e] at h
  exact ⟨fun hL => isotopicB_of_isBraidClosureThrough hL h, isBraidClosureThrough_of_isotopicB h⟩

/-! ### Blackboard framings -/

/-- Crossings of strands of one colour are all counted: the count is the exponent sum. -/
theorem crossingCount_const {κ : Type*} (β : BraidGroup n) (c : κ) :
    crossingCount β (fun _ => c) s(c, c) = Multiplicative.toAdd (BraidGroup.exponentSum n β) := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  rw [crossingCount_mk_eq, BraidGroup.toAdd_exponentSum_mk]
  induction w with
  | nil => simp [weightedExponent_nil]
  | cons a w ih =>
    rw [weightedExponent_cons, show (fun _ : Fin n => c) ∘ BraidGroup.adjSwap n a.1 = fun _ => c
      from rfl, ih]
    obtain ⟨i, b⟩ := a
    cases b <;> simp <;> ring

/-- A framed closure with all positions on one component has the exponent sum as its framing. -/
theorem framing_eq_exponentSum
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hn : 0 < n)
    (h : IsFramedBraidClosure β (fun _ => 0) L) :
    L.framing 0 = Multiplicative.toAdd (BraidGroup.exponentSum n β) :=
  (h.2 ⟨0, hn⟩).trans (crossingCount_const β 0)

/-- **The blackboard framing of a torus knot** drawn as the closure of `q` twists on `p` strands is
`q (p - 1)`. -/
theorem framing_torusKnot {p q : ℕ} (hp : 0 < p)
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsFramedBraidClosure (torusBraid p q) (fun _ => 0) L) :
    L.framing 0 = q * (p - 1 : ℕ) := by
  rw [framing_eq_exponentSum hp h, toAdd_exponentSum_torusBraid]

/-- **The blackboard framings of the Hopf link** drawn as the closure of two crossings of two
strands are zero: its crossings are between different components. -/
theorem framing_hopf {g : Fin 2 → Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsFramedBraidClosure (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0) g L) (p : Fin 2) :
    L.framing (g p) = 0 := by
  have hne : g 0 ≠ g 1 := fun h' => by
    have h1 := (apply_eq_iff h.1 0 1).1 h'
    rw [show BraidGroup.toPerm 2 (BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0) = 1 by
      rw [map_mul, BraidGroup.toPerm_σ]; exact Equiv.swap_mul_self _ _,
      Equiv.Perm.sameCycle_one] at h1
    exact absurd h1 (by decide)
  have hw : BraidGroup.mk 2 (FreeGroup.mk [(0, true), (0, true)]) =
      BraidGroup.σ (n := 2) 0 * BraidGroup.σ 0 := by
    rw [← BraidGroup.mk_of, ← map_mul]
    rfl
  have hne' : ∀ a b : Fin 2, a ≠ b → s(g a, g b) ≠ s(g p, g p) := by
    intro a b hab h'
    rw [Sym2.eq_iff, or_self] at h'
    have h2 := h'.1.trans h'.2.symm
    fin_cases a <;> fin_cases b <;> first | exact hab rfl | exact hne h2 | exact hne h2.symm
  rw [h.2 p, ← hw, crossingCount_mk_eq, weightedExponent_cons, weightedExponent_cons,
    weightedExponent_nil]
  dsimp only
  rw [if_pos rfl, if_pos rfl, if_neg (hne' _ _ (by decide)), Function.comp_apply,
    Function.comp_apply, if_neg (hne' _ _ (by decide)), add_zero, add_zero]

end FurtherNotions.BraidClosure
