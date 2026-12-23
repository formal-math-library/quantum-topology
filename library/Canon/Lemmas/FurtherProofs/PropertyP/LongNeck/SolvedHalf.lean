/-
Halves of twisted spaces with solutions, and the signs of their unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionSigns

/-!
# Halves with solutions

Two halves of twisted spaces with regular solutions, which have the same limit on the neck, have a
sign: that of the glued solution on their union along a long neck.  It neither depends on the choice
of the union nor on the way in which the limits are identified.  The signs of the unions of finitely
many left halves with finitely many right halves are products.

## Main definitions

* `FurtherProofs.PropertyP.SolvedHalf`: halves with data and a solution.
* `FurtherProofs.PropertyP.SolvedHalf.Union L R T`: unions along a neck of length `2 T`.
* `FurtherProofs.PropertyP.SolvedHalf.IsMatching L R u v`: gauge transformations which make the
  limits equal.
* `FurtherProofs.PropertyP.SolvedHalf.HasSign U L R s`: the glued solutions have the sign `s`.

## Main results

* `FurtherProofs.PropertyP.SolvedHalf.exists_hasSign`: the signs are products.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N]

/-- A half of a twisted space with data and a connection with insertions at given points.  On the
neck the connection tends to `limit`, which is obtained from a fixed connection by `gauge`. -/
structure SolvedHalf (ϑ : Type) (f : Fin 3 → (y : N) → TangentSpace J y)
    (A : N → Matrix (Fin 4) (Fin 4) ℝ) (c : N → ℍ[ℝ]) extends TwistedHalf f A c where
  [measurableSpace : MeasurableSpace toPiece]
  [borelSpace : BorelSpace toPiece]
  /-- The places of the insertions. -/
  places : List (Place toPiece)
  /-- The perturbation. -/
  perturbation : Perturbation (I := 𝓡 4) toPiece.frame pairTwist
  /-- The insertions. -/
  insertions : Insertions toPiece.frame (Fin 2 → ℤˣ) (Fin places.length) ϑ ℂ
  /-- The connection. -/
  form : Fin 4 → toPiece → ℍ[ℝ]
  /-- The limit on the neck. -/
  limit : Fin 4 → toPiece → ℍ[ℝ]
  /-- The points of the insertions. -/
  point : Fin places.length → toPiece
  /-- The gauge transformation of the limit. -/
  gauge : N → ℍ[ℝ]

namespace SolvedHalf

variable {ϑ : Type} {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

instance (L : SolvedHalf ϑ f A c) : MeasurableSpace L.toPiece := L.measurableSpace

instance (L : SolvedHalf ϑ f A c) : BorelSpace L.toPiece := L.borelSpace

/-- A union of two halves with their data along a neck of length `2 T`. -/
structure Union (L : SolvedHalf ϑ f A c) (R : SolvedHalf ϑ f' A' c) (T : ℝ) where
  /-- The union. -/
  space : TwistedSpace
  /-- The left half in the union. -/
  left : OpenPartialHomeomorph L.toPiece space
  /-- The right half in the union. -/
  right : OpenPartialHomeomorph R.toPiece space
  /-- The time on the neck. -/
  time : space → ℝ
  /-- The perturbation. -/
  perturbation : Perturbation (I := 𝓡 4) space.frame pairTwist
  /-- The insertions. -/
  insertions : Insertions space.frame (Fin 2 → ℤˣ) (Fin L.places.length ⊕ Fin R.places.length) ϑ ℂ
  isDataUnion : L.toTwistedHalf.IsDataUnion R.toTwistedHalf space left right time T L.perturbation
    R.perturbation perturbation L.insertions R.insertions insertions
  complexField_left : ∀ x ∈ left.source, space.complexField (left x) = L.complexField x
  complexField_right : ∀ x ∈ right.source, space.complexField (right x) = R.complexField x

variable [Fintype ϑ]

/-- The sign of the solution which is glued from the transforms by `u` and `v`. -/
def Union.sign {L : SolvedHalf ϑ f A c} {R : SolvedHalf ϑ f' A' c} {T : ℝ} (X : L.Union R T)
    (u : L.toPiece → ℍ[ℝ]) (v : R.toPiece → ℍ[ℝ]) : ℤ :=
  insertionSign X.perturbation X.insertions
    (gluedForm X.left X.right L.neckTime R.neckTime X.time (T / 4)
      (gaugeTransform L.toPiece.frame u L.limit) (gaugeTransform L.toPiece.frame u L.form)
      (gaugeTransform R.toPiece.frame v R.limit) (gaugeTransform R.toPiece.frame v R.form))
    (gluedPoints X.left X.right L.toPiece.frame R.toPiece.frame L.point R.point 0) X.space.isTwist
    X.space.isComplexField

/-- The gauge transformations `u` and `v` make the limits of the solutions on both halves equal. -/
structure IsMatching (L : SolvedHalf ϑ f A c) (R : SolvedHalf ϑ f' A' c) (u : L.toPiece → ℍ[ℝ])
    (v : R.toPiece → ℍ[ℝ]) : Prop where
  left_mem : u ∈ gaugeGroup (𝓡 4) pairTwist
  right_mem : v ∈ gaugeGroup (𝓡 4) pairTwist
  isRegularToward_left : IsRegularToward L.toPiece.isLocalFrameOn L.perturbation L.insertions
    L.neckTime (gaugeTransform L.toPiece.frame u L.limit) (gaugeTransform L.toPiece.frame u L.form)
    L.point
  isRegularToward_right : IsRegularToward R.toPiece.isLocalFrameOn R.perturbation R.insertions
    R.neckTime (gaugeTransform R.toPiece.frame v R.limit) (gaugeTransform R.toPiece.frame v R.form)
    R.point
  apply_neck (k : Fin 4) (t t' : ℝ) (y : N) : 1 ≤ t → 1 ≤ t' →
    gaugeTransform L.toPiece.frame u L.limit k (L.neck (t, y)) =
      gaugeTransform R.toPiece.frame v R.limit k (R.neck (t', y))
  exists_sign (y : N) : ∃ s : ℤˣ, ∀ t t', 1 ≤ t → 1 ≤ t' →
    L.gauge y * u (L.neck (t, y)) = ((s : ℤ) : ℝ) • (R.gauge y * v (R.neck (t', y)))

/-- The solutions on both halves may be glued. -/
structure Glues (L : SolvedHalf ϑ f A c) (R : SolvedHalf ϑ f' A' c) : Prop where
  exists_isMatching : ∃ u v, L.IsMatching R u v
  eventually_nonempty : ∀ᶠ T in atTop, Nonempty (L.Union R T)

/-- The solutions which are glued along long necks have the sign `s`. -/
def HasSign (U : Ultrafilter ℝ) (L : SolvedHalf ϑ f A c) (R : SolvedHalf ϑ f' A' c) (s : ℤ) :
    Prop :=
  ∀ u v, L.IsMatching R u v → ∀ᶠ T in (U : Filter ℝ), ∀ X : L.Union R T, X.sign u v = s

theorem HasSign.eq {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) {L : SolvedHalf ϑ f A c}
    {R : SolvedHalf ϑ f' A' c} (h : L.Glues R) {s s' : ℤ} (hs : HasSign U L R s)
    (hs' : HasSign U L R s') : s = s' := by
  obtain ⟨u, v, huv⟩ := h.exists_isMatching
  obtain ⟨T, ⟨h1, h2⟩, ⟨X⟩⟩ := (((hs u v huv).and (hs' u v huv)).and
    (hU h.eventually_nonempty)).exists
  exact (h1 X).symm.trans (h2 X)

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ f' univ}

/-- The data are those for the term `S` on the neck, and the solution is regular. -/
structure IsRegular (L : SolvedHalf ϑ f A c) (S : SliceTerm hf pairTwist) (V : Set N) : Prop where
  isCountData : L.IsCountData S V L.places L.perturbation L.insertions
  isRegularToward : IsRegularToward L.toPiece.isLocalFrameOn L.perturbation L.insertions L.neckTime
    L.limit L.form L.point
  gauge_ne_zero (y : N) : L.gauge y ≠ 0

variable {κ κ' : Type*} {L : κ → SolvedHalf ϑ f A c} {R : κ' → SolvedHalf ϑ f' A' c}
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist} {V V' : Set N}

/-- The signs of the unions of the same length, for finitely many identifications of the limits. -/
private theorem exists_forall_sign_eq_mul [Finite κ] [Finite κ'] (hL : ∀ a, (L a).IsRegular S V)
    (hR : ∀ b, (R b).IsRegular S' V') {α : κ → κ' → Type*} [∀ a b, Finite (α a b)]
    [∀ a b, Nonempty (α a b)] {u : ∀ a b, α a b → (L a).toPiece → ℍ[ℝ]}
    {v : ∀ a b, α a b → (R b).toPiece → ℍ[ℝ]}
    (h : ∀ a b j, (L a).IsMatching (R b) (u a b j) (v a b j)) :
    ∃ T₀, ∀ T ≥ T₀, ∀ X : ∀ a b, (L a).Union (R b) T, ∃ (s : κ → ℤ) (s' : κ' → ℤ),
      (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ b, s' b = 1 ∨ s' b = -1) ∧
        ∀ a b j, (X a b).sign (u a b j) (v a b j) = s a * s' b := by
  choose γ hγ using fun a b j => (h a b j).exists_sign
  obtain ⟨T₀, h0⟩ := TwistedHalf.exists_forall_insertionSign_eq_mul
    (fun a => (hL a).isCountData) (fun b => (hR b).isCountData) (fun a => (hL a).isRegularToward)
    (fun b => (hR b).isRegularToward) (fun a => (hL a).gauge_ne_zero)
    (fun b => (hR b).gauge_ne_zero) (γ := γ) (fun a b j => (h a b j).left_mem)
    (fun a b j => (h a b j).right_mem) (fun a b j => (h a b j).isRegularToward_left)
    (fun a b j => (h a b j).isRegularToward_right) (fun a b j => (h a b j).apply_neck)
    fun a b j t t' y => hγ a b j y t t'
  exact ⟨T₀, fun T hT X => h0 T hT (fun a b => (X a b).space) (fun a b => (X a b).left)
    (fun a b => (X a b).right) (fun a b => (X a b).time) (fun a b => (X a b).perturbation)
    (fun a b => (X a b).insertions) (fun a b => (X a b).isDataUnion)
    (fun a b => (X a b).complexField_left) fun a b => (X a b).complexField_right⟩

/-- The sign neither depends on the union nor on the identification of the limits. -/
private theorem eventually_sign_eq {L : SolvedHalf ϑ f A c} {R : SolvedHalf ϑ f' A' c}
    (hL : L.IsRegular S V) (hR : R.IsRegular S' V') {u u' : L.toPiece → ℍ[ℝ]}
    {v v' : R.toPiece → ℍ[ℝ]} (h : L.IsMatching R u v) (h' : L.IsMatching R u' v') :
    ∀ᶠ T in atTop, ∀ X X' : L.Union R T, X.sign u v = X'.sign u' v' := by
  obtain ⟨T₀, h0⟩ := exists_forall_sign_eq_mul (L := fun _ : Bool => L) (R := fun _ : Bool => R)
    (fun _ => hL) (fun _ => hR) (α := fun _ _ => Bool) (u := fun _ _ j => cond j u u')
    (v := fun _ _ j => cond j v v') fun _ _ j => by cases j; exacts [h', h]
  filter_upwards [eventually_ge_atTop T₀] with T hT X X'
  obtain ⟨s, s', hs, hs', hX⟩ := h0 T hT fun a b => cond (a && b) X X'
  have h1 : ∀ b, s' b ≠ 0 := fun b => by rcases hs' b with h1 | h1 <;> simp [h1]
  have h2 : ∀ a, s a ≠ 0 := fun a => by rcases hs a with h2 | h2 <;> simp [h2]
  have h3 : s true = s false :=
    mul_right_cancel₀ (h1 false) ((hX true false false).symm.trans (hX false false false))
  have h4 : s' true = s' false :=
    mul_left_cancel₀ (h2 false) ((hX false true false).symm.trans (hX false false false))
  exact (hX true true true).trans ((congrArg₂ (· * ·) h3 h4).trans (hX false false false).symm)

/-- **The signs of the unions** of finitely many left halves with finitely many right halves are
products. -/
theorem exists_hasSign [Finite κ] [Finite κ'] {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    (hL : ∀ a, (L a).IsRegular S V) (hR : ∀ b, (R b).IsRegular S' V')
    (h : ∀ a b, (L a).Glues (R b)) :
    ∃ (s : κ → ℤ) (s' : κ' → ℤ), (∀ a, s a = 1 ∨ s a = -1) ∧ (∀ b, s' b = 1 ∨ s' b = -1) ∧
      ∀ a b, HasSign U (L a) (R b) (s a * s' b) := by
  choose u v huv using fun a b => (h a b).exists_isMatching
  obtain ⟨T₀, h0⟩ := exists_forall_sign_eq_mul hL hR (α := fun _ _ => Unit)
    (u := fun a b _ => u a b) (v := fun a b _ => v a b) fun a b _ => huv a b
  have h1 : ∀ᶠ T in (U : Filter ℝ), ∃ p ∈ Set.pi univ (fun _ : κ => ({1, -1} : Set ℤ)) ×ˢ
      Set.pi univ (fun _ : κ' => ({1, -1} : Set ℤ)), ∃ X : ∀ a b, (L a).Union (R b) T,
        ∀ a b, (X a b).sign (u a b) (v a b) = p.1 a * p.2 b := by
    filter_upwards [hU (eventually_ge_atTop T₀), hU (eventually_all.2 fun a =>
      eventually_all.2 fun b => (h a b).eventually_nonempty)] with T hT hX
    obtain ⟨s, s', hs, hs', hss⟩ := h0 T hT fun a b => (hX a b).some
    exact ⟨(s, s'), ⟨fun a _ => hs a, fun b _ => hs' b⟩, _, fun a b => hss a b ()⟩
  have h2 : ({1, -1} : Set ℤ).Finite := toFinite _
  obtain ⟨⟨s, s'⟩, ⟨hs, hs'⟩, h2⟩ := (Ultrafilter.eventually_exists_mem_iff
    ((Set.Finite.pi fun _ => h2).prod (Set.Finite.pi fun _ => h2))).1 h1
  refine ⟨s, s', fun a => hs a trivial, fun b => hs' b trivial, fun a b u' v' huv' => ?_⟩
  filter_upwards [h2, hU (eventually_sign_eq (hL a) (hR b) huv' (huv a b))] with T ⟨X, hX⟩ hT X'
  rw [hT X' (X a b), hX]

end SolvedHalf

end FurtherProofs.PropertyP
