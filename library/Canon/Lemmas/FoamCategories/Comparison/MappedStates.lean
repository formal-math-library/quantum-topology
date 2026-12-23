/-
Fixed factors and crossings over another ring, by the states of the crossings.
-/
import Canon.Lemmas.FoamCategories.Comparison.ResolutionCoefficients

/-!
# Fixed factors and crossings over another ring

A family of factors of homological degree zero and of crossings whose coefficients are carried
along a homomorphism splits by the states of the crossings: a tuple of states turns it into the
fixed factors and the webs of the states, carried alike.

* `FoamCat.ColouredKR.MappedPlace`: a fixed factor or a crossing.
* `FoamCat.ColouredKR.mappedResolution`: the factors of a tuple of states.
* `FoamCat.ColouredKR.mappedStep`: `δ` between the factors of two tuples of states.
* `FoamCat.ColouredKR.MappedPlace.delta_crossing_apply`: `δ` of a crossing between two states.
-/

noncomputable section

namespace FoamCat.ColouredKR

open MvPolynomial CategoryTheory

variable {k P τ : Type} [CommRing k] {colP : P → ℕ}

/-- A homomorphism that keeps homogeneous polynomials homogeneous keeps `δ` graded. -/
theorem Factor.IsDeltaGraded.map {σ : Type} {wt : σ → ℤ} {wt' : τ → ℤ} {G : Factor k σ}
    (h : G.IsDeltaGraded wt) {ψ : MvPolynomial σ k →+* MvPolynomial τ k}
    (hψ : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ψ p) j) :
    (G.map ψ).IsDeltaGraded wt' := fun g u =>
  ⟨fun hne => (congrArg ψ ((h g u).1 hne)).trans (map_zero ψ), hψ _ _ (h g u).2⟩

/-- A homomorphism of the coefficients commutes with linear combinations. -/
theorem linearCombination_mapRange {σ G : Type} (ψ : MvPolynomial σ k →+* MvPolynomial τ k)
    (c : G → G →₀ MvPolynomial σ k) (y : G →₀ MvPolynomial σ k) :
    Finsupp.linearCombination (MvPolynomial τ k) (fun g => (c g).mapRange ψ (map_zero ψ))
        (y.mapRange ψ (map_zero ψ)) =
      (Finsupp.linearCombination (MvPolynomial σ k) c y).mapRange ψ (map_zero ψ) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finsupp.mapRange_add (map_add ψ), hx, hy]
  | single g a => ext u; simp

/-- A homomorphism that keeps homogeneous polynomials homogeneous keeps factors morphic. -/
theorem Factor.IsMorphic.map {σ : Type} {wt : σ → ℤ} {wt' : τ → ℤ} {G : Factor k σ} {γ : ℤ}
    {w : MvPolynomial σ k} (h : G.IsMorphic wt γ w) {ψ : MvPolynomial σ k →+* MvPolynomial τ k}
    (hψ : ∀ p j, IsWeightedHomogeneous wt p j → IsWeightedHomogeneous wt' (ψ p) j) :
    (G.map ψ).IsMorphic wt' γ (ψ w) := by
  have key := linearCombination_mapRange (G := G.Gen) ψ
  refine ⟨fun g => ?_, fun g => ?_, fun g u => ⟨fun hne => ?_, ?_⟩, fun g u hne => ?_⟩
  · refine ((key G.d (G.d g)).trans (congrArg (Finsupp.mapRange ψ (map_zero ψ)) (h.sq g))).trans ?_
    exact Finsupp.mapRange_single
  · exact (key G.δ (G.d g)).trans
      ((congrArg (Finsupp.mapRange ψ (map_zero ψ)) (h.comm g)).trans (key G.d (G.δ g)).symm)
  · exact (congrArg ψ ((h.d_mem g u).1 hne)).trans (map_zero ψ)
  · exact hψ _ _ (h.d_mem g u).2
  · exact h.δ_label g u fun e => hne ((congrArg ψ e).trans (map_zero ψ))

/-- `d` of a crossing flips the parity. -/
theorem Factor.parity_d_ofCrossing {N a b : ℕ} {positive : Bool}
    {χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    {φ : Fin 4 → P} {hφ : ∀ i, colP (φ i) = cornerColour a b i}
    (g h : (Factor.ofCrossing N a b positive χ φ hφ).Gen)
    (hne : (Factor.ofCrossing N a b positive χ φ hφ).d g h ≠ 0) :
    (Factor.ofCrossing N a b positive χ φ hφ).parity h =
      (Factor.ofCrossing N a b positive χ φ hφ).parity g + 1 := by
  classical
  obtain ⟨t, g⟩ := g
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne))
  have h₁ := not_imp_comm.1 (expand_differential_mem (k := k) (φ := φ) (hφ := hφ) N g u).1
    (Finsupp.mem_support_iff.1 hu)
  change (u.1.card : ZMod 2) + _ = (g.1.card : ZMod 2) + _ + 1
  exact (congrArg (· + _) h₁).trans (add_right_comm _ _ _)

variable (k τ colP) in
/-- A factor of homological degree zero, or a crossing. -/
abbrev MappedPlace : Type 1 :=
  {G : Factor k τ // ∀ g, G.homDegree g = 0} ⊕ Corners colP

/-- The states of a fixed factor or a crossing. -/
abbrev MappedPlace.State : MappedPlace k τ colP → Type
  | .inl _ => Unit
  | .inr C => CrossingState C.1 C.2.1

instance MappedPlace.fintypeState : ∀ q : MappedPlace k τ colP, Fintype q.State
  | .inl _ => inferInstanceAs (Fintype Unit)
  | .inr C => inferInstanceAs (Fintype (CrossingState C.1 C.2.1))

/-- The homological degree of a state. -/
def MappedPlace.degree : ∀ q : MappedPlace k τ colP, q.State → ℤ
  | .inl _, _ => 0
  | .inr C, t => Place.degree (.inr C) t

/-- The shift of parity. -/
def MappedPlace.parityShift : MappedPlace k τ colP → ZMod 2
  | .inl _ => 0
  | .inr C => Place.parityShift (.inr C : Place colP)

/-- The shift of the quantum degree of a state. -/
def MappedPlace.qShift (N : ℕ) : ∀ q : MappedPlace k τ colP, q.State → ℤ
  | .inl _, _ => 0
  | .inr C, t => Place.qShift N (.inr C) t

variable (N : ℕ)
  (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
  (ψ : MvPolynomial (Σ p, Fin (colP p)) k →+* MvPolynomial τ k)

/-- The factor: a crossing is carried along `ψ`. -/
def MappedPlace.factor : MappedPlace k τ colP → Factor k τ
  | .inl G => G.1
  | .inr C => (Place.factor N χ (.inr C)).map ψ

/-- The factor of a state. -/
def MappedPlace.web : ∀ q : MappedPlace k τ colP, q.State → Factor k τ
  | .inl G, _ => G.1
  | .inr C, t => (Place.web k N (.inr C) t).map ψ

/-- The state of a member of the basis. -/
def MappedPlace.stateOf : ∀ q : MappedPlace k τ colP, (q.factor N χ ψ).Gen → q.State
  | .inl _, _ => ()
  | .inr _, g => g.1

/-- The basis at a state is that of the factor of the state. -/
def MappedPlace.stateEquiv : ∀ (q : MappedPlace k τ colP) (t : q.State),
    ((q.factor N χ ψ).restrict fun g => q.stateOf N χ ψ g = t).Gen ≃ (q.web N ψ t).Gen
  | .inl G, t => (StateSplit.single G.1 G.2).equiv t
  | .inr C, t => ((Place.split N χ (.inr C)).map ψ).equiv t

/-- A fixed factor or a crossing split by its states. -/
abbrev MappedPlace.split (q : MappedPlace k τ colP) :
    StateSplit (q.factor N χ ψ) q.State where
  state := q.stateOf N χ ψ
  degree := q.degree
  parityShift := q.parityShift
  qShift := q.qShift N
  term := q.web N ψ
  equiv := q.stateEquiv N χ ψ
  homDegree_eq := match q with
    | .inl G => (StateSplit.single G.1 G.2).homDegree_eq
    | .inr C => ((Place.split N χ (.inr C)).map ψ).homDegree_eq
  state_d := match q with
    | .inl G => (StateSplit.single G.1 G.2).state_d
    | .inr C => ((Place.split N χ (.inr C)).map ψ).state_d
  equiv_spec := match q with
    | .inl G => (StateSplit.single G.1 G.2).equiv_spec
    | .inr C => ((Place.split N χ (.inr C)).map ψ).equiv_spec

variable {m : ℕ} (q : Fin m → MappedPlace k τ colP)

/-- The family of fixed factors and crossings. -/
abbrev mappedFamily : Fin m → Factor k τ :=
  fun l => (q l).factor N χ ψ

/-- The factors of a tuple of states. -/
abbrev mappedResolution (s : ∀ l, (q l).State) : Fin m → Factor k τ :=
  fun l => (q l).web N ψ (s l)

/-- `δ` between the factors of two tuples of states. -/
abbrev mappedStep (s s' : ∀ l, (q l).State) :
    Total (mappedResolution N ψ q s) →ₗ[MvPolynomial τ k]
      Total (mappedResolution N ψ q s') :=
  splitStep (fun l => (q l).split N χ ψ) s s'

variable {N χ ψ q} {wt : τ → ℤ}

/-- A family with maps that are morphisms at the steps is graded. -/
theorem isDeltaGraded_mappedFamily
    (hψ : ∀ p j, IsWeightedHomogeneous MarkedWeb.varDegree p j →
      IsWeightedHomogeneous wt (ψ p) j)
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism N (χ a b positive t t') 1)
    (hδ : ∀ l G, q l = .inl G → ∀ g, G.1.δ g = 0) (l : Fin m) :
    (mappedFamily N χ ψ q l).IsDeltaGraded wt := by
  show ((q l).factor N χ ψ).IsDeltaGraded wt
  rcases h : q l with G | C
  · intro g
    rw [show (MappedPlace.factor N χ ψ (.inl G : MappedPlace k τ colP)).δ g = 0 from hδ l G h g]
    exact zero_mem _
  · exact (Factor.isDeltaGraded_ofCrossing (hχ _ _ _) _ _).map hψ

/-- `d` flips the parity in the family if it does so in the fixed factors. -/
theorem parity_d_mappedFamily
    (hflip : ∀ l G, q l = .inl G → ∀ g h, G.1.d g h ≠ 0 → G.1.parity h = G.1.parity g + 1)
    (l : Fin m) : ∀ g h, (mappedFamily N χ ψ q l).d g h ≠ 0 →
      (mappedFamily N χ ψ q l).parity h = (mappedFamily N χ ψ q l).parity g + 1 := by
  show ∀ g h, ((q l).factor N χ ψ).d g h ≠ 0 →
    ((q l).factor N χ ψ).parity h = ((q l).factor N χ ψ).parity g + 1
  rcases hq : q l with G | C
  · exact hflip l G hq
  · exact fun g h hne => Factor.parity_d_ofCrossing g h fun e =>
      hne ((congrArg ψ e).trans (map_zero ψ))

/-- **`δ` of a crossing between two states**, carried along `ψ`. -/
theorem MappedPlace.delta_crossing_apply (C : Corners colP) {t t' : CrossingState C.1 C.2.1}
    (h : CrossingStep C.2.2.1 t t')
    (g : (MappedPlace.web N ψ (.inr C : MappedPlace k τ colP) t).Gen)
    (g' : (MappedPlace.web N ψ (.inr C : MappedPlace k τ colP) t').Gen) :
    (MappedPlace.factor N χ ψ (.inr C : MappedPlace k τ colP)).δ
        ((MappedPlace.stateEquiv N χ ψ (.inr C : MappedPlace k τ colP) t).symm g).1
        ((MappedPlace.stateEquiv N χ ψ (.inr C : MappedPlace k τ colP) t').symm g').1 =
      ψ (expand (crossingWeb C.1 C.2.1 t') C.2.2.2.1 C.2.2.2.2
        (χ C.1 C.2.1 C.2.2.1 t t' (basisElement k (crossingWeb C.1 C.2.1 t) g)) g') :=
  congrArg ψ (Place.delta_crossing_apply C h g g')

end FoamCat.ColouredKR

end
