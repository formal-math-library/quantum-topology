/-
Functions of closed manifolds from natural labels of flat bundles.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Moments

/-!
# Natural labels on closed manifolds

Let every flat `G`-bundle on a closed manifold have a set of points with labels, in a way that is
natural for homeomorphisms and for isomorphisms of bundles.  The integral of the sum of the even
powers of the labels is then a function of diffeomorphism classes.  When the points of a bundle on
a union of two manifolds with boundary `S` are the pairs of points of its restrictions with the same
state on `S`, and the labels are additive up to a function of the marks, these functions are even
moments in the sense of `UniversalPairing.IsEvenMoment`.  So they make a chain: for the orders in
turn, the defects of all the functions of one order are negative or zero as soon as the moments of
smaller order agree.

## Main definitions

* `UniversalPairing.ClosedLabelling n G`: natural labels on closed manifolds of dimension `n`.
* `UniversalPairing.ClosedLabelling.moment`: the function of diffeomorphism classes.
* `UniversalPairing.ClosedLabelling.IsCut`: the labels of a union come from those of its parts.

## Main results

* `UniversalPairing.ClosedLabelling.IsCut.isEvenMoment`: the function is an even moment.
* `UniversalPairing.leadsNegative_moment`: the chain of all moments.
-/

open scoped Manifold
open Function Set FiniteGauge BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

/-- **Natural labels**: every flat `G`-bundle on a closed manifold of dimension `n` has a set of
points with labels, and isomorphic bundles and homeomorphic manifolds have the same ones. -/
structure ClosedLabelling (n : ℕ) (G : Type) [Group G] where
  /-- The points of a bundle. -/
  Point (X : ClosedOrientedManifold n) : PathTransport X.carrier G → Type
  /-- The label of a point. -/
  label {X : ClosedOrientedManifold n} {ρ : PathTransport X.carrier G} : Point X ρ → ℝ
  exists_gauge {X : ClosedOrientedManifold n} (ρ : PathTransport X.carrier G) (k : X.carrier → G) :
    ∃ e : Point X ρ ≃ Point X (ρ.gauge k), ∀ f, label (e f) = label f
  exists_comap {X Y : ClosedOrientedManifold n} (e : X.carrier ≃ₜ Y.carrier)
    (ρ : PathTransport Y.carrier G) :
    ∃ e' : Point Y ρ ≃ Point X (ρ.comap (e : C(X.carrier, Y.carrier))), ∀ f, label (e' f) = label f

namespace ClosedLabelling

section Moment

variable {n : ℕ} {G : Type} [Group G] (Λ : ClosedLabelling n G) (d : ℕ)

/-- The sum of the even powers of the labels of a bundle. -/
def powerSum (X : ClosedOrientedManifold n) (ρ : PathTransport X.carrier G) : ℝ :=
  ∑ᶠ f : Λ.Point X ρ, Λ.label f ^ (2 * d)

theorem powerSum_gauge {X : ClosedOrientedManifold n} (ρ : PathTransport X.carrier G)
    (k : X.carrier → G) : Λ.powerSum d X (ρ.gauge k) = Λ.powerSum d X ρ := by
  obtain ⟨e, he⟩ := Λ.exists_gauge ρ k
  rw [powerSum, ← finsum_comp_equiv e]
  exact finsum_congr fun f => by rw [he]

theorem powerSum_comap {X Y : ClosedOrientedManifold n} (e : X.carrier ≃ₜ Y.carrier)
    (ρ : PathTransport Y.carrier G) :
    Λ.powerSum d X (ρ.comap (e : C(X.carrier, Y.carrier))) = Λ.powerSum d Y ρ := by
  obtain ⟨e', he⟩ := Λ.exists_comap e ρ
  rw [powerSum, ← finsum_comp_equiv e']
  exact finsum_congr fun f => by rw [he]

theorem integral_powerSum_eq {X Y : ClosedOrientedManifold n} (e : X.carrier ≃ₜ Y.carrier) :
    (bundleIntegral ∅ univ fun ρ : PathTransport X.carrier G => (Λ.powerSum d X ρ : ℂ)) =
      bundleIntegral ∅ univ fun ρ : PathTransport Y.carrier G => (Λ.powerSum d Y ρ : ℂ) := by
  have key := bundleIntegral_comap_homeomorph e ∅ (univ : Set (PathTransport Y.carrier G))
    (fun ρ => (Λ.powerSum d Y ρ : ℂ)) fun ρ k _ _ _ => by rw [Λ.powerSum_gauge]
  rw [← key, preimage_empty]
  refine bundleIntegral_congr_of_mem _ _ fun ρ _ => ?_
  rw [← Λ.powerSum_comap d e.symm]

/-- **The even moments of the labels**, as functions of diffeomorphism classes. -/
def moment (z : DiffeoClass n) : ℝ :=
  (bundleIntegral ∅ univ fun ρ : PathTransport (Quotient.out z).carrier G =>
    (Λ.powerSum d _ ρ : ℂ)).re

/-- The value at the class of a manifold. -/
theorem moment_mk (X : ClosedOrientedManifold n) :
    Λ.moment d (DiffeoClass.mk X) = (bundleIntegral ∅ univ fun ρ : PathTransport X.carrier G =>
      (Λ.powerSum d X ρ : ℂ)).re := by
  obtain ⟨φ, -⟩ := DiffeoClass.mk_eq_mk.1
    (Quotient.out_eq (DiffeoClass.mk X) : DiffeoClass.mk _ = DiffeoClass.mk X)
  exact congrArg Complex.re (Λ.integral_powerSum_eq d φ.toHomeomorph)

/-- The moments do not depend on the orientation. -/
theorem moment_reverse (z : DiffeoClass n) : Λ.moment d z.reverse = Λ.moment d z := by
  induction z using Quotient.inductionOn with
  | _ X =>
    refine (Λ.moment_mk d X.reverse).trans (Eq.trans ?_ (Λ.moment_mk d X).symm)
    exact congrArg Complex.re (Λ.integral_powerSum_eq d (Homeomorph.refl X.carrier))

end Moment

variable {m : ℕ} {S : ClosedOrientedManifold m} {G : Type} [Group G] {M T : Type*}
  {A : Bool → SigmaManifold S}

/-- The points of a bundle on a union are the pairs of points of its restrictions with the same
state, and the labels are additive up to a function of the marks. -/
structure IsCut (Λ : ClosedLabelling (m + 1) G) (α : ∀ x, Labelling G M T (A x)) (κ : T → T → ℝ) :
    Prop where
  symm : ∀ t t', κ t t' = κ t' t
  exists_equiv : ∀ {x y a b X i j} (h : (A x).IsUnionAlong (A y) a b X i j)
    (ρ : PathTransport X.carrier G), ∃ e : Λ.Point X ρ ≃
      {p : (α x).Point (ρ.comap (unionLeft h)) × (α y).Point (ρ.comap (unionRight h)) //
        (α x).state p.1 = (α y).state p.2},
      ∀ f, Λ.label f = (α x).label (e f).1.1 + (α y).label (e f).1.2 +
        κ ((α x).mark (e f).1.1) ((α y).mark (e f).1.2)

namespace IsCut

variable {Λ : ClosedLabelling (m + 1) G} {α : ∀ x, Labelling G M T (A x)} {κ : T → T → ℝ}

/-- The sum of the even powers of the labels of a bundle on a union. -/
theorem powerSum_eq (hΛ : Λ.IsCut α κ) (d : ℕ) {x y a b X i j}
    (h : (A x).IsUnionAlong (A y) a b X i j) (ρ : PathTransport X.carrier G) :
    Λ.powerSum d X ρ = (α x).power (α y) κ d (ρ.comap (unionLeft h)) (ρ.comap (unionRight h)) := by
  obtain ⟨e, he⟩ := hΛ.exists_equiv h ρ
  rw [Labelling.power, ← finsum_comp_equiv e]
  exact finsum_congr fun f => by rw [he]

/-- **The moments of natural labels are even moments** for two manifolds to which the labels can be
restricted. -/
theorem isEvenMoment (hΛ : Λ.IsCut α κ) (d : ℕ) : IsEvenMoment α κ d (Λ.moment d) where
  gauge x y ρ σ k l hρσ hkl := by
    obtain ⟨X, a, b, i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A y)
    obtain ⟨θ, rfl, rfl⟩ := exists_comap_union h hρσ
    obtain ⟨K, rfl, rfl⟩ : ∃ K : X.carrier → G, K ∘ unionLeft h = k ∧ K ∘ unionRight h = l := by
      have hi : Injective i := h.2.2.2.2.1
      have hj : Injective j := h.2.2.2.2.2.1
      have hcov : range i ∪ range j = univ := h.2.2.2.2.2.2.1
      have hmeet := h.2.2.2.2.2.2.2.1
      refine ⟨Function.extend i k (Function.extend j l 1), funext fun p => hi.extend_apply _ _ p,
        funext fun q => ?_⟩
      by_cases hq : ∃ p, i p = j q
      · obtain ⟨p, hp⟩ := hq
        obtain ⟨s, rfl, rfl⟩ := (hmeet p q).1 hp
        exact (congrArg _ hp.symm).trans ((hi.extend_apply _ _ _).trans (hkl s))
      · exact (Function.extend_apply' _ _ _ hq).trans (hj.extend_apply _ _ q)
    rw [← PathTransport.comap_gauge, ← PathTransport.comap_gauge, ← hΛ.powerSum_eq,
      ← hΛ.powerSum_eq, Λ.powerSum_gauge]
  eq_integral x y a b X i j h := by
    rw [Λ.moment_mk]
    exact congrArg Complex.re (bundleIntegral_congr_of_mem _ _ fun ρ _ => by
      rw [hΛ.powerSum_eq d h])

end IsCut

end ClosedLabelling

section Chain

variable {m : ℕ} {S : ClosedOrientedManifold m} {ι : Type*} [LinearOrder ι] {G : ι → Type}
  [∀ l, Group (G l)] [∀ l, Finite (G l)] {M T : ι → Type*} {A : Bool → SigmaManifold S}
  {Λ : ∀ l, ClosedLabelling (m + 1) (G l)} {α : ∀ l x, Labelling (G l) (M l) (T l) (A x)}
  {κ : ∀ l, T l → T l → ℝ}

/-- **The chain of all moments.**  Let natural labels on closed manifolds restrict to two manifolds
with boundary `S`, so that the agreement of all moments up to some order over every state on `S`
gives their agreement over every state and mark.  Then the first defect of the moments that is not
zero, in the order of the moments, is negative; and if all the defects are zero, then all moments of
the two manifolds agree. -/
theorem leadsNegative_moment (hcut : ∀ l, (Λ l).IsCut (α l) (κ l))
    (hstep : ∀ d, (∀ k ≤ d, ∀ l τ μ,
        labelMoment (α l) false τ μ k = labelMoment (α l) true τ μ k) →
      ∀ l τ μ t, markMoment (α l) false τ μ t d = markMoment (α l) true τ μ t d) :
    (LeadsNegative fun p : ℕ ×ₗ ι => defect ((Λ (ofLex p).2).moment (ofLex p).1)
      (SigmaManifold.Class.mk (A false)) (SigmaManifold.Class.mk (A true))) ∧
    ((∀ d l, defect ((Λ l).moment d) (SigmaManifold.Class.mk (A false))
        (SigmaManifold.Class.mk (A true)) = 0) →
      ∀ d l τ μ, labelMoment (α l) false τ μ d = labelMoment (α l) true τ μ d) := by
  have key : ∀ d, (∀ i < d, ∀ l, defect ((Λ l).moment i) (SigmaManifold.Class.mk (A false))
      (SigmaManifold.Class.mk (A true)) = 0) → ∀ i < d, ∀ l τ μ,
        labelMoment (α l) false τ μ i = labelMoment (α l) true τ μ i := by
    intro d h i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      exact fun hi l => (((hcut l).isEvenMoment i).defect_nonpos_and (hcut l).symm
        fun τ μ t k hk => hstep k (fun k' hk' => ih k' (hk'.trans_lt hk)
          ((hk'.trans_lt hk).trans hi)) l τ μ t).2 (h i hi l)
  refine ⟨fun p hp => ?_, fun h d => key (d + 1) (fun i _ l => h i l) d d.lt_succ_self⟩
  obtain ⟨d, l⟩ := p
  refine (((hcut l).isEvenMoment d).defect_nonpos_and (hcut l).symm
    fun τ μ t k hk => hstep k (fun k' hk' => key d (fun i hi l => ?_) k' (hk'.trans_lt hk))
      l τ μ t).1
  exact hp (toLex (i, l)) (Prod.Lex.toLex_lt_toLex.2 (.inl hi))

end Chain

end UniversalPairing
