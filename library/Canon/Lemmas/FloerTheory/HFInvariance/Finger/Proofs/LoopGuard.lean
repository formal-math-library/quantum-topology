/-
Guards of loops: points that keep classes from a generator to itself from being non-negative.
-/
import Canon.Lemmas.FloerTheory.Invariance.Proofs.CollapseClasses
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.SpinChain

/-!
# Guards of loops

Where a diagram is admissible for one `Spinᶜ` structure only, small moves are followed through
finitely many points off the circles: a guard `Q` makes every class of index zero from a generator
of the set to itself vanish, once its values at `Q` are non-negative and those at `W` are zero.
With `W` the basepoints this is the use of weak admissibility, with `W` empty that of strong
admissibility, and it gives the antichains of domains (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Lemmas 4.13 and 4.14).

## Main definitions

* `FloerTheory.HasLoopGuard D W Q G`: the guard.

## Main results

* `FloerTheory.HasLoopGuard.eq_of_le`: classes with comparable values at the guard have one domain.
* `FloerTheory.HasLoopGuard.hasDomainAntichain`: the antichain.
* `FloerTheory.HasLoopGuard.hasStrongDomainAntichain`: the strong antichain.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FloerTheory

variable {D : PointedDiagram} {W W' Q Q' : Set D.Surface} {G : Set D.Generator}

/-- A class of index zero from a generator of `G` to itself whose values are non-negative at `Q`
and zero at `W` vanishes off the circles. -/
def HasLoopGuard (D : PointedDiagram) (W Q : Set D.Surface) (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ (φ : Cls D.lower D.upper x x) (f : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ v ∈ W, f v = 0) → (∀ v ∈ Q, 0 ≤ f v) →
      ∀ v ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f v = 0

/-- A guard stays one when values are prescribed or tested at more points. -/
theorem HasLoopGuard.mono (hW : W ⊆ W') (hQ : Q ⊆ Q') (h : HasLoopGuard D W Q G) :
    HasLoopGuard D W' Q' G :=
  fun x hx φ f hμ hf hfW hfQ =>
    h x hx φ f hμ hf (fun v hv => hfW v (hW hv)) fun v hv => hfQ v (hQ hv)

/-- Two classes of one index between generators with a guard, comparable at `Q` and equal at `W`,
have one domain off the circles. -/
theorem HasLoopGuard.eq_of_le [Nonempty D.Surface] (h : HasLoopGuard D W Q G) {x y : D.Generator}
    (hx : x ∈ G) {φ φ' : Cls D.lower D.upper x y} {f f' : D.Surface → ℤ} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') (hW : ∀ v ∈ W, f v = f' v)
    (hQ : ∀ v ∈ Q, f v ≤ f' v) :
    ∀ v ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f v = f' v := by
  obtain ⟨ψ, hψ, hg⟩ := exists_class_disc_sub_target D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 x.2 y.2 hμ' hf' hμ hf
  rw [sub_self] at hψ
  intro v hv
  exact (sub_eq_zero.1 (h x hx ψ _ hψ hg (fun u hu => sub_eq_zero.2 (hW u hu).symm)
    (fun u hu => sub_nonneg.2 (hQ u hu)) v hv)).symm

/-- A guard at the basepoints gives an antichain of domains. -/
theorem HasLoopGuard.hasDomainAntichain [Nonempty D.Surface]
    (h : HasLoopGuard D (range D.w) Q G)
    (hQ : Q ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    FlavourLevels.HasDomainAntichain D G :=
  fun _ hx _ _ _ _ _ _ _ hμ hμ' hf hf' hw hle =>
    h.eq_of_le hx hμ hμ' hf hf' (by rintro _ ⟨i, rfl⟩; exact hw i) fun v hv => hle v (hQ hv)

/-- A guard with nothing prescribed gives a strong antichain of domains. -/
theorem HasLoopGuard.hasStrongDomainAntichain [Nonempty D.Surface]
    (h : HasLoopGuard D ∅ Q G) (hQ : Q ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    FlavourLevels.HasStrongDomainAntichain D G :=
  fun _ hx _ _ _ _ _ _ _ hμ hμ' hf hf' hle =>
    h.eq_of_le hx hμ hμ' hf hf' (fun _ hv => absurd hv (notMem_empty _)) fun v hv => hle v (hQ hv)

end FloerTheory

end
