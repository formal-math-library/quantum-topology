/-
The Floer complex of a link with an arc for another base point.
-/
import Canon.Lemmas.InstantonFloer.PathComplex.Floer

/-!
# The Floer complex for another base point

The base point enters the instanton Floer complex of a link with an arc only by the orientations of
its operator, so the complexes for two base points are isomorphic, by an isomorphism which is unique
up to its sign.

## Main definition

* `SingularInstanton.KeepsCriticalPoints`: a homomorphism of chain groups carries each critical
  point to itself, with one sign.

## Main result

* `SingularInstanton.FloerChain.exists_equiv_of_basepoint`
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton

section Chain

variable {V : Set ℍ[ℝ]} {G G' : Gram} {A₀ : Form} {f f' : Form → ℝ} {v v' : Fin 3 → ℍ[ℝ] → ℝ}
  {θ θ' : Form}

/-- The homomorphism `e` from the chain group for the base point `θ` to that for `θ'` carries each
critical point, with its framing, to itself, up to a sign that only the framings `o` and `u` of the
two base points determine. -/
def KeepsCriticalPoints (e : Chain V G A₀ f v θ →+ Chain V G' A₀ f' v' θ') : Prop :=
  ∀ o u, ∃ s : ℤˣ, ∀ (β κ) (p : Generator V G A₀ f v θ) (q : Generator V G' A₀ f' v' θ'),
    p.1 = (β, o, κ) → q.1 = (β, u, κ) → e (QuotientAddGroup.mk (Finsupp.single p 1)) =
      (s : ℤ) • QuotientAddGroup.mk (Finsupp.single q 1)

/-- The isomorphism for two base points, if the critical points and the trajectories have signs. -/
private theorem exists_equiv_of_isOriented {C C' : Type} [Finite C] {cls : Form → C}
    {cls' : Form → C'} {σ₀ τ₀ : Border PairPath PairPath → ℤ}
    {σ τ : Form → Border PairPath PairPath → ℤ} {ε : Set (ℝ → Form) → ℤ} {m : C → C → ℤ}
    (hG : ∀ x ∈ V, (G x).PosDef) (h : IsOriented V G A₀ f v θ cls σ₀ σ)
    (hm : IsCountedBy V G A₀ f v cls σ ε m) (h' : IsOriented V G A₀ f v θ' cls' τ₀ τ) :
    ∃ e : Chain V G A₀ f v θ ≃+ Chain V G A₀ f v θ',
      (∀ x, e (boundary V G A₀ f v θ x) = boundary V G A₀ f v θ' (e x)) ∧
        KeepsCriticalPoints e.toAddMonoidHom ∧
          ∀ e' : Chain V G A₀ f v θ →+ Chain V G A₀ f v θ', KeepsCriticalPoints e' →
            e' = e.toAddMonoidHom ∨ e' = -e.toAddMonoidHom := by
  let k : IsOriented V G A₀ f v θ' cls τ₀ σ :=
    { h with
      exists_base := h'.exists_base
      isUnit_base := h'.isUnit_base
      hasRelSign_base := h'.hasRelSign_base }
  obtain ⟨e, he⟩ := h.exists_equiv
  obtain ⟨e', he'⟩ := k.exists_equiv
  have hk : KeepsCriticalPoints (e.trans e'.symm).toAddMonoidHom := fun o u => by
    by_cases hs : IsUnit (σ₀ o * τ₀ u)
    · refine ⟨hs.unit, fun β κ p q hp hq => ?_⟩
      have h1 := Int.isUnit_mul_self (k.isUnit_base q.2.2.2.1)
      rw [hq] at h1
      rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.trans_apply, AddEquiv.symm_apply_eq, map_zsmul, he,
        he', Finsupp.smul_single, IsUnit.unit_spec, Generator.sign, Generator.sign, hp, hq]
      refine congrArg (Finsupp.single _) ?_
      simp only [smul_eq_mul]
      linear_combination -σ₀ o * σ β κ * h1
    · refine ⟨1, fun β κ p q hp hq => (hs ?_).elim⟩
      have h1 := (h.isUnit_base p.2.2.2.1).mul (k.isUnit_base q.2.2.2.1)
      rwa [hp, hq] at h1
  refine ⟨e.trans e'.symm, fun x => ?_, hk, fun d hd => ?_⟩
  · rw [AddEquiv.trans_apply, AddEquiv.symm_apply_eq, k.apply_boundary hm hG he',
      AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    exact h.apply_boundary hm hG he x
  · obtain ⟨o, ho⟩ := h.exists_base
    obtain ⟨u, hu⟩ := k.exists_base
    obtain ⟨s, hs⟩ := hk o u
    obtain ⟨t, ht⟩ := hd o u
    have key (p : Generator V G A₀ f v θ) : d (QuotientAddGroup.mk (Finsupp.single p 1)) =
        ((s * t : ℤˣ) : ℤ) • (e.trans e'.symm).toAddMonoidHom
          (QuotientAddGroup.mk (Finsupp.single p 1)) := by
      let p' : Generator V G A₀ f v θ := ⟨(p.1.1, o, p.1.2.2), p.2.1, p.2.2.1, ho, p.2.2.2.2⟩
      let q : Generator V G A₀ f v θ' := ⟨(p.1.1, u, p.1.2.2), p.2.1, p.2.2.1, hu, p.2.2.2.2⟩
      obtain ⟨c, hc⟩ : ∃ c : ℤ, (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G A₀ f v θ) =
          c • QuotientAddGroup.mk (Finsupp.single p' 1) :=
        ⟨_, h.mk_single_eq (p := p) (q := p') rfl⟩
      have h1 := Int.isUnit_mul_self s.isUnit
      rw [hc, map_zsmul, map_zsmul, hs _ _ p' q rfl rfl, ht _ _ p' q rfl rfl, smul_smul, smul_smul,
        smul_smul, Units.val_mul]
      refine congrArg (· • _) ?_
      linear_combination -c * t * h1
    have hext {d' : Chain V G A₀ f v θ →+ Chain V G A₀ f v θ'}
        (hd' : ∀ p : Generator V G A₀ f v θ, d (QuotientAddGroup.mk (Finsupp.single p 1)) =
          d' (QuotientAddGroup.mk (Finsupp.single p 1))) : d = d' :=
      QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext' fun p =>
        AddMonoidHom.ext_int (hd' p))
    rcases Int.units_eq_one_or (s * t) with h1 | h1
    · exact .inl (hext fun p => (key p).trans (by rw [h1, Units.val_one, one_zsmul]))
    · exact .inr (hext fun p => (key p).trans (by
        rw [h1, Units.val_neg, Units.val_one, neg_one_zsmul, AddMonoidHom.neg_apply]))

end Chain

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- **The Floer complex for another base point**: tame data that differ only in the base point have
isomorphic complexes.  The isomorphism keeps the critical points with their orientations, and is
unique up to its sign. -/
theorem FloerChain.exists_equiv_of_basepoint {a b : AuxData Γ M}
    (ha : IsTame Γ.complement a.metric M a.perturbation) (hm : b.metric = a.metric)
    (hp : b.perturbation = a.perturbation) (J : TangentField Γ.link) :
    ∃ e : FloerChain a J ≃+ FloerChain b J,
      (∀ x, e (floerDifferential a J x) = floerDifferential b J (e x)) ∧
        KeepsCriticalPoints e.toAddMonoidHom ∧
          ∀ e' : FloerChain a J →+ FloerChain b J, KeepsCriticalPoints e' →
            e' = e.toAddMonoidHom ∨ e' = -e.toAddMonoidHom := by
  obtain ⟨G, f, θ, h⟩ := a
  obtain ⟨G', f', θ', h'⟩ := b
  obtain rfl : G' = G := hm
  obtain rfl : f' = f := hp
  unfold FloerChain floerDifferential
  rw [AuxData.tame_eq ha, AuxData.tame_eq (a := ⟨G', f', θ', h'⟩) ha]
  by_cases hc : (criticalSet Γ.complement G' M f').Nonempty
  · obtain ⟨C, _, cls, σ₀, σ, ε, m, hO, hm⟩ := ha.exists_isCountedBy hc J
    obtain ⟨_, _, _, _, _, _, _, hO', -⟩ :=
      IsTame.exists_isCountedBy (a := ⟨G', f', θ', h'⟩) ha hc J
    exact exists_equiv_of_isOriented (fun x hx =>
      GaugeAnalysis.InstantonChain.posDef_of_isOrbifoldMetric h.2.2.1 hx) hO hm hO'
  · have h1 := subsingleton_chain (w := unitField G' J.toFun) (θ := θ) hc
    have h2 := subsingleton_chain (w := unitField G' J.toFun) (θ := θ') hc
    exact ⟨⟨⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _,
        fun _ _ => ⟨1, fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩,
          fun _ _ => .inl (AddMonoidHom.ext fun _ => Subsingleton.elim _ _)⟩

end SingularInstanton
