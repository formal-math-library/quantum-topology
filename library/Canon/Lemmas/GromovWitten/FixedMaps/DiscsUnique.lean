/-
Fixed stable maps without a closed part.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BareDiscs
import Canon.Lemmas.GromovWitten.FixedMaps.JoinSurjective

/-!
# Fixed maps without a closed part are unique

If a fixed map consists of the discs `t ↦ (t^(Q μ_j), t^(P μ_j), 0)` alone, with nodes and marked
points at their centres only, then it has genus `0` and degree `0` and is one disc with at most one
marked point or two discs with a node.

## Main results

* `GromovWitten.FixedMaps.BorderedMap.IsDiscPart.numbers_eq`
* `GromovWitten.FixedMaps.BorderedMap.IsDiscPart.toModuli_discs_eq`
-/

open BorderedRiemannSurface Canon.Models CayleyDisc Filter FloerTheory.BorderedNice Set
open SkeinsOnBranes StableMappingClass.Moduli Topology
open scoped ContDiff Manifold

attribute [local instance] RiemannSphereOnePoint.sphereChartedSpace
  RiemannSphereOnePoint.sphere_isManifold RiemannSphereOnePoint.sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.BorderedMap

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ} {ε : ℝ}

section

variable {u : BorderedMap P Q ε g n d μ}
  {E : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.curve.bordered}

/-- Without a closed part all special points are centres of discs. -/
theorem IsDiscPart.exists_special (hE : u.IsDiscPart E) [IsEmpty u.curve.closed] :
    ∃ τ : (Fin u.curve.nodes × Bool) ⊕ Fin n → Fin h, Function.Injective τ ∧
      ∀ p, Sum.elim u.curve.branch u.curve.mark p = .inr (E (discCentre (τ p))) := by
  have h1 (p) : ∃ j, Sum.elim u.curve.branch u.curve.mark p = .inr (E (discCentre j)) := by
    rcases h2 : Sum.elim u.curve.branch u.curve.mark p with x | q
    · exact isEmptyElim x
    · obtain ⟨j, hj⟩ := hE.exists_centre (E.symm q) (by
        rw [E.apply_symm_apply, ← h2]
        exact ⟨p, rfl⟩)
      exact ⟨j, by rw [← hj, E.apply_symm_apply]⟩
  choose τ hτ using h1
  exact ⟨τ, fun p q hpq => u.curve.injective_special ((hτ p).trans (hpq ▸ (hτ q).symm)), hτ⟩

/-- A map without a closed part consists of one or two discs. -/
theorem IsDiscPart.numbers_eq (hE : u.IsDiscPart E) [IsEmpty u.curve.closed] :
    g = 0 ∧ d = 0 ∧ 0 < h ∧ h + n ≤ 2 ∧ u.curve.nodes = h - 1 := by
  obtain ⟨τ, hτ, -⟩ := hE.exists_special
  have h1 := Fintype.card_le_of_injective τ hτ
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  have : IsEmpty (ConnectedComponents u.curve.closed) :=
    Function.Surjective.isEmpty ConnectedComponents.surjective_coe
  obtain ⟨h2, h3⟩ := finsum_genus_sum_discFamily
    ((Homeomorph.refl u.curve.closed).sumCongr E.toHomeomorph)
  have h4 := u.genus_eq
  rw [h2, h3, finsum_of_isEmpty, Nat.card_of_isEmpty] at h4
  have h5 : 0 < h := by
    obtain ⟨⟨x | q⟩⟩ := u.connected.toNonempty
    · exact isEmptyElim x
    · exact (E.symm q).1.pos
  have h6 : d = 0 := by
    have h7 : ∀ᶠ q in 𝓝[≠] OnePoint.infty, q ≠ ((0 : ℂ) : OnePoint ℂ) :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (OnePoint.infty_ne_coe (0 : ℂ)))
    obtain ⟨q, hq, hq0⟩ := (u.degree.and h7).exists
    rw [← hq, show u.base ⁻¹' {q} = ∅ from ?_, ncard_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro (x | r) hr
    · exact isEmptyElim x
    · have h8 := hE.base (E.symm r)
      rw [E.apply_symm_apply] at h8
      exact hq0 (hr.symm.trans h8)
  omega

end

/-- **A map without a closed part is unique.** -/
theorem IsDiscPart.toModuli_discs_eq {u : BorderedMap P Q ε 0 n 0 μ}
    {E : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.curve.bordered} (hE : u.IsDiscPart E)
    [IsEmpty u.curve.closed] (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (h0 : 0 < h)
    (hn : h + n ≤ 2) : (discs ε hP hQ hμ h0 hn).toModuli = u.toModuli := by
  obtain ⟨τ, hτ, hτ'⟩ := hE.exists_special
  obtain ⟨-, -, -, -, hN⟩ := hE.numbers_eq
  have : IsEmpty (discs ε hP hQ hμ h0 hn).curve.closed := inferInstanceAs (IsEmpty Empty)
  refine toModuli_eq_iff.2 ⟨{
    toEquiv := .equivOfIsEmpty _ _
    mdifferentiable_toFun := fun x => isEmptyElim x
    mdifferentiable_invFun := fun x => isEmptyElim x }, E, hE.isBiholomorphism, ?_, fun i => ?_,
      hE.image_loop, ?_⟩
  · have h1 (l : Fin u.curve.nodes) (k : Fin (h - 1)) :
        s((u.curve.node l).1, (u.curve.node l).2) = s(.inr (E (discCentre ⟨k, by omega⟩)),
          .inr (E (discCentre ⟨k + 1, by omega⟩))) := by
      have h2 : u.curve.branch (l, false) = .inr (E (discCentre (τ (.inl (l, false))))) :=
        hτ' (.inl (l, false))
      have h3 : u.curve.branch (l, true) = .inr (E (discCentre (τ (.inl (l, true))))) :=
        hτ' (.inl (l, true))
      have h4 : (τ (.inl (l, false))).1 ≠ (τ (.inl (l, true))).1 :=
        Fin.val_injective.ne (hτ.ne (by simp))
      refine (congrArg₂ (fun a b => s(a, b)) h2 h3).trans ?_
      obtain ⟨h5, h6⟩ | ⟨h5, h6⟩ : (τ (.inl (l, false))).1 = k ∧ (τ (.inl (l, true))).1 = k + 1 ∨
          (τ (.inl (l, false))).1 = k + 1 ∧ (τ (.inl (l, true))).1 = k := by omega
      · rw [show τ (.inl (l, false)) = ⟨k, _⟩ from Fin.ext h5,
          show τ (.inl (l, true)) = ⟨k + 1, _⟩ from Fin.ext h6]
      · rw [show τ (.inl (l, false)) = ⟨k + 1, _⟩ from Fin.ext h5,
          show τ (.inl (l, true)) = ⟨k, _⟩ from Fin.ext h6, Sym2.eq_swap]
    ext z
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k.cast hN.symm, h1 _ k⟩
    · rintro ⟨l, rfl⟩
      exact ⟨_, ⟨l.cast hN, rfl⟩, (h1 l (l.cast hN)).symm⟩
  · refine Eq.trans ?_ (hτ' (.inr i)).symm
    have h1 : τ (.inr i) = ⟨i, by omega⟩ := Fin.ext (by have := i.2; omega)
    rw [h1]
    rfl
  · rintro (x | p)
    · exact isEmptyElim x
    · exact ⟨hE.coord p, hE.base p⟩

end GromovWitten.FixedMaps.BorderedMap
