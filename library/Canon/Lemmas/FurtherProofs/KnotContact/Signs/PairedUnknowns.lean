/-
The linearised equation of a disc with unknowns that come in pairs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Elimination
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramedSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PairOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarSign

/-!
# Unknowns in pairs

Near a building the linearised equation of a disc is taken with two unknowns for each puncture of
each disc of the building.  They are those at the punctures of the disc, and two more for each place
where the building breaks.

## Main results

* `KnotContact.FramedTarget.HasSign.eq_of_pairs`: the sign for such unknowns.
* `KnotContact.FramedTarget.HasSign.isRegular_of_pairs`: the equation is onto with these unknowns.

Role: lemma.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

variable {F : FramedTarget} {K m N M U : ℕ} {x : Fin K → ℝ} {u : ℂ → Phase} {r : Vec}
  {top : EndOperator} {E : Fin K → EndOperator} {s : Fin K → Vec} {v : Fin N → ℂ → Vec}
  {σ σ₁ : ℤˣ} {B : Type*}

variable {e : B × Fin 2 ≃ Fin U} {Θ : B → Fin 2 → ℂ → Vec} {φ : Fin U → ℂ → Vec}
  (hφ : ∀ b ε, φ (e (b, ε)) = dbarOperator x (F.potential u) (Θ b ε))

include hφ

/-- **The sign of a disc** is that for unknowns in pairs, up to the sign of a determinant. -/
theorem HasSign.eq_of_pairs [Fintype B] (π : Fin K ⊕ Fin m ≃ B)
    (h : F.HasSign x u r v top E σ) (hP : (F.problem x u r).HasIndex N)
    (htop : top.IsCap r) (hE : ∀ l, (E l).IsCap (s l)) (hends : (F.problem x u r).HasEnds top E)
    (hs : ∀ a, ContDiffOn ℝ ∞ (F.endVariation x u a) (puncturedHalf x))
    (hv : ∀ i, F.IsSolution x u r (v i))
    (he : ∀ b, Even (e (b, 0) : ℕ) ∧ (e (b, 1) : ℕ) = e (b, 0) + 1)
    (hΘ : ∀ l ε, Θ (π (.inl l)) ε - F.endVariation x u (finProdFinEquiv (l, ε)) ∈
      (F.problem x u r).sections)
    (hΘ' : ∀ i ε, ∃ c : Fin (K * 2) → ℝ, Θ (π (.inr i)) ε - ∑ a, c a • F.endVariation x u a ∈
      (F.problem x u r).sections) (hM : M = N + m * 2) {Q : Fin M → (ℂ → Vec) → ℝ}
    (hQ : ∀ i l ε, Q i (Θ (π (.inl l)) ε) = 0) :
    let P : DiscProblem := { F.problem x u r with unknowns := U, image := φ }
    P.HasEnds top E → P.IsFramedBy Q → P.HasSign top E Q σ₁ →
    let A := Matrix.of fun i a => Q i (Fin.append v
      (fun b => Θ (π (.inr b.divNat)) b.modNat) (Fin.cast hM a))
    A.det ≠ 0 ∧ ∀ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) * A.det → σ₁ = σ * τ := by
  intro P' hends' hQ' h'
  subst hM
  let ζ (b : Fin (K * 2)) : ℂ → Vec := Θ (π (.inl b.divNat)) b.modNat
  let η (b : Fin (m * 2)) : ℂ → Vec := Θ (π (.inr b.divNat)) b.modNat
  let P : DiscProblem := { F.problem x u r with
    unknowns := K * 2 + m * 2
    image := fun a => dbarOperator x (F.potential u) (Fin.append ζ η a) }
  let e₀ : (Fin K ⊕ Fin m) × Fin 2 ≃ Fin (K * 2 + m * 2) := (Equiv.sumProdDistrib _ _ _).trans
    ((finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv)
  let e' : (Fin K ⊕ Fin m) × Fin 2 ≃ Fin U := (π.prodCongr (.refl _)).trans e
  have himg (y) : P.image (e₀ y) = φ (e' y) := by
    obtain ⟨i, ε⟩ := y
    refine (congrArg (dbarOperator x (F.potential u)) ?_).trans (hφ _ _).symm
    have h2 : ∀ {n : ℕ} (i : Fin n), (finProdFinEquiv (i, ε)).divNat = i ∧
        (finProdFinEquiv (i, ε)).modNat = ε := fun i =>
      Prod.mk.inj (finProdFinEquiv.symm_apply_apply (i, ε))
    obtain l | i := i
    · change Fin.append ζ η (Fin.castAdd _ (finProdFinEquiv (l, ε))) = _
      simp only [Fin.append_left, ζ, (h2 l).1, (h2 l).2]
      rfl
    · change Fin.append ζ η (Fin.natAdd _ (finProdFinEquiv (i, ε))) = _
      simp only [Fin.append_right, η, (h2 i).1, (h2 i).2]
      rfl
  obtain ⟨h1, h1'⟩ : P.IsFramedBy Q ∧ P.HasSign top E Q σ₁ := by
    refine DiscProblem.HasSign.of_pairs hQ' h' (e := e') (e' := e₀) (fun i => he _) (fun i => ?_)
      himg
    obtain l | i := i
    · change Even (0 + 2 * (l : ℕ)) ∧ 1 + 2 * (l : ℕ) = 0 + 2 * l + 1
      simp [add_comm]
    · change Even (K * 2 + (0 + 2 * (i : ℕ))) ∧ K * 2 + (1 + 2 * (i : ℕ)) = K * 2 + (0 + 2 * i) + 1
      exact ⟨by simp [Nat.even_add], by ring⟩
  have h2 (b : Fin (K * 2)) : ζ b - F.endVariation x u b ∈ (F.problem x u r).sections := by
    have h3 := hΘ b.divNat b.modNat
    have h4 : finProdFinEquiv (b.divNat, b.modNat) = b := finProdFinEquiv.apply_symm_apply b
    rwa [h4] at h3
  have h3 : P.HasEnds top E := by
    obtain ⟨δ, hδ, h4⟩ := hends'.image_eq_zero
    refine ⟨hends.contDiffOn_frame, hends.totallyReal, hends.top, hends.hasEnd, δ, hδ,
      fun a z hz => ?_⟩
    obtain ⟨y, rfl⟩ := e₀.surjective a
    rw [himg]
    exact h4 _ z hz
  obtain ⟨hrad, -, Φ, T, d, hΦ, hT, -⟩ := id hP
  have h4 : P.HasIndex _ := ⟨hrad, h1.1, Φ, T, d, { hΦ with }, hT, rfl⟩
  refine ⟨h.det_ne_zero hs hv h2 (fun b => hΘ' _ _) (fun i b => hQ i _ _) h1, fun τ hτ => ?_⟩
  exact (DiscProblem.existsUnique_hasSign h4 htop hE h3 h1 (h1'.add_eq h4 htop hE h3 h1)).unique h1'
    (h.addUnknowns hP htop hE hends hs hv h2 (fun b => hΘ' _ _) (fun i b => hQ i _ _) h3 h1 hτ)

/-- The linearised equation of a signed disc is onto with these unknowns. -/
theorem HasSign.isRegular_of_pairs (h : F.HasSign x u r v top E σ)
    (hs : ∀ a, ContDiffOn ℝ ∞ (F.endVariation x u a) (puncturedHalf x)) (π : Fin K → B)
    (hΘ : ∀ l ε, Θ (π l) ε - F.endVariation x u (finProdFinEquiv (l, ε)) ∈
      (F.problem x u r).sections) :
    ({ F.problem x u r with unknowns := U, image := φ } : DiscProblem).IsRegular := by
  obtain ⟨Q, -, hQ, -⟩ := h.1
  have h1 : (F.problem x u r).IsRegular := fun f hf => by
    obtain ⟨⟨ξ, v⟩, ⟨h2, h3⟩, -⟩ := hQ.2.2.2.2 f hf 0
    exact ⟨ξ, h2, v, (Prod.mk.inj h3).1⟩
  let ζ (b : Fin (K * 2)) : ℂ → Vec := Θ (π b.divNat) b.modNat
  have h2 (b : Fin (K * 2)) : ζ b - F.endVariation x u b ∈ (F.problem x u r).sections := by
    have h3 := hΘ b.divNat b.modNat
    have h4 : finProdFinEquiv (b.divNat, b.modNat) = b := finProdFinEquiv.apply_symm_apply b
    rwa [h4] at h3
  have h3 := h1.of_image h2 (φ := fun b => dbarOperator x (F.potential u) (ζ b)) fun b => by
    have h4 := dbarOperator_add (B := F.potential u) (hs b) (h2 b).2.1
    rwa [add_sub_cancel] at h4
  intro f hf
  obtain ⟨ξ, hξ, (v : Fin (K * 2) → ℝ), h4⟩ := h3 f hf
  let g (b : Fin (K * 2)) : Fin U := e (π b.divNat, b.modNat)
  refine ⟨ξ, hξ, fun a : Fin U => ∑ b with g b = a, v b, ?_⟩
  rw [← h4]
  refine congrArg (DiscProblem.operator _ ξ + ·) ?_
  have h5 (b : Fin (K * 2)) : φ (g b) = dbarOperator x (F.potential u) (ζ b) := hφ _ _
  have h6 : ∑ a, (∑ b with g b = a, v b) • φ a = ∑ b, v b • φ (g b) := by
    rw [← Finset.sum_fiberwise Finset.univ g]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_smul.trans
      (Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2])
  exact h6.trans (Finset.sum_congr rfl fun b _ => congrArg (v b • ·) (h5 b))

end KnotContact.FramedTarget

end
