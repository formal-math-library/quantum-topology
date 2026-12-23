/-
The steps of weak resolution.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpSmooth
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.BlowUpStage
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.CentreVariety
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Drop
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Length

/-!
# The steps of weak resolution

If the equations of a stage have a common zero, then on the weighted blow-up of their centre they
are less singular.  As the weights of the centres cannot increase for ever, statements about stages
can be proved by induction.

## Main results

* `FurtherNotions.WeightFiltration.Stage.exists_blowUp`: the step.
* `FurtherNotions.WeightFiltration.Stage.induction`: induction on the singularities of the equations.
* `FurtherNotions.WeightFiltration.Stage.exists_cover`: the zeros of the equations of a stage are
  covered by smooth varieties.
-/

open LaurentPolynomial

namespace FurtherNotions.WeightFiltration

attribute [local instance] RingHom.ker_isPrime

namespace Stage

variable {κ : Type} {d : ℕ}

/-- **The weighted blow-up of the centre.**  If the equations of a stage have a common zero, then
there is a weighted blow-up on which they are less singular.  The functions that are divided by
powers of `T` have even weights and vanish at zeros of the equations, which form a smooth variety;
the differential of `T` is nowhere zero. -/
theorem exists_blowUp {X : Stage κ d} (hX : X.zeros.Nonempty) :
    ∃ (G : Finset (X.ring × ℕ)) (hG : ∀ p ∈ G, 0 < p.2) (χ : G → Fin X.rank → ℤ)
      (hχ : ∀ p : G, p.1.1 ∈ X.weightSpace (χ p)) (N : ℕ)
      (hchart : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
        ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
        (∃ p : G, ψ (X.blowUpCoord G (.inr (some p))) ≠ 0) →
          ∃ n ≤ X.rank + 1 + d, ∃ x : Fin n → blowUpRing (G : Set (X.ring × ℕ)), IsChart ψ x),
      (∀ p ∈ G, Even p.2) ∧
      (∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
        ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
          ∃ D : Derivation ℂ (blowUpRing (G : Set (X.ring × ℕ))) _,
            ψ (D (X.blowUpCoord G (.inr none))) ≠ 0) ∧
      (∀ h ∈ X.eqs, C h * T (-N) ∈ blowUpRing (G : Set (X.ring × ℕ))) ∧
      (∀ φ ∈ X.points, (∀ p ∈ G, φ p.1 = 0) → φ ∈ X.zeros) ∧
      (∃ Y : Stage κ d, Y.pointImage =
        (fun φ k => φ (X.coord (X.base k))) '' {φ ∈ X.points | ∀ p ∈ G, φ p.1 = 0}) ∧
      ∃ v ∈ X.weights, ∀ v' ∈ (X.blowUp G hG χ hχ N hchart).weights, v < v' := by
  obtain ⟨v, I, hI, hact⟩ := exists_isGlobalCentre hX
  obtain ⟨N, hN, G, hG, hGv⟩ := exists_finset_generators hact (L := 1 :: v)
    (List.forall_mem_cons.2 ⟨one_pos, fun w => hI.pos⟩)
  obtain ⟨m, hm, hGm⟩ := hGv 1 List.mem_cons_self
  obtain rfl : m = N := by exact_mod_cast hm.trans (mul_one _)
  choose χ hχ using fun p : G => (hG p p.2).2.2.2
  have hGI : ∀ p ∈ (G : Set (X.ring × ℕ)), 0 < p.2 ∧ p.1 ∈ I (p.2 / m) :=
    fun p hp => ⟨(hG p hp).1, (hG p hp).2.2.1⟩
  have hsmooth : ∀ ψ : blowUpRing (G : Set (X.ring × ℕ)) →ₐ[ℂ] ℂ,
      ψ.comp (IsScalarTower.toAlgHom ℂ X.ring _) ∈ X.points →
      (∃ n ≤ X.rank + 1 + d, ∃ x : Fin n → blowUpRing (G : Set (X.ring × ℕ)), IsChart ψ x) ∧
        ∃ D : Derivation ℂ (blowUpRing (G : Set (X.ring × ℕ))) _,
          ψ (D (X.blowUpCoord G (.inr none))) ≠ 0 := fun ψ hψ => by
    obtain ⟨n, hn, x, hx⟩ := X.exists_isChart _ hψ
    obtain ⟨⟨n', hn', h⟩, hD⟩ := hI.exists_isChart hN G.finite_toSet hGI hGv hψ hx
    exact ⟨⟨n', hn'.trans (by simpa [add_right_comm] using hn), h⟩, hD⟩
  have heqs : ∀ h ∈ X.eqs, C h * T (-m) ∈ blowUpRing (G : Set (X.ring × ℕ)) := fun h hh =>
    C_mul_T_mem_of_mem_span (hGm ▸ hI.mem (1, h) ⟨rfl, hh⟩)
  have hcentre : {φ ∈ X.points | ∀ p ∈ G, φ p.1 = 0} = {φ ∈ X.points | ∀ a ∈ I 1, φ a = 0} := by
    refine subset_antisymm (fun φ hφ => ⟨hφ.1, fun a ha => ?_⟩) fun φ hφ =>
      ⟨hφ.1, fun p hp => hI.apply_eq_zero hφ.1 hφ.2
        (div_pos (Nat.cast_pos.2 (hG p hp).1) (Nat.cast_pos.2 hN)) (hGI p hp).2⟩
    rw [← hGm] at ha
    exact (Ideal.span_le (I := RingHom.ker φ)).2 (fun g hg => hφ.2 (g, m) hg) ha
  refine ⟨G, fun p hp => (hG p hp).1, χ, hχ, m, fun ψ hψ _ => (hsmooth ψ hψ).1,
    fun p hp => (hG p hp).2.1, fun ψ hψ => (hsmooth ψ hψ).2, heqs,
    fun φ hφ h => mem_zeros_of_isGlobalCentre hI hφ (hcentre.le ⟨hφ, h⟩).2,
    hcentre ▸ exists_centre hI hact, v, mem_weights_of_isGlobalCentre hI, fun v' hv' => ?_⟩
  obtain ⟨ψ, hψ, l, hl, hlψ, rfl⟩ := hv'
  obtain ⟨hψX, ⟨p, hp⟩, -⟩ := (mem_zeros_blowUp _).1 hψ
  refine hI.lt_of_isCentre_blowUp (fun p => pos_of_mem_weightedEqs)
    (fun φ => exists_isCentreNear) hN hGI (fun w hw => (hGv w hw).imp fun _ h => ⟨h.1, h.2.ge⟩)
    (fun a => rfl) hψX ⟨p.1, p.2, hp⟩ (fun p hp => ?_) hl hlψ
  exact ⟨m, by rw [hp.1, mul_one], ⟨_, heqs p.2 hp.2⟩,
    ⟨hp.1, Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨p.2, hp.2, rfl⟩)⟩, rfl⟩

/-- **Induction on the singularities of the equations**: a statement holds for all stages if it
holds for a stage as soon as it holds for those on which the equations are everywhere less singular
than they are somewhere on the given one. -/
theorem induction {P : Stage κ d → Prop} (h : ∀ X : Stage κ d,
    (∀ X' : Stage κ d, (∃ v ∈ X.weights, ∀ v' ∈ X'.weights, v < v') → P X') → P X)
    (X : Stage κ d) : P X := by
  have hmem : ∀ (X : Stage κ d), ∀ v ∈ X.weights, v ∈ {v | IsWeightList {1} v ∧ v.length ≤ d} :=
    fun X v hv => ⟨isWeightList_of_mem_weights hv, length_le_of_mem_weights hv⟩
  have key : ∀ v ∈ {v | IsWeightList {1} v ∧ v.length ≤ d}, ∀ X : Stage κ d,
      (∀ v' ∈ X.weights, v < v') → P X := fun v hv => Set.WellFoundedOn.induction
    (wellFoundedOn_isWeightList (Set.finite_singleton 1) d)
    (P := fun v => ∀ X : Stage κ d, (∀ v' ∈ X.weights, v < v') → P X) hv
    fun v _ ih X hX => h X fun X' ⟨w, hw, hX'⟩ => ih w (hmem X w hw) (hX w hw) X' hX'
  exact h X fun X' ⟨v, hv, hX'⟩ => key v (hmem X v hv) X' hX'

/-- The image of the zeros of the equations of a stage is covered by the images of finitely many
smooth varieties. -/
theorem exists_cover (X : Stage κ d) :
    ∃ L : List (Stage κ d), X.image = {p | ∃ Y ∈ L, p ∈ Y.pointImage} := by
  induction X using induction with
  | h X ih =>
    by_cases hX : X.zeros.Nonempty
    · obtain ⟨G, hG, χ, hχ, N, hchart, -, -, heqs, hzeros, ⟨Y, hY⟩, hlt⟩ := exists_blowUp hX
      obtain ⟨L, hL⟩ := ih _ hlt
      have hcentre : {φ ∈ X.zeros | ∀ p ∈ G, φ p.1 = 0} =
          {φ ∈ X.points | ∀ p ∈ G, φ p.1 = 0} :=
        subset_antisymm (fun φ hφ => ⟨hφ.1.1, hφ.2⟩) fun φ hφ => ⟨hzeros φ hφ.1 hφ.2, hφ.2⟩
      refine ⟨Y :: L, ?_⟩
      rw [image_blowUp (hG := hG) (hχ := hχ) hchart heqs, hcentre, ← hY, hL]
      ext p
      simp
    · exact ⟨[], by simp [image, Set.not_nonempty_iff_eq_empty.1 hX]⟩

end Stage

end FurtherNotions.WeightFiltration
