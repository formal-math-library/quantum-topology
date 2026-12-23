/-
Points in general position for finitely many spaces of sections.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Basic

/-!
# Points in general position

Off the marked orbit there are arbitrarily many points in different orbits at which given spaces of
sections with a pole have values of the largest dimension.

## Main results

* `LaszloTheta.mulVec_mem_polarSections`: maps of bundles act on sections.
* `LaszloTheta.exists_inDifferentOrbits`: points in different orbits.
* `LaszloTheta.IsGoodDegree.exists_points`: points in general position.
-/

noncomputable section

open Module FlatConnection UpperHalfPlane QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloTheta

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {N n : ℕ}

/-- A map between flat bundles takes sections with a pole to such sections. -/
theorem mulVec_mem_polarSections {M M' : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
    {R' : Fin g × Fin 2 → Matrix (Fin M') (Fin M') ℂ} {A : Matrix (Fin M') (Fin M) ℂ}
    (hA : ∀ x, R' x * A = A * R x) {f : ℂ → Fin M → ℂ} (hf : f ∈ polarSections h R n) :
    (fun z => A.mulVec (f z)) ∈ polarSections h R' n := by
  obtain ⟨h1, h2, h3, b, hb, hfb⟩ := hf
  refine ⟨fun i => ?_, fun x z hz => ?_, fun z hz => ?_, fun s => A.mulVec (b s), ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableOn.fun_sum fun j _ => (h1 j).const_mul _
  · beta_reduce
    rw [h2 x z hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hA]
  · beta_reduce
    rw [h3 z hz, Matrix.mulVec_zero]
  · exact (A.mulVecLin.toContinuousLinearMap.analyticAt _).comp hb
  · filter_upwards [hfb] with s hs
    rw [← hs, Matrix.mulVec_smul]

/-- There are arbitrarily many points in different orbits off the marked one. -/
theorem exists_inDifferentOrbits (h : SurfaceGroupExtension g →* SL(2, ℝ)) (q : ℕ) :
    ∃ x : Fin q → ℍ, InDifferentOrbits h x := by
  have : Countable (SurfaceGroupExtension g) := (QuotientGroup.mk_surjective).countable
  have : Countable h.range := Set.countable_range h
  have : Uncountable ℍ := Function.Surjective.uncountable (f := UpperHalfPlane.re) fun t =>
    ⟨⟨t + Complex.I, by simp⟩, by simp [UpperHalfPlane.re]⟩
  let Q := MulAction.orbitRel.Quotient h.range ℍ
  have hinf : Infinite Q := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hc : (⋃ c : Q, (Quotient.mk'' ⁻¹' {c} : Set ℍ)).Countable :=
      Set.countable_iUnion fun c => by
        induction c using Quotient.inductionOn' with
        | h z =>
          refine (Set.countable_range fun a : h.range => a • z).mono fun w hw => ?_
          exact MulAction.orbitRel_apply.1 (Quotient.exact hw)
    refine not_countable (α := ℍ) (Set.countable_univ_iff.1 (hc.mono fun z _ => ?_))
    exact Set.mem_iUnion.2 ⟨_, rfl⟩
  have hinf' : ({Quotient.mk'' UpperHalfPlane.I}ᶜ : Set Q).Infinite :=
    (Set.finite_singleton _).infinite_compl
  have := hinf'.to_subtype
  let e := (Function.Embedding.trans Fin.valEmbedding
    (Infinite.natEmbedding ({Quotient.mk'' UpperHalfPlane.I}ᶜ : Set Q)) : Fin q ↪ _)
  have horbit : ∀ (y : SurfaceGroupExtension g) (z : ℍ),
      (Quotient.mk'' (h y • z) : Q) = Quotient.mk'' z := fun y z =>
    Quotient.sound' ⟨⟨h y, y, rfl⟩, rfl⟩
  refine ⟨fun i => (e i).1.out, fun i hi => (e i).2 ?_, fun i j y hy =>
    e.injective (Subtype.ext ?_)⟩
  · obtain ⟨y, hy⟩ := hi
    have hy' : h y • UpperHalfPlane.I = (e i).1.out := UpperHalfPlane.ext hy
    exact (Quotient.out_eq' (e i).1).symm.trans
      ((congrArg (Quotient.mk'' : ℍ → Q) hy'.symm).trans (horbit y _))
  · exact (Quotient.out_eq' (e i).1).symm.trans ((horbit y _).symm.trans
      ((congrArg (Quotient.mk'' : ℍ → Q) hy).trans (Quotient.out_eq' (e j).1)))

/-- Part of a family of points in different orbits. -/
theorem InDifferentOrbits.comp {ι κ : Type*} {x : ι → ℍ} (hx : InDifferentOrbits h x)
    {e : κ → ι} (he : Function.Injective e) : InDifferentOrbits h (x ∘ e) :=
  ⟨fun i => hx.1 (e i), fun _ _ y hy => he (hx.2 _ _ y hy)⟩

/-- The dimension of the space of the values at a point. -/
def valueRank {M : ℕ} (S : Submodule ℂ (ℂ → Fin M → ℂ)) (z : ℂ) : ℕ :=
  finrank ℂ (S.map (LinearMap.proj z))

/-- The zero section has no values but zero. -/
theorem valueRank_bot {M : ℕ} (z : ℂ) : valueRank (⊥ : Submodule ℂ (ℂ → Fin M → ℂ)) z = 0 := by
  rw [valueRank, Submodule.map_bot, finrank_bot]

/-- **Points in general position**: the values there of the sections of finitely many irreducible
unitary bundles form spaces of the largest dimension. -/
theorem IsGoodDegree.exists_points (hn : IsGoodDegree h N n) (q : ℕ) {J : Type*} [Finite J]
    {M : J → ℕ} (hM : ∀ j, M j ≤ N) {R : ∀ j, Fin g × Fin 2 → Matrix (Fin (M j)) (Fin (M j)) ℂ}
    (hR : ∀ j x, R j x ∈ Matrix.unitaryGroup (Fin (M j)) ℂ)
    (hirr : ∀ j, IsIrreducibleSystem (R j)) :
    ∃ x : Fin q → ℍ, InDifferentOrbits h x ∧ ∀ j i z,
      valueRank (polarSections h (R j) n) z ≤ valueRank (polarSections h (R j) n) (x i) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨x, hx⟩ := exists_inDifferentOrbits h (q + Fintype.card J * (N * n))
  let A : J → Finset (Fin (q + Fintype.card J * (N * n))) := fun j => {i | ∃ z,
    valueRank (polarSections h (R j) n) (x i) < valueRank (polarSections h (R j) n) z}
  have hA : ∀ j, (A j).card ≤ N * n := fun j => by
    rcases eq_or_ne (polarSections h (R j) n) ⊥ with hbot | hbot
    · have h0 : A j = ∅ := Finset.filter_eq_empty_iff.2 fun i _ => by
        simp only [hbot, valueRank_bot, lt_irrefl, exists_false, not_false_eq_true]
      simp [h0]
    · obtain ⟨k, hk, -, -, hle, hcard⟩ := hn.exists_rank (hM j) (hR j) (hirr j) _ le_rfl hbot
      rw [← Nat.card_eq_finsetCard]
      refine (Nat.card_mono (Set.toFinite _) fun i hi => ?_).trans
        ((hcard hx).trans (Nat.mul_le_mul_right n (hk.trans (hM j))))
      obtain ⟨z, hz⟩ := (Finset.mem_filter.1 hi).2
      exact hz.trans_le (hle z)
  have hU : (Finset.univ.biUnion A).card ≤ Fintype.card J * (N * n) :=
    Finset.card_biUnion_le_card_mul _ _ _ fun j _ => hA j
  have hG : q ≤ ((Finset.univ.biUnion A)ᶜ).card := by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.le_sub_of_add_le (Nat.add_le_add le_rfl hU)
  refine ⟨x ∘ Finset.orderEmbOfCardLe _ hG, hx.comp (Finset.orderEmbOfCardLe _ hG).injective,
    fun j i z => not_lt.1 fun hlt => ?_⟩
  refine Finset.mem_compl.1 (Finset.orderEmbOfCardLe_mem _ hG i) ?_
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_filter.2
    ⟨Finset.mem_univ _, z, hlt⟩⟩

end LaszloTheta
