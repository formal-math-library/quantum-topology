/-
Small changes of a choice with regular discs.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.GenusZero

/-!
# Small changes of the complex structure and of the path

Near a choice of a complex structure and a path with regular discs, for the `C^∞` topology, all
choices have regular discs and are joined to it by a smooth path of such choices.

## Main result

* `FurtherNotions.eventually_areJoinedByRegularChoices`: the choices near a regular one.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {p q : StructurePair D} {J : D.StructurePath}
  {K : E.StructurePath}

/-- The regular choice `c` is read by the pair `p` through the identities `h` and `F` of points and
tuples, the paths over the unit interval. -/
def IsReadBy (s : Manifold.VectorFieldClass (𝓡 3) X.carrier) (p : StructurePair D)
    (c : (C : AnalyticDiagram X.orientation) × C.StructurePath) (h : D.Surface ≃ₜ c.1.Surface)
    (F : D.SymProduct → c.1.SymProduct) : Prop :=
  (AgreeUpToStructure D c.1 h F ∧
    IsNearlySymmetricPathFor SymmetricProductSpace.mk c.1.nearDiagonal c.1.metric c.2 ∧
    HasRegularLowDiscs (range ∘ c.1.lower) (range ∘ c.1.upper)
      (Subtype.val '' c.1.spinGenerators s) c.2) ∧
  (∀ x v, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x (p.1 x v) =
    Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v)) ∧
  ∀ r ∈ Icc (0 : ℝ) 1, ∀ (x : distinctTuples D) v,
    mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (c.1.genus + 1 - 1) → ℂ) F x (p.2 r x v) =
      c.2 r (F x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (c.1.genus + 1 - 1) → ℂ) F x v)

/-- A regular choice is read by the pairs that agree with its own. -/
theorem exists_isReadBy (hp : AgreePairs p q) (hq : IsChoice D q E K)
    (hK : HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K) :
    ∃ (h : D.Surface ≃ₜ E.Surface) (F : D.SymProduct → E.SymProduct), IsReadBy s p ⟨E, K⟩ h F := by
  obtain ⟨hL, i, F, hA, h1, h2⟩ := hq
  exact ⟨i, F, ⟨hA, hL, hK⟩, fun x v => hp.1 ▸ h1 x v, fun r hr x v => hp.2 r hr ▸ h2 r x v⟩

/-- **Joined choices** are joined by a smooth path of choices with regular discs. -/
theorem AreJoined.areJoinedByRegularChoices (hadm : D.IsAdmissibleFor Flavour.minus s)
    (h : AreJoined s p q) (hp : IsChoice D p D J) (hq : IsChoice D q E K)
    (hJ : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper)
      (Subtype.val '' D.spinGenerators s) J)
    (hK : HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K) : AreJoinedByRegularChoices s D J E K := by
  obtain ⟨P, hP, h0, h1, hc⟩ := h
  have key : ∀ t : ℝ, ∃ (c : (C : AnalyticDiagram X.orientation) × C.StructurePath)
      (h : D.Surface ≃ₜ c.1.Surface) (F : D.SymProduct → c.1.SymProduct),
      (t = 0 → c = ⟨D, J⟩) ∧ (t = 1 → c = ⟨E, K⟩) ∧
        (t ∈ Icc (0 : ℝ) 1 → IsReadBy s (P t) c h F) := fun t => by
    by_cases ht0 : t = 0
    · subst ht0
      obtain ⟨h, F, hF⟩ := exists_isReadBy h0 hp hJ
      exact ⟨_, h, F, fun _ => rfl, fun h => (zero_ne_one h).elim, fun _ => hF⟩
    by_cases ht1 : t = 1
    · subst ht1
      obtain ⟨h, F, hF⟩ := exists_isReadBy h1 hq hK
      exact ⟨_, h, F, fun h => (one_ne_zero h).elim, fun _ => rfl, fun _ => hF⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨C, L, hC, hL⟩ := hc t ht
      obtain ⟨h, F, hF⟩ := exists_isReadBy (p := P t) ⟨rfl, fun _ _ => rfl⟩ hC hL
      exact ⟨⟨C, L⟩, h, F, fun h => (ht0 h).elim, fun h => (ht1 h).elim, fun _ => hF⟩
    · exact ⟨⟨D, J⟩, .refl _, id, fun h => (ht0 h).elim, fun h => (ht1 h).elim,
        fun h => (ht h).elim⟩
  choose c h F hc0 hc1 hcI using key
  refine ⟨hadm, fun t => (c t).1, fun t => (c t).2, h, F, hc0 0 rfl, hc1 1 rfl,
    fun t ht => (hcI t ht).1, fun t ht => isLocalDiffeomorph_of_agree (hcI t ht).1.1,
    dependsSmoothly_of_carried hP.1 fun t ht x _ v => (hcI t ht).2.1 x v, ?_⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : distinctTuples D, IsLocalDiffeomorphAt
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((c t).1.genus + 1 - 1) → ℂ) ∞ (F t) x.1 :=
    fun t ht x =>
      (isLocalDiffeomorphAt_of_agree (hcI t ht).1.1 ((coe_distinctTuples D).le x.2)).2
  refine .of_forall (fun q hq x hx => ((hd q.1 hq.1 ⟨x, (coe_distinctTuples D).ge hx⟩
    ).mfderivToContinuousLinearEquiv (by simp)).injective) fun x₀ hx₀ => ?_
  let val : distinctTuples D → D.SymProduct := Subtype.val
  have hv : IsLocalDiffeomorph 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞
    val := Manifold.isLocalDiffeomorph_subtype_val _
  have hm : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ x : distinctTuples D,
      mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((c q.1).1.genus + 1 - 1) → ℂ)
        (F q.1 ∘ val) x =
      mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((c q.1).1.genus + 1 - 1) → ℂ)
        (F q.1) x := fun q hq x => by
    rw [mfderiv_comp x ((hd q.1 hq.1 x).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.comp_id _
  obtain ⟨u, hu, H⟩ := DependsSmoothly.exists_of_comp (m := val) (B := univ)
    (E := Fin (D.genus + 1 - 1) → ℂ) (E' := fun q : ℝ × ℝ => Fin ((c q.1).1.genus + 1 - 1) → ℂ)
    (Y := fun q => (c q.1).1.SymProduct) (F := fun q => F q.1) (N := fun q => (c q.1).2 q.2)
    (y₀ := ⟨x₀, (coe_distinctTuples D).ge hx₀⟩) univ_mem (hv _)
    (fun q hq x _ => ((hv x).comp (hg := hd q.1 hq.1 x)).mdifferentiableAt (by simp))
    (dependsSmoothly_of_carried hP.2 fun q hq x _ v => by
      rw [hm q hq x]
      exact (hcI q.1 hq.1).2.2 q.2 hq.2 x v)
  exact ⟨u, hu, H.mono subset_rfl inter_subset_right⟩

/-- **Small changes of a regular choice** are joined to it by a smooth path of choices with regular
discs, if the diagram is strongly admissible. -/
theorem eventually_areJoinedByRegularChoices (hadm : D.IsAdmissibleFor Flavour.minus s)
    (hp : IsChoice D p D J)
    (hJ : HasRegularLowDiscs (range ∘ D.lower) (range ∘ D.upper)
      (Subtype.val '' D.spinGenerators s) J) :
    ∀ᶠ q in 𝓝 p, ∀ E K, IsChoice D q E K → AreJoinedByRegularChoices s D J E K := by
  have h : IsRegularChoice s p := ⟨D, J, hp, hJ⟩
  have H : ∀ᶠ q in 𝓝 p, ∀ E K, IsChoice D q E K →
      HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
        (Subtype.val '' E.spinGenerators s) K ∧ AreJoined s p q := by
    obtain hd | hd := Nat.eq_zero_or_pos (D.genus + 1 - 1)
    · exact eventually_areJoined_of_genus_eq_zero hd h
    · exact eventually_areJoined_of_pos hd hadm h
  exact H.mono fun q hq E K hE =>
    (hq E K hE).2.areJoinedByRegularChoices hadm hp hE hJ (hq E K hE).1

end FurtherNotions
