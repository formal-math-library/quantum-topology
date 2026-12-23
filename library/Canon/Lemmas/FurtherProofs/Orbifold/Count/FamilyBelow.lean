/-
Families of metrics and perturbations over a quotient of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.MeanPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Series

/-!
# Families over a quotient

Let an orbifold be the quotient of a manifold by finitely many moves.  Metrics and terms on the
manifold which the moves keep are metrics and terms on the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_cover_eq`: metrics on the quotient.
* `FurtherProofs.Orbifold.Family.exists_below`: families on the quotient.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- **A metric which finitely many moves keep** is a metric on the quotient. -/
theorem MetricFrame.exists_cover_eq {n : ℕ} {T : MetricFrame I M n} {s : Finset (Move I M)}
    (hs : IsUniformized (univ : Set (Cover I M)) s) (G : T.cover.Stretch)
    (h : ∀ m ∈ s, ∀ y ∈ regular, G.toFun (move m y) = G.toFun y) :
    ∃ G' : T.Stretch, G'.cover = G := by
  have h1 (y : Cover I M) : G.toFun (lift (proj y)) = G.toFun y := by
    have hy := isMatched_base y
    set u : Cover I M := lift (proj y)
    set k := T.cover.index u
    have hk : u ∈ T.cover.source k := T.cover.mem_source_index u
    have h2 (i j : Fin n) : (T.cover.turn k u * G.toFun u * (T.cover.turn k u)ᵀ) i j =
        (T.cover.turn (T.carry (base y) k) (move (base y) u) * G.toFun (move (base y) u) *
          (T.cover.turn (T.carry (base y) k) (move (base y) u))ᵀ) i j := by
      have hU := (move (base y)).open_source.inter (T.cover.isOpen_source k)
      refine EqOn.of_subset_closure (s := (move (base y)).source ∩ T.cover.source k ∩ regular)
        (t := (move (base y)).source ∩ T.cover.source k)
        (g := (fun y' => (T.cover.turn (T.carry (base y) k) y' * G.toFun y' *
          (T.cover.turn (T.carry (base y) k) y')ᵀ) i j) ∘ move (base y)) (fun z hz => ?_)
        ((G.contMDiffOn k i j).continuousOn.mono inter_subset_right)
        ((G.contMDiffOn (T.carry (base y) k) i j).continuousOn.comp
          ((move (base y)).continuousOn.mono inter_subset_left)
            fun z hz => T.mem_source_carry hz.1 hz.2) inter_subset_left
        (dense_regular.open_subset_closure_inter hU) ⟨hy.1, hk⟩
      obtain ⟨m, hm, hmz⟩ := hs.surjOn (mem_univ z) ⟨mem_univ _, proj_move _ hz.1.1⟩
      simp only [Function.comp_apply, T.turn_carry ⟨hz.1.1, .inl hz.2⟩ hz.1.2]
      rw [← h m hm z hz.2]
      exact congrArg (fun w => (T.cover.turn k z * G.toFun w * (T.cover.turn k z)ᵀ) i j) hmz
    have h3 := Matrix.ext h2
    rw [T.turn_carry hy hk, move_base] at h3
    have h4 (P : Matrix (Fin n) (Fin n) ℝ) : (T.cover.turn k u)ᵀ *
        (T.cover.turn k u * P * (T.cover.turn k u)ᵀ) * T.cover.turn k u = P := by
      have h5 := InstantonKnot.transpose_mul_of_mem (T.cover.turn_mem k u)
      rw [Matrix.mul_assoc _ P, ← Matrix.mul_assoc _ _ (P * _), h5, one_mul, Matrix.mul_assoc, h5,
        mul_one]
    rw [← h4 (G.toFun u), h3, h4]
  refine ⟨⟨fun x => G.toFun (lift x), fun x => G.det_pos _, fun k i j => ?_⟩, ?_⟩
  · simpa only [h1] using G.contMDiffOn k i j
  · cases G
    exact (InstantonKnot.MetricFrame.Stretch.mk.injEq ..).mpr (funext h1)

variable [MeasurableSpace E] [BorelSpace E] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {s : Finset (Move I M)} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **A family over a manifold which finitely many moves keep** is a family over the quotient. -/
theorem Family.exists_below (hs : IsUniformized (univ : Set (Cover I M)) s)
    (Q : InstantonKnot.Family F.onCover Λ)
    (h0 : ∀ A, F.onCover.IsConnection A → Q.fixedTerm.toFun A = 0)
    (hm : ∀ l, ∀ m ∈ s, ∀ y ∈ regular, (Q.metric l).toFun (move m y) = (Q.metric l).toFun y)
    (ht : ∀ l A, F.IsConnection A → ∀ m ∈ s, ∀ y ∈ regular,
      Q.term l (A ∘ proj) (move m y) = Q.term l (A ∘ proj) y) :
    ∃ P : Family F Λ, P.fixedTerm = 0 ∧ P.core = proj '' Q.core ∧
      (∀ l, (P.metric l).cover = Q.metric l) ∧
      (∀ π : M → ℝ, (∀ j, (Q.localTerm j).IsLocalOver (π ∘ proj)) →
        ∀ j, (P.localTerm j).IsLocalOver π) ∧
      (∀ C : Set M, (∀ j, (Q.localTerm j).support ⊆ proj ⁻¹' C) →
        ∀ j, (P.localTerm j).support ⊆ C) ∧
      ∀ l A, F.IsConnection A → Q.term l (A ∘ proj) = P.term l A ∘ proj := by
  choose G hG using fun l => MetricFrame.exists_cover_eq hs (Q.metric l) (hm l)
  choose P hP hPc hPl hPt using fun j => Perturbation.exists_mean hs (Q.localTerm j)
  have hG' (l : Λ) (x : M) : (G l).toFun x = (Q.metric l).toFun (lift x) := by
    rw [← hG, MetricFrame.Stretch.cover_toFun, Function.comp_apply, proj_lift]
  refine ⟨{
    metric := G
    isSmoothFamily_metric := by
      simpa only [MetricFrame.IsSmoothFamily, hG] using Q.isSmoothFamily_metric
    core := proj '' Q.core
    isCompact_core := Q.isCompact_core.image continuous_proj
    metric_eq_one := fun l x hx => (hG' l x).trans
      (Q.metric_eq_one l fun h => hx ⟨_, h, proj_lift x⟩)
    fixedTerm := 0
    Index := Q.Index
    localTerm := P
    hasCompactDomain := fun j => hPc j (Q.hasCompactDomain j)
    support_subset := fun j => (hP j).trans (image_mono (Q.support_subset j))
    coefficient := Q.coefficient
    contDiff_coefficient := Q.contDiff_coefficient }, rfl, rfl, hG,
      fun π hπ j => hPl j π (hπ j), fun C hC j => (hP j).trans (image_subset_iff.2 (hC j)),
      fun l A hA => ?_⟩
  have hA' : F.onCover.IsConnection (A ∘ proj) := QuaternionBundle.isConnection_comp_proj_iff.2 hA
  have h1 : F.values.IsSmooth fun x => (0 : M → FormSpace) x +
      ∑ j, Q.coefficient j l • (P j).toFun A x :=
    MetricBundle.isSmooth_zero.add (MetricBundle.isSmooth_sum _ fun j =>
      ((P j).isSmooth hA).const_smul _)
  refine (InstantonKnot.Family.isSmooth_term hA').eq_of_dense h1 dense_regular fun y hy => ?_
  have hs0 : (s.card : ℝ) ≠ 0 := by
    obtain ⟨m, hm, -⟩ := hs.surjOn (mem_univ y) ⟨mem_univ y, rfl⟩
    exact_mod_cast Finset.card_ne_zero_of_mem hm
  have h2 (m : Move I M) : Q.term l (A ∘ proj) (move m y) =
      ∑ j, Q.coefficient j l • (Q.localTerm j).toFun (A ∘ proj) (move m y) := by
    rw [InstantonKnot.Family.term, h0 _ hA', Pi.zero_apply, zero_add]
  calc Q.term l (A ∘ proj) y = (s.card : ℝ)⁻¹ • ∑ m ∈ s, Q.term l (A ∘ proj) (move m y) := by
        rw [Finset.sum_congr rfl fun m hm => ht l A hA m hm y hy, Finset.sum_const,
          ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hs0]
    _ = ∑ j, Q.coefficient j l • (P j).toFun A (proj y) := by
        simp only [h2, hPt _ A hA y hy]
        rw [Finset.sum_comm, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum, smul_comm]
    _ = _ := (zero_add _).symm

end FurtherProofs.Orbifold
