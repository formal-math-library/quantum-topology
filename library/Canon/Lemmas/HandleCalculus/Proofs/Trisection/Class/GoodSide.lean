/-
Good sides of one domain give stably equivalent pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.StableEquivalence
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Moving
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Level
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.Charts
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum

/-!
# Good sides give one class

Pieces built over a good side are locally trisected.  If bends off a domain give stably equivalent
pieces, so do any two good sides of the domain, and the pieces of tubes in a level are unique up to
stable equivalence.

## Main definitions and results

* `HandleCalculus.Trisect.IsBuiltOver.isLocallyTrisected`: pieces over good sides.
* `HandleCalculus.Trisect.BendsAreStable o`: bends off a domain give stably equivalent pieces.
* `HandleCalculus.Trisect.IsTubedTriple.isStablyEquivalent`: one class.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 4) M}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ} {T T' : Fin 3 → Set M}
  {N : ClosedOrientedManifold 3} {κ : N.carrier → M}

/-- A regular zero lies in the closure of the negative side. -/
theorem mem_closure_neg {k : N.carrier → ℝ} {q : N.carrier} (hq : k q = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k q ≠ 0) : q ∈ closure {p | k p < 0} := by
  by_contra hn
  refine hreg (IsLocalMin.mfderiv_eq_zero (f := k) ?_)
  have hi : {p | k p < 0}ᶜ ∈ 𝓝 q := mem_interior_iff_mem_nhds.1 (by rw [interior_compl]; exact hn)
  filter_upwards [hi] with p hp
  rw [hq]
  exact not_lt.1 hp

/-- Pieces built over a good side are locally trisected. -/
theorem IsBuiltOver.isLocallyTrisected [ConnectedSpace N.carrier] (hκ : IsLevelCopy κ h)
    {g : N.carrier → ℝ} {D U : Set N.carrier} (hU : IsGoodSide g D U)
    (hT : IsBuiltOver X φ h κ U T) : IsLocallyTrisected T := by
  obtain ⟨f, hf, -, hUs, -⟩ := hU
  obtain ⟨m, hs⟩ := exists_isSmoothHeegaardSplitting_of_isSplittingSet hf hUs
  obtain ⟨e, he, hei, hee⟩ := hs.isSmoothHandlebody_fst
  have hconn : IsConnected (frontier (closure U)) := by
    rw [← hee, Manifold3.IsSmoothHandlebody.frontier_eq he hei]
    refine (Surface.StandardModel.isPathConnected_carrier m).isConnected.image e fun x hx => ?_
    have hx' : x ∈ Manifold3.smoothHandlebody m :=
      (Manifold3.isClosed_smoothHandlebody m).frontier_subset
        ((Manifold3.frontier_smoothHandlebody m).symm ▸ hx)
    exact (he ⟨x, hx'⟩).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨k, hk, hreg, rfl⟩ := IsRegularSide.of_isSplittingSet hUs
  have hfr : frontier (closure {q | k q < 0}) = {q | k q = 0} := by
    rw [← hs.inter_eq_frontier_fst]
    ext q
    refine ⟨fun ⟨h1, h2⟩ => le_antisymm
        (closure_lt_subset_le hk.continuous continuous_const h1) (not_lt.1 h2),
      fun hq => ⟨mem_closure_neg hq (hreg q hq), fun hlt => ?_⟩⟩
    exact (show k q < 0 from hlt).ne hq
  obtain ⟨ν, v, hb, hν⟩ := hT
  obtain ⟨W, hW, rfl, -, hS, -⟩ := hb.exists_isWallSystem
  refine hW.isLocallyTrisected ?_
  have hνs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν := hb.1.rated_side.contMDiff ()
  have hh : IsFlowCut X h := hb.1.cut_level.isFlowCut ()
  obtain ⟨μ, hμs, hμ⟩ := hκ.exists_extension hh (hb.1.flow ()).isFlow (u := fun _ => k)
    (hk.comp contMDiff_snd)
  have hμ0 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (μ 0) := hμs.comp (contMDiff_const.prodMk contMDiff_id)
  have hneg : ∀ y, h y = 0 → (μ 0 y < 0 ↔ ν y < 0) := fun y hy => by
    obtain ⟨p, rfl⟩ : y ∈ range κ := hκ.range_eq.symm ▸ hy
    rw [hμ 0 p]
    exact (hν p).symm
  rw [hS, show {x | h x = 0 ∧ ν x = 0} = κ '' {q | k q = 0} from ?_]
  · rw [← hfr]
    exact hconn.image κ hκ.contMDiff.continuous.continuousOn
  ext x
  constructor
  · rintro ⟨hx, hνx⟩
    obtain ⟨p, rfl⟩ : x ∈ range κ := hκ.range_eq.symm ▸ hx
    refine ⟨p, ?_, rfl⟩
    show k p = 0
    rw [← hμ 0 p]
    exact eq_zero_of_neg_iff hh (hb.1.flow ()).isFlow hνs hμ0 hneg hx hνx (hb.1.indep () _ hx hνx)
  · rintro ⟨p, hp, rfl⟩
    have hx := hκ.apply_eq_zero p
    exact ⟨hx, eq_zero_of_neg_iff hh (hb.1.flow ()).isFlow hμ0 hνs (fun y hy => (hneg y hy).symm)
      hx (by rw [hμ 0 p]; exact hp)
      (hκ.linearIndependent_extension hh hμ0 (hμ 0) hreg hx (by rw [hμ 0 p]; exact hp))⟩

/-- Bends of a regular side off a set holding the orbits to zeros of index two give stably
equivalent built pieces. -/
def BendsAreStable (o : Manifold.Orientation (𝓡 4) M) : Prop :=
  ∀ (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (A : Corner M)
    (N : ClosedOrientedManifold 3) (κ : N.carrier → M) (D U V : Set N.carrier),
    ConnectedSpace N.carrier → A.IsOf X φ → IsLevelCopy κ A.level →
    (∀ q, κ q ∈ twoSet X φ A.level → q ∈ D) → D ⊆ U → D ⊆ V →
    IsRegularSide U → IsRegularSide V → IsBendOff D U V →
    ∃ T T', IsBuiltOver X φ A.level κ U T ∧ IsBuiltOver X φ A.level κ V T' ∧
      IsStablyEquivalent o T T'

/-- Pieces over two good sides of one domain are stably equivalent. -/
theorem IsBuiltOver.isStablyEquivalent [ConnectedSpace N.carrier] (hbend : BendsAreStable o)
    {A : Corner M} (hA : A.IsOf X φ) (hκ : IsLevelCopy κ A.level) {g : N.carrier → ℝ}
    {D U V : Set N.carrier} (hg : IsGoodDomain g D)
    (hK : ∀ q, κ q ∈ twoSet X φ A.level → q ∈ D) (hU : IsGoodSide g D U) (hV : IsGoodSide g D V)
    (hT : IsBuiltOver X φ A.level κ U T) (hT' : IsBuiltOver X φ A.level κ V T') :
    IsStablyEquivalent o T T' := by
  have hsub : ∀ {U}, IsGoodSide g D U → D ⊆ U := fun {U} h => let ⟨_, _, _, _, h⟩ := h; h
  have hex : ∀ {U}, IsGoodSide g D U → ∃ T, IsBuiltOver X φ A.level κ U T := fun {U} h =>
    exists_isBuiltOver hA hκ (.of_isGoodSide h) fun q hq => hsub h (hK q hq)
  suffices key : ∀ U V, Relation.EqvGen (IsGoodSideStep g D) U V →
      (IsGoodSide g D U ↔ IsGoodSide g D V) ∧ (IsGoodSide g D U → ∀ T T',
        IsBuiltOver X φ A.level κ U T → IsBuiltOver X φ A.level κ V T' →
          IsStablyEquivalent o T T') from
    (key U V (hg.eqvGen_isGoodSideStep hU hV)).2 hU T T' hT hT'
  intro U V hgen
  induction hgen with
  | rel U V hst =>
    obtain ⟨hU, hV, hmove | hb⟩ := hst
    · exact ⟨iff_of_true hU hV, fun _ T T' hT hT' => .of_isCarried
        (IsBuiltOver.isCarried_of_flowsOff hA hκ hK (.of_isGoodSide hU) (hsub hU) hmove hT hT' o)⟩
    · refine ⟨iff_of_true hU hV, fun _ T T' hT hT' => ?_⟩
      obtain ⟨S, S', hS, hS', he⟩ := hbend X φ A N κ D U V inferInstance hA hκ hK (hsub hU)
        (hsub hV) (.of_isGoodSide hU) (.of_isGoodSide hV) hb
      exact ((IsStablyEquivalent.of_isCarried (hT.isCarried hκ hS o)).trans he
        (hS.isLocallyTrisected hκ hU)).trans
          (.of_isCarried (hS'.isCarried hκ hT' o)) (hS'.isLocallyTrisected hκ hV)
  | refl U =>
    exact ⟨Iff.rfl, fun _ T T' hT hT' => .of_isCarried (hT.isCarried hκ hT' o)⟩
  | symm U V _ ih =>
    exact ⟨ih.1.symm, fun hV T T' hT hT' => (ih.2 (ih.1.2 hV) T' T hT' hT).symm⟩
  | trans U V W _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hU T T' hT hT' => ?_⟩
    obtain ⟨S, hS⟩ := hex (ih.1.1 hU)
    exact (ih.2 hU T S hT hS).trans (ih'.2 (ih.1.1 hU) S T' hS hT')
      (hS.isLocallyTrisected hκ (ih.1.1 hU))

omit [T2Space M] [CompactSpace M] in
/-- Pieces of tubes are pieces built over a good side. -/
theorem IsTubedTriple.exists_isBuiltOver {m : ℕ} {tube : Fin m → ℝ × ℂ → M}
    (hT : IsTubedTriple X φ h tube T) :
    ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M) (g : N.carrier → ℝ)
      (D U : Set N.carrier), ConnectedSpace N.carrier ∧ IsLevelCopy κ h ∧ IsGoodSide g D U ∧
      IsBuiltOver X φ h κ U T :=
  let ⟨_, N, κ, _, g, U, ν, v, hN, hκ, _, _, _, hU, hb, hν⟩ := hT
  ⟨N, κ, g, _, U, hN, hκ, hU, ν, v, hb, hν⟩

/-- Pieces of tubes are locally trisected. -/
theorem IsTubedTriple.isLocallyTrisected {m : ℕ} {tube : Fin m → ℝ × ℂ → M}
    (hT : IsTubedTriple X φ h tube T) : IsLocallyTrisected T :=
  let ⟨_, _, _, _, _, _, hκ, hU, hb⟩ := hT.exists_isBuiltOver
  hb.isLocallyTrisected hκ hU

/-- **The pieces of tubes in a level form one class.** -/
theorem IsTubedTriple.isStablyEquivalent (hbend : BendsAreStable o) {m : ℕ}
    {tube : Fin m → ℝ × ℂ → M} (hT : IsTubedTriple X φ h tube T)
    (hT' : IsTubedTriple X φ h tube T') : IsStablyEquivalent o T T' := by
  obtain ⟨htwo, N, κ, S, g, U, ν, v, hN, hκ, hS, hSt, hg, hU, hb, hν⟩ := hT
  obtain ⟨-, N', κ', S', g', U', ν', v', hN', hκ', hS', hSt', hg', hU', hb', hν'⟩ := hT'
  have hh : IsFlowCut X h := hb.1.cut_level.isFlowCut ()
  let Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N'.carrier :=
    { toFun := fun q => invFun κ' (κ q)
      invFun := fun q => invFun κ (κ' q)
      left_inv := fun q => by
        show invFun κ (κ' (invFun κ' (κ q))) = q
        rw [hκ'.apply_invFun (hκ.apply_eq_zero q), hκ.invFun_apply]
      right_inv := fun q => by
        show invFun κ' (κ (invFun κ (κ' q))) = q
        rw [hκ.apply_invFun (hκ'.apply_eq_zero q), hκ'.invFun_apply]
      contMDiff_toFun := contMDiffOn_univ.1
        (hκ'.contMDiffOn_invFun hh hκ.contMDiff.contMDiffOn fun q _ => hκ.apply_eq_zero q)
      contMDiff_invFun := contMDiffOn_univ.1
        (hκ.contMDiffOn_invFun hh hκ'.contMDiff.contMDiffOn fun q _ => hκ'.apply_eq_zero q) }
  have hκΦ : ∀ q, κ' (Φ q) = κ q := fun q => hκ'.apply_invFun (hκ.apply_eq_zero q)
  have hgood : IsGoodSide g' (tubeDomain S' (3 / 4)) (Φ '' U) :=
    hU.image_tubes hS' hg hg' (by norm_num) fun l s w _ => hκ'.injective (by
      rw [hκΦ, hSt, hSt'])
  refine IsBuiltOver.isStablyEquivalent hbend (A := ⟨h, ν', v'⟩) hb'.1 hκ'
    (hg'.isGoodDomain hS' (by norm_num)) (fun q hq => ?_) hgood hU'
    ⟨ν, v, hb, fun q => ?_⟩ ⟨ν', v', hb', hν'⟩
  · obtain ⟨i, p, ⟨hp1, hp2⟩, he⟩ := mem_iUnion.1 (htwo hq)
    exact mem_iUnion.2 ⟨i, p, ⟨hp1, ball_subset_closedBall hp2⟩,
      hκ'.injective (by rw [hSt', he])⟩
  · obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := Φ.surjective q
    rw [hκΦ, hν p]
    exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨p', hp', e⟩ => Φ.injective e ▸ hp'⟩

end HandleCalculus.Trisect

end
