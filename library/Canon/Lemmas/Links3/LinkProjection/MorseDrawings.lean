/-
Morse drawings of links, in terms of their parameters, and Morse drawings of graphs.
-/
import Canon.Lemmas.Links2.PlaneDrawing.Features
import Canon.Lemmas.Links3.LinkProjection.PlaneDiagrams
import Canon.Published3.Knot.MorseDrawing

/-!
# Morse drawings of links

## Main results

* `Published3.Links.MorseDrawing.isMorseDrawing_iff`: Morse drawings in terms of the parameters of
  the link.
* `Published3.Links.MorseDrawing.isMorseDrawing_iff_isMorse`: these are the Morse drawings of graphs
  without vertices and arcs.
-/

open Filter Real
open scoped ContDiff Manifold Topology

namespace Published3.Links.MorseDrawing

open LinkProjection
open Published2 (PlaneDrawing.IsDoublePoint PlaneDrawing.IsMorse)
open Published2.PlaneDrawing (times)

/-- A nondegenerate critical point is not a maximum and a minimum at once. -/
theorem not_isLocalMin {g : ℝ → ℝ} {t : ℝ} (h : deriv g t = 0 → deriv (deriv g) t ≠ 0)
    (hM : IsLocalMax g t) : ¬ IsLocalMin g t := fun hm => by
  have hc : g =ᶠ[𝓝 t] fun _ => g t := (hM.and hm).mono fun s hs => le_antisymm hs.1 hs.2
  exact h hM.deriv_eq_zero (by rw [hc.deriv.deriv_eq]; simp)

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The height along a component is continuous. -/
theorem continuous_drawnHeight (i : Fin n) : Continuous (drawnHeight L i) :=
  (EuclideanSpace.proj (1 : Fin 3)).continuous.comp (L.contDiff i).continuous

variable {L} in
/-- Parameters of the same point of a link are minima of the height together. -/
theorem isLocalMin_of_apply_eq {i j : Fin n} {s t : ℝ} (h : L i s = L j t)
    (hm : IsLocalMin (drawnHeight L j) t) : IsLocalMin (drawnHeight L i) s := by
  obtain ⟨rfl, k, hk⟩ := L.injective h
  have hp : drawnHeight L i ∘ (· - k * (2 * π)) = drawnHeight L i := funext fun u =>
    congrArg (fun x => Diagram.vertProj x 1) ((L.periodic i).sub_int_mul_eq k)
  rw [← hp]
  refine IsLocalMin.comp_continuous (g := (· - k * (2 * π))) ?_ (by fun_prop)
  rwa [← hk, sub_sub_cancel]

/-- **Morse drawings**, in terms of the parameters of the link: the projection is regular, the
critical points of the height are nondegenerate, none of them lies at a crossing, and crossings and
critical points at the same height are the same point of the plane. -/
theorem isMorseDrawing_iff : IsMorseDrawing L ↔ IsRegular L ∧
    (∀ i t, deriv (drawnHeight L i) t = 0 → deriv (deriv (drawnHeight L i)) t ≠ 0) ∧
    (∀ i t, shadow L i t ∈ multiplePoints L → deriv (drawnHeight L i) t ≠ 0) ∧
    ∀ i j s t, (shadow L i s ∈ multiplePoints L ∨ deriv (drawnHeight L i) s = 0) →
      (shadow L j t ∈ multiplePoints L ∨ deriv (drawnHeight L j) t = 0) →
        drawnHeight L i s = drawnHeight L j t → shadow L i s = shadow L j t := by
  refine and_congr_right fun _ => and_congr_right fun hnd => ?_
  have hcont : ∀ i t, ContinuousAt (drawnHeight L i) t := fun i _ =>
    (continuous_drawnHeight L i).continuousAt
  constructor
  · intro hinj
    have hcrit : ∀ i t, deriv (drawnHeight L i) t = 0 →
        shadow L i t ∈ drawnMaxima L ∨ shadow L i t ∈ drawnMinima L := fun i t h =>
      (hnd i t h).lt_or_gt.imp
        (fun h' => ⟨i, t, rfl, isLocalMax_of_deriv_deriv_neg h' h (hcont i t)⟩)
        fun h' => ⟨i, t, rfl, isLocalMin_of_deriv_deriv_pos h' h (hcont i t)⟩
    refine ⟨fun i t hp h => ?_, fun i j s t hs ht h => ?_⟩
    · rcases hcrit i t h with h' | h'
      · cases @hinj (.inl ⟨_, h'⟩) (.inr (.inr ⟨_, hp⟩)) rfl
      · cases @hinj (.inr (.inl ⟨_, h'⟩)) (.inr (.inr ⟨_, hp⟩)) rfl
    · let P : drawnMaxima L ⊕ drawnMinima L ⊕ multiplePoints L → EuclideanSpace ℝ (Fin 2) :=
        Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      have hP : ∀ i s, (shadow L i s ∈ multiplePoints L ∨ deriv (drawnHeight L i) s = 0) →
          ∃ x, P x = shadow L i s := fun i s h => by
        rcases h with h | h
        · exact ⟨.inr (.inr ⟨_, h⟩), rfl⟩
        · rcases hcrit i s h with h' | h'
          · exact ⟨.inl ⟨_, h'⟩, rfl⟩
          · exact ⟨.inr (.inl ⟨_, h'⟩), rfl⟩
      obtain ⟨x, hx⟩ := hP i s hs
      obtain ⟨y, hy⟩ := hP j t ht
      have he : ∀ z, Sum.elim (fun p : drawnMaxima L => p.1 1) (Sum.elim
          (fun p : drawnMinima L => p.1 1) fun p : multiplePoints L => p.1 1) z = P z 1 := by
        rintro (z | z | z) <;> rfl
      rw [← hx, ← hy, hinj (((he x).trans (congrArg (· 1) hx)).trans
        (h.trans ((he y).trans (congrArg (· 1) hy)).symm))]
  · rintro ⟨hC, hD⟩
    have hsp : ∀ {p}, p ∈ drawnMaxima L ∨ p ∈ drawnMinima L ∨ p ∈ multiplePoints L → ∃ i t,
        shadow L i t = p ∧ (shadow L i t ∈ multiplePoints L ∨ deriv (drawnHeight L i) t = 0) := by
      rintro p (⟨i, t, rfl, h⟩ | ⟨i, t, rfl, h⟩ | h)
      · exact ⟨i, t, rfl, .inr h.deriv_eq_zero⟩
      · exact ⟨i, t, rfl, .inr h.deriv_eq_zero⟩
      · obtain ⟨i, j, s, t, h₁, -⟩ := PlaneProjection.mem_multiplePoints_iff.1 h
        exact ⟨i, s, h₁, .inl (h₁ ▸ h)⟩
    have heq : ∀ {p q}, p ∈ drawnMaxima L ∨ p ∈ drawnMinima L ∨ p ∈ multiplePoints L →
        q ∈ drawnMaxima L ∨ q ∈ drawnMinima L ∨ q ∈ multiplePoints L → p 1 = q 1 → p = q := by
      intro p q hp hq h
      obtain ⟨i, s, rfl, hs⟩ := hsp hp
      obtain ⟨j, t, rfl, ht⟩ := hsp hq
      exact hD i j s t hs ht h
    have h₁ : ∀ p ∈ drawnMaxima L, p ∉ multiplePoints L := by
      rintro _ ⟨i, t, rfl, h⟩ hp
      exact hC i t hp h.deriv_eq_zero
    have h₂ : ∀ p ∈ drawnMinima L, p ∉ multiplePoints L := by
      rintro _ ⟨i, t, rfl, h⟩ hp
      exact hC i t hp h.deriv_eq_zero
    have h₃ : ∀ p ∈ drawnMaxima L, p ∉ drawnMinima L := by
      rintro p hp ⟨j, t, ht', ht⟩
      obtain ⟨i, s, hs', hs⟩ := id hp
      by_cases h : L i s = L j t
      · exact not_isLocalMin (hnd i s) hs (isLocalMin_of_apply_eq h ht)
      · exact h₁ p hp (PlaneProjection.mem_multiplePoints_iff.2 ⟨i, j, s, t, hs', ht', h⟩)
    rw [Sum.elim_injective, Sum.elim_injective]
    refine ⟨fun p q h => Subtype.ext (heq (.inl p.2) (.inl q.2) h),
      ⟨fun p q h => Subtype.ext (heq (.inr (.inl p.2)) (.inr (.inl q.2)) h),
        fun p q h => Subtype.ext (heq (.inr (.inr p.2)) (.inr (.inr q.2)) h),
        fun p q h => h₂ p p.2 (heq (.inr (.inl p.2)) (.inr (.inr q.2)) h ▸ q.2)⟩, ?_⟩
    rintro p (q | q) h
    · exact h₃ p p.2 (heq (.inl p.2) (.inr (.inl q.2)) h ▸ q.2)
    · exact h₁ p p.2 (heq (.inl p.2) (.inr (.inr q.2)) h ▸ q.2)

/-- The shadow of a component of a link with period one, as a pair of coordinates. -/
noncomputable def planeStrand (i : Fin n) (s : ℝ) : ℝ × ℝ :=
  (shadow L i (2 * π * s) 0, shadow L i (2 * π * s) 1)

/-- The plane as a space of pairs. -/
private noncomputable def pairL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private theorem planeStrand_eq (i : Fin n) (s : ℝ) :
    planeStrand L i s = pairL (shadow L i (2 * π * s)) := rfl

private theorem contDiff_shadow (i : Fin n) : ContDiff ℝ ∞ (shadow L i) :=
  contDiff_euclidean.2 (Fin.forall_fin_two.2 ⟨(contDiff_euclidean.1 (L.contDiff i) 0 :),
    (contDiff_euclidean.1 (L.contDiff i) 1 :)⟩)

/-- The velocity of a component with period one. -/
private theorem deriv_planeStrand (i : Fin n) (s : ℝ) :
    deriv (planeStrand L i) s = (2 * π) • pairL (deriv (shadow L i) (2 * π * s)) := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * π * r) (2 * π) s := by
    simpa using (hasDerivAt_id' s).const_mul (2 * π)
  have h2 := ((contDiff_shadow L i).differentiable (by simp) (2 * π * s)).hasDerivAt.scomp s h1
  have h3 := pairL.hasFDerivAt.comp_hasDerivAt s h2
  exact h3.deriv.trans (map_smul pairL _ _)

private theorem deriv_planeStrand_snd (i : Fin n) (s : ℝ) :
    (deriv (planeStrand L i) s).2 = 2 * π * deriv (drawnHeight L i) (2 * π * s) := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (2 * π * s)
    ((contDiff_shadow L i).differentiable (by simp) (2 * π * s)).hasDerivAt
  rw [deriv_planeStrand, show deriv (drawnHeight L i) (2 * π * s) = _ from h1.deriv]
  rfl

/-- A periodic function at the standard parameter of a point of the circle. -/
private theorem apply_standard {X : Type*} {f : ℝ → X} (hf : Function.Periodic f (2 * π)) (t : ℝ) :
    f (2 * π * Int.fract (t / (2 * π))) = f t := by
  have h : 2 * π * Int.fract (t / (2 * π)) = t - ⌊t / (2 * π)⌋ * (2 * π) := by
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ two_pi_pos.ne']
    ring
  rw [h]
  exact hf.sub_int_mul_eq _

private theorem periodic_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X}
    (hf : Function.Periodic f (2 * π)) : Function.Periodic (deriv f) (2 * π) := fun t => by
  rw [← deriv_comp_add_const, funext hf]

private theorem linearIndependent_planeStrand {i j : Fin n} {s t : ℝ} :
    LinearIndependent ℝ ![deriv (planeStrand L i) s, deriv (planeStrand L j) t] ↔
      LinearIndependent ℝ ![deriv (shadow L i) (2 * π * s), deriv (shadow L j) (2 * π * t)] := by
  have hp := two_pi_pos.ne'
  rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff, deriv_planeStrand, deriv_planeStrand]
  have key : ∀ x y : ℝ, ∀ u w : EuclideanSpace ℝ (Fin 2),
      x • (2 * π) • pairL u + y • (2 * π) • pairL w = 0 ↔ x • u + y • w = 0 := fun x y u w => by
    rw [smul_comm x, smul_comm y, ← smul_add, smul_eq_zero_iff_right hp, ← map_smul, ← map_smul,
      ← map_add, EmbeddingLike.map_eq_zero_iff]
  simp only [key]

/-- **Morse drawings of links are Morse drawings of graphs** without vertices, all of whose strands
are closed. -/
theorem isMorseDrawing_iff_isMorse : IsMorseDrawing L ↔
    PlaneDrawing.IsMorse Set.univ Empty.elim (planeStrand L) Empty.elim := by
  have hpi := two_pi_pos
  have hinj {a b : Fin n × ℝ} (ha : a.2 ∈ times Set.univ a.1) (hb : b.2 ∈ times Set.univ b.1)
      (h : L a.1 (2 * π * a.2) = L b.1 (2 * π * b.2)) : a = b := by
    obtain ⟨h1, k, hk⟩ := L.injective h
    have h2 : a.2 - b.2 = k := by
      rw [← mul_sub, mul_comm] at hk
      exact mul_right_cancel₀ hpi.ne' hk
    have h3 := lt_of_le_of_ne ha.1.2 (ha.2 trivial)
    have h4 := lt_of_le_of_ne hb.1.2 (hb.2 trivial)
    have h5 : k = 0 := by
      have h6 : |(k : ℝ)| < 1 := by
        rw [← h2, abs_lt]
        exact ⟨by linarith [ha.1.1], by linarith [hb.1.1]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    exact Prod.ext h1 (sub_eq_zero.1 (h2.trans (by simp [h5])))
  have hsh {i j : Fin n} {s t : ℝ} : planeStrand L i s = planeStrand L j t ↔
      shadow L i (2 * π * s) = shadow L j (2 * π * t) := by
    rw [planeStrand_eq, planeStrand_eq, pairL.injective.eq_iff]
  have hcr {i : Fin n} {s : ℝ} : (deriv (planeStrand L i) s).2 = 0 ↔
      deriv (drawnHeight L i) (2 * π * s) = 0 := by
    rw [deriv_planeStrand_snd, mul_eq_zero, or_iff_right hpi.ne']
  have hper (i) : Function.Periodic (shadow L i) (2 * π) := fun t =>
    congrArg Diagram.vertProj (L.periodic i t)
  have hperh (i) : Function.Periodic (drawnHeight L i) (2 * π) := fun t => congrArg (· 1) (hper i t)
  have hdd (i s) : deriv (fun r => (deriv (planeStrand L i) r).2) s =
      2 * π * (2 * π * deriv (deriv (drawnHeight L i)) (2 * π * s)) := by
    rw [funext (deriv_planeStrand_snd L i), deriv_const_mul_field]
    exact congrArg _ (deriv_comp_mul_left (2 * π) (deriv (drawnHeight L i)) s)
  rw [isMorseDrawing_iff]
  constructor
  · rintro ⟨hR, hnd, hcc, hD⟩
    have hmp {a b : Fin n × ℝ}
        (h : PlaneDrawing.IsDoublePoint (times Set.univ) (planeStrand L) a b) :
        L a.1 (2 * π * a.2) ≠ L b.1 (2 * π * b.2) ∧
          shadow L a.1 (2 * π * a.2) ∈ multiplePoints L := by
      have h1 : L a.1 (2 * π * a.2) ≠ L b.1 (2 * π * b.2) := fun h1 => h.2.2.1 (hinj h.1 h.2.1 h1)
      exact ⟨h1, PlaneProjection.mem_multiplePoints_iff.2 ⟨_, _, _, _, rfl,
        (hsh.1 h.2.2.2).symm, h1⟩⟩
    refine ⟨fun i _ s => hsh.2 ?_, nofun, nofun, fun _ _ _ j => j.elim, .of_heights
      (fun i s _ => ?_) (fun i s _ h => hR.1 i (2 * π * s) ?_) (fun i s _ h => ?_)
      (fun a b hab _ => ?_) (fun a b ha ha0 hb hb0 h => ?_) (fun a b b' ha ha0 hb _ h => ?_)
      (fun a a' b b' ha _ hb _ h => ?_) nofun (fun _ _ _ j => j.elim) fun _ _ _ _ j => j.elim⟩
    · rw [mul_add, mul_one, hper]
    · exact (pairL.contDiff.comp ((contDiff_shadow L i).comp
        (contDiff_const.mul contDiff_id))).contDiffAt
    · rwa [deriv_planeStrand, smul_eq_zero_iff_right hpi.ne', EmbeddingLike.map_eq_zero_iff] at h
    · rw [hdd]
      exact mul_ne_zero hpi.ne' (mul_ne_zero hpi.ne' (hnd i _ (hcr.1 h)))
    · exact (linearIndependent_planeStrand L).2 ((hR.2.2 _ (hmp hab).2).2 _ _ _ _ rfl
        (hsh.1 hab.2.2.2).symm (hmp hab).1)
    · have h1 := hD _ _ _ _ (.inr (hcr.1 ha0)) (.inr (hcr.1 hb0)) h
      by_contra hne
      exact hcc _ _ (hmp ⟨ha, hb, hne, hsh.2 h1⟩).2 (hcr.1 ha0)
    · have h1 := hD _ _ _ _ (.inr (hcr.1 ha0)) (.inl (hmp hb).2) h
      exact hcc a.1 _ (h1 ▸ (hmp hb).2) (hcr.1 ha0)
    · have h1 := hD _ _ _ _ (.inl (hmp ha).2) (.inl (hmp hb).2) h
      obtain ⟨D, hP⟩ := PlaneProjection.isRegular_iff.1 hR
      have h2 {x : Fin n × ℝ} (hx : x.2 ∈ times Set.univ x.1)
          (he : shadow L x.1 (2 * π * x.2) = shadow L a.1 (2 * π * a.2)) : x = a ∨ x = a' := by
        have h3 := (he.trans (hsh.1 ha.2.2.2)).symm
        rcases D.no_triple ((hP.1 _ _).trans ((hsh.1 ha.2.2.2).trans (hP.1 _ _).symm))
          ((hP.1 _ _).trans (h3.trans (hP.1 _ _).symm)) with h3 | h3 | h3
        · exact absurd (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h3) (hmp ha).1
        · exact .inr (hinj hx ha.2.1 (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h3).symm)
        · exact .inl (hinj hx ha.1 (Diagram.PlaneDiagram.link_apply_eq_of_sameParam L h3).symm)
      have hne := ha.2.2.1
      have hne' := hb.2.2.1
      rcases h2 hb.1 h1.symm with rfl | rfl <;>
        rcases h2 hb.2.1 ((hsh.1 hb.2.2.2).symm.trans h1.symm) with rfl | rfl
      exacts [absurd rfl hne', rfl, Set.pair_comm _ _, absurd rfl hne']
  · rintro ⟨-, -, -, -, h⟩
    have hσ (i : Fin n) (t : ℝ) : Int.fract (t / (2 * π)) ∈ times Set.univ i :=
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, fun _ => (Int.fract_lt_one _).ne⟩
    have hd {i j : Fin n} {s t : ℝ} (he : shadow L i s = shadow L j t) (hne : L i s ≠ L j t) :
        PlaneDrawing.IsDoublePoint (times Set.univ) (planeStrand L)
          (i, Int.fract (s / (2 * π))) (j, Int.fract (t / (2 * π))) := by
      refine ⟨hσ i s, hσ j t, fun h1 => hne ?_, hsh.2 ?_⟩
      · obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
        rw [← apply_standard (L.periodic i) s, h2, apply_standard (L.periodic i) t]
      · rw [apply_standard (hper i), apply_standard (hper j), he]
    have hv {i : Fin n} {s : ℝ} (h0 : deriv (drawnHeight L i) s = 0) :
        (deriv (planeStrand L i) (Int.fract (s / (2 * π)))).2 = 0 :=
      hcr.2 ((apply_standard (periodic_deriv (hperh i)) s).trans h0)
    have hht {i j : Fin n} {s t : ℝ} (he : drawnHeight L i s = drawnHeight L j t) :
        (planeStrand L i (Int.fract (s / (2 * π)))).2 =
          (planeStrand L j (Int.fract (t / (2 * π)))).2 :=
      (apply_standard (hperh i) s).trans (he.trans (apply_standard (hperh j) t).symm)
    have hmp {i : Fin n} {s : ℝ} (hs : shadow L i s ∈ multiplePoints L) :
        ∃ j t, shadow L j t = shadow L i s ∧ L i s ≠ L j t := by
      obtain ⟨j, k, t, u, h1, h2, h3⟩ := PlaneProjection.mem_multiplePoints_iff.1 hs
      by_cases h4 : L i s = L j t
      · exact ⟨k, u, h2, h4 ▸ h3⟩
      · exact ⟨j, t, h1, h4⟩
    have hds (i t) : deriv (shadow L i) t = Diagram.vertProj (deriv (L i) t) :=
      Diagram.deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)
    refine ⟨PlaneProjection.isRegular_iff.2 ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLink L
      (fun i t h0 => ?_) (fun i j s t he hne => ?_) fun i j k s t u he he' => ?_⟩, fun i t h0 => ?_,
      fun i t ht h0 => ?_, fun i j s t hs ht he => ?_⟩
    · refine h.immersed i _ (hσ i t) ?_
      rw [deriv_planeStrand, apply_standard (periodic_deriv (hper i)), hds, h0, map_zero, smul_zero]
    · have h1 := (linearIndependent_planeStrand L).1 (h.transverse _ _
        (hd he (PlaneProjection.apply_ne_iff.2 hne)) nofun)
      rwa [apply_standard (periodic_deriv (hper i)), apply_standard (periodic_deriv (hper j)), hds,
        hds] at h1
    · by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨h1, h2, h3⟩ := hcon
      have h4 := hd he (PlaneProjection.apply_ne_iff.2 h1)
      have h5 := hd (he.trans he') (PlaneProjection.apply_ne_iff.2 h3)
      have h6 := hd he' (PlaneProjection.apply_ne_iff.2 h2)
      rcases (h.pair_eq_pair h4 nofun h5 nofun rfl).subset (.inr rfl) with h7 | h7
      exacts [h4.2.2.1 h7.symm, h6.2.2.1 h7]
    · have h1 := h.nondegenerate i _ (hσ i t) (hv h0)
      rw [hdd, apply_standard (periodic_deriv (periodic_deriv (hperh i)))] at h1
      exact right_ne_zero_of_mul (right_ne_zero_of_mul h1)
    · obtain ⟨j, u, h1, h2⟩ := hmp ht
      exact h.critical_ne_double (hσ i t) (hv h0) (hd h1.symm h2) nofun rfl
    · have hback {i j : Fin n} {s t : ℝ} (h1 : ((i, Int.fract (s / (2 * π))) : Fin n × ℝ) =
          (j, Int.fract (t / (2 * π)))) : shadow L i s = shadow L j t := by
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
        rw [← apply_standard (hper i) s, h2, apply_standard (hper i) t]
      rcases hs with hs | hs <;> rcases ht with ht | ht
      · obtain ⟨i', s', h1, h2⟩ := hmp hs
        obtain ⟨j', t', h3, h4⟩ := hmp ht
        rcases (h.pair_eq_pair (hd h1.symm h2) nofun (hd h3.symm h4) nofun (hht he)).subset
          (.inl rfl) with h5 | h5
        exacts [hback h5, (hback h5).trans h3]
      · obtain ⟨i', s', h1, h2⟩ := hmp hs
        exact (h.critical_ne_double (a := (j, _)) (hσ j t) (hv ht) (hd h1.symm h2) nofun
          (hht he.symm)).elim
      · obtain ⟨j', t', h1, h2⟩ := hmp ht
        exact (h.critical_ne_double (a := (i, _)) (hσ i s) (hv hs) (hd h1.symm h2) nofun
          (hht he)).elim
      · exact hback (h.eq_of_critical (hσ i s) (hv hs) (hσ j t) (hv ht) (hht he))

end Published3.Links.MorseDrawing
