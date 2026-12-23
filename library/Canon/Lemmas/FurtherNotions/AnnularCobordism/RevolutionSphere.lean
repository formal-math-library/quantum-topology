/-
The Euler characteristic of closed surfaces of revolution.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.FurtherNotions.AnnularCobordism.NeckValue
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Pictures
import Canon.Lemmas.SingularCohomology.CompactRetractFinite
import Canon.Lemmas.Surface.EulerArcCut

/-!
# Closed surfaces of revolution

A connected closed surface of revolution that meets the axis is a sphere: off the axis it is a
product with a circle, so its Euler characteristic is the number of its points on the axis.

## Main results

* `FurtherNotions.IsHypersurface.eulerCharacteristic_sdiff`: a closed surface less finitely many points.
* `FurtherNotions.IsHypersurface.eulerCharacteristic_of_revolution`: closed surfaces of revolution.
* `FurtherNotions.IsHypersurface.dottedValue_of_revolution`: their values.
-/

open Set Module Topology AlgebraicTopology

noncomputable section

namespace FurtherNotions

open AnnularCobordism

/-- A point of a topological surface has arbitrarily small neighbourhoods that are planes. -/
theorem exists_isOpenEmbedding_plane {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {x : S} {U : Set S} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ e : ℂ → S, IsOpenEmbedding e ∧ e 0 = x ∧ range e ⊆ U := by
  let φ := chartAt (EuclideanSpace ℝ (Fin 2)) x
  have hxs : x ∈ φ.source := mem_chart_source _ x
  have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' U) := φ.symm.isOpen_inter_preimage hU
  have hm : φ x ∈ φ.target ∩ φ.symm ⁻¹' U :=
    ⟨φ.map_source hxs, by rwa [mem_preimage, φ.left_inv hxs]⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO (φ x) hm
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let b := OpenPartialHomeomorph.univBall (φ x) r
  have hb : ∀ v, b v ∈ Metric.ball (φ x) r := fun v => by
    have := b.map_source (x := v) (by simp [b])
    rwa [OpenPartialHomeomorph.univBall_target (φ x) hr] at this
  let e := (L.toOpenPartialHomeomorph.trans b).trans φ.symm
  have he : e.source = univ := eq_univ_of_forall fun z => by
    simp [e, b, (hball (hb _)).1]
  refine ⟨e, e.isOpenEmbedding he, ?_, ?_⟩
  · simp [e, L, b, hxs]
  · rintro _ ⟨z, rfl⟩
    exact (hball (hb (L z))).2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A closed surface less finitely many points. -/
theorem IsHypersurface.eulerCharacteristic_sdiff (hE : finrank ℝ E = 3) {S F : Set E}
    (hS : IsHypersurface S) (hc : IsCompact S) (hF : F.Finite) (hFS : F ⊆ S) :
    (∃ N, IsHomologyFinite ↥(S \ F) N) ∧
      eulerCharacteristic ↥(S \ F) = eulerCharacteristic S - F.ncard := by
  obtain ⟨N, hN⟩ := hS.exists_isHomologyFinite hE hc
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hc.isClosed
  let _ := hG.chartedSpace (n := 2) (by rw [hE, finrank_self])
  have := hF.fintype
  have h1 : ∀ p : F, ∃ e : ℂ → S, IsOpenEmbedding e ∧ e 0 = ⟨p, hFS p.2⟩ ∧
      range e ⊆ Subtype.val ⁻¹' (F \ {p.1})ᶜ := fun p =>
    exists_isOpenEmbedding_plane
      ((hF.subset sdiff_subset).isClosed.isOpen_compl.preimage continuous_subtype_val)
      fun h => h.2 rfl
  choose e he he0 her using h1
  obtain ⟨⟨N', h2⟩, h3⟩ := Surface.eulerCharacteristic_compl_points e he (fun p q hpq h => by
    rw [he0] at h
    exact her p h ⟨q.2, fun h => hpq (Subtype.ext (mem_singleton_iff.1 h).symm)⟩) hN
  have e' : ↥((range fun p => e p 0)ᶜ) ≃ₜ ↥(S \ F) :=
    SingularHomology.subspaceHomeomorph _ sdiff_subset fun x => by
      simp only [he0, mem_compl_iff, mem_range, not_exists, mem_sdiff, x.2, true_and]
      exact ⟨fun h hx => h ⟨x, hx⟩ rfl, fun h p hp => h (hp ▸ p.2)⟩
  refine ⟨⟨N', h2.of_homeomorph e'⟩, ?_⟩
  rw [← eulerCharacteristic_eq_of_homeomorph e', h3, ← Nat.card_eq_fintype_card]
  rfl

/-- **A connected closed surface of revolution that meets the axis** is a sphere. -/
theorem IsHypersurface.eulerCharacteristic_of_revolution {S : Set (ℂ × ℝ)} (hS : IsHypersurface S)
    (hc : IsCompact S) (hn : IsConnected S)
    (hrot : ∀ z w t, ‖z‖ = ‖w‖ → (z, t) ∈ S → (w, t) ∈ S)
    (hfin : {t : ℝ | ((0 : ℂ), t) ∈ S}.Finite) (hne : ∃ t : ℝ, ((0 : ℂ), t) ∈ S) :
    eulerCharacteristic S = 2 := by
  have hE : finrank ℝ (ℂ × ℝ) = 3 := by simp
  set F : Set (ℂ × ℝ) := (fun t : ℝ => ((0 : ℂ), t)) '' {t | ((0 : ℂ), t) ∈ S} with hFdef
  have hF : F.Finite := hfin.image _
  have hFS : F ⊆ S := by
    rintro _ ⟨t, ht, rfl⟩
    exact ht
  have hmem : ∀ q : ℂ × ℝ, q ∈ S \ F ↔ q.1 ≠ 0 ∧ q ∈ S := fun q => by
    rw [mem_sdiff, and_comm, and_congr_left_iff]
    refine fun hq => not_congr ⟨?_, fun h => ⟨q.2, ?_, ?_⟩⟩
    · rintro ⟨t, -, rfl⟩
      rfl
    · rw [mem_ofPred_eq, ← h]
      exact hq
    · exact Prod.ext h.symm rfl
  obtain ⟨⟨N, hN⟩, hχ⟩ := hS.eulerCharacteristic_sdiff hE hc hF hFS
  -- off the axis the surface is the product of a circle and its section
  let A : Set ℂ := {p | 0 < p.re ∧ ((p.re : ℂ), p.im) ∈ S}
  have hA' : S \ F = revolve A := by
    ext q
    rw [hmem]
    exact and_congr norm_pos_iff.symm
      ⟨hrot _ _ _ (by simp), hrot _ _ _ (by simp)⟩
  let e : ↥(S \ F) ≃ₜ Circle × A :=
    (Homeomorph.setCongr hA').trans (revolveHomeomorph fun p hp => hp.1)
  have hA : IsHomologyFinite A N := (hN.of_homeomorph e).of_retract
    ⟨fun a => (1, a), by fun_prop⟩ ⟨Prod.snd, continuous_snd⟩ rfl
  obtain ⟨-, hχA⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hA
  rw [eulerCharacteristic_eq_of_homeomorph e, hχA] at hχ
  obtain ⟨g, -, hg⟩ := hS.exists_genus hE hc hn
  have hpos : 0 < F.ncard := (ncard_pos hF).2 (hne.elim fun t ht => ⟨_, t, ht, rfl⟩)
  omega

/-- **The value of a closed surface of revolution** all of whose components meet the axis: every
component has to carry one dot. -/
theorem IsHypersurface.dottedValue_of_revolution {S P : Set (ℂ × ℝ)} (hS : IsHypersurface S)
    (hc : IsCompact S) (hrot : ∀ z w t, ‖z‖ = ‖w‖ → (z, t) ∈ S → (w, t) ∈ S)
    (hfin : {t : ℝ | ((0 : ℂ), t) ∈ S}.Finite) (hne : ∀ K ∈ pieces S, ∃ t : ℝ, ((0 : ℂ), t) ∈ K)
    [Decidable (∀ K ∈ pieces S, (P ∩ K).ncard = 1)] :
    dottedValue S P = if ∀ K ∈ pieces S, (P ∩ K).ncard = 1 then 1 else 0 := by
  have hE : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have := hS.locallyConnectedSpace hE hc.isClosed
  have hf := hS.finite_pieces hE hc
  have hχ : ∀ K ∈ pieces S, eulerCharacteristic K = 2 := by
    intro K hK
    have hKS := subset_of_mem_pieces hK
    have hKc : IsCompact K := hc.of_isClosed_subset (isClosed_of_mem_pieces hc.isClosed hK) hKS
    have hKH : IsHypersurface K := IsHypersurface.left_of_union (T := S \ K)
      (by rwa [union_sdiff_cancel hKS]) (isClosed_sdiff_of_mem_pieces hc.isClosed hK)
      disjoint_sdiff_right
    obtain ⟨x, hx, rfl⟩ := hK
    refine hKH.eulerCharacteristic_of_revolution hKc (isConnected_connectedComponentIn_iff.2 hx) ?_
      (hfin.subset fun t ht => hKS ht) (hne _ ⟨x, hx, rfl⟩)
    intro z w t hzw hz
    have h1 : IsPreconnected (Metric.sphere (0 : ℂ) ‖z‖ ×ˢ {t}) :=
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 _).prod
        isPreconnected_singleton
    rw [connectedComponentIn_eq hz]
    refine h1.subset_connectedComponentIn ⟨by simp, mem_singleton t⟩ ?_
      ⟨by simp [hzw], mem_singleton t⟩
    rintro ⟨v, s⟩ ⟨hv, rfl⟩
    exact hrot z v s (mem_sphere_zero_iff_norm.1 hv).symm (hKS hz)
  rw [dottedValue, finprod_mem_eq_finite_toFinset_prod _ hf]
  have hd : ∀ K ∈ hf.toFinset, dotFactor (eulerCharacteristic K) (P ∩ K).ncard =
      if (P ∩ K).ncard = 1 then 1 else 0 := fun K hK => by
    rw [hχ K (hf.mem_toFinset.1 hK), dotFactor]
    exact if_congr (and_iff_right rfl) rfl (if_neg fun h => two_ne_zero h.1)
  rw [Finset.prod_congr rfl hd, Finset.prod_ite_zero, Finset.prod_const_one]
  exact if_congr (forall_congr' fun K => by rw [hf.mem_toFinset]) rfl rfl

end FurtherNotions
