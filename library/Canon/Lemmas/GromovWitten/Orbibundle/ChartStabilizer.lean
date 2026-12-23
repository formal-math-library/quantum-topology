/-
Automorphisms of a vector of an orbibundle in any chart.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ProductStabilizer
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Chart

/-!
# Automorphisms in any chart

The automorphisms of a vector of an orbibundle over an orbifold are the elements of the group of a
chart that fix a representative, for every chart around the vector.  Near a vector there are not
more automorphisms than at the vector.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_isOpen_smul_eq`
* `GromovWitten.Orbibundle.stabilizerCard_map`
* `GromovWitten.Orbibundle.eventually_stabilizerCard_le`
-/

open Set Topology StableMappingClass.Moduli

universe u

/-- Near a point of the domain of a chart only elements of its stabilizer carry points to points. -/
theorem StableMappingClass.Moduli.OrbifoldChart.exists_isOpen_smul_eq {X : Type u}
    [TopologicalSpace X] {d : ℕ} (c : OrbifoldChart d X) (q : c.source) :
    ∃ W : Set c.source, IsOpen W ∧ q ∈ W ∧ ∀ γ : c.G, ∀ p ∈ W, γ • p ∈ W → γ • q = q := by
  have h : ∀ᶠ z : c.source × c.source in 𝓝 (q, q), ∀ γ : c.G, γ • z.1 = z.2 → γ • q = q :=
    Filter.eventually_all.2 fun γ => by
      by_cases hγ : γ • q = q
      · exact .of_forall fun _ _ => hγ
      · exact Filter.mem_of_superset ((isClosed_eq ((continuous_const_smul γ).comp continuous_fst)
          continuous_snd).isOpen_compl.mem_nhds (x := (q, q)) hγ) fun z hz h => (hz h).elim
  rw [nhds_prod_eq] at h
  obtain ⟨W, hW, hWh⟩ := Filter.mem_prod_self_iff.1 h
  obtain ⟨O, hOW, hO, hq⟩ := mem_nhds_iff.1 hW
  exact ⟨O, hO, hq, fun γ p hp hγ => hWh (mk_mem_prod (hOW hp) (hOW hγ)) γ rfl⟩

namespace GromovWitten

/-- The number of elements that fix a vector times that of its images is the order of the group. -/
private theorem card_fix_mul_ncard {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] (ρ : G →* (V ≃L[ℂ] V)) (y : V) :
    Nat.card {γ // ρ γ y = y} * (range fun γ => ρ γ y).ncard = Nat.card G := by
  let _ : MulAction G V :=
    { smul γ z := ρ γ z
      one_smul z := congrArg (fun A : V ≃L[ℂ] V => A z) (map_one ρ)
      mul_smul γ δ z := congrArg (fun A : V ≃L[ℂ] V => A z) (map_mul ρ γ δ) }
  have h := Subgroup.card_mul_index (MulAction.stabilizer G y)
  rwa [MulAction.index_stabilizer] at h

namespace Orbibundle

variable {B : Type u} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w) {weight : B → ℕ}

/-- **The automorphisms of a vector** are the elements of the group of any chart that fix a
representative of the vector. -/
theorem stabilizerCard_map (hB : IsOrbifoldAtlas weight chart) {b : B}
    (p : (E.chartAt b).total.source) : E.stabilizerCard ((E.chartAt b).total.map p) =
      Nat.card (MulAction.stabilizer (E.chartAt b).total.G p) := by
  let e := E.chartAt b
  let x := e.total.map p
  let u := (splitCoord v D p.1).2
  let y := (splitCoord v D p.1).1
  have hu : u ∈ e.source := p.2.2
  have hx : e.toFun (u, y) = x := rfl
  have h0 := (E.chartAt (E.proj x)).zero_mem
  have hb : (chart b).toFun u = E.proj x := (e.proj_apply u hu y).symm
  obtain ⟨A, hA⟩ := E.exists_linear b (E.proj x) u hu 0 h0 (hb.trans (E.apply_zero _).symm)
  -- the groups at the point have the same order
  let H := MulAction.stabilizer (chart b).G (⟨u, e.source_subset hu⟩ : (chart b).source)
  have h1 := card_fix_mul_ncard (E.chartAt (E.proj x)).rep (A y)
  have h2 := card_fix_mul_ncard (e.rep.comp H.subtype) y
  have h3 : Nat.card H = Nat.card (chart (E.proj x)).G := by
    have h := hB.weight_eq (E.proj x) 0 (chart _).zero_mem
    rw [E.apply_zero, ← hb, hB.weight_eq b u (e.source_subset hu), hb] at h
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun γ => Subtype.ext_iff)).trans
      (h.trans (Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => map_zero _)))
  -- and the vector has as many images
  have h4 : range (fun γ => (E.chartAt (E.proj x)).rep γ (A y)) =
      A '' range fun γ => (e.rep.comp H.subtype) γ y := by
    ext z
    obtain ⟨z, rfl⟩ := A.surjective z
    rw [A.injective.mem_set_image]
    have h5 := (E.chartAt (E.proj x)).eq_iff 0 h0 0 h0 (A y) (A z)
    rw [← hA, ← hA, e.eq_iff u hu u hu] at h5
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨δ, h6, h7⟩ := h5.2 ⟨γ, map_zero _, hγ⟩
      exact ⟨⟨δ, Subtype.ext h6⟩, h7⟩
    · rintro ⟨γ, hγ⟩
      obtain ⟨δ, -, h7⟩ := h5.1 ⟨γ.1, congrArg Subtype.val γ.2, hγ⟩
      exact ⟨δ, h7⟩
  rw [h4, ncard_image_of_injective _ A.injective] at h1
  have h5 : (range fun γ => (e.rep.comp H.subtype) γ y).ncard ≠ 0 := fun h =>
    (Nat.card_pos (α := H)).ne' (by rw [← h2, h, mul_zero])
  refine (E.stabilizerCard_eq (x := x) ((hA y).symm.trans hx)).trans ((Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_ne_zero h5) (h1.trans (h3.symm.trans h2.symm))).trans ?_)
  -- an element fixes the representative if it fixes its point and its vector
  refine Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ H)
    fun γ => e.rep γ y = y).trans (Equiv.subtypeEquivRight fun γ : e.total.G => ?_))
  refine Iff.trans ?_ (Subtype.ext_iff (a1 := γ • p) (a2 := p)).symm
  change _ ↔ (splitCoord v D).symm (e.rep γ y, (chart b).act γ u) = p.1
  rw [ContinuousLinearEquiv.symm_apply_eq, Prod.ext_iff, and_comm]
  exact and_congr_right fun _ => Subtype.ext_iff

/-- Every vector has a representative in the chart at its point. -/
theorem exists_map_eq (x : E.Total) : ∃ p, (E.chartAt (E.proj x)).total.map p = x := by
  obtain ⟨y, hy⟩ := E.exists_eq x
  refine ⟨⟨(splitCoord v D).symm (y, 0), by
    simpa [OrbibundleChart.total] using (E.chartAt (E.proj x)).zero_mem⟩, ?_⟩
  change (E.chartAt (E.proj x)).toFun ((splitCoord v D ((splitCoord v D).symm (y, 0))).2,
    (splitCoord v D ((splitCoord v D).symm (y, 0))).1) = x
  rw [ContinuousLinearEquiv.apply_symm_apply, hy]

/-- Every vector has an automorphism. -/
theorem stabilizerCard_pos (x : E.Total) : 0 < E.stabilizerCard x := by
  have : Nonempty {γ : (chart (E.proj x)).G //
    (E.chartAt (E.proj x)).rep γ (E.exists_eq x).choose = (E.exists_eq x).choose} :=
    ⟨1, by rw [map_one]; rfl⟩
  exact Nat.card_pos

/-- **Near a vector** there are not more automorphisms than at the vector. -/
theorem eventually_stabilizerCard_le (hB : IsOrbifoldAtlas weight chart) (x : E.Total) :
    ∀ᶠ z in 𝓝 x, E.stabilizerCard z ≤ E.stabilizerCard x := by
  obtain ⟨p, hp⟩ := E.exists_map_eq x
  obtain ⟨W, hW, hpW, h⟩ := (E.chartAt (E.proj x)).total.exists_isOpen_smul_eq p
  refine Filter.mem_of_superset (((E.chartAt (E.proj x)).total.isOpenMap_map W hW).mem_nhds
    ⟨p, hpW, hp⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  have h1 := E.stabilizerCard_map hB p
  rw [hp] at h1
  refine (E.stabilizerCard_map hB q).trans_le (le_of_le_of_eq ?_ h1.symm)
  exact Nat.card_le_card_of_injective (Subgroup.inclusion fun γ hγ => h γ q hq (by
    rwa [MulAction.mem_stabilizer_iff.1 hγ])) (Subgroup.inclusion_injective _)

end Orbibundle

end GromovWitten
