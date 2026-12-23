/-
Leaving out chords of a chord diagram on a circle.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.SplitDeframe

/-!
# Leaving out chords

The linear map `Kontsevich.Pushoff.leaveOut k` sends a chord diagram on a circle to the sum of the
diagrams in which `k` of its chords are left out. It is made from the coproduct, so that it respects
the four-term relations.

## Main results

* `Kontsevich.Pushoff.leaveOut_one_leaveOut`: leaving out one chord more.
* `Kontsevich.Pushoff.deframe_eq_sum_leaveOut`: the deframing operator through these maps.
-/

open ChordDiagram Finset

open scoped TensorProduct

noncomputable section

namespace Kontsevich

namespace Pushoff

/-- The linear map that sends a chord diagram on a circle to the sum of the diagrams in which `k` of
its chords are left out. -/
def leaveOut (k : ℕ) : Space ℂ 1 →ₗ[ℂ] Space ℂ 1 :=
  (TensorProduct.lid ℂ (Space ℂ 1)).toLinearMap.comp
    ((TensorProduct.map (onlyOn ℂ 0 fun j => if j = k then (1 : ℂ) else 0) LinearMap.id).comp
      (comul ℂ 1))

/-- Leaving out `k` chords of the diagram of a Gauss code. -/
theorem leaveOut_ofWords (k : ℕ) {w : Fin 1 → List ℕ} (hw : IsCode w) :
    leaveOut k (Space.ofWords ℂ w) = ∑ J ∈ (w 0).toFinset.powersetCard k,
      Space.ofWords ℂ fun c : Fin 1 => (w c).filter fun a => decide (a ∉ J) := by
  have hL : (flat w).toFinset = (w 0).toFinset := by
    ext a
    simp [mem_flat]
  have hself : selfOn 0 w = (w 0).toFinset := by
    rw [← selfLetters_one hw]
    ext a
    rw [mem_selfOn, mem_selfLetters]
    exact ⟨fun h => ⟨0, h⟩, fun ⟨c, h⟩ => by rwa [Subsingleton.elim c 0] at h⟩
  rw [leaveOut, LinearMap.comp_apply, LinearMap.comp_apply, comul_ofWords ℂ hw, comulWords, map_sum,
    map_sum, hL, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun J hJ => ?_
  have hJ' : J ⊆ (w 0).toFinset := mem_powerset.1 hJ
  rw [TensorProduct.map_tmul, onlyOn_restrict ℂ 0 _ hw (hL ▸ hJ'), if_pos (hself ▸ hJ'),
    LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul, ite_smul, one_smul, zero_smul]
  refine if_congr Iff.rfl (congrArg _ (funext fun c => List.filter_congr fun a ha => ?_)) rfl
  rw [Subsingleton.elim c 0] at ha
  simp [ha]

/-- Every set of `k + 1` elements arises in `k + 1` ways from a set of `k` elements. -/
theorem sum_powersetCard_insert {M : Type*} [AddCommMonoid M] (L : Finset ℕ) (k : ℕ)
    (f : Finset ℕ → M) : ∑ J ∈ L.powersetCard k, ∑ a ∈ L \ J, f (insert a J) =
      (k + 1) • ∑ J ∈ L.powersetCard (k + 1), f J := by
  have h : (k + 1) • ∑ J ∈ L.powersetCard (k + 1), f J =
      ∑ J ∈ L.powersetCard (k + 1), ∑ _a ∈ J, f J := by
    rw [smul_sum]
    exact sum_congr rfl fun J hJ => by rw [sum_const, (mem_powersetCard.1 hJ).2]
  rw [h, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨J, a⟩ hp
    obtain ⟨hJ, ha⟩ := mem_sigma.1 hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
    obtain ⟨h3, h4⟩ := mem_sdiff.1 ha
    exact mem_sigma.2 ⟨mem_powersetCard.2 ⟨insert_subset h3 h1, by
      rw [card_insert_of_notMem h4, h2]⟩, mem_insert_self _ _⟩
  · rintro ⟨J, a⟩ hp
    obtain ⟨hJ, ha⟩ := mem_sigma.1 hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
    exact mem_sigma.2 ⟨mem_powersetCard.2 ⟨(erase_subset _ _).trans h1, by
      rw [card_erase_of_mem ha, h2, Nat.add_sub_cancel]⟩,
      mem_sdiff.2 ⟨h1 ha, notMem_erase _ _⟩⟩
  · rintro ⟨J, a⟩ hp
    have h4 := (mem_sdiff.1 (mem_sigma.1 hp).2).2
    simp only [erase_insert h4]
  · rintro ⟨J, a⟩ hp
    simp only [insert_erase (mem_sigma.1 hp).2]
  · rintro ⟨J, a⟩ _
    rfl

/-- Leaving out no chord changes nothing. -/
theorem leaveOut_zero (x : Space ℂ 1) : leaveOut 0 x = x := by
  refine LinearMap.congr_fun (f := leaveOut 0) (g := LinearMap.id) (Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode ℂ hw, leaveOut_ofWords 0 hw, powersetCard_zero, sum_singleton,
    LinearMap.id_apply]
  simp

/-- **Leaving out one chord more**: every set of `k + 1` chords is left out in `k + 1` ways. -/
theorem leaveOut_one_leaveOut (k : ℕ) (x : Space ℂ 1) :
    leaveOut 1 (leaveOut k x) = ((k : ℂ) + 1) • leaveOut (k + 1) x := by
  refine LinearMap.congr_fun (f := (leaveOut 1).comp (leaveOut k))
    (g := ((k : ℂ) + 1) • leaveOut (k + 1)) (Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode ℂ hw, LinearMap.comp_apply, LinearMap.smul_apply,
    leaveOut_ofWords _ hw, leaveOut_ofWords _ hw, map_sum]
  have h := sum_powersetCard_insert (w 0).toFinset k fun J =>
    Space.ofWords ℂ fun c : Fin 1 => (w c).filter fun a => decide (a ∉ J)
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  refine sum_congr rfl fun J _ => ?_
  rw [leaveOut_ofWords 1 (hw.filterWords _), powersetCard_one, sum_map]
  refine sum_congr (by ext a; simp) fun a _ => ?_
  congr 1
  funext c
  rw [List.filter_filter]
  refine List.filter_congr fun b _ => ?_
  simp [not_or]

/-- **The deframing operator on a circle**: the chords that are left out are replaced by isolated
ones, with signs. -/
theorem deframe_eq_sum_leaveOut {n : ℕ} {x : Space ℂ 1} (hx : x ∈ Space.degree ℂ 1 n) :
    deframe ℂ 1 x = ∑ i ∈ range (n + 1),
      (-1 : ℂ) ^ i • (Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ i * leaveOut i x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hn : (w 0).toFinset.card = n := by
      have h := OnCircles.order_mk_eq_card hw
      have hL : (flat w).toFinset = (w 0).toFinset := by
        ext a
        simp [mem_flat]
      rw [← hL, ← h]
      exact hD
    rw [deframe_of, OnCircles.isolateSum_mk, selfLetters_one hw, sum_powerset, hn]
    refine sum_congr rfl fun i _ => ?_
    rw [← Space.ofWords_of_isCode ℂ hw, leaveOut_ofWords i hw, mul_sum, smul_sum]
    refine sum_congr rfl fun J hJ => ?_
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
    rw [Space.ofWords_isolate_eq_pow_mul ℂ hw fun a ha => List.mem_toFinset.1 (h1 ha), h2]
    congr 3
    funext c
    rw [Subsingleton.elim c 0]
  · simp
  · intro a b _ _ ha hb
    simp only [map_add, mul_add, smul_add, sum_add_distrib, ha, hb]
  · intro r a _ ha
    simp only [map_smul, mul_smul_comm, smul_comm _ r, ← smul_sum, ha]

end Pushoff

end Kontsevich

end
