/-
The chords at the ends of clusters are those of buildings.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitClusters
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.BuildingWord
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Chords of clusters

A cluster whose targets have their limits in a setting of compactness has at its small ends, from
the left to the right, the letters of a building over the cylinder at its large end.

## Main result

* `KnotContact.Compactness.IsCluster.isBuildingWord`
-/

open Set Filter Topology

namespace KnotContact.Compactness

/-- A sorted list consists of the fibres of a monotone function, one after the other. -/
theorem flatten_ofFn_filter {κ : Type*} [LinearOrder κ] {l : List κ} (hl : l.Pairwise (· < ·))
    {f : κ → ℝ} (hf : Monotone f) {Z : Finset ℝ} (hZ : ∀ i, f i ∈ Z) :
    (List.ofFn fun k : Fin Z.card => l.filter (f · = Z.orderEmbOfFin rfl k)).flatten = l := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_flatten.2 ⟨fun l' hl' => ?_,
    List.pairwise_ofFn.2 fun k k' hk i hi j hj => ?_⟩) hl fun i => ?_
  · obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hl'
    exact hl.filter _
  · have hi := of_decide_eq_true (List.mem_filter.1 hi).2
    have hj := of_decide_eq_true (List.mem_filter.1 hj).2
    refine lt_of_not_ge fun h => ?_
    have h1 := hf h
    rw [hi, hj] at h1
    exact ((Z.orderEmbOfFin rfl).lt_iff_lt.2 hk).not_ge h1
  · obtain ⟨k, hk⟩ : ∃ k, Z.orderEmbOfFin rfl k = f i := by
      have h := hZ i
      rwa [← Finset.mem_coe, ← Z.range_orderEmbOfFin rfl] at h
    simp only [List.mem_flatten, List.mem_ofFn', Set.mem_range, exists_exists_eq_and,
      List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨k, h, hk.symm⟩⟩

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {κ : Type}
  [LinearOrder κ] {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ}
  {e : κ → ι}

/-- **The chords of a cluster are those of a building.** -/
theorem IsCluster.isBuildingWord {X : Type*} {g : ι → X}
    {discs : X → ∀ k, (Fin k → X) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    (hd : ∀ T ∈ 𝒯₀, ∀ (Z : Finset ℝ) (c : ι) (e : ℝ → ι) (w : ℂ → Phase),
      HasCylinderEnds T L R V Z c e w → 0 < V.action c → (∀ a ∈ Z, 0 < V.action (e a)) →
        ∃ A, discs (g c) Z.card (fun i => g (e (Z.orderEmbOfFin rfl i))) A)
    (h : IsLimitSetting 𝒯 𝒯₀ L R V T) (hc : IsCluster 𝒯 L R V T u x ρ c p r e)
    (hp : ∀ᶠ n in atTop, StrictMono (p n)) (hc0 : 0 < V.action c) (hpos : ∀ i, 0 < V.action (e i))
    {l : List κ} (hl : l.Pairwise (· < ·)) (hl' : ∀ i, i ∈ l) :
    IsBuildingWord 1 FreeMonoid.of discs (g c) (FreeMonoid.ofList (l.map fun i => g (e i))) := by
  have := h.isSetting.finite
  have hwf : WellFounded (V.action ⁻¹'o (· < ·)) := Finite.wellFounded_of_trans_of_irrefl _
  induction c using hwf.induction generalizing κ T u x ρ p r e with
  | _ c ih =>
  have : Finite κ := finite_univ_iff.1 (l.finite_toSet.subset fun i _ => hl' i)
  by_cases hi : ∃ i, V.action (e i) = V.action c
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨rfl, h2⟩ := hc.eq_of_action_eq h hpos hi
    have h3 : l = [i] := List.Pairwise.eq_of_mem_iff (r := (· < ·)) hl (by simp) fun j => by
      simp [h2 j, hl' i]
    rw [h3]
    exact .letter _
  push Not at hi
  obtain ⟨φ, hφ, y, σ, s, t, hσs, T', hT', Z, e', w, f, hw, hf, hclu⟩ :=
    hc.exists_hasCylinderEnds h hpos hi
  obtain ⟨A, hA⟩ := hd T' hT' Z c e' w hw hc0 fun a ha => (hclu a ha).1
  have hmono : ∀ᶠ n in atTop, StrictMono fun i => (p (φ n) i - y n) / σ n := by
    filter_upwards [hφ.tendsto_atTop.eventually hp] with n hn i j hij
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hn hij) _) (hσs n).1
  have hfm : Monotone f := fun i j hij => le_of_tendsto_of_tendsto (hf i).2 (hf j).2
    (hmono.mono fun n hn => hn.monotone hij)
  have key : ∀ a ∈ Z, IsBuildingWord 1 FreeMonoid.of discs (g (e' a))
      (FreeMonoid.ofList ((l.filter (f · = a)).map fun i => g (e i))) := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := hclu a ha
    set l' := (l.filter (f · = a)).attachWith (fun i => f i = a) fun i hi =>
      of_decide_eq_true (List.mem_filter.1 hi).2
    have h4 : l'.map Subtype.val = l.filter (f · = a) := List.attachWith_map_subtype_val _
    have h5 := hl.filter (f · = a)
    rw [← h4, List.pairwise_map] at h5
    rw [← h4, List.map_map]
    exact ih (e' a) h2 ((h.comp hφ).scale fun n => inv_pos.2 (hσs n).2) h3
      (hmono.mono fun n hn i j hij => hn hij) h1 (fun i => hpos i) h5 fun i => by
        simpa [l', i.2] using hl' i
  convert IsBuildingWord.disc hA fun k => key _ (Z.orderEmbOfFin_mem rfl k) using 1
  simp only [arcWord, MonoidHom.one_apply, one_mul, mul_one]
  conv_lhs => rw [← flatten_ofFn_filter hl hfm fun i => (hf i).1]
  rw [List.map_flatten, FreeMonoid.ofList_flatten, List.map_map, List.map_ofFn]
  rfl

end KnotContact.Compactness
