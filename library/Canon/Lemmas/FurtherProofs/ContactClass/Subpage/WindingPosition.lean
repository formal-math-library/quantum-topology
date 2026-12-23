/-
Winding circles off a closed set, in general position.
-/
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.WindingOff
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.FixedPosition

/-!
# Winding position off a closed set

Disjoint circles are wound round some of them by an isotopy that fixes a closed set, which the
circles may cross, and end in general position to further circles.  The tips of the fingers are a
winding witness of a system of circles and a second system.

## Main results

* `FurtherProofs.ContactClass.exists_windingTips_fixing`: the isotopy and the tips.
* `FurtherProofs.ContactClass.exists_winding_fixing`: the witness of two systems.
-/

open Set Function Filter Topology FloerAnalysis MOV HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **Winding some circles off a closed set.**  The circles of `β` with indices `m i` leave the
closed set `C`, the others lie in it.  An isotopy that fixes `C` makes all circles transverse to
the curves `b` and has tips `Q` of fingers to the basepoint `w` inside the room `U`. -/
theorem exists_windingTips_fixing {n : ℕ} {β : Fin n → Circle → S}
    (hβ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β k))
    (hdis : Pairwise fun k l => Disjoint (range (β k)) (range (β l)))
    {κ : Type*} [Finite κ] {b : κ → Circle → S} (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j))
    (hx : ∀ k j s t, β k s = b j t →
      (conj (HeegaardFloer.velocity (β k) s) * HeegaardFloer.velocity (b j) t).im ≠ 0)
    {C : Set S} (hC : IsClosed C) {ι : Type*} [Fintype ι] {m : ι → Fin n}
    {F : Isotopy.CutFamily S ι} (hF : ∀ i, F.curve i = range (β (m i)))
    (hfix : ∀ k, k ∉ range m → range (β k) ⊆ C) (hconn : IsPreconnected (C ∪ F.union)ᶜ)
    (hcut : ∀ i, ¬F.curve i ⊆ C) {U : Set S} (hU : IsOpen U) {w : S}
    (hw : ∃ p ∈ closure Cᶜ, JoinedIn (U ∩ (C \ F.union)) w p) (N : ℕ) :
    ∃ (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) C) (Q : Set S),
      (∀ k j s t, D.map 1 (β k s) = b j t →
        (conj (HeegaardFloer.velocity (D.map 1 ∘ β k) s) *
          HeegaardFloer.velocity (b j) t).im ≠ 0) ∧
      Q ⊆ U \ (F.comap (D.back 1)).union ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∈ Q, ∃ γ : Path w y, (∀ t, γ t ∈ U) ∧
        Isotopy.crossing ((F.comap (D.back 1)).isCut i) γ = e * N ∧
        ∀ j, j ≠ i → Isotopy.crossing ((F.comap (D.back 1)).isCut j) γ = 0 := by
  have hlp : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hwC : w ∈ C := let ⟨_, _, h⟩ := hw; h.source_mem.2.1
  obtain ⟨O, A, Q, hO, hCO, hQf, hQC, hQF, hQU, htip⟩ := Isotopy.exists_windingFingers_off
    (I := 𝓘(ℝ, ℂ)) (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) F hC hconn
    (fun i => not_subset.1 (hcut i)) hU hw N
  -- the circles after the fingers
  let β₁ : Fin n → Circle → S := fun k => A.map 1 ∘ β k
  have hβ₁ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β₁ k) := fun k =>
    (hβ k).diffeomorph_comp (A.map 1)
  have hd₁ : Pairwise fun k l => Disjoint (range (β₁ k)) (range (β₁ l)) := fun k l hkl => by
    simp only [β₁, range_comp]
    exact disjoint_image_of_injective (A.map 1).injective (hdis hkl)
  set F₁ := F.comap (A.back 1)
  have hF₁ : ∀ i s, β₁ (m i) s ∈ F₁.curve i := fun i s => by
    show A.back 1 (A.map 1 (β (m i) s)) ∈ F.curve i
    rw [A.back_one_map, hF]
    exact mem_range_self s
  -- general position
  have hloc : ∀ k s, β₁ k s ∈ O → β k s = β₁ k s := fun k s h =>
    (A.map 1).injective (A.map_eq_self 1 _ h).symm
  have hmem : ∀ k s, β₁ k s ∈ O ∪ F₁.unionᶜ → β₁ k s ∈ O := fun k s h => h.elim id fun h => by
    by_cases hk : k ∈ range m
    · obtain ⟨i, rfl⟩ := hk
      exact absurd (F₁.mem_union.2 ⟨i, hF₁ i s⟩) h
    · have hkC : β k s ∈ O := hCO (hfix k hk (mem_range_self s))
      show A.map 1 (β k s) ∈ O
      rwa [A.map_eq_self 1 _ hkC]
  obtain ⟨B, hB⟩ := exists_transverse_fixing (b := b) hβ₁ hd₁ hb (hC.union hQf.isClosed)
    (hO.union F₁.isClosed_union.isOpen_compl)
    (union_subset_union hCO fun q hq h => disjoint_left.1 hQF hq h) fun k j s t hst hs => by
      have hsO := hmem k s hs
      have hv : HeegaardFloer.velocity (β₁ k) s = HeegaardFloer.velocity (β k) s := by
        have hc : Continuous fun θ : ℝ => β₁ k (s * Circle.exp θ) :=
          (hβ₁ k).isEmbedding.continuous.comp (continuous_const.mul Circle.exp.continuous)
        have h0 : β₁ k (s * Circle.exp 0) ∈ O := by simpa using hsO
        rw [HeegaardFloer.velocity, HeegaardFloer.velocity, hloc k s hsO]
        refine EventuallyEq.deriv_eq ?_
        filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h0)] with θ hθ
        rw [hloc k _ hθ]
      rw [hv]
      exact hx k j s t ((hloc k s hsO).trans hst)
  obtain ⟨D, hD⟩ := (A.restrict hCO).exists_trans (subset_union_left (t := Q)) B
  have hDβ : ∀ k, D.map 1 ∘ β k = B.map 1 ∘ β₁ k := fun k => funext fun u => (hD (β k u)).1
  have hcut' : ∀ i, (F.comap (D.back 1)).cut i = (F₁.comap (B.back 1)).cut i := fun i =>
    funext fun z => congrArg (F.cut i) (hD z).2
  have hkeep : ∀ {y} (_ : y ∈ Q) (γ : Path w y) i,
      Isotopy.crossing ((F.comap (D.back 1)).isCut i) γ = Isotopy.crossing (F₁.isCut i) γ :=
    fun hy γ i => (Isotopy.crossing_congr _ ((F₁.comap (B.back 1)).isCut i) (hcut' i) γ).trans
      (Isotopy.crossing_comp_eq_self (e := B.back) B.continuous_back B.back_zero (F₁.isCut i)
        (fun t => B.back_eq_self t (Or.inl hwC)) (fun t => B.back_eq_self t (Or.inr hy)) γ)
  refine ⟨D, Q, fun k j s t hst => ?_, fun q hq => ⟨hQU hq, fun h => ?_⟩, fun i e he => ?_⟩
  · rw [hDβ]
    exact hB k j s t ((hD _).1.symm.trans hst)
  · obtain ⟨i, hi⟩ := (F.comap (D.back 1)).mem_union.1 h
    refine disjoint_left.1 hQF hq (F₁.mem_union.2 ⟨i, ?_⟩)
    have hi' : D.back 1 q ∈ F.curve i := hi
    rw [(hD q).2, B.back_eq_self 1 (Or.inr hq)] at hi'
    exact hi'
  · obtain ⟨y, hy, γ, hγ, h1, h2⟩ := htip i e he
    exact ⟨y, hy, γ, hγ, (hkeep hy γ i).trans h1, fun j hj => (hkeep hy γ j).trans (h2 j hj)⟩

variable {n : ℕ} {α β : Fin n → Circle → S} {avoid C : Set S} {w : S}

/-- **Winding position off a closed set.** -/
theorem exists_winding_fixing (hα : IsSystem avoid α) (hβ : IsSystem avoid β) (hab : Crosses α β)
    (hC : IsClosed C) (hF : IsPreconnected (C ∪ ⋃ i, range (β i))ᶜ) (hcut : ∀ i, ¬range (β i) ⊆ C)
    (hx : ∃ p ∈ closure Cᶜ, JoinedIn (C \ ((⋃ i, range (α i)) ∪ ⋃ i, range (β i))) w p)
    {F G : Isotopy.CutFamily S (Fin n)} (hFβ : ∀ i, F.curve i = range (β i))
    (hGα : ∀ i, G.curve i = range (α i)) (N : ℕ) :
    ∃ (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) C) (F' : Isotopy.CutFamily S (Fin n)) (Q : Set S),
      Crosses α (fun i => D.map 1 ∘ β i) ∧ (∀ i, F'.curve i = range (D.map 1 ∘ β i)) ∧
      (∀ v, ∃ g : C(S, ℝ), ∀ x, (F'.combo v x : AddCircle (1 : ℝ)) =
        ((g x + F.combo v x : ℝ) : AddCircle (1 : ℝ))) ∧
      Q ⊆ (F'.union ∪ G.union)ᶜ ∧ Isotopy.IsWindingWitness F' G {w} Q N := by
  have hlp : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hFu : F.union = ⋃ i, range (β i) := by simp only [Isotopy.CutFamily.union, hFβ]
  have hGu : G.union = ⋃ i, range (α i) := by simp only [Isotopy.CutFamily.union, hGα]
  obtain ⟨p, hp, hwp⟩ := hx
  have hwG : w ∉ G.union := fun h => hwp.source_mem.2 (Or.inl (hGu ▸ h))
  obtain ⟨D, Q, htr, hQ, htip⟩ := exists_windingTips_fixing (m := id) hβ.isSmoothEmbedding
    hβ.disjoint (fun j => (hα.isSmoothEmbedding j).contMDiff) (crosses_symm hab) hC hFβ
    (fun k hk => absurd (mem_range_self k) hk) (by rwa [hFu]) (fun i => hFβ i ▸ hcut i)
    G.isClosed_union.isOpen_compl ⟨p, hp, hwp.mono fun x hx =>
      ⟨fun h => hx.2 (Or.inl (hGu ▸ h)), hx.1, fun h => hx.2 (Or.inr (hFu ▸ h))⟩⟩ N
  refine ⟨D, F.comap (D.back 1), Q, crosses_symm htr, fun i => ?_,
    fun v => Isotopy.exists_combo_comap_eq (F := F) D.continuous_back D.back_zero v,
    fun q hq => fun h => h.elim (hQ hq).2 (hQ hq).1,
    Isotopy.isWindingWitness_of_crossing (fun i e he => ?_) fun y hy => ⟨w, rfl,
      (G.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
        ⟨⟨w, hwG⟩, hGu ▸ hα.isPreconnected_compl⟩).joinedIn w hwG y hy⟩⟩
  · ext x
    show D.back 1 x ∈ F.curve i ↔ _
    rw [hFβ]
    exact ⟨fun ⟨u, hu⟩ => ⟨u, by show D.map 1 (β i u) = x; rw [hu, D.map_back_one]⟩,
      fun ⟨u, hu⟩ => ⟨u, by rw [← hu]; exact (D.back_one_map _).symm⟩⟩
  · obtain ⟨y, hy, γ, hγ, h⟩ := htip i e he
    exact ⟨w, rfl, y, hy, γ, hγ, h⟩

end FurtherProofs.ContactClass

end
