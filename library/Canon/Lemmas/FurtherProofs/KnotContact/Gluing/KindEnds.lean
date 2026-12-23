/-
Numbered ends for hanging and covered buildings of kinds of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindStars
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearlyAffine
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NumberedBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarWords
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Maps

/-!
# Numbered ends for kinds of discs

The discs near a building of rigid discs are numbered by the length of the neck, among the discs
with the word of the building.  This holds for the discs of a link with one disc hanging, and for
those of a cobordism also with discs at all punctures.

## Main results

* `KnotContact.DiscKind.IsRealised.exists_isNumberedEnd`: buildings of discs of a setting.
* `KnotContact.DiscKind.Count.exists_isNumberedEnd_hangingNhd`,
  `KnotContact.DiscKind.Count.exists_isNumberedEnd_coveredNhd`: buildings of counted discs.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

namespace DiscKind

open Compactness Gluing

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ δ' : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}
  {N : Phase → Phase} {κ₀ : ℤ →+ ℤ} {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X}
  {w : ChordWord Y} {m : ℤ} {κ : HalfMap → (UpperHalfPlane → Phase) → ℤ} {σ : ℤ} {ν : Type}
  [Finite ν] {k n : ℕ} {k' n' : ν → ℕ} {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)}
  {p : ν → Fin k} {e : Fin k → ι} {e' : ∀ i, Fin (k' i) → ι} {T' : ℝ → Target}

/-- **The discs near a building are numbered**, among those with the word of the building. -/
theorem IsRealised.exists_isNumberedEnd (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y)
    (h : IsFramedSetting 𝒯 L R V F) (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (hs : IsStar 𝒯 L R V N δ' D E p (x a) e e' T') (hδ : δ' ∈ Ioo 0 δ) {l : StarIndex p k' → Y}
    (hl : ∀ j, starEnds p e e' j = y (l j)) {S₀ S₁ : Subgroup ℝˣ} (hD : D.IsSlice N S₀)
    (hE : ∀ i, (E i).IsSlice N S₁) (hS : 𝒟.scalings = S₀ ⊓ S₁)
    (hS' : S₀ = Units.posSubgroup ℝ ∧ S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ ∧ Nat.card ν = 1)
    (hT' : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T' s).IsSame (T.scale (Real.exp (-b))))
    {A : Fin (k + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.map D.point (fun i => F (e i)) (F (x a)) A)
    {A' : ∀ i, Fin (k' i + 1) → Fin 3 → ℤ} (hA' : ∀ i, S.HasClasses (E i).map (E i).point
      (fun j => F (e' i j)) (F (e (p i))) (A' i)) {v : Fin k → ChordWord Y} {t : Fin k → ℤ}
    (hv : ∀ i, v (p i) = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1))
      (fun j => l (.inr ⟨i, j⟩)) ∧ t (p i) = κ₀ (∑ j, A' i j 2))
    (hv' : ∀ i, v i.1 = chordLetter (l (.inl i)) ∧ t i.1 = 0)
    (hw : w = substWord (fun j => ofAdd (A j 0, A j 1)) v) (hm : m = κ₀ (∑ j, A j 2) + ∑ i, t i)
    {u₀ : HalfMap} {u₁ : ν → HalfMap} (hu₀ : ∀ z : ℍ, u₀ z = D.map z)
    (hu₁ : ∀ i, ∀ z : ℍ, u₁ i z = (E i).map z)
    {Nb : ℝ → Set (𝒟.Moduli a w m)}
    (hNb : ∀ ε, Nb ε = buildingNhd {b | b ∈ S₀ ∧ (S₁ = ⊥ → (b : ℝ) < ε)}
      {b | b ∈ S₁ ∧ (S₀ = ⊥ → ε⁻¹ < (b : ℝ))} _ u₀ u₁
      (fun i => ((D.point (p i) : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε) (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsNeckDirection N D E p S₀ S₁ (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ Nb G u σ := by
  obtain ⟨K₀, j, hj, hprod⟩ := exists_order (k' := k') (E := E) hs.injective
    fun i => (hs.isSpread_lower i).2
  have h0 : ∀ {r : ℕ} {c : Fin r → Y}, List.ofFn c = List.ofFn (fun i => l (j i)) →
      cylinderMaps T L R V (x a) (fun i => y (c i)) ⊆
        cylinderMaps T L R V (x a) fun i => y (l (j i)) := by
    intro r c hc
    cases List.ofFn_inj'.1 hc
    exact subset_rfl
  have h1 : 𝒟.maps a w m ⊆ cylinderMaps T L R V (x a) fun i => y (l (j i)) := by
    rintro u ⟨d, β, rfl, hd, hwd, rfl⟩
    obtain ⟨hb, u, hu, hdisc, -⟩ := h𝒟.exists_isEndDisc d
    refine h0 ?_ ⟨_, u, hb, hdisc, hu⟩
    refine FreeMonoid.ofList.injective ?_
    rw [← prod_ofFn_of, ← prod_ofFn_of, ← snd_alternatingWord β, ← hwd, hw, snd_substWord]
    refine (hprod (fun i => FreeMonoid.of (l i)) (fun i => Monoid.Coprod.snd (v i)) (fun i => ?_)
      fun i => ?_).symm
    · rw [(hv i).1, snd_alternatingWord]
    · rw [(hv' i).1]
      exact Monoid.Coprod.snd_apply_inr _
  have h2 : ∀ v : ℕ → HalfMap, (∀ m, v m ∈ cylinderMaps T L R V (x a) fun i => y (l (j i))) →
      TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v →
        ∀ᶠ n in atTop, v n ∈ 𝒟.maps a w m := by
    intro f hf hf'
    choose b u hb hu hfu using hf
    choose B hB using fun n => (h.isFramedDisc (hu n)).exists_hasClasses (hb n)
    filter_upwards [hs.eventually_arcWord_eq h hA hA' hT hT' j (fun i => (hl _).symm) hj hb hu hfu
      hf' hB] with n hn
    have h3 := hn (wordValue κ₀ Y) (commute_wordValue κ₀)
      (h𝒟.eq_zero_or.imp (fun h4 i => by rw [wordValue_fibre, h4]; rfl) fun h4 => h4 (hu n))
      (fun i => (chordLetter (l i), ofAdd 0)) (fun i => (v i, ofAdd (t i))) (fun i => ?_)
      fun i => ?_
    · rw [arcWord_wordValue, arcWord_wordValue, Prod.mk.injEq] at h3
      obtain ⟨h3, h4⟩ := h3
      rw [substWord_chordLetter _ fun i => l (j i)] at h3
      rw [ofAdd.apply_eq_iff_eq, Finset.sum_const_zero, add_zero] at h4
      rw [hw, hm, ← h3, ← h4]
      exact h𝒟.mem_maps_iff.2 ⟨b n, u n, B n, hb n, hu n, hfu n, hB n, rfl, rfl⟩
    · rw [arcWord_wordValue κ₀ (A' i) fun j => chordLetter (l (.inr ⟨i, j⟩)), (hv i).1, (hv i).2]
      simp [substWord_chordLetter]
    · rw [(hv' i).1, (hv' i).2]
  have h3 : ∀ {W : HalfMap} {T₁ : Target} {r : ℕ} {b : Fin r → ℝ} {c : ι} {f : Fin r → ι}
      {u : ℂ → Phase}, (∀ z : ℍ, W z = u z) → T₁ ∈ 𝒯 ∧ IsEndDisc T₁ L R V b c f u →
        0 < V.action c → IsNearlyAffine (𝒟.maps a w m) T T₁ W :=
    fun hW hu hc f g s hf => isNearlyAffine_of_action_pos h.toIsSetting hT hu.1
      (fun i => h𝒟.action_pos.2 (l (j i))) hW hu.2 hc (x a) f g s fun n => h1 (hf n)
  exact hs.exists_isNumberedEnd_buildingNhd hG hδ hD hE hS hS' hT hT' j (fun i => (hl _).symm) hj h1
    h2 hu₀ hu₁ (h3 hu₀ hs.isEndDisc hs.action_pos.1)
    (fun i => h3 (hu₁ i) (hs.isEndDisc_lower i) (hs.action_pos.2 i)) hNb hσ hκ

section

variable {back : HalfMap → HalfMap} {d : 𝒟.Disc} {r : ℕ} {D : MarkedDisc (𝒟.arity d) r}

/-- The classes of the arcs of a marked disc. -/
theorem IsMarked.exists_hasClasses (hD : 𝒟.IsMarked back 𝒯 T L R V N x y d D)
    (h𝒟 : 𝒟.IsRealised back T L R V F κ₀ x y) {β : Fin (𝒟.arity d + 1) → Multiplicative (ℤ × ℤ)}
    (hd : 𝒟.HasArcs d β m) :
    ∃ A, S.HasClasses D.map D.point (fun i => F (y (𝒟.chord d i))) (F (x (𝒟.top d))) A ∧
      (β = fun j => ofAdd (A j 0, A j 1)) ∧ m = κ₀ (∑ j, A j 2) := by
  obtain ⟨-, u, hu, hdisc, harcs⟩ := h𝒟.exists_isEndDisc d
  obtain ⟨A, hA, hA'⟩ := (harcs _ _).1 hd
  have h1 := hD.isEndDisc
  rw [hD.point] at h1 ⊢
  exact ⟨A, hA.congr fun z => hdisc.eq_of_eq h1 fun z => (hu z).symm.trans (hD.map z), hA'⟩

/-- A marked disc is a slice. -/
theorem IsMarked.isSlice (hD : 𝒟.IsMarked back 𝒯 T L R V N x y d D)
    (h𝒟 : 𝒟.IsRealised back T L R V F κ₀ x y) (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯) :
    D.IsSlice N 𝒟.scalings := by
  have hpos := posSubgroup_ne_bot
  obtain rfl := hD.target
  refine hD.isRegular.isSlice hG ⟨hT, hD.isEndDisc⟩ (hD.card.imp_right ?_)
  refine fun h1 => ⟨h1.1, h1.2, ?_, hD.action_lt (h1.1.symm ▸ hpos)⟩
  exact (h𝒟.hasScalings.resolve_right fun h2 => hpos (h1.1.symm.trans h2.1)).2

end

namespace Count

/-- **The discs near a building with one disc hanging are numbered.**  Where covectors are short,
the target is that of the lower data. -/
theorem exists_isNumberedEnd_hangingNhd {C : 𝒟.Count} (h : IsFramedSetting 𝒯 L R V F)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {𝒟₀ : DiscKind Y Y} (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ₀ y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
      ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {C₀ : 𝒟₀.Count} (t : C.Hanging C₀ a w m) {n n' : ℕ}
    {D : MarkedDisc (𝒟.arity (C.disc t.1.1)) n} (hD : 𝒟.IsMarked id 𝒯 T L R V N x y _ D)
    {E : MarkedDisc (𝒟₀.arity (C₀.disc t.1.2.2)) n'} (hE : 𝒟₀.IsMarked id 𝒯 T₀ L R V N y y _ E)
    (hσ : σ = 1 ∨ σ = -1) (hκ : IsNeckDirection N D (fun _ : Unit => E) (fun _ => t.1.2.1)
      𝒟.scalings 𝒟₀.scalings (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (hangingNhd t) G u σ := by
  obtain ⟨A, hA, hβ, hf⟩ := hD.exists_hasClasses h𝒟 (C.hasArcs t.1.1)
  obtain ⟨A', hA', hβ', hf'⟩ := hE.exists_hasClasses h𝒟₀ (C₀.hasArcs t.1.2.2)
  rw [C.top_eq t.1.1] at hA
  rw [C₀.top_eq t.1.2.2] at hA'
  obtain ⟨δ', hδ', hs⟩ := exists_isStar_hanging hG hT h𝒟 hT₀ h𝒟₀ hS₀ hlow t hD hE Unit
  refine h𝒟.exists_isNumberedEnd h hG hT hs hδ' (l := Sum.elim
      (fun j => 𝒟.chord (C.disc t.1.1) j) fun j => 𝒟₀.chord (C₀.disc t.1.2.2) j.2) ?_
    (hD.isSlice h𝒟 hG hT) (fun _ => hE.isSlice h𝒟₀ hG hT₀) ?_ (.inr ⟨hS₀, by simp⟩) ?_ hA
    (fun _ => hA') (v := Function.update (fun i => chordLetter (𝒟.chord (C.disc t.1.1) i)) t.1.2.1
      (C₀.toDiscCount.word t.1.2.2)) (t := Pi.single t.1.2.1 (C₀.fibre t.1.2.2)) ?_ ?_ ?_ ?_
    (u₀ := 𝒟.map (C.disc t.1.1)) (u₁ := fun _ => 𝒟₀.map (C₀.disc t.1.2.2)) hD.map
    (fun _ => hE.map) ?_ hσ hκ
  · rintro (j | ⟨i, j⟩) <;> rfl
  · rw [hS₀]
    exact (hlow.elim (fun h1 => by rw [h1.1, inf_idem]) fun h1 => by rw [h1.1, bot_inf_eq])
  · exact fun s b hb _ => h𝒟.hasScalings.isSame_scale_exp hb
  · refine fun _ => ⟨?_, ?_⟩
    · rw [Function.update_self, ← hβ']
      rfl
    · rw [Pi.single_eq_same, hf']
  · intro i
    have hi : i.1 ≠ t.1.2.1 := fun h1 => i.2 ⟨(), h1.symm⟩
    exact ⟨Function.update_of_ne hi _ _, Pi.single_eq_of_ne hi _⟩
  · rw [← hβ]
    exact t.2.1.symm
  · rw [← hf, Finset.univ.sum_pi_single', if_pos (Finset.mem_univ _)]
    exact t.2.2.symm
  · intro ε
    have h1 : {b : ℝˣ | b ∈ 𝒟.scalings ∧ (𝒟₀.scalings = ⊥ → (b : ℝ) < ε)} = 𝒟.scalings :=
      ext fun b => and_iff_left fun h1 => (posSubgroup_ne_bot (hS₀.symm.trans h1)).elim
    rw [h1, hD.point]
    rfl

/-- **The discs near a building with discs at all punctures are numbered.**  Where covectors are
long, the target is that of the upper data. -/
theorem exists_isNumberedEnd_coveredNhd {𝒟 : DiscKind X Y} {C : 𝒟.Count}
    (h : IsFramedSetting 𝒯 L R V F) (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y) (hS : 𝒟.scalings = ⊥) {T₁ : Target} (hT₁ : T₁ ∈ 𝒯)
    {back : HalfMap → HalfMap} {𝒟₁ : DiscKind X X} (h𝒟₁ : 𝒟₁.IsRealised back T₁ L R V F κ₀ x x)
    (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {C₁ : 𝒟₁.Count} (t : C₁.Covered C a w m) {n : ℕ}
    {D : MarkedDisc (𝒟₁.arity (C₁.disc t.1.1)) n} (hD : 𝒟₁.IsMarked back 𝒯 T₁ L R V N x x _ D)
    {n' : Fin (𝒟₁.arity (C₁.disc t.1.1)) → ℕ}
    {E : ∀ i, MarkedDisc (𝒟.arity (C.disc (t.1.2 i))) (n' i)}
    (hE : ∀ i, 𝒟.IsMarked id 𝒯 T L R V N x y _ (E i)) (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsNeckDirection N D E id 𝒟₁.scalings 𝒟.scalings (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (coveredNhd back t) G u σ := by
  obtain ⟨A, hA, hβ, hf⟩ := hD.exists_hasClasses h𝒟₁ (C₁.hasArcs t.1.1)
  choose A' hA' hβ' hf' using fun i => (hE i).exists_hasClasses h𝒟 (C.hasArcs (t.1.2 i))
  rw [C₁.top_eq] at hA
  simp only [C.top_eq] at hA'
  obtain ⟨δ', hδ', hs⟩ := exists_isStar_covered hG hT h𝒟 hT₁ h𝒟₁ hS₁ htop t hD hE
  refine h𝒟.exists_isNumberedEnd h hG hT hs hδ' (l := fun j => j.elim (fun j => (j.2 ⟨j, rfl⟩).elim)
      fun j => 𝒟.chord (C.disc (t.1.2 j.1)) j.2) ?_
    (hD.isSlice h𝒟₁ hG hT₁) (fun i => (hE i).isSlice h𝒟 hG hT) ?_ (.inl ⟨hS₁, hS⟩) ?_ hA
    hA' (v := fun i => C.toDiscCount.word (t.1.2 i)) (t := fun i => C.fibre (t.1.2 i)) ?_ ?_ ?_ ?_
    (u₀ := back (𝒟₁.map (C₁.disc t.1.1))) (u₁ := fun i => 𝒟.map (C.disc (t.1.2 i))) hD.map
    (fun i => (hE i).map) ?_ hσ hκ
  · rintro (j | ⟨i, j⟩)
    · exact (j.2 ⟨j, rfl⟩).elim
    · rfl
  · rw [hS, inf_bot_eq]
  · intro s b _ hb
    rw [eq_neg_of_add_eq_zero_right (hb hS)]
    exact .refl _
  · exact fun i => ⟨hβ' i ▸ rfl, hf' i⟩
  · exact fun i => (i.2 ⟨i, rfl⟩).elim
  · rw [← hβ]
    exact t.2.1.symm
  · rw [← hf]
    exact t.2.2.symm
  · intro ε
    have h1 : {b : ℝˣ | b ∈ 𝒟.scalings ∧ (𝒟₁.scalings = ⊥ → ε⁻¹ < (b : ℝ))} = 𝒟.scalings :=
      ext fun b => and_iff_left fun h1 => (posSubgroup_ne_bot (hS₁.symm.trans h1)).elim
    have h2 : {b : ℝˣ | b ∈ 𝒟₁.scalings ∧ (𝒟.scalings = ⊥ → (b : ℝ) < ε)} =
        {b | b ∈ 𝒟₁.scalings ∧ (b : ℝ) < ε} := by
      simp [hS]
    rw [h1, h2, hD.point]
    rfl

end Count

end DiscKind

end KnotContact

end
