/-
Numbered ends for buildings that split between two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchWords
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DoubleEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.TurnedDiscs

/-!
# Numbered ends for branches

Discs with two positive punctures may break so that the two positive punctures are on different
discs.  The discs near such a building of rigid discs are numbered by the length of its necks.

## Main results

* `KnotContact.DiscKind.IsRealisedDouble.exists_branch_order`: the discs with the word of a branch.
* `KnotContact.DiscKind.IsRealisedDouble.exists_isNumberedEnd_branch`: they are numbered.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.DiscKind

open Compactness Gluing

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {N : Phase → Phase} {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {x : X → ι}
  {y : Y → ι} {a : X × X} {w : ChordWord Y} {m : ℤ} {ν : Type} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ν → ℕ}
  {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀}
  {p : ν → Fin k₁} {e₀ : Fin k₀ → ι} {e₁ : Fin k₁ → ι} {e' : ∀ i, Fin (k' i) → ι} {s : ℝ}

/-- **The discs near a branch**, among those with the same ends, are those with the word of the
branch.  The second positive puncture is the last one of those that remain, and has the letter
`none`. -/
theorem IsRealisedDouble.exists_branch_order
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (h : IsFramedSetting 𝒯 L R V F)
    (hb : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p (x a.1) e₀ e₁ e' s T)
    (hf : V.action (flip (x a.2)) < 0 ∧ ((F (flip (x a.2))).curve 0).1 = q ∧
      ((F (flip (x a.2))).curve Real.pi).1 ≠ q)
    {l : BranchIndex p₀ p k' → Option Y}
    (hl : ∀ j, branchEnds p₀ p e₀ e₁ e' j = (l j).elim (flip (x a.2)) y)
    (hl' : ∀ j, ∀ c ∈ l j, IsPure K V (y c)) {j₀ : BranchIndex p₀ p k'}
    (hj₀ : ∀ j, l j = none ↔ j = j₀) (hlast : ∀ j, branchLevel p₀ p k' j < branchLevel p₀ p k' j₀ ∨
      branchLevel p₀ p k' j = branchLevel p₀ p k' j₀ ∧
        branchPoint D₀ D₁ E p₀ p j ≤ branchPoint D₀ D₁ E p₀ p j₀)
    {S₀ : Subgroup ℝˣ} (hS : S₀ = ⊥ ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    {A₀ : Fin (k₀ + 1) → Fin 3 → ℤ}
    (hA₀ : S.HasClasses D₀.map D₀.point (fun i => F (e₀ i)) (F (x a.1)) A₀)
    {A₁ : Fin (k₁ + 1) → Fin 3 → ℤ}
    (hA₁ : S.HasClasses D₁.map D₁.point (fun i => F (e₁ i)) (F (e₀ p₀)) A₁)
    {A' : ∀ i, Fin (k' i + 1) → Fin 3 → ℤ} (hA' : ∀ i, S.HasClasses (E i).map (E i).point
      (fun j => F (e' i j)) (F (e₁ (p i))) (A' i)) {v₀ : Fin k₀ → ChordWord (Option Y)}
    {v₁ : Fin k₁ → ChordWord (Option Y)}
    (hv₀ : v₀ p₀ = substWord (fun j => ofAdd (A₁ j 0, A₁ j 1)) v₁)
    (hv₀' : ∀ i : {j // j ≠ p₀}, v₀ i = chordLetter (l (.inl i)))
    (hv₁ : ∀ i, v₁ (p i) = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1))
      fun j => l (.inr (.inr ⟨i, j⟩)))
    (hv₁' : ∀ i : {j // j ∉ range p}, v₁ i = chordLetter (l (.inr (.inl i))))
    (hw : w = readWord Y (substWord (fun j => ofAdd (A₀ j 0, A₀ j 1)) v₀) 1) (hm : m = 0) :
    ∃ (k : ℕ) (j : Fin k ≃ BranchIndex p₀ p k') (e : Fin k → ι),
      (∀ i, e i = branchEnds p₀ p e₀ e₁ e' (j i)) ∧
      (∀ i i', i < i' → branchLevel p₀ p k' (j i) < branchLevel p₀ p k' (j i') ∨
        branchLevel p₀ p k' (j i) = branchLevel p₀ p k' (j i') ∧
          branchPoint D₀ D₁ E p₀ p (j i) < branchPoint D₀ D₁ E p₀ p (j i')) ∧
      𝒟.maps a w m ⊆ cylinderMaps T L R V (x a.1) e ∧
      ∀ v : ℕ → HalfMap, (∀ n, v n ∈ cylinderMaps T L R V (x a.1) e) →
        TendstoBranch D₀ D₁ E p₀ p S₀ s v → ∀ᶠ n in atTop, v n ∈ 𝒟.maps a w m := by
  obtain ⟨k, j, hj, hprod⟩ := hb.exists_order
  -- the second positive puncture is the last one
  obtain ⟨i₀, rfl⟩ := j.surjective j₀
  have hi₀ (i) : i ≤ i₀ := le_of_not_gt fun hi => by
    rcases hj _ _ hi with h1 | h1 <;> rcases hlast (j i) with h2 | h2
    exacts [h1.asymm h2, h1.ne' h2.1, h2.ne' h1.1, h1.2.not_ge h2.2]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i₀).ne'
  obtain rfl : Fin.last k = i₀ := (hi₀ _).antisymm (Fin.le_last _)
  have h0 (i : Fin k) : ∃ c, l (j i.castSucc) = some c := Option.ne_none_iff_exists'.1 fun h0 =>
    i.castSucc_lt_last.ne (j.injective ((hj₀ _).1 h0))
  choose c hc using h0
  have hlc : (fun i => l (j i)) = (Fin.snoc (fun i => some (c i)) none : Fin (k + 1) → Option Y) :=
    funext (Fin.lastCases (by simp [(hj₀ _).2 rfl]) fun i => by simp [hc])
  have he (i) : (Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k + 1) → ι) i =
      branchEnds p₀ p e₀ e₁ e' (j i) := by
    induction i using Fin.lastCases with
    | last => simp [hl, (hj₀ _).2 rfl]
    | cast i => simp [hl, hc]
  -- the word of the building
  obtain ⟨β, hβ⟩ : ∃ β : Fin (k + 1 + 1) → Multiplicative (ℤ × ℤ),
      substWord (fun j => ofAdd (A₀ j 0, A₀ j 1)) v₀ = alternatingWord β fun i => l (j i) := by
    obtain ⟨k₁, β, c₁, h1⟩ :=
      exists_eq_alternatingWord (substWord (fun j => ofAdd (A₀ j 0, A₀ j 1)) v₀)
    have h2 : List.ofFn c₁ = List.ofFn fun i => l (j i) := FreeMonoid.ofList.injective (by
      rw [← prod_ofFn_of, ← prod_ofFn_of, ← snd_alternatingWord β, ← h1, snd_substWord]
      refine (hprod (fun i => FreeMonoid.of (l i)) (fun i => Monoid.Coprod.snd (v₀ i))
        (fun i => Monoid.Coprod.snd (v₁ i)) ?_ (fun i => ?_) (fun i => ?_) fun i => ?_).symm
      · rw [hv₀, snd_substWord]
      · rw [hv₀']
        exact Monoid.Coprod.snd_apply_inr _
      · rw [hv₁, snd_alternatingWord]
      · rw [hv₁']
        exact Monoid.Coprod.snd_apply_inr _)
    cases List.ofFn_inj'.1 h2
    exact ⟨β, h1⟩
  rw [hβ, hlc, readWord_alternatingWord] at hw
  subst hw hm
  refine ⟨_, j, _, he, hj, fun v hv => ?_, fun f hf₀ hf' => ?_⟩
  · obtain ⟨b, b', u, -, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
    exact ⟨_, u, hu.1, hu.2.1, hvu⟩
  choose b u hb' hu hfu using hf₀
  choose B hB using fun n => (h.isFramedDisc (hu n)).exists_hasClasses (hb' n)
  filter_upwards [hb.eventually_arcWord_eq h hA₀ hA₁ hA' hS j he hj hb' hu hfu hf' hB] with n hn
  have h3 := hn (wordValue 0 (Option Y)) (commute_wordValue 0)
    (.inl fun i => wordValue_fibre _ _ _) (fun i => (chordLetter (l i), ofAdd 0))
    (fun i => (v₀ i, ofAdd 0)) (fun i => (v₁ i, ofAdd 0)) ?_ (fun i => ?_) (fun i => ?_) fun i => ?_
  · rw [arcWord_wordValue, arcWord_wordValue, Prod.mk.injEq] at h3
    have h4 := h3.1
    rw [substWord_chordLetter _ fun i => l (j i), hβ] at h4
    cases alternatingWord_injective h4
    have h5 := hb' n
    have h6 := hu n
    have h7 := hB n
    rw [← Fin.snoc_init_self (b n)] at h5 h6 h7
    exact h𝒟.mem_maps_iff.2 ⟨_, _, u n, B n, h6.isDoubleDisc h h5 (fun i =>
      ⟨h𝒟.action_pos.2 _, hl' _ _ (hc i)⟩) hf.1 hf.2, hfu n, h7, rfl, rfl⟩
  · rw [arcWord_wordValue, hv₀]
    simp
  · rw [hv₀']
  · rw [arcWord_wordValue 0 (A' i) fun j => chordLetter (l (.inr (.inr ⟨i, j⟩))), hv₁]
    simp [substWord_chordLetter]
  · rw [hv₁']

/-- **The discs near a branch are numbered**, when those that converge to it are those of the
neighbourhoods. -/
theorem IsRealisedDouble.exists_isNumberedEnd_branch [Finite ν]
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (h : IsFramedSetting 𝒯 L R V F)
    (hb : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p (x a.1) e₀ e₁ e' s T)
    (hf : V.action (flip (x a.2)) < 0 ∧ ((F (flip (x a.2))).curve 0).1 = q ∧
      ((F (flip (x a.2))).curve Real.pi).1 ≠ q)
    {l : BranchIndex p₀ p k' → Option Y}
    (hl : ∀ j, branchEnds p₀ p e₀ e₁ e' j = (l j).elim (flip (x a.2)) y)
    (hl' : ∀ j, ∀ c ∈ l j, IsPure K V (y c)) {j₀ : BranchIndex p₀ p k'}
    (hj₀ : ∀ j, l j = none ↔ j = j₀) (hlast : ∀ j, branchLevel p₀ p k' j < branchLevel p₀ p k' j₀ ∨
      branchLevel p₀ p k' j = branchLevel p₀ p k' j₀ ∧
        branchPoint D₀ D₁ E p₀ p j ≤ branchPoint D₀ D₁ E p₀ p j₀)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hν : 𝒟.scalings = ⊥ ∨ IsEmpty ν)
    (hD₀ : D₀.IsSlice N 𝒟.scalings) (hD₁ : D₁.IsSlice N (Units.posSubgroup ℝ))
    (hE : ∀ i, (E i).IsSlice N 𝒟.scalings)
    {A₀ : Fin (k₀ + 1) → Fin 3 → ℤ}
    (hA₀ : S.HasClasses D₀.map D₀.point (fun i => F (e₀ i)) (F (x a.1)) A₀)
    {A₁ : Fin (k₁ + 1) → Fin 3 → ℤ}
    (hA₁ : S.HasClasses D₁.map D₁.point (fun i => F (e₁ i)) (F (e₀ p₀)) A₁)
    {A' : ∀ i, Fin (k' i + 1) → Fin 3 → ℤ} (hA' : ∀ i, S.HasClasses (E i).map (E i).point
      (fun j => F (e' i j)) (F (e₁ (p i))) (A' i)) {v₀ : Fin k₀ → ChordWord (Option Y)}
    {v₁ : Fin k₁ → ChordWord (Option Y)}
    (hv₀ : v₀ p₀ = substWord (fun j => ofAdd (A₁ j 0, A₁ j 1)) v₁)
    (hv₀' : ∀ i : {j // j ≠ p₀}, v₀ i = chordLetter (l (.inl i)))
    (hv₁ : ∀ i, v₁ (p i) = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1))
      fun j => l (.inr (.inr ⟨i, j⟩)))
    (hv₁' : ∀ i : {j // j ∉ range p}, v₁ i = chordLetter (l (.inr (.inl i))))
    (hw : w = readWord Y (substWord (fun j => ofAdd (A₀ j 0, A₀ j 1)) v₀) 1) (hm : m = 0)
    {Nb : ℝ → Set (𝒟.Moduli a w m)} (hmono : ∀ ε ε', 0 < ε → ε ≤ ε' → Nb ε ⊆ Nb ε')
    (hNb : ∀ {K : ℕ} {e : Fin K → ι} (j : Fin K ≃ BranchIndex p₀ p k'),
      (∀ i, e i = branchEnds p₀ p e₀ e₁ e' (j i)) →
      (∀ i i', i < i' → branchLevel p₀ p k' (j i) < branchLevel p₀ p k' (j i') ∨
        branchLevel p₀ p k' (j i) = branchLevel p₀ p k' (j i') ∧
          branchPoint D₀ D₁ E p₀ p (j i) < branchPoint D₀ D₁ E p₀ p (j i')) →
      𝒟.maps a w m ⊆ cylinderMaps T L R V (x a.1) e →
      (∀ v : ℕ → 𝒟.maps a w m,
        (∀ ε > 0, ∀ᶠ n in atTop, MapModuli.mk 𝒟.scalings (v n) ∈ Nb ε) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoBranch D₀ D₁ E p₀ p 𝒟.scalings s fun n => v (φ n)) ∧
      ∀ v : ℕ → 𝒟.maps a w m, TendstoBranch D₀ D₁ E p₀ p 𝒟.scalings s (fun n => v n) →
        ∀ ε > 0, ∀ᶠ n in atTop, MapModuli.mk 𝒟.scalings (v n) ∈ Nb ε)
    {κ : HalfMap → (ℍ → Phase) → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsBranchDirection N D₀ D₁ E p₀ p 𝒟.scalings s (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ Nb G u σ := by
  have hS : 𝒟.scalings = ⊥ ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T :=
    h𝒟.hasScalings.symm.imp And.left And.right
  obtain ⟨k, j, e, he, hj, h1, h2⟩ := h𝒟.exists_branch_order h hb hf hl hl' hj₀ hlast hS hA₀ hA₁ hA'
    hv₀ hv₀' hv₁ hv₁' hw hm
  obtain ⟨h3, h4⟩ := hNb j he hj h1
  exact hb.exists_isNumberedEnd hG hD₀ hD₁ hE (hS.elim .inl fun h5 => hν.imp_right (⟨·, h5⟩)) j he
    hj h1 h2 hmono h3 h4 hσ hκ

end KnotContact.DiscKind

end
