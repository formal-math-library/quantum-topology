/-
Discs of a cobordism on top at both positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Products
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainWords
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleCounted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.TurnedDiscs

/-!
# Discs on top at both positive ends

Discs of a cobordism with two positive ends can converge to a chain of three discs.  The middle one
belongs to the lower data and has two positive ends, and at each of these a disc of the cobordism is
on top of it.

## Main result

* `KnotContact.DiscKind.HasDoubleDiscs.exists_joined`
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (ofAdd)
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact

open Compactness DiscKind.Count

/-- **Discs that converge to a chain of three discs are near the building** whose centre is the disc
in the middle, with the others in any coordinates: the first one in an affine one, the last one in
one in which infinity is seen at a point. -/
theorem Compactness.ChainLimit.eventually_isNearBuilding {ι : Type} {𝒯 : Set Target} {L : Set Phase}
    {R : ℝ} {V : Cylinders ι} {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase}
    {c : ι} {e : Fin k → ι} (s : ChainLimit 𝒯 L R V 2 T a u c e) {U : ℕ → HalfMap}
    (hU : ∀ n (z : ℍ), U n z = u n z) {D : Fin 3 → HalfMap} {g : Fin 3 → SL(2, ℝ)} {r : Fin 3 → ℝ}
    (hr : ∀ l, r l ≠ 0) (hD : ∀ l, ∀ z : ℍ, D l z = scaleFibre (r l) (s.map l (g l • z : ℍ)))
    {f : ℕ → Fin 3 → ℝˣ} (hf : ∀ l, Tendsto (fun n => f n l / s.factor n l) atTop (𝓝 (r l)))
    (h₀ : g 0 1 0 = 0) (h₁ : g 1 1 0 = 0) (h₂ : g 2 1 0 ≠ 0) {S S' : Set ℝˣ}
    (hS : ∀ᶠ n in atTop, f n 1 ∈ S) (hS' : ∀ n, f n 0 ∈ S' ∧ f n 2 ∈ S') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, IsNearBuilding S S' (D 1) ![D 0, D 2]
      ![∞, (((s.joint 1 - g 1 0 0 * g 1 0 1) / g 1 0 0 ^ 2 : ℝ) : OnePoint ℝ)]
      ![(((s.joint 0 - g 0 0 0 * g 0 0 1) / g 0 0 0 ^ 2 : ℝ) : OnePoint ℝ),
        ((-g 2 1 1 / g 2 1 0 : ℝ) : OnePoint ℝ)] ε (U (s.index n)) := by
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := exists_isNearBoundary_smul h₀ (g 1 • I) (s.joint 0) hε
  obtain ⟨δ₂, hδ₂, hnear₂⟩ := exists_isNearBoundary_smul h₁ (g 2 • I) (s.joint 1) hε
  have hinv : (g 2)⁻¹ 1 0 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] using h₂
  obtain ⟨δ₃, hδ₃, hnear₃⟩ := exists_isNearBoundary_of_infty hinv hε
  obtain ⟨δ₄, hδ₄, hnear₄⟩ := exists_isNearBoundary_smul h₁ I (s.joint 1) hδ₃
  have hδ : 0 < min (min δ₁ δ₂) δ₄ := lt_min (lt_min hδ₁ hδ₂) hδ₄
  filter_upwards [hS, s.eventually_isNearMap_move hU hr hD hf hε hδ] with n hn ⟨h, hg, hgj⟩
  have h10 {g k : SL(2, ℝ)} (hg : g 1 0 = 0) (hk : k 1 0 = 0) : (g * k) 1 0 = 0 := by
    simp [Matrix.mul_apply, hg, hk]
  have hinv0 {g : SL(2, ℝ)} (hg : g 1 0 = 0) : g⁻¹ 1 0 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hg]
  have h01 : ((h 0)⁻¹ * h 1) 1 0 = 0 := h10 (hinv0 (hg 0).1) (hg 1).1
  have h12 : ((h 1)⁻¹ * h 2) 1 0 = 0 := h10 (hinv0 (hg 1).1) (hg 2).1
  have hj₁ := hnear₁ _ h01 ((hgj 0).mono hδ ((min_le_left _ _).trans (min_le_left _ _)))
  have hj₂ := hnear₂ _ h12 ((hgj 1).mono hδ ((min_le_left _ _).trans (min_le_right _ _)))
  have hj₄ := hnear₄ _ h12 ((hgj 1).mono hδ (min_le_right _ _))
  rw [smul_smul, smul_smul] at hj₁ hj₂
  rw [smul_smul] at hj₄
  have h4 : (h 1 * g 1)⁻¹ * (h 0 * g 0) = ((g 0)⁻¹ * ((h 0)⁻¹ * h 1) * g 1)⁻¹ := by group
  have h5 : (h 1 * g 1)⁻¹ * (h 2 * g 2) = (g 1)⁻¹ * ((h 1)⁻¹ * h 2) * g 2 := by group
  refine ⟨h 1 * g 1, f n 1, hn, (hg 1).2, Fin.forall_fin_two.2
    ⟨⟨(h 1 * g 1)⁻¹ * (h 0 * g 0), f n 0, (hS' n).1, ?_, ?_, ?_⟩,
      ⟨(h 1 * g 1)⁻¹ * (h 2 * g 2), f n 2, (hS' n).2, ?_, ?_, ?_⟩⟩⟩
  · rw [h4]
    exact hj₁.inv (h10 (h10 (hinv0 h₀) h01) h₁)
  · rw [h4, inv_inv]
    exact hj₁
  · rw [mul_inv_cancel_left]
    exact (hg 0).2
  · rw [h5]
    exact hj₂
  · rw [h5, mul_inv_rev, mul_smul]
    have h6 := hnear₃ _ (hj₄.inv (h10 (hinv0 h₁) h12))
    simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, div_neg, neg_div] using h6
  · rw [mul_inv_cancel_left]
    exact (hg 2).2

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {𝒟' : DiscKind (X × X) Y} {second : 𝒟'.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X}
  {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟'.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ}
  {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- The last letter of a list, and the word before it. -/
private theorem exists_last {m : ℕ} {q : Fin m → ℝ} {c : Fin m → Y}
    {β : Fin (m + 1) → Multiplicative (ℤ × ℤ)} {q' : Fin (k + 1) → ℝ} {c₀ : Y} {c' : Fin k → Y}
    {β' : Fin (k + 1 + 1) → Multiplicative (ℤ × ℤ)}
    (h : (⟨m, q, c, β⟩ : BoundaryList Y) = ⟨k + 1, q', Fin.snoc c' c₀, β'⟩) :
    ∃ j : Fin m, (j : ℕ) + 1 = m ∧ c j = c₀ ∧ q j = q' (Fin.last k) ∧
      Monoid.Coprod.inl (β 0) * ((List.ofFn fun i =>
        chordLetter (c i) * Monoid.Coprod.inl (β i.succ)).take j).prod =
          alternatingWord (fun i => β' i.castSucc) c' := by
  cases h
  refine ⟨Fin.last k, rfl, Fin.snoc_last _ _, rfl, ?_⟩
  rw [List.ofFn_succ', List.concat_eq_append, List.take_left' (by simp)]
  simp [alternatingWord, chordLetter]

/-- **Discs on top at both positive ends.**  Discs of a cobordism with two positive ends that
converge to a chain of three discs, the middle one a disc of the lower data with two positive ends,
run to a building with a disc of the cobordism on top at each of these, if the limit discs are
rigid. -/
theorem HasDoubleDiscs.exists_joined (hv : 𝒟'.HasDoubleDiscs K p T L R V flip x y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟' : 𝒟'.IsRealisedDouble second id T L R V F flip x y)
    {𝒟 : DiscKind X Y} (h𝒟 : 𝒟.IsRealised id T L R V F 0 x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {𝒟₀ : DiscKind (Y × Y) Y} {second₀ : 𝒟₀.Disc → ℝ}
    (h𝒟₀ : 𝒟₀.IsRealisedDouble second₀ id T₀ L R V F flip y y)
    (h₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hscale : ∀ (c : ℕ → ℝ) (T' : Target), (∀ n, 0 < c n) →
      TendstoTarget (fun n => T.scale (c n)) T' → T'.IsSame T₀ → Tendsto c atTop (𝓝 0))
    {degX : X → ℤ} {deg : Y → ℤ} {r r₀ : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr₀ : ∀ D, 𝒟₀.IsRigid D ↔
      deg (𝒟₀.top D).1 + deg (𝒟₀.top D).2 = ∑ i, deg (𝒟₀.chord D i) + r₀)
    (s : ChainLimit 𝒯 L R V 2 (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (x a.1) (Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι))
    (htop : ∃ r : ℝ, 0 < r ∧ (s.target 0).IsSame (T.scale r))
    (hmid : ∃ r : ℝ, 0 < r ∧ (s.target 1).IsSame (T₀.scale r))
    (hlow : ∃ r : ℝ, 0 < r ∧ (s.target 2).IsSame (T.scale r)) {c : Y × Y}
    (hc : s.chord 0 = y c.1 ∧ s.chord 1 = flip (y c.2)) (hlast : s.level (Fin.last k) = 2)
    (hdeg₁ : degX a.1 = ∑ j with s.level j.castSucc = 0, deg (e j) + deg c.1 + r)
    (hdeg₀ : deg c.1 + deg c.2 = ∑ j with s.level j.castSucc = 1, deg (e j) + r₀)
    (hdeg₂ : degX a.2 = deg c.2 + ∑ j with s.level j.castSucc = 2, deg (e j) + r)
    (C : 𝒟.Count) (P : 𝒟₀.Count) :
    ∃ t : Joined C P a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ joinedNhd second₀ t ε := by
  obtain ⟨c₁, c₂⟩ := c
  obtain ⟨hc₁, hc₂⟩ := hc
  dsimp only at hc₁ hc₂ hdeg₁ hdeg₀ hdeg₂
  obtain ⟨r₁, hr₁, hT₁⟩ := htop
  obtain ⟨r₂, hr₂, hT₂⟩ := hmid
  obtain ⟨r₃, hr₃, hT₃⟩ := hlow
  have hb (n : ℕ) := (hv.isDoubleDisc n).1
  let σ (l : Fin 3) : Fin (Fintype.card {j // s.level j = l}) ≃o {j // s.level j = l} :=
    Fintype.orderIsoFinOfCardEq _ rfl
  -- the letters of the first two discs
  have hcast (l : Fin 2) (i) : ∃ j : Fin k, j.castSucc = σ l.castSucc i :=
    Fin.exists_castSucc_eq.2 fun h1 => l.castSucc_lt_last.ne
      ((σ l.castSucc i).2.symm.trans ((congrArg s.level h1).trans hlast))
  choose ρ hρ using hcast
  have hsnoc {α : Type} (f : Fin k → α) (z : α) (l : Fin 2) (i) :
      (Fin.snoc f z : Fin (k + 1) → α) (σ l.castSucc i) = f (ρ l i) := by
    rw [← hρ, Fin.snoc_castSucc]
  have hsum (l : Fin 2) :
      ∑ j with s.level j.castSucc = l.castSucc, deg (e j) = ∑ i, deg (e (ρ l i)) := by
    refine (Finset.sum_nbij (ρ l) (fun i _ => ?_) (fun i _ i' _ h1 => ?_) (fun j hj => ?_)
      fun _ _ => rfl).symm
    · simpa [hρ] using (σ l.castSucc i).2
    · exact (σ l.castSucc).injective (Subtype.ext (by rw [← hρ, ← hρ, h1]))
    · obtain ⟨i, hi⟩ := (σ l.castSucc).surjective ⟨j.castSucc, by simpa using hj⟩
      exact ⟨i, Finset.mem_coe.2 (Finset.mem_univ i),
        Fin.castSucc_injective _ ((hρ l i).trans (congrArg Subtype.val hi))⟩
  choose A hA using fun l : Fin 2 => (h.isFramedDisc
    (s.isEndDisc_snoc hb l (σ l.castSucc)).2).exists_hasClasses (s.isEndDisc_snoc hb l _).1
  -- the first disc
  obtain ⟨hb₁, hw₁⟩ := s.isEndDisc_snoc hb 0 (σ (Fin.castSucc 0))
  have hA₁ := hA 0
  have hy (c' : Y) : (Fin.snoc (fun i => y (e (ρ 0 i))) (y c') : Fin (_ + 1) → ι) =
      fun i => y ((Fin.snoc (fun i => e (ρ 0 i)) c' : Fin (_ + 1) → Y) i) :=
    (Fin.comp_snoc y _ _).symm
  simp only [hsnoc, hc₁, hy] at hw₁ hA₁
  have hdeg₁' : degX a.1 =
      ∑ i, deg ((Fin.snoc (fun i => e (ρ 0 i)) c₁ : Fin (_ + 1) → Y) i) + r := by
    rw [hdeg₁, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hsum]
    rfl
  obtain ⟨i₁, g₁, s₁, hs₁, hg₁, hfib₁, hlist₁, hmap₁⟩ := h𝒟.exists_index h hT hr C
    (s.mem_target 0) hr₁ hT₁ hb₁ hdeg₁' hw₁ hA₁
  obtain ⟨j₁, hj₁, rfl, hq₁, hword₁⟩ := exists_last hlist₁
  -- the last disc
  obtain ⟨hb₃, hw₃⟩ := s.isEndDisc_last hb (σ (Fin.last 2))
  have h3 : (Fin.cons (x a.1) s.chord : Fin 3 → ι) (Fin.last 2) = flip (y c₂) := hc₂
  rw [h3] at hw₃
  obtain ⟨i₃, j₃, g₃, s₃, A₃, ⟨hs₃, hg₃, hmap₃⟩, ⟨hj₃, rfl, hq₃⟩, hfib₃, hA₃, hword₃⟩ :=
    h𝒟.exists_index_turn h hT hf hr C (s.mem_target 2) hr₃ hT₃ (P := fun j => s.level j = 2) hlast
      (σ (Fin.last 2)) hb₃ hdeg₂ hw₃
  -- the disc in the middle
  have hw₂ := s.isDoubleDisc (fun n => hv.isDoubleDisc n) 1 (hlast ▸ Fin.castSucc_lt_last 1)
    (by rw [hc₂, hf.action_flip]; exact neg_neg_of_pos (h𝒟₀.action_pos.2 _)) (σ (Fin.castSucc 1))
  have hA₂ := hA 1
  have h2 : (Fin.cons (x a.1) s.chord : Fin 3 → ι) (Fin.castSucc 1) =
    y (𝒟.chord (C.disc i₁) j₁) := hc₁
  simp only [hsnoc, hc₂, h2] at hw₂ hA₂
  obtain ⟨i₂, g₂, s₂, hs₂, hg₂, hfib₂, hq₂, hlist₂, hmap₂⟩ := h𝒟₀.exists_index hf h hT₀ P
    (s.mem_target 1) hr₂ hT₂ (a := (𝒟.chord (C.disc i₁) j₁, 𝒟.chord (C.disc i₃) j₃)) hw₂ hA₂
    fun D hD hD' => (hr₀ D).2 (by
      rw [hD, hdeg₀, congrArg (fun q : Σ k, Fin k → Y => ∑ i, deg (q.2 i)) hD', ← hsum]
      rfl)
  have hword₂ : P.toDiscCount.word i₂ =
      alternatingWord (fun j => ofAdd (A 1 j.castSucc 0, A 1 j.castSucc 1)) fun i => e (ρ 1 i) :=
    congrArg (fun q : BoundaryList Y => alternatingWord q.2.2.2 q.2.2.1) hlist₂
  -- the word
  obtain ⟨hm, hB⟩ := hv.exists_hasClasses h h𝒟'
  choose B hB hw using hB
  rw [← h3] at hA₃
  obtain ⟨n, hn⟩ := (h.chain_word_eq s hb (fun n => (hv.isDoubleDisc n).2.1) hB σ hA hA₃).exists
  have hword : C.toDiscCount.wordBefore i₁ j₁ * P.toDiscCount.word i₂ *
      C.toDiscCount.wordAfter i₃ j₃ = w := by
    let O : Fin (k + 1) → Option Y := Fin.snoc (fun i => some (e i)) none
    let v₂ := alternatingWord (fun j => ofAdd (A₃ j 0, A₃ j 1)) fun i => O (σ (Fin.last 2) i)
    let v' (l : Fin 2) (v : ChordWord (Option Y)) := substWord (fun j => ofAdd (A l j 0, A l j 1))
      (Fin.snoc (fun i => chordLetter (O (σ l.castSucc i))) v : Fin (_ + 1) → ChordWord (Option Y))
    have h4 := hn O ![v' 0 (v' 1 v₂), v' 1 v₂, v₂] rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have h5 (l : Fin 2) (v : ChordWord (Option Y)) (v₀ : ChordWord Y) :
        ∃ v₁, readWord Y (v' l v) v₀ = alternatingWord
          (fun j => ofAdd (A l j.castSucc 0, A l j.castSucc 1)) (fun i => e (ρ l i)) *
            readWord Y v v₁ := by
      simp only [v', O, hsnoc]
      exact ⟨_, readWord_substWord _ _ _ _⟩
    obtain ⟨v₁, h7⟩ := h5 0 (v' 1 v₂) 1
    obtain ⟨v₃, h8⟩ := h5 1 v₂ v₁
    have h6 := (readWord_alternatingWord
      (fun j => ofAdd (B (s.index n) j 0, B (s.index n) j 1)) e 1).symm.trans
        (congrArg (fun v => readWord Y v 1) h4)
    refine Eq.trans ?_ (h6.symm.trans (hw (s.index n)).symm)
    rw [hword₂, mul_assoc, ← hword₃ v₃]
    exact (congrArg (· * _) hword₁).trans ((congrArg _ h8.symm).trans h7.symm)
  let t : Join C P a := ⟨i₁, i₃, j₁, j₃, i₂, hj₁, hj₃⟩
  have hfib : t.fibre = m := by
    change C.fibre i₁ + P.fibre i₂ + C.fibre i₃ = m
    rw [hfib₁, hfib₂, hfib₃, hm]
    rfl
  -- the scalings
  have hpos (n : ℕ) (l : Fin 3) : 0 < s.factor n l := (s.tendstoChain.pos.1 n l).2
  obtain ⟨f₁, hf₁, hlim₁⟩ := h𝒟.hasScalings.exists_tendsto (fun n => hpos n 0) (s.tendsto_target 0)
    hr₁ hT₁ hs₁
  obtain ⟨f₃, hf₃, hlim₃⟩ := h𝒟.hasScalings.exists_tendsto (fun n => hpos n 2) (s.tendsto_target 2)
    hr₃ hT₃ hs₃
  have hs₂0 : 0 < (s₂ : ℝ) := by
    rwa [h₀, Units.mem_posSubgroup] at hs₂
  have hlarge : Tendsto (fun n => s₂ * r₂ * s.factor n 1) atTop atTop := by
    obtain ⟨h4, h5⟩ := (s.tendsto_target 1).scale_div hr₂ hT₂
    have h6 (n : ℕ) : 0 < (s.factor n 1)⁻¹ / r₂ := div_pos (inv_pos.2 (hpos n 1)) hr₂
    have h7 := tendsto_nhdsWithin_iff.2 ⟨hscale _ _ h6 h4 h5, .of_forall h6⟩
    refine (h7.inv_tendsto_nhdsGT_zero.const_mul_atTop hs₂0).congr fun n => ?_
    rw [Pi.inv_apply, inv_div, div_inv_eq_mul, mul_assoc]
  choose U hU hUu using hv.exists_eq
  refine ⟨⟨t, hword, hfib⟩, fun ε hε => ?_⟩
  have hall {Q : Fin 3 → Prop} (h4 : Q 0) (h5 : Q 1) (h6 : Q 2) (l : Fin 3) : Q l := by
    fin_cases l <;> assumption
  have hfac (n : ℕ) := mul_pos (mul_pos hs₂0 hr₂) (hpos n 1)
  have hnear := s.eventually_isNearBuilding (U := fun n => (U n).1) hUu
    (D := ![𝒟.map (C.disc i₁), 𝒟₀.map (P.disc i₂), 𝒟.map (C.disc i₃)]) (g := ![g₁, g₂, g₃])
    (r := ![s₁ * r₁, s₂ * r₂, s₃ * r₃])
    (hall (mul_ne_zero s₁.ne_zero hr₁.ne') (mul_ne_zero s₂.ne_zero hr₂.ne')
      (mul_ne_zero s₃.ne_zero hr₃.ne')) (hall hmap₁ hmap₂ hmap₃)
    (f := fun n => ![f₁ n, .mk0 _ (hfac n).ne', f₃ n])
    (hall hlim₁ (tendsto_const_nhds.congr fun n => (mul_div_cancel_right₀ _ (hpos n 1).ne').symm)
      hlim₃) hg₁ hg₂ hg₃ (S := {c | c ∈ 𝒟₀.scalings ∧ ε⁻¹ < (c : ℝ)}) (S' := 𝒟.scalings)
    ((hlarge.eventually_gt_atTop ε⁻¹).mono fun n hn => ⟨by rw [h₀]; exact hfac n, hn⟩)
    (fun n => ⟨hf₁ n, hf₃ n⟩) hε
  have hq₁' : 𝒟.puncture (C.disc i₁) j₁ = (s.joint 0 - g₁ 0 0 * g₁ 0 1) / g₁ 0 0 ^ 2 := by
    rw [hq₁, Fin.snoc_last]
  refine hnear.mono fun n hn => ⟨U (s.index n), ?_, hU _⟩
  change IsNearBuilding _ _ _ _ ![∞, ((second₀ (P.disc i₂) : ℝ) : OnePoint ℝ)]
    ![((𝒟.puncture (C.disc i₁) j₁ : ℝ) : OnePoint ℝ),
      ((𝒟.puncture (C.disc i₃) j₃ : ℝ) : OnePoint ℝ)] ε _
  rw [hq₁', hq₂, hq₃]
  exact hn

end DiscKind

end KnotContact
