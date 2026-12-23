/-
Discs with two positive ends whose limit splits between these ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleCounted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleSides
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleWord
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearMoved
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.TurnedDiscs

/-!
# Discs that split between their positive ends

Discs with two positive ends may break at the second one, their last puncture: one positive end
stays on the upper disc and the other one goes to the lower disc.  If the chord between these two
discs is a negative end of the upper disc, this has one positive end and the lower disc has two.
Otherwise it is the other way round.

## Main results

* `KnotContact.DiscKind.HasDoubleDiscs.exists_split`: the two discs, and the word of the sequence.
* `KnotContact.DiscKind.HasDoubleDiscs.exists_left`: buildings with a disc on top at infinity.
* `KnotContact.DiscKind.HasDoubleDiscs.exists_right`: buildings with a disc on top at the second
  positive end.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

/-- A part of a list that has its last member. -/
private theorem exists_castSucc_eq {k m : ℕ} {P : Fin (k + 1) → Prop} (h : P (Fin.last k))
    (σ : Fin (m + 1) ≃o {j // P j}) : σ (Fin.last m) = ⟨Fin.last k, h⟩ ∧
      ∃ f : Fin m → Fin k, ∀ l, (σ l.castSucc : Fin (k + 1)) = (f l).castSucc := by
  have hσ : σ (Fin.last m) = ⟨Fin.last k, h⟩ :=
    le_antisymm (Subtype.coe_le_coe.1 (Fin.le_last _)) (σ.symm_apply_le.1 (Fin.le_last _))
  choose f hf using fun l : Fin m => Fin.exists_castSucc_eq.2 fun h1 =>
    (Fin.castSucc_lt_last l).ne (σ.injective ((Subtype.ext h1).trans hσ.symm))
  exact ⟨hσ, f, fun l => (hf l).symm⟩

private theorem sum_eq_sum {Y : Type} {k m : ℕ} {c : Fin m → Y} {c' : Fin k → Y}
    (h : (⟨m, c⟩ : Σ k, Fin k → Y) = ⟨k, c'⟩) (d : Y → ℤ) : ∑ j, d (c j) = ∑ j, d (c' j) := by
  cases h
  rfl

private theorem alternatingWord_eq {Y : Type} {k m : ℕ} {q : Fin m → ℝ} {c : Fin m → Y}
    {β : Fin (m + 1) → Multiplicative (ℤ × ℤ)} {q' : Fin k → ℝ} {c' : Fin k → Y}
    {β' : Fin (k + 1) → Multiplicative (ℤ × ℤ)}
    (h : (⟨m, q, c, β⟩ : BoundaryList Y) = ⟨k, q', c', β'⟩) :
    alternatingWord β c = alternatingWord β' c' := by
  cases h
  rfl

/-- The last letter of a list, and the word before it. -/
private theorem exists_last {Y : Type} {k m : ℕ} {q : Fin m → ℝ} {c : Fin m → Y}
    {β : Fin (m + 1) → Multiplicative (ℤ × ℤ)} {q' : Fin (k + 1) → ℝ} {c' : Fin k → Y} {c₀ : Y}
    {β' : Fin (k + 1 + 1) → Multiplicative (ℤ × ℤ)}
    (h : (⟨m, q, c, β⟩ : BoundaryList Y) = ⟨k + 1, q', Fin.snoc c' c₀, β'⟩) :
    ∃ j : Fin m, (j : ℕ) + 1 = m ∧ c j = c₀ ∧ q j = q' (Fin.last k) ∧
      Monoid.Coprod.inl (β 0) * ((List.ofFn fun i =>
        chordLetter (c i) * Monoid.Coprod.inl (β i.succ)).take j).prod =
          alternatingWord (fun i => β' i.castSucc) c' := by
  cases h
  refine ⟨Fin.last k, rfl, by simp, rfl, ?_⟩
  rw [List.ofFn_succ', List.concat_eq_append, List.take_left' (by simp)]
  simp [alternatingWord, chordLetter]

open Compactness

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X}
  {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ}
  {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- **The two discs of a split.**  If discs with two positive ends break at their last puncture
alone, the upper and the lower disc have the letters `e ∘ f` and `e ∘ g`, and their words make up
that of the sequence.  The chord between these discs is the last one of the upper disc, and the
second positive end is the last one of the lower disc. -/
theorem HasDoubleDiscs.exists_split (hv : 𝒟.HasDoubleDiscs K p T L R V flip x y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (x a.1) (Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι)) {i : Fin s.arity}
    (hi : s.source (Fin.last k) = i) (hs : s.broken = {i}) :
    ∃ (N M : ℕ) (q : Fin N → ℝ) (z : Fin M → ℝ) (z' : ℝ) (f : Fin N → Fin k) (g : Fin M → Fin k)
      (A : Fin (N + 1 + 1) → Fin 3 → ℤ) (A' : Fin (M + 1 + 1) → Fin 3 → ℤ),
      (StrictMono (Fin.snoc q (s.point i) : Fin (N + 1) → ℝ) ∧
        IsEndDisc s.target L R V (Fin.snoc q (s.point i) : Fin (N + 1) → ℝ) (x a.1)
          (Fin.snoc (fun j => y (e (f j))) (s.chord i) : Fin (N + 1) → ι) s.map ∧
        S.HasClasses s.map (Fin.snoc q (s.point i) : Fin (N + 1) → ℝ)
          (fun j => F ((Fin.snoc (fun j => y (e (f j))) (s.chord i) : Fin (N + 1) → ι) j))
          (F (x a.1)) A) ∧
      (StrictMono (Fin.snoc z z' : Fin (M + 1) → ℝ) ∧
        IsEndDisc (s.lowerTarget i) L R V (Fin.snoc z z' : Fin (M + 1) → ℝ) (s.chord i)
          (Fin.snoc (fun j => y (e (g j))) (flip (x a.2)) : Fin (M + 1) → ι) (s.lower i) ∧
        S.HasClasses (s.lower i) (Fin.snoc z z' : Fin (M + 1) → ℝ)
          (fun j => F ((Fin.snoc (fun j => y (e (g j))) (flip (x a.2)) : Fin (M + 1) → ι) j))
          (F (s.chord i)) A') ∧
      w = alternatingWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) (fun j => e (f j)) *
        alternatingWord (fun j => ofAdd (A' j.castSucc 0, A' j.castSucc 1)) (fun j => e (g j)) ∧
      (∀ d : Fin k → ℤ, ∑ j with s.source j.castSucc = i, d j = ∑ l, d (g l)) ∧
      (∀ l, s.source (f l).castSucc ≠ i) ∧
      ∀ d : Fin s.arity → ℤ, ∑ j, d j = ∑ l, d (s.source (f l).castSucc) + d i := by
  have hib : i ∈ s.broken := by simp [hs]
  have hi' {j} : j ∉ s.broken ↔ j ≠ i := by simp [hs]
  -- the broken puncture is the last one
  have hlast (j : Fin s.arity) : j ≤ i := by
    by_contra! hj
    obtain ⟨l, rfl, -⟩ := s.tendstoStar.existsUnique j (hi'.2 hj.ne')
    exact hj.not_ge (hi ▸ s.monotone_source (Fin.le_last l))
  obtain ⟨N, hN⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i).ne'
  set τ : Fin (N + 1) ≃o Fin s.arity := Fin.castOrderIso hN.symm
  have hτ : τ (Fin.last N) = i := (hlast _).antisymm (τ.symm_apply_le.1 (Fin.le_last _))
  subst hτ
  -- the letters of the upper disc
  have hf (j : Fin N) : ∃ l : Fin k, s.source l.castSucc = τ j.castSucc := by
    have h1 : τ j.castSucc ≠ τ (Fin.last N) := τ.injective.ne (Fin.castSucc_lt_last j).ne
    obtain ⟨l, hl, -⟩ := s.tendstoStar.existsUnique _ (hi'.2 h1)
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 fun h2 : l = Fin.last k =>
      h1 (hl.symm.trans ((congrArg s.source h2).trans hi))
    exact ⟨l, hl⟩
  choose f hf using hf
  have hchord : (fun j => s.chord (τ j)) =
      (Fin.snoc (fun j => y (e (f j))) (s.chord (τ (Fin.last N))) : Fin (N + 1) → ι) := by
    refine funext fun j => Fin.lastCases (by simp) (fun j => ?_) j
    have h1 := s.chord_source (f j).castSucc (by
      rw [hf, hi']
      exact τ.injective.ne (Fin.castSucc_lt_last j).ne)
    rw [hf] at h1
    simpa using h1
  have hpoint : (fun j => s.point (τ j)) =
      (Fin.snoc (fun j => s.point (τ j.castSucc)) (s.point (τ (Fin.last N))) : Fin (N + 1) → ℝ) :=
    (Fin.snoc_init_self (α := fun _ => ℝ) fun i => s.point (τ i)).symm
  obtain ⟨A, A', hA, hA', hw⟩ := hv.exists_words h h𝒟 s τ (M := fun j => _)
    fun j => Fintype.orderIsoFinOfCardEq {l // s.source l = τ j} rfl
  obtain ⟨n, σ, A₀, hA₀, hw⟩ : ∃ (n : ℕ) (σ : Fin n ≃o {l // s.source l = τ (Fin.last N)})
      (A₀ : Fin (n + 1) → Fin 3 → ℤ),
      S.HasClasses (s.lower (τ (Fin.last N))) (fun l => s.lowerPoint (σ l))
        (fun l => F ((Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι) (σ l)))
          (F (s.chord (τ (Fin.last N)))) A₀ ∧
      w = readWord Y (substWord (fun j => ofAdd (A j 0, A j 1))
        (Fin.snoc (fun j => chordLetter (some (e (f j)))) (alternatingWord
          (fun l => ofAdd (A₀ l 0, A₀ l 1)) fun l =>
            (Fin.snoc (fun i => some (e i)) none : Fin (k + 1) → Option Y) (σ l)) :
              Fin (N + 1) → ChordWord (Option Y))) 1 := by
    refine ⟨_, _, A' (Fin.last N), hA' _ hib, hw _ (fun j hj => ?_) (fun l j hl hj => ?_) 1⟩
    · obtain rfl : j = Fin.last N := τ.injective (by simpa [hs] using hj)
      rw [Fin.snoc_last]
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 : j = Fin.last N => hj (h1 ▸ hib)
      obtain rfl : l = (f j).castSucc := (s.tendstoStar.existsUnique _ hj).unique hl (hf j)
      simp
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos (σ.symm ⟨_, hi⟩)).ne'
  obtain ⟨hσ, g, hg⟩ := exists_castSucc_eq hi σ
  have hlist {B : Type} (q : Fin k → B) (q' : B) :
      (fun l => (Fin.snoc q q' : Fin (k + 1) → B) (σ l)) =
        (Fin.snoc (fun l => q (g l)) q' : Fin (M + 1) → B) :=
    funext fun l => Fin.lastCases (by simp [hσ]) (fun l => by simp [hg]) l
  have hlow : (fun l => s.lowerPoint (σ l)) = (Fin.snoc (fun l => s.lowerPoint (g l).castSucc)
      (s.lowerPoint (Fin.last k)) : Fin (M + 1) → ℝ) :=
    funext fun l => Fin.lastCases (by simp [hσ]) (fun l => by simp [hg]) l
  rw [hlist, readWord_substWord, readWord_alternatingWord] at hw
  have hup := s.isEndDisc.comp_equiv τ.toEquiv
  obtain ⟨hT', hlo⟩ := s.isEndDisc_lower _ hib
  have hlo := hlo.comp_equiv σ.toEquiv
  have hmono := s.strictMono_point.comp τ.strictMono
  refine ⟨N, M, fun j => s.point (τ j.castSucc), fun l => s.lowerPoint (g l).castSucc,
    s.lowerPoint (Fin.last k), f, g, A, A₀, ?_⟩
  rw [← hlow, ← hpoint, ← hchord, ← show _ = (Fin.snoc (fun l => y (e (g l))) (flip (x a.2)) :
    Fin (M + 1) → ι) from hlist (fun i => y (e i)) (flip (x a.2))]
  refine ⟨⟨hmono, hup, hA⟩, ⟨fun l l' hl => s.lowerPoint_lt (fun n => (hv.isDoubleDisc n).1) hib
    (σ l).2 (σ l').2 (σ.strictMono hl), hlo, hA₀⟩, hw, fun d => ?_, fun l => ?_, fun d => ?_⟩
  · have h1 : ∑ j with s.source j = τ (Fin.last N), (Fin.snoc d 0 : Fin (k + 1) → ℤ) j =
        ∑ l, (Fin.snoc d 0 : Fin (k + 1) → ℤ) (σ l) := by
      rw [Finset.sum_subtype _ (p := fun j => s.source j = τ (Fin.last N)) (by simp),
        ← σ.toEquiv.sum_comp]
      rfl
    rw [hlist, Fin.sum_univ_castSucc, Finset.sum_filter, Fin.sum_univ_castSucc] at h1
    simpa [Finset.sum_filter] using h1
  · rw [hf]
    exact τ.injective.ne (Fin.castSucc_lt_last l).ne
  · rw [← τ.toEquiv.sum_comp, Fin.sum_univ_castSucc]
    simp [hf]

end DiscKind

namespace DiscKind.HasDoubleDiscs

open DiscKind.Count

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {Y : Type} {𝒟 : DiscKind Y Y} {𝒟' : DiscKind (Y × Y) Y} {second : 𝒟'.Disc → ℝ} {y : Y → ι}
  {a : Y × Y} {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟'.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ}
  {b' : ℕ → ℝ} {e : Fin k → Y} {u : ℕ → ℂ → Phase} {deg : Y → ℤ} {r r' : ℤ}

/-- **A disc on top at infinity.**  Discs with two positive ends that break so that a disc with one
positive end is on top and the other one hangs at its last puncture run to such a building, if the
two limit discs are rigid. -/
theorem exists_left (hv : 𝒟'.HasDoubleDiscs K p T L R V flip y y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟 : 𝒟.IsRealised id T L R V F 0 y y)
    (h𝒟' : 𝒟'.IsRealisedDouble second id T L R V F flip y y)
    (hr : ∀ D, 𝒟.IsRigid D ↔ deg (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr' : ∀ D, 𝒟'.IsRigid D ↔
      deg (𝒟'.top D).1 + deg (𝒟'.top D).2 = ∑ i, deg (𝒟'.chord D i) + r')
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (y a.1) (Fin.snoc (fun j => y (e j)) (flip (y a.2)) : Fin (k + 1) → ι)) {i : Fin s.arity}
    (hi : s.source (Fin.last k) = i) (hs : s.broken = {i})
    (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T.scale r))
    (hlow : ∃ r : ℝ, 0 < r ∧ (s.lowerTarget i).IsSame (T.scale r))
    {e₁ : Fin s.arity → Y} (he₁ : ∀ j, s.chord j = y (e₁ j))
    (hdeg : deg a.1 = ∑ j, deg (e₁ j) + r)
    (hdeg' : deg (e₁ i) + deg a.2 = ∑ j with s.source j.castSucc = i, deg (e j) + r')
    (C : 𝒟.Count) (P : 𝒟'.Count) :
    ∃ t : LeftJoined C P a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ leftNhd t ε := by
  obtain ⟨q, hq, hqT⟩ := htop
  obtain ⟨q₀, hq₀, hqT₀⟩ := hlow
  have hib : i ∈ s.broken := by simp [hs]
  have hi' {j} (hj : j ∈ s.broken) : j = i := by simpa [hs] using hj
  obtain ⟨N, M, x, z, z', f, g, A, A', ⟨hx, hup, hA⟩, ⟨hz, hlo, hA'⟩, hw, hsum', hne, hsum⟩ :=
    hv.exists_split h h𝒟' s hi hs
  -- the counted upper disc
  have hchord : (Fin.snoc (fun j => y (e (f j))) (s.chord i) : Fin (N + 1) → ι) =
      fun j => y ((Fin.snoc (fun j => e (f j)) (e₁ i) : Fin (N + 1) → Y) j) := by
    rw [he₁]
    exact (Fin.comp_snoc y _ _).symm
  have hletter (l : Fin N) : e₁ (s.source (f l).castSucc) = e (f l) := by
    have h1 := (he₁ _).symm.trans (s.chord_source (f l).castSucc fun h1 => hne l (hi' h1))
    rw [Fin.snoc_castSucc] at h1
    exact h𝒟'.injective.2 h1
  have hdeg : deg a.1 =
      ∑ j, deg ((Fin.snoc (fun j => e (f j)) (e₁ i) : Fin (N + 1) → Y) j) + r := by
    rw [hdeg, hsum, Fin.sum_univ_castSucc]
    simp [hletter]
  rw [hchord] at hup hA
  obtain ⟨i₁, g₁, s₁, hs₁, hg₁, hfib₁, hdata₁, hmap₁⟩ :=
    h𝒟.exists_index h hT hr C s.mem_target hq hqT hx hdeg hup hA
  obtain ⟨j₁, hj₁, hletter₁, hpoint, hword⟩ := exists_last hdata₁
  rw [Fin.snoc_last] at hpoint
  -- the counted lower disc
  obtain ⟨hT', -⟩ := s.isEndDisc_lower i hib
  have hdouble := (hv.isDoubleDisc 0).of_isEndDisc h hz hlo fun l =>
    ⟨h𝒟'.action_pos.2 _, (hv.isDoubleDisc 0).isPure h.toIsSetting (g l)⟩
  rw [he₁, ← hletter₁] at hdouble hA'
  have hrigid (D) (hD : 𝒟'.top D = (𝒟.chord (C.disc i₁) j₁, a.2))
      (hD' : (⟨𝒟'.arity D, 𝒟'.chord D⟩ : Σ k, (Fin k → Y)) = ⟨M, fun l => e (g l)⟩) :
      𝒟'.IsRigid D := by
    rw [hr', hD, hletter₁, hdeg', hsum' fun j => deg (e j), sum_eq_sum hD']
  obtain ⟨i₂, g₂, s₂, hs₂, hg₂, hfib₂, -, hdata₂, hmap₂⟩ :=
    h𝒟'.exists_index hf h hT P hT' hq₀ hqT₀ hdouble hA' hrigid
  refine ⟨⟨⟨i₁, j₁, i₂, hj₁⟩, ?_, ?_⟩, fun ε hε => ?_⟩
  · exact (congrArg₂ (· * ·) hword (alternatingWord_eq hdata₂)).trans hw.symm
  · rw [(hv.exists_hasClasses h h𝒟').1]
    exact congrArg₂ (· + ·) hfib₁ hfib₂
  -- the discs of the sequence are near the building
  have hpos n : 0 < s.factor n * s.lowerFactor n i :=
    mul_pos (s.pos n).2 (s.tendstoStar.pos n i hib).2.1
  obtain ⟨c₁, hc₁, hct₁⟩ := h𝒟.hasScalings.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target hq
    hqT hs₁
  obtain ⟨c₂, hc₂, hct₂⟩ := h𝒟'.hasScalings.exists_tendsto hpos (by
    simpa [Target.scale_scale, mul_comm] using s.tendsto_lowerTarget i hib) hq₀ hqT₀ hs₂
  choose U hU hUz using hv.exists_eq
  have h1 := s.eventually_isNearMap_move (U := fun n => (U n).1) hUz hg₁
    (mul_ne_zero s₁.ne_zero hq.ne') hmap₁ hct₁ (E := fun _ => 𝒟'.map (P.disc i₂))
    (h := fun _ => g₂) (r' := fun _ => s₂ * q₀) (fun j hj => by
      obtain rfl := hi' hj
      exact ⟨hg₂, mul_ne_zero s₂.ne_zero hq₀.ne', hmap₂⟩) (f' := fun n _ => c₂ n) (fun j hj => by
      obtain rfl := hi' hj
      exact hct₂) hε
  filter_upwards [h1] with n ⟨k, hk, hkD, hkE⟩
  obtain ⟨l, hl, hl1, hl2, hl3⟩ := hkE i hib
  rw [← hpoint] at hl1
  exact ⟨U (s.index n), ⟨k, c₁ n, hc₁ n, hkD, fun _ => ⟨l, c₂ n, hc₂ n, hl1, hl2, hl3⟩⟩, hU _⟩

/-- **A disc on top at the second positive end.**  If the disc that hangs at the last puncture is,
turned about, one with one positive end, the discs run to the building where it is on top. -/
theorem exists_right (hv : 𝒟'.HasDoubleDiscs K p T L R V flip y y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟 : 𝒟.IsRealised id T L R V F 0 y y)
    (h𝒟' : 𝒟'.IsRealisedDouble second id T L R V F flip y y)
    (hr : ∀ D, 𝒟.IsRigid D ↔ deg (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + r)
    (hr' : ∀ D, 𝒟'.IsRigid D ↔
      deg (𝒟'.top D).1 + deg (𝒟'.top D).2 = ∑ i, deg (𝒟'.chord D i) + r')
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (y a.1) (Fin.snoc (fun j => y (e j)) (flip (y a.2)) : Fin (k + 1) → ι)) {i : Fin s.arity}
    (hi : s.source (Fin.last k) = i) (hs : s.broken = {i})
    (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T.scale r))
    (hlow : ∃ r : ℝ, 0 < r ∧ (s.lowerTarget i).IsSame (T.scale r)) {c : Y}
    (hc : s.chord i = flip (y c)) {e₁ : Fin s.arity → Y} (he₁ : ∀ j ≠ i, s.chord j = y (e₁ j))
    (hdeg' : deg a.1 + deg c = ∑ j with j ≠ i, deg (e₁ j) + r')
    (hdeg : deg a.2 = deg c + ∑ j with s.source j.castSucc = i, deg (e j) + r)
    (C : 𝒟.Count) (P : 𝒟'.Count) :
    ∃ t : RightJoined C P a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ rightNhd second t ε := by
  obtain ⟨q, hq, hqT⟩ := htop
  obtain ⟨q₀, hq₀, hqT₀⟩ := hlow
  have hib : i ∈ s.broken := by simp [hs]
  have hi' {j} (hj : j ∈ s.broken) : j = i := by simpa [hs] using hj
  obtain ⟨N, M, x, z, z', f, g, A, A', ⟨hx, hup, hA⟩, ⟨hz, hlo, hA'⟩, hw, hsum', hne, hsum⟩ :=
    hv.exists_split h h𝒟' s hi hs
  have hpure (l : Fin k) : 0 < V.action (y (e l)) ∧ IsPure K V (y (e l)) :=
    ⟨h𝒟'.action_pos.2 _, (hv.isDoubleDisc 0).isPure h.toIsSetting l⟩
  -- the counted lower disc
  obtain ⟨hT', -⟩ := s.isEndDisc_lower i hib
  have hcurve := ((hv.isDoubleDisc 0).of_isEndDisc h hz hlo fun l => hpure _).fst_curve_top h
  rw [hc] at hup hlo hA hA' hcurve
  obtain ⟨i₂, j₂, g₂, s₂, B, ⟨hs₂, hg₂, hmap₂⟩, ⟨hj₂, hletter₂, hpoint₂⟩, hfib₂, hB, hword₂⟩ :=
    h𝒟.exists_index_turn h hT hf hr C hT' hq₀ hqT₀ (P := fun _ : Fin (M + 1) => True) trivial
      ⟨(Equiv.subtypeUnivEquiv fun _ => trivial).symm, Iff.rfl⟩ hz (c := c) (e := fun l => e (g l))
      (by rw [hdeg, hsum' fun j => deg (e j)]; simp) hlo
  have hword₂ : C.toDiscCount.wordAfter i₂ j₂ =
      alternatingWord (fun j => ofAdd (A' j.castSucc 0, A' j.castSucc 1)) fun j => e (g j) := by
    have h1 := (h.eq_of_hasClasses (κ := 0) hlo hz (.inl rfl) hA' hB).1
    simp only [h1]
    exact (hword₂ 1).symm.trans (readWord_alternatingWord _ _ _)
  -- the counted upper disc
  have hletter (l : Fin N) : e₁ (s.source (f l).castSucc) = e (f l) := by
    have h1 := (he₁ _ (hne l)).symm.trans (s.chord_source (f l).castSucc fun h1 => hne l (hi' h1))
    rw [Fin.snoc_castSucc] at h1
    exact h𝒟'.injective.2 h1
  have hdouble := hup.isDoubleDisc h hx (fun l => hpure _)
    (by rw [hf.action_flip]; exact neg_neg_of_pos (h𝒟'.action_pos.2 c)) hcurve
  rw [← hletter₂] at hdouble hA
  have hrigid (D) (hD : 𝒟'.top D = (a.1, 𝒟.chord (C.disc i₂) j₂))
      (hD' : (⟨𝒟'.arity D, 𝒟'.chord D⟩ : Σ k, (Fin k → Y)) = ⟨N, fun l => e (f l)⟩) :
      𝒟'.IsRigid D := by
    rw [hr', hD, hletter₂, hdeg', Finset.sum_filter, hsum, sum_eq_sum hD']
    simp [hletter, hne]
  obtain ⟨i₁, g₁, s₁, hs₁, hg₁, hfib₁, hpoint₁, hdata₁, hmap₁⟩ :=
    h𝒟'.exists_index hf h hT P s.mem_target hq hqT hdouble hA hrigid
  refine ⟨⟨⟨i₂, j₂, i₁, hj₂⟩, ?_, ?_⟩, fun ε hε => ?_⟩
  · exact (congrArg₂ (· * ·) (alternatingWord_eq hdata₁) hword₂).trans hw.symm
  · rw [(hv.exists_hasClasses h h𝒟').1]
    exact congrArg₂ (· + ·) hfib₂ hfib₁
  -- the discs of the sequence are near the building
  have hpos n : 0 < s.factor n * s.lowerFactor n i :=
    mul_pos (s.pos n).2 (s.tendstoStar.pos n i hib).2.1
  obtain ⟨c₁, hc₁, hct₁⟩ := h𝒟'.hasScalings.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target
    hq hqT hs₁
  obtain ⟨c₂, hc₂, hct₂⟩ := h𝒟.hasScalings.exists_tendsto hpos (by
    simpa [Target.scale_scale, mul_comm] using s.tendsto_lowerTarget i hib) hq₀ hqT₀ hs₂
  choose U hU hUz using hv.exists_eq
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ :=
    exists_isNearMap_move (HalfMap.move g₂⁻¹ 1 (𝒟.map (C.disc i₂))) g₂ 1 hε
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ :=
    exists_isNearBoundary_smul (g := 1) (by simp) (g₂ • I) (second (P.disc i₁)) hε
  have hinv : g₂⁻¹ 1 0 = -g₂ 1 0 ∧ g₂⁻¹ 0 0 = g₂ 1 1 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  obtain ⟨δ₃, hδ₃, hδ₃'⟩ := exists_isNearBoundary_of_infty (g := g₂⁻¹)
    (by rw [hinv.1]; exact neg_ne_zero.2 hg₂) hε
  have hδ : 0 < min (min ε δ₁) (min δ₂ δ₃) := by positivity
  have h1 := s.eventually_isNearMap_move (U := fun n => (U n).1) hUz hg₁
    (mul_ne_zero s₁.ne_zero hq.ne') hmap₁ hct₁
    (E := fun _ => HalfMap.move g₂⁻¹ 1 (𝒟.map (C.disc i₂))) (h := fun _ => 1)
    (r' := fun _ => s₂ * q₀) (fun j hj => by
      obtain rfl := hi' hj
      refine ⟨by simp, mul_ne_zero s₂.ne_zero hq₀.ne', fun z => ?_⟩
      have h2 := hmap₂ (g₂⁻¹ • z)
      rw [smul_inv_smul] at h2
      rw [one_smul, ← h2]
      simp [HalfMap.move]) (f' := fun n _ => c₂ n) (fun j hj => by
      obtain rfl := hi' hj
      exact hct₂) hδ
  filter_upwards [h1] with n ⟨k, hk, hkD, hkE⟩
  obtain ⟨l, hl, hl1, hl2, hl3⟩ := hkE i hib
  rw [← hpoint₁] at hl1
  refine ⟨U (s.index n), ⟨k, c₁ n, hc₁ n, hkD.mono hδ ((min_le_left _ _).trans (min_le_left _ _)),
    fun _ => ⟨l * g₂, c₂ n, hc₂ n, ?_, ?_, ?_⟩⟩, hU _⟩
  · have h2 := hδ₂' l hl (hl1.mono hδ ((min_le_right _ _).trans (min_le_left _ _)))
    simpa [mul_smul] using h2
  · have h2 := hδ₃' _ (hl2.mono hδ ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hinv.1, hinv.2, div_neg, ← neg_div, ← hpoint₂] at h2
    rwa [mul_inv_rev, mul_smul]
  · have h2 := hδ₁' _ 1 (hl3.mono hδ ((min_le_left _ _).trans (min_le_right _ _))) (by simpa)
    rwa [HalfMap.move_move, HalfMap.move_move, one_mul, one_mul, inv_mul_cancel, HalfMap.move_one,
      mul_assoc] at h2

end DiscKind.HasDoubleDiscs

end KnotContact
