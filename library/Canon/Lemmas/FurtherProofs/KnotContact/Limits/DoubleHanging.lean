/-
Limits of discs of one word with two positive ends: discs, and buildings with one disc hanging.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ClassLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleCounted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleWord
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.NearHanging

/-!
# Limit discs and hanging discs with two positive ends

Discs of one word with two positive ends whose limit does not break converge to a disc of this word.
If the limit breaks at one puncture before the last one into two rigid discs, they run to a building
with a disc with one positive end hanging.

## Main results

* `KnotContact.DiscKind.IsRealisedDouble.exists_hasDoubleDiscs`: classes have discs.
* `KnotContact.DiscKind.HasDoubleDiscs.exists_tendsto`: limit discs.
* `KnotContact.DiscKind.HasDoubleDiscs.exists_hanging`: hanging discs.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness DiscKind.Count

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X}
  {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ}
  {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- The classes of a disc with its last puncture listed apart. -/
private theorem hasClasses_snoc {N : ℕ} {q : Fin (N + 1) → ℝ} {g : Fin (N + 1) → ι} {c : Fin N → Y}
    {f : ι} (hc : ∀ j, g (Fin.castSucc j) = y (c j)) (hf : g (Fin.last N) = f) {w : ℂ → Phase}
    {z : S.FramedChord} {A : Fin (N + 1 + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses w q (fun j => F (g j)) z A) :
    S.HasClasses w (Fin.snoc (fun j => q (Fin.castSucc j)) (q (Fin.last N)) : Fin (N + 1) → ℝ)
      (fun j => F ((Fin.snoc (fun j => y (c j)) f : Fin (N + 1) → ι) j)) z A := by
  have h1 : (Fin.snoc (fun j => y (c j)) f : Fin (N + 1) → ι) = g := by
    rw [← hf, ← funext hc]
    exact Fin.snoc_init_self (α := fun _ => ι) g
  rw [h1]
  exact (Fin.snoc_init_self (α := fun _ => ℝ) q).symm ▸ hA

/-- Classes have discs. -/
theorem IsRealisedDouble.exists_hasDoubleDiscs
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → Y}
    (v : ℕ → 𝒟.Moduli a (alternatingWord β e) m) :
    ∃ (b : ℕ → Fin k → ℝ) (b' : ℕ → ℝ) (u : ℕ → ℂ → Phase),
      𝒟.HasDoubleDiscs K p T L R V flip x y v b b' e u := by
  choose U hU using fun n => Quotient.exists_rep (v n)
  choose b b' u A hu hU' _ using fun n => h𝒟.mem_maps_iff.1 (U n).2
  exact ⟨b, b', u, hu, fun n => ⟨U n, hU n, hU' n⟩⟩

/-- **Limit discs.**  Discs with two positive ends that converge without breaking have a limit of
their word. -/
theorem HasDoubleDiscs.exists_tendsto (hv : 𝒟.HasDoubleDiscs K p T L R V flip x y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p)
    (hKp : Disjoint (conormalCone K) (fibreCone p))
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (x a.1) (Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι))
    (hs : s.broken = ∅) (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T.scale r)) :
    ∃ q, Tendsto (fun n => v (s.index n)) atTop (𝓝 q) := by
  obtain ⟨r, hr, hsT⟩ := htop
  have hi i : i ∉ s.broken := by simp [hs]
  obtain ⟨N, τ, hτ, hdisc⟩ := s.exists_isDoubleDisc h.toIsSetting hp hv.isDoubleDisc (hi _)
  have hinj {i j} (h : s.source i = s.source j) : i = j :=
    (s.tendstoStar.existsUnique _ (hi _)).unique h rfl
  -- the letters of the limit disc
  have hletter (j : Fin N) : ∃ i : Fin k, s.source i.castSucc = τ j.castSucc := by
    obtain ⟨i, h1, -⟩ := s.tendstoStar.existsUnique (τ j.castSucc) (hi _)
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h2 : i = Fin.last k =>
      Fin.castSucc_ne_last j (τ.injective (by rw [hτ, ← h1, h2]))
    exact ⟨i, h1⟩
  choose f hf using hletter
  have hchord (j : Fin N) : s.chord (τ j.castSucc) = y (e (f j)) := by
    rw [← hf, s.chord_source _ (hi _), Fin.snoc_castSucc]
  obtain ⟨A, A', hA, -, hw⟩ := hv.exists_words h h𝒟 s τ fun i => Fintype.orderIsoFinOfCardEq _ rfl
  have hw := hw (fun j => chordLetter ((Fin.snoc (fun i => some (e (f i))) none :
    Fin (N + 1) → Option Y) j)) (fun i h => absurd h (hi _)) (fun i j hij _ => by
      induction j using Fin.lastCases with
      | last => rw [hinj (hij.trans hτ), Fin.snoc_last, Fin.snoc_last]
      | cast j => rw [hinj (hij.trans (hf j).symm), Fin.snoc_castSucc, Fin.snoc_castSucc]) 1
  rw [substWord_chordLetter, readWord_alternatingWord] at hw
  have hlast : s.chord (τ (Fin.last N)) = flip (x a.2) := by
    rw [hτ, s.chord_source _ (hi _), Fin.snoc_last]
  simp only [hchord] at hdisc
  replace hA := hasClasses_snoc hchord hlast hA
  -- the limit disc is one of the kind
  obtain ⟨D, hD, -, -, hDz, β, hβ, hβw⟩ :=
    h𝒟.exists_disc_hasArcs h.toIsSetting s.mem_target hr hsT hdisc hA
  obtain ⟨rfl, -⟩ := hv.exists_hasClasses h h𝒟
  subst hw
  have hmem : 𝒟.map D ∈ 𝒟.maps a _ 0 := ⟨D, β, hD, hβ, hβw.symm, rfl⟩
  -- the discs of the sequence are near it up to symmetries
  obtain ⟨g, hg, hg'⟩ := h𝒟.hasScalings.exists_tendsto (fun n => (s.pos n).2) s.tendsto_target hr
    hsT (one_mem _)
  choose U hU hUz using hv.exists_eq
  refine ⟨MapModuli.mk _ ⟨𝒟.map D, hmem⟩, tendsto_mk_of_isNearMap fun ε hε => ?_⟩
  have h1 := s.eventually_isNearMap_move (U := fun n => (U n).1) hUz (D := 𝒟.map D) (g := 1)
    (by simp) hr.ne' (by simpa using hDz) (f := fun n => g n) (by simpa using hg')
    (E := fun _ => 𝒟.map D) (h := fun _ => 1) (r' := fun _ => 1) (fun i h => absurd h (hi i))
    (f' := 0) (fun i h => absurd h (hi i)) hε
  filter_upwards [h1] with n ⟨k, hk, hkD, _⟩
  refine ⟨⟨_, (h𝒟.move_mem_maps_iff h.toIsSetting hT hKp (U _).2 k (hg n)).2 hk⟩, ?_, hkD⟩
  rw [← hU]
  exact (MapModuli.mk_eq_mk.2 ⟨k, g n, hg n, rfl⟩).symm

/-- **Hanging discs.**  Discs with two positive ends that break at one puncture before the last one
run to a building with a disc with one positive end hanging, if the two limit discs are rigid. -/
theorem HasDoubleDiscs.exists_hanging (hv : 𝒟.HasDoubleDiscs K p T L R V flip x y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
    (hp : ∀ i, (V.map i 1).1 = p → (V.map i (-1)).1 ≠ p) (hf : IsFlip V F flip)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {𝒟₀ : DiscKind Y Y} (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F 0 y y)
    (h₀ : 𝒟₀.scalings = Units.posSubgroup ℝ) {degX : X → ℤ} {deg : Y → ℤ} {r r₀ : ℤ}
    (hr : ∀ D, 𝒟.IsRigid D ↔
      degX (𝒟.top D).1 + degX (𝒟.top D).2 = ∑ i, deg (𝒟.chord D i) + r)
    (hr₀ : ∀ D, 𝒟₀.IsRigid D ↔ deg (𝒟₀.top D) = ∑ i, deg (𝒟₀.chord D i) + r₀)
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (x a.1) (Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι)) {i : Fin s.arity}
    (hs : s.broken = {i}) (hi : i ≠ s.source (Fin.last k))
    (htop : ∃ r : ℝ, 0 < r ∧ s.target.IsSame (T.scale r))
    (hlow : ∃ r : ℝ, 0 < r ∧ (s.lowerTarget i).IsSame (T₀.scale r)) {e₁ : Fin s.arity → Y}
    (he₁ : ∀ j ≠ s.source (Fin.last k), s.chord j = y (e₁ j))
    (hdeg : degX a.1 + degX a.2 = ∑ j with j ≠ s.source (Fin.last k), deg (e₁ j) + r)
    (hdeg₀ : deg (e₁ i) = ∑ j with s.source j.castSucc = i, deg (e j) + r₀) (C : 𝒟.Count)
    (C₀ : 𝒟₀.Count) :
    ∃ t : C.Hanging C₀ a w m, ∀ ε > 0, ∀ᶠ n in atTop, v (s.index n) ∈ hangingNhd t ε := by
  obtain ⟨q, hq, hqT⟩ := htop
  obtain ⟨q₀, hq₀, hqT₀⟩ := hlow
  have hib : i ∈ s.broken := by simp [hs]
  have hi' {j} (hj : j ∈ s.broken) : j = i := by simpa [hs] using hj
  have hk : s.source (Fin.last k) ∉ s.broken := fun h1 => hi (hi' h1).symm
  obtain ⟨N, τ, hτ, hdisc⟩ := s.exists_isDoubleDisc h.toIsSetting hp hv.isDoubleDisc hk
  have hne (j : Fin N) : τ j.castSucc ≠ s.source (Fin.last k) := fun h1 =>
    Fin.castSucc_ne_last j (τ.injective (h1.trans hτ.symm))
  obtain ⟨j₀, rfl⟩ : ∃ j : Fin N, τ j.castSucc = i := by
    obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 fun h1 : τ.symm i = Fin.last N =>
      hi (by rw [← hτ, ← h1, τ.apply_symm_apply])
    exact ⟨j, by rw [hj, τ.apply_symm_apply]⟩
  let σ (j) := Fintype.orderIsoFinOfCardEq {i // s.source i = τ j} rfl
  obtain ⟨A, A', hA, hA', hw⟩ := hv.exists_words h h𝒟 s τ σ
  have hchord (j : Fin N) : s.chord (τ j.castSucc) = y (e₁ (τ j.castSucc)) := he₁ _ (hne j)
  have hlast : s.chord (τ (Fin.last N)) = flip (x a.2) := by
    rw [hτ, s.chord_source _ hk, Fin.snoc_last]
  simp only [hchord] at hdisc
  replace hA := hasClasses_snoc hchord hlast hA
  -- the counted upper disc
  have hsum : ∑ j with j ≠ s.source (Fin.last k), deg (e₁ j) =
      ∑ j : Fin N, deg (e₁ (τ j.castSucc)) := by
    rw [Finset.sum_filter, ← τ.toEquiv.sum_comp, Fin.sum_univ_castSucc]
    simp [hτ, hne]
  obtain ⟨i₁, g₁, s₁, hs₁, hg₁, hfib₁, -, hdata₁, hmap₁⟩ :=
    h𝒟.exists_index hf h hT C s.mem_target hq hqT hdisc hA fun D hD hD' => by
      have key {k' : ℕ} {c' : Fin k' → Y}
          (h1 : (⟨k', c'⟩ : Σ k, Fin k → Y) = ⟨N, fun j => e₁ (τ j.castSucc)⟩) :
          ∑ j, deg (c' j) = ∑ j : Fin N, deg (e₁ (τ j.castSucc)) := by
        cases h1
        rfl
      rw [hr, hD, key hD', hdeg, hsum]
  have key₁ {k' : ℕ} {b' : Fin k' → ℝ} {c' : Fin k' → Y} {β'}
      (h1 : (⟨k', b', c', β'⟩ : BoundaryList Y) =
          ⟨_, fun j => (s.point (τ j.castSucc) - g₁ 0 0 * g₁ 0 1) / g₁ 0 0 ^ 2,
            fun j => e₁ (τ j.castSucc), fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)⟩) :
      ∃ j, c' j = e₁ (τ j₀.castSucc) ∧
        b' j = (s.point (τ j₀.castSucc) - g₁ 0 0 * g₁ 0 1) / g₁ 0 0 ^ 2 ∧
        ∀ z, substWord β' (Function.update (fun l => chordLetter (c' l)) j z) =
          substWord (fun j => ofAdd (A j.castSucc 0, A j.castSucc 1))
            (Function.update (fun l => chordLetter (e₁ (τ l.castSucc))) j₀ z) := by
    cases h1
    exact ⟨j₀, rfl, rfl, fun z => rfl⟩
  obtain ⟨j₁, hj₁, hpoint, hword⟩ := key₁ hdata₁
  -- the counted lower disc
  obtain ⟨f, hf⟩ : ∃ f : Fin (Fintype.card {i // s.source i = τ j₀.castSucc}) → Fin k,
      ∀ l, (f l).castSucc = (σ j₀.castSucc l).1 :=
    Classical.skolem.1 fun l => Fin.exists_castSucc_eq.2 fun h1 => hi (by
      rw [← (σ j₀.castSucc l).2, h1])
  have hfs l : s.source (f l).castSucc = τ j₀.castSucc := by rw [hf, (σ j₀.castSucc l).2]
  have hfm : StrictMono f := fun l l' hl => by
    rw [← Fin.castSucc_lt_castSucc_iff, hf, hf]
    exact (σ j₀.castSucc).strictMono hl
  have hdeg' : deg (𝒟.chord (C.disc i₁) j₁) = ∑ l, deg (e (f l)) + r₀ := by
    rw [hj₁, hdeg₀]
    exact congrArg (· + r₀) (Finset.sum_nbij f (by simp [hfs]) hfm.injective.injOn (fun j hj =>
      ⟨(σ j₀.castSucc).symm ⟨_, by simpa using hj⟩, by simp, Fin.castSucc_injective _ (by
        rw [hf, OrderIso.apply_symm_apply])⟩) fun _ _ => rfl).symm
  have hdisc' := (s.isEndDisc_lower _ hib).2.comp_equiv (σ j₀.castSucc).toEquiv
  have hcl := hA' _ hib
  simp only [RelIso.coe_fn_toEquiv, ← hf, Fin.snoc_castSucc, hchord, ← hj₁] at hdisc' hcl
  obtain ⟨i₂, g₂, s₂, hs₂, hg₂, hfib₂, hdata₂, hmap₂⟩ :=
    h𝒟₀.exists_index h hT₀ hr₀ C₀ (s.isEndDisc_lower _ hib).1 hq₀ hqT₀ (fun l l' hl =>
      s.lowerPoint_lt (fun n => (hv.isDoubleDisc n).1) hib (hfs l) (hfs l')
        (Fin.castSucc_lt_castSucc_iff.2 (hfm hl))) hdeg' hdisc' hcl
  have key₂ {k' k : ℕ} {b' : Fin k' → ℝ} {c' : Fin k' → Y} {β'} {b : Fin k → ℝ} {c : Fin k → Y} {β}
      (h1 : (⟨k', b', c', β'⟩ : BoundaryList Y) = ⟨k, b, c, β⟩) :
      alternatingWord β' c' = alternatingWord β c := by
    cases h1
    rfl
  -- the word of the building
  have hw := hw (Fin.snoc (Function.update (fun l => chordLetter (some (e₁ (τ l.castSucc)))) j₀
    (alternatingWord (fun l => ofAdd (A' j₀.castSucc l 0, A' j₀.castSucc l 1))
      fun l => some (e (f l)))) (chordLetter none))
      (fun j hj => by
        obtain rfl := τ.injective (hi' hj)
        rw [Fin.snoc_castSucc, Function.update_self]
        simp only [← hf, Fin.snoc_castSucc])
      (fun i j hij hj => by
        induction j using Fin.lastCases with
        | last =>
          rw [(s.tendstoStar.existsUnique _ hk).unique (hij.trans hτ) rfl, Fin.snoc_last,
            Fin.snoc_last]
        | cast j =>
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 : i = Fin.last k =>
            hne j (by rw [← hij, h1])
          have h1 := (hchord j).symm.trans (hij ▸ s.chord_source i.castSucc (hij ▸ hj))
          rw [Fin.snoc_castSucc] at h1
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Function.update_of_ne (by
            rintro rfl
            exact hj hib), h𝒟.injective.2 h1]) 1
  rw [substWord_snoc, readWord_mul, readWord_mul, readWord_inl, readWord_chordLetter,
    Option.elim_none, readWord_substWord_mul (v := Function.update
      (fun l => chordLetter (e₁ (τ l.castSucc))) j₀ (C₀.toDiscCount.word i₂)) _ fun j z => ?_] at hw
  swap
  · obtain rfl | hj := eq_or_ne j j₀
    · rw [Function.update_self, Function.update_self, ← substWord_chordLetter,
        readWord_substWord_mul (v := fun l => chordLetter (e (f l))) _
          fun l => readWord_chordLetter _, substWord_chordLetter]
      exact congrArg (· * z) (key₂ hdata₂).symm
    · rw [Function.update_of_ne hj, Function.update_of_ne hj, readWord_chordLetter]
      rfl
  have hfib₂' : C₀.fibre i₂ = 0 := hfib₂
  exact ⟨⟨⟨i₁, j₁, i₂⟩, (hword _).trans (hw.trans (mul_one _)).symm, by
    simp [hfib₁, hfib₂', (hv.exists_hasClasses h h𝒟).1]⟩, fun ε hε =>
      s.eventually_mem_hangingNhd h.toIsSetting hs (by rw [hchord]; exact h𝒟.action_pos.2 _)
        h𝒟.hasScalings h₀ hv.exists_eq ⟨⟨i₁, j₁, i₂⟩, _⟩ hq hqT hg₁ hs₁ hmap₁ hpoint hg₂
        (mul_pos (by simpa [h₀] using hs₂) hq₀) hmap₂ hε⟩

end DiscKind

end KnotContact
