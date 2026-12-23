/-
The maps of a kind of discs among the discs of a setting with the same ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FixedInfinity
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NeckLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ScaledDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Affine
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Limits

/-!
# The maps of a kind of discs

The discs of a kind are discs of a setting of compactness with their classes.  Discs that are the
same have the same word, and the discs with one word are an open part of the discs with the same
ends.

## Main results

* `KnotContact.DiscKind.IsRealised.mem_maps_iff`: the discs with one word.
* `KnotContact.DiscKind.IsRealised.isOpenPart`: near a disc all discs with its ends have its word.
* `KnotContact.DiscKind.IsRealised.exists_of_isSame`: discs that are the same.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.DiscKind.IsRealised

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {w : ChordWord Y} {m : ℤ}

/-- The maps of discs with one word, as discs of the setting with their classes. -/
theorem mem_maps_iff (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) {k : ℕ}
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {c : Fin k → Y} {v : HalfMap} :
    v ∈ 𝒟.maps a (alternatingWord β c) m ↔ ∃ (b : Fin k → ℝ) (u : ℂ → Phase)
      (A : Fin (k + 1) → Fin 3 → ℤ), StrictMono b ∧
        IsEndDisc T L R V b (x a) (fun i => y (c i)) u ∧ (∀ z : ℍ, v z = u z) ∧
        S.HasClasses u b (fun i => F (y (c i))) (F (x a)) A ∧
        (β = fun j => ofAdd (A j 0, A j 1)) ∧ m = κ (∑ j, A j 2) := by
  constructor
  · rintro ⟨D, β', rfl, hD, hw, rfl⟩
    cases alternatingWord_injective hw
    obtain ⟨hb, u, hu, hdisc, harcs⟩ := h𝒟.exists_isEndDisc D
    obtain ⟨A, hA⟩ := (harcs _ _).1 hD
    exact ⟨_, u, A, hb, hdisc, hu, hA⟩
  · rintro ⟨b, u, A, hb, hdisc, hu, hA, rfl, rfl⟩
    obtain ⟨D, rfl, hD, hDu⟩ := h𝒟.exists_disc hb hdisc
    cases hD
    obtain ⟨-, u', hu', hdisc', harcs⟩ := h𝒟.exists_isEndDisc D
    exact ⟨D, _, rfl, (harcs _ _).2 ⟨A, hA.congr fun z => hdisc.eq_of_eq hdisc' fun z =>
      (hDu z).symm.trans (hu' z), rfl, rfl⟩, rfl,
        ContinuousMap.ext fun z => (hDu z).trans (hu z).symm⟩

/-- The maps with one word have its ends. -/
private theorem maps_subset (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) {k : ℕ}
    {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {c : Fin k → Y} :
    𝒟.maps a (alternatingWord β c) m ⊆ cylinderMaps T L R V (x a) fun i => y (c i) := fun v hv => by
  obtain ⟨b, u, -, hb, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
  exact ⟨b, u, hb, hu, hvu⟩

/-- The scalings of a kind of discs keep the target. -/
theorem isSame_scale {back : HalfMap → HalfMap} (h𝒟 : 𝒟.IsRealised back T L R V F κ x y)
    {s : ℝˣ} (hs : s ∈ 𝒟.scalings) : 0 < (s : ℝ) ∧ (T.scale (s : ℝ)⁻¹).IsSame T := by
  obtain ⟨h1, h2⟩ | ⟨h1, -⟩ := h𝒟.hasScalings
  · rw [h1] at hs
    exact ⟨hs, h2 _ (inv_pos.2 hs)⟩
  · rw [h1, Subgroup.mem_bot] at hs
    rw [hs, Units.val_one, inv_one, Target.scale_one]
    exact ⟨one_pos, .refl T⟩

/-- Symmetries between discs with the same ends fix infinity. -/
private theorem apply_eq_zero (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) (h : IsSetting 𝒯 L R V)
    (hT : T ∈ 𝒯) {k : ℕ} {c : Fin k → Y} {v : HalfMap}
    (hv : v ∈ cylinderMaps T L R V (x a) fun i => y (c i)) {g : SL(2, ℝ)} {s : ℝˣ}
    (hs : s ∈ 𝒟.scalings)
    (hgv : HalfMap.move g s v ∈ cylinderMaps T L R V (x a) fun i => y (c i)) : g 1 0 = 0 := by
  obtain ⟨hs0, hsT⟩ := h𝒟.isSame_scale hs
  obtain ⟨b, u, hb, hu, hvu⟩ := hv
  obtain ⟨b', u', hb', hu', hvu'⟩ := hgv
  have hpos := And.intro (h𝒟.action_pos.1 a) fun i => h𝒟.action_pos.2 (c i)
  refine (h.eq_of_move hT hb hb' hpos hpos hs0 hu (hsT.symm.isEndDisc hu') fun z => ?_).1
  rw [← hvu', scaleFibre, ← hvu]
  rfl

/-- A symmetry keeps the word of a disc if it fixes infinity, and else there is no such disc. -/
theorem move_mem_maps_iff (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) (h : IsFramedSetting 𝒯 L R V F)
    (hT : T ∈ 𝒯) {v : HalfMap} (hv : v ∈ 𝒟.maps a w m) (g : SL(2, ℝ)) {s : ℝˣ}
    (hs : s ∈ 𝒟.scalings) : HalfMap.move g s v ∈ 𝒟.maps a w m ↔ g 1 0 = 0 := by
  obtain ⟨k, β, c, rfl⟩ : ∃ (k : ℕ) (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (c : Fin k → Y),
    w = alternatingWord β c := by
    obtain ⟨D, β, -, -, hw, -⟩ := hv
    exact ⟨_, β, _, hw⟩
  refine ⟨fun hgv => h𝒟.apply_eq_zero h.toIsSetting hT (h𝒟.maps_subset hv) hs (h𝒟.maps_subset hgv),
    fun hg => ?_⟩
  obtain ⟨hs0, hsT⟩ := h𝒟.isSame_scale hs
  obtain ⟨ha, hga⟩ := coe_smul_eq hg
  obtain ⟨b, u, A, hb, hu, hvu, hA, hβm⟩ := h𝒟.mem_maps_iff.1 hv
  refine h𝒟.mem_maps_iff.2 ⟨_, _, A, fun i j hij => ?_, hsT.isEndDisc
    (hu.comp_affine h.toIsSetting hT ha (g 0 0 * g 0 1) hs0), fun z => ?_,
      (LinkCoordinates.hasClasses_affine ha hs0).2 hA, hβm⟩
  · have := hb hij
    gcongr
  · rw [← hga, scaleFibre, ← hvu]
    rfl

/-- **Near a disc all discs with its ends have its word.** -/
theorem isOpenPart (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) (h : IsFramedSetting 𝒯 L R V F)
    (hT : T ∈ 𝒯) {k : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (c : Fin k → Y) :
    IsOpenPart 𝒟.scalings (𝒟.maps a (alternatingWord β c) m)
      (cylinderMaps T L R V (x a) fun i => y (c i)) where
  subset := h𝒟.maps_subset
  eventually_mem v hv := by
    by_contra hcon
    obtain ⟨v', hv', hmem⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually self_mem_nhdsWithin)
    choose b' u' hb' hu' hvu' using fun n => (hmem n).2
    obtain ⟨b, u, A, hb, hu, hvu, hA, hβm⟩ := h𝒟.mem_maps_iff.1 hv
    have h1 := h.tendstoDisc (fun n => ⟨hT, hu' n⟩) ⟨hT, hu⟩
      (Target.tendstoTarget_of_isSame fun _ => .refl T)
      (fun n i j hij => hb' n (hb.lt_iff_lt.1 hij))
      ((Gluing.tendstoLocallyUniformlyOn_iff_tendsto (fun n z => (hvu' n z).symm) hvu).2
        (hv'.mono_right nhdsWithin_le_nhds))
    obtain ⟨n, hn⟩ := (LinkCoordinates.HasClasses.of_tendstoDisc hb (h.isFramedDisc hu) hA
      (fun n => h.isFramedDisc (hu' n)) h1).exists
    exact (hmem n).1 (h𝒟.mem_maps_iff.2 ⟨_, _, A, hb' n, hu' n, hvu' n, hn, hβm⟩)
  move_mem g s hs v hv hgv := (h𝒟.move_mem_maps_iff h hT hv g hs).2 <|
    h𝒟.apply_eq_zero h.toIsSetting hT (h𝒟.maps_subset hv) hs hgv

/-- Letters are known from their cylinders. -/
private theorem list_eq {k k' : ℕ} {b : Fin k → ℝ} {b' : Fin k' → ℝ} {c : Fin k → Y}
    {c' : Fin k' → Y} (hy : Function.Injective y) (h : (⟨k', b', fun i => y (c' i)⟩ :
      Σ k, (Fin k → ℝ) × (Fin k → ι)) = ⟨k, b, fun i => y (c i)⟩) :
    (⟨k', b', c'⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ := by
  obtain rfl : k' = k := congrArg Sigma.fst h
  obtain ⟨rfl, h1⟩ := Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
  obtain rfl : c' = c := funext fun i => hy (congrFun h1 i)
  rfl

/-- Discs that agree on the open half plane have one word and one exponent. -/
private theorem word_eq {back : HalfMap → HalfMap} (h𝒟 : 𝒟.IsRealised back T L R V F κ x y)
    (h : IsFramedSetting 𝒯 L R V F) {k k' : ℕ} {b : Fin k → ℝ} {b' : Fin k' → ℝ} {c : Fin k → Y}
    {c' : Fin k' → Y} (hbc : (⟨k', b', c'⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩)
    (hb' : StrictMono b') {u u' : ℂ → Phase} (hu : IsEndDisc T L R V b (x a) (fun i => y (c i)) u)
    (hu' : IsEndDisc T L R V b' (x a) (fun i => y (c' i)) u')
    (huu' : ∀ z : ℍ, u z = u' z) {A : Fin (k + 1) → Fin 3 → ℤ}
    {A' : Fin (k' + 1) → Fin 3 → ℤ} (hA : S.HasClasses u b (fun i => F (y (c i))) (F (x a)) A)
    (hA' : S.HasClasses u' b' (fun i => F (y (c' i))) (F (x a)) A') :
    alternatingWord (fun j => ofAdd (A j 0, A j 1)) c =
      alternatingWord (fun j => ofAdd (A' j 0, A' j 1)) c' ∧ κ (∑ j, A j 2) = κ (∑ j, A' j 2) := by
  cases hbc
  obtain ⟨h1, h2⟩ := h.eq_of_hasClasses hu' hb' (h𝒟.eq_zero_or.imp_right fun h => h hu')
    (hA.congr fun z => hu.eq_of_eq hu' huu') hA'
  exact ⟨congrArg (alternatingWord · _) (funext fun j => by rw [(h1 j).1, (h1 j).2]), h2⟩

/-- Discs that are the same have the same chords, words and exponents, and corresponding
punctures. -/
theorem exists_of_isSame {back : HalfMap → HalfMap} (h𝒟 : 𝒟.IsRealised back T L R V F κ x y)
    (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) {D E : 𝒟.Disc} (hDE : 𝒟.IsSame D E) :
    𝒟.top E = 𝒟.top D ∧ (∀ β β' m m', 𝒟.HasArcs D β m → 𝒟.HasArcs E β' m' →
      alternatingWord β (𝒟.chord D) = alternatingWord β' (𝒟.chord E) ∧ m = m') ∧
      ∃ (g : SL(2, ℝ)) (s : ℝˣ), s ∈ 𝒟.scalings ∧ g 1 0 = 0 ∧
        back (𝒟.map E) = HalfMap.move g s (back (𝒟.map D)) ∧
        (⟨𝒟.arity E, 𝒟.puncture E, 𝒟.chord E⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) =
          ⟨𝒟.arity D, fun i => (𝒟.puncture D i - g 0 0 * g 0 1) / g 0 0 ^ 2, 𝒟.chord D⟩ := by
  obtain ⟨g, s, hs, hDE⟩ := hDE
  have hback : back (𝒟.map E) = HalfMap.move g s (back (𝒟.map D)) := by rw [← hDE, h𝒟.back_move]
  obtain ⟨hs0, hsT⟩ := h𝒟.isSame_scale hs
  obtain ⟨hb, u, hu, hdisc, harcs⟩ := h𝒟.exists_isEndDisc D
  obtain ⟨hb', u', hu', hdisc', harcs'⟩ := h𝒟.exists_isEndDisc E
  have huu' (z : ℍ) : u' z = scaleFibre s (u ↑(g • z)) := by
    rw [← hu', hback, scaleFibre, ← hu]
    rfl
  obtain ⟨hg, htop, hlist⟩ := h.toIsSetting.eq_of_move hT hb hb'
    ⟨h𝒟.action_pos.1 _, fun _ => h𝒟.action_pos.2 _⟩ ⟨h𝒟.action_pos.1 _, fun _ => h𝒟.action_pos.2 _⟩
    hs0 hdisc (hsT.symm.isEndDisc hdisc') huu'
  replace hlist := list_eq h𝒟.injective.2 hlist
  replace htop := h𝒟.injective.1 htop
  refine ⟨htop, fun β β' m m' hD hE => ?_, g, s, hs, hg, hback, hlist⟩
  obtain ⟨A, hA, rfl, rfl⟩ := (harcs _ _).1 hD
  obtain ⟨A', hA', rfl, rfl⟩ := (harcs' _ _).1 hE
  obtain ⟨ha, hga⟩ := coe_smul_eq hg
  rw [htop] at hdisc' hA'
  exact h𝒟.word_eq h hlist hb' (hsT.isEndDisc (hdisc.comp_affine h.toIsSetting hT ha _ hs0)) hdisc'
    (fun z => ((huu' z).trans (by rw [hga])).symm)
    ((LinkCoordinates.hasClasses_affine ha hs0).2 hA) hA'

end KnotContact.DiscKind.IsRealised
