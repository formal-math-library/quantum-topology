/-
Numbered ends for buildings of discs with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.LastLetter

/-!
# Numbered ends for discs with two positive punctures

The discs with two positive punctures near a building of rigid discs are numbered by the length of
the neck, among the discs with the word of the building.  In this word nothing is kept after the
letter `none` of the second positive puncture, which is the last one.

## Main results

* `KnotContact.DiscKind.IsRealisedDouble.exists_isNumberedEnd`: buildings of discs of a setting.
* `KnotContact.DiscKind.Count.exists_isNumberedEnd_hangingNhd_double`,
  `KnotContact.DiscKind.Count.exists_isNumberedEnd_coveredNhd_double`,
  `KnotContact.DiscKind.Count.exists_isNumberedEnd_leftNhd`: buildings of counted discs.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ δ' : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}

/-- Far left the boundary of a disc is over the knot, if its chord at infinity has its left edge
there. -/
theorem LinkCoordinates.IsFramedDisc.eventually_mem_conormalCone {κ : Type*} [Finite κ]
    {u : ℂ → Phase} {b : κ → ℝ} {e : κ → S.FramedChord} {c : S.FramedChord}
    (h : S.IsFramedDisc u b e c) (hc : (c.curve Real.pi).1 ≠ q) :
    ∀ᶠ t : ℝ in atBot, u t ∈ conormalCone K := by
  filter_upwards [((continuous_fst.tendsto _).comp h.tendsto_atBot_atTop.1).eventually_ne hc,
    eventually_all.2 fun i => eventually_ne_atBot (b i)] with t ht ht'
  exact (h.boundary t ht').resolve_right fun h1 => ht h1.1

/-- This is so if no chord at a puncture has its left edge over the point. -/
theorem LinkCoordinates.IsFramedDisc.fst_curve_top_ne {κ : Type*} [Finite κ] {u : ℂ → Phase}
    {b : κ → ℝ} {e : κ → S.FramedChord} {c : S.FramedChord} (h : S.IsFramedDisc u b e c)
    (he : ∀ i, ((e i).curve Real.pi).1 ≠ q) (i : κ) : (c.curve Real.pi).1 ≠ q := by
  refine S.fst_ne_of_tendsto ?_ h.tendsto_atBot_atTop.1
  filter_upwards [eventually_all.2 fun i => eventually_lt_atBot (b i)] with s hs
    using h.mem_conormalCone he (fun i => (hs i).ne) (hs i)

/-- A word with another word put in at its last letter. -/
theorem readWord_substWord_update {Y : Type} {k : ℕ} {j : Fin k} (hj : (j : ℕ) + 1 = k)
    (β : Fin (k + 1) → Multiplicative (ℤ × ℤ)) (c : Fin k → Y) (w : ChordWord (Option Y))
    (v : ChordWord Y) :
    readWord Y (substWord β (Function.update (fun i => chordLetter (some (c i))) j w)) v =
      Monoid.Coprod.inl (β 0) * ((List.ofFn fun i =>
        chordLetter (c i) * Monoid.Coprod.inl (β i.succ)).take j).prod *
          readWord Y w (Monoid.Coprod.inl (β (Fin.last k)) * v) := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨j, hj.symm⟩
  obtain rfl : j = Fin.last k := Fin.ext (Nat.succ_injective hj)
  have h1 : Function.update (fun i => chordLetter (some (c i))) (Fin.last k) w =
      (Fin.snoc (fun i => chordLetter (some (c i.castSucc))) w : Fin (k + 1) → _) :=
    funext (Fin.lastCases (by simp) fun i => by simp [i.castSucc_lt_last.ne])
  rw [h1, readWord_substWord, List.ofFn_succ', List.concat_eq_append, List.take_left' (by simp)]
  rfl

namespace DiscKind

open Gluing

variable {flip : ι → ι} {N : Phase → Phase} {X Y : Type} {𝒟 : DiscKind (X × X) Y}
  {second : 𝒟.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X} {w : ChordWord Y} {m : ℤ}
  {κ : HalfMap → (UpperHalfPlane → Phase) → ℤ} {σ : ℤ} {ν : Type} [Finite ν] {k n : ℕ}
  {k' n' : ν → ℕ} {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ν → Fin k}
  {e : Fin k → ι} {e' : ∀ i, Fin (k' i) → ι} {T' : ℝ → Target}

/-- Symmetries of discs with two positive punctures are nearly affine near discs that have their
boundary over the knot far left. -/
theorem IsRealisedDouble.isNearlyAffine
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (h : IsFramedSetting 𝒯 L R V F)
    (hT : T ∈ 𝒯) {W : HalfMap} {T₁ : Target} {r : ℕ} {b : Fin r → ℝ} {c : ι} {f : Fin r → ι}
    {u : ℂ → Phase} (hW : ∀ z : ℍ, W z = u z) (hu : T₁ ∈ 𝒯 ∧ IsEndDisc T₁ L R V b c f u)
    (hc : 0 < V.action c) (hc' : ((F c).curve Real.pi).1 ≠ q) :
    IsNearlyAffine (𝒟.maps a w m) T T₁ W := by
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  exact isNearlyAffine_of_hasSides h.toIsSetting (L₀ := conormalCone K) (L₁ := fibreCone q)
    (disjoint_left.2 fun x ⟨_, s, hs, _⟩ h1 => S.ne s (hs.trans h1.1))
    (isLagrangianCone_fibreCone q).mem_of_mem_closure
    (fun r hr x hx => (isLagrangianCone_fibreCone q).scale_mem x hx r hr) hT hu.1 (fun v hv => by
      obtain ⟨b, b', u, -, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
      exact ⟨_, u, hu.1, hu.2.1, hu.2.2, hvu⟩)
    hW hu.2 hc ((h.isFramedDisc hu.2).eventually_mem_conormalCone hc')

/-- **The discs near a building are numbered**, among those with the word of the building.  The
second positive puncture is the last one of those that remain, and has the letter `none`. -/
theorem IsRealisedDouble.exists_isNumberedEnd
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (h : IsFramedSetting 𝒯 L R V F)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (hs : IsStar 𝒯 L R V N δ' D E p (x a.1) e e' T') (hδ : δ' ∈ Ioo 0 δ)
    (hf : V.action (flip (x a.2)) < 0 ∧ ((F (flip (x a.2))).curve 0).1 = q ∧
      ((F (flip (x a.2))).curve Real.pi).1 ≠ q)
    (hleft : ((F (x a.1)).curve Real.pi).1 ≠ q ∧ ∀ i, ((F (e (p i))).curve Real.pi).1 ≠ q)
    {l : StarIndex p k' → Option Y} (hl : ∀ j, starEnds p e e' j = (l j).elim (flip (x a.2)) y)
    (hl' : ∀ j, ∀ c ∈ l j, IsPure K V (y c)) {j₀ : StarIndex p k'}
    (hj₀ : ∀ j, l j = none ↔ j = j₀) (hlast : ∀ j, source p k' j < source p k' j₀ ∨
      source p k' j = source p k' j₀ ∧ starPoint p E j ≤ starPoint p E j₀)
    {S₀ S₁ : Subgroup ℝˣ} (hD : D.IsSlice N S₀) (hE : ∀ i, (E i).IsSlice N S₁)
    (hS : 𝒟.scalings = S₀ ⊓ S₁)
    (hS' : S₀ = Units.posSubgroup ℝ ∧ S₁ = ⊥ ∨ S₁ = Units.posSubgroup ℝ ∧ Nat.card ν = 1)
    (hT' : ∀ s b : ℝ, (S₀ = ⊥ → b = 0) → (S₁ = ⊥ → b + s = 0) →
      (T' s).IsSame (T.scale (Real.exp (-b))))
    {A : Fin (k + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.map D.point (fun i => F (e i)) (F (x a.1)) A)
    {A' : ∀ i, Fin (k' i + 1) → Fin 3 → ℤ} (hA' : ∀ i, S.HasClasses (E i).map (E i).point
      (fun j => F (e' i j)) (F (e (p i))) (A' i)) {v : Fin k → ChordWord (Option Y)}
    (hv : ∀ i, v (p i) = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1))
      fun j => l (.inr ⟨i, j⟩)) (hv' : ∀ i, v i.1 = chordLetter (l (.inl i)))
    (hw : w = readWord Y (substWord (fun j => ofAdd (A j 0, A j 1)) v) 1) (hm : m = 0)
    {u₀ : HalfMap} {u₁ : ν → HalfMap} (hu₀ : ∀ z : ℍ, u₀ z = D.map z)
    (hu₁ : ∀ i, ∀ z : ℍ, u₁ i z = (E i).map z)
    {Nb : ℝ → Set (𝒟.Moduli a w m)}
    (hNb : ∀ ε, Nb ε = buildingNhd {b | b ∈ S₀ ∧ (S₁ = ⊥ → (b : ℝ) < ε)}
      {b | b ∈ S₁ ∧ (S₀ = ⊥ → ε⁻¹ < (b : ℝ))} _ u₀ u₁
      (fun i => ((D.point (p i) : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε) (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsNeckDirection N D E p S₀ S₁ (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ Nb G u σ := by
  obtain ⟨k₀, j, hj, hprod⟩ := exists_order (k' := k') (E := E) hs.injective
    fun i => (hs.isSpread_lower i).2
  -- the second positive puncture is the last one
  obtain ⟨i₀, rfl⟩ := j.surjective j₀
  have hi₀ (i) : i ≤ i₀ := le_of_not_gt fun hi => by
    rcases hj _ _ hi with h1 | h1 <;> rcases hlast (j i) with h2 | h2
    exacts [h1.asymm h2, h1.ne' h2.1, h2.ne' h1.1, h1.2.not_ge h2.2]
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i₀).ne'
  obtain rfl : Fin.last k₀ = i₀ := (hi₀ _).antisymm (Fin.le_last _)
  have h0 (i : Fin k₀) : ∃ c, l (j i.castSucc) = some c := Option.ne_none_iff_exists'.1 fun h0 =>
    i.castSucc_lt_last.ne (j.injective ((hj₀ _).1 h0))
  choose c hc using h0
  have hlc : (fun i => l (j i)) = (Fin.snoc (fun i => some (c i)) none : Fin (k₀ + 1) → Option Y) :=
    funext (Fin.lastCases (by simp [(hj₀ _).2 rfl]) fun i => by simp [hc])
  have he (i) : (Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k₀ + 1) → ι) i =
      starEnds p e e' (j i) := by
    induction i using Fin.lastCases with
    | last => simp [hl, (hj₀ _).2 rfl]
    | cast i => simp [hl, hc]
  -- the word of the building
  obtain ⟨β, hβ⟩ : ∃ β : Fin (k₀ + 1 + 1) → Multiplicative (ℤ × ℤ),
      substWord (fun j => ofAdd (A j 0, A j 1)) v = alternatingWord β fun i => l (j i) := by
    obtain ⟨k₁, β, c₁, h1⟩ :=
      exists_eq_alternatingWord (substWord (fun j => ofAdd (A j 0, A j 1)) v)
    have h2 : List.ofFn c₁ = List.ofFn fun i => l (j i) := FreeMonoid.ofList.injective (by
      rw [← prod_ofFn_of, ← prod_ofFn_of, ← snd_alternatingWord β, ← h1, snd_substWord]
      refine (hprod (fun i => FreeMonoid.of (l i)) (fun i => Monoid.Coprod.snd (v i)) (fun i => ?_)
        fun i => ?_).symm
      · rw [hv, snd_alternatingWord]
      · rw [hv']
        exact Monoid.Coprod.snd_apply_inr _)
    cases List.ofFn_inj'.1 h2
    exact ⟨β, h1⟩
  rw [hβ, hlc, readWord_alternatingWord] at hw
  subst hw hm
  have h1 : 𝒟.maps a (alternatingWord (fun j => β j.castSucc) c) 0 ⊆ cylinderMaps T L R V (x a.1)
      (Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k₀ + 1) → ι) := fun v hv => by
    obtain ⟨b, b', u, -, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
    exact ⟨_, u, hu.1, hu.2.1, hvu⟩
  have h2 : ∀ v : ℕ → HalfMap, (∀ m, v m ∈ cylinderMaps T L R V (x a.1)
      (Fin.snoc (fun i => y (c i)) (flip (x a.2)) : Fin (k₀ + 1) → ι)) →
      TendstoNeck S₀ S₁ (fun i => D.point (p i)) D.map (fun i => (E i).map) v →
        ∀ᶠ n in atTop, v n ∈ 𝒟.maps a (alternatingWord (fun j => β j.castSucc) c) 0 := by
    intro f hf₀ hf'
    choose b u hb hu hfu using hf₀
    choose B hB using fun n => (h.isFramedDisc (hu n)).exists_hasClasses (hb n)
    filter_upwards [hs.eventually_arcWord_eq h hA hA' hT hT' j he hj hb hu hfu hf' hB] with n hn
    have h3 := hn (wordValue 0 (Option Y)) (commute_wordValue 0)
      (.inl fun i => wordValue_fibre _ _ _) (fun i => (chordLetter (l i), ofAdd 0))
      (fun i => (v i, ofAdd 0)) (fun i => ?_) fun i => ?_
    · rw [arcWord_wordValue, arcWord_wordValue, Prod.mk.injEq] at h3
      have h4 := h3.1
      rw [substWord_chordLetter _ fun i => l (j i), hβ] at h4
      cases alternatingWord_injective h4
      have h5 := hb n
      have h6 := hu n
      have h7 := hB n
      rw [← Fin.snoc_init_self (b n)] at h5 h6 h7
      exact h𝒟.mem_maps_iff.2 ⟨_, _, u n, B n, h6.isDoubleDisc h h5 (fun i =>
        ⟨h𝒟.action_pos.2 _, hl' _ _ (hc i)⟩) hf.1 hf.2, hfu n, h7, rfl, rfl⟩
    · rw [arcWord_wordValue 0 (A' i) fun j => chordLetter (l (.inr ⟨i, j⟩)), hv]
      simp [substWord_chordLetter]
    · rw [hv']
  exact hs.exists_isNumberedEnd_buildingNhd hG hδ hD hE hS hS' hT hT' j he hj h1 h2 hu₀ hu₁
    (h𝒟.isNearlyAffine h hT hu₀ hs.isEndDisc hs.action_pos.1 hleft.1)
    (fun i => h𝒟.isNearlyAffine h hT (hu₁ i) (hs.isEndDisc_lower i) (hs.action_pos.2 i)
      (hleft.2 i)) hNb hσ hκ

section

variable {back : HalfMap → HalfMap} {d : 𝒟.Disc} {r : ℕ} {D : MarkedDisc (𝒟.arity d + 1) r}

/-- The classes of the arcs of a marked disc with two positive punctures. -/
theorem IsMarkedDouble.exists_hasClasses
    (hD : IsMarkedDouble second back K q 𝒯 T L R V flip N x y d D)
    (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y)
    {β : Fin (𝒟.arity d + 1) → Multiplicative (ℤ × ℤ)} (hd : 𝒟.HasArcs d β m) :
    ∃ A : Fin (𝒟.arity d + 1 + 1) → Fin 3 → ℤ, S.HasClasses D.map D.point
      (fun i => F ((Fin.snoc (fun i => y (𝒟.chord d i)) (flip (x (𝒟.top d).2)) :
        Fin (𝒟.arity d + 1) → ι) i)) (F (x (𝒟.top d).1)) A ∧
          (β = fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) ∧ m = 0 := by
  obtain ⟨u, hu, hdisc, harcs⟩ := h𝒟.exists_isDoubleDisc d
  obtain ⟨A, hA, hA'⟩ := (harcs _ _).1 hd
  refine ⟨A, ?_, hA'⟩
  rw [hD.point]
  exact hA.congr fun z => hdisc.2.1.eq_of_eq hD.isDoubleDisc.2.1 fun z =>
    (hu z).symm.trans (hD.map z)

/-- A marked disc with two positive punctures is a slice. -/
theorem IsMarkedDouble.isSlice (hD : IsMarkedDouble second back K q 𝒯 T L R V flip N x y d D)
    (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y) (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) : D.IsSlice N 𝒟.scalings := by
  have hpos := posSubgroup_ne_bot
  have hdisc := hD.isDoubleDisc
  obtain rfl := hD.target
  rw [IsDoubleDisc, ← hD.point] at hdisc
  refine hD.isRegular.isSlice hG ⟨hT, hdisc.2.1⟩ (hD.card.imp_right ?_)
  refine fun h1 => ⟨h1.1, h1.2, ?_, fun hk => ?_⟩
  · exact (h𝒟.hasScalings.resolve_right fun h2 => hpos (h1.1.symm.trans h2.1)).2
  · have : IsEmpty (Fin (𝒟.arity d)) := ⟨fun i => by have := i.isLt; lia⟩
    rw [Fin.sum_univ_castSucc, Fintype.sum_empty, zero_add]
    exact hdisc.2.2.action_neg.trans (h𝒟.action_pos.1 _)

end

namespace Count

/-- **The discs near a building with one disc hanging are numbered**, when the upper disc has two
positive punctures and the chords of the hanging disc are pure. -/
theorem exists_isNumberedEnd_hangingNhd_double {P : 𝒟.Count} (h : IsFramedSetting 𝒯 L R V F)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {𝒟₀ : DiscKind Y Y} (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F 0 y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
      ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {C₀ : 𝒟₀.Count} (t : P.Hanging C₀ a w m)
    (hpure : ∀ i, IsPure K V (y (𝒟₀.chord (C₀.disc t.1.2.2) i))) {n n' : ℕ}
    {D : MarkedDisc (𝒟.arity (P.disc t.1.1) + 1) n}
    (hD : IsMarkedDouble second id K q 𝒯 T L R V flip N x y _ D)
    {E : MarkedDisc (𝒟₀.arity (C₀.disc t.1.2.2)) n'} (hE : 𝒟₀.IsMarked id 𝒯 T₀ L R V N y y _ E)
    (hσ : σ = 1 ∨ σ = -1) (hκ : IsNeckDirection N D (fun _ : Unit => E)
      (fun _ => t.1.2.1.castSucc) 𝒟.scalings 𝒟₀.scalings (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (hangingNhd t) G u σ := by
  obtain ⟨A, hA, hβ, hf⟩ := hD.exists_hasClasses h𝒟 (P.hasArcs t.1.1)
  obtain ⟨A', hA', hβ', hf'⟩ := hE.exists_hasClasses h𝒟₀ (C₀.hasArcs t.1.2.2)
  have htop := P.top_eq t.1.1
  have htop' := C₀.top_eq t.1.2.2
  have hd := hD.isDoubleDisc
  have hd' := hE.isEndDisc
  have hpt' : StrictMono E.point := hE.point.symm ▸ (h𝒟₀.exists_isEndDisc _).1
  rw [htop] at hA hd
  rw [htop'] at hA' hd'
  have hpt : StrictMono D.point := hD.point.symm ▸ hd.1
  have hde := hd.2.1
  rw [← hD.point] at hde
  have hinv := (h𝒟₀.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₀.symm.trans h1.1)).2
  obtain ⟨r, hr, hTT₀⟩ : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r →
      T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z :=
    hlow.elim (fun h1 => ⟨1, one_pos, fun z hz _ => ⟨h1.2.1 hz, h1.2.2 hz⟩⟩) And.right
  set e : Fin (𝒟.arity (P.disc t.1.1) + 1) → ι :=
    Fin.snoc (fun i => y (𝒟.chord (P.disc t.1.1) i)) (flip (x a.2))
  have hep : e t.1.2.1.castSucc = y (𝒟.chord (P.disc t.1.1) t.1.2.1) := Fin.snoc_castSucc _ _ _
  rw [← hep] at hA' hd'
  obtain ⟨δ', hδ', hs⟩ := hG.exists_isStar (p := fun _ : Unit => t.1.2.1.castSucc) (T := fun _ => T)
    (E := fun _ => E) (e' := fun _ i => y (𝒟₀.chord (C₀.disc t.1.2.2) i))
    (Function.injective_of_subsingleton _) (fun _ => hT) hD.isRegular hpt
    ⟨hD.target.symm ▸ hT, hD.target.symm ▸ hde⟩ (fun _ => hE.isRegular) (fun _ => hpt')
    (fun _ => ⟨hE.target.symm ▸ hT₀, hE.target.symm ▸ hd'⟩)
    ⟨h𝒟.action_pos.1 _, fun _ => hep ▸ h𝒟.action_pos.2 _⟩
    ⟨0, le_rfl, .inl rfl, fun _ _ _ _ => hD.target ▸ ⟨rfl, rfl⟩⟩
    fun _ => ⟨r⁻¹, (inv_pos.2 hr).le, .inr fun _ => h𝒟.action_pos.2 _,
      hE.target.symm ▸ isBelow_const hinv hr hTT₀⟩
  have hlast : Fin.last _ ∉ range fun _ : Unit => t.1.2.1.castSucc := fun ⟨_, h1⟩ =>
    (Fin.castSucc_lt_last _).ne h1
  refine h𝒟.exists_isNumberedEnd h hG hT hs hδ' ⟨by simpa using hd.2.2.action_neg, hd.fst_curve h⟩
    ⟨(hd.fst_curve_top h).2, fun _ => hep ▸ (h.fst_curve_ne (hd.isPure h.toIsSetting _)).2⟩
    (l := Sum.elim (fun j => (Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.1) i)) none :
      Fin (𝒟.arity (P.disc t.1.1) + 1) → Option Y) j) fun j =>
        some (𝒟₀.chord (C₀.disc t.1.2.2) j.2)) ?_ ?_ (j₀ := .inl ⟨_, hlast⟩) ?_ ?_
    (hD.isSlice h𝒟 hG hT) (fun _ => hE.isSlice h𝒟₀ hG hT₀) ?_ (.inr ⟨hS₀, by simp⟩) ?_ hA
    (fun _ => hA') (v := Fin.snoc (Function.update
      (fun i => chordLetter (some (𝒟.chord (P.disc t.1.1) i))) t.1.2.1
        (alternatingWord (C₀.arc t.1.2.2) fun i => some (𝒟₀.chord (C₀.disc t.1.2.2) i)))
          (chordLetter none)) ?_ ?_ ?_ ?_
    (u₀ := 𝒟.map (P.disc t.1.1)) (u₁ := fun _ => 𝒟₀.map (C₀.disc t.1.2.2)) hD.map
    (fun _ => hE.map) ?_ hσ hκ
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · induction j using Fin.lastCases <;> simp [starEnds, e]
    · rfl
  · rintro (⟨j, hj⟩ | ⟨i, j⟩) c hc
    · induction j using Fin.lastCases with
      | last => simp at hc
      | cast j =>
        obtain rfl : 𝒟.chord (P.disc t.1.1) j = c := by simpa using hc
        exact hd.isPure h.toIsSetting j
    · obtain rfl : 𝒟₀.chord (C₀.disc t.1.2.2) j = c := by simpa using hc
      exact hpure j
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [j.castSucc_lt_last.ne]
    · simp
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · exact (Fin.le_last j).lt_or_eq.imp_right fun h1 => ⟨h1, le_rfl⟩
    · exact .inl (Fin.castSucc_lt_last _)
  · rw [hS₀]
    exact (hlow.elim (fun h1 => by rw [h1.1, inf_idem]) fun h1 => by rw [h1.1, bot_inf_eq])
  · intro s b hb _
    obtain h1 | h1 := h𝒟.hasScalings
    · exact (h1.2 _ (Real.exp_pos _)).symm
    · rw [hb h1.1, neg_zero, Real.exp_zero, Target.scale_one]
      exact .refl T
  · intro i
    rw [Fin.snoc_castSucc, Function.update_self, hβ']
    rfl
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast i =>
      have hi : i ≠ t.1.2.1 := fun h1 => hi ⟨(), congrArg Fin.castSucc h1.symm⟩
      simp [Function.update_of_ne hi]
  · refine t.2.1.symm.trans ?_
    rw [substWord_snoc, readWord_mul, readWord_mul, readWord_chordLetter, Option.elim_none,
      readWord_substWord_mul (v := Function.update (fun i => chordLetter
        (𝒟.chord (P.disc t.1.1) i)) t.1.2.1 (C₀.toDiscCount.word t.1.2.2)) _ fun j z => ?_, ← hβ]
    · exact (mul_one _).symm
    · obtain rfl | hj := eq_or_ne j t.1.2.1
      · rw [Function.update_self, Function.update_self]
        exact readWord_alternatingWord_some _ _ _
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, readWord_chordLetter]
        rfl
  · rw [← t.2.2, hf, hf']
    simp
  · intro ε
    have h1 : {b : ℝˣ | b ∈ 𝒟.scalings ∧ (𝒟₀.scalings = ⊥ → (b : ℝ) < ε)} = 𝒟.scalings :=
      ext fun b => and_iff_left fun h1 => (posSubgroup_ne_bot (hS₀.symm.trans h1)).elim
    rw [h1, hD.point]
    simp only [Fin.snoc_castSucc]
    rfl

/-- **The discs near a building with discs at all punctures are numbered**, when the upper disc has
two positive punctures and the chords of the other discs are pure. -/
theorem exists_isNumberedEnd_coveredNhd_double {𝒟' : DiscKind X Y} {C : 𝒟'.Count}
    (h : IsFramedSetting 𝒯 L R V F) (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (h𝒟' : 𝒟'.IsRealised id T L R V F 0 x y) (hS : 𝒟.scalings = ⊥) (hS' : 𝒟'.scalings = ⊥)
    {T₁ : Target} (hT₁ : T₁ ∈ 𝒯) {back : HalfMap → HalfMap} {𝒟₁ : DiscKind (X × X) X}
    {second₁ : 𝒟₁.Disc → ℝ} (h𝒟₁ : 𝒟₁.IsRealisedDouble second₁ back T₁ L R V F flip x x)
    (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {P : 𝒟₁.Count} (t : P.Covered C a w m)
    (hpure : ∀ i j, IsPure K V (y (𝒟'.chord (C.disc (t.1.2 i)) j))) {n : ℕ}
    {D : MarkedDisc (𝒟₁.arity (P.disc t.1.1) + 1) n}
    (hD : IsMarkedDouble second₁ back K q 𝒯 T₁ L R V flip N x x _ D)
    {n' : Fin (𝒟₁.arity (P.disc t.1.1)) → ℕ}
    {E : ∀ i, MarkedDisc (𝒟'.arity (C.disc (t.1.2 i))) (n' i)}
    (hE : ∀ i, 𝒟'.IsMarked id 𝒯 T L R V N x y _ (E i)) (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsNeckDirection N D E Fin.castSucc 𝒟₁.scalings 𝒟'.scalings (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (coveredNhd back t) G u σ := by
  obtain ⟨A, hA, hβ, hf⟩ := hD.exists_hasClasses h𝒟₁ (P.hasArcs t.1.1)
  choose A' hA' hβ' hf' using fun i => (hE i).exists_hasClasses h𝒟' (C.hasArcs (t.1.2 i))
  have hpt' (i) : StrictMono (E i).point := (hE i).point.symm ▸ (h𝒟'.exists_isEndDisc _).1
  have hd := hD.isDoubleDisc
  have hd' := fun i => (hE i).isEndDisc
  rw [P.top_eq] at hA hd
  simp only [C.top_eq] at hA' hd'
  have hpt : StrictMono D.point := hD.point.symm ▸ hd.1
  have hde := hd.2.1
  rw [← hD.point] at hde
  have hinv := (h𝒟₁.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₁.symm.trans h1.1)).2
  obtain ⟨r, hr⟩ := htop
  set e : Fin (𝒟₁.arity (P.disc t.1.1) + 1) → ι :=
    Fin.snoc (fun i => x (𝒟₁.chord (P.disc t.1.1) i)) (flip (x a.2))
  have hep (i : Fin (𝒟₁.arity (P.disc t.1.1))) :
    e i.castSucc = x (𝒟₁.chord (P.disc t.1.1) i) := Fin.snoc_castSucc _ _ _
  simp only [← hep] at hA' hd'
  have hlast : Fin.last (𝒟₁.arity (P.disc t.1.1)) ∉ range Fin.castSucc := fun ⟨_, h1⟩ =>
    (Fin.castSucc_lt_last _).ne h1
  have hlast' (j : Fin (𝒟₁.arity (P.disc t.1.1) + 1)) (hj : j ∉ range Fin.castSucc) :
      j = Fin.last _ := by
    by_contra h1
    exact hj (Fin.exists_castSucc_eq.2 h1)
  obtain ⟨δ', hδ', hs⟩ := hG.exists_isStar (p := Fin.castSucc) (T := fun s => T.scale (Real.exp s))
    (E := E) (e' := fun i j => y (𝒟'.chord (C.disc (t.1.2 i)) j)) (Fin.castSucc_injective _)
    (fun s => hG.isFamily.scale_mem T hT _ (Real.exp_pos s)) hD.isRegular hpt
    ⟨hD.target.symm ▸ hT₁, hD.target.symm ▸ hde⟩ (fun i => (hE i).isRegular) hpt'
    (fun i => ⟨(hE i).target.symm ▸ hT, (hE i).target.symm ▸ hd' i⟩)
    ⟨h𝒟₁.action_pos.1 _, fun i => hep i ▸ h𝒟₁.action_pos.2 _⟩
    ⟨max r 0, le_max_right _ _, .inr fun j hj => hlast' j hj ▸ by simpa [e] using
      hd.2.2.action_neg, hD.target.symm ▸
        isAbove_scale hinv fun z hz hz' => hr z hz ((le_max_left _ _).trans hz')⟩
    fun i => ⟨0, le_rfl, .inl rfl, fun s z _ _ => by
      rw [(hE i).target, Target.scale_scale, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Target.scale_one]
      exact ⟨rfl, rfl⟩⟩
  refine h𝒟.exists_isNumberedEnd h hG hT hs hδ' ⟨by simpa using hd.2.2.action_neg, hd.fst_curve h⟩
    ⟨(hd.fst_curve_top h).2, fun i => hep i ▸ (h.fst_curve_ne (hd.isPure h.toIsSetting _)).2⟩
    (l := Sum.elim (fun _ => none) fun j => some (𝒟'.chord (C.disc (t.1.2 j.1)) j.2)) ?_ ?_
    (j₀ := .inl ⟨_, hlast⟩) ?_ ?_ (hD.isSlice h𝒟₁ hG hT₁) (fun i => (hE i).isSlice h𝒟' hG hT) ?_
    (.inl ⟨hS₁, hS'⟩) ?_ hA hA' (v := Fin.snoc (fun i => alternatingWord (C.arc (t.1.2 i))
      fun j => some (𝒟'.chord (C.disc (t.1.2 i)) j)) (chordLetter none)) ?_ ?_ ?_ ?_
    (u₀ := back (𝒟₁.map (P.disc t.1.1))) (u₁ := fun i => 𝒟'.map (C.disc (t.1.2 i))) hD.map
    (fun i => (hE i).map) ?_ hσ hκ
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · obtain rfl := hlast' j hj
      simp [starEnds, e]
    · rfl
  · rintro (⟨j, hj⟩ | ⟨i, j⟩) c hc
    · simp at hc
    · obtain rfl : 𝒟'.chord (C.disc (t.1.2 i)) j = c := by simpa using hc
      exact hpure i j
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · simp [hlast' j hj]
    · simp
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · exact .inr ⟨hlast' j hj, le_rfl⟩
    · exact .inl (Fin.castSucc_lt_last _)
  · rw [hS, hS', inf_bot_eq]
  · intro s b _ hb
    rw [eq_neg_of_add_eq_zero_right (hb hS')]
    exact .refl _
  · intro i
    rw [Fin.snoc_castSucc, hβ']
    rfl
  · rintro ⟨i, hi⟩
    obtain rfl := hlast' i hi
    exact Fin.snoc_last _ _
  · refine t.2.1.symm.trans ?_
    rw [substWord_snoc, readWord_mul, readWord_mul, readWord_chordLetter, Option.elim_none, ← hβ]
    exact ((readWord_substWord_mul _ (fun i => readWord_alternatingWord_some _ _) _).trans
      (mul_one _)).symm
  · rw [← t.2.2, hf]
    simp [hf']
  · intro ε
    have h1 : {b : ℝˣ | b ∈ 𝒟'.scalings ∧ (𝒟₁.scalings = ⊥ → ε⁻¹ < (b : ℝ))} = 𝒟'.scalings :=
      ext fun b => and_iff_left fun h1 => (posSubgroup_ne_bot (hS₁.symm.trans h1)).elim
    have h2 : {b : ℝˣ | b ∈ 𝒟₁.scalings ∧ (𝒟'.scalings = ⊥ → (b : ℝ) < ε)} =
        {b | b ∈ 𝒟₁.scalings ∧ (b : ℝ) < ε} := by
      simp [hS']
    rw [h1, h2, hD.point]
    simp only [Fin.snoc_castSucc]
    rfl

/-- **The discs near a building with a disc on top at infinity are numbered**, when the chords of
this disc are pure but for the last one. -/
theorem exists_isNumberedEnd_leftNhd {𝒟 : DiscKind (Y × Y) Y} {second : 𝒟.Disc → ℝ} {a : Y × Y}
    {𝒟₀ : DiscKind Y Y} {C : 𝒟₀.Count} {P : 𝒟.Count} (h : IsFramedSetting 𝒯 L R V F)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip y y)
    (hS : 𝒟.scalings = Units.posSubgroup ℝ) (h𝒟₀ : 𝒟₀.IsRealised id T L R V F 0 y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ) (t : LeftJoined C P a w m)
    (hpure : ∀ i ≠ t.1.letter, IsPure K V (y (𝒟₀.chord (C.disc t.1.top) i))) {n n' : ℕ}
    {D : MarkedDisc (𝒟₀.arity (C.disc t.1.top)) n} (hD : 𝒟₀.IsMarked id 𝒯 T L R V N y y _ D)
    {E : MarkedDisc (𝒟.arity (P.disc t.1.centre) + 1) n'}
    (hE : IsMarkedDouble second id K q 𝒯 T L R V flip N y y _ E) (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsNeckDirection N D (fun _ : Unit => E) (fun _ => t.1.letter) 𝒟₀.scalings 𝒟.scalings
      (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (leftNhd t) G u σ := by
  obtain ⟨A, hA, hβ, hf⟩ := hD.exists_hasClasses h𝒟₀ (C.hasArcs t.1.top)
  obtain ⟨A', hA', hβ', hf'⟩ := hE.exists_hasClasses h𝒟 (P.hasArcs t.1.centre)
  have hpt : StrictMono D.point := hD.point.symm ▸ (h𝒟₀.exists_isEndDisc _).1
  have hd := hD.isEndDisc
  have hd' := hE.isDoubleDisc
  rw [C.top_eq] at hA hd
  rw [P.top_eq] at hA' hd'
  have hpt' : StrictMono E.point := hE.point.symm ▸ hd'.1
  have hde := hd'.2.1
  rw [← hE.point] at hde
  have hinv := (h𝒟.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS.symm.trans h1.1)).2
  set e' : Fin (𝒟.arity (P.disc t.1.centre) + 1) → ι :=
    Fin.snoc (fun i => y (𝒟.chord (P.disc t.1.centre) i)) (flip (y a.2))
  have hlast (i) : i ≤ t.1.letter := by
    have := t.1.letter_add_one
    exact Fin.le_def.2 (by have := i.isLt; lia)
  obtain ⟨δ', hδ', hs⟩ := hG.exists_isStar (p := fun _ : Unit => t.1.letter) (T := fun _ => T)
    (E := fun _ => E) (e' := fun _ => e') (Function.injective_of_subsingleton _) (fun _ => hT)
    hD.isRegular hpt ⟨hD.target.symm ▸ hT, hD.target.symm ▸ hd⟩ (fun _ => hE.isRegular)
    (fun _ => hpt') (fun _ => ⟨hE.target.symm ▸ hT, hE.target.symm ▸ hde⟩)
    ⟨h𝒟₀.action_pos.1 _, fun _ => h𝒟₀.action_pos.2 _⟩
    ⟨0, le_rfl, .inl rfl, fun _ _ _ _ => hD.target ▸ ⟨rfl, rfl⟩⟩
    fun _ => ⟨0, le_rfl, .inl rfl, fun s z hz _ => hE.target.symm ▸
      ⟨(hinv _ (Real.exp_pos _)).1 hz, (hinv _ (Real.exp_pos _)).2 hz⟩⟩
  -- the chords have their left edges over the knot
  have hleft (i) : ((F (y (𝒟₀.chord (C.disc t.1.top) i))).curve Real.pi).1 ≠ q := by
    obtain rfl | hi := eq_or_ne i t.1.letter
    exacts [(hd'.fst_curve_top h).2, (h.fst_curve_ne (hpure i hi)).2]
  refine h𝒟.exists_isNumberedEnd h hG hT hs hδ' ⟨by simpa using hd'.2.2.action_neg, hd'.fst_curve h⟩
    ⟨(h.isFramedDisc hd).fst_curve_top_ne hleft t.1.letter, fun _ => hleft _⟩
    (l := Sum.elim (fun j => some (𝒟₀.chord (C.disc t.1.top) j)) fun j =>
      (Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.centre) i)) none :
        Fin (𝒟.arity (P.disc t.1.centre) + 1) → Option Y) j.2) ?_ ?_ (j₀ := .inr ⟨(), Fin.last _⟩)
    ?_ ?_ (hD.isSlice h𝒟₀ hG hT) (fun _ => hE.isSlice h𝒟 hG hT) ?_ (.inr ⟨hS, by simp⟩) ?_ hA
    (fun _ => hA') (v := Function.update
      (fun i => chordLetter (some (𝒟₀.chord (C.disc t.1.top) i))) t.1.letter
        (alternatingWord (fun j => ofAdd (A' j 0, A' j 1))
          (Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.centre) i)) none :
            Fin (𝒟.arity (P.disc t.1.centre) + 1) → Option Y))) ?_ ?_ ?_ ?_
    (u₀ := 𝒟₀.map (C.disc t.1.top)) (u₁ := fun _ => 𝒟.map (P.disc t.1.centre)) hD.map
    (fun _ => hE.map) ?_ hσ hκ
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · rfl
    · induction j using Fin.lastCases <;> simp [starEnds, e']
  · rintro (⟨j, hj⟩ | ⟨i, j⟩) c hc
    · obtain rfl : 𝒟₀.chord (C.disc t.1.top) j = c := by simpa using hc
      exact hpure j fun h1 => hj ⟨(), h1.symm⟩
    · induction j using Fin.lastCases with
      | last => simp at hc
      | cast j =>
        obtain rfl : 𝒟.chord (P.disc t.1.centre) j = c := by simpa using hc
        exact hd'.isPure h.toIsSetting j
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · simp
    · induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [j.castSucc_lt_last.ne]
  · rintro (⟨j, hj⟩ | ⟨i, j⟩)
    · exact .inl ((hlast j).lt_of_ne fun h1 => hj ⟨(), h1.symm⟩)
    · exact .inr ⟨rfl, hpt'.monotone (Fin.le_last j)⟩
  · rw [hS, hS₀, inf_idem]
  · exact fun s b _ _ => (hinv _ (Real.exp_pos _)).symm
  · exact fun _ => Function.update_self _ _ _
  · exact fun i => Function.update_of_ne (fun h1 => i.2 ⟨(), h1.symm⟩) _ _
  · refine t.2.1.symm.trans ?_
    rw [← hβ, readWord_substWord_update t.1.letter_add_one, readWord_alternatingWord, ← hβ']
    rfl
  · refine t.2.2.symm.trans ?_
    rw [LeftJoin.fibre, hf, hf']
    simp
  · intro ε
    have h1 : {b : ℝˣ | b ∈ 𝒟.scalings ∧ (𝒟₀.scalings = ⊥ → ε⁻¹ < (b : ℝ))} = 𝒟.scalings :=
      ext fun b => and_iff_left fun h1 => (posSubgroup_ne_bot (hS₀.symm.trans h1)).elim
    have h2 : {b : ℝˣ | b ∈ 𝒟₀.scalings ∧ (𝒟.scalings = ⊥ → (b : ℝ) < ε)} = 𝒟₀.scalings :=
      ext fun b => and_iff_left fun h1 => (posSubgroup_ne_bot (hS.symm.trans h1)).elim
    rw [h1, h2, hD.point]
    rfl

end Count

end DiscKind

end KnotContact

end
