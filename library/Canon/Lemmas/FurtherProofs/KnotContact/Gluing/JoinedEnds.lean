/-
Numbered ends for buildings with a disc that is turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NumberedBranches
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscTurn

/-!
# Numbered ends for buildings between two positive punctures

A disc with two positive punctures breaks into a disc with two positive punctures and discs on top
of it.  When a disc is on top at the second positive puncture, it is seen turned about.

## Main results

* `KnotContact.DiscKind.Count.exists_isNumberedEnd_rightNhd`: a disc on top at the second positive
  puncture.
* `KnotContact.DiscKind.Count.exists_isNumberedEnd_joinedNhd`: discs on top at both.
-/

open Set Filter Topology UpperHalfPlane
open scoped OnePoint
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}

/-- The boundary changes at the last puncture of a disc if it does so at infinity, and the other
chords are pure. -/
theorem Compactness.IsEndDisc.fst_curve_last {k : ℕ} {b : Fin k → ℝ} {b' : ℝ} {c f : ι}
    {e : Fin k → ι} {w : ℂ → Phase} (h : IsFramedSetting 𝒯 L R V F)
    (hb : StrictMono (Fin.snoc b b' : Fin (k + 1) → ℝ))
    (hw : IsEndDisc T L R V (Fin.snoc b b' : Fin (k + 1) → ℝ) c (Fin.snoc e f : Fin (k + 1) → ι) w)
    (he : ∀ i, IsPure K V (e i)) (hc : ((F c).curve 0).1 = q ∧ ((F c).curve Real.pi).1 ≠ q) :
    ((F f).curve 0).1 = q ∧ ((F f).curve Real.pi).1 ≠ q := by
  have h1 := h.isFramedDisc hw
  have h2 := h1.tendsto_left_right (Fin.last k)
  simp only [Fin.snoc_last] at h2
  have hx (i : Fin (k + 1)) : (Fin.snoc b b' : Fin (k + 1) → ℝ) i ≤ b' := by
    simpa using hb.monotone (Fin.le_last i)
  constructor
  · obtain ⟨r, hr, hr0⟩ : ∃ r > b', (w r).1 = q := by
      by_contra! hcon
      refine S.fst_ne_of_tendsto ?_ h1.tendsto_atBot_atTop.2 hc.1
      filter_upwards [eventually_gt_atTop b'] with t ht
      exact (h1.boundary t fun i => ((hx i).trans_lt ht).ne').resolve_right fun h3 => hcon t ht h3.1
    exact h1.fst_eq_of_tendsto isPreconnected_Ioi (fun t ht i => ((hx i).trans_lt ht).ne') hr hr0
      self_mem_nhdsWithin h2.2
  · refine S.fst_ne_of_tendsto ?_ h2.1
    filter_upwards [self_mem_nhdsWithin, nhdsLT_le_nhdsNE b' (nhdsNE_le_cofinite _
      (finite_range (Fin.snoc b b' : Fin (k + 1) → ℝ)).compl_mem_cofinite)] with t (ht : t < b') ht'
    refine (h1.boundary t fun i hi => ht' ⟨i, hi.symm⟩).resolve_right fun h3 => ?_
    by_cases h4 : {i | (Fin.snoc b b' : Fin (k + 1) → ℝ) i < t}.Nonempty
    · obtain ⟨i, hi, hmax⟩ := exists_max_image _ (Fin.snoc b b' : Fin (k + 1) → ℝ) (toFinite _) h4
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h5 : i = Fin.last k =>
        ht.asymm (by simpa [h5] using hi)
      have h5 := (h1.tendsto_left_right j.castSucc).2
      rw [Fin.snoc_castSucc (α := fun _ => ι)] at h5
      exact (h.fst_curve_ne (he j)).1 (h1.fst_eq_of_tendsto isPreconnected_Ioc
        (fun s hs l hl => (hmax l ((hl.symm.trans_le hs.2).lt_of_ne fun h6 => ht' ⟨l, h6⟩)).not_gt
          (hl ▸ hs.1)) (right_mem_Ioc.2 hi) h3.1 (Ioc_mem_nhdsGT hi) h5)
    · exact hc.2 (h1.fst_eq_of_tendsto isPreconnected_Iic (fun s hs l hl => h4 ⟨l,
        (hl.symm.trans_le hs).lt_of_ne fun h6 => ht' ⟨l, h6⟩⟩) (mem_Iic.2 le_rfl) h3.1
          (Iic_mem_atBot t) h1.tendsto_atBot_atTop.1)

namespace DiscKind

variable {flip : ι → ι} {N : Phase → Phase} {X Y : Type} {x : X → ι} {y : Y → ι} {m : ℤ} {ν : Type}

section

/-- The classes of the arcs of the disc `w`, which is the disc `u` turned about. -/
private theorem hasClasses_turned (h : IsFramedSetting 𝒯 L R V F) (hf : IsFlip V F flip)
    (hT : T ∈ 𝒯) {r k : ℕ} (hk : k + 1 = r) {b : Fin r → ℝ} {e : Fin r → ι} {c : ι}
    {u w : ℂ → Phase} (hb : StrictMono b) (hu : IsEndDisc T L R V b c e u)
    (hc : 0 < V.action c) (he : 0 < V.action (e (Fin.cast hk 0))) {c' : ι} {e' : Fin (k + 1) → ι}
    (hw : IsEndDisc T L R V (Fin.snoc (fun i : Fin k => (b (Fin.cast hk 0) -
      b (Fin.cast hk i.succ))⁻¹) 0 : Fin (k + 1) → ℝ) c' e' w)
    (hwu : ∀ z : ℍ, w z = u (b (Fin.cast hk 0) - (z : ℂ)⁻¹)) {A : Fin (r + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses u b (fun i => F (e i)) (F c) A) :
    S.HasClasses w (Fin.snoc (fun i : Fin k => (b (Fin.cast hk 0) -
      b (Fin.cast hk i.succ))⁻¹) 0 : Fin (k + 1) → ℝ)
      (fun i => F ((Fin.snoc (fun i : Fin k => e (Fin.cast hk i.succ)) (flip c) :
        Fin (k + 1) → ι) i)) (F (flip (e (Fin.cast hk 0))))
      (Fin.snoc (fun j : Fin (k + 1) => A (Fin.cast (congrArg (· + 1) hk) j.succ))
        (A 0)) := by
  subst hk
  have h1 := hA.turn fun i => (hb i.succ_pos).ne'
  have h2 := (hu.turn h.toIsSetting hf.map_flip hf.action_flip hT 0).comp_equiv
    (finRotate (k + 1))
  have h3 : (fun i => (b 0 - b (finRotate (k + 1) i))⁻¹) =
      (Fin.snoc (fun i : Fin k => (b 0 - b i.succ)⁻¹) 0 : Fin (k + 1) → ℝ) :=
    funext (Fin.lastCases (by simp) fun i => by simp)
  have h4 : (fun i => F ((Fin.snoc (fun i : Fin k => e i.succ) (flip c) : Fin (k + 1) → ι) i)) =
      Fin.snoc (fun i => F (e i.succ)) (F c).reverse :=
    funext (Fin.lastCases (by simp [hf.framing_flip c hc]) fun i => by simp)
  simp only [Fin.cast_refl, id] at *
  rw [hf.framing_flip _ he, h4]
  refine h1.congr fun z hz hz' => ?_
  rw [← h3] at hw hz'
  exact (hw.eq_of_eq h2 hwu hz hz').symm

variable {𝒟 : DiscKind X Y} {d : 𝒟.Disc} {k n : ℕ} {hk : k + 1 = 𝒟.arity d}
  {D : MarkedDisc (k + 1) n}

/-- The classes of the arcs of a disc turned about. -/
theorem IsMarkedTurned.exists_hasClasses
    (hD : 𝒟.IsMarkedTurned 𝒯 T L R V flip N x y d hk D) (h : IsFramedSetting 𝒯 L R V F)
    (hT : T ∈ 𝒯) (hf : IsFlip V F flip) (h𝒟 : 𝒟.IsRealised id T L R V F 0 x y)
    {β : Fin (𝒟.arity d + 1) → Multiplicative (ℤ × ℤ)} (hd : 𝒟.HasArcs d β m) :
    ∃ A : Fin (k + 1 + 1) → Fin 3 → ℤ, S.HasClasses D.map D.point
      (fun i => F ((Fin.snoc (fun i => y (𝒟.chord d (Fin.cast hk i.succ))) (flip (x (𝒟.top d))) :
        Fin (k + 1) → ι) i)) (F (flip (y (𝒟.chord d (Fin.cast hk 0))))) A ∧
          (∀ j : Fin (k + 1), β (Fin.cast (congrArg (· + 1) hk) j.succ) =
            ofAdd (A j.castSucc 0, A j.castSucc 1)) ∧ m = 0 := by
  obtain ⟨hb, u, hu, hdisc, harcs⟩ := h𝒟.exists_isEndDisc d
  obtain ⟨A, hA, rfl, rfl⟩ := (harcs _ _).1 hd
  have h1 := hD.isEndDisc
  rw [hD.point] at h1 ⊢
  refine ⟨_, hasClasses_turned h hf hT hk hb hdisc (h𝒟.action_pos.1 _) (h𝒟.action_pos.2 _) h1
    (fun z => ?_) hA, fun j => by simp, rfl⟩
  have h2 : 0 < (𝒟.puncture d (Fin.cast hk 0) - (z : ℂ)⁻¹ : ℂ).im := by
    simpa using div_neg_of_neg_of_pos (neg_lt_zero.2 z.im_pos) z.normSq_pos
  rw [hD.map z z.im_pos]
  exact ((𝒟.map d).toComplex_coe ⟨_, h2⟩).trans (hu _)

/-- The punctures of a disc turned about are in order. -/
theorem IsMarkedTurned.strictMono (hD : 𝒟.IsMarkedTurned 𝒯 T L R V flip N x y d hk D)
    (hb : StrictMono (𝒟.puncture d)) : StrictMono D.point :=
  hD.point ▸ strictMono_turnedPoint (hb.comp (Fin.castOrderIso hk).strictMono)

/-- A marked disc turned about is a slice. -/
theorem IsMarkedTurned.isSlice (hD : 𝒟.IsMarkedTurned 𝒯 T L R V flip N x y d hk D)
    (h𝒟 : 𝒟.IsRealised id T L R V F 0 x y) (hf : IsFlip V F flip) (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) : D.IsSlice N 𝒟.scalings := by
  have hpos := posSubgroup_ne_bot
  obtain rfl := hD.target
  refine hD.isRegular.isSlice hG ⟨hT, hD.isEndDisc⟩ (hD.card.imp_right ?_)
  refine fun h1 => ⟨h1.1, h1.2, ?_, fun hk' => ?_⟩
  · exact (h𝒟.hasScalings.resolve_right fun h2 => hpos (h1.1.symm.trans h2.1)).2
  · obtain rfl : k = 0 := by lia
    have h2 := hD.action_lt (h1.1.symm ▸ hpos) hk.symm
    have h3 : ∑ i, V.action (y (𝒟.chord d i)) = V.action (y (𝒟.chord d (Fin.cast hk 0))) := by
      rw [← (finCongr hk).sum_comp]
      simp
    rw [Fin.sum_univ_castSucc, Fin.snoc_last, hf.action_flip, hf.action_flip, ← h3]
    simpa using h2

end

/-- The word of a disc after its first letter. -/
theorem drop_ofFn_eq {r k : ℕ} (hk : k + 1 = r)
    (β : Fin (r + 1) → Multiplicative (ℤ × ℤ)) (c : Fin r → Y) {j : Fin r} (hj : (j : ℕ) = 0) :
    Monoid.Coprod.inl (β j.succ) * ((List.ofFn fun i =>
      chordLetter (c i) * Monoid.Coprod.inl (β i.succ)).drop (j + 1)).prod =
        alternatingWord (fun i => β (Fin.cast (congrArg (· + 1) hk) i.succ))
          fun i => c (Fin.cast hk i.succ) := by
  subst hk
  obtain rfl : j = 0 := Fin.ext hj
  simp [alternatingWord, List.ofFn_succ, chordLetter]

namespace Count

/-- A building with a disc on top at the second positive puncture, as a branch. -/
theorem isBranch_right {𝒟 : DiscKind (Y × Y) Y} {second : 𝒟.Disc → ℝ} {a : Y × Y}
    {𝒟₀ : DiscKind Y Y} {C : 𝒟₀.Count} {P : 𝒟.Count} {κ₀ : ℤ →+ ℤ} (hT : T ∈ 𝒯)
    (hf : IsFlip V F flip) (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip y y)
    (hS : 𝒟.scalings = Units.posSubgroup ℝ) (h𝒟₀ : 𝒟₀.IsRealised id T L R V F κ₀ y y)
    (t : RightJoin C P a) {n n' k : ℕ} {D : MarkedDisc (𝒟.arity (P.disc t.centre) + 1) n}
    (hD : IsMarkedDouble second id K q 𝒯 T L R V flip N y y _ D)
    {hk : k + 1 = 𝒟₀.arity (C.disc t.top)} {E : MarkedDisc (k + 1) n'}
    (hE : 𝒟₀.IsMarkedTurned 𝒯 T L R V flip N y y _ hk E) [IsEmpty ν] {k' l' : ν → ℕ}
    {E' : ∀ i, MarkedDisc (k' i) (l' i)} {p : ν → Fin (k + 1)} :
    IsBranch 𝒯 L R V N D E E' (Fin.last _) p (y a.1)
      (Fin.snoc (fun i => y (𝒟.chord (P.disc t.centre) i))
        (flip (y (𝒟₀.chord (C.disc t.top) t.letter))) : Fin (𝒟.arity (P.disc t.centre) + 1) → ι)
      (Fin.snoc (fun i => y (𝒟₀.chord (C.disc t.top) (Fin.cast hk i.succ))) (flip (y a.2)) :
        Fin (k + 1) → ι) (fun i => isEmptyElim i) (-1) T := by
  have hl : t.letter = Fin.cast hk 0 := Fin.ext t.letter_eq
  have hd := hD.isDoubleDisc
  have hd' := hE.isEndDisc
  have hinv := (h𝒟.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS.symm.trans h1.1)).2
  rw [P.top_eq] at hd
  rw [C.top_eq, ← hl] at hd'
  exact
    { injective := Function.injective_of_subsingleton _
      last := ⟨Fin.le_last, fun i => isEmptyElim i⟩
      mem := ⟨hT, hD.target.symm ▸ hT, hE.target.symm ▸ hT, fun i => isEmptyElim i⟩
      isRegular := ⟨hD.isRegular, hE.isRegular, fun i => isEmptyElim i⟩
      strictMono := ⟨hD.point.symm ▸ hd.1, hE.strictMono (h𝒟₀.exists_isEndDisc _).1,
        fun i => isEmptyElim i⟩
      isEndDisc := hD.target.symm ▸ hD.point.symm ▸ hd.2.1
      isEndDisc_middle := by
        rw [Fin.snoc_last]
        exact hE.target.symm ▸ hd'
      isEndDisc_last := fun i => isEmptyElim i
      sign := .inr rfl
      action_pos := ⟨h𝒟.action_pos.1 _, by simpa [hf.action_flip] using h𝒟₀.action_pos.1 _,
        fun i => isEmptyElim i⟩
      isSame := ⟨hD.target.symm ▸ .refl T, fun i => isEmptyElim i⟩
      isBelow := ⟨0, le_rfl, .inl rfl, fun s z hz _ => hE.target.symm ▸
        ⟨(hinv _ (Real.exp_pos _)).1 hz, (hinv _ (Real.exp_pos _)).2 hz⟩⟩ }

/-- A building with two discs on top, as a branch. -/
theorem isBranch_joined {a : X × X} {𝒟' : DiscKind X Y} {C : 𝒟'.Count} {κ₀ : ℤ →+ ℤ} (hT : T ∈ 𝒯)
    (hf : IsFlip V F flip) (h𝒟' : 𝒟'.IsRealised id T L R V F κ₀ x y)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {𝒟₀ : DiscKind (Y × Y) Y} {second₀ : 𝒟₀.Disc → ℝ}
    (h𝒟₀ : 𝒟₀.IsRealisedDouble second₀ id T₀ L R V F flip y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {P : 𝒟₀.Count} (t : Join C P a) {n n₀ n' k : ℕ}
    {D : MarkedDisc (𝒟'.arity (C.disc t.left)) n} (hD : 𝒟'.IsMarked id 𝒯 T L R V N x y _ D)
    {D₀ : MarkedDisc (𝒟₀.arity (P.disc t.centre) + 1) n₀}
    (hD₀ : IsMarkedDouble second₀ id K q 𝒯 T₀ L R V flip N y y _ D₀)
    {hk : k + 1 = 𝒟'.arity (C.disc t.right)} {E : MarkedDisc (k + 1) n'}
    (hE : 𝒟'.IsMarkedTurned 𝒯 T L R V flip N x y _ hk E) :
    IsBranch 𝒯 L R V N D D₀ (fun _ : Unit => E) t.leftEnd (fun _ => Fin.last _) (x a.1)
      (fun i => y (𝒟'.chord (C.disc t.left) i))
      (Fin.snoc (fun i => y (𝒟₀.chord (P.disc t.centre) i))
        (flip (y (𝒟'.chord (C.disc t.right) t.rightEnd))) :
          Fin (𝒟₀.arity (P.disc t.centre) + 1) → ι)
      (fun _ => (Fin.snoc (fun i => y (𝒟'.chord (C.disc t.right) (Fin.cast hk i.succ)))
        (flip (x a.2)) : Fin (k + 1) → ι)) 1 T := by
  have hl : t.rightEnd = Fin.cast hk 0 := Fin.ext t.rightEnd_eq
  have hd := hD.isEndDisc
  have hd₀ := hD₀.isDoubleDisc
  have hd' := hE.isEndDisc
  have hinv := (h𝒟₀.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₀.symm.trans h1.1)).2
  obtain ⟨r, hr, hTT₀⟩ := hlow
  have hlast (i) : i ≤ t.leftEnd := by
    have := t.leftEnd_add_one
    exact Fin.le_def.2 (by have := i.isLt; lia)
  rw [C.top_eq] at hd
  rw [P.top_eq] at hd₀
  rw [C.top_eq, ← hl] at hd'
  exact
    { injective := Function.injective_of_subsingleton _
      last := ⟨hlast, fun _ => Fin.le_last⟩
      mem := ⟨hT, hD.target.symm ▸ hT, hD₀.target.symm ▸ hT₀, fun _ => hE.target.symm ▸ hT⟩
      isRegular := ⟨hD.isRegular, hD₀.isRegular, fun _ => hE.isRegular⟩
      strictMono := ⟨hD.point.symm ▸ (h𝒟'.exists_isEndDisc _).1, hD₀.point.symm ▸ hd₀.1,
        fun _ => hE.strictMono (h𝒟'.exists_isEndDisc _).1⟩
      isEndDisc := hD.target.symm ▸ hd
      isEndDisc_middle := hD₀.target.symm ▸ hD₀.point.symm ▸ hd₀.2.1
      isEndDisc_last := fun _ => by
        rw [Fin.snoc_last]
        exact hE.target.symm ▸ hd'
      sign := .inl rfl
      action_pos := ⟨h𝒟'.action_pos.1 _, by simpa using h𝒟'.action_pos.2 _, fun _ => by
        simpa [hf.action_flip] using h𝒟'.action_pos.2 _⟩
      isSame := ⟨hD.target.symm ▸ .refl T, fun _ => hE.target.symm ▸ .refl T⟩
      isBelow := ⟨r⁻¹, (inv_pos.2 hr).le, .inr ⟨rfl, fun j hj => by
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 => hj ⟨(), h1.symm⟩
        simpa using h𝒟'.action_pos.2 _⟩, hD₀.target.symm ▸ isBelow_const hinv hr hTT₀⟩ }

/-- **The discs near a building with a disc on top at the second positive puncture are numbered**,
when the chords of this disc are pure but for the first one. -/
theorem exists_isNumberedEnd_rightNhd {𝒟 : DiscKind (Y × Y) Y} {second : 𝒟.Disc → ℝ} {a : Y × Y}
    {𝒟₀ : DiscKind Y Y} {C : 𝒟₀.Count} {P : 𝒟.Count} {w : ChordWord Y}
    {κ : HalfMap → (UpperHalfPlane → Phase) → ℤ} {σ : ℤ} (h : IsFramedSetting 𝒯 L R V F)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip y y)
    (hS : 𝒟.scalings = Units.posSubgroup ℝ) (h𝒟₀ : 𝒟₀.IsRealised id T L R V F 0 y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ) (t : RightJoined C P a w m)
    (hpure : ∀ i ≠ t.1.letter, IsPure K V (y (𝒟₀.chord (C.disc t.1.top) i))) {n n' k : ℕ}
    {D : MarkedDisc (𝒟.arity (P.disc t.1.centre) + 1) n}
    (hD : IsMarkedDouble second id K q 𝒯 T L R V flip N y y _ D)
    {hk : k + 1 = 𝒟₀.arity (C.disc t.1.top)} {E : MarkedDisc (k + 1) n'}
    (hE : 𝒟₀.IsMarkedTurned 𝒯 T L R V flip N y y _ hk E) [IsEmpty ν] {k' l' : ν → ℕ}
    {E' : ∀ i, MarkedDisc (k' i) (l' i)} {p : ν → Fin (k + 1)} (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsBranchDirection N D E E' (Fin.last _) p 𝒟.scalings (-1) (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (rightNhd second t) G u σ := by
  obtain ⟨A, hA, hβ, hm⟩ := hD.exists_hasClasses h𝒟 (P.hasArcs t.1.centre)
  obtain ⟨A', hA', hβ', hm'⟩ := hE.exists_hasClasses h hT hf h𝒟₀ (C.hasArcs t.1.top)
  have hl : t.1.letter = Fin.cast hk 0 := Fin.ext t.1.letter_eq
  have hd := hD.isDoubleDisc
  have hd' := hE.isEndDisc
  rw [P.top_eq] at hA hd
  rw [C.top_eq, ← hl] at hA' hd'
  have hinv := (h𝒟.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS.symm.trans h1.1)).2
  set e₀ : Fin (𝒟.arity (P.disc t.1.centre) + 1) → ι :=
    Fin.snoc (fun i => y (𝒟.chord (P.disc t.1.centre) i))
      (flip (y (𝒟₀.chord (C.disc t.1.top) t.1.letter))) with he₀
  set e₁ : Fin (k + 1) → ι := Fin.snoc
    (fun i => y (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))) (flip (y a.2)) with he₁
  have he₀' : e₀ (Fin.last _) = flip (y (𝒟₀.chord (C.disc t.1.top) t.1.letter)) :=
    Fin.snoc_last _ _
  rw [← he₀'] at hA' hd'
  have hb : IsBranch 𝒯 L R V N D E E' (Fin.last _) p (y a.1) e₀ e₁ (fun i => isEmptyElim i) (-1)
      T := isBranch_right hT hf h𝒟 hS h𝒟₀ t.1 hD hE
  have hpure' (i : Fin k) : IsPure K V (y (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))) :=
    hpure _ (hl ▸ fun h1 => i.succ_ne_zero (Fin.cast_injective hk h1))
  have ha := (hE.point ▸ hd').fst_curve_last h
    (hE.point ▸ hE.strictMono (h𝒟₀.exists_isEndDisc _).1) hpure'
    (he₀' ▸ hd.fst_curve h)
  refine h𝒟.exists_isNumberedEnd_branch h hb
    ⟨by simpa [hf.action_flip] using h𝒟₀.action_pos.1 _, ha⟩
    (l := Sum.elim (fun j => (Fin.snoc (fun i => some (𝒟.chord (P.disc t.1.centre) i)) none :
      Fin (𝒟.arity (P.disc t.1.centre) + 1) → Option Y) j) (Sum.elim (fun j =>
        (Fin.snoc (fun i : Fin k => some (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))) none :
          Fin (k + 1) → Option Y) j) fun j => isEmptyElim j.1)) ?_ ?_
    (j₀ := .inr (.inl ⟨Fin.last k, by simp⟩)) ?_ ?_ hG (.inr ‹_›)
    (hD.isSlice h𝒟 hG hT) (hS₀ ▸ hE.isSlice h𝒟₀ hf hG hT) (fun i => isEmptyElim i) hA hA'
    (A' := fun i => isEmptyElim i) (fun i => isEmptyElim i) (v₀ := Fin.snoc
      (fun i => chordLetter (some (𝒟.chord (P.disc t.1.centre) i))) (alternatingWord
        (fun j => ofAdd (A' j 0, A' j 1)) (Fin.snoc (fun i : Fin k =>
          some (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))) none : Fin (k + 1) → Option Y)))
    (v₁ := fun i => chordLetter ((Fin.snoc (fun i : Fin k =>
          some (𝒟₀.chord (C.disc t.1.top) (Fin.cast hk i.succ))) none : Fin (k + 1) → Option Y) i))
    ?_ ?_ (fun i => isEmptyElim i) ?_ ?_ ?_ ?_ ?_ hσ hκ
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, -⟩)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      simp [branchEnds, e₀]
    · induction j using Fin.lastCases <;> simp [branchEnds, e₁]
    · exact (IsEmpty.false i).elim
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, -⟩) c hc
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      obtain rfl : 𝒟.chord (P.disc t.1.centre) j = c := by simpa using hc
      exact hd.isPure h.toIsSetting j
    · induction j using Fin.lastCases with
      | last => simp at hc
      | cast j =>
        obtain rfl : 𝒟₀.chord (C.disc t.1.top) (Fin.cast hk j.succ) = c := by simpa using hc
        exact hpure' j
    · exact (IsEmpty.false i).elim
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, -⟩)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      simp
    · induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [j.castSucc_lt_last.ne]
    · exact (IsEmpty.false i).elim
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, -⟩)
    · exact .inl one_pos
    · exact .inr ⟨rfl, hb.strictMono.2.1.monotone (Fin.le_last j)⟩
    · exact (IsEmpty.false i).elim
  · rw [Fin.snoc_last, substWord_chordLetter]
  · rintro ⟨j, hj⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    simp
  · exact fun i => rfl
  · refine t.2.1.symm.trans ?_
    rw [readWord_substWord, readWord_alternatingWord, ← hβ]
    refine congrArg (P.toDiscCount.word t.1.centre * ·) ?_
    simp only [← hβ']
    exact drop_ofFn_eq hk (C.arc t.1.top) (𝒟₀.chord (C.disc t.1.top)) t.1.letter_eq
  · refine t.2.2.symm.trans ?_
    rw [RightJoin.fibre, hm, hm', add_zero]
  · exact fun ε ε' => buildingNhd_mono subset_rfl subset_rfl
  · intro r e j he hj h1
    refine hb.exists_tendstoBranch_top h.toIsSetting hinv j he hj h1
      (u₀ := 𝒟.map (P.disc t.1.centre)) (W := 𝒟₀.map (C.disc t.1.top))
      (x := 𝒟₀.puncture (C.disc t.1.top) t.1.letter) hD.map ?_ ?_
      hS fun ε => ?_
    · rw [hl]
      exact hE.map
    · exact h𝒟.isNearlyAffine h hT hD.map ⟨hb.mem.2.1, hb.isEndDisc⟩ (h𝒟.action_pos.1 _)
        (hd.fst_curve_top h).2
    · rw [hD.point, Fin.snoc_last]
      exact congrArg (fun G : Subgroup ℝˣ => buildingNhd _ G (𝒟.maps a w m) _ _ _ _ ε)
        (hS₀.trans hS.symm)

/-- **The discs near a building with two discs on top are numbered**, when the chords of these discs
are pure but for those where they hang. -/
theorem exists_isNumberedEnd_joinedNhd {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {a : X × X}
    {𝒟' : DiscKind X Y} {C : 𝒟'.Count} {w : ChordWord Y}
    {κ : HalfMap → (UpperHalfPlane → Phase) → ℤ} {σ : ℤ} (h : IsFramedSetting 𝒯 L R V F)
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (h𝒟' : 𝒟'.IsRealised id T L R V F 0 x y) (hS : 𝒟.scalings = ⊥) (hS' : 𝒟'.scalings = ⊥)
    {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {𝒟₀ : DiscKind (Y × Y) Y} {second₀ : 𝒟₀.Disc → ℝ}
    (h𝒟₀ : 𝒟₀.IsRealisedDouble second₀ id T₀ L R V F flip y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {P : 𝒟₀.Count} (t : Joined C P a w m)
    (hpure : ∀ i ≠ t.1.leftEnd, IsPure K V (y (𝒟'.chord (C.disc t.1.left) i)))
    (hpure' : ∀ i ≠ t.1.rightEnd, IsPure K V (y (𝒟'.chord (C.disc t.1.right) i))) {n n₀ n' k : ℕ}
    {D : MarkedDisc (𝒟'.arity (C.disc t.1.left)) n} (hD : 𝒟'.IsMarked id 𝒯 T L R V N x y _ D)
    {D₀ : MarkedDisc (𝒟₀.arity (P.disc t.1.centre) + 1) n₀}
    (hD₀ : IsMarkedDouble second₀ id K q 𝒯 T₀ L R V flip N y y _ D₀)
    {hk : k + 1 = 𝒟'.arity (C.disc t.1.right)} {E : MarkedDisc (k + 1) n'}
    (hE : 𝒟'.IsMarkedTurned 𝒯 T L R V flip N x y _ hk E) (hσ : σ = 1 ∨ σ = -1)
    (hκ : IsBranchDirection N D D₀ (fun _ : Unit => E) t.1.leftEnd (fun _ => Fin.last _) 𝒟.scalings
      1 (𝒟.maps a w m) κ σ) :
    ∃ G u, IsNumberedEnd 𝒟.scalings (𝒟.maps a w m) κ (joinedNhd second₀ t) G u σ := by
  obtain ⟨A, hA, hβ, hm⟩ := hD.exists_hasClasses h𝒟' (C.hasArcs t.1.left)
  obtain ⟨A₀, hA₀, hβ₀, hm₀⟩ := hD₀.exists_hasClasses h𝒟₀ (P.hasArcs t.1.centre)
  obtain ⟨A', hA', hβ', hm'⟩ := hE.exists_hasClasses h hT hf h𝒟' (C.hasArcs t.1.right)
  have hl : t.1.rightEnd = Fin.cast hk 0 := Fin.ext t.1.rightEnd_eq
  have hd := hD.isEndDisc
  have hd₀ := hD₀.isDoubleDisc
  have hd' := hE.isEndDisc
  rw [C.top_eq] at hA hd
  rw [P.top_eq] at hA₀ hd₀
  rw [C.top_eq, ← hl] at hA' hd'
  set e₀ : Fin (𝒟₀.arity (P.disc t.1.centre) + 1) → ι :=
    Fin.snoc (fun i => y (𝒟₀.chord (P.disc t.1.centre) i))
      (flip (y (𝒟'.chord (C.disc t.1.right) t.1.rightEnd))) with he₀
  have he₀' : e₀ (Fin.last _) = flip (y (𝒟'.chord (C.disc t.1.right) t.1.rightEnd)) :=
    Fin.snoc_last _ _
  set e' : Fin (k + 1) → ι := Fin.snoc
    (fun i => y (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) (flip (x a.2)) with he'
  rw [← he₀'] at hA' hd'
  have hb : IsBranch 𝒯 L R V N D D₀ (fun _ : Unit => E) t.1.leftEnd (fun _ => Fin.last _) (x a.1)
      (fun i => y (𝒟'.chord (C.disc t.1.left) i)) e₀ (fun _ => e') 1 T :=
    isBranch_joined hT hf h𝒟' hT₀ h𝒟₀ hS₀ hlow t.1 hD hD₀ hE
  have hpure'' (i : Fin k) : IsPure K V (y (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) :=
    hpure' _ (hl ▸ fun h1 => i.succ_ne_zero (Fin.cast_injective hk h1))
  have ha := (hE.point ▸ hd').fst_curve_last h
    (hE.point ▸ hE.strictMono (h𝒟'.exists_isEndDisc _).1) hpure'' (he₀' ▸ hd₀.fst_curve h)
  have hleft (i) : ((F (y (𝒟'.chord (C.disc t.1.left) i))).curve Real.pi).1 ≠ q := by
    obtain rfl | hi := eq_or_ne i t.1.leftEnd
    exacts [(hd₀.fst_curve_top h).2, (h.fst_curve_ne (hpure i hi)).2]
  refine h𝒟.exists_isNumberedEnd_branch h hb
    ⟨by simpa [hf.action_flip] using h𝒟.action_pos.1 _, ha⟩
    (l := Sum.elim (fun j => some (𝒟'.chord (C.disc t.1.left) j)) (Sum.elim
      (fun j => (Fin.snoc (fun i => some (𝒟₀.chord (P.disc t.1.centre) i)) none :
        Fin (𝒟₀.arity (P.disc t.1.centre) + 1) → Option Y) j) fun j =>
        (Fin.snoc (fun i : Fin k => some (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) none :
          Fin (k + 1) → Option Y) j.2)) ?_ ?_
    (j₀ := .inr (.inr ⟨(), Fin.last k⟩)) ?_ ?_ hG (.inl hS) (hS ▸ hS' ▸ hD.isSlice h𝒟' hG hT)
    (hS₀ ▸ hD₀.isSlice h𝒟₀ hG hT₀) (fun _ => hS ▸ hS' ▸ hE.isSlice h𝒟' hf hG hT) hA hA₀
    (A' := fun _ => A') (fun _ => hA') (v₀ := Function.update
      (fun i => chordLetter (some (𝒟'.chord (C.disc t.1.left) i))) t.1.leftEnd
        (substWord (fun j => ofAdd (A₀ j 0, A₀ j 1)) (Fin.snoc
          (fun i => chordLetter (some (𝒟₀.chord (P.disc t.1.centre) i))) (alternatingWord
            (fun j => ofAdd (A' j 0, A' j 1)) (Fin.snoc (fun i : Fin k =>
              some (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) none :
                Fin (k + 1) → Option Y)))))
    (v₁ := Fin.snoc (fun i => chordLetter (some (𝒟₀.chord (P.disc t.1.centre) i))) (alternatingWord
        (fun j => ofAdd (A' j 0, A' j 1)) (Fin.snoc (fun i : Fin k =>
          some (𝒟'.chord (C.disc t.1.right) (Fin.cast hk i.succ))) none : Fin (k + 1) → Option Y)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσ hκ
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j⟩)
    · rfl
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 => hj ⟨(), h1.symm⟩
      simp [branchEnds, e₀]
    · induction j using Fin.lastCases <;> simp [branchEnds, e']
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j⟩) c hc
    · obtain rfl : 𝒟'.chord (C.disc t.1.left) j = c := by simpa using hc
      exact hpure j hj
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 => hj ⟨(), h1.symm⟩
      obtain rfl : 𝒟₀.chord (P.disc t.1.centre) j = c := by simpa using hc
      exact hd₀.isPure h.toIsSetting j
    · induction j using Fin.lastCases with
      | last => simp at hc
      | cast j =>
        obtain rfl : 𝒟'.chord (C.disc t.1.right) (Fin.cast hk j.succ) = c := by simpa using hc
        exact hpure'' j
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j⟩)
    · simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 => hj ⟨(), h1.symm⟩
      simp
    · induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [j.castSucc_lt_last.ne]
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩ | ⟨i, j⟩)
    · exact .inl two_pos
    · exact .inl one_lt_two
    · exact .inr ⟨rfl, (hb.strictMono.2.2 ()).monotone (Fin.le_last j)⟩
  · exact Function.update_self _ _ _
  · exact fun i => Function.update_of_ne i.2 _ _
  · exact fun _ => Fin.snoc_last _ _
  · rintro ⟨i, hi⟩
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h1 => hi ⟨(), h1.symm⟩
    simp
  · refine t.2.1.symm.trans ?_
    rw [← hβ, readWord_substWord_update t.1.leftEnd_add_one, readWord_substWord,
      readWord_alternatingWord, ← hβ₀, ← mul_assoc]
    simp only [← hβ']
    exact congr_arg₂ (· * ·) rfl
      (drop_ofFn_eq hk (C.arc t.1.right) (𝒟'.chord (C.disc t.1.right)) t.1.rightEnd_eq)
  · refine t.2.2.symm.trans ?_
    rw [Join.fibre, hm, hm₀, hm']
    simp
  · exact fun ε ε' hε hεε' => buildingNhd_mono (fun b hb =>
      ⟨hb.1, (inv_anti₀ hε hεε').trans_lt hb.2⟩) subset_rfl hε hεε'
  · intro r e j he hj h1
    refine hb.exists_tendstoBranch_middle () rfl (u₀ := 𝒟'.map (C.disc t.1.left))
      (u₁ := 𝒟₀.map (P.disc t.1.centre)) (W := 𝒟'.map (C.disc t.1.right))
      (x := 𝒟'.puncture (C.disc t.1.right) t.1.rightEnd) hD.map hD₀.map ?_ ?_ ?_ hS fun ε => ?_
    · rw [hl]
      exact hE.map
    · exact h𝒟.isNearlyAffine h hT hD.map ⟨hb.mem.2.1, hb.isEndDisc⟩ (h𝒟.action_pos.1 _)
        ((h.isFramedDisc hd).fst_curve_top_ne hleft t.1.leftEnd)
    · exact h𝒟.isNearlyAffine h hT hD₀.map ⟨hb.mem.2.2.1, hb.isEndDisc_middle⟩ (h𝒟.action_pos.2 _)
        (hleft _)
    · rw [hD.point, hD₀.point, Fin.snoc_last, ← hS₀]
      exact congrArg (fun G : Subgroup ℝˣ => buildingNhd _ G (𝒟.maps a w m) _ _ _ _ ε)
        (hS'.trans hS.symm)

end Count

end DiscKind

end KnotContact

end
