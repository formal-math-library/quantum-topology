/-
The buildings of the Leibniz rule are apart.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CutWords
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RegularStar
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleApart

/-!
# Buildings of the Leibniz rule are apart

The discs of a symplectisation with two positive punctures run to three sorts of buildings, each of
a disc with two positive ends and one with one positive end.  Seen from the first disc, the second
one is at a negative puncture, at infinity, or at the second positive puncture.  So these sorts are
apart from each other, and different buildings of one sort are apart, too.

## Main definition

* `KnotContact.DiscKind.Count.leibnizNhd`: the maps near a building.

## Main results

* `KnotContact.DiscKind.Count.exists_notMem_leibnizNhd`: no disc is near a building.
* `KnotContact.DiscKind.Count.exists_disjoint_leibnizNhd`: buildings are apart.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

open Compactness

/-- Two discs for one target that are seen at all its scalings. -/
private theorem Compactness.isBuildingOf_unit {ι : Type*} {𝒯 : Set Target} {T : Target}
    {L : Set Phase} {R : ℝ} {V : Cylinders ι} {G : Subgroup ℝˣ} (hG : T.HasScalings G)
    {D E : HalfMap} {d d₀ d₁ : ℝ ×ₗ ℤ} (hD : IsSizedDisc 𝒯 T L R V D d₀)
    (hE : IsSizedDisc 𝒯 T L R V E d₁) (q : OnePoint ℝ) (hd : d₀ + d₁ = d) :
    IsBuildingOf 𝒯 T L R V G d (fun _ => G) (fun _ => G) T T D (fun _ : Unit => E) fun _ => q where
  injective := Function.injective_of_subsingleton _
  leadsTo := ⟨hG.leadsTo, hG.leadsTo⟩
  mul_mem _ _ hr := ⟨fun _ => mul_mem hr, fun _ => mul_mem hr⟩
  exists_size := ⟨d₀, fun _ => d₁, hD, fun _ => hE, by simpa using hd⟩

/-- A cylinder and that with its ends exchanged have together one size. -/
theorem Compactness.Cylinders.size_add_flip {ι : Type*} {V : Cylinders ι} {flip : ι → ι}
    (hflip : ∀ i, V.action (flip i) = -V.action i) (i : ι) :
    V.size i + V.size (flip i) = toLex (0, -2) := by
  rw [size, size, ← toLex_add, hflip]
  simp

namespace DiscKind.Count

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {flip : ι → ι} {X : Type} {𝒟 : DiscKind X X} {𝒟₀ : DiscKind (X × X) X} {second : 𝒟₀.Disc → ℝ}
  {x : X → ι} {C : 𝒟.Count} {P : 𝒟₀.Count} {a : X × X} {w : ChordWord X} {m : ℤ}

/-- The maps near a building of the Leibniz rule; `second` gives the second positive puncture. -/
def leibnizNhd (second : 𝒟₀.Disc → ℝ)
    (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) :
    ℝ → Set (𝒟₀.Moduli a w m) :=
  Sum.elim (fun t => hangingNhd t) (Sum.elim (fun t => leftNhd t) fun t => rightNhd second t) t

/-- The disc of a building with two positive ends. -/
private def double (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) :
    𝒟₀.Disc :=
  t.elim (fun t => P.disc t.1.1) (Sum.elim (fun t => P.disc t.1.centre) fun t => P.disc t.1.centre)

/-- The disc of a building with one positive end. -/
private def single (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) :
    𝒟.Disc :=
  t.elim (fun t => C.disc t.1.2.2) (Sum.elim (fun t => C.disc t.1.top) fun t => C.disc t.1.top)

/-- The place of the second disc, seen from the first one. -/
private def place (second : 𝒟₀.Disc → ℝ)
    (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) : OnePoint ℝ :=
  t.elim (fun t => ((𝒟₀.puncture (P.disc t.1.1) t.1.2.1 : ℝ) : OnePoint ℝ))
    (Sum.elim (fun _ => ∞) fun t => ((second (P.disc t.1.centre) : ℝ) : OnePoint ℝ))

variable (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
  (h𝒟 : 𝒟.IsRealised id T L R V F κ x x) (hS : 𝒟.scalings = Units.posSubgroup ℝ)
  (h𝒟₀ : 𝒟₀.IsRealisedDouble second id T L R V F flip x x)
  (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
  (hne : ∀ D, 𝒟.IsRigid D → 𝒟.arity D = 1 → ∀ i, x (𝒟.chord D i) ≠ x (𝒟.top D))
include h hT hf h𝒟 hS h𝒟₀ hS₀ hne

/-- The buildings of the Leibniz rule are buildings of two discs. -/
private theorem exists_isBuildingOf
    (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) :
    ∃ (D E : HalfMap) (q q' : OnePoint ℝ) (i j : Option Unit), i ≠ j ∧
      leibnizNhd second t = buildingNhd (𝒟₀.scalings : Set ℝˣ) (𝒟₀.scalings : Set ℝˣ)
        (𝒟₀.maps a w m) D (fun _ : Unit => E) (fun _ => q) (fun _ => q') ∧
      IsBuildingOf 𝒯 T L R V 𝒟₀.scalings (V.size (x a.1) -
          (toAdd (wordDegree (fun b => V.size (x b)) w) + V.size (flip (x a.2))))
        (fun _ => 𝒟₀.scalings) (fun _ => 𝒟₀.scalings) T T D (fun _ : Unit => E) (fun _ => q) ∧
      i.elim D (fun _ => E) = 𝒟₀.map (double t) ∧ j.elim D (fun _ => E) = 𝒟.map (single t) ∧
        i.elim (j.elim ∞ fun _ => q) (fun _ => q') = place second t := by
  have hD (D) := h𝒟₀.isSizedDisc h.toIsSetting hT D
  have hE (D) (hD : 𝒟.IsRigid D) := h𝒟.isSizedDisc h.toIsSetting hT D (hne D hD)
  have hS' : {c : ℝˣ | c ∈ 𝒟.scalings} = 𝒟₀.scalings := by rw [hS, hS₀]; rfl
  rcases t with t | t | t
  · refine ⟨_, _, _, ∞, none, some (), by simp, ?_, isBuildingOf_unit h𝒟₀.hasScalings
      (hD (P.disc t.1.1)) (hE _ (C.isRigid _)) _ ?_, rfl, rfl, rfl⟩
    · refine funext fun ε => congrArg (fun S' => buildingNhd _ S' _ _ _ _ _ ε) ?_
      simpa [hS₀, Gluing.posSubgroup_ne_bot] using hS'
    · rw [P.top_eq]
      linear_combination t.toAdd_wordDegree (deg := fun b => V.size (x b))
  · refine ⟨_, _, ((𝒟.puncture (C.disc t.1.top) t.1.letter : ℝ) : OnePoint ℝ), ∞, some (), none,
      by simp, ?_, isBuildingOf_unit h𝒟₀.hasScalings (hE _ (C.isRigid _)) (hD (P.disc t.1.centre)) _
        ?_, rfl, rfl, rfl⟩
    · exact congrArg (fun S' => buildingNhd S' _ _ _ _ _ _) hS'
    · rw [P.top_eq, C.top_eq]
      linear_combination t.toAdd_wordDegree (deg := fun b => V.size (x b))
  · refine ⟨_, _, _, ((𝒟.puncture (C.disc t.1.top) t.1.letter : ℝ) : OnePoint ℝ), none, some (),
      by simp, ?_, isBuildingOf_unit h𝒟₀.hasScalings (hD (P.disc t.1.centre))
        (hE _ (C.isRigid _)) _ ?_, rfl, rfl, rfl⟩
    · exact congrArg (fun S' => buildingNhd _ S' _ _ _ _ _) hS'
    · rw [P.top_eq, C.top_eq]
      linear_combination t.toAdd_wordDegree (deg := fun b => V.size (x b)) +
        V.size_add_flip hf.action_flip (x a.2) -
          V.size_add_flip hf.action_flip (x (𝒟.chord (C.disc t.1.top) t.1.letter))

variable (hA : HasSize 𝒯 T L R V (𝒟₀.maps a w m) (V.size (x a.1) -
  (toAdd (wordDegree (fun b => V.size (x b)) w) + V.size (flip (x a.2)))))
include hA

/-- **No disc is near a building** of the Leibniz rule. -/
theorem exists_notMem_leibnizNhd
    (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m)
    (q : 𝒟₀.Moduli a w m) : ∃ ε > 0, ∀ᶠ q' in 𝓝 q, q' ∉ leibnizNhd second t ε := by
  obtain ⟨D, E, q₁, q₂, i, j, -, hN, hb, -⟩ := exists_isBuildingOf h hT hf h𝒟 hS h𝒟₀ hS₀ hne t
  rw [hN]
  exact hA.exists_notMem h𝒟₀.hasScalings hb q

/-- **Buildings of the Leibniz rule are apart.** -/
theorem exists_disjoint_leibnizNhd
    {t t' : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m} (ht : t ≠ t') :
    ∃ ε > 0, Disjoint (leibnizNhd second t ε) (leibnizNhd second t' ε) := by
  by_contra! hcon
  refine ht ?_
  obtain ⟨D, E, q₁, q₂, i, j, hij, hN, hb, hD, hE, hq⟩ :=
    exists_isBuildingOf h hT hf h𝒟 hS h𝒟₀ hS₀ hne t
  obtain ⟨D', E', q₁', q₂', i', j', hij', hN', hb', hD', hE', hq'⟩ :=
    exists_isBuildingOf h hT hf h𝒟 hS h𝒟₀ hS₀ hne t'
  rw [hN, hN'] at hcon
  obtain ⟨σ, g, s, hσ, hall⟩ := exists_eq_of_nonempty hA.exists_bound hb hb'
    fun ε hε => not_disjoint_iff_nonempty_inter.1 (hcon ε hε)
  -- the discs with two positive ends correspond
  have hu : ∀ i j : Option Unit, i ≠ j → (i = none ∨ j = none) ∧ ∀ k, k = i ∨ k = j := by decide
  have hi : σ i' = i := ((hu i j hij).2 _).resolve_right fun h1 => by
    obtain ⟨hs, h2, -⟩ := hall i'
    rw [h1, hD', hE] at h2
    exact h𝒟₀.map_ne_move h𝒟 hS h.toIsSetting hT (.refl T) _ _ _ hs h2
  have hj : σ j' = j := ((hu i j hij).2 _).resolve_left fun h1 => hij' (hσ (hi.trans h1.symm))
  obtain ⟨hs, h1, -, h2⟩ := hall i'
  obtain ⟨hs', h3, -⟩ := hall j'
  replace h2 := h2 j' hij'.symm (hu i' j' hij').1 (by rw [hi, hj]; exact (hu i j hij).1)
  rw [hi, hD, hD'] at h1
  rw [hj, hE, hE'] at h3
  rw [hi, hj, hq, hq'] at h2
  have hmem : Units.mk0 _ hs.ne' ∈ 𝒟₀.scalings := by simpa [hS₀]
  have hmem' : Units.mk0 _ hs'.ne' ∈ 𝒟.scalings := by simpa [hS]
  obtain ⟨h4, h5, h6⟩ := h𝒟₀.eq_of_move h.toIsSetting hT hmem h1
  -- so do the places of the other discs
  have hinj := MulAction.injective (β := OnePoint ℝ) (g i' : GL (Fin 2) ℝ)
  have h7 := hinj.eq_iff (a := place second t') (b := ∞)
  have h8 := hinj.eq_iff (a := place second t') (b := second (double t'))
  rw [h2, OnePoint.smul_infty_eq_self_iff.2 h4] at h7
  rw [h2, h5] at h8
  have hpun (D) : Function.Injective (Fin.snoc (𝒟₀.puncture D) (second D) : Fin _ → ℝ) := by
    obtain ⟨u, -, hu, -⟩ := h𝒟₀.exists_isDoubleDisc D
    exact hu.1.injective
  have hsec (D j) : 𝒟₀.puncture D j ≠ second D := by
    simpa using (hpun D).ne (Fin.castSucc_lt_last j).ne
  rcases t with t | t | t <;> rcases t' with t' | t' | t' <;>
    simp [place, double, hsec] at h7 h8
  · obtain ⟨⟨i₁, k₁, l₁⟩, ht⟩ := t
    obtain ⟨⟨i₂, k₂, l₂⟩, ht'⟩ := t'
    obtain rfl := P.injective i₁ i₂ ⟨g i', _, hmem, h1.symm⟩
    have h9 : 𝒟₀.puncture (P.disc i₁) k₂ = 𝒟₀.puncture (P.disc i₁) k₁ :=
      OnePoint.coe_injective ((h6 rfl k₂).symm.trans h2)
    obtain rfl : k₂ = k₁ := Fin.castSucc_injective _ (hpun (P.disc i₁) (by simpa using h9))
    obtain rfl := C.injective l₁ l₂ ⟨g j', _, hmem', h3.symm⟩
    rfl
  all_goals
    obtain ⟨⟨i₁, k₁, l₁, hk₁⟩, ht⟩ := t
    obtain ⟨⟨i₂, k₂, l₂, hk₂⟩, ht'⟩ := t'
    obtain rfl := C.injective i₁ i₂ ⟨g j', _, hmem', h3.symm⟩
    obtain rfl : k₁ = k₂ := Fin.ext (by lia)
    obtain rfl := P.injective l₁ l₂ ⟨g i', _, hmem, h1.symm⟩
    rfl

end DiscKind.Count

end KnotContact

end
