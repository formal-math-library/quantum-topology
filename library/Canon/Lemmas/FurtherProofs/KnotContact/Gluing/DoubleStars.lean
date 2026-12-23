/-
Buildings of counted discs with two positive punctures as stars of marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindStars

/-!
# Stars of counted discs with two positive punctures

A building of rigid discs one of which has two positive punctures is a star of marked discs: with
a disc of the lower data hanging at a letter, with discs of a cobordism at all letters of a disc of
the upper data, or with a disc on top at infinity.

## Main results

* `KnotContact.DiscKind.Count.exists_isStar_hanging_double`,
  `KnotContact.DiscKind.Count.exists_isStar_covered_double`,
  `KnotContact.DiscKind.Count.exists_isStar_left`

Role: lemma.
-/

open Set

noncomputable section

namespace KnotContact.DiscKind.Count

open Compactness Gluing

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {N : Phase → Phase} {κ₀ : ℤ →+ ℤ} {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ}
  {x : X → ι} {y : Y → ι} {a : X × X} {w : ChordWord Y} {m : ℤ}

/-- **A building with one disc hanging at a letter is a star**, when the upper disc has two positive
punctures.  Where covectors are short, the target is that of the lower data. -/
theorem exists_isStar_hanging_double {P : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯)
    {𝒟₀ : DiscKind Y Y} (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ₀ y y)
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
      ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {C₀ : 𝒟₀.Count} (t : P.Hanging C₀ a w m) {n n' : ℕ}
    {D : MarkedDisc (𝒟.arity (P.disc t.1.1) + 1) n}
    (hD : IsMarkedDouble second id K q 𝒯 T L R V flip N x y _ D)
    {E : MarkedDisc (𝒟₀.arity (C₀.disc t.1.2.2)) n'} (hE : 𝒟₀.IsMarked id 𝒯 T₀ L R V N y y _ E)
    (ν : Type) [Finite ν] [Subsingleton ν] :
    ∃ δ' ∈ Ioo 0 δ, IsStar 𝒯 L R V N δ' D (fun _ : ν => E) (fun _ => t.1.2.1.castSucc) (x a.1)
      (Fin.snoc (fun i => y (𝒟.chord (P.disc t.1.1) i)) (flip (x a.2)) :
        Fin (𝒟.arity (P.disc t.1.1) + 1) → ι)
      (fun _ i => y (𝒟₀.chord (C₀.disc t.1.2.2) i)) fun _ => T := by
  have hd := hD.isDoubleDisc
  have hd' := hE.isEndDisc
  rw [P.top_eq] at hd
  rw [C₀.top_eq] at hd'
  have hpt : StrictMono D.point := hD.point.symm ▸ hd.1
  have hde := hd.2.1
  rw [← hD.point] at hde
  have hinv := (h𝒟₀.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₀.symm.trans h1.1)).2
  obtain ⟨r, hr, hTT₀⟩ : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r →
      T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z :=
    hlow.elim (fun h1 => ⟨1, one_pos, fun z hz _ => ⟨h1.2.1 hz, h1.2.2 hz⟩⟩) And.right
  refine hG.exists_isStar (Function.injective_of_subsingleton _) (fun _ => hT) hD.isRegular hpt
    ⟨hD.target.symm ▸ hT, hD.target.symm ▸ hde⟩ (fun _ => hE.isRegular)
    (fun _ => hE.point.symm ▸ (h𝒟₀.exists_isEndDisc _).1)
    (fun _ => ⟨hE.target.symm ▸ hT₀, ?_⟩) ⟨h𝒟.action_pos.1 _, fun _ => ?_⟩
    ⟨0, le_rfl, .inl rfl, fun _ _ _ _ => hD.target ▸ ⟨rfl, rfl⟩⟩
    fun _ => ⟨r⁻¹, (inv_pos.2 hr).le, .inr fun _ => h𝒟.action_pos.2 _,
      hE.target.symm ▸ isBelow_const hinv hr hTT₀⟩
  · rw [Fin.snoc_castSucc]
    exact hE.target.symm ▸ hd'
  · rw [Fin.snoc_castSucc]
    exact h𝒟.action_pos.2 _

/-- **A building with discs at all letters is a star**, when the upper disc has two positive
punctures.  Where covectors are long, the target is that of the upper data. -/
theorem exists_isStar_covered_double {𝒟' : DiscKind X Y} {C : 𝒟'.Count}
    (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟' : 𝒟'.IsRealised id T L R V F κ₀ x y) {T₁ : Target} (hT₁ : T₁ ∈ 𝒯)
    {back : HalfMap → HalfMap} {𝒟₁ : DiscKind (X × X) X} {second₁ : 𝒟₁.Disc → ℝ}
    (h𝒟₁ : 𝒟₁.IsRealisedDouble second₁ back T₁ L R V F flip x x)
    (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {P : 𝒟₁.Count} (t : P.Covered C a w m) {n : ℕ} {D : MarkedDisc (𝒟₁.arity (P.disc t.1.1) + 1) n}
    (hD : IsMarkedDouble second₁ back K q 𝒯 T₁ L R V flip N x x _ D)
    {n' : Fin (𝒟₁.arity (P.disc t.1.1)) → ℕ}
    {E : ∀ i, MarkedDisc (𝒟'.arity (C.disc (t.1.2 i))) (n' i)}
    (hE : ∀ i, 𝒟'.IsMarked id 𝒯 T L R V N x y _ (E i)) :
    V.action (flip (x a.2)) < 0 ∧
      ∃ δ' ∈ Ioo 0 δ, IsStar 𝒯 L R V N δ' D E Fin.castSucc (x a.1)
        (Fin.snoc (fun i => x (𝒟₁.chord (P.disc t.1.1) i)) (flip (x a.2)) :
          Fin (𝒟₁.arity (P.disc t.1.1) + 1) → ι)
        (fun i j => y (𝒟'.chord (C.disc (t.1.2 i)) j)) fun s => T.scale (Real.exp s) := by
  have hd := hD.isDoubleDisc
  have hd' := fun i => (hE i).isEndDisc
  rw [P.top_eq] at hd
  simp only [C.top_eq] at hd'
  have hpt : StrictMono D.point := hD.point.symm ▸ hd.1
  have hde := hd.2.1
  rw [← hD.point] at hde
  have hneg : V.action (flip (x a.2)) < 0 := by simpa using hd.2.2.action_neg
  have hinv := (h𝒟₁.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₁.symm.trans h1.1)).2
  obtain ⟨r, hr⟩ := htop
  refine ⟨hneg, hG.exists_isStar (Fin.castSucc_injective _)
    (fun s => hG.isFamily.scale_mem T hT _ (Real.exp_pos s)) hD.isRegular hpt
    ⟨hD.target.symm ▸ hT₁, hD.target.symm ▸ hde⟩ (fun i => (hE i).isRegular)
    (fun i => (hE i).point.symm ▸ (h𝒟'.exists_isEndDisc _).1)
    (fun i => ⟨(hE i).target.symm ▸ hT, ?_⟩) ⟨h𝒟₁.action_pos.1 _, fun i => ?_⟩
    ⟨max r 0, le_max_right _ _, .inr fun j hj => ?_, hD.target.symm ▸
      isAbove_scale hinv fun z hz hz' => hr z hz ((le_max_left _ _).trans hz')⟩
    fun i => ⟨0, le_rfl, .inl rfl, fun s z _ _ => by
      rw [(hE i).target, Target.scale_scale, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Target.scale_one]
      exact ⟨rfl, rfl⟩⟩⟩
  · rw [Fin.snoc_castSucc]
    exact (hE i).target.symm ▸ hd' i
  · rw [Fin.snoc_castSucc]
    exact h𝒟₁.action_pos.2 _
  · induction j using Fin.lastCases with
    | last => rwa [Fin.snoc_last]
    | cast j => exact (hj ⟨j, rfl⟩).elim

/-- **A building with a disc on top at infinity is a star.** -/
theorem exists_isStar_left {𝒟 : DiscKind (Y × Y) Y} {second : 𝒟.Disc → ℝ} {a : Y × Y}
    {𝒟₀ : DiscKind Y Y} {C : 𝒟₀.Count} {P : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip y y)
    (hS : 𝒟.scalings = Units.posSubgroup ℝ) (h𝒟₀ : 𝒟₀.IsRealised id T L R V F κ₀ y y)
    (t : LeftJoined C P a w m) {n n' : ℕ} {D : MarkedDisc (𝒟₀.arity (C.disc t.1.top)) n}
    (hD : 𝒟₀.IsMarked id 𝒯 T L R V N y y _ D) {E : MarkedDisc (𝒟.arity (P.disc t.1.centre) + 1) n'}
    (hE : IsMarkedDouble second id K q 𝒯 T L R V flip N y y _ E) (ν : Type) [Finite ν]
    [Subsingleton ν] :
    ∃ δ' ∈ Ioo 0 δ, IsStar 𝒯 L R V N δ' D (fun _ : ν => E) (fun _ => t.1.letter) (y a.1)
      (fun i => y (𝒟₀.chord (C.disc t.1.top) i))
      (fun _ => (Fin.snoc (fun i => y (𝒟.chord (P.disc t.1.centre) i)) (flip (y a.2)) :
        Fin (𝒟.arity (P.disc t.1.centre) + 1) → ι)) fun _ => T := by
  have hd := hD.isEndDisc
  have hd' := hE.isDoubleDisc
  rw [C.top_eq] at hd
  rw [P.top_eq] at hd'
  have hde := hd'.2.1
  rw [← hE.point] at hde
  have hinv := (h𝒟.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS.symm.trans h1.1)).2
  exact hG.exists_isStar (Function.injective_of_subsingleton _) (fun _ => hT) hD.isRegular
    (hD.point.symm ▸ (h𝒟₀.exists_isEndDisc _).1) ⟨hD.target.symm ▸ hT, hD.target.symm ▸ hd⟩
    (fun _ => hE.isRegular) (fun _ => hE.point.symm ▸ hd'.1)
    (fun _ => ⟨hE.target.symm ▸ hT, hE.target.symm ▸ hde⟩)
    ⟨h𝒟₀.action_pos.1 _, fun _ => h𝒟₀.action_pos.2 _⟩
    ⟨0, le_rfl, .inl rfl, fun _ _ _ _ => hD.target ▸ ⟨rfl, rfl⟩⟩
    fun _ => ⟨0, le_rfl, .inl rfl, fun s z hz _ => hE.target.symm ▸
      ⟨(hinv _ (Real.exp_pos _)).1 hz, (hinv _ (Real.exp_pos _)).2 hz⟩⟩

end KnotContact.DiscKind.Count

end
