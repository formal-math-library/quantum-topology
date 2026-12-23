/-
Buildings of counted discs as stars of marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RegularStar

/-!
# Stars of counted discs

A building of rigid discs of a kind is a star of marked discs: with one disc of the lower data
hanging at a puncture, or with discs of a cobordism at all punctures of a disc of the upper data.

## Main results

* `KnotContact.DiscKind.Count.exists_isStar_hanging`,
  `KnotContact.DiscKind.Count.exists_isStar_covered`

Role: lemma.
-/

open Set

noncomputable section

namespace KnotContact.DiscKind

open Compactness Gluing

variable {K : SpaceKnot} {q : Space} {S : LinkCoordinates K q} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R δ : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}
  {N : Phase → Phase} {κ₀ : ℤ →+ ℤ} {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X}
  {w : ChordWord Y} {m : ℤ}

/-- A target does not see the scalings that are its symmetries. -/
theorem _root_.KnotContact.Compactness.Target.HasScalings.isSame_scale_exp {S : Subgroup ℝˣ}
    (h : T.HasScalings S) {b : ℝ} (hb : S = ⊥ → b = 0) : T.IsSame (T.scale (Real.exp (-b))) := by
  obtain h1 | h1 := h
  · exact (h1.2 _ (Real.exp_pos _)).symm
  · rw [hb h1.1, neg_zero, Real.exp_zero, Target.scale_one]
    exact .refl T

namespace Count

/-- **A building with one disc hanging is a star.**  Where covectors are short, the target is that
of the lower data. -/
theorem exists_isStar_hanging {C : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ) (hT : T ∈ 𝒯)
    (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y) {T₀ : Target} (hT₀ : T₀ ∈ 𝒯) {𝒟₀ : DiscKind Y Y}
    (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ₀ y y) (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
    (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
      ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
    {C₀ : 𝒟₀.Count} (t : C.Hanging C₀ a w m) {n n' : ℕ}
    {D : MarkedDisc (𝒟.arity (C.disc t.1.1)) n} (hD : 𝒟.IsMarked id 𝒯 T L R V N x y _ D)
    {E : MarkedDisc (𝒟₀.arity (C₀.disc t.1.2.2)) n'} (hE : 𝒟₀.IsMarked id 𝒯 T₀ L R V N y y _ E)
    (ν : Type) [Finite ν] [Subsingleton ν] :
    ∃ δ' ∈ Ioo 0 δ, IsStar 𝒯 L R V N δ' D (fun _ : ν => E) (fun _ => t.1.2.1) (x a)
      (fun i => y (𝒟.chord (C.disc t.1.1) i)) (fun _ i => y (𝒟₀.chord (C₀.disc t.1.2.2) i))
      fun _ => T := by
  have hd := hD.isEndDisc
  have hd' := hE.isEndDisc
  rw [C.top_eq t.1.1] at hd
  rw [C₀.top_eq t.1.2.2] at hd'
  have hinv := (h𝒟₀.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₀.symm.trans h1.1)).2
  obtain ⟨r, hr, hTT₀⟩ : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r →
      T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z :=
    hlow.elim (fun h1 => ⟨1, one_pos, fun z hz _ => ⟨h1.2.1 hz, h1.2.2 hz⟩⟩) And.right
  exact hG.exists_isStar (Function.injective_of_subsingleton _) (fun _ => hT) hD.isRegular
    (hD.point.symm ▸ (h𝒟.exists_isEndDisc _).1) ⟨hD.target.symm ▸ hT, hD.target.symm ▸ hd⟩
    (fun _ => hE.isRegular) (fun _ => hE.point.symm ▸ (h𝒟₀.exists_isEndDisc _).1)
    (fun _ => ⟨hE.target.symm ▸ hT₀, hE.target.symm ▸ hd'⟩)
    ⟨h𝒟.action_pos.1 _, fun _ => h𝒟.action_pos.2 _⟩
    ⟨0, le_rfl, .inl rfl, fun _ _ _ _ => hD.target ▸ ⟨rfl, rfl⟩⟩
    fun _ => ⟨r⁻¹, (inv_pos.2 hr).le, .inr fun _ => h𝒟.action_pos.2 _,
      hE.target.symm ▸ isBelow_const hinv hr hTT₀⟩

/-- **A building with discs at all punctures is a star.**  Where covectors are long, the target is
that of the upper data. -/
theorem exists_isStar_covered {𝒟 : DiscKind X Y} {C : 𝒟.Count} (hG : IsGluingSetting 𝒯 L R V N δ)
    (hT : T ∈ 𝒯) (h𝒟 : 𝒟.IsRealised id T L R V F κ₀ x y) {T₁ : Target} (hT₁ : T₁ ∈ 𝒯)
    {back : HalfMap → HalfMap} {𝒟₁ : DiscKind X X} (h𝒟₁ : 𝒟₁.IsRealised back T₁ L R V F κ₀ x x)
    (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {C₁ : 𝒟₁.Count} (t : C₁.Covered C a w m) {n : ℕ}
    {D : MarkedDisc (𝒟₁.arity (C₁.disc t.1.1)) n} (hD : 𝒟₁.IsMarked back 𝒯 T₁ L R V N x x _ D)
    {n' : Fin (𝒟₁.arity (C₁.disc t.1.1)) → ℕ}
    {E : ∀ i, MarkedDisc (𝒟.arity (C.disc (t.1.2 i))) (n' i)}
    (hE : ∀ i, 𝒟.IsMarked id 𝒯 T L R V N x y _ (E i)) :
    ∃ δ' ∈ Ioo 0 δ, IsStar 𝒯 L R V N δ' D E id (x a)
      (fun i => x (𝒟₁.chord (C₁.disc t.1.1) i)) (fun i j => y (𝒟.chord (C.disc (t.1.2 i)) j))
      fun s => T.scale (Real.exp s) := by
  have hd := hD.isEndDisc
  have hd' := fun i => (hE i).isEndDisc
  rw [C₁.top_eq] at hd
  simp only [C.top_eq] at hd'
  have hinv := (h𝒟₁.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot (hS₁.symm.trans h1.1)).2
  obtain ⟨r, hr⟩ := htop
  exact hG.exists_isStar Function.injective_id
    (fun s => hG.isFamily.scale_mem T hT _ (Real.exp_pos s)) hD.isRegular
    (hD.point.symm ▸ (h𝒟₁.exists_isEndDisc _).1) ⟨hD.target.symm ▸ hT₁, hD.target.symm ▸ hd⟩
    (fun i => (hE i).isRegular) (fun i => (hE i).point.symm ▸ (h𝒟.exists_isEndDisc _).1)
    (fun i => ⟨(hE i).target.symm ▸ hT, (hE i).target.symm ▸ hd' i⟩)
    ⟨h𝒟₁.action_pos.1 _, fun _ => h𝒟₁.action_pos.2 _⟩
    ⟨max r 0, le_max_right _ _, .inr fun j hj => (hj ⟨j, rfl⟩).elim, hD.target.symm ▸
      isAbove_scale hinv fun z hz hz' => hr z hz ((le_max_left _ _).trans hz')⟩
    fun i => ⟨0, le_rfl, .inl rfl, fun s z _ _ => by
      rw [(hE i).target, Target.scale_scale, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Target.scale_one]
      exact ⟨rfl, rfl⟩⟩

end Count

end KnotContact.DiscKind

end
