/-
Buildings of a disc with two positive ends and a hanging disc are apart.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.HangingApart

/-!
# Buildings with a disc with two positive ends

Discs with two positive ends have sizes, their symmetries keep the punctures, and no symmetry
carries a disc with one positive end to such a disc.  So buildings with one disc hanging at a disc
with two positive ends are apart.

## Main results

* `KnotContact.DiscKind.IsRealisedDouble.isSizedDisc`: the sizes of discs with two positive ends.
* `KnotContact.DiscKind.IsRealisedDouble.eq_of_move`: their symmetries.
* `KnotContact.DiscKind.IsRealisedDouble.map_ne_move`: they are no discs with one positive end.
* `KnotContact.DiscKind.Count.exists_disjoint_hangingNhd_double`: buildings with one disc hanging.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T₀ : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {flip : ι → ι} {X Y X' Y' : Type} {x : X → ι} {y : Y → ι}

/-- The conormal of a knot and the fibre over the point do not meet. -/
theorem LinkCoordinates.disjoint (S : LinkCoordinates K p) :
    Disjoint (conormalCone K) (fibreCone p) :=
  disjoint_left.2 fun _ ⟨_, s, hs, _⟩ hx => S.ne s (hs.trans hx.1)

namespace DiscKind

section

variable {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {back : HalfMap → HalfMap}
  (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y)
include h𝒟

/-- **The size of a disc** with two positive ends. -/
theorem IsRealisedDouble.isSizedDisc (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (D : 𝒟.Disc) :
    IsSizedDisc 𝒯 T L R V (back (𝒟.map D)) (V.size (x (𝒟.top D).1) -
      (∑ i, V.size (y (𝒟.chord D i)) + V.size (flip (x (𝒟.top D).2)))) := by
  obtain ⟨u, hu, hdisc, -⟩ := h𝒟.exists_isDoubleDisc D
  have h1 := hdisc.2.1.size_pos h hT fun hk => ?_
  · rw [Fin.sum_univ_castSucc] at h1
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at h1
    refine ⟨hT, h1, _, _, _, _, u, hdisc.2.1, ?_, hu⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  · have : IsEmpty (Fin (𝒟.arity D)) := ⟨fun i => by have := i.isLt; simp at hk; lia⟩
    rw [Fin.sum_univ_castSucc, Fintype.sum_empty, zero_add]
    exact hdisc.2.2.action_neg.trans (h𝒟.action_pos.1 _)

/-- **Symmetries between discs** with two positive ends keep them and carry punctures to
punctures. -/
theorem IsRealisedDouble.eq_of_move (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {D E : 𝒟.Disc}
    {g : SL(2, ℝ)} {s : ℝˣ} (hs : s ∈ 𝒟.scalings)
    (hDE : back (𝒟.map E) = (back (𝒟.map D)).move g s) :
    g 1 0 = 0 ∧ (g : GL (Fin 2) ℝ) • ((second E : ℝ) : OnePoint ℝ) = second D ∧
      (D = E → ∀ j, (g : GL (Fin 2) ℝ) • ((𝒟.puncture D j : ℝ) : OnePoint ℝ) =
        𝒟.puncture D j) := by
  obtain ⟨hs0, hsT⟩ := h𝒟.hasScalings.isSame_scale hs
  obtain ⟨u, hu, hdisc, -⟩ := h𝒟.exists_isDoubleDisc D
  obtain ⟨u', hu', hdisc', -⟩ := h𝒟.exists_isDoubleDisc E
  obtain ⟨hg, -, -, h1, h2⟩ := hdisc.eq_of_move h hT S.disjoint (h𝒟.action_pos.1 _) hs0
    (hsT.symm.isDoubleDisc hdisc') (g := g) fun z => by
      rw [← hu', hDE, scaleFibre, ← hu]
      rfl
  refine ⟨hg, h1 ▸ smul_coe_of_eq_zero hg _, ?_⟩
  rintro rfl j
  have h3 : 𝒟.puncture D j = (𝒟.puncture D j - g 0 0 * g 0 1) / g 0 0 ^ 2 :=
    congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj h2).2)) j
  exact (congrArg _ (congrArg _ h3)).trans (smul_coe_of_eq_zero hg _)

/-- **A disc with one positive end** is not carried to a disc with two positive ends. -/
theorem IsRealisedDouble.map_ne_move {𝒟₀ : DiscKind X' Y'} {back₀ : HalfMap → HalfMap}
    {x' : X' → ι} {y' : Y' → ι} (h𝒟₀ : 𝒟₀.IsRealised back₀ T₀ L R V F κ x' y')
    (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ) (h : IsSetting 𝒯 L R V) (hT₀ : T₀ ∈ 𝒯)
    (hTT₀ : T.IsSame T₀) (D : 𝒟.Disc) (E : 𝒟₀.Disc) (g : SL(2, ℝ)) {s : ℝ} (hs : 0 < s) :
    back (𝒟.map D) ≠ (back₀ (𝒟₀.map E)).move g s := fun hDE => by
  have hsT := (h𝒟₀.isSame_scale (s := Units.mk0 s hs.ne') (by simpa [hS₀])).2
  obtain ⟨hb, u, hu, hdisc, -⟩ := h𝒟₀.exists_isEndDisc E
  obtain ⟨u', hu', hdisc', -⟩ := h𝒟.exists_isDoubleDisc D
  have hend := (hTT₀.trans hsT.symm).isEndDisc hdisc'.2.1
  have huu' (z : ℍ) : u' z = scaleFibre s (u ↑(g • z)) := by
    rw [← hu', hDE, scaleFibre, ← hu]
    rfl
  have hg := hdisc.apply_eq_zero h hT₀ (fun i => h𝒟₀.action_pos.2 _) hs hend
    (h𝒟.action_pos.1 _) huu'
  obtain ⟨ha, hga⟩ := coe_smul_eq hg
  have h1 := (IsEndDisc.unique h (.refl _) (fun i j hij => (div_lt_div_iff_of_pos_right ha).2
    (sub_lt_sub_right (hb hij) _)) hdisc'.1 (hdisc.comp_affine h hT₀ ha _ hs) hend fun z =>
      ((huu' z).trans (by rw [hga])).symm).2
  have h2 : ∀ i, 0 < V.action ((Fin.snoc (fun i => y (𝒟.chord D i)) (flip (x (𝒟.top D).2)) :
      Fin (𝒟.arity D + 1) → ι) i) := by
    have h3 (t : Σ k, (Fin k → ℝ) × (Fin k → ι)) (ht : t = ⟨𝒟₀.arity E, fun i =>
        (𝒟₀.puncture E i - g 0 0 * g 0 1) / g 0 0 ^ 2, fun i => y' (𝒟₀.chord E i)⟩) :
        ∀ i, 0 < V.action (t.2.2 i) := by
      subst ht
      exact fun i => h𝒟₀.action_pos.2 _
    exact h3 _ h1
  exact (h2 (Fin.last _)).not_gt hdisc'.2.2.action_neg

end

/-- **Discs with two positive ends** and one word have one size, and so have their limits of two
levels. -/
theorem IsRealisedDouble.hasSize {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ}
    (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    {a : X × X} {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → Y} {m : ℤ}
    (hlim : ∀ (b : ℕ → Fin k → ℝ) (b' : ℕ → ℝ) (u : ℕ → ℂ → Phase),
      (∀ n, IsDoubleDisc K p T L R V (b n) (b' n) (x a.1) (fun i => y (e i)) (flip (x a.2)) (u n)) →
        Nonempty (StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin _ → ℝ)) u
          (x a.1) (Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι))) :
    HasSize 𝒯 T L R V (𝒟.maps a (alternatingWord β e) m) (V.size (x a.1) - (toAdd
      (wordDegree (fun b => V.size (y b)) (alternatingWord β e)) + V.size (flip (x a.2)))) := by
  have h1 := hasSize_of_nonempty_starLimit (A := 𝒟.maps a (alternatingWord β e) m) h hT
    (c := x a.1) (e := (Fin.snoc (fun i => y (e i)) (flip (x a.2)) : Fin (k + 1) → ι))
    (P := fun b u => ∃ q q', b = Fin.snoc q q' ∧
      IsDoubleDisc K p T L R V q q' (x a.1) (fun i => y (e i)) (flip (x a.2)) u)
    (fun _ _ ⟨_, _, hb, hu⟩ => hb ▸ hu.2.1) (fun v hv => ?_) fun b u hu => ?_
  · rw [Fin.sum_univ_castSucc] at h1
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, toAdd_wordDegree_alternatingWord] using h1
  · obtain ⟨b, b', u, -, hu, hvu, -⟩ := h𝒟.mem_maps_iff.1 hv
    exact ⟨_, u, ⟨b, b', rfl, hu⟩, hvu⟩
  · choose q q' hq hu using hu
    obtain rfl := funext hq
    exact hlim q q' u hu

namespace Count

variable {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {𝒟₀ : DiscKind Y Y} {P : 𝒟.Count}
  {C₀ : 𝒟₀.Count} {a : X × X} {w : ChordWord Y} {m : ℤ} (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
  (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y) (hT₀ : T₀ ∈ 𝒯)
  (h𝒟₀ : 𝒟₀.IsRealised id T₀ L R V F κ y y) (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
  (hlow : 𝒟.scalings = Units.posSubgroup ℝ ∧ T.IsSame T₀ ∨ 𝒟.scalings = ⊥ ∧ ∃ r > 0,
    ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T₀.acs z ∧ T.weight z = T₀.weight z)
  (hne₀ : ∀ D, 𝒟₀.IsRigid D → 𝒟₀.arity D = 1 → ∀ i, y (𝒟₀.chord D i) ≠ y (𝒟₀.top D))
include h hT h𝒟 hT₀ h𝒟₀ hS₀ hlow hne₀

/-- A building with one disc hanging at a disc with two positive ends. -/
theorem Hanging.isBuildingOf_double (t : P.Hanging C₀ a w m) :
    IsBuildingOf 𝒯 T L R V 𝒟.scalings (V.size (x a.1) -
        (toAdd (wordDegree (fun b => V.size (y b)) w) + V.size (flip (x a.2))))
      (fun _ => 𝒟.scalings)
      (fun ε => {c | c ∈ 𝒟₀.scalings ∧ (𝒟.scalings = ⊥ → ε⁻¹ < (c : ℝ))}) T T₀
      (𝒟.map (P.disc t.1.1)) (fun _ : Unit => 𝒟₀.map (C₀.disc t.1.2.2))
      fun _ => ((𝒟.puncture (P.disc t.1.1) t.1.2.1 : ℝ) : OnePoint ℝ) := by
  refine isBuildingOf_hanging h𝒟.hasScalings h𝒟₀.hasScalings hS₀ hlow
    (h𝒟.isSizedDisc h.toIsSetting hT _)
    (h𝒟₀.isSizedDisc h.toIsSetting hT₀ _ (hne₀ _ (C₀.isRigid _))) _ ?_
  rw [P.top_eq]
  linear_combination t.toAdd_wordDegree (deg := fun b => V.size (y b))

/-- **Buildings with one disc hanging** at a disc with two positive ends are apart. -/
theorem exists_disjoint_hangingNhd_double (hA : HasSize 𝒯 T L R V (𝒟.maps a w m) (V.size (x a.1) -
      (toAdd (wordDegree (fun b => V.size (y b)) w) + V.size (flip (x a.2)))))
    {t t' : P.Hanging C₀ a w m} (htt' : t ≠ t') :
    ∃ ε > 0, Disjoint (hangingNhd t ε) (hangingNhd t' ε) := by
  refine exists_disjoint_of_isBuildingOf hA h𝒟.hasScalings hS₀
    (fun t => t.isBuildingOf_double h hT h𝒟 hT₀ h𝒟₀ hS₀ hlow hne₀) (fun D E g s hG hs hD => ?_)
    (fun D => ?_) (fun D g s hs hD => (h𝒟.eq_of_move h.toIsSetting hT hs hD).2.2 rfl) htt'
  · exact absurd hD (h𝒟.map_ne_move h𝒟₀ hS₀ h.toIsSetting hT₀
      (hlow.resolve_right fun h1 => hG h1.1).2 D E g hs)
  · obtain ⟨u, -, hu, -⟩ := h𝒟.exists_isDoubleDisc D
    exact fun i j hij => Fin.castSucc_injective _ (hu.1.injective (by simpa using hij))

end Count

end DiscKind

end KnotContact

end
