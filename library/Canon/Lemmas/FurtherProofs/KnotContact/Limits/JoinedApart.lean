/-
Buildings of a cobordism with two positive punctures are apart.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.JoinedDegrees
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.CoveredApart
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.LeibnizApart

/-!
# Buildings of a cobordism with two positive punctures

The discs of a cobordism with two positive punctures run to buildings with discs of the cobordism at
all negative punctures of a disc of the upper end, and to buildings with discs of the cobordism on
top at both positive punctures of a disc of the lower end.  Different buildings of one sort are
apart.

## Main results

* `KnotContact.DiscKind.Count.Covered.isBuildingOf_double`,
  `KnotContact.DiscKind.Count.exists_disjoint_coveredNhd_double`: discs at all negative punctures.
* `KnotContact.DiscKind.Count.Joined.isBuildingOf`,
  `KnotContact.DiscKind.Count.exists_disjoint_joinedNhd`: discs on top.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.DiscKind.Count

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T' : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {flip : ι → ι} {X Y : Type} {x : X → ι} {y : Y → ι} {back : HalfMap → HalfMap} {𝒟 : DiscKind X Y}
  {𝒟' : DiscKind (X × X) Y} {C : 𝒟.Count} {a : X × X} {w : ChordWord Y} {m : ℤ}
  (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯) (hf : IsFlip V F flip)
  (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) (hS : 𝒟.scalings = ⊥) (hS' : 𝒟'.scalings = ⊥)
  (hne : ∀ D, 𝒟.IsRigid D → 𝒟.arity D = 1 → ∀ i, y (𝒟.chord D i) ≠ x (𝒟.top D)) (hT' : T' ∈ 𝒯)

section

variable {𝒟₁ : DiscKind (X × X) X} {second : 𝒟₁.Disc → ℝ} {P : 𝒟₁.Count}
  (h𝒟₁ : 𝒟₁.IsRealisedDouble second back T' L R V F flip x x)
  (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
  (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T'.acs z ∧ T.weight z = T'.weight z)
include h hT h𝒟 hS hS' hne hT' h𝒟₁ hS₁ htop

/-- A building of counted discs with discs at all negative punctures of an upper disc with two
positive punctures. -/
theorem Covered.isBuildingOf_double (t : P.Covered C a w m) :
    IsBuildingOf 𝒯 T L R V 𝒟'.scalings (V.size (x a.1) -
        (toAdd (wordDegree (fun b => V.size (y b)) w) + V.size (flip (x a.2))))
      (fun ε => {c | c ∈ 𝒟₁.scalings ∧ (c : ℝ) < ε}) (fun _ => 𝒟.scalings) T' T
      (back (𝒟₁.map (P.disc t.1.1))) (fun j => 𝒟.map (C.disc (t.1.2 j)))
      fun j => ((𝒟₁.puncture (P.disc t.1.1) j : ℝ) : OnePoint ℝ) := by
  rw [hS', ← hS]
  refine isBuildingOf_covered h𝒟.hasScalings hS h𝒟₁.hasScalings hS₁ htop
    (h𝒟₁.isSizedDisc h.toIsSetting hT' _)
    (fun j => h𝒟.isSizedDisc h.toIsSetting hT _ (hne _ (C.isRigid _))) ?_ ?_
  · obtain ⟨u, -, hu, -⟩ := h𝒟₁.exists_isDoubleDisc (P.disc t.1.1)
    exact fun i j hij => Fin.castSucc_injective _ (hu.1.injective (by simpa using hij))
  · rw [t.toAdd_wordDegree, P.top_eq]
    simp only [C.top_eq, Finset.sum_sub_distrib]
    abel

/-- **Buildings with discs at all negative punctures** of an upper disc with two positive punctures
are apart. -/
theorem exists_disjoint_coveredNhd_double (hback : Function.Injective back)
    (hA : HasSize 𝒯 T L R V (𝒟'.maps a w m) (V.size (x a.1) -
      (toAdd (wordDegree (fun b => V.size (y b)) w) + V.size (flip (x a.2)))))
    {t t' : P.Covered C a w m} (ht : t ≠ t') : ∃ ε > 0, Disjoint
      (α := Set (𝒟'.Moduli a w m)) (coveredNhd back t ε) (coveredNhd back t' ε) :=
  exists_disjoint_of_isBuildingOf_covered hback h𝒟₁.back_move hA h𝒟.hasScalings hS hS₁
    (fun t => t.isBuildingOf_double h hT h𝒟 hS hS' hne hT' h𝒟₁ hS₁ htop)
    (fun _ _ _ hs hD => (h𝒟₁.eq_of_move h.toIsSetting hT' hs hD).2.2 rfl) ht

end

variable {𝒟₀ : DiscKind (Y × Y) Y} {second : 𝒟₀.Disc → ℝ} {P : 𝒟₀.Count}
  (h𝒟₀ : 𝒟₀.IsRealisedDouble second id T' L R V F flip y y)
  (hS₀ : 𝒟₀.scalings = Units.posSubgroup ℝ)
  (hlow : ∃ r > 0, ∀ z ∈ punctured, ‖z.2‖ ≤ r → T.acs z = T'.acs z ∧ T.weight z = T'.weight z)
include h hT hf h𝒟 hS' hne hT' h𝒟₀ hS₀ hlow

/-- A building of counted discs with discs on top at both positive punctures. -/
theorem Joined.isBuildingOf (t : Joined C P a w m) :
    IsBuildingOf 𝒯 T L R V 𝒟'.scalings (V.size (x a.1) -
        (toAdd (wordDegree (fun b => V.size (y b)) w) + V.size (flip (x a.2))))
      (fun ε => {c | c ∈ 𝒟₀.scalings ∧ ε⁻¹ < (c : ℝ)}) (fun _ => 𝒟.scalings) T' T
      (𝒟₀.map (P.disc t.1.centre)) ![𝒟.map (C.disc t.1.left), 𝒟.map (C.disc t.1.right)]
      ![∞, ((second (P.disc t.1.centre) : ℝ) : OnePoint ℝ)] where
  injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  leadsTo := by
    obtain ⟨r, hr, h1⟩ := hlow
    refine ⟨Target.leadsTo_of_le (fun c hc => ?_) hr h1 fun _ _ _ hc => hc.2,
      h𝒟.hasScalings.leadsTo⟩
    simpa using (h𝒟₀.hasScalings.isSame_scale
      (s := Units.mk0 c⁻¹ (inv_pos.2 hc).ne') (by simpa [hS₀])).2
  mul_mem ε r hr := by
    rw [hS', Subgroup.mem_bot] at hr
    simp [hr]
  exists_size := by
    have hE (D) (hD : 𝒟.IsRigid D) := h𝒟.isSizedDisc h.toIsSetting hT D (hne D hD)
    refine ⟨_, ![_, _], h𝒟₀.isSizedDisc h.toIsSetting hT' (P.disc t.1.centre),
      Fin.forall_fin_two.2 ⟨hE _ (C.isRigid t.1.left), hE _ (C.isRigid t.1.right)⟩, ?_⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C.top_eq]
    linear_combination t.toAdd_wordDegree (deg := fun b => V.size (y b)) +
      V.size_add_flip hf.action_flip (x a.2) -
        V.size_add_flip hf.action_flip (y (𝒟₀.top (P.disc t.1.centre)).2)

include hS in
/-- **Buildings with discs on top** at both positive punctures are apart. -/
theorem exists_disjoint_joinedNhd
    (hA : HasSize 𝒯 T L R V (𝒟'.maps a w m) (V.size (x a.1) -
      (toAdd (wordDegree (fun b => V.size (y b)) w) + V.size (flip (x a.2)))))
    {t t' : Joined C P a w m} (ht : t ≠ t') : ∃ ε > 0, Disjoint
      (α := Set (𝒟'.Moduli a w m)) (joinedNhd second t ε) (joinedNhd second t' ε) := by
  by_contra! hcon
  refine ht ?_
  have hb (t : Joined C P a w m) := t.isBuildingOf h hT hf h𝒟 hS' hne hT' h𝒟₀ hS₀ hlow
  obtain ⟨σ, g, s, hσ, hall⟩ := exists_eq_of_nonempty hA.exists_bound (hb t) (hb t')
    fun ε hε => not_disjoint_iff_nonempty_inter.1 (hcon ε hε)
  have hinj := (hb t).injective
  obtain ⟨⟨i₁, i₂, j₁, j₂, l, h₁, h₂⟩, hw⟩ := t
  obtain ⟨⟨i₁', i₂', j₁', j₂', l', h₁', h₂'⟩, hw'⟩ := t'
  obtain ⟨hs, hD, ⟨ε, c, c', hε, hε', hc, hlim⟩, hpl⟩ := hall none
  -- the central discs
  have h0 : σ none = none := by
    by_contra h0
    obtain ⟨j, h0⟩ := Option.ne_none_iff_exists'.1 h0
    rw [h0] at hc
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun n => ?_)
      (tendsto_nhdsWithin_iff.2 ⟨hε', .of_forall hε⟩).inv_tendsto_nhdsGT_zero) _ hlim
    have h1 : c n = 1 := Subgroup.mem_bot.1 (hS ▸ (hc n).1)
    rw [h1, Units.val_one, div_one]
    exact (hc n).2.2.le
  rw [h0] at hD
  have hmem : Units.mk0 _ hs.ne' ∈ 𝒟₀.scalings := by simpa [hS₀]
  obtain ⟨h3, h4, -⟩ := h𝒟₀.eq_of_move h.toIsSetting hT' hmem hD
  -- the discs on top
  have h5 (i : Fin 2) : σ (some i) = some i := by
    obtain ⟨j, h1⟩ := Option.ne_none_iff_exists'.1 fun h1 : σ (some i) = none =>
      Option.some_ne_none i (hσ (h1.trans h0.symm))
    have h2 := hpl (some i) (Option.some_ne_none i) (.inl rfl) (.inl h0)
    rw [h0, h1] at h2
    rw [h1, hinj (h2.symm.trans _)]
    revert i
    exact Fin.forall_fin_two.2 ⟨fun _ _ => OnePoint.smul_infty_eq_self_iff.2 h3, fun _ _ => h4⟩
  have h6 (i : Fin 2) := hall (some i)
  simp only [h5, Fin.forall_fin_two] at h6
  obtain ⟨⟨hs₁, h₁, ⟨_, _, _, -, -, hc₁, hlim₁⟩, -⟩, hs₂, h₂, ⟨_, _, _, -, -, hc₂, hlim₂⟩, -⟩ := h6
  obtain rfl := C.injective i₁ i₁' ⟨_, _, h𝒟.hasScalings.mk0_mem hc₁ hs₁ hlim₁, h₁.symm⟩
  obtain rfl := C.injective i₂ i₂' ⟨_, _, h𝒟.hasScalings.mk0_mem hc₂ hs₂ hlim₂, h₂.symm⟩
  obtain rfl : j₁ = j₁' := Fin.ext (by lia)
  obtain rfl : j₂ = j₂' := Fin.ext (by lia)
  obtain rfl := P.injective l l' ⟨_, _, hmem, hD.symm⟩
  rfl

end KnotContact.DiscKind.Count

end
