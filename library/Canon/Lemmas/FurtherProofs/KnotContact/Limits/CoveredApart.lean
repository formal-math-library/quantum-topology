/-
Buildings with discs at all punctures of an upper disc are apart.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.HangingApart

/-!
# Buildings with discs at all punctures are apart

A disc of the upper end of a cobordism with discs of the cobordism at all punctures is a building
whose central disc is seen where covectors are long.  So it is apart from buildings whose discs are
seen elsewhere, and from the other buildings of this kind.

## Main results

* `KnotContact.Compactness.HasSize.exists_disjoint_of_lt`: buildings seen at different scalings.
* `KnotContact.DiscKind.Count.exists_disjoint_of_isBuildingOf_covered`: buildings with discs at all
  punctures are apart.
* `KnotContact.DiscKind.Count.Covered.isBuildingOf`,
  `KnotContact.DiscKind.Count.exists_disjoint_coveredNhd`: discs of a setting.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups OnePoint
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

namespace Compactness

/-- Small scalings are not of the order of those that are at least one. -/
theorem not_tendsto_div {ε c c' : ℕ → ℝ} {s : ℝ} (hs : 0 < s) (hε : Tendsto ε atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, 1 ≤ c n) (hc' : ∀ n, 0 < c' n ∧ c' n < ε n) :
    ¬ Tendsto (fun n => c' n / c n) atTop (𝓝 s) := fun h => by
  refine hs.not_ge (le_of_tendsto_of_tendsto h hε ?_)
  filter_upwards [hc] with n hn using (div_le_self (hc' n).1.le hn).trans (hc' n).2.le

/-- **Buildings seen at different scalings** are apart: the central disc of one is seen where
covectors are long, and no disc of the other one is. -/
theorem HasSize.exists_disjoint_of_lt {ι : Type*} {𝒯 : Set Target} {T T₀ T₁ T₀' T₁' : Target}
    {L : Set Phase} {R : ℝ} {V : Cylinders ι} {G : Subgroup ℝˣ} {A : Set HalfMap} {d d' : ℝ ×ₗ ℤ}
    (hA : HasSize 𝒯 T L R V A d) {κ κ' : Type} [Fintype κ] [Fintype κ'] {S S' P P' : ℝ → Set ℝˣ}
    {D D' : HalfMap} {E : κ → HalfMap} {E' : κ' → HalfMap} {x y : κ → OnePoint ℝ}
    {x' y' : κ' → OnePoint ℝ} (hD : IsBuildingOf 𝒯 T L R V G d S S' T₀ T₁ D E x)
    (hD' : IsBuildingOf 𝒯 T L R V G d' P P' T₀' T₁' D' E' x')
    (hS : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ c ∈ S ε ∪ S' ε, (1 : ℝ) ≤ c)
    (hP : ∀ ε > 0, ∀ c ∈ P ε, (c : ℝ) < ε) : ∃ ε > 0, Disjoint
      (buildingNhd (S ε) (S' ε) A D E x y ε : Set (MapModuli G A))
        (buildingNhd (P ε) (P' ε) A D' E' x' y' ε) := by
  by_contra! hne
  obtain ⟨σ, g, s, -, H⟩ := exists_eq_of_nonempty hA.exists_bound hD hD' fun ε hε =>
    not_disjoint_iff_nonempty_inter.1 (hne ε hε)
  obtain ⟨hs, -, ⟨ε, c, c', hε, hε', hc, hlim⟩, -⟩ := H none
  refine not_tendsto_div hs hε' ?_ (fun n => ⟨(hD'.leadsTo.1 ε c' hε hε' fun n => (hc n).2).1 n,
    hP _ (hε n) _ (hc n).2⟩) hlim
  filter_upwards [hε'.eventually_le_const one_pos] with n hn
  refine hS _ ⟨hε n, hn⟩ _ ?_
  have h1 := (hc n).1
  cases hσ : σ none <;> rw [hσ] at h1
  exacts [.inl h1, .inr h1]

/-- A disc that is seen where covectors are long, with discs at its punctures. -/
theorem isBuildingOf_covered {ι : Type*} {𝒯 : Set Target} {T T₁ : Target} {L : Set Phase} {R : ℝ}
    {V : Cylinders ι} {G G₁ : Subgroup ℝˣ} (hG : T.HasScalings G) (hS : G = ⊥)
    (hG₁ : T₁.HasScalings G₁) (hS₁ : G₁ = Units.posSubgroup ℝ)
    (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
    {m : ℕ} {D : HalfMap} {E : Fin m → HalfMap} {d d₀ : ℝ ×ₗ ℤ} {d₁ : Fin m → ℝ ×ₗ ℤ}
    (hD : IsSizedDisc 𝒯 T₁ L R V D d₀) (hE : ∀ j, IsSizedDisc 𝒯 T L R V (E j) (d₁ j))
    {q : Fin m → ℝ} (hq : Function.Injective q) (hd : d₀ + ∑ j, d₁ j = d) :
    IsBuildingOf 𝒯 T L R V G d (fun ε => {c | c ∈ G₁ ∧ (c : ℝ) < ε}) (fun _ => G) T₁ T D E
      fun j => (q j : OnePoint ℝ) where
  injective := OnePoint.coe_injective.comp hq
  leadsTo := by
    obtain ⟨r, hr⟩ := htop
    refine ⟨Target.leadsTo_of_ge (fun c hc => ?_) hr fun ε _ c hc =>
      ⟨(hG₁.isSame_scale hc.1).1, hc.2⟩, hG.leadsTo⟩
    simpa using (hG₁.isSame_scale (s := Units.mk0 c⁻¹ (inv_pos.2 hc).ne') (by simpa [hS₁])).2
  mul_mem ε r hr := by
    rw [hS, Subgroup.mem_bot] at hr
    simp [hr]
  exists_size := ⟨d₀, d₁, hD, hE, hd⟩

end Compactness

open Compactness

namespace DiscKind.Count

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T₁ : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {back : HalfMap → HalfMap} {C : 𝒟.Count}
  {w : ChordWord Y} {m : ℤ}

/-- Buildings with discs at all punctures of an upper disc are apart if the symmetries of this disc
keep its punctures. -/
theorem exists_disjoint_of_isBuildingOf_covered {X' : Type} {𝒟₁ : DiscKind X' X}
    {𝒟' : DiscKind X' Y} {C₁ : 𝒟₁.Count} {a : X'} {d : ℝ ×ₗ ℤ} (hback : Function.Injective back)
    (hmove : ∀ g c u, back (HalfMap.move g c u) = HalfMap.move g c (back u))
    (hA : HasSize 𝒯 T L R V (𝒟'.maps a w m) d) (hG : T.HasScalings 𝒟.scalings)
    (hS : 𝒟.scalings = ⊥) (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
    (hb : ∀ t : C₁.Covered C a w m, IsBuildingOf 𝒯 T L R V 𝒟'.scalings d
      (fun ε => {c | c ∈ 𝒟₁.scalings ∧ (c : ℝ) < ε}) (fun _ => 𝒟.scalings) T₁ T
      (back (𝒟₁.map (C₁.disc t.1.1))) (fun j => 𝒟.map (C.disc (t.1.2 j)))
      fun j => ((𝒟₁.puncture (C₁.disc t.1.1) j : ℝ) : OnePoint ℝ))
    (hpt : ∀ D (g : SL(2, ℝ)) (s : ℝˣ), s ∈ 𝒟₁.scalings →
      back (𝒟₁.map D) = (back (𝒟₁.map D)).move g s → ∀ j,
        (g : GL (Fin 2) ℝ) • ((𝒟₁.puncture D j : ℝ) : OnePoint ℝ) = 𝒟₁.puncture D j)
    {t t' : C₁.Covered C a w m} (ht : t ≠ t') : ∃ ε > 0,
      Disjoint (α := Set (𝒟'.Moduli a w m)) (coveredNhd back t ε) (coveredNhd back t' ε) := by
  by_contra! hcon
  refine ht ?_
  obtain ⟨σ, g, s, hσ, hall⟩ := exists_eq_of_nonempty hA.exists_bound (hb t) (hb t')
    (y := fun _ => ∞) (y' := fun _ => ∞)
    fun ε hε => not_disjoint_iff_nonempty_inter.1 (hcon ε hε)
  have hinj := (hb t).injective
  obtain ⟨⟨i, l⟩, hw⟩ := t
  obtain ⟨⟨i', l'⟩, hw'⟩ := t'
  obtain ⟨hs, hD, ⟨ε, c, c', hε, hε', hc, hlim⟩, hpl⟩ := hall none
  -- the upper discs
  have h0 : σ none = none := by
    by_contra h0
    obtain ⟨j, h0⟩ := Option.ne_none_iff_exists'.1 h0
    rw [h0] at hc
    refine not_tendsto_div hs hε' (.of_forall fun n => ?_)
      (fun n => ⟨by simpa [hS₁] using (hc n).2.1, (hc n).2.2⟩) hlim
    have h1 : c n = 1 := Subgroup.mem_bot.1 (hS ▸ (hc n).1)
    rw [h1, Units.val_one]
  rw [h0] at hD
  have hmem : Units.mk0 _ hs.ne' ∈ 𝒟₁.scalings := by simpa [hS₁]
  obtain rfl := C₁.injective i i' ⟨g none, _, hmem, (hback (hD.trans (hmove _ _ _).symm)).symm⟩
  -- the lower discs
  obtain rfl : l = l' := funext fun j => by
    obtain ⟨j', h1⟩ := Option.ne_none_iff_exists'.1 fun h1 : σ (some j) = none =>
      Option.some_ne_none j (hσ (h1.trans h0.symm))
    obtain ⟨hs, hE, ⟨ε, c, c', -, -, hc, hlim⟩, -⟩ := hall (some j)
    have h2 := hpl (some j) (Option.some_ne_none j) (.inl rfl) (.inl h0)
    rw [h0, h1] at h2
    rw [h1] at hE hc
    obtain rfl := hinj (h2.symm.trans (hpt _ _ _ hmem hD j))
    exact C.injective _ _ ⟨g (some j'), _, hG.mk0_mem hc hs hlim, hE.symm⟩
  rfl

variable {𝒟₁ : DiscKind X X} {C₁ : 𝒟₁.Count} {a : X} (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
  (h𝒟 : 𝒟.IsRealised id T L R V F κ x y) (hS : 𝒟.scalings = ⊥) (hT₁ : T₁ ∈ 𝒯)
  (h𝒟₁ : 𝒟₁.IsRealised back T₁ L R V F κ x x) (hS₁ : 𝒟₁.scalings = Units.posSubgroup ℝ)
  (htop : ∃ r, ∀ z ∈ punctured, r ≤ ‖z.2‖ → T.acs z = T₁.acs z ∧ T.weight z = T₁.weight z)
  (hne : ∀ D, 𝒟.IsRigid D → 𝒟.arity D = 1 → ∀ i, y (𝒟.chord D i) ≠ x (𝒟.top D))
  (hne₁ : ∀ D, 𝒟₁.IsRigid D → 𝒟₁.arity D = 1 → ∀ i, x (𝒟₁.chord D i) ≠ x (𝒟₁.top D))
include h hT h𝒟 hS hT₁ h𝒟₁ hS₁ htop hne hne₁

/-- A building of counted discs with discs at all punctures of an upper disc. -/
theorem Covered.isBuildingOf (t : C₁.Covered C a w m) :
    IsBuildingOf 𝒯 T L R V 𝒟.scalings
      (V.size (x a) - toAdd (wordDegree (fun b => V.size (y b)) w))
      (fun ε => {c | c ∈ 𝒟₁.scalings ∧ (c : ℝ) < ε}) (fun _ => 𝒟.scalings) T₁ T
      (back (𝒟₁.map (C₁.disc t.1.1))) (fun j => 𝒟.map (C.disc (t.1.2 j)))
      fun j => ((𝒟₁.puncture (C₁.disc t.1.1) j : ℝ) : OnePoint ℝ) := by
  refine isBuildingOf_covered h𝒟.hasScalings hS h𝒟₁.hasScalings hS₁ htop
    (h𝒟₁.isSizedDisc h.toIsSetting hT₁ _ (hne₁ _ (C₁.isRigid _)))
    (fun j => h𝒟.isSizedDisc h.toIsSetting hT _ (hne _ (C.isRigid _)))
    (h𝒟₁.exists_isEndDisc _).1.injective ?_
  rw [t.toAdd_wordDegree, C₁.top_eq]
  simp [C.top_eq]

/-- **Buildings with discs at all punctures are apart.** -/
theorem exists_disjoint_coveredNhd (hback : Function.Injective back)
    (hA : HasSize 𝒯 T L R V (𝒟.maps a w m)
      (V.size (x a) - toAdd (wordDegree (fun b => V.size (y b)) w)))
    {t t' : C₁.Covered C a w m} (ht : t ≠ t') :
    ∃ ε > 0, Disjoint (α := Set (𝒟.Moduli a w m)) (coveredNhd back t ε) (coveredNhd back t' ε) :=
  exists_disjoint_of_isBuildingOf_covered hback h𝒟₁.back_move hA h𝒟.hasScalings hS hS₁
    (fun t => t.isBuildingOf h hT h𝒟 hS hT₁ h𝒟₁ hS₁ htop hne hne₁)
    (fun _ _ _ hs hD => h𝒟₁.smul_puncture h.toIsSetting hT₁ hs hD) ht

end DiscKind.Count

end KnotContact

end
