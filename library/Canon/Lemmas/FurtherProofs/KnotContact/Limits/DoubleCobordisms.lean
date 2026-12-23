/-
Limits of the discs of a cobordism with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoHeadedCobordism
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.ChainSize
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Cobordisms
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleCovered
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleLinks
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Joined
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.JoinedApart

/-!
# Limits of the discs of a cobordism with two positive punctures

Take discs of a cobordism with two positive punctures, both at chords of lowest degree, with one
word and one parameter.  They have limits, or they run to one of three sorts of buildings.  A disc
of the lower end hangs at one puncture, or discs of the cobordism hang at all negative punctures of
a disc of the upper end, or there is a disc of the lower end with discs of the cobordism on top at
its two positive punctures.  Limits are unique, and such buildings are apart.

## Main definition

* `KnotContact.DiscKind.Count.productNhd`: the maps near a building.

## Main results

* `KnotContact.Cobordism.IsGenericProduct.tendsto_or`: compactness.
* `KnotContact.Cobordism.IsGenericProduct.t2Space`: limits are unique.
* `KnotContact.Cobordism.IsGenericProduct.exists_notMem`,
  `KnotContact.Cobordism.IsGenericProduct.exists_disjoint`: the neighbourhoods of buildings.
-/

open Set Filter Topology
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact

open Compactness DiscKind.Count

/-- The maps near a building of a cobordism with two positive punctures; `back` carries the maps of
the upper data to the target of the cobordism, and `second` gives the second positive puncture of a
disc of the lower data. -/
def DiscKind.Count.productNhd {X Y : Type} {𝒟 : DiscKind X Y} {𝒟' : DiscKind (X × X) Y}
    {ℰ : DiscKind Y Y} {𝒟₁ : DiscKind (X × X) X} {𝒟₀ : DiscKind (Y × Y) Y} {F : 𝒟.Count}
    {G : 𝒟'.Count} {C₀ : ℰ.Count} {P₁ : 𝒟₁.Count} {P₀ : 𝒟₀.Count} {a : X × X} {w : ChordWord Y}
    {m : ℤ} (back : HalfMap → HalfMap) (second : 𝒟₀.Disc → ℝ)
    (t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m) :
    ℝ → Set (𝒟'.Moduli a w m) :=
  Sum.elim (fun t => hangingNhd t)
    (Sum.elim (fun t => coveredNhd back t) fun t => joinedNhd second t) t

namespace Cobordism.IsGenericProduct

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {F : (C.countKind M₁ M₀ τ).Count} {G : (C.countProductKind M₁ M₀ τ cocap₁).Count}
  {C₀ : (M₀.kind J₀).Count} {P₁ : (M₁.productKind cocap₁ J₁).Count}
  {P₀ : (M₀.productKind cocap₀ J₀).Count} {a : LinkChord K₁ p₁ × LinkChord K₁ p₁}
  {w : ChordWord (LinkChord K₀ p₀)} {m : ℤ} {f : Phase → ℝ} {κ R : ℝ}
  (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)

theorem isRigid_product_iff (D : (C.countProductKind M₁ M₀ τ cocap₁).Disc) :
    (C.countProductKind M₁ M₀ τ cocap₁).IsRigid D ↔
      (((C.countProductKind M₁ M₀ τ cocap₁).top D).1.degree : ℤ) +
        ((C.countProductKind M₁ M₀ τ cocap₁).top D).2.degree =
          ∑ i, (((C.countProductKind M₁ M₀ τ cocap₁).chord D i).degree : ℤ) + 0 := by
  rw [add_zero]
  exact_mod_cast Iff.rfl

include h

theorem isRigid_iff (D : (C.countKind M₁ M₀ τ).Disc) : (C.countKind M₁ M₀ τ).IsRigid D ↔
    (((C.countKind M₁ M₀ τ).top D).degree : ℤ) =
      ∑ i, (((C.countKind M₁ M₀ τ).chord D i).degree : ℤ) + 0 := by
  simp only [← h.lower_product.degree_chord, ← h.upper_product.degree_chord, add_zero]
  exact_mod_cast Iff.rfl

/-- The degree of the joint word of a building. -/
theorem degree_eq (t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m) :
    (a.1.degree + a.2.degree : ℤ) = toAdd (wordDegree (fun b => (b.degree : ℤ)) w) + 1 := by
  rcases t with t | t | t
  · simpa using t.degree_eq (degX := fun a => (a.1.degree + a.2.degree : ℤ))
      (deg := fun b => (b.degree : ℤ)) (fun D => (isRigid_product_iff D).1)
        fun D => (h.lower_product.isRigid_iff D).1
  · simpa using t.degree_eq (degX' := fun a => (a.1.degree + a.2.degree : ℤ))
      (degX := fun a => (a.degree : ℤ)) (deg := fun b => (b.degree : ℤ))
        (fun D => (h.isRigid_iff D).1)
          fun D => (CountData.IsGenericProduct.isRigid_product_iff D).1
  · simpa using t.degree_eq (degX := fun a => (a.degree : ℤ)) (deg := fun b => (b.degree : ℤ))
      (fun D => (h.isRigid_iff D).1) fun D => (CountData.IsGenericProduct.isRigid_product_iff D).1

variable (ha : a.1.IsToKnot) (ha₀ : a.1.degree = 0) (ha' : a.2.degree = 1)
include ha ha₀ ha'

/-- Discs of a cobordism with two positive punctures of lowest degree and one parameter have a limit
of two levels, or a chain of three discs as limit. -/
theorem nonempty_starLimit_or (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R) {k : ℕ}
    {e : Fin k → LinkChord K₀ p₀} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ} {u : ℕ → ℂ → Phase}
    (hu : ∀ n, IsDoubleDisc K₀ p₀ ⟨C.acs, f⟩
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) (b n) (b' n)
      (.inr (M₁.cylinder a.1)) (fun i => .inl (M₀.cylinder (e i)))
      (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) (u n))
    (hdeg : (a.1.degree + a.2.degree : ℤ) = ∑ i, ((e i).degree : ℤ) + 1) :
    Nonempty (StarLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (fun _ => ⟨C.acs, f⟩)
      (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u (.inr (M₁.cylinder a.1))
      (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _)) ∨
    ∃ s : ChainLimit (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) 2 (fun _ => ⟨C.acs, f⟩)
      (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u (.inr (M₁.cylinder a.1))
      (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _),
      0 < (cobordismCylinders C κ).action (s.chord 0) ∧
        (cobordismCylinders C κ).action (s.chord 1) < 0 ∧ ∀ i, s.chord i ∉ range Sum.inr := by
  refine hs.isFramedSetting.toIsSetting.nonempty_starLimit_or (isLagrangianCone_conormalCone K₀)
    (isLagrangianCone_fibreCone p₀) M₀.coordinates.disjoint (h.isSidedLevelDegree hs)
    (fun n => (hu n).1) (fun n => ⟨mem_cobordismTargets C f κ, (hu n).2.1⟩)
    (mul_pos hs.pos (M₁.chord a.1).length_pos) (fun n => (hu n).2.2) Fin.le_last ⟨_, rfl⟩
    (Fin.lastCases (by simp) fun i => by simp [Fin.castSucc_ne_last]) ?_
    (fun T hT m b e' w hw he => h.eq_of_isToKnot hs hT ha ha₀ hw he)
    fun T hT m b c' e' w i hw hi hc hcA he hei =>
      h.eq_of_hasSides hs hT ha' hw hi hc hcA he (by simpa using hei)
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, cylinderDegree_flip]
  simp only [cylinderDegree, Sum.elim_inl, Sum.elim_inr, h.lower_product.linkDegree_cylinder,
    h.upper_product.linkDegree_cylinder]
  linarith

/-- The sizes of the discs with the joint word of a building. -/
theorem exists_hasSize (t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m) :
    ∃ (f : Phase → ℝ) (κ R : ℝ), C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R ∧
      HasSize (cobordismTargets C f κ) ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R
        (cobordismCylinders C κ) ((C.countProductKind M₁ M₀ τ cocap₁).maps a w m)
        ((cobordismCylinders C κ).size (.inr (M₁.cylinder a.1)) -
          (toAdd (wordDegree (fun b => (cobordismCylinders C κ).size (.inl (M₀.cylinder b))) w) +
            (cobordismCylinders C κ).size
              (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))))) := by
  obtain ⟨f, κ, R, hs⟩ := h.exists_isProductSetting
  replace hs := hs R le_rfl
  have hS := hs.isFramedSetting.toIsSetting
  have hT := mem_cobordismTargets C f κ
  have h𝒟 := hs.isRealisedDouble
  have h1 := h.degree_eq t
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  rw [toAdd_wordDegree_alternatingWord] at h1
  refine ⟨f, κ, R, hs, ?_, ?_⟩
  · rintro v ⟨D, β', rfl, -, hw, rfl⟩
    rw [hw, toAdd_wordDegree_alternatingWord]
    exact h𝒟.isSizedDisc hS hT D
  · intro v
    choose b b' u A hu hvu _ using fun n => h𝒟.mem_maps_iff.1 (v n).2
    have h2 : toAdd (wordDegree (fun b => (cobordismCylinders C κ).size (.inl (M₀.cylinder b)))
        (alternatingWord β e)) + (cobordismCylinders C κ).size
          (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) =
        ∑ i, (cobordismCylinders C κ).size ((Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
          (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) :
            Fin (k + 1) → _ ⊕ _) i) := by
      simp only [toAdd_wordDegree_alternatingWord, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last]
    rw [h2]
    obtain ⟨⟨s⟩⟩ | ⟨s, -⟩ := h.nonempty_starLimit_or ha ha₀ ha' hs hu h1
    · exact ⟨s.index, s.strictMono_index, s.hasSizeBound hS hT (fun n => (hu n).2.1) hvu⟩
    · exact ⟨s.index, s.strictMono_index, s.hasSizeBound hS hT (fun n => (hu n).2.1) hvu⟩

/-- Limits of discs with the joint word of a building are unique up to symmetries. -/
theorem t2Space
    (hne : Nonempty (G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m)) :
    T2Space ((C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m) := by
  obtain ⟨t⟩ := hne
  obtain ⟨f, κ, R, hs, hA⟩ := h.exists_hasSize ha ha₀ ha' t
  exact hA.t2Space hs.isRealisedDouble.hasScalings

/-- **No disc is near a building.** -/
theorem exists_notMem (t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m)
    (q : (C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m) :
    ∃ ε > 0, ∀ᶠ q' in 𝓝 q, q' ∉ productNhd C.back KnotContact.secondPuncture t ε := by
  obtain ⟨f, κ, R, hs, hA⟩ := h.exists_hasSize ha ha₀ ha' t
  have hT := mem_cobordismTargets C f κ
  have hG := hs.isRealisedDouble.hasScalings
  have hM₀ := hs.isRealised_lower.injective.1.of_comp
  rcases t with t | t | t
  · exact hA.exists_notMem hG (t.isBuildingOf_double hs.isFramedSetting hT hs.isRealisedDouble
      (.inl (.refl _)) hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩)
        fun _ hD hk i => Sum.inl_injective.ne (CountData.cylinder_ne hM₀ hD hk i)) q
  · obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨ε, hε, hd⟩ := hA.exists_disjoint_of_lt ((hA.isSizedDisc u u.2).isBuildingOf hG)
      (t.isBuildingOf_double hs.isFramedSetting hT hs.isRealised rfl rfl
        (fun _ _ _ _ => Sum.inl_ne_inr) (.inr (.inl (.refl _))) hs.isRealisedDouble_upper rfl
          hs.exists_eq.2) (y := Empty.elim) (y' := fun _ => OnePoint.infty)
      (fun ε _ c hc => (congrArg Units.val (Subgroup.mem_bot.1 (or_self_iff.1 hc))).ge)
      fun ε _ c hc => hc.2
    exact ⟨ε, hε, mem_of_superset (buildingNhd_mem_nhds u (κ := Empty) _ _ _ _ hε) fun q hq =>
      disjoint_left.1 hd hq⟩
  · exact hA.exists_notMem hG (t.isBuildingOf hs.isFramedSetting hT (h.isFlip hs.pos)
      hs.isRealised rfl (fun _ _ _ _ => Sum.inl_ne_inr) (.inl (.refl _)) hs.isRealisedDouble_lower
        rfl hs.exists_eq.1) q

/-- **Buildings are apart.** -/
theorem exists_disjoint
    {t t' : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m} (ht : t ≠ t') :
    ∃ ε > 0, Disjoint (productNhd C.back KnotContact.secondPuncture t ε)
      (productNhd C.back KnotContact.secondPuncture t' ε) := by
  obtain ⟨f, κ, R, hs, hA⟩ := h.exists_hasSize ha ha₀ ha' t
  have hF := hs.isFramedSetting
  have hT := mem_cobordismTargets C f κ
  have hM₀ := hs.isRealised_lower.injective.1.of_comp
  have hH (t : G.Hanging C₀ a w m) := t.isBuildingOf_double hF hT hs.isRealisedDouble
    (.inl (.refl _)) hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩)
      fun _ hD hk i => Sum.inl_injective.ne (CountData.cylinder_ne hM₀ hD hk i)
  have hC (t : P₁.Covered F a w m) := t.isBuildingOf_double hF hT hs.isRealised rfl
    (𝒟' := C.countProductKind M₁ M₀ τ cocap₁) rfl (fun _ _ _ _ => Sum.inl_ne_inr)
      (.inr (.inl (.refl _))) hs.isRealisedDouble_upper rfl hs.exists_eq.2
  have hJ (t : Joined F P₀ a w m) := t.isBuildingOf hF hT (h.isFlip hs.pos) hs.isRealised
    (𝒟' := C.countProductKind M₁ M₀ τ cocap₁) rfl (fun _ _ _ _ => Sum.inl_ne_inr) (.inl (.refl _))
      hs.isRealisedDouble_lower rfl hs.exists_eq.1
  have hone (ε : ℝ) (hε : ε ∈ Ioc 0 1) (c : ℝˣ) (hc : ε⁻¹ < (c : ℝ)) : (1 : ℝ) ≤ c :=
    (one_le_inv₀ hε.1).2 hε.2 |>.trans hc.le
  have hbot (c : ℝˣ) (hc : c ∈ (⊥ : Subgroup ℝˣ)) : (1 : ℝ) ≤ c :=
    (congrArg Units.val (Subgroup.mem_bot.1 hc)).ge
  have H₁ (t : G.Hanging C₀ a w m) (t' : P₁.Covered F a w m) : ∃ ε > 0, Disjoint
      (α := Set ((C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m)) (hangingNhd t ε)
        (coveredNhd C.back t' ε) :=
    hA.exists_disjoint_of_lt (hH t) (hC t')
      (fun ε hε c hc => hc.elim (hbot c) fun hc => hone ε hε c (hc.2 rfl)) fun ε _ c hc => hc.2
  have H₂ (t : Joined F P₀ a w m) (t' : P₁.Covered F a w m) : ∃ ε > 0, Disjoint
      (α := Set ((C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m))
        (joinedNhd KnotContact.secondPuncture t ε) (coveredNhd C.back t' ε) :=
    hA.exists_disjoint_of_lt (hJ t) (hC t')
      (fun ε hε c hc => hc.elim (fun hc => hone ε hε c hc.2) (hbot c)) fun ε _ c hc => hc.2
  have H₃ (t : G.Hanging C₀ a w m) (t' : Joined F P₀ a w m) : ∃ ε > 0, Disjoint
      (α := Set ((C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m)) (hangingNhd t ε)
        (joinedNhd KnotContact.secondPuncture t' ε) := by
    by_contra! hcon
    obtain ⟨σ, -, -, hσ, -⟩ := exists_eq_of_nonempty hA.exists_bound (hH t) (hJ t')
      fun ε hε => not_disjoint_iff_nonempty_inter.1 (hcon ε hε)
    simpa using Fintype.card_le_of_injective σ hσ
  have hsymm {A B : ℝ → Set ((C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m)}
      (h : ∃ ε > 0, Disjoint (A ε) (B ε)) : ∃ ε > 0, Disjoint (B ε) (A ε) :=
    h.imp fun ε h => ⟨h.1, h.2.symm⟩
  rcases t with t | t | t <;> rcases t' with t' | t' | t'
  · exact exists_disjoint_hangingNhd_double hF hT hs.isRealisedDouble (.inl (.refl _))
      hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩)
        (fun _ hD hk i => Sum.inl_injective.ne (CountData.cylinder_ne hM₀ hD hk i)) hA
          fun h => ht (congrArg _ h)
  · exact H₁ t t'
  · exact H₃ t t'
  · exact hsymm (H₁ t' t)
  · exact exists_disjoint_coveredNhd_double hF hT hs.isRealised rfl rfl
      (fun _ _ _ _ => Sum.inl_ne_inr) (.inr (.inl (.refl _))) hs.isRealisedDouble_upper rfl
        hs.exists_eq.2 C.injective_back hA fun h => ht (congrArg _ (congrArg _ h))
  · exact hsymm (H₂ t' t)
  · exact hsymm (H₃ t' t)
  · exact H₂ t t'
  · exact exists_disjoint_joinedNhd hF hT (h.isFlip hs.pos) hs.isRealised rfl rfl
      (fun _ _ _ _ => Sum.inl_ne_inr) (.inl (.refl _)) hs.isRealisedDouble_lower rfl hs.exists_eq.1
        hA fun h => ht (congrArg _ (congrArg _ h))

/-- **Compactness.**  Discs of a cobordism with two positive punctures of lowest degree, one word
and one parameter have a limit, or run to a building, after passing to a subsequence. -/
theorem tendsto_or
    (hne : Nonempty (G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m))
    (v : ℕ → (C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (v ∘ k) atTop (𝓝 q)) ∨
      ∃ t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m, ∃ k : ℕ → ℕ,
        StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
          v (k n) ∈ productNhd C.back KnotContact.secondPuncture t ε := by
  obtain ⟨t⟩ := hne
  obtain ⟨f, κ, R, hs⟩ := h.exists_isProductSetting
  replace hs := hs R le_rfl
  have hF := hs.isFramedSetting
  have hS := hF.toIsSetting
  have hT := mem_cobordismTargets C f κ
  have hf := h.isFlip hs.pos
  have h𝒟' := hs.isRealisedDouble
  have h𝒟 := hs.isRealised
  have h𝒟₀ := hs.isRealised_lower
  rw [h.lower_product.exponent_eq] at h𝒟 h𝒟₀
  have hw := h.degree_eq t
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  rw [toAdd_wordDegree_alternatingWord] at hw
  obtain ⟨b, b', u, hv⟩ := h𝒟'.exists_hasDoubleDiscs v
  have hu := hv.isDoubleDisc
  have hdeg₀ (b : LinkChord K₀ p₀) :
      cylinderDegree (K₁ := K₁) (p₁ := p₁) (.inl (M₀.cylinder b)) = b.degree :=
    h.lower_product.linkDegree_cylinder b
  have hdeg₁ (b : LinkChord K₁ p₁) :
      cylinderDegree (K₀ := K₀) (p₀ := p₀) (.inr (M₁.cylinder b)) = b.degree :=
    h.upper_product.linkDegree_cylinder b
  have hp (i) (h0 : ((cobordismCylinders C κ).map i 1).1 = p₀) :
      ((cobordismCylinders C κ).map i (-1)).1 ≠ p₀ :=
    fun h1 => C.fst_map_neg_one_ne κ i (h1.trans h0.symm)
  obtain ⟨⟨s⟩⟩ | ⟨s, h0, h1, hA⟩ := h.nonempty_starLimit_or ha ha₀ ha' hs hu hw
  · obtain ⟨hlast, ⟨htop, hch, hbr⟩ | ⟨htop, hbr, hch, h2, h3⟩⟩ := h.broken_eq_or hs s
      (fun n => (hu n).2.2) ha ha₀ ha' (Fin.snoc_last _ _)
        (Fin.lastCases (by simp) fun i _ => by simp) (by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, cylinderDegree_flip, hdeg₀, hdeg₁]
          linarith)
    all_goals
      have hsum₁ : ∑ i, cylinderDegree (s.chord i) =
          ∑ i with i ≠ s.source (Fin.last k), cylinderDegree (s.chord i) - a.2.degree := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s.source (Fin.last k))),
          ← Finset.filter_ne', s.chord_source _ hlast, Fin.snoc_last, cylinderDegree_flip, hdeg₁]
        ring
      have hsum₀ (i) (hi : i ≠ s.source (Fin.last k)) : ∑ j with s.source j = i, cylinderDegree
          ((Fin.snoc (fun j => .inl (M₀.cylinder (e j))) (Sum.map flipCylinder flipCylinder
            (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _) j) =
              ∑ j with s.source j.castSucc = i, ((e j).degree : ℤ) := by
        simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc, hdeg₀,
          if_neg hi.symm, add_zero]
      have hcyl (i) (hi : i ≠ s.source (Fin.last k)) := (h.exists_cylinder_eq hs.pos _).1
        (s.action_chord_pos_of_ne (fun n => (hu n).2.2) hS hi)
    · obtain hbr | ⟨i, hi, hbr, hlow, h2, h3⟩ := hbr
      · obtain ⟨q, hq⟩ := hv.exists_tendsto hF hT hp M₀.coordinates.disjoint h𝒟' s hbr htop
        exact .inl ⟨q, s.index, s.strictMono_index, hq⟩
      have := ((hcyl i hi).2 (hch i hi)).nonempty
      choose! e₁ he₁ using fun i hi => (hcyl i hi).2 (hch i hi)
      rw [hsum₁, Finset.sum_congr rfl fun i hi => by
        rw [← he₁ i (Finset.mem_filter.1 hi).2, hdeg₀]] at h2
      rw [hsum₀ i hi, ← he₁ i hi, hdeg₀] at h3
      obtain ⟨t, ht⟩ := hv.exists_hanging (degX := fun a => (a.degree : ℤ))
        (deg := fun b => (b.degree : ℤ)) hF hT hp hf h𝒟' (.inl (.refl _)) h𝒟₀ rfl
        isRigid_product_iff h.lower_product.isRigid_iff s hbr hi htop
        ⟨1, one_pos, by rwa [Target.scale_one]⟩ (fun j hj => (he₁ j hj).symm) (by linarith) h3 G C₀
      exact .inr ⟨.inl t, s.index, s.strictMono_index, ht⟩
    · have := Nonempty.intro a.1
      choose! e₁ he₁ using fun i hi => (hcyl i hi).1 (hch i)
      rw [hsum₁, Finset.sum_congr rfl fun i hi => by
        rw [← he₁ i (Finset.mem_filter.1 hi).2, hdeg₁]] at h2
      obtain ⟨t, ht⟩ := hv.exists_covered (degX := fun a => (a.degree : ℤ))
        (deg := fun b => (b.degree : ℤ)) hF hT hp hf h𝒟' h𝒟 (.inr (.inl (.refl _)))
        hs.isRealisedDouble_upper rfl (fun c T' hc => hs.tendsto_atTop h.toIsGeneric hc)
        h.isRigid_iff CountData.IsGenericProduct.isRigid_product_iff s hbr
        ⟨1, one_pos, by rwa [Target.scale_one]⟩ (fun i hi => (h3 i hi).1)
        (fun i hi => (he₁ i hi).symm) (by linarith) (fun i hi => by
          rw [add_zero, ← hsum₀ i hi, ← (h3 i hi).2, ← he₁ i hi, hdeg₁]) P₁ F
      exact .inr ⟨.inr (.inl t), s.index, s.strictMono_index, ht⟩
  · obtain ⟨hlast, ⟨htop, hmid, hlow⟩, c, c', hc, h2, h3, h4⟩ :=
      h.chain_levels hs hu s h0 h1 hA (by exact_mod_cast hw.le)
    obtain ⟨t, ht⟩ := hv.exists_joined (degX := fun a => (a.degree : ℤ))
      (deg := fun b => (b.degree : ℤ)) hF hT hf h𝒟' h𝒟 (.inl (.refl _)) hs.isRealisedDouble_lower
      rfl (fun c T' hc => hs.tendsto_zero h.toIsGeneric hc) h.isRigid_iff
      CountData.IsGenericProduct.isRigid_product_iff s htop ⟨1, one_pos, by rwa [Target.scale_one]⟩
      hlow (c := (c, c')) hc hlast (by simpa using h2) h3 (by simpa using h4) F P₀
    exact .inr ⟨.inr (.inr t), s.index, s.strictMono_index, ht⟩

end Cobordism.IsGenericProduct

end KnotContact

end
