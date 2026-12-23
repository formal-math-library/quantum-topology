/-
The discs of a cobordism and of its ends with two positive punctures in one setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleLinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleNames

/-!
# Discs with two positive punctures in the setting of a cobordism

The discs of a cobordism with two positive punctures, those of its lower end, and those of its upper
end carried over by the diffeomorphism are discs of one setting of compactness.

## Main definitions

* `KnotContact.Cobordism.secondPuncture`: the second positive puncture of a disc of a cobordism.
* `KnotContact.Cobordism.IsProductSetting`: the setting.

## Main results

* `KnotContact.Cobordism.IsGeneric.isFlip`: the exchange of the ends of the cylinders.
* `KnotContact.Cobordism.IsGenericProduct.exists_isProductSetting`
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁}

/-- The second positive puncture of a disc of a cobordism. -/
def secondPuncture {W : C.ArcRule} {cap₀ : LinkChord K₀ p₀ → EndOperator}
    {cap₁ cocap₁ : LinkChord K₁ p₁ → EndOperator} (t : (C.productKind W cap₀ cap₁ cocap₁).Disc) :
    ℝ :=
  t.1.puncture (Fin.cast t.2.2.2.fst (Fin.last t.2.1))

variable {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)} {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {f : Phase → ℝ} {κ R : ℝ}

/-- The ends of the cylinders of a cobordism are exchanged. -/
theorem IsGeneric.isFlip {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
    {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} (h : C.IsGeneric M₁ M₀ τ)
    (hκ : 0 < κ) :
    IsFlip (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ)
      (Sum.map flipCylinder flipCylinder) where
  involutive := by rintro (i | i) <;> simp [flipCylinder]
  map_flip
    | .inl i, z, hz, h0 => M₀.isFlip.map_flip i z hz h0
    | .inr i, z, hz, h0 => congrArg (cotangentLift C.map.symm) (M₁.isFlip.map_flip i z hz h0)
  action_flip
    | .inl i => M₀.isFlip.action_flip i
    | .inr i => (congrArg (κ * ·) (M₁.isFlip.action_flip i)).trans (mul_neg _ _)
  framing_flip
    | .inl i, hi => M₀.isFlip.framing_flip i hi
    | .inr i, hi => (congrArg τ (M₁.isFlip.framing_flip i (pos_of_mul_pos_right hi hκ.le))).trans <|
      h.isPullBack.reverse _ (CountData.isExact_cylinderFraming (fun c => (h.upper.framing c).1) i)

/-- The framed chords of the upper cylinders, turned about, begin and end where the chords do. -/
theorem IsGeneric.fst_curve_flip {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
    {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} (h : C.IsGeneric M₁ M₀ τ)
    (c : LinkChord K₁ p₁) :
    ((cylinderFraming M₁ M₀ τ (.inr (.ofLinkChord c, true))).curve 0).1 = C.map.symm c.finish.1 ∧
      ((cylinderFraming M₁ M₀ τ (.inr (.ofLinkChord c, true))).curve Real.pi).1 =
        C.map.symm c.start.1 := by
  have h1 : cylinderFraming M₁ M₀ τ (.inr (.ofLinkChord c, true)) =
      (cylinderFraming M₁ M₀ τ (.inr (.ofLinkChord c, false))).reverse :=
    h.isPullBack.reverse _ (h.upper.framing c).1
  rw [h1]
  exact ⟨(congrArg (fun t => ((cylinderFraming M₁ M₀ τ _).curve t).1) (sub_zero _)).trans
    (h.fst_curve.2 c).2, (congrArg (fun t => ((cylinderFraming M₁ M₀ τ _).curve t).1)
      (sub_self _)).trans (h.fst_curve.2 c).1⟩

/-- The diffeomorphism of a cobordism carries only the lower point to the upper one. -/
theorem symm_eq_point_iff (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (q : Space) :
    C.map.symm q = p₀ ↔ q = p₁ :=
  ⟨fun h => (C.map.apply_symm_apply q).symm.trans ((congrArg C.map h).trans C.map_point),
    fun h => (congrArg C.map.symm (h.trans C.map_point.symm)).trans (C.map.symm_apply_apply _)⟩

/-- Upper actions are counted by a positive factor. -/
theorem IsCountSetting.pos {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
    {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
    (hs : C.IsCountSetting M₁ M₀ τ f κ R) : 0 < κ :=
  (one_pos.trans C.one_lt_ratio).trans hs.ratio_lt

/-- The discs of a cobordism with two positive punctures are discs of its setting. -/
theorem IsGenericProduct.isRealisedDouble (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    (hD : ∀ {k : ℕ} (x : Fin k → ℝ) (u : ℂ → Phase) (c : LinkChord K₁ p₁)
      (e : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁), StrictMono x →
      (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder c false)
        (fun j => C.endCylinder (e j)) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (.ofLinkChord c, false))
        (fun j => (e j).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true)) u)) :
    (C.countProductKind M₁ M₀ τ cocap₁).IsRealisedDouble secondPuncture id ⟨C.acs, f⟩
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ)
      (Sum.map flipCylinder flipCylinder) (fun a => .inr (M₁.cylinder a))
      fun b => .inl (M₀.cylinder b) where
  injective := hs.isRealised.injective
  action_pos := hs.isRealised.action_pos
  hasScalings := hs.isRealised.hasScalings
  back_move _ _ _ := rfl
  top_ne D E h1 := by
    have h2 : E.2.2.1.1.IsFromKnot := E.2.2.2.choose_spec.1.2.1
    have h3 : D.1.top.IsToKnot := D.2.2.2.choose_spec.1.1
    have h4 : D.1.top = E.2.2.1.1 := h1
    obtain ⟨s, hs, -⟩ := (h4 ▸ h2).1
    exact h.upper.hasMorseLinkChords.notMem s (hs.trans h3.1.1)
  exists_isDoubleDisc := by
    rintro ⟨⟨k, x, u, a, d, hu⟩, n, ⟨c, e⟩, hn, hc, h1, he⟩
    have hk : n + 1 = k := hn
    subst hk
    dsimp only [Fin.cast_eq_self] at h1 he hu
    -- the punctures with their cylinders
    have hp : (Fin.snoc (fun i => x i.castSucc) (x (Fin.last n)) : Fin (n + 1) → ℝ) = x :=
      Fin.snoc_init_self x
    have hv : (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder c))) : Fin (n + 1) →
          Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
            Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) =
        fun i => (d i).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true) := by
      refine funext (Fin.lastCases ?_ fun i => ?_)
      · simp [CountData.cylinder, flipCylinder, h.upper_product.chord_eq, h1]
      · simp [CountData.cylinder, h.lower_product.chord_eq, he]
    have ha : M₁.cylinder a = (.ofLinkChord a, false) := by
      rw [CountData.cylinder, h.upper_product.chord_eq]
    have hw := (hD x u a d hu.strictMono).1 hu
    have hx := hu.strictMono
    rw [← hp] at hx
    rw [← hp, ← hv, ← ha] at hw
    have hcl (A : Fin (n + 1 + 1) → Fin 3 → ℤ) : M₀.coordinates.HasClasses u x
        (fun i => (d i).elim M₀.framing fun a => (τ (M₁.framing a)).reverse) (τ (M₁.framing a)) A ↔
        M₀.coordinates.HasClasses u (Fin.snoc (fun i => x i.castSucc) (x (Fin.last n)) :
          Fin (n + 1) → ℝ) (fun i => cylinderFraming M₁ M₀ τ
            ((Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
              (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder c))) : Fin (n + 1) → _) i))
          (cylinderFraming M₁ M₀ τ (.inr (M₁.cylinder a))) A := by
      rw [hp, hv, ha]
      refine iff_of_eq (congrArg (fun F => M₀.coordinates.HasClasses u x F _ A)
        (funext fun i => ?_))
      beta_reduce
      cases d i with
      | inl b => rfl
      | inr b => exact (h.isPullBack.reverse _ (h.upper.framing b).1).symm
    refine ⟨u, fun z => rfl, hw.isDoubleDisc hs.isFramedSetting hx
      (fun i => ⟨(M₀.chord (e i)).length_pos, ?_⟩)
      (mul_neg_of_pos_of_neg hs.pos (neg_neg_of_pos (M₁.chord c).length_pos)) ?_,
      fun β m => ⟨?_, ?_⟩⟩
    · rw [CountData.cylinder, h.lower_product.chord_eq]
      exact (hc.2.2 i).isPure_cylinder
    · obtain ⟨⟨s, hs, -⟩, hf⟩ := hc.2.1
      refine ⟨(h.fst_curve_flip _).1.trans ((C.symm_eq_point_iff _).2 ?_), fun h2 => ?_⟩
      · rw [h.upper_product.chord_eq]
        exact hf.1
      · rw [← h.upper_product.chord_eq c] at hs
        exact h.upper.hasMorseLinkChords.notMem s
          (hs.trans ((C.symm_eq_point_iff _).1 ((h.fst_curve_flip _).2.symm.trans h2)))
    · rintro ⟨γ, ⟨A, hA, rfl, rfl⟩, rfl⟩
      exact ⟨A, (hcl A).1 hA, rfl, by simp [h.lower_product.exponent_eq]⟩
    · rintro ⟨A, hA, rfl, rfl⟩
      exact ⟨_, ⟨A, (hcl A).2 hA, rfl, by simp [h.lower_product.exponent_eq]⟩, rfl⟩
  exists_disc := by
    intro k b b' a c u hu
    have hv : (Fin.snoc (fun i => .inl (M₀.cylinder (c i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) →
          Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
            Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) =
        fun i => ((Fin.snoc (fun i => .inl (c i)) (.inr a.2) :
          Fin (k + 1) → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁) i).elim
            (fun b => .inl (.ofLinkChord b, false)) fun a => .inr (.ofLinkChord a, true) := by
      refine funext (Fin.lastCases ?_ fun i => ?_) <;>
        simp [CountData.cylinder, flipCylinder, h.upper_product.chord_eq, h.lower_product.chord_eq]
    have ha : M₁.cylinder a.1 = (.ofLinkChord a.1, false) := by
      rw [CountData.cylinder, h.upper_product.chord_eq]
    have hw := hu.2.1
    rw [hv, ha, ← hD _ _ _ _ hu.1] at hw
    have h1 := hu.fst_curve_top hs.isFramedSetting
    rw [ha, (h.fst_curve.2 a.1).1, (h.fst_curve.2 a.1).2, ne_eq, symm_eq_point_iff,
      symm_eq_point_iff] at h1
    have h2 : a.2.finish.1 = p₁ ∧ a.2.start.1 ≠ p₁ := by
      have h3 := h.fst_curve_flip (M₁.chord a.2)
      rw [← symm_eq_point_iff C, ne_eq, ← symm_eq_point_iff C, ← h.upper_product.chord_eq a.2,
        ← h3.1, ← h3.2]
      exact hu.fst_curve hs.isFramedSetting
    have h3 (i) : (c i).IsPure := by
      have h3 := hs.isFramedSetting.fst_curve_ne (hu.isPure hs.isFramedSetting.toIsSetting i)
      rw [CountData.cylinder, (h.fst_curve.1 _).1, (h.fst_curve.1 _).2,
        h.lower_product.chord_eq] at h3
      exact LinkChord.isPure_of_fst_ne h3
    have hp := h.upper.hasMorseLinkChords.notMem
    refine ⟨⟨⟨k + 1, Fin.snoc b b', u, a.1, Fin.snoc (fun i => .inl (c i)) (.inr a.2), hw⟩, k,
      ⟨(a.2, c), rfl, ⟨LinkChord.isToKnot_of_fst_eq hp h1, LinkChord.isFromKnot_of_fst_eq hp h2,
        h3⟩, ?_, fun i => ?_⟩⟩, rfl, ?_, ?_, fun z => rfl⟩
    · simp
    · simp
    · exact congrArg (fun b => (⟨k, b, c⟩ : Σ k, (Fin k → ℝ) × (Fin k → LinkChord K₀ p₀)))
        (Fin.init_snoc (α := fun _ => ℝ) b' b)
    · exact Fin.snoc_last (α := fun _ => ℝ) _ _

/-- The sides of discs of the upper end of a cobordism, carried over by the diffeomorphism. -/
theorem hasSides_upper_iff (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hκ : 0 < κ) {α : Type*} {b : α → ℝ}
    {e : α → _} {i : α} {w : ℂ → Phase} :
    HasSides (cobordismCylinders C κ) (conormalCone K₀) (fibreCone p₀) b (fun i => .inr (e i)) i w ↔
      HasSides (chordCylinders (conormalCone K₁ ∪ fibreCone p₁)) (conormalCone K₁) (fibreCone p₁) b
        e i (cotangentLift C.map ∘ w) := by
  refine ⟨fun h => ⟨neg_of_mul_neg_right h.action_neg hκ.le,
    fun i hi => pos_of_mul_pos_right (h.action_pos i hi) hκ.le,
    fun s hs hs' => (Set.ext_iff.1 C.preimage_fibreCone _).2 (h.right s hs hs'),
    fun s hs hs' => (Set.ext_iff.1 C.preimage_conormalCone _).2 (h.left s hs hs')⟩,
    fun h => ⟨mul_neg_of_pos_of_neg hκ h.action_neg, fun i hi => mul_pos hκ (h.action_pos i hi),
    fun s hs hs' => (Set.ext_iff.1 C.preimage_fibreCone _).1 (h.right s hs hs'),
    fun s hs hs' => (Set.ext_iff.1 C.preimage_conormalCone _).1 (h.left s hs hs')⟩⟩

/-- The discs with two positive ends of the upper end of a cobordism, carried over by the
diffeomorphism. -/
theorem isDoubleDisc_upper_iff (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hκ : 0 < κ)
    (hR : ∀ q, ‖C.map q‖ ≤ R ↔ ‖q‖ ≤ R) {k : ℕ} {b : Fin k → ℝ} {b' : ℝ} {c e'} {e : Fin k → _}
    {w : ℂ → Phase} :
    IsDoubleDisc K₀ p₀ (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) b b' (.inr c)
        (fun i => .inr (e i)) (.inr e') w ↔
    IsDoubleDisc K₁ p₁ ⟨J₁, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₁ ∪ fibreCone p₁) R (chordCylinders _)
      b b' c e e' (cotangentLift C.map ∘ w) := by
  have h1 : (Fin.snoc (fun i => .inr (e i)) (.inr e') : Fin (k + 1) →
      Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
        Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) =
      fun i => .inr ((Fin.snoc e e' : Fin (k + 1) → _) i) := (Fin.comp_snoc _ e e').symm
  rw [IsDoubleDisc, IsDoubleDisc, h1, isEndDisc_upper_iff C hκ hR, hasSides_upper_iff C hκ]

/-- The discs with two positive punctures of the upper end of a generic cobordism, carried over by
the diffeomorphism, are discs of its setting. -/
theorem IsGenericProduct.isRealisedDouble_upper (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : C.IsCountSetting M₁ M₀ τ f κ R)
    (hS₁ : IsFramedSetting (cylindricalTargets J₁) (conormalCone K₁ ∪ fibreCone p₁) R
      (chordCylinders _) M₁.cylinderFraming)
    (h₁ : (M₁.productKind cocap₁ J₁).IsRealisedDouble KnotContact.secondPuncture id
      ⟨J₁, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₁ ∪ fibreCone p₁) R (chordCylinders _)
        M₁.cylinderFraming flipCylinder M₁.cylinder M₁.cylinder) :
    (M₁.productKind cocap₁ J₁).IsRealisedDouble KnotContact.secondPuncture C.back
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) (conormalCone K₀ ∪ fibreCone p₀) R
        (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ) (Sum.map flipCylinder flipCylinder)
          (fun a => .inr (M₁.cylinder a)) fun a => .inr (M₁.cylinder a) := by
  have hsymm (u : ℂ → Phase) :
      cotangentLift C.map ∘ (fun z => cotangentLift C.map.symm (u z)) = u :=
    funext fun z => cotangentLift_apply_symm C.map (u z)
  have hex := CountData.isExact_cylinderFraming fun c => (h.upper.framing c).1
  have hsnoc {k : ℕ} (c : Fin k → LinkChord K₁ p₁) (c' : LinkChord K₁ p₁) :
      (Fin.snoc (fun i => .inr (M₁.cylinder (c i))) (.inr (flipCylinder (M₁.cylinder c'))) :
        Fin (k + 1) → Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool ⊕
          Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool) =
      fun i => .inr ((Fin.snoc (fun i => M₁.cylinder (c i)) (flipCylinder (M₁.cylinder c')) :
        Fin (k + 1) → _) i) := (Fin.comp_snoc _ (fun i => M₁.cylinder (c i)) _).symm
  refine ⟨hs.isRealised_upper.injective, hs.isRealised_upper.action_pos,
    hs.isRealised_upper.hasScalings, hs.isRealised_upper.back_move, h₁.top_ne, fun D => ?_,
    fun {k b b' a c w} hw => ?_⟩
  · obtain ⟨u, hu, h2, h3⟩ := h₁.exists_isDoubleDisc D
    refine ⟨fun z => cotangentLift C.map.symm (u z),
      fun z => congrArg (cotangentLift C.map.symm) (hu z),
      (isDoubleDisc_upper_iff C hs.pos hs.norm_map_le_iff).2 ((hsymm u).symm ▸ h2),
      fun β m => (h3 β m).trans ?_⟩
    have h4 {A} (hA : M₁.coordinates.HasClasses u _ _ _ A) :=
      h.isPullBack.hasClasses (fun i => hex _) (hex _) (hS₁.isFramedDisc h2.2.1) hA
    have h5 : (fun i => cylinderFraming M₁ M₀ τ ((Fin.snoc (fun i => .inr (M₁.cylinder
        ((M₁.productKind cocap₁ J₁).chord D i))) (Sum.map flipCylinder flipCylinder
          (.inr (M₁.cylinder ((M₁.productKind cocap₁ J₁).top D).2))) : Fin (_ + 1) → _) i)) =
        fun i => τ (M₁.cylinderFraming ((Fin.snoc (fun i => M₁.cylinder
          ((M₁.productKind cocap₁ J₁).chord D i)) (flipCylinder
            (M₁.cylinder ((M₁.productKind cocap₁ J₁).top D).2)) : Fin (_ + 1) → _) i)) :=
      funext fun i => congrArg (cylinderFraming M₁ M₀ τ) (congrFun (hsnoc _ _) i)
    rw [h5]
    refine ⟨fun ⟨A, hA, hβ⟩ => ⟨A, h4 hA, hβ⟩, fun ⟨A, hA, hβ, hm⟩ => ?_⟩
    obtain ⟨B, hB⟩ := (hS₁.isFramedDisc h2.2.1).exists_hasClasses h2.1
    have h6 := (hs.isFramedSetting.eq_of_hasClasses (κ := 0)
      ((isEndDisc_upper_iff C hs.pos hs.norm_map_le_iff).2 ((hsymm u).symm ▸ h2.2.1)) h2.1
      (.inl rfl) hA (h4 hB)).1
    exact ⟨B, hB, by simpa only [h6] using hβ, hm⟩
  · obtain ⟨D, h2, h3, h4, h5⟩ := h₁.exists_disc
      ((isDoubleDisc_upper_iff C hs.pos hs.norm_map_le_iff).1 hw)
    exact ⟨D, h2, h3, h4, fun z => (congrArg (cotangentLift C.map.symm) (h5 z)).trans
      (cotangentLift_symm_apply C.map (w z))⟩

variable (C M₁ M₀ τ cocap₁ cocap₀) in
/-- The setting of a cobordism contains its discs with two positive punctures and those of its
ends. -/
structure IsProductSetting (f : Phase → ℝ) (κ R : ℝ) : Prop
    extends C.IsCountSetting M₁ M₀ τ f κ R where
  /-- The discs of the cobordism. -/
  isRealisedDouble : (C.countProductKind M₁ M₀ τ cocap₁).IsRealisedDouble secondPuncture id
    ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ)
      (cylinderFraming M₁ M₀ τ) (Sum.map flipCylinder flipCylinder) (fun a => .inr (M₁.cylinder a))
        fun b => .inl (M₀.cylinder b)
  /-- The discs of the lower end. -/
  isRealisedDouble_lower : (M₀.productKind cocap₀ J₀).IsRealisedDouble KnotContact.secondPuncture id
    ⟨J₀, fun x => ‖x.2‖⁻¹⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ)
      (cylinderFraming M₁ M₀ τ) (Sum.map flipCylinder flipCylinder) (fun b => .inl (M₀.cylinder b))
        fun b => .inl (M₀.cylinder b)
  /-- The discs of the upper end, carried over. -/
  isRealisedDouble_upper : (M₁.productKind cocap₁ J₁).IsRealisedDouble KnotContact.secondPuncture
    C.back (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) (cylinderFraming M₁ M₀ τ) (Sum.map flipCylinder flipCylinder)
        (fun a => .inr (M₁.cylinder a)) fun a => .inr (M₁.cylinder a)

/-- **The setting of a generic cobordism with its discs with two positive punctures.** -/
theorem IsGenericProduct.exists_isProductSetting (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀) :
    ∃ (f : Phase → ℝ) (κ R₀ : ℝ),
      ∀ R ≥ R₀, C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R := by
  obtain ⟨f, κ, R₁, h₁⟩ := h.exists_isCountSetting
  obtain ⟨A₀, A₁, hf⟩ := (h₁ R₁ le_rfl).exists_isTwoEnded
  obtain ⟨R₂, h₂⟩ := exists_isDisc_iff_isEndDisc C h.lower.isAdmissible.1 h.upper.isAdmissible.1
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords hf
  obtain ⟨R₃, h₃⟩ := h.lower_product.exists_isRealisedDouble
  obtain ⟨R₄, h₄⟩ := h.upper_product.exists_isRealisedDouble
  refine ⟨f, κ, max (max R₁ R₂) (max R₃ R₄), fun R hR => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  have hs := h₁ R hR.1.1
  exact {
    hs with
    isRealisedDouble := h.isRealisedDouble hs (h₂ R hR.1.2)
    isRealisedDouble_lower := (h₃ R hR.2.1).2.relabel (j := Sum.inl) Sum.inl_injective
      (fun i => ⟨rfl, rfl⟩) (fun i => rfl) fun i => rfl
    isRealisedDouble_upper := h.isRealisedDouble_upper hs (h₄ R hR.2.2).1 (h₄ R hR.2.2).2 }

end Cobordism

end KnotContact

end
