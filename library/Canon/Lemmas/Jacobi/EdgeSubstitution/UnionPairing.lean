/-
Gluing into a disjoint union of diagrams.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Word
import Canon.Lemmas.Jacobi.Forest.StackForest
import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction
import Canon.Lemmas.Jacobi.Wheeling.ContractLocality
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# Gluing into a disjoint union

What is glued to the coloured legs of the first of two diagrams without colours in common is not
joined to what is glued to those of the second, so the gluing into their disjoint union is the
product of the two gluings.

## Main results

* `Jacobi.glueSum_unionAt_stack`: gluing two open diagrams into two stacked diagrams without sites
  in common.
* `Jacobi.freePart_joinSum_embedSites`: renaming the colours changes nothing.
* `Jacobi.freeGluing_stack`: the gluing into a union of diagrams without colours in common.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Function

/-- Two open diagrams glued into two stacked diagrams, when neither of the stacked diagrams has legs
at the sites of the other open diagram: the product of the two gluings. -/
theorem glueSum_unionAt_stack {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind)
    [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    (hfree : ∀ s, κ s = SiteKind.asterisk) (X₁ X₂ : TangleDiagram Unit) (A₁ : X₁.L → S)
    (A₂ : X₂.L → S) (F₁ F₂ : TangleDiagram S) (h₁ : ∀ l, F₂.legs (A₁ l) = [])
    (h₂ : ∀ l, F₁.legs (A₂ l) = []) :
    (unionAt () X₁ X₂).glueSum k κ (Sum.elim A₁ A₂) (F₁.stack F₂) =
      X₁.glueSum k κ A₁ F₁ * X₂.glueSum k κ A₂ F₂ := by
  classical
  let G : TangleSpace k κ →ₗ[k] TangleSpace k κ := TangleSpace.lift
    (fun F => X₁.glueSum k κ A₁ F)
    (fun _ _ h => glueSum_iso_right _ k κ _ h)
    (fun F v _ _ hij => glueSum_swapSlots_right _ F k κ _ v hij)
    (fun F v w hD hvw => glueSum_ihx_right _ F k κ _ v w hD hvw)
    (fun _ s _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> exact absurd hs (by simp [hfree]))
    (fun _ s _ hs _ => absurd hs (by simp [hfree]))
  have hG : ∀ F, G (of k κ F) = X₁.glueSum k κ A₁ F := fun F => lift_of _ _ _ _ _ _ F
  have key : ∀ F : TangleDiagram S, (unionAt () X₁ X₂).glueSum k κ (Sum.elim A₁ A₂) F =
      G (X₂.glueSum k κ A₂ F) := fun F => by
    rw [glueSum_unionAt_left]
    conv_rhs => unfold glueSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs with h
    · exact (hG _).symm
    · exact (map_zero G).symm
  rw [key, glueSum_stack_of_legs_left_eq_nil _ _ _ _ _ _ h₂]
  unfold glueSum
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  split_ifs with h
  · rw [of_mul_of, hG]
    refine glueSum_stack_of_legs_right_eq_nil _ _ _ _ _ _ fun l => ?_
    change (F₂.legs (A₁ l)).filterMap _ = []
    rw [h₁]
    rfl
  · rw [mul_zero, mul_zero, map_zero]

variable {Y Z : Type}

/-- All the sites of a mixed diagram are free colours. -/
abbrev freeKinds (S : Type) : S → SiteKind := fun _ => SiteKind.asterisk

/-- The part without labelled legs of a mixed diagram with one other site. -/
abbrev freePart (k : Type*) [CommRing k] (Y : Type) :
    TangleSpace k (freeKinds (Unit ⊕ Y)) →ₗ[k] OpenSpace k :=
  TangleSpace.skeletonPart k (freeKinds (Unit ⊕ Y)) fun _ => Or.inl rfl

/-- The partial inverse of an injection of the labels that keeps the other site. -/
def labelInv (r : Z → Option Y) : Unit ⊕ Z → Option (Unit ⊕ Y) :=
  Sum.elim (fun u => some (Sum.inl u)) fun z => (r z).map Sum.inr

theorem isPartialInv_labelInv {e : Y → Z} {r : Z → Option Y} (h : IsPartialInv e r) :
    IsPartialInv (Sum.map id e) (labelInv r) := by
  rintro (u | y) (u' | z)
  · exact ⟨fun e => congrArg Sum.inl (Sum.inl_injective (Option.some_injective _ e)).symm,
      fun e => congrArg (fun u => some (Sum.inl u)) (Sum.inl_injective e).symm⟩
  · simp [labelInv]
  · simp [labelInv]
  · simp only [labelInv, Sum.elim_inr, Sum.map_inr, Sum.inr.injEq, Option.map_eq_some_iff]
    simpa using h y z

section labels

variable (k : Type*) [CommRing k]

/-- Renaming the labels of both diagrams does not change the gluing. -/
theorem freePart_joinSum_embedSites {e : Y → Z} {r : Z → Option Y} (h : IsPartialInv e r)
    (W : TangleDiagram Y) (F : TangleDiagram (Unit ⊕ Y)) :
    freePart k Z ((W.embedSites h).joinSum k (freeKinds (Unit ⊕ Z))
        (F.embedSites (isPartialInv_labelInv h))) =
      freePart k Y (W.joinSum k (freeKinds (Unit ⊕ Y)) F) := by
  classical
  unfold joinSum
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hr : ∀ y, r (e y) = some y := fun y => (h y (e y)).mpr rfl
  have hj : (W.embedSites h).IsJoining (F.embedSites (isPartialInv_labelInv h)) φ ↔
      W.IsJoining F φ := by
    refine and_congr ⟨fun H y l hl => ?_, fun H z l hl => ?_⟩ Iff.rfl
    · have h1 := H (e y) l (by rw [embedSites_legs_apply]; exact hl)
      change φ l ∈ ((r (e y)).map Sum.inr).elim [] F.legs at h1
      rwa [hr] at h1
    · change l ∈ (r z).elim [] W.legs at hl
      change φ l ∈ ((r z).map Sum.inr).elim [] F.legs
      cases hz : r z with
      | none => rw [hz] at hl; exact absurd hl List.not_mem_nil
      | some y => rw [hz] at hl; exact H y l hl
  by_cases hφ : W.IsJoining F φ
  · rw [dif_pos hφ, dif_pos (hj.mpr hφ), skeletonPart_of, skeletonPart_of]
    have hn : (∀ z, (glueInto (W.embedSites h).forgetColours
        (F.embedSites (isPartialInv_labelInv h)) φ (hj.mpr hφ).2).numLegs (Sum.inr z) = 0) ↔
        ∀ y, (glueInto W.forgetColours F φ hφ.2).numLegs (Sum.inr y) = 0 := by
      refine ⟨fun H y => ?_, fun H z => ?_⟩
      · have h1 := H (e y)
        change ((((r (e y)).map Sum.inr).elim [] F.legs).filterMap _).length = 0 at h1
        rwa [hr] at h1
      · change ((((r z).map Sum.inr).elim [] F.legs).filterMap _).length = 0
        cases hz : r z with
        | none => rfl
        | some y => exact H y
    by_cases h0 : ∀ y, (glueInto W.forgetColours F φ hφ.2).numLegs (Sum.inr y) = 0
    · rw [dif_pos h0, dif_pos (hn.mpr h0)]
      rfl
    · rw [dif_neg h0, dif_neg fun h => h0 (hn.mp h)]
  · rw [dif_neg hφ, dif_neg fun h => hφ (hj.mp h), map_zero, map_zero]

variable [Invertible (2 : k)]

/-- The part without labelled legs of two stacked diagrams. -/
theorem freePart_of_stack (F₁ F₂ : TangleDiagram (Unit ⊕ Y)) :
    freePart k Y (of k (freeKinds (Unit ⊕ Y)) (F₁.stack F₂)) =
      freePart k Y (of k (freeKinds (Unit ⊕ Y)) F₁) *
        freePart k Y (of k (freeKinds (Unit ⊕ Y)) F₂) := by
  classical
  have hn : (∀ y, (F₁.stack F₂).numLegs (Sum.inr y) = 0) ↔
      (∀ y, F₁.numLegs (Sum.inr y) = 0) ∧ ∀ y, F₂.numLegs (Sum.inr y) = 0 := by
    rw [← forall_and]
    refine forall_congr' fun y => ?_
    change ((F₁.legs (Sum.inr y)).map Sum.inl ++ (F₂.legs (Sum.inr y)).map Sum.inr).length = 0 ↔ _
    rw [List.length_append, List.length_map, List.length_map, Nat.add_eq_zero_iff]
    rfl
  rw [skeletonPart_of, skeletonPart_of, skeletonPart_of]
  by_cases h1 : ∀ y, F₁.numLegs (Sum.inr y) = 0
  · by_cases h2 : ∀ y, F₂.numLegs (Sum.inr y) = 0
    · rw [dif_pos h1, dif_pos h2, dif_pos (hn.mpr ⟨h1, h2⟩)]
      exact (OpenSpace.of_mul_of k (F₁.skeletonPart h1) (F₂.skeletonPart h2)).symm
    · rw [dif_neg h2, dif_neg fun h => h2 (hn.mp h).2, mul_zero]
  · rw [dif_neg h1, dif_neg fun h => h1 (hn.mp h).1, zero_mul]

/-- Two labelled diagrams joined to two mixed diagrams, when neither of the mixed diagrams has legs
with the labels of the other labelled diagram: the product of the two gluings. -/
theorem freePart_joinSum_stack (W₁ W₂ : TangleDiagram Y) (F₁ F₂ : TangleDiagram (Unit ⊕ Y))
    (h₁ : ∀ l, F₂.legs (Sum.inr (W₁.site l)) = []) (h₂ : ∀ l, F₁.legs (Sum.inr (W₂.site l)) = []) :
    freePart k Y ((W₁.stack W₂).joinSum k (freeKinds (Unit ⊕ Y)) (F₁.stack F₂)) =
      freePart k Y (W₁.joinSum k (freeKinds (Unit ⊕ Y)) F₁) *
        freePart k Y (W₂.joinSum k (freeKinds (Unit ⊕ Y)) F₂) := by
  have : Fact (∀ s, freeKinds (Unit ⊕ Y) s = SiteKind.interval ∨
    freeKinds (Unit ⊕ Y) s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  have hmul : ∀ a b : TangleSpace k (freeKinds (Unit ⊕ Y)),
      freePart k Y (a * b) = freePart k Y a * freePart k Y b := fun a b => by
    induction a using TangleSpace.induction_on with
    | h0 => rw [zero_mul, map_zero, zero_mul]
    | hof D =>
      induction b using TangleSpace.induction_on with
      | h0 => rw [mul_zero, map_zero, mul_zero]
      | hof E => rw [of_mul_of]; exact freePart_of_stack k D E
      | hadd x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
      | hsmul r x hx => rw [mul_smul_comm, map_smul, hx, map_smul, mul_smul_comm]
    | hadd x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
    | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  rw [joinSum_eq_glueSum, joinSum_eq_glueSum, joinSum_eq_glueSum, ← hmul,
    ← glueSum_unionAt_stack k _ (fun _ => rfl) _ _ _ _ F₁ F₂ h₁ h₂]
  refine congrArg _ ?_
  have hA : (fun l => Sum.inr ((W₁.stack W₂).site l) : W₁.L ⊕ W₂.L → Unit ⊕ Y) =
      Sum.elim (fun l => Sum.inr (W₁.site l)) fun l => Sum.inr (W₂.site l) := by
    funext l
    rcases l with l | l
    · exact congrArg Sum.inr (stack_site_inl W₁ W₂ l)
    · exact congrArg Sum.inr (stack_site_inr W₁ W₂ l)
  exact congrArg (fun A => (W₁.stack W₂).forgetColours.glueSum k (freeKinds (Unit ⊕ Y)) A
    (F₁.stack F₂)) hA

end labels

/-- A mixed diagram with one other site is determined by its graph and its labelled legs. -/
theorem iso_of_labels {D E : TangleDiagram (Unit ⊕ Y)} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (hpair : ∀ x, E.graph.pair (halfEdgeEquiv f g x) = halfEdgeEquiv f g (D.graph.pair x))
    (hlegs : ∀ y, (E.legs (Sum.inr y)).Perm ((D.legs (Sum.inr y)).map g)) :
    Iso (freeKinds (Unit ⊕ Y)) D E := by
  have hfree : ∀ (F : TangleDiagram (Unit ⊕ Y)) (l : F.L),
      l ∈ F.legs (Sum.inl ()) ↔ ∀ y, l ∉ F.legs (Sum.inr y) := fun F l =>
    ⟨fun h y hy => F.legs_disjoint _ _ Sum.inl_ne_inr h hy, fun h => by
      obtain ⟨(⟨⟩ | y), hs⟩ := F.legs_cover l
      · exact hs
      · exact absurd hs (h y)⟩
  refine Iso.of_pair f g hpair ?_
  rintro (⟨⟩ | y)
  · refine (List.perm_ext_iff_of_nodup (E.legs_nodup _)
      ((D.legs_nodup _).map g.injective)).mpr fun l => ?_
    obtain ⟨l, rfl⟩ := g.surjective l
    rw [List.mem_map_of_injective g.injective, hfree, hfree]
    exact forall_congr' fun y => not_congr ((hlegs y).mem_iff.trans
      (List.mem_map_of_injective g.injective))
  · exact hlegs y

variable {p q m : ℕ} (τ : Fin p ⊕ Fin q ≃ Fin m)

/-- Which label of the first kind a label is. -/
theorem isPartialInv_left :
    IsPartialInv (fun i : Colour p => (τ (Sum.inl i) : Colour m)) fun z => (τ.symm z).getLeft? :=
  fun i z => by
    rw [Sum.getLeft?_eq_some_iff, Equiv.symm_apply_eq]
    exact eq_comm

/-- Which label of the second kind a label is. -/
theorem isPartialInv_right :
    IsPartialInv (fun j : Colour q => (τ (Sum.inr j) : Colour m)) fun z => (τ.symm z).getRight? :=
  fun j z => by
    rw [Sum.getRight?_eq_some_iff, Equiv.symm_apply_eq]
    exact eq_comm

/-- Changing the colours along an injection is reading the legs at the new colours. -/
theorem recolourHom_of (k : Type*) [CommRing k] {e : Colour p → Colour m}
    {r : Colour m → Option (Colour p)} (h : IsPartialInv e r) (W : TangleDiagram (Colour p)) :
    GaussianParts.recolourHom (k := k) e (of k (colourKinds p) W) =
      of k (colourKinds m) (W.embedSites h) := by
  refine (GaussianParts.recolour_of (GaussianParts.colourKinds_eq p) e W).trans ?_
  rw [GaussianParts.of_eq_openClass (W.embedSites h)]
  refine congrArg (fun c => GaussianParts.openClass k c (W.graph.cls k)) (funext fun l => ?_)
  refine ((W.embedSites h).site_eq_of_mem ?_).symm
  rw [embedSites_legs_apply]
  exact W.mem_legs_site l

/-- The gluing of coloured diagrams at the coloured legs of a diagram with free legs. -/
def freeGluing (k : Type*) [Field k] [CharZero k] {n : ℕ} (F : TangleDiagram (Unit ⊕ Colour n)) :
    TangleSpace k (colourKinds n) →ₗ[k] OpenSpace k :=
  gluingPairing k (freeKinds (Unit ⊕ Colour n)) (fun _ => Or.inl rfl) (of k _ F)

/-- **The gluing into a union of diagrams without colours in common** is the product of the two
gluings. -/
theorem freeGluing_stack (k : Type*) [Field k] [CharZero k] (F₁ : TangleDiagram (Unit ⊕ Colour p))
    (F₂ : TangleDiagram (Unit ⊕ Colour q)) (x : TangleSpace k (colourKinds p))
    (y : TangleSpace k (colourKinds q)) :
    freeGluing k ((F₁.embedSites (isPartialInv_labelInv (isPartialInv_left τ))).stack
          (F₂.embedSites (isPartialInv_labelInv (isPartialInv_right τ))))
        (GaussianParts.recolourHom (fun i => (τ (Sum.inl i) : Colour m)) x *
          GaussianParts.recolourHom (fun j => (τ (Sum.inr j) : Colour m)) y) =
      freeGluing k F₁ x * freeGluing k F₂ y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, zero_mul, map_zero, map_zero, zero_mul]
  | hadd a b ha hb => rw [map_add, add_mul, map_add, ha, hb, map_add, add_mul]
  | hsmul r a ha => rw [map_smul, smul_mul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
  | hof W₁ =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [map_zero, mul_zero, map_zero, map_zero, mul_zero]
    | hadd a b ha hb => rw [map_add, mul_add, map_add, ha, hb, map_add, mul_add]
    | hsmul r a ha => rw [map_smul, mul_smul_comm, map_smul, ha, map_smul, mul_smul_comm]
    | hof W₂ =>
      rw [recolourHom_of k (isPartialInv_left τ), recolourHom_of k (isPartialInv_right τ),
        colouredOpenAlgebra.of_mul_of]
      refine (gluingPairing_of_of k _ _ _ _).trans ?_
      refine (freePart_joinSum_stack k _ _ _ _ (fun l => ?_) fun l => ?_).trans ?_
      · have hs : (W₁.embedSites (isPartialInv_left τ)).site l = τ (Sum.inl (W₁.site l)) :=
          site_eq_of_mem _ (by rw [embedSites_legs_apply]; exact W₁.mem_legs_site l)
        rw [hs]
        exact embedSites_legs_of_eq_none _ _ (by simp [labelInv])
      · have hs : (W₂.embedSites (isPartialInv_right τ)).site l = τ (Sum.inr (W₂.site l)) :=
          site_eq_of_mem _ (by rw [embedSites_legs_apply]; exact W₂.mem_legs_site l)
        rw [hs]
        exact embedSites_legs_of_eq_none _ _ (by simp [labelInv])
      · rw [freePart_joinSum_embedSites, freePart_joinSum_embedSites]
        exact congrArg₂ (fun a b : OpenSpace k => a * b) (gluingPairing_of_of k _ _ _ _).symm
          (gluingPairing_of_of k _ _ _ _).symm

variable {k : Type*} [Field k] [CharZero k]

/-- Changing the colours along an injection moves what is put at a colour to its image. -/
theorem recolourHom_atChord_of_isPartialInv {e : Colour p → Colour m}
    {r : Colour m → Option (Colour p)} (h : IsPartialInv e r) (i : Colour p) (x : OpenSpace k) :
    GaussianParts.recolourHom (k := k) e (atChord k i x) = atChord k (e i) x := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hof D =>
    rw [atChord_of, atChord_of, recolourHom_of k h]
    refine congrArg (of k (colourKinds m)) ?_
    refine TangleDiagram.mk_legs_congr _ (funext fun y => ?_) ..
    change (r y).elim [] (fun j => if j = i then D.legs () else []) =
      if y = e i then D.legs () else []
    cases hr : r y with
    | none =>
      rw [if_neg fun hy => by rw [hy, (h i (e i)).mpr rfl] at hr; cases hr]
      rfl
    | some j =>
      obtain rfl := (h j y).mp hr
      exact if_congr ⟨fun hj => congrArg e hj, fun hj => h.injective hj⟩ rfl rfl
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, map_smul, ha]

/-- The product of one factor at each colour, sorted by two kinds of colours. -/
theorem prod_atChord_eq (F : Fin m → OpenSpace k) :
    (List.ofFn fun i => atChord k (i : Colour m) (F i)).prod =
      GaussianParts.recolourHom (fun i => (τ (Sum.inl i) : Colour m))
          (List.ofFn fun i => atChord k (i : Colour p) (F (τ (Sum.inl i)))).prod *
        GaussianParts.recolourHom (fun j => (τ (Sum.inr j) : Colour m))
          (List.ofFn fun j => atChord k (j : Colour q) (F (τ (Sum.inr j)))).prod := by
  rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, ← List.prod_append]
  refine List.Perm.prod_eq' ?_ (List.pairwise_of_forall fun a b =>
    colouredOpenAlgebra.mul_comm k m a b)
  rw [show (GaussianParts.recolourHom (k := k) (fun i => (τ (Sum.inl i) : Colour m)) ∘
        fun i => atChord k (i : Colour p) (F (τ (Sum.inl i)))) =
      (fun i => atChord k (i : Colour m) (F i)) ∘ fun i => τ (Sum.inl i) from funext fun i =>
        recolourHom_atChord_of_isPartialInv (isPartialInv_left τ) i _,
    show (GaussianParts.recolourHom (k := k) (fun j => (τ (Sum.inr j) : Colour m)) ∘
        fun j => atChord k (j : Colour q) (F (τ (Sum.inr j)))) =
      (fun i => atChord k (i : Colour m) (F i)) ∘ fun j => τ (Sum.inr j) from funext fun j =>
        recolourHom_atChord_of_isPartialInv (isPartialInv_right τ) j _,
    List.ofFn_eq_map, List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map, ← List.map_map,
    ← List.map_append]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup (List.nodup_finRange m) ?_).mpr fun z =>
    ⟨fun _ => ?_, fun _ => List.mem_finRange z⟩)
  · refine List.Nodup.append ((List.nodup_finRange p).map (τ.injective.comp Sum.inl_injective))
      ((List.nodup_finRange q).map (τ.injective.comp Sum.inr_injective)) fun z h₁ h₂ => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp h₁
    obtain ⟨j, -, hj⟩ := List.mem_map.mp h₂
    exact Sum.inr_ne_inl (τ.injective hj)
  · obtain ⟨i | j, rfl⟩ := τ.surjective z
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)

end Jacobi

end
