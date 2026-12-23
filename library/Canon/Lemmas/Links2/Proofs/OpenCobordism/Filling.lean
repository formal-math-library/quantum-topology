/-
Fillings of a closed 3-manifold are official bordisms from the empty manifold; extending them is
gluing.
-/
import Canon.Lemmas.Bordism.GluingDomains
import Canon.Lemmas.Links2.Proofs.OpenCobordism.Part

/-!
# Fillings and their extensions

A filling of a closed 3-manifold `Y` in the proofs about closed 4-manifolds is an open manifold with
one end `ℝ × Y`.  It is an open cobordism from the empty manifold to `Y`, so that, cut off at a
height of the end, it is an official bordism from the empty manifold to `Y`.

## Main definitions

* `Published2.Links.OpenCobordism.ofFilling A`: the filling `A` as an open cobordism.

## Main results

* `Published2.Links.OpenCobordism.IsPart.exists_extend`: the extension of a filling by an open
  cobordism, cut off, is the official bordism `BordismB.glue` of the two.
-/

open BordismB BordismPresentation.Signature Function Manifold Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Published2.Links.OpenCobordism

variable {Y Y' : ClosedOrientedManifold 3}

/-- A filling of `Y`, as an open cobordism from the empty manifold to `Y`. -/
def ofFilling (A : Filling Y) : EndCobordism (ClosedOrientedManifold.empty 3) Y where
  carrier := A.carrier
  orientation := A.orientation
  inMap p := isEmptyElim p.2
  outMap := A.endMap
  isLocalDiffeomorph_inMap p := isEmptyElim p.2
  isLocalDiffeomorph_outMap := A.isLocalDiffeomorph_endMap
  injective_inMap p := isEmptyElim p.2
  injective_outMap := A.injective_endMap
  preserves_inMap p := isEmptyElim p.2
  preserves_outMap := A.preserves_endMap
  isClosed_image_le a := by
    rw [eq_empty_of_isEmpty {p : ℝ × (ClosedOrientedManifold.empty 3).carrier | p.1 ≤ a},
      image_empty]
    exact isClosed_empty
  isClosed_image_ge := A.isClosed_image_ge
  exists_disjoint := ⟨0, by
    rw [eq_empty_of_isEmpty {p : ℝ × (ClosedOrientedManifold.empty 3).carrier | p.1 < -0},
      image_empty]
    exact empty_disjoint _⟩
  isCompact_compl a b := by
    rw [eq_empty_of_isEmpty {p : ℝ × (ClosedOrientedManifold.empty 3).carrier | p.1 < a},
      image_empty, empty_union]
    exact A.isCompact_compl b

/-- The points of a filling up to a height. -/
theorem between_ofFilling (A : Filling Y) (a b : ℝ) :
    between (ofFilling A) a b = (A.endMap '' {p | b < p.1})ᶜ := by
  rw [between, eq_empty_of_isEmpty {p : ℝ × (ClosedOrientedManifold.empty 3).carrier | p.1 < a},
    image_empty, empty_union]
  rfl

variable [Nonempty Y.carrier] {A : Filling Y} {H : EndCobordism Y Y'} {a b c : ℝ}
  {V : BordismB (ClosedOrientedManifold.empty 3) Y} {k : V.carrier → (ofFilling A).carrier}
  {W : BordismB Y Y'} {j : W.carrier → H.carrier}

/-- The extension of a filling is a gluing of the official bordisms. -/
theorem IsPart.exists_extend_of_isGluing (hV : IsPart (ofFilling A) c a V k) (hW : IsPart H a b W j)
    {X : BordismB (ClosedOrientedManifold.empty 3) Y'} {j₁ : V.carrier → X.carrier}
    {j₂ : W.carrier → X.carrier} (hG : IsGluing V W X j₁ j₂) :
    ∃ i, IsPart (ofFilling (A.extend H)) c b X i := by
  let E := A.extendGluing H
  let k' : V.carrier → A.carrier := k
  let f₁ : V.carrier → E.Space := E.inl ∘ k'
  let f₂ : W.carrier → E.Space := E.inr ∘ j
  obtain ⟨ε₁, hε₁, hk⟩ := hV.exists_outCollar
  obtain ⟨ε₂, hε₂, hj⟩ := hW.exists_inCollar
  have hmk {t : ℝ} (ht : 0 ≤ t) : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg ht
  have hf₁ {t : ℝ} (h0 : 0 ≤ t) (ht : t < ε₁) (y) :
      k' (V.outCollar (halfLineMk t, y)) = A.endMap (a - t, y) := by
    refine (hk _ ((hmk h0).trans_lt ht)).trans ?_
    rw [hmk h0]
    rfl
  have hf₂ {t : ℝ} (h0 : 0 ≤ t) (ht : t < ε₂) (y) :
      j (W.inCollar (halfLineMk t, y)) = H.inMap (a + t, y) := by
    rw [hj _ ((hmk h0).trans_lt ht), hmk h0]
  have hf (y) : f₁ (V.outCollar (halfLineMk 0, y)) = f₂ (W.inCollar (halfLineMk 0, y)) := by
    refine (congrArg E.inl (hf₁ le_rfl hε₁ y)).trans
      (Eq.trans ?_ (congrArg E.inr (hf₂ le_rfl hε₂ y)).symm)
    rw [sub_zero, add_zero]
    exact (A.inr_inMap H (a, y)).symm
  have hkr : range k' = (A.endMap '' {p | a < p.1})ᶜ :=
    hV.range_eq.trans (between_ofFilling A c a)
  have hinl := OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H)
  have hinr := OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_extendGluing H)
  let γ : ℝ × Y.carrier → E.Space := fun p => E.inl (A.endMap (a + p.1, p.2))
  have hseam (y) : IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡 4) ∞ (hG.desc f₁ f₂)
        (j₁ (V.outCollar (halfLineMk 0, y))) ∧ X.orientation.PreservesAt (A.extend H).orientation
          (hG.desc f₁ f₂) (j₁ (V.outCollar (halfLineMk 0, y))) := by
    have hev : γ =ᶠ[𝓝 (0, y)] bicollar V W f₁ f₂ := by
      have h0 : ∀ᶠ p : ℝ × Y.carrier in 𝓝 (0, y), |p.1| < min ε₁ ε₂ :=
        (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
          (show |(0 : ℝ)| < min ε₁ ε₂ by rw [abs_zero]; exact lt_min hε₁ hε₂)
      filter_upwards [h0] with p hp
      rw [lt_min_iff, abs_lt, abs_lt] at hp
      unfold bicollar
      split_ifs with hs
      · refine (congrArg E.inl ((hf₁ (neg_nonneg.2 hs) (neg_lt.1 hp.1.1) p.2).trans ?_)).symm
        rw [sub_neg_eq_add]
      · exact ((congrArg E.inr (hf₂ (not_le.1 hs).le hp.2.2 p.2)).trans (A.inr_inMap H _)).symm
    have h1 := (isLocalDiffeomorph_translate a ((0 : ℝ), y)).comp _ _
      ((A.isLocalDiffeomorph_endMap _).comp _ _ (hinl _))
    have h2 := hG.isLocalDiffeomorphAt_desc_seam hf y
      (isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev)
    refine ⟨h2, ?_⟩
    have h3 : (lineOrientation.prod Y.orientation).PreservesAt (A.extend H).orientation γ (0, y) :=
      (A.preserves_inl_extend H _).comp ((A.preserves_endMap _).comp
        (preserves_translate a ((0 : ℝ), y)) ((A.isLocalDiffeomorph_endMap _).mdifferentiableAt
          (by simp)) ((isLocalDiffeomorph_translate a _).mdifferentiableAt (by simp)))
        ((hinl _).mdifferentiableAt (by simp)) (((isLocalDiffeomorph_translate a _).comp _ _
          (A.isLocalDiffeomorph_endMap _)).mdifferentiableAt (by simp))
    have h4 : bicollar V W j₁ j₂ (0, y) = j₁ (V.outCollar (halfLineMk 0, y)) := by simp [bicollar]
    have h5 : hG.desc f₁ f₂ ∘ bicollar V W j₁ j₂ = bicollar V W f₁ f₂ :=
      funext (hG.desc_bicollar hf)
    rw [← h4] at h2 ⊢
    exact (hG.preservesAt_bicollar y).of_comp_right (h5 ▸ h3.congr_of_eventuallyEq hev)
      (h2.mdifferentiableAt (by simp))
      ((hG.isLocalDiffeomorphAt_bicollar y).mdifferentiableAt (by simp))
  have hloc : ∀ x ∈ (𝓡∂ (3 + 1)).interior X.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (3 + 1)) (𝓡 4) ∞ (hG.desc f₁ f₂) x ∧
        X.orientation.PreservesAt (A.extend H).orientation (hG.desc f₁ f₂) x := by
    intro x hx
    have hb : x ∉ (𝓡∂ (3 + 1)).boundary X.carrier :=
      disjoint_left.1 (𝓡∂ (3 + 1)).disjoint_interior_boundary hx
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := hG.exists_eq x
    · by_cases hw : w ∈ V.outCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff V w).1 hw
        exact hseam y
      · have hw' : w ∈ (𝓡∂ (3 + 1)).interior V.carrier := by
          refine ((𝓡∂ (3 + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun h => ?_
          rcases V.boundary_eq.le h with ⟨p, -⟩ | h
          · exact isEmptyElim p.2
          · exact hw h
        have h1 := (hV.isLocalDiffeomorphAt w hw').comp _ _ (hinl _)
        have h2 := hG.isLocalDiffeomorphAt_desc_left (f₂ := f₂) hw h1
        have h3 := (A.preserves_inl_extend H _).comp (hV.preservesAt w hw')
          ((hinl _).mdifferentiableAt (by simp))
          ((hV.isLocalDiffeomorphAt w hw').mdifferentiableAt (by simp))
        exact ⟨h2, (hG.preservesAt_left w hw).of_comp_right
          (h3.congr_of_eventuallyEq (.of_forall fun v => (hG.desc_left f₁ f₂ v).symm))
          (h2.mdifferentiableAt (by simp))
          ((hG.isLocalDiffeomorphAt_left w hw).mdifferentiableAt (by simp))⟩
    · by_cases hw : w ∈ W.inCollar '' {p | p.1.1 0 = 0}
      · obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff W w).1 hw
        exact (hG.eq_iff _ _).2 ⟨y, rfl, rfl⟩ ▸ hseam y
      · have hw' : w ∈ (𝓡∂ (3 + 1)).interior W.carrier := by
          refine ((𝓡∂ (3 + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right fun h => ?_
          rcases W.boundary_eq.le h with h | ⟨p, hp, rfl⟩
          · exact hw h
          · obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
            exact hb (X.boundary_eq.ge (.inr ⟨p, hp, (he p (hp.trans_lt hε)).symm⟩))
        have h1 := (hW.isLocalDiffeomorphAt w hw').comp _ _ (hinr _)
        have h2 := hG.isLocalDiffeomorphAt_desc_right hf hw h1
        have h3 := (A.preserves_inr_extend H _).comp (hW.preservesAt w hw')
          ((hinr _).mdifferentiableAt (by simp))
          ((hW.isLocalDiffeomorphAt w hw').mdifferentiableAt (by simp))
        exact ⟨h2, (hG.preservesAt_right w hw).of_comp_right
          (h3.congr_of_eventuallyEq (.of_forall fun v => (hG.desc_right hf v).symm))
          (h2.mdifferentiableAt (by simp))
          ((hG.isLocalDiffeomorphAt_right w hw).mdifferentiableAt (by simp))⟩
  refine ⟨hG.desc f₁ f₂, ?_, hG.injective_desc hf (E.inl_injective.comp hV.injective)
    (E.inr_injective.comp hW.injective) fun w₁ w₂ he => ?_, (hG.range_desc hf).trans ?_,
    fun x hx => (hloc x hx).1, fun x hx => (hloc x hx).2, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩
    exact isEmptyElim p.2
  · obtain ⟨⟨t, y⟩, h1, h2⟩ := (A.inl_eq_inr_extend_iff H).1 he
    obtain rfl : t = a := le_antisymm
      (not_lt.1 fun h => hkr.le (mem_range_self w₁) ⟨(t, y), h, h1⟩)
      (not_lt.1 fun h => hW.range_eq.le (mem_range_self w₂) (.inl ⟨(t, y), h, h2⟩))
    refine ⟨y, hV.injective (h1.symm.trans ?_), hW.injective (h2.symm.trans ?_)⟩
    · exact (by rw [hf₁ le_rfl hε₁, sub_zero] : _ = k' (V.outCollar (halfLineMk 0, y)))
    · rw [hf₂ le_rfl hε₂, add_zero]
  · rw [between_ofFilling, range_comp, hkr, range_comp, hW.range_eq]
    have hdis (p) (hp : p.1 ≤ a) (q : ℝ × Y'.carrier) (hq : b < q.1) :
        H.inMap p ≠ H.outMap q := fun he =>
      disjoint_left.1 hW.disjoint ⟨p, hp, rfl⟩ ⟨q, hq.le, he.symm⟩
    refine subset_antisymm (union_subset ?_ ?_) fun z hz => ?_
    · rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, he⟩
      obtain ⟨p, rfl, hp⟩ := (A.inl_eq_inr_extend_iff H).1 he.symm
      exact hdis p (not_lt.1 fun h => hx ⟨p, h, rfl⟩) q hq hp
    · rintro _ ⟨x, hx, rfl⟩ ⟨q, hq, he⟩
      exact hx (.inr ⟨q, hq, E.inr_injective he⟩)
    · have hout (q) (hq : b < q.1) : E.inr (H.outMap q) ≠ z := fun he => hz ⟨q, hq, he⟩
      obtain ⟨x | x, rfl⟩ := E.surjective_proj z
      · by_cases hx : x ∈ A.endMap '' {p | a < p.1}
        · obtain ⟨p, hp, rfl⟩ := hx
          refine .inr ⟨H.inMap p, ?_, A.inr_inMap H p⟩
          rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
          · rw [H.injective_inMap he] at hq
            exact lt_asymm (show a < p.1 from hp) hq
          · exact hout q hq ((congrArg E.inr he).trans (A.inr_inMap H p))
        · exact .inl ⟨x, hx, rfl⟩
      · by_cases hx : x ∈ H.inMap '' {p | p.1 < a}
        · obtain ⟨p, hp, rfl⟩ := hx
          refine .inl ⟨A.endMap p, ?_, (A.inr_inMap H p).symm⟩
          rintro ⟨q, hq, he⟩
          rw [A.injective_endMap he] at hq
          exact lt_asymm (show p.1 < a from hp) hq
        · refine .inr ⟨x, ?_, rfl⟩
          rintro (h | ⟨q, hq, rfl⟩)
          · exact hx h
          · exact hout q hq rfl
  · obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    obtain ⟨ε', hε', hj'⟩ := hW.exists_outCollar
    exact ⟨min ε ε', lt_min hε hε', fun p hp =>
      (congrArg (hG.desc f₁ f₂) (he p (hp.trans_le (min_le_left _ _))).symm).trans
        ((hG.desc_right hf _).trans (congrArg E.inr (hj' p (hp.trans_le (min_le_right _ _)))))⟩

/-- **Extending a filling is gluing.**  Let the official bordism `V` from the empty manifold to `Y`
be the filling `A` up to the height `a`, and `W` the part of the open cobordism `H` from this height
on.  Then `V` glued to `W` is the filling `A`, extended by `H`. -/
theorem IsPart.exists_extend (hV : IsPart (ofFilling A) c a V k) (hW : IsPart H a b W j) :
    ∃ i, IsPart (ofFilling (A.extend H)) c b (V.glue W) i :=
  hV.exists_extend_of_isGluing hW (isGluing_glue V W)

end Published2.Links.OpenCobordism
