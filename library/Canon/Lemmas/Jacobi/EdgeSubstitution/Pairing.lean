/-
Two-legged series glued at colours with link relations.
-/
import Canon.Jacobi.EdgeSubstitution
import Canon.Lemmas.Jacobi.GaussianParts.ColouredDiffOp
import Canon.Lemmas.Jacobi.ChordSubstitution.Word

/-!
# Gluing at colours with link relations

What is glued at the legs of one colour alone does not see the link relations of this colour.  So
the gluing of a product of one open diagram for each colour is defined on the space of diagrams
with link relations at all these colours.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

/-- The kinds of the sites of a diagram on the sites `S` with `n` more colours. -/
abbrev cutKinds {S : Type} (κ : S → SiteKind) (n : ℕ) (t : SiteKind) : S ⊕ Colour n → SiteKind :=
  Sum.elim κ fun _ => t

variable (k : Type*) [Field k] [CharZero k] {S : Type} (κ : S → SiteKind) {n : ℕ}

theorem cutKinds_inr (y : Colour n) :
    cutKinds κ n SiteKind.asterisk (Sum.inr y) = SiteKind.asterisk ∨
      (cutKinds κ n SiteKind.asterisk (Sum.inr y) = SiteKind.circledAsterisk ∧
        Subsingleton (Colour n)) :=
  Or.inl rfl

/-- The gluing of coloured diagrams into a diagram with free colours. -/
abbrev cutPairing : TangleSpace k (cutKinds κ n SiteKind.asterisk) →ₗ[k]
    TangleSpace k (colourKinds n) →ₗ[k] TangleSpace k κ :=
  gluingPairing k (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ)

/-- Gluing a product is gluing one factor after the other. -/
theorem cutPairing_diffOp (i : Colour n) (C : TangleDiagram Unit) (F : TangleDiagram (S ⊕ Colour n))
    (z : TangleSpace k (colourKinds n)) :
    cutPairing k κ (C.diffOp k (cutKinds κ n SiteKind.asterisk) (Sum.inr i) F) z =
      cutPairing k κ (of k _ F) (atChord k i (of k _ C) * z) := by
  induction z using TangleSpace.induction_on with
  | h0 => rw [mul_zero, map_zero, map_zero]
  | hadd a b ha hb => rw [mul_add, map_add, map_add, ha, hb]
  | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, ha]
  | hof W =>
    rw [colouredOpenAlgebra.mul_comm k n, atChord_of, colouredOpenAlgebra.of_mul_of]
    refine Eq.trans (TangleDiagram.map_diffOp k (Sum.inr i)
      ((cutPairing k κ).flip (of k (colourKinds n) W)) C F) ?_
    refine Eq.trans ?_ (gluingPairing_of_of k (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ) F
      (W.stack (C.colourLegs i))).symm
    rw [joinSum_eq_glueSum]
    set C' := C.colourLegs i with hC'
    have e : (W.stack C').forgetColours.glueSum k (cutKinds κ n SiteKind.asterisk)
          (fun l => Sum.inr ((W.stack C').site l)) F =
        (unionAt () W.forgetColours C'.forgetColours).glueSum k (cutKinds κ n SiteKind.asterisk)
          (Sum.elim (fun l => Sum.inr (W.site l)) fun l => Sum.inr (C'.site l)) F := by
      refine Eq.trans ?_ (glueSum_iso_left k (cutKinds κ n SiteKind.asterisk)
        (C := unionAt () W.forgetColours C'.forgetColours)
        (C' := (W.stack C').forgetColours) (Equiv.refl _) (Equiv.refl _)
        (Diagram.eq_map_sumCongr_refl _) _ F)
      exact congrArg (fun A => (W.stack C').forgetColours.glueSum k _ A F)
        (funext fun l => match l with
          | Sum.inl l => congrArg Sum.inr (stack_site_inl W C' l)
          | Sum.inr l => congrArg Sum.inr (stack_site_inr W C' l))
    rw [e, glueSum_unionAt_left, map_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hs : ∀ l : C'.L, C'.site l = i := fun l => C'.site_eq_of_mem (by
      change l ∈ if i = i then C.legs () else []
      rw [if_pos rfl]
      exact C.mem_legs_unit l)
    by_cases h : (∀ l, φ l ∈ F.legs (Sum.inr i)) ∧ C.GlueAdmissible F φ
    · have h' : (∀ l, φ l ∈ F.legs (Sum.inr (C'.site l))) ∧ C'.forgetColours.GlueAdmissible F φ :=
        ⟨fun l => Eq.mpr (congrArg (fun j => φ l ∈ F.legs (Sum.inr j)) (hs l)) (h.1 l), h.2⟩
      refine (dif_pos h).trans (Eq.trans ?_ (congrArg _ (dif_pos h')).symm)
      exact (gluingPairing_of_of k (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ)
        (C.glueInto F φ h.2) W).trans (congrArg _ (joinSum_eq_glueSum k _ W _))
    · have h' : ¬ ((∀ l, φ l ∈ F.legs (Sum.inr (C'.site l))) ∧
          C'.forgetColours.GlueAdmissible F φ) := fun h' => h
        ⟨fun l => Eq.mp (congrArg (fun j => φ l ∈ F.legs (Sum.inr j)) (hs l)) (h'.1 l), h'.2⟩
      exact (dif_neg h).trans ((congrArg _ (dif_neg h')).trans (map_zero _)).symm

/-- Gluing the empty diagram keeps the diagrams without coloured legs. -/
theorem cutPairing_one (F : TangleDiagram (S ⊕ Colour n)) :
    cutPairing k κ (of k _ F) 1 = F.skeletonClass k (cutKinds κ n SiteKind.asterisk) := by
  have : IsEmpty (TangleDiagram.empty (Colour n)).forgetColours.V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty (Colour n)).forgetColours.L := inferInstanceAs (IsEmpty Empty)
  refine (gluingPairing_of_of k (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ) F
    (TangleDiagram.empty _)).trans ?_
  have hj : (TangleDiagram.empty (Colour n)).joinSum k (cutKinds κ n SiteKind.asterisk) F =
      of k _ F := by
    unfold TangleDiagram.joinSum
    have φ₀ : (TangleDiagram.empty (Colour n)).forgetColours.L ↪ F.L :=
      ⟨fun l => isEmptyElim l, fun l => isEmptyElim l⟩
    rw [Fintype.sum_eq_single φ₀
        (fun φ hφ => absurd (DFunLike.ext _ _ fun l => isEmptyElim l) hφ),
      dif_pos ⟨fun _ l => isEmptyElim l, glueAdmissible_of_isEmpty _ F φ₀⟩]
    exact of_iso (iso_glueInto_of_isEmpty _ F φ₀ _ _)
  rw [hj]
  exact skeletonPart_of k _ _ F

/-- The gluing of one open diagram at each colour respects the link relations at the colours. -/
theorem exists_linkPairing (x : Colour n → OpenSpace k) (l : List (Colour n)) :
    ∃ Λ : TangleSpace k (cutKinds κ n SiteKind.circledAsterisk) →ₗ[k] TangleSpace k κ,
      ∀ F : TangleDiagram (S ⊕ Colour n), Λ (of k _ F) =
        cutPairing k κ (of k _ F) (l.map fun i => atChord k i (x i)).prod := by
  induction l with
  | nil =>
    refine ⟨TangleSpace.skeletonPart k (cutKinds κ n SiteKind.circledAsterisk)
      fun _ => Or.inr rfl, fun F => ?_⟩
    rw [List.map_nil, List.prod_nil, cutPairing_one]
    exact skeletonPart_of k _ _ F
  | cons i l ih =>
    obtain ⟨Λ, hΛ⟩ := ih
    refine ⟨Λ ∘ₗ diffOp k (Sum.inr i) (Or.inr rfl) (x i), fun F => ?_⟩
    rw [LinearMap.comp_apply, List.map_cons, List.prod_cons]
    generalize x i = y
    induction y using TangleSpace.induction_on with
    | h0 => rw [map_zero, map_zero, zero_mul, map_zero, LinearMap.zero_apply, map_zero]
    | hadd a b ha hb =>
      rw [map_add, map_add, add_mul, map_add, LinearMap.add_apply, map_add, ha, hb]
    | hsmul r a ha => rw [map_smul, map_smul, smul_mul_assoc, map_smul, LinearMap.smul_apply,
        map_smul, ha]
    | hof C =>
      rw [diffOp_of_of, ← cutPairing_diffOp, TangleDiagram.map_diffOp]
      refine Eq.trans ?_ (TangleDiagram.map_diffOp k (Sum.inr i) ((cutPairing k κ).flip _) C F).symm
      exact Finset.sum_congr rfl fun φ _ => by
        split_ifs
        · exact hΛ _
        · rfl

/-! ### Other names of the colours -/

/-- The diagram with its colours renamed by `σ`. -/
def permColours (σ : Equiv.Perm (Colour n)) (F : TangleDiagram (S ⊕ Colour n)) :
    TangleDiagram (S ⊕ Colour n) where
  V := F.V
  L := F.L
  graph := F.graph
  legs t := F.legs (Equiv.sumCongr (Equiv.refl S) σ.symm t)
  legs_nodup t := F.legs_nodup _
  legs_disjoint t t' h := F.legs_disjoint _ _ fun e => h ((Equiv.injective _) e)
  legs_cover a := by
    obtain ⟨t, ht⟩ := F.legs_cover a
    exact ⟨Equiv.sumCongr (Equiv.refl S) σ t, by rcases t with t | t <;> simpa using ht⟩
  linked_leg := F.linked_leg

/-- The gluing does not depend on the names of the colours. -/
theorem cutPairing_permColours (σ : Equiv.Perm (Colour n)) (F : TangleDiagram (S ⊕ Colour n))
    (z : TangleSpace k (colourKinds n)) :
    cutPairing k κ (of k _ (permColours σ F)) (GaussianParts.recolourHom (k := k) σ z) =
      cutPairing k κ (of k _ F) z := by
  classical
  induction z using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | hsmul r a ha => rw [map_smul, map_smul, map_smul, ha]
  | hof W =>
    rw [recolourHom_of_perm]
    refine (gluingPairing_of_of k (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ)
      (permColours σ F) (recolourDiagram σ W)).trans (Eq.trans ?_ (gluingPairing_of_of k
        (cutKinds κ n SiteKind.asterisk) (cutKinds_inr κ) F W).symm)
    unfold joinSum
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have hj : (recolourDiagram σ W).IsJoining (permColours σ F) φ ↔ W.IsJoining F φ := by
      refine and_congr ⟨fun H y l hl => ?_, fun H y l hl => H _ l hl⟩ Iff.rfl
      have h := H (σ y) l (by change l ∈ W.legs (σ.symm (σ y)); rwa [σ.symm_apply_apply])
      change φ l ∈ F.legs (Sum.inr (σ.symm (σ y))) at h
      rwa [σ.symm_apply_apply] at h
    have hf : ∀ C : TangleDiagram (S ⊕ Colour n),
        TangleSpace.skeletonPart k (cutKinds κ n SiteKind.asterisk)
          (fun y => (cutKinds_inr κ y).imp_right And.left) (of k _ C) = C.skeletonClass k _ :=
      fun C => skeletonPart_of k _ _ C
    by_cases hφ : W.IsJoining F φ
    · refine (congrArg _ (dif_pos (hj.mpr hφ))).trans (Eq.trans ?_ (congrArg _ (dif_pos hφ)).symm)
      refine (hf _).trans (Eq.trans ?_ (hf _).symm)
      unfold skeletonClass
      have hn : (∀ y, (glueInto (recolourDiagram σ W).forgetColours (permColours σ F) φ
          (hj.mpr hφ).2).numLegs (Sum.inr y) = 0) ↔
          ∀ y, (glueInto W.forgetColours F φ hφ.2).numLegs (Sum.inr y) = 0 := by
        refine ⟨fun H y => ?_, fun H y => H (σ.symm y)⟩
        have h1 := H (σ y)
        change ((F.legs (Sum.inr (σ.symm (σ y)))).filterMap _).length = 0 at h1
        rwa [σ.symm_apply_apply] at h1
      by_cases h0 : ∀ y, (glueInto W.forgetColours F φ hφ.2).numLegs (Sum.inr y) = 0
      · rw [dif_pos h0, dif_pos (hn.mpr h0)]
        rfl
      · rw [dif_neg h0, dif_neg fun h => h0 (hn.mp h)]
    · refine (congrArg _ (dif_neg fun h => hφ (hj.mp h))).trans (Eq.trans ?_
        (congrArg _ (dif_neg hφ)).symm)
      exact (map_zero _).trans (map_zero _).symm

end Jacobi

end
