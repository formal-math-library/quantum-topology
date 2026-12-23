/-
Dotted annuli in the theory of colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringBraids
import Canon.Lemmas.Lasagna.PairStrands
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc
import Canon.Lemmas.StatementNotions.CabledColimit.Pieces

/-!
# Colourings of dotted annuli

In the theory of colourings a dotted annulus gives the two new parallels one colour, with a weight
for each colour.

## Main results

* `StatementNotions.exists_annulusColours`: the colourings of the surface.
* `StatementNotions.stateSum_dottedAnnulus`: the sum over them.
* `StatementNotions.sum_values_dottedAnnulus`: a weighted sum over the colourings of the outer cable.
-/

open scoped Manifold ContDiff DirectSum
open Lasagna Metric Set
open FloerLinks.ColouringTheory

noncomputable section

namespace StatementNotions

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {C : Type} [Fintype C] {R : Type} [CommRing R]

/-- The annulus born along a component. -/
def bornAnnulus (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) : Set E4 :=
  {x | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1, x = bornRadius s • (T i (t, bornArc k i s) : E4)}

/-- The annulus is compact and connected and does not meet the old strands. -/
theorem bornAnnulus_spec (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m) :
    IsClosed (bornAnnulus T k i) ∧ IsPreconnected (bornAnnulus T k i) ∧ ∀ a : Strand k,
      Disjoint (sheet T (fun (a : Strand k) _ => a.point) a) (bornAnnulus T k i) := by
  let F : ℝ × ℝ → E4 := fun q => bornRadius q.2 • (T i (q.1, bornArc k i q.2) : E4)
  have hF : Continuous F := by
    have h1 : Continuous bornRadius := by unfold bornRadius; fun_prop
    have h2 : Continuous (bornArc k i) := by unfold bornArc; fun_prop
    exact (h1.comp continuous_snd).smul (continuous_subtype_val.comp
      ((T.contMDiff i).continuous.comp (continuous_fst.prodMk (h2.comp continuous_snd))))
  have e : bornAnnulus T k i = F '' (univ ×ˢ Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨t, s, hs, rfl⟩
      exact ⟨(t, s), ⟨trivial, hs⟩, rfl⟩
    · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨t, s, hs, rfl⟩
  have e' : bornAnnulus T k i = F '' (Icc 0 (2 * Real.pi) ×ˢ Icc 0 1) := by
    rw [e]
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
    have h := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    refine ⟨(toIcoMod Real.two_pi_pos 0 t, s), ⟨⟨h.1, by simpa using h.2.le⟩, hs⟩, ?_⟩
    have hp : Function.Periodic (fun u : ℝ => T i (u, bornArc k i s)) (2 * Real.pi) :=
      fun u => T.periodic i u _
    show bornRadius s • (T i (toIcoMod Real.two_pi_pos 0 t, bornArc k i s) : E4) = _
    rw [toIcoMod, zsmul_eq_mul]
    exact congrArg (fun p : sphere (0 : E4) 1 => bornRadius s • (p : E4)) (hp.sub_int_mul_eq _)
  refine ⟨e' ▸ ((isCompact_Icc.prod isCompact_Icc).image hF).isClosed,
    e ▸ (isPreconnected_univ.prod isPreconnected_Icc).image _ hF.continuousOn, fun a => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨t, ρ, hρ, rfl⟩ ⟨u, s, hs, e⟩
  have hn : ∀ (r : ℝ) (p : sphere (0 : E4) 1), 0 < r → ‖r • (p : E4)‖ = r := fun r p hr => by
    simp [norm_smul, abs_of_pos hr]
  have hr : 0 < bornRadius s := by
    unfold bornRadius
    linarith [Real.sin_le_one (Real.pi * s)]
  have h1 : ρ = bornRadius s := by
    have := congrArg norm e
    rwa [hn _ _ (by linarith [hρ.1]), hn _ _ hr] at this
  rw [h1] at e
  obtain ⟨hi, hw, -⟩ := T.injective (Subtype.ext (smul_right_injective E4 hr.ne' e))
  exact BornSphere.bornArc_ne_point k i hs hi hw.symm

/-- A sheet of a standing strand is connected and not empty. -/
theorem isPreconnected_sheet (T : Knot.Tube L) (a : Strand k) :
    IsPreconnected (sheet T (fun (a : Strand k) _ => a.point) a) ∧
      ∀ t, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ρ • (T a.1 (t, a.point) : E4) ∈
        sheet T (fun (a : Strand k) _ => a.point) a := by
  have e : sheet T (fun (a : Strand k) _ => a.point) a =
      (fun q : ℝ × ℝ => q.2 • (T a.1 (q.1, a.point) : E4)) '' (univ ×ˢ Icc (1 / 2) 1) := by
    ext x
    constructor
    · rintro ⟨t, ρ, hρ, rfl⟩
      exact ⟨(t, ρ), ⟨trivial, hρ⟩, rfl⟩
    · rintro ⟨⟨t, ρ⟩, ⟨-, hρ⟩, rfl⟩
      exact ⟨t, ρ, hρ, rfl⟩
  refine ⟨e ▸ (isPreconnected_univ.prod isPreconnected_Icc).image _ (Continuous.continuousOn ?_),
    fun t ρ hρ => ⟨t, ρ, hρ, rfl⟩⟩
  exact continuous_snd.smul (continuous_subtype_val.comp
    ((T.contMDiff a.1).continuous.comp (continuous_fst.prodMk continuous_const)))

omit [Fintype C] in
/-- **A colouring of the surface of a dotted annulus** is a colour for each old strand and one for
the annulus. -/
theorem exists_annulusColours {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable T k) (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i) :
    ∃ e : LocallyConstant E.surface.carrier C ≃ (Option (Strand k) → C), ∀ f,
      inp E none f = LocallyConstant.const _ (e f none) ∧
      inp E (some ()) f = (colours T).symm (fun a => e f (some a)) ∧
      (∀ a, colours T (out E f) (Strand.old i a) = e f (some a)) ∧
      ∀ b, colours T (out E f) (Strand.born k i b) = e f none := by
  classical
  obtain ⟨hhalf, hmeet, hflat, hcar, -⟩ := hE
  obtain ⟨hAc, hA, hdisj⟩ := bornAnnulus_spec T k i
  have hS : (E.ball none).toFun '' closedBall 0 1 ∩
      (strandCylinders T (fun (a : Strand k) _ => a.point) ∪ bornAnnulus T k i) ⊆
        bornAnnulus T k i := hmeet.subset.trans hflat
  have hsheet : ∀ a : Strand k, sheet T (fun (a : Strand k) _ => a.point) a ⊆ E.surface.carrier :=
    fun a x hx => hcar.superset ⟨.inl ⟨a, hx⟩, fun hb => Set.disjoint_left.1 (hdisj a) hx
      (hS ⟨image_mono ball_subset_closedBall hb, .inl ⟨a, hx⟩⟩)⟩
  have hdot : ∀ p : (roundUnknot).carrier, (E.ball none).sphereMap p ∈ bornAnnulus T k i :=
    fun p => by
      have h := (E.inter_image' none).superset ⟨p, p.2, rfl⟩
      exact hS ⟨h.2, (hcar.subset h.1).1⟩
  let P : Option (Strand k) → Set E.surface.carrier := fun o =>
    Subtype.val ⁻¹' o.elim (bornAnnulus T k i) (sheet T fun (a : Strand k) _ => a.point)
  have hpre : ∀ {B : Set E4}, IsPreconnected (B ∩ E.surface.carrier) →
      IsPreconnected (Subtype.val ⁻¹' B : Set E.surface.carrier) := fun {B} hB => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_comm]
    exact hB
  have hcl : ∀ o, IsClosed (P o) := by
    rintro (_ | a)
    · exact hAc.preimage continuous_subtype_val
    · exact (isClosed_sheet T (γ := fun (a : Strand k) _ => a.point) (a := a)
        continuous_const).preimage continuous_subtype_val
  have hcon : ∀ o, IsPreconnected (P o) := by
    rintro (_ | a)
    · exact hpre (isPreconnected_inter_carrier E none isPreconnected_roundUnknot.1
        isPreconnected_roundUnknot.2 hA hAc subset_union_right hS hcar)
    · refine hpre (B := sheet T (fun (a : Strand k) _ => a.point) a) ?_
      rw [inter_eq_left.2 (hsheet a)]
      exact (isPreconnected_sheet T a).1
  obtain ⟨p₀, hp₀⟩ := isPreconnected_roundUnknot.2
  have hne : ∀ o, (P o).Nonempty := by
    rintro (_ | a)
    · exact ⟨⟨_, mapsTo_inp E none hp₀⟩, hdot ⟨p₀, hp₀⟩⟩
    · have h := (isPreconnected_sheet T a).2 0 1 ⟨by norm_num, le_rfl⟩
      exact ⟨⟨_, hsheet a h⟩, h⟩
  have hcov : ∀ x, ∃ o, x ∈ P o := fun x => by
    rcases (hcar.subset x.2).1 with ⟨a, hx⟩ | hx
    · exact ⟨some a, hx⟩
    · exact ⟨none, hx⟩
  have hun : ∀ o o' x, x ∈ P o → x ∈ P o' → o = o' := by
    rintro (_ | a) (_ | b) x ho ho'
    · rfl
    · exact absurd ho (Set.disjoint_left.1 (hdisj b) ho')
    · exact absurd ho' (Set.disjoint_left.1 (hdisj a) ho)
    · exact congrArg some
        (sheet_unique T (fun a b _ _ hi he => Strand.point_injective hi he) ho ho')
  obtain ⟨e, he⟩ := exists_pieceColours (C := C) hcl hcon hne hcov hun
  refine ⟨e, fun f => ⟨LocallyConstant.ext fun p => he f none _ (hdot p),
    (colours T).eq_symm_apply.2 (funext fun a => he f (some a) _ ?_),
    fun a => he f (some a) _ ?_, fun b => he f none _ ?_⟩⟩
  · show (E.ball (some ())).toFun (strandCurve T a 0 : E4) ∈
      sheet T (fun (a : Strand k) _ => a.point) a
    rw [hhalf _ (sphere_subset_closedBall (strandCurve T a 0).2)]
    exact (isPreconnected_sheet T a).2 _ _ ⟨le_rfl, by norm_num⟩
  · have h := (isPreconnected_sheet T a).2 ((Strand.old i a).direction * 0) 1 ⟨by norm_num, le_rfl⟩
    rwa [one_smul, ← Strand.point_old (i := i) a] at h
  · obtain ⟨h0, h1⟩ := bornArc_ends k i
    cases b
    · exact ⟨_, 1, right_mem_Icc.2 zero_le_one, by simp [bornRadius, h1, strandCurve]; rfl⟩
    · exact ⟨_, 0, left_mem_Icc.2 zero_le_one, by simp [bornRadius, h0, strandCurve]; rfl⟩

/-- **A dotted annulus on colourings**: the two new strands have one colour, whose value at the
label of the ball is a factor. -/
theorem stateSum_dottedAnnulus [DecidableEq C]
    {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable T k) (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i)
    (u : ∀ b : Option Unit, LocallyConstant
      (b.elim roundUnknot fun _ => cable T k : SphereLink).carrier C → R)
    (c : LocallyConstant (cable T (addPair k i)).carrier C) :
    stateSum E u c =
      if colours T c (Strand.born k i true) = colours T c (Strand.born k i false) then
        u none (LocallyConstant.const _ (colours T c (Strand.born k i true))) *
          u (some ()) ((colours T).symm fun a => colours T c (Strand.old i a)) else 0 := by
  obtain ⟨e, he⟩ := exists_annulusColours (C := C) hE
  split_ifs with h
  · have hout : ∀ f, out E f = c ↔ e f = fun o => o.elim (colours T c (Strand.born k i true))
        fun a => colours T c (Strand.old i a) := fun f => by
      refine ⟨?_, fun hf => (colours T).injective (funext fun s => ?_)⟩
      · rintro rfl
        exact funext fun o => o.rec ((he f).2.2.2 true).symm fun a => ((he f).2.2.1 a).symm
      · rcases Strand.old_or_born s with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
        · exact ((he f).2.2.1 a).trans (congrFun hf (some a))
        · exact ((he f).2.2.2 false).trans ((congrFun hf none).trans h)
        · exact ((he f).2.2.2 true).trans (congrFun hf none)
    rw [stateSum, Finset.sum_eq_single_of_mem (e.symm _) ((mem_extensions E).2
      ((hout _).2 (e.apply_symm_apply _))) fun f hf hne =>
        absurd (e.eq_symm_apply.2 ((hout f).1 ((mem_extensions E).1 hf))) hne,
      Fintype.prod_option, Fintype.prod_unique, (he _).1, e.apply_symm_apply]
    refine congrArg (_ * u (some ()) ·) ((he _).2.1.trans ?_)
    rw [e.apply_symm_apply]
    rfl
  · refine Finset.sum_eq_zero fun f hf => absurd ?_ h
    rw [← (mem_extensions E).1 hf, (he f).2.2.2, (he f).2.2.2]

/-- One colour for the two new parallels. -/
def extendColours {C : Type*} (i : Fin m) (c : C) (χ : Strand k → C) : Strand (addPair k i) → C :=
  Function.extend (Strand.old i) χ fun _ => c

@[simp] theorem extendColours_old {C : Type*} (i : Fin m) (c : C) (χ : Strand k → C)
    (a : Strand k) : extendColours i c χ (Strand.old i a) = χ a :=
  Strand.old_injective.extend_apply _ _ a

@[simp] theorem extendColours_born {C : Type*} (i : Fin m) (c : C) (χ : Strand k → C) (b : Bool) :
    extendColours i c χ (Strand.born k i b) = c :=
  Function.extend_apply' _ _ _ fun ⟨a, h⟩ => Strand.old_ne_born a b h

/-- A colouring that gives the two new parallels one colour extends one of the others. -/
theorem extendColours_eq {C : Type*} {ψ : Strand (addPair k i) → C}
    (h : ψ (Strand.born k i true) = ψ (Strand.born k i false)) :
    extendColours i (ψ (Strand.born k i true)) (fun a => ψ (Strand.old i a)) = ψ := by
  refine funext fun a => ?_
  rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨_ | _, rfl⟩
  · exact extendColours_old ..
  · exact (extendColours_born ..).trans h
  · exact extendColours_born ..

/-- **A weighted sum over the colourings** of the outer cable of a dotted annulus, for weights that
do not change with a new pair of one colour: it is the sum for the inner cable if the values of the
label have the sum `1`. -/
theorem sum_values_dottedAnnulus {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ =>
      cable T k) (cable T (addPair k i))} (hE : E.IsDottedAnnulus T i)
    {x : (colouringTheory C R).space roundUnknot (0, ((1 : ℕ) : ℤ) - 1)}
    (hx : ∑ c, values C R roundUnknot _ x (LocallyConstant.const _ c) = 1) (d : ℤ × ℤ)
    (v : (colouringTheory C R).space (cable T k) d)
    {M : Type*} [AddCommGroup M] [Module R M] {w : (Strand (addPair k i) → C) → M}
    {w' : (Strand k → C) → M} (hw : ∀ c χ, w (extendColours i c χ) = w' χ) :
    letI := optionOrder Unit
    ∑ ψ, values C R (cable T (addPair k i)) _ ((colouringTheory C R).evaluate E
        (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d) fun b => match b with
          | none => x
          | some () => v) ((colours T).symm ψ) • w ψ =
      ∑ χ, values C R (cable T k) d v ((colours T).symm χ) • w' χ := by
  classical
  let := optionOrder Unit
  let u : C → R := fun c => values C R roundUnknot _ x (LocallyConstant.const _ c)
  have key : ∀ ψ, values C R (cable T (addPair k i)) _ ((colouringTheory C R).evaluate E
      (fun b : Option Unit => b.elim (0, ((1 : ℕ) : ℤ) - 1) fun _ => d) fun b => match b with
        | none => x
        | some () => v) ((colours T).symm ψ) =
      if ψ (Strand.born k i true) = ψ (Strand.born k i false) then u (ψ (Strand.born k i true)) *
        values C R (cable T k) d v ((colours T).symm fun a => ψ (Strand.old i a)) else 0 := by
    intro ψ
    refine (congrFun (values_evaluation E _ _) _).trans ((stateSum_dottedAnnulus hE _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    rfl
  refine Eq.trans ?_ ((congrArg (· • ∑ χ, values C R (cable T k) d v ((colours T).symm χ) • w' χ)
    hx).trans (one_smul R _))
  rw [Finset.sum_smul_sum, ← Finset.sum_product']
  refine (Fintype.sum_of_injective (fun p : C × (Strand k → C) => extendColours i p.1 p.2)
    (fun p q h => ?_) _ _ (fun ψ hψ => ?_) fun p => ?_).symm
  · refine Prod.ext ?_ (funext fun a => ?_)
    · simpa using congrFun h (Strand.born k i true)
    · simpa using congrFun h (Strand.old i a)
  · rw [key, if_neg fun h => hψ ⟨(_, _), extendColours_eq h⟩, zero_smul]
  · refine (mul_smul _ _ _).symm.trans (congrArg₂ (· • ·) ?_ (hw _ _).symm)
    refine Eq.trans ?_ ((key _).trans (if_pos (by simp))).symm
    simp [u]

end StatementNotions

end
