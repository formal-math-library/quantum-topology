/-
Coloured surfaces in the form of Turaev and Virelizier.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.PostColours
import Canon.Lemmas.TensorCat.GCrossed.ReversedUnit

/-!
# Coloured surfaces with products reversed

Turaev and Virelizier push a marked point `a` of a surface slightly in its tangent direction; its
tracks are the homotopy classes of paths to the pushed point `ã`, and the track `ρ` has a colour in
the degree of `ρ m_a^{±1} ρ⁻¹`, where the loop `m_a` runs around `a` in the direction of the
orientation.  A loop `β` gives an isomorphism from `u_{β ρ}` to `φ_{β⁻¹} u_ρ`.  These coloured
surfaces are those of the crossed category with products reversed and degrees inverted.

* `FurtherTheory.GraphHQFT.CrossedSurface`: coloured surfaces as they define them.
* `FurtherTheory.GraphHQFT.bijective_reversedSurface`,
  `FurtherTheory.GraphHQFT.ColouredSurface.exists_equiv_crossedSurface`: they are the coloured
  surfaces of the crossed category with products reversed.
-/

open Set CategoryTheory MonoidalCategory MonoidalOpposite MulOpposite TensorCat
open ComplementaryLemmas.PivotalFunctor (mopMapMonoidal)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace MarkedSurface

variable {M : MarkedSurface X x} {p : M.Point}

/-- The point `ã` next to a marked point `a`, pushed slightly in its tangent direction. -/
def nearby (a : M.marks) : ↥M.marksᶜ :=
  pushed (exists_isSmall a).choose_spec
    ⟨half_pos (exists_isSmall a).choose_spec.1, half_lt_self (exists_isSmall a).choose_spec.1⟩

variable (p) in
/-- A track of a marked point `a` as Turaev and Virelizier define it: a homotopy class of paths off
the marked points from the base point to `ã`. -/
abbrev NearbyTrack (a : M.marks) : Type :=
  Path.Homotopic.Quotient p.1 (nearby a)

/-- The pushed point is close to `a`. -/
theorem nearby_mem (a : M.marks) : (nearby a : M.M) ∈ punctured a (exists_isSmall a).choose :=
  pushed_mem _ _

/-- The loop `m_a` once around `a` from `ã`, in the direction of the orientation. -/
def circuit (a : M.marks) : Path (nearby a) (nearby a) where
  toFun s := ⟨turn (a : M.M) (nearby a) (((M.orientation.sign a : ℤ) : ℝ) * (2 * Real.pi * s)),
    punctured_subset (exists_isSmall a).choose_spec
      (turn_mem (exists_isSmall a).choose_spec (nearby_mem a) _)⟩
  continuous_toFun := ((continuousOn_turn (exists_isSmall a).choose_spec).comp_continuous
    (f := fun s : unitInterval =>
      ((nearby a : M.M), ((M.orientation.sign a : ℤ) : ℝ) * (2 * Real.pi * s))) (by fun_prop)
        fun s => ⟨nearby_mem a, trivial⟩).subtype_mk _
  source' := Subtype.ext (turn_of_cos_eq_one (nearby_mem a).1 (by simp))
  target' := Subtype.ext (turn_of_cos_eq_one (nearby_mem a).1 (by
    rcases Int.units_eq_one_or (M.orientation.sign a) with h | h <;> simp [h]))

/-- The loop `m_a` to the power of the sign of `a`. -/
def signedCircuit (a : M.marks) : Path (nearby a) (nearby a) :=
  if M.sign a then circuit a else (circuit a).symm

/-- The element `μ_ρ` of a track `ρ`, as Turaev and Virelizier define it: along the track, around
the marked point by the loop `m_a` to the power of the sign of `a`, and back. -/
def NearbyTrack.meridian {a : M.marks} (ρ : NearbyTrack p a) : M.Loop p :=
  (ρ.trans (.mk (signedCircuit a))).trans ρ.symm

/-- Turning by an angle depends on its cosine and sine. -/
theorem turn_congr {a m : M.M} {θ θ' : ℝ} (hc : Real.cos θ = Real.cos θ')
    (hs : Real.sin θ = Real.sin θ') : turn a m θ = turn a m θ' := by
  rw [turn, turn, hc, hs]

/-- It runs against the loop whose class has the degree of the colours of the library. -/
theorem signedCircuit_eq (a : M.marks) :
    signedCircuit a = (spin (exists_isSmall a).choose_spec (nearby_mem a)).symm := by
  refine Path.ext (funext fun s => Subtype.ext ?_)
  by_cases h : M.sign a
  · rw [signedCircuit, if_pos h]
    have e : spinSign a * (2 * Real.pi * (unitInterval.symm s : ℝ)) =
        ((M.orientation.sign a : ℤ) : ℝ) * (2 * Real.pi * s) -
          ((M.orientation.sign a : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [spinSign, if_pos h, unitInterval.coe_symm_eq]
      ring
    refine turn_congr ?_ ?_ <;> rw [e] <;>
      rcases Int.units_eq_one_or (M.orientation.sign a) with h' | h' <;> rw [h'] <;> simp
  · rw [signedCircuit, if_neg h]
    refine congrArg (turn (a : M.M) (nearby a)) ?_
    rw [spinSign, if_neg h, one_mul]

/-- The tracks of Turaev and Virelizier are the homotopy classes of paths that arrive in `a` from
its tangent direction. -/
def nearbyEquiv {a : M.marks} : NearbyTrack p a ≃ M.Track p a :=
  .ofBijective _ (Track.ofPath_bijective _ _)

/-- This is compatible with loops at the base point. -/
theorem nearbyEquiv_trans {a : M.marks} (β : M.Loop p) (ρ : NearbyTrack p a) :
    nearbyEquiv (p := p) (a := a) (β.trans ρ) = (nearbyEquiv ρ).comp β :=
  Track.ofPath_trans _ _ β ρ

/-- This is compatible with loops at the base point. -/
theorem nearbyEquiv_symm_comp {a : M.marks} (β : M.Loop p) (τ : M.Track p a) :
    nearbyEquiv.symm (τ.comp β) = β.trans (nearbyEquiv.symm τ) := by
  rw [Equiv.symm_apply_eq, nearbyEquiv_trans, Equiv.apply_symm_apply]

variable {G : Type w'} [Group G] (ψ : FundamentalGroup.Concat X x ≃* G)

/-- The element `μ_ρ` of Turaev and Virelizier is inverse to the one with reversed products. -/
theorem elem_nearbyTrack_meridian {a : M.marks} (ρ : NearbyTrack p a) :
    elem ψ ρ.meridian = (elem ψ (nearbyEquiv ρ).meridian)⁻¹ := by
  induction ρ using Path.Homotopic.Quotient.ind with | mk δ =>
  have h : (nearbyEquiv (.mk δ : NearbyTrack p a)).meridian =
      .mk ((δ.trans (spin (exists_isSmall a).choose_spec (nearby_mem a))).trans δ.symm) :=
    Track.isMeridian_iff.1 (isMeridian_ofPath _ _ δ)
  rw [h, ← elem_symm, NearbyTrack.meridian, signedCircuit_eq]
  refine congrArg (elem ψ) ?_
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg Path.Homotopic.Quotient.mk
    (?_ : _ = ((δ.trans (spin _ _)).trans δ.symm).symm))
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]

end MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A coloured `G`-surface as Turaev and Virelizier define it, by a graded category with a crossing
`φ` in their form. -/
structure CrossedSurface (γ : Grading G C) (φ : GroupAction Gᵐᵒᵖ C)
    (ψ : FundamentalGroup.Concat X x ≃* G) extends MarkedSurface X x where
  /-- The colour `u_ρ` of a track. -/
  colour {p : toMarkedSurface.Point} {a : marks} (ρ : MarkedSurface.NearbyTrack p a) : C
  colour_mem {p : toMarkedSurface.Point} {a : marks} (ρ : MarkedSurface.NearbyTrack p a) :
    γ.component (MarkedSurface.elem ψ ρ.meridian) (colour ρ)
  /-- The isomorphism `u_{β, ρ}` from `u_{β ρ}` to `φ_{β⁻¹} u_ρ`, where `ρ'` is the track `β ρ` and
  `b` the inverse of the element of `β`. -/
  iso {p : toMarkedSurface.Point} {a : marks} (β : toMarkedSurface.Loop p)
    (ρ ρ' : MarkedSurface.NearbyTrack p a) (hρ : β.trans ρ = ρ') (b : G)
    (hb : (MarkedSurface.elem ψ β)⁻¹ = b) : colour ρ' ≅ (φ.F (op b)).obj (colour ρ)
  iso_refl {p : toMarkedSurface.Point} {a : marks} (ρ : MarkedSurface.NearbyTrack p a) (hρ hb) :
    iso (.refl p.1) ρ ρ hρ 1 hb = (φ.unitIso.app (colour ρ)).symm
  iso_trans {p : toMarkedSurface.Point} {a : marks} (β δ : toMarkedSurface.Loop p)
    (ρ ρ' ρ'' : MarkedSurface.NearbyTrack p a) (b d : G) (hβ hδ hβδ hb hd hbd) :
    iso (β.trans δ) ρ ρ'' hβδ (d * b) hbd =
      iso β ρ' ρ'' hβ b hb ≪≫ (φ.F (op b)).mapIso (iso δ ρ ρ' hδ d hd) ≪≫
        (φ.γ (op b) (op d)).app (colour ρ)

attribute [local instance] mopPreadditiveStructure mopLinearStructure mopMapMonoidal

variable {γ : Grading G C} {φ : GroupAction Gᵐᵒᵖ C} {ψ : FundamentalGroup.Concat X x ≃* G}
  (B : GBraiding k γ φ)

open MarkedSurface (nearbyEquiv nearbyEquiv_trans nearbyEquiv_symm_comp)

/-- The coloured surface with the crossed category with products reversed. -/
def CrossedSurface.reversed (M : CrossedSurface γ φ ψ) : ColouredSurface B.reversed ψ where
  toMarkedSurface := M.toMarkedSurface
  colour τ := .mop (M.colour (nearbyEquiv.symm τ))
  colour_mem τ μ h := by
    have h₁ := M.colour_mem (nearbyEquiv.symm τ.track)
    rwa [MarkedSurface.elem_nearbyTrack_meridian, Equiv.apply_symm_apply,
      MarkedSurface.Track.isMeridian_iff.1 h] at h₁
  iso β τ τ' hτ a ha := (M.iso β (nearbyEquiv.symm τ) (nearbyEquiv.symm τ')
    (by rw [← hτ, nearbyEquiv_symm_comp]) a⁻¹ (congrArg _ ha)).mop
  iso_refl τ hτ ha := (φ.eq_unitIso_iff fun b h => M.iso (.refl _) (nearbyEquiv.symm τ)
    (nearbyEquiv.symm τ) (Path.Homotopic.Quotient.refl_trans _) b (by rw [ha, inv_one, h])).1
      (M.iso_refl _ _ _)
  iso_trans β δ τ τ' τ'' a b hβ hδ hβδ ha hb hab :=
    (φ.eq_comp_iff (fun c h => M.iso (β.trans δ) (nearbyEquiv.symm τ) (nearbyEquiv.symm τ'')
      (by rw [← hβδ, nearbyEquiv_symm_comp]) c (by rw [hab, mul_inv_rev, h])) _ _).1
        (M.iso_trans β δ _ (nearbyEquiv.symm τ') _ a⁻¹ b⁻¹ _ _ _ _ _ _)

/-- A coloured surface is given by its colours and isomorphisms. -/
theorem ColouredSurface.eq_of_id {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] {S : BraidedGCrossed k G D} (N : ColouredSurface S ψ)
    {f : ∀ {p : N.Point} {a : N.marks}, N.Track p a → N.Track p a} (hf : ∀ {p a} τ, @f p a τ = τ)
    {hc i hr ht} (hi : ∀ {p a} β τ τ' hτ b hb, @i p a β τ τ' hτ b hb =
      N.iso β (f τ) (f τ') (by rw [hf, hf, hτ]) b hb) :
    ColouredSurface.mk N.toMarkedSurface (fun τ => N.colour (f τ)) hc @i hr ht = N := by
  obtain rfl : @f = fun {_ _} τ => τ := by
    funext p a τ
    exact hf τ
  obtain rfl : @i = @N.iso := by
    funext p a β τ τ' hτ b hb
    exact hi β τ τ' hτ b hb
  rfl

/-- **The coloured surfaces of Turaev and Virelizier are those of the crossed category with products
reversed**: reversing the products is a bijection between them. -/
theorem bijective_reversedSurface :
    Function.Bijective fun M : CrossedSurface γ φ ψ => M.reversed B := by
  constructor
  · rintro ⟨M, c, hc, i, hr, ht⟩ ⟨M', c', hc', i', hr', ht'⟩ h
    obtain rfl : M = M' := congrArg ColouredSurface.toMarkedSurface h
    unfold CrossedSurface.reversed at h
    injection h with _ h₁ h₂
    obtain rfl : @c = @c' := by
      funext p a ρ
      have h := congrArg unmop (congrFun (congrFun (congrFun h₁ p) a) (nearbyEquiv ρ))
      rwa [Equiv.symm_apply_apply] at h
    have h₂ := eq_of_heq h₂
    obtain rfl : @i = @i' := by
      funext p a β ρ ρ' hρ b hb
      obtain ⟨b, rfl⟩ : ∃ a, a⁻¹ = b := ⟨b⁻¹, inv_inv b⟩
      obtain ⟨τ, rfl⟩ := nearbyEquiv.symm.surjective ρ
      obtain ⟨τ', rfl⟩ := nearbyEquiv.symm.surjective ρ'
      have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        h₂ p) a) β) τ) τ') (nearbyEquiv.symm.injective (by rw [nearbyEquiv_symm_comp, hρ]))) b)
          (inv_injective hb)
      exact congrArg Iso.unmop h
    rfl
  · intro N
    choose i hi using fun p a (β : N.Loop p) (ρ ρ' : MarkedSurface.NearbyTrack p a)
        (hρ : β.trans ρ = ρ') => exists_family_inv
      (T := fun b => (MarkedSurface.elem ψ β)⁻¹ = b →
        (unmop (N.colour (nearbyEquiv ρ')) ≅ (φ.F (op b)).obj (unmop (N.colour (nearbyEquiv ρ)))))
      fun a h => (N.iso β (nearbyEquiv ρ) (nearbyEquiv ρ') (by rw [← hρ, nearbyEquiv_trans]) a
        (inv_injective h)).unmop
    refine ⟨⟨N.toMarkedSurface, fun ρ => unmop (N.colour (nearbyEquiv ρ)), fun ρ => ?_,
      fun {p a} => i p a, fun ρ hρ hb => ?_,
      fun β δ ρ ρ' ρ'' b d hβ hδ hβδ hb hd hbd => ?_⟩, N.eq_of_id ?_ ?_⟩
    · rw [MarkedSurface.elem_nearbyTrack_meridian]
      generalize nearbyEquiv ρ = τ
      induction τ using Quot.ind with | mk τ =>
      exact N.colour_mem τ _ (MarkedSurface.Track.isMeridian_iff.2 rfl)
    · refine (φ.eq_unitIso_iff fun b h => i _ _ _ ρ ρ hρ b (hb.trans h)).2 ?_
      rw [hi]
      exact N.iso_refl _ _ _
    · obtain ⟨b, rfl⟩ : ∃ a, a⁻¹ = b := ⟨b⁻¹, inv_inv b⟩
      obtain ⟨d, rfl⟩ : ∃ a, a⁻¹ = d := ⟨d⁻¹, inv_inv d⟩
      refine (φ.eq_comp_iff (fun c h => i _ _ _ ρ ρ'' hβδ c (hbd.trans h)) _ _).2 ?_
      rw [hi, hi, hi]
      exact N.iso_trans β δ _ (nearbyEquiv ρ') _ b d _ _ _ _ _ _
    · exact fun τ => nearbyEquiv.apply_symm_apply τ
    · exact fun β τ τ' hτ b hb => congrArg Iso.mop (congrFun (hi _ _ β _ _ _ b) (congrArg _ hb))

/-- **The coloured surfaces of Turaev and Virelizier are coloured `G`-surfaces**
(`FurtherTheory.GraphHQFT.ColouredSurface`): those by a crossed category in their conventions are
the same as those by the crossed category with products reversed, with the same marked surface. -/
theorem ColouredSurface.exists_equiv_crossedSurface :
    ∃ e : CrossedSurface γ φ ψ ≃ ColouredSurface B.reversed ψ,
      ∀ M, e M = M.reversed B ∧ (e M).toMarkedSurface = M.toMarkedSurface :=
  ⟨.ofBijective _ (bijective_reversedSurface B), fun _ => ⟨rfl, rfl⟩⟩

end FurtherTheory.GraphHQFT
