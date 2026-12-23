/-
Pushed tangles in general position and official Morse drawings.
-/
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.GenericPush
import Canon.Lemmas.Links2.PlaneDrawing.Features

/-!
# Pushed tangles in general position

The proofs push the strands of a ribbon tangle, except near some of their ends, until the projection
of the moved parts is in general position and avoids some points and heights.  For an official Morse
drawing the strands are in general position in the sense of `Published2.PlaneDrawing.IsGeneric`, and
the moved parts are so when they avoid nothing.  If they avoid the points and the heights of some
vertices, they are in general position together with these vertices, up to the condition that the
vertices themselves have different heights.

## Main definition

* `Published2.Links.PlaneDrawing.movedPoints`: one parameter for each moved point.

## Main results

* `Published2.Links.PlaneDrawing.isGenericMoving_iff`: the two notions of general position agree.
* `Published2.Links.PlaneDrawing.isGeneric_iff`: the same for a drawing with vertices.
-/

open Set Function
open scoped ContDiff

namespace Published2.Links.PlaneDrawing

open Canon Canon.Skein.RibbonTangle
open Published2.PlaneDrawing (IsGeneric IsFeature IsDoublePoint deriv_height)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {η : ℝ} {p : G.Strand → ℝ → Space}

/-- One parameter for each moved point of a strand. -/
def movedPoints (G : Tangle κ Coupon) (η : ℝ) (e : G.Strand) : Set ℝ :=
  movingSet G η e ∩ paramSet G e

/-- The standard parameter of a point of a strand. -/
private noncomputable def standard (a : G.Strand × ℝ) : G.Strand × ℝ :=
  (a.1, Sum.elim (fun _ => Int.fract a.2) (fun _ => a.2) a.1)

private theorem exists_standard_eq (a : G.Strand × ℝ) : ∃ n : ℤ, (standard a).2 = a.2 + n := by
  obtain ⟨i | i, t⟩ := a
  · exact ⟨-⌊t⌋, by simp [standard, Int.fract, sub_eq_add_neg]⟩
  · exact ⟨0, by simp [standard]⟩

private theorem standard_mem {a : G.Strand × ℝ} (h : a.2 ∈ movingSet G η a.1) :
    (standard a).2 ∈ movedPoints G η (standard a).1 := by
  obtain ⟨i | i, t⟩ := a
  · exact ⟨⟨by simp [standard, EmbeddedRibbonGraph.domain], one_ne_zero⟩, Int.fract_nonneg t,
      Int.fract_lt_one t⟩
  · exact ⟨h, interior_subset h.1⟩

private theorem standard_ne {a b : G.Strand × ℝ} (h : IsApart G a b) : standard a ≠ standard b := by
  intro hab
  obtain ⟨m, hm⟩ := exists_standard_eq a
  obtain ⟨n, hn⟩ := exists_standard_eq b
  refine h (congrArg Prod.fst hab :) (m - n) ?_
  have := congrArg Prod.snd hab
  rw [hm, hn] at this
  push_cast
  linarith

private theorem isApart_of_ne {a b : G.Strand × ℝ} (ha : a.2 ∈ movedPoints G η a.1)
    (hb : b.2 ∈ movedPoints G η b.1) (h : a ≠ b) : IsApart G a b := by
  intro he n hn
  have hlt : |b.2 - a.2| < 1 := by
    obtain ⟨i | i, s⟩ := a <;> obtain ⟨j | j, t⟩ := b
    · exact abs_sub_lt_of_nonneg_of_lt hb.2.1 hb.2.2 ha.2.1 ha.2.2
    · cases he
    · cases he
    · have hs : s ∈ Ioo (0 : ℝ) 1 := interior_Icc.subset ha.1.1
      have ht : t ∈ Ioo (0 : ℝ) 1 := interior_Icc.subset hb.1.1
      exact abs_sub_lt_of_nonneg_of_lt ht.1.le ht.2 hs.1.le hs.2
  have hn0 : n = 0 := by
    rw [hn, add_sub_cancel_left] at hlt
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  exact h (Prod.ext he (by rw [hn, hn0, Int.cast_zero, add_zero]))

private theorem periodic_deriv {c : ℝ → ℝ × ℝ} (h : Periodic c 1) : Periodic (deriv c) 1 := by
  intro t
  rw [← deriv_comp_add_const, show (fun u => c (u + 1)) = c from funext h]

section Standard

variable (hper : ∀ i, Periodic (p (Sum.inl i)) 1) (a : G.Strand × ℝ)

include hper

/-- At the standard parameter the projected strand and its derivatives have the same values. -/
private theorem comp_standard (f : (ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ)
    (hf : ∀ c, Periodic c 1 → Periodic (f c) 1) :
    f (fun u => planePart (p (standard a).1 u)) (standard a).2 =
      f (fun u => planePart (p a.1 u)) a.2 := by
  obtain ⟨i | i, t⟩ := a
  · have h : Periodic (fun u => planePart (p (Sum.inl i) u)) 1 := fun u =>
      congrArg planePart (hper i u)
    have h' := (hf _ h).sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h'
  · rfl

private theorem planeCurve_standard : planeCurve p (standard a) = planeCurve p a :=
  comp_standard hper a id fun _ => id

private theorem planeVelocity_standard : planeVelocity p (standard a) = planeVelocity p a :=
  comp_standard hper a deriv fun _ => periodic_deriv

private theorem planeAcceleration_standard :
    planeAcceleration p (standard a) = planeAcceleration p a :=
  comp_standard hper a (fun c => deriv (deriv c)) fun _ h => periodic_deriv (periodic_deriv h)

end Standard

variable (hp : ∀ e, ContDiffOn ℝ ∞ (p e) (G.domain e)) (hper : ∀ i, Periodic (p (Sum.inl i)) 1)

include hp in
private theorem snd_planeAcceleration {a : G.Strand × ℝ} (ha : a.2 ∈ movingSet G η a.1) :
    deriv (fun r => (deriv (fun u => planePart (p a.1 u)) r).2) a.2 =
      (planeAcceleration p a).2 := by
  have h : ContDiffOn ℝ ∞ (fun u => planePart (p a.1 u)) (interior (G.domain a.1)) :=
    (planePart.contDiff.comp_contDiffOn (hp a.1)).mono interior_subset
  have h' : DifferentiableAt ℝ (deriv fun u => planePart (p a.1 u)) a.2 :=
    ((h.deriv_of_isOpen (m := ∞) isOpen_interior (by simp)).contDiffAt
      (isOpen_interior.mem_nhds ha.1)).differentiableAt (by simp)
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt a.2 h'.hasDerivAt).deriv

include hp in
private theorem contDiffAt_planePart (e : G.Strand) (t : ℝ) (ht : t ∈ movedPoints G η e) :
    ContDiffAt ℝ ∞ (fun u => planePart (p e u)) t :=
  (planePart.contDiff.comp_contDiffOn (hp e)).contDiffAt (mem_interior_iff_mem_nhds.1 ht.1.1)

include hp hper in
/-- **Notions of general position agree.**  Let `p` be smooth strands, periodic on the circles.  At
the moved parameters they are in general position for the proofs and avoid the points `Q` and the
heights `H` exactly when they are in official general position without vertices, no feature of the
drawing has a height in `H`, and no moved point is drawn at a point of `Q`.  The strands of a tangle
and the pushed ones are such strands `p`. -/
theorem isGenericMoving_iff {Q : Set (ℝ × ℝ)} {H : Set ℝ} :
    IsGenericMoving G η p Q H ↔
      IsGeneric (movedPoints G η) (fun e t => planePart (p e t)) (Empty.elim : Empty → Set _) ∧
        (∀ F, IsFeature (movedPoints G η) (fun e t => planePart (p e t))
          (Empty.elim : Empty → Set _) F → ∀ a, .inl a ∈ F → (planeCurve p a).2 ∉ H) ∧
        ∀ e, ∀ t ∈ movedPoints G η e, planePart (p e t) ∉ Q := by
  constructor
  · intro h
    have hcd : ∀ a b b' : G.Strand × ℝ, a.2 ∈ movedPoints G η a.1 → (planeVelocity p a).2 = 0 →
        IsDoublePoint (movedPoints G η) (fun e t => planePart (p e t)) b b' →
          (planeCurve p a).2 ≠ (planeCurve p b).2 := by
      rintro a b b' ha h0 ⟨hb, hb', hne, he⟩ hab
      by_cases h1 : a = b
      · subst h1
        exact h.critical_double a b' ha.1 hb'.1 (isApart_of_ne ha hb' hne) he h0
      by_cases h2 : a = b'
      · subst h2
        exact h.critical_double a b ha.1 hb.1 (isApart_of_ne ha hb h1) he.symm h0
      exact h.critical_beside_double a b b' ha.1 hb.1 hb'.1 (isApart_of_ne ha hb h1)
        (isApart_of_ne ha hb' h2) (isApart_of_ne hb hb' hne) h0 he hab
    have hnt : ∀ a b c : G.Strand × ℝ, a.2 ∈ movedPoints G η a.1 → b.2 ∈ movedPoints G η b.1 →
        c.2 ∈ movedPoints G η c.1 → a ≠ b → a ≠ c → planeCurve p a = planeCurve p b →
          planeCurve p a = planeCurve p c → b = c := fun a b c ha hb hc hab hac h1 h2 => by
      by_contra hbc
      exact h.no_triple a b c ha.1 hb.1 hc.1 (isApart_of_ne ha hb hab) (isApart_of_ne ha hc hac)
        (isApart_of_ne hb hc hbc) h1 h2
    have hpair : ∀ {a b x : G.Strand × ℝ}, planeCurve p a = planeCurve p b → x ∈ ({a, b} : Set _) →
        planeCurve p x = planeCurve p a := by
      rintro a b x he (rfl | rfl)
      exacts [rfl, he.symm]
    refine ⟨.of_heights (contDiffAt_planePart hp) (fun e t ht => h.regular (e, t) ht.1)
      (fun e t ht h0 => ?_) ?_ ?_ (fun a b b' ha h0 hb _ => hcd a b b' ha h0 hb) ?_
      (fun j => j.elim) (fun _ _ _ j => j.elim) (fun _ _ _ _ j => j.elim), ?_,
      fun e t ht => h.avoids (e, t) ht.1⟩
    · exact (snd_planeAcceleration hp (a := (e, t)) ht.1).trans_ne (h.simple (e, t) ht.1 h0)
    · rintro a b ⟨ha, hb, hab, he⟩ -
      exact linearIndependent_fin2.2 ⟨h.regular b hb.1, fun μ hμ =>
        h.transversal a b ha.1 hb.1 (isApart_of_ne ha hb hab) he μ hμ.symm⟩
    · intro a b ha h0 hb h0' hab
      by_contra hne
      exact h.two_critical a b ha.1 hb.1 (isApart_of_ne ha hb hne) h0 h0' hab
    · rintro a a' b b' ⟨ha, ha', hne, he⟩ - ⟨hb, hb', hne', he'⟩ - hab
      by_cases h1 : a = b
      · subst h1
        rw [hnt a a' b' ha ha' hb' hne hne' he he']
      by_cases h2 : a = b'
      · subst h2
        rw [hnt a a' b ha ha' hb hne h1 he he'.symm, pair_comm]
      by_cases h3 : a' = b
      · subst h3
        rw [hnt a' a b' ha' ha hb' hne.symm hne' he.symm he', pair_comm]
      by_cases h4 : a' = b'
      · subst h4
        rw [hnt a' a b ha' ha hb hne.symm h3 he.symm he'.symm]
      exact absurd hab (h.two_doubles a a' b b' ha.1 ha'.1 hb.1 hb'.1 (isApart_of_ne ha ha' hne)
        (isApart_of_ne ha hb h1) (isApart_of_ne ha hb' h2) (isApart_of_ne ha' hb h3)
        (isApart_of_ne ha' hb' h4) (isApart_of_ne hb hb' hne') he he')
    · rintro F (⟨a, ha, h0, rfl⟩ | ⟨a, a', ⟨ha, ha', hne, he⟩, -, rfl⟩ | ⟨j, -⟩) x hx
      · obtain rfl := Sum.inl_injective hx
        exact h.critical_notMem x ha.1 ((deriv_height
          (contDiffAt_planePart hp _ _ ha)).eq_of_nhds.symm.trans h0.deriv_eq_zero)
      · have h1 := h.double_notMem a a' ha.1 ha'.1 (isApart_of_ne ha ha' hne) he
        rcases hx with hx | hx
        · exact Sum.inl_injective hx ▸ h1
        · rwa [Sum.inl_injective hx, ← show planeCurve p a = planeCurve p a' from he]
      · exact j.elim
  · rintro ⟨h, hH, hQ⟩
    have hc := planeCurve_standard hper
    have hv := planeVelocity_standard hper
    have hcrit : ∀ a : G.Strand × ℝ, (planeVelocity p a).2 = 0 →
        (planeVelocity p (standard a)).2 = 0 := fun a h0 => (congrArg Prod.snd (hv a)).trans h0
    have hdbl : ∀ a b : G.Strand × ℝ, a.2 ∈ movingSet G η a.1 → b.2 ∈ movingSet G η b.1 →
        IsApart G a b → planeCurve p a = planeCurve p b →
          IsDoublePoint (movedPoints G η) (fun e t => planePart (p e t)) (standard a)
            (standard b) := fun a b ha hb hab he =>
      ⟨standard_mem ha, standard_mem hb, standard_ne hab, (hc a).trans (he.trans (hc b).symm)⟩
    have hht : ∀ {a b : G.Strand × ℝ}, (planeCurve p a).2 = (planeCurve p b).2 →
        (planeCurve p (standard a)).2 = (planeCurve p (standard b)).2 := fun {a b} he =>
      (congrArg Prod.snd (hc a)).trans (he.trans (congrArg Prod.snd (hc b)).symm)
    constructor
    · exact fun a ha => (hv a).symm.trans_ne (h.immersed _ _ (standard_mem ha))
    · intro a ha h0
      rw [← planeAcceleration_standard hper a,
        ← snd_planeAcceleration hp (η := η) (standard_mem ha).1]
      exact h.nondegenerate _ _ (standard_mem ha) (hcrit a h0)
    · intro a b ha hb hab he μ hμ
      exact (linearIndependent_fin2.1 (h.transverse _ _ (hdbl a b ha hb hab he) nofun)).2 μ
        ((congrArg (μ • ·) (hv b)).trans (hμ.symm.trans (hv a).symm))
    · exact fun a b ha hb hab h0 h0' he => standard_ne hab (h.eq_of_critical (standard_mem ha)
        (hcrit a h0) (standard_mem hb) (hcrit b h0') (hht he))
    · exact fun a b ha hb hab he h0 => h.critical_ne_double (standard_mem ha) (hcrit a h0)
        (hdbl a b ha hb hab he) nofun rfl
    · exact fun a b c ha hb hc hab hac hbc h0 he hh => h.critical_ne_double (standard_mem ha)
        (hcrit a h0) (hdbl b c hb hc hbc he) nofun (hht hh)
    · intro a b c ha hb hc hab hac hbc he he'
      have := h.pair_eq_pair (hdbl a b ha hb hab he) nofun (hdbl a c ha hc hac he') nofun rfl
      exact (this.subset (.inr rfl)).elim (standard_ne hab).symm (standard_ne hbc)
    · intro a b c d ha hb hc hd hab hac had hbc hbd hcd he he' hh
      have := h.pair_eq_pair (hdbl a b ha hb hab he) nofun (hdbl c d hc hd hcd he') nofun (hht hh)
      exact (this.subset (.inl rfl)).elim (standard_ne hac) (standard_ne had)
    · exact fun a ha h0 h1 => hH _ (h.isFeature_critical (standard_mem ha) (hcrit a h0)) _ rfl
        ((congrArg Prod.snd (hc a)) ▸ h1)
    · exact fun a b ha hb hab he h1 => hH _ (.inr (.inl ⟨_, _, hdbl a b ha hb hab he, nofun, rfl⟩))
        _ (.inl rfl) ((congrArg Prod.snd (hc a)) ▸ h1)
    · exact fun a ha hq => hQ _ _ (standard_mem ha) ((congrArg (· ∈ Q) (hc a)).mpr hq)

include hp hper in
/-- **Drawings with vertices.**  The moved parts of the strands are in official general position
together with the points `v j`, and do not meet them, exactly when these vertices have different
heights and the strands are in general position for the proofs and avoid the points `v j` and their
heights. -/
theorem isGeneric_iff {ν : Type*} {v : ν → ℝ × ℝ} :
    (IsGeneric (movedPoints G η) (fun e t => planePart (p e t)) (fun j => {v j}) ∧
      ∀ e, ∀ t ∈ movedPoints G η e, ∀ j, planePart (p e t) ≠ v j) ↔
      (Injective fun j => (v j).2) ∧ IsGenericMoving G η p (range v) (range fun j => (v j).2) := by
  rw [isGenericMoving_iff hp hper]
  constructor
  · rintro ⟨h, hQ⟩
    have hoff {a b : G.Strand × ℝ}
        (hab : IsDoublePoint (movedPoints G η) (fun e t => planePart (p e t)) a b) :
        ∀ j, planePart (p a.1 a.2) ∉ ({v j} : Set _) := hQ _ _ hab.1
    refine ⟨fun j j' he => h.eq_of_vertex (j := j) (j' := j') rfl rfl he, .of_heights h.contDiffAt
      h.immersed h.nondegenerate (fun a b hab _ => h.transverse a b hab (hoff hab))
      (fun _ _ => h.eq_of_critical)
      (fun _ _ _ ha h0 hb _ => h.critical_ne_double ha h0 hb (hoff hb))
      (fun _ _ _ _ ha _ hb _ => h.pair_eq_pair ha (hoff ha) hb (hoff hb)) (fun j => j.elim)
      (fun _ _ _ j => j.elim) fun _ _ _ _ j => j.elim, ?_, ?_⟩
    · rintro F (⟨a, ha, h0, rfl⟩ | ⟨a, a', ha, -, rfl⟩ | ⟨e, -⟩) x hx ⟨j, hj⟩
      · obtain rfl := Sum.inl_injective hx
        exact h.critical_ne_vertex ha ((deriv_height (h.contDiffAt _ _ ha)).eq_of_nhds.symm.trans
          h0.deriv_eq_zero) (j := j) rfl hj.symm
      · refine h.double_ne_vertex ha (hoff ha) (j := j) rfl (Eq.trans ?_ hj.symm)
        rcases hx with hx | hx
        · rw [Sum.inl_injective hx]
          rfl
        · rw [Sum.inl_injective hx]
          exact congrArg Prod.snd ha.2.2.2
      · exact e.elim
    · rintro e t ht ⟨j, hj⟩
      exact hQ e t ht j hj.symm
  · rintro ⟨hv, h, hH, hQ⟩
    refine ⟨.of_heights h.contDiffAt h.immersed h.nondegenerate
      (fun a b hab _ => h.transverse a b hab nofun) (fun _ _ => h.eq_of_critical)
      (fun _ _ _ ha h0 hb _ => h.critical_ne_double ha h0 hb nofun)
      (fun _ _ _ _ ha _ hb _ => h.pair_eq_pair ha nofun hb nofun) ?_ ?_ ?_,
      fun e t ht j hj => hQ e t ht ⟨j, hj.symm⟩⟩
    · rintro j j' _ rfl _ rfl he
      exact hv he
    · rintro a ha h0 j _ rfl hj
      exact hH _ (h.isFeature_critical ha h0) a rfl ⟨j, hj.symm⟩
    · rintro a b ha - j _ rfl hj
      exact hH _ (.inr (.inl ⟨a, b, ha, nofun, rfl⟩)) a (.inl rfl) ⟨j, hj.symm⟩

end Published2.Links.PlaneDrawing
