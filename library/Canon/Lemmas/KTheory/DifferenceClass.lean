import Canon.Lemmas.BandInsulator.GradedModel
import Canon.Lemmas.BandInsulator.KHom

/-!
# Difference classes

The isomorphism classes of triples form a monoid under direct sum, and Karoubi's group is its
quotient by the triples with homotopic gradations.  So two pairs of gradations have one class if
the sum of the first pair and the reversed second one becomes homotopic after the addition of some
gradation, taken twice.

## Main definitions

* `KTheory.GradationTriple.Classes τ`: the monoid of isomorphism classes of triples.
* `KTheory.GradationTriple.stableCon τ`: agreement up to triples with homotopic gradations.

## Main results

* `KTheory.KaroubiK.exists_mk_eq`: every element is the class of a triple.
* `KTheory.KaroubiK.mk_eq_mk_iff`: Karoubi's group is the quotient of the monoid.
* `KTheory.KaroubiK.mk_eq_mk_iff_homotopic`: the equivalence of pairs of gradations.
-/

noncomputable section

open Bundle
open scoped unitInterval

namespace KTheory

variable {τ : EquivariantTwist}

namespace TwistedBundle

variable {E F G : TwistedBundle τ}

/-- A sum map is an isomorphism onto the direct sum. -/
theorem IsSumMap.isIsoMap {f : ∀ x, E.bundle.E x ≃ₗ[ℂ] F.bundle.E x × G.bundle.E x}
    (h : E.IsSumMap F G f) : E.IsIsoMap (F.sum G) f :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- The interchange of the summands. -/
theorem isIsoMap_comm (E F : TwistedBundle τ) :
    (E.sum F).IsIsoMap (F.sum E) fun _ => LinearEquiv.prodComm ℂ _ _ := by
  have h : ∀ E F : TwistedBundle τ, Continuous fun p : TotalSpace ℂ (E.sum F).bundle.E =>
      (⟨p.proj, (p.snd.2, p.snd.1)⟩ : TotalSpace ℂ (F.sum E).bundle.E) := fun E F =>
    have d := (RealBundle.sum_isInducing E.bundle F.bundle).continuous
    (RealBundle.sum_isInducing F.bundle E.bundle).continuous_iff.2
      ((continuous_snd.comp d).prodMk (continuous_fst.comp d))
  exact ⟨h E F, h F E, fun _ _ _ _ _ => rfl⟩

/-- Sums may be bracketed in both ways. -/
theorem isIsoMap_assoc (E F G : TwistedBundle τ) :
    ((E.sum F).sum G).IsIsoMap (E.sum (F.sum G)) fun _ => LinearEquiv.prodAssoc ℂ _ _ _ := by
  have d := (RealBundle.sum_isInducing (E.sum F).bundle G.bundle).continuous
  have d' := (RealBundle.sum_isInducing E.bundle F.bundle).continuous
  have k := (RealBundle.sum_isInducing E.bundle (F.sum G).bundle).continuous
  have k' := (RealBundle.sum_isInducing F.bundle G.bundle).continuous
  have hd := d'.comp (continuous_fst.comp d)
  have hk := k'.comp (continuous_snd.comp k)
  exact ⟨(RealBundle.sum_isInducing E.bundle (F.sum G).bundle).continuous_iff.2
      ((continuous_fst.comp hd).prodMk
        ((RealBundle.sum_isInducing F.bundle G.bundle).continuous_iff.2
          ((continuous_snd.comp hd).prodMk (continuous_snd.comp d)))),
    (RealBundle.sum_isInducing (E.sum F).bundle G.bundle).continuous_iff.2
      (((RealBundle.sum_isInducing E.bundle F.bundle).continuous_iff.2
        ((continuous_fst.comp k).prodMk (continuous_fst.comp hk))).prodMk (continuous_snd.comp hk)),
    fun _ _ _ _ _ => rfl⟩

end TwistedBundle

namespace GradationTriple

variable {P Q R S : GradationTriple τ}

/-- The direct sum of two triples. -/
def sum (P Q : GradationTriple τ) : GradationTriple τ :=
  ⟨P.toTwistedBundle.sum Q.toTwistedBundle, P.first.sum Q.first, P.second.sum Q.second⟩

/-- The triple with its gradations interchanged. -/
def reverse (P : GradationTriple τ) : GradationTriple τ :=
  ⟨P.toTwistedBundle, P.second, P.first⟩

/-- The identity. -/
theorem Iso.refl (P : GradationTriple τ) : P.Iso P :=
  ⟨_, .refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The inverse of an isomorphism. -/
theorem Iso.symm (h : P.Iso Q) : Q.Iso P := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  exact ⟨_, hf.symm, fun x v => by rw [LinearEquiv.symm_apply_eq, h₁, LinearEquiv.apply_symm_apply],
    fun x v => by rw [LinearEquiv.symm_apply_eq, h₂, LinearEquiv.apply_symm_apply]⟩

/-- The composite of isomorphisms. -/
theorem Iso.trans (h : P.Iso Q) (k : Q.Iso R) : P.Iso R := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  obtain ⟨g, hg, k₁, k₂⟩ := k
  exact ⟨_, hf.trans hg, fun x v => by simp [h₁, k₁], fun x v => by simp [h₂, k₂]⟩

/-- A direct sum is isomorphic to the sum of the triples. -/
theorem isDirectSum_iff_iso : P.IsDirectSum Q R ↔ P.Iso (Q.sum R) :=
  ⟨fun ⟨f, hf, h₁, h₂⟩ => ⟨f, hf.isIsoMap, h₁, h₂⟩,
    fun ⟨f, hf, h₁, h₂⟩ => ⟨f, ⟨hf.continuous, hf.continuous_symm, hf.map_op⟩, h₁, h₂⟩⟩

/-- Sums of isomorphic triples are isomorphic. -/
theorem Iso.sum (h : P.Iso Q) (k : R.Iso S) : (P.sum R).Iso (Q.sum S) := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  obtain ⟨g, hg, k₁, k₂⟩ := k
  have hs : (P.toTwistedBundle.sum R.toTwistedBundle).IsSumMap P.toTwistedBundle R.toTwistedBundle
      fun _ => LinearEquiv.refl ℂ _ := ⟨continuous_id, continuous_id, fun _ _ _ _ _ => rfl⟩
  exact ⟨_, (hf.sum_comp hs hg).isIsoMap, fun x v => Prod.ext (h₁ x v.1) (k₁ x v.2),
    fun x v => Prod.ext (h₂ x v.1) (k₂ x v.2)⟩

/-- Reversed triples of isomorphic ones are isomorphic. -/
theorem Iso.reverse (h : P.Iso Q) : P.reverse.Iso Q.reverse := by
  obtain ⟨f, hf, h₁, h₂⟩ := h
  exact ⟨f, hf, h₂, h₁⟩

/-- A triple with equal gradations. -/
theorem homotopic_self (E : TwistedBundle τ) (a : E.Gradation) : Homotopic ⟨E, a, a⟩ :=
  ⟨fun _ => a, a.continuous_toFun.comp continuous_snd, rfl, rfl⟩

/-- A path runs backwards. -/
theorem Homotopic.reverse (h : P.Homotopic) : P.reverse.Homotopic := by
  obtain ⟨a, ha, h₀, h₁⟩ := h
  exact ⟨fun t => a (σ t), ha.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
    continuous_snd), by simp [h₁, GradationTriple.reverse], by simp [h₀, GradationTriple.reverse]⟩

/-- Paths of gradations of two bundles give one of the direct sum. -/
theorem Homotopic.sum (h : P.Homotopic) (k : Q.Homotopic) : (P.sum Q).Homotopic := by
  obtain ⟨a, ha, h₀, h₁⟩ := h
  obtain ⟨b, hb, k₀, k₁⟩ := k
  have d := RealBundle.sum_isInducing P.toTwistedBundle.bundle Q.toTwistedBundle.bundle
  have hd := d.continuous.comp (continuous_snd (X := I))
  exact ⟨fun t => (a t).sum (b t), d.continuous_iff.2
    ((ha.comp (continuous_fst.prodMk (continuous_fst.comp hd))).prodMk
      (hb.comp (continuous_fst.prodMk (continuous_snd.comp hd)))),
    show (a 0).sum (b 0) = P.first.sum Q.first by rw [h₀, k₀],
    show (a 1).sum (b 1) = P.second.sum Q.second by rw [h₁, k₁]⟩

/-- Isomorphisms keep homotopy. -/
theorem Homotopic.of_iso (h : P.Homotopic) (k : P.Iso Q) : Q.Homotopic := by
  obtain ⟨a, ha, h₀, h₁⟩ := h
  obtain ⟨f, hf, k₁, k₂⟩ := k
  refine ⟨fun t => hf.push (a t), hf.continuous_push ha, ?_, ?_⟩ <;>
    refine TwistedBundle.Gradation.ext_toFun fun x v => ?_ <;>
    obtain ⟨w, rfl⟩ := (f x).surjective v
  · simp [TwistedBundle.IsIsoMap.push, h₀, k₁]
  · simp [TwistedBundle.IsIsoMap.push, h₁, k₂]

/-- Paths compose. -/
theorem Homotopic.trans {E : TwistedBundle τ} {a b c : E.Gradation} (h : Homotopic ⟨E, a, b⟩)
    (k : Homotopic ⟨E, b, c⟩) : Homotopic ⟨E, a, c⟩ := by
  obtain ⟨u, hu, hu₀, hu₁⟩ := h
  obtain ⟨w, hw, hw₀, hw₁⟩ := k
  let r : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hr : Continuous r := continuous_projIcc
  have h0 : r (2 * ((0 : I) : ℝ)) = 0 := by simp [r]
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then u (r (2 * t)) else w (r (2 * t - 1)), ?_, ?_, ?_⟩
  · refine (Continuous.if_le (f := fun p : I × TotalSpace ℂ E.bundle.E => (p.1 : ℝ))
      (g := fun _ => 1 / 2)
      (hu.comp ((hr.comp (by fun_prop : Continuous fun p : I × TotalSpace ℂ E.bundle.E =>
        2 * (p.1 : ℝ))).prodMk continuous_snd))
      (hw.comp ((hr.comp (by fun_prop : Continuous fun p : I × TotalSpace ℂ E.bundle.E =>
        2 * (p.1 : ℝ) - 1)).prodMk continuous_snd)) (by fun_prop) continuous_const
      fun p hp => ?_).congr fun p => ?_
    · have h1 : r (2 * (p.1 : ℝ)) = 1 := by rw [hp]; simp [r]
      have h2 : r (2 * (p.1 : ℝ) - 1) = 0 := by rw [hp]; simp [r]
      simp only [Function.comp_apply, h1, h2, hu₁, hw₀]
    · dsimp only [Function.comp_apply]
      split_ifs <;> rfl
  · simp [r, hu₀]
  · have h1 : r (2 * ((1 : I) : ℝ) - 1) = 1 := by norm_num [r]
    exact (if_neg (by norm_num)).trans (by rw [h1, hw₁])

/-- A triple and the reversed one cancel. -/
theorem homotopic_sum_reverse (P : GradationTriple τ) : (P.sum P.reverse).Homotopic := by
  have hc := TwistedBundle.continuous_rotatedMap
    (Y := I × TotalSpace ℂ (P.toTwistedBundle.sum P.toTwistedBundle).bundle.E)
    P.first.continuous_toFun.comp P.second.continuous_toFun.comp
    ((continuous_subtype_val.comp continuous_fst).mul_const (Real.pi / 2)) continuous_snd
  exact ⟨fun t => P.first.rotated P.second (t * (Real.pi / 2)), hc, by simp; rfl, by simp; rfl⟩

/-- Isomorphism of triples as an equivalence relation. -/
def isoSetoid (τ : EquivariantTwist) : Setoid (GradationTriple τ) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

/-- The monoid of isomorphism classes of triples. -/
def Classes (τ : EquivariantTwist) : Type 1 :=
  Quotient (isoSetoid τ)

/-- The isomorphism class of a triple. -/
def toClass (P : GradationTriple τ) : Classes τ :=
  Quotient.mk _ P

instance : Add (Classes τ) :=
  ⟨Quotient.map₂ sum fun _ _ h _ _ k => h.sum k⟩

instance : Zero (Classes τ) :=
  ⟨toClass (BandFrame.zeroTriple τ)⟩

/-- The order of the summands does not matter. -/
theorem toClass_add_comm (m n : Classes τ) : m + n = n + m := by
  obtain ⟨P⟩ := m
  obtain ⟨Q⟩ := n
  exact Quotient.sound (a := P.sum Q) (b := Q.sum P)
    ⟨_, TwistedBundle.isIsoMap_comm _ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The triple with empty fibres is neutral. -/
theorem toClass_add_zero (m : Classes τ) : m + 0 = m := by
  obtain ⟨P⟩ := m
  exact Quotient.sound (isDirectSum_iff_iso.1 (Iso.refl P).isDirectSum_zero).symm

instance : AddCommMonoid (Classes τ) where
  add_assoc := by
    rintro ⟨P⟩ ⟨Q⟩ ⟨R⟩
    exact Quotient.sound (a := (P.sum Q).sum R) (b := P.sum (Q.sum R))
      ⟨_, TwistedBundle.isIsoMap_assoc _ _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  add_comm := toClass_add_comm
  zero_add m := (toClass_add_comm 0 m).trans (toClass_add_zero m)
  add_zero := toClass_add_zero
  nsmul := nsmulRec

/-- Agreement of isomorphism classes up to triples with homotopic gradations. -/
def stableCon (τ : EquivariantTwist) : AddCon (Classes τ) where
  r m n := ∃ S T : GradationTriple τ, S.Homotopic ∧ T.Homotopic ∧ m + S.toClass = n + T.toClass
  iseqv :=
    { refl := fun m => ⟨_, _, homotopic_self _ (BandFrame.zeroTriple τ).first,
        homotopic_self _ (BandFrame.zeroTriple τ).first, rfl⟩
      symm := fun ⟨S, T, hS, hT, h⟩ => ⟨T, S, hT, hS, h.symm⟩
      trans := fun {l m n} ⟨S, T, hS, hT, h⟩ ⟨S', T', hS', hT', h'⟩ => by
        refine ⟨S.sum S', T'.sum T, hS.sum hS', hT'.sum hT, ?_⟩
        show l + (S.toClass + S'.toClass) = n + (T'.toClass + T.toClass)
        rw [← add_assoc, h, add_right_comm, h', add_assoc] }
  add' := fun {k l m n} ⟨S, T, hS, hT, h⟩ ⟨S', T', hS', hT', h'⟩ => by
    refine ⟨S.sum S', T.sum T', hS.sum hS', hT.sum hT', ?_⟩
    show k + m + (S.toClass + S'.toClass) = l + n + (T.toClass + T'.toClass)
    rw [add_add_add_comm, h, h', add_add_add_comm]

/-- Triples with homotopic gradations vanish in the quotient. -/
theorem Homotopic.stable_eq_zero (h : P.Homotopic) :
    ((P.toClass : Classes τ) : (stableCon τ).Quotient) = 0 :=
  (AddCon.eq _).2 ⟨_, P, homotopic_self _ (BandFrame.zeroTriple τ).first, h, by
    rw [zero_add]; exact add_zero _⟩

/-- The reversed triple is the negative. -/
theorem exists_neg_stable (a : (stableCon τ).Quotient) : ∃ b, b + a = 0 := by
  obtain ⟨⟨P⟩⟩ := a
  exact ⟨(P.reverse.toClass : (stableCon τ).Quotient), (add_comm _ _).trans
    P.homotopic_sum_reverse.stable_eq_zero⟩

instance : Neg (stableCon τ).Quotient :=
  ⟨fun a => (exists_neg_stable a).choose⟩

instance : AddCommGroup (stableCon τ).Quotient :=
  { (inferInstance : AddCommMonoid (stableCon τ).Quotient) with
    zsmul := zsmulRec
    neg_add_cancel := fun a => (exists_neg_stable a).choose_spec }

end GradationTriple

namespace KaroubiK

open GradationTriple

variable {P Q : GradationTriple τ}

/-- Every element is the class of a triple. -/
theorem exists_mk_eq (k : KaroubiK τ) : ∃ P, mk P = k := by
  induction k using QuotientAddGroup.induction_on with
  | H a =>
    induction a using FreeAbelianGroup.induction_on with
    | zero => exact ⟨_, mk_of_eq (P := BandFrame.zeroTriple τ) rfl⟩
    | of P => exact ⟨P, rfl⟩
    | neg P _ => exact ⟨P.reverse, mk_swap P⟩
    | add a b ha hb =>
      obtain ⟨P, hP⟩ := ha
      obtain ⟨Q, hQ⟩ := hb
      exact ⟨P.sum Q, (mk_sum _ _ _ _).trans (congrArg₂ _ hP hQ)⟩

/-- **Karoubi's group is the quotient of the monoid of triples** by those with homotopic
gradations. -/
theorem mk_eq_mk_iff : mk P = mk Q ↔
    ∃ S T : GradationTriple τ, S.Homotopic ∧ T.Homotopic ∧ (P.sum S).Iso (Q.sum T) := by
  refine ⟨fun h => ?_, fun ⟨S, T, hS, hT, h⟩ => ?_⟩
  · let f : KaroubiK τ →+ (stableCon τ).Quotient := liftHom (fun P => P.toClass)
      (fun P Q R h => congrArg _ (Quotient.sound (isDirectSum_iff_iso.1 h)))
      fun P h => h.stable_eq_zero
    have hf : ∀ P, f (mk P) = P.toClass := liftHom_mk _ _ _
    obtain ⟨S, T, hS, hT, h'⟩ := (AddCon.eq _).1 ((hf P).symm.trans ((congrArg f h).trans (hf Q)))
    exact ⟨S, T, hS, hT, Quotient.exact h'⟩
  · have h' := mk_iso h
    simp only [GradationTriple.sum, mk_sum] at h'
    rwa [mk_eq_zero hS, mk_eq_zero hT, add_zero, add_zero] at h'

/-- **The equivalence of pairs of gradations**: `(a, b)` and `(a', b')` have one class if and only
if `a + b' + y` and `b + a' + y` are homotopic for some gradation `y`. -/
theorem mk_eq_mk_iff_homotopic : mk P = mk Q ↔ ∃ (F : TwistedBundle τ) (y : F.Gradation),
    ((P.sum Q.reverse).sum ⟨F, y, y⟩).Homotopic := by
  refine ⟨fun h => ?_, fun ⟨F, y, h⟩ => ?_⟩
  · obtain ⟨S, T, hS, hT, h⟩ := mk_eq_mk_iff.1 h
    have h₁ : (P.sum Q.reverse).toClass + S.toClass = (Q.sum Q.reverse).toClass + T.toClass := by
      show P.toClass + Q.reverse.toClass + S.toClass = Q.toClass + Q.reverse.toClass + T.toClass
      rw [add_right_comm, show P.toClass + S.toClass = Q.toClass + T.toClass from Quotient.sound h,
        add_right_comm]
    have h₂ := (Q.homotopic_sum_reverse.sum hT).of_iso (Iso.symm (Quotient.exact h₁))
    exact ⟨S.toTwistedBundle, S.first, h₂.trans ((homotopic_self _ _).sum hS.reverse)⟩
  · have h' := mk_eq_zero h
    simp only [GradationTriple.sum, mk_sum] at h'
    rw [mk_of_eq (P := ⟨F, y, y⟩) rfl, add_zero] at h'
    exact (eq_neg_of_add_eq_zero_left h').trans ((mk_swap Q.reverse).symm)

end KaroubiK

end KTheory

end
