/-
The marked connections over an excision cobordism on one bundle.
-/
import Canon.Lemmas.FurtherProofs.Excision.ChangedLimits
import Canon.Lemmas.FurtherProofs.Excision.EndLifts
import Canon.Lemmas.FurtherProofs.Excision.FramedPoints
import Canon.Lemmas.FurtherProofs.Excision.StandardTopology
import Canon.Lemmas.FurtherProofs.Excision.UniqueMarked
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedFields
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Marked connections over an excision cobordism on one bundle

The bundles of two marked connections over the cobordism of an excision are isomorphic, by an
isomorphism which does not depend on the time far out on the ends.  So up to isomorphisms the marked
connections live on one bundle, and their limits are critical points of the slices of this bundle.

## Main results

* `FarTopology.Excision.CobordismData.exists_isIso_ofCritical`: **one bundle for all.**
* `FarTopology.Excision.CobordismData.isAsymptotic_carriedForm`: connections which are carried.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open GaugeAnalysis.WebProductCylinder (isExpSmall_congr)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision

/-- Critical connections on isomorphic marked bundles are isomorphic to critical connections over
the orbifold. -/
private theorem TwistedFloerData.exists_isIso_ofCritical {X : TwistedLink} [Nonempty X.Y]
    {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}
    {hA : ∀ i, Convex ℝ (a.atlas.domain i)} {c c' : MarkedConnection a.atlas univ X.curve}
    {S : SliceTerm (a.bundleSlice hA c).quaternions} (hS : IsTerm S) {σ : FrameZeroForm a.atlas}
    (hσ : c.bundle.IsBundleIso c'.bundle σ)
    (hσ' : c.spin.IsCompatible c'.spin (univ \ (X.link ∪ X.curve)) σ)
    (hc' : c'.form ∈ criticalForms a.metric a.perturbation c'.spin) :
    ∃ B, c'.IsIso (ofCritical (a := a.webData) hS B).1 fun i x => star (σ i x) := by
  have h1 := isBundleIso_star hσ
  obtain ⟨⟨C, hC⟩, h2⟩ : ∃ C, c'.IsIso (c.withForm C) fun i x => star (σ i x) :=
    ⟨⟨_, isConnection_carriedForm h1 c'.isConnection⟩, h1, carries_carriedForm h1,
      isCompatible_symm hσ hσ'⟩
  have h3 : c.form + ofForm a.metric hA c.bundle (toForm a.metric hA (C - c.form)) = C := by
    rw [ofForm_toForm a.metric hA (isOneForm_sub hC c.isConnection), add_sub_cancel]
  have h4 := isConnection_toForm a.metric a.bifold.isOriented hA c.isConnection
    (isOneForm_sub hC c.isConnection)
  have h5 : c.form + ofForm a.metric hA c.bundle (toForm a.metric hA (C - c.form)) ∈
      criticalForms a.metric a.perturbation c.spin := h3.symm ▸ mem_criticalSet_of_isIso _ _ h2 hc'
  let B : {B // S.IsCritical B} := ⟨_, (mem_criticalSet_iff (a := a.webData) hS h4).1 h5⟩
  have h6 : (ofCritical (a := a.webData) hS B).1 = c.withForm ⟨_, h5.1⟩ := rfl
  have h7 : c.withForm ⟨_, h5.1⟩ = c.withForm ⟨C, hC⟩ := congrArg c.withForm (Subtype.ext h3)
  exact ⟨B, by rw [h6, h7]; exact h2⟩

namespace CobordismData

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {T : TorusExcision X X'}
  {S : T.StandardCobordism} {a : TwistedFloerData X (dualClasses T.tori)}
  {b : TwistedFloerData X' (dualClasses T.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve (dualClasses S.slices)}
  {α α₁ : MarkedConnection a.atlas univ X.curve} {β β₁ : MarkedConnection b.atlas univ X'.curve}
  {c c₁ : MarkedConnection E.atlas univ S.curve}

/-- Marked bundles over the cobordism are isomorphic, by an isomorphism which does not depend on the
time far out on the ends. -/
private theorem exists_static (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) (hα₁ : E.leftEnd.IsAsymptotic c₁ α₁ (Iic (-2)))
    (hβ₁ : E.rightEnd.IsAsymptotic c₁ β₁ (Ici 2)) {r : ℝ} (hr : 0 < r) :
    ∃ (τ : FrameZeroForm E.atlas) (σ : FrameZeroForm a.atlas) (ρ : FrameZeroForm b.atlas),
      (c.bundle.IsBundleIso c₁.bundle τ ∧
        c.spin.IsCompatible c₁.spin (univ \ (S.surface ∪ S.curve)) τ) ∧
      (α.bundle.IsBundleIso α₁.bundle σ ∧
        α.spin.IsCompatible α₁.spin (univ \ (X.link ∪ X.curve)) σ) ∧
      (β.bundle.IsBundleIso β₁.bundle ρ ∧
        β.spin.IsCompatible β₁.spin (univ \ (X'.link ∪ X'.curve)) ρ) ∧
      (∀ i, ∀ t ≤ -(1 + r), ∀ x ∈ a.atlas.domain i,
        τ (E.leftEnd.index i) (timeCons t x) = σ i x) ∧
      ∀ i, ∀ t ≥ 1 + r, ∀ x ∈ b.atlas.domain i, τ (E.rightEnd.index i) (timeCons t x) = ρ i x := by
  obtain ⟨τ, h1, h2⟩ := E.exists_isBundleIso_isCompatible hα hβ hα₁ hβ₁ S.isClosed_surface
    S.isClosed_curve (fun m hm => S.isFlatAt_curve hm) (S.isSlight_surfaces E.atlas)
      S.exists_isPreconnected
  let Q : ∀ e, BifoldBundle (E.slices α β e).atlas
    | .inl _ => α₁.bundle
    | .inr _ => β₁.bundle
  let F := E.bifoldEnds hα₁ hβ₁
  obtain ⟨q, hq, h3⟩ := (E.bifoldEnds hα hβ).exists_static (Q := Q)
    (fun e => match e with
      | .inl _ => F.isPullBack (.inl 0)
      | .inr _ => F.isPullBack (.inr 0))
    h1 (t₀ := Sum.elim (fun _ => -2) fun _ => 2) (fun e => match e with
      | .inl _ => show (1 : ℝ) < -1 * -2 by norm_num
      | .inr _ => show (1 : ℝ) < 1 * 2 by norm_num) hr
  have h4 : (-2 : ℝ) ∈ Iio (-1) := by norm_num
  have h5 : (2 : ℝ) ∈ Ioi 1 := by norm_num
  refine ⟨_, E.leftEnd.zeroSlice τ (-2), E.rightEnd.zeroSlice τ 2,
    ⟨isBundleIso_trans hq.isBundleIso h1, isCompatible_trans h1 subset_rfl
      (hq.isCompatible c.spin _) h2⟩,
    ⟨E.leftEnd.isPiece.isBundleIso_slice hα.1 hα₁.1 h1 h4, ?_⟩,
    ⟨E.rightEnd.isPiece.isBundleIso_slice hβ.1 hβ₁.1 h1 h5, ?_⟩, fun i t ht x hx => ?_,
      fun i t ht x hx => ?_⟩
  · refine (E.leftEnd.isCompatible_zeroSlice_iff hα hα₁ h1 (r := -3) (r' := -1) (fun _ h => h.2)
      (by norm_num) (isOpen_of_spinLift α.spin) subset_rfl).2 (isCompatible_mono ?_ h2)
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact ⟨trivial, fun h => hy.2 (h.imp (E.leftEnd.isPiece.mem_iff ht.2).1
      (E.meetsInCurves.1 t ht.2 y).1)⟩
  · refine (E.rightEnd.isCompatible_zeroSlice_iff hβ hβ₁ h1 (r := 1) (r' := 3) (fun _ h => h.1)
      (by norm_num) (isOpen_of_spinLift β.spin) subset_rfl).2 (isCompatible_mono ?_ h2)
    rintro _ ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact ⟨trivial, fun h => hy.2 (h.imp (E.rightEnd.isPiece.mem_iff ht.1).1
      (E.meetsInCurves.2 t ht.1 y).1)⟩
  · exact h3 (.inl 0) i t (show 1 + r ≤ -1 * t by linarith) x hx
  · exact h3 (.inr 0) i t (show 1 + r ≤ 1 * t by linarith [show 1 + r ≤ t from ht]) x hx

variable {δ : ℝ} {hα : E.leftEnd.IsAsymptotic c α (Iic (-2))}
  {hβ : E.rightEnd.IsAsymptotic c β (Ici 2)}

/-- **Marked connections live on one bundle**: up to isomorphisms their bundle is that of `c`, by an
isomorphism which is one far out on the ends, and their limits are critical connections over the
orbifold. -/
theorem exists_isIso_ofCritical {Q : SliceTerm (a.bundleSlice E.convex_left α).quaternions}
    {Q' : SliceTerm (b.bundleSlice E.convex_right β).quaternions} (hQ : TwistedFloerData.IsTerm Q)
    (hQ' : TwistedFloerData.IsTerm Q') (hδ : 0 < δ) {x : a.CriticalPoint} {y : b.CriticalPoint}
    (hx : E.leftEnd.IsAsymptotic c₁ x.1 (Iic (-2))) (hy : E.rightEnd.IsAsymptotic c₁ y.1 (Ici 2)) :
    ∃ (B : {B // Q.IsCritical B}) (B' : {B // Q'.IsCritical B})
      (c₂ : MarkedConnection E.atlas univ S.curve) (σ : FrameZeroForm a.atlas)
      (ρ : FrameZeroForm b.atlas) (τ τ' : FrameZeroForm E.atlas),
      x.1.IsIso (ofCritical (a := a.webData) hQ B).1 σ ∧
      y.1.IsIso (ofCritical (a := b.webData) hQ' B').1 ρ ∧ c₁.IsIso c₂ τ ∧ E.IsStatic τ σ ρ ∧
      E.leftEnd.IsAsymptotic c₂ (ofCritical (a := a.webData) hQ B).1 (Iic (-2)) ∧
      E.rightEnd.IsAsymptotic c₂ (ofCritical (a := b.webData) hQ' B').1 (Ici 2) ∧
      c.bundle.IsBundleIso c₂.bundle τ' ∧
      c.spin.IsCompatible c₂.spin (univ \ (S.surface ∪ S.curve)) τ' ∧
      ∀ e i t, 1 + δ < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
        ∀ x ∈ (E.slices α β e).atlas.domain i,
          τ' ((E.bifoldEnds hα hβ).index e i) (timeCons t x) = 1 := by
  obtain ⟨τ, σ, ρ, hτ, hσ, hρ, h1, h2⟩ := exists_static hα hβ hx hy hδ
  obtain ⟨B, hB⟩ := TwistedFloerData.exists_isIso_ofCritical hQ hσ.1 hσ.2 x.2
  obtain ⟨B', hB'⟩ := TwistedFloerData.exists_isIso_ofCritical hQ' hρ.1 hρ.2 y.2
  obtain ⟨c₂, τ₂, h3, h4, h5, h6⟩ := exists_isIso hx hy hB hB'
  refine ⟨B, B', c₂, _, _, τ₂, _, hB, hB', h3, h4, h5, h6, isBundleIso_trans hτ.1 h3.1,
    isCompatible_trans h3.1 subset_rfl hτ.2 h3.2.2, ?_⟩
  rintro (k | k) i t ht x hx
  · have h7 : 1 + δ < -1 * t := ht
    exact (congrArg₂ (· * ·) (h4.1 i t (by linarith) x hx) (h1 i t (by linarith) x hx)).trans
      (hσ.1.2.1 i x hx).1
  · have h7 : 1 + δ < 1 * t := ht
    exact (congrArg₂ (· * ·) (h4.2 i t (by linarith) x hx) (h2 i t (by linarith) x hx)).trans
      (hρ.1.2.1 i x hx).1

variable {ρ : FrameZeroForm E.atlas}

/-- **A connection on an isomorphic bundle** which is the same near the ends. -/
theorem isAsymptotic_carriedForm (hδ : δ < 1) {α₂ : {A // α.bundle.IsConnection A}}
    {β₂ : {A // β.bundle.IsConnection A}}
    (hα₂ : E.leftEnd.IsAsymptotic c₁ (α.withForm α₂) (Iic (-2)))
    (hβ₂ : E.rightEnd.IsAsymptotic c₁ (β.withForm β₂) (Ici 2))
    (hρ : c.bundle.IsBundleIso c₁.bundle ρ)
    (h : ∀ e i t, 1 + δ < Sum.elim (fun _ => -1) (fun _ => 1) e * t →
      ∀ x ∈ (E.slices α β e).atlas.domain i,
        ρ ((E.bifoldEnds hα hβ).index e i) (timeCons t x) = 1) :
    E.leftEnd.IsAsymptotic (c₁.withForm ⟨_, isConnection_carriedForm hρ c.isConnection⟩) α
        (Iic (-2)) ∧
      E.rightEnd.IsAsymptotic (c₁.withForm ⟨_, isConnection_carriedForm hρ c.isConnection⟩) β
        (Ici 2) := by
  have h1 (e) {i} {t} (ht) (x) := (E.bifoldEnds hα hβ).carriedForm_eq_of_eq_one (e := e) (i := i)
    (t := t) c.isConnection.2.1 (h e i) ht x
  refine ⟨⟨hα₂.1, hα₂.2.1, hα₂.2.2.1, isExpSmall_congr
    (isOpen_Iio (a := -(1 + δ))) (fun t ht => ?_) (fun t ht i x hx => ?_) hα.2.2.2⟩, hβ₂.1, hβ₂.2.1,
      hβ₂.2.2.1, isExpSmall_congr (isOpen_Ioi (a := 1 + δ))
        (fun t ht => ?_) (fun t ht i x hx => ?_) hβ.2.2.2⟩
  · exact show t < -(1 + δ) by linarith [show t ≤ -2 from ht]
  · have h2 := (h1 (.inl 0) (i := i) (t := t) (show 1 + δ < -1 * t by
      linarith [show t < -(1 + δ) from ht]) x).symm
    exact ⟨congrArg (· - _) (congrFun h2 0), fun μ => congrArg (· - _) (congrFun h2 μ.succ)⟩
  · exact show 1 + δ < t by linarith [show 2 ≤ t from ht]
  · have h2 := (h1 (.inr 0) (i := i) (t := t) (show 1 + δ < 1 * t by
      linarith [show 1 + δ < t from ht]) x).symm
    exact ⟨congrArg (· - _) (congrFun h2 0), fun μ => congrArg (· - _) (congrFun h2 μ.succ)⟩

end CobordismData

end FarTopology.Excision
