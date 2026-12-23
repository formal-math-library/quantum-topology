/-
Systems of two pointed diagrams twisted alike along a map of the surfaces.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.Proofs.NeckSystems
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.EquivalentHomology
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# Systems twisted alike along a map of the surfaces

Let a map of the surfaces carry a set that meets every region of a pointed diagram to one that
meets every region of another, and let every class of the one have a class of the other whose
domain follows the map up to a constant.  Two systems of orientations of the first differ by a
sign of the classes that multiplies and sees the domain up to a constant, so it gives such a sign
on the second.  Thus one pair of systems of the two diagrams extends to a correspondence of all
systems, with the same ratios over corresponding classes (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, §3.6 and §10).

## Main definitions

* `HeegaardFloer.SignedStages.IsRegionMap h U`: the set and its image meet every region.

## Main results

* `HeegaardFloer.SignedStages.exists_twist_of_correspondence`: a sign carried by a relation of
  domains.
* `HeegaardFloer.SignedStages.exists_twist_forward`, `exists_twist_backward`: along a map.
-/

open scoped Manifold ContDiff
open Set Function SymmetricProductSpace FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Orientation

noncomputable section

namespace HeegaardFloer.SignedStages

variable {D D' : PointedDiagram}

/-- The map carries `U`, off the circles, off the circles, and `U` and its image meet every
region. -/
def IsRegionMap (h : D.Surface → D'.Surface) (U : Set D.Surface) : Prop :=
  (∀ p ∈ U, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧
    h p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper)) ∧
  (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ p ∈ U,
    p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q) ∧
  ∀ q ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper), ∃ p ∈ U,
    h p ∈ connectedComponentIn (offCurves (range ∘ D'.lower) (range ∘ D'.upper)) q

/-- Ratios from one system multiply to the ratio of the two others. -/
theorem hasSignRatio_mul {o₀ o o₂ : TamedOrientations D} {x y : D.Generator}
    {φ : Cls D.lower D.upper x y} {ε ε₂ : ℤˣ} (h : HasSignRatio (x := x) (y := y) o₀ o φ ε)
    (h₂ : HasSignRatio (x := x) (y := y) o₀ o₂ φ ε₂) :
    HasSignRatio (x := x) (y := y) o o₂ φ (ε * ε₂) := fun J r hJ hr b hb => by
  rw [h₂ J r hJ hr b hb, h J r hJ hr b hb, Units.val_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [mul_comm]

/-- A class has one ratio. -/
theorem hasSignRatio_tamed_unique {o o' : TamedOrientations D} {x y : D.Generator}
    {φ : Cls D.lower D.upper x y} {ε ε' : ℤˣ} (h : HasSignRatio (x := x) (y := y) o o' φ ε)
    (h' : HasSignRatio (x := x) (y := y) o o' φ ε') : ε = ε' := by
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_pointed D) hF x.2 y.2 φ 0
  have hJ := isTamedPath_complexPath D
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  exact (h _ r hJ hr).unique (h' _ r hJ hr) hJ hr hb

/-- **The ratio character** of two systems for tamed paths: it multiplies and sees the domain up
to a constant. -/
theorem exists_tamedRatioCharacter (o o' : TamedOrientations D) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄, Cls D.lower D.upper x y → ℤˣ,
      (∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
        HasSignRatio (x := x) (y := y) o o' φ (χ φ)) ∧
      (∀ ⦃x y z : D.Generator⦄ (φ : Cls D.lower D.upper x y) (φ' : Cls D.lower D.upper y z),
        χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ ⦃x y : D.Generator⦄ (φ φ' : Cls D.lower D.upper x y) (F F' : D.Surface → ℤ) (k : ℤ),
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F →
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' F' →
        (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), F' q = F q + k) → χ φ' = χ φ := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨χ, hr, hmul, hconst⟩ := FarFloer.Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses D.contMDiff_lower D.contMDiff_upper (fun _ h => h)
    (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexPath D) (fun _ _ _ => rfl) o o'
  exact ⟨χ, fun x y φ => hr φ, hmul, fun x y φ φ' F F' k hF hF' hk =>
    FarFloer.Signs.character_eq_of_isDomain D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      hmul hconst φ φ' F F' k hF hF' hk⟩

/-- **A sign of classes carried by a relation of domains.**  If every class of `D'` has a related
class of `D`, related domains add and determine one another up to constants, then for every system
of `D` some system of `D'` has from `o₀'` the ratios that it has from `o₀` over related classes. -/
theorem exists_twist_of_correspondence (e : D'.Generator → D.Generator)
    (R : (D.Surface → ℤ) → (D'.Surface → ℤ) → Prop)
    (htot : ∀ (x y : D'.Generator) (ψ : Cls D'.lower D'.upper x y) (g : D'.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g →
      ∃ (φ : Cls D.lower D.upper (e x) (e y)) (f : D.Surface → ℤ),
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ R f g)
    (hadd : ∀ f f' g g', R f g → R f' g' → R (f + f') (g + g'))
    (hR : ∀ (x y : D.Generator) (φ φ' : Cls D.lower D.upper x y) (f f' : D.Surface → ℤ)
      (g g' : D'.Surface → ℤ) (n : ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' → R f g → R f' g' →
      (∀ q ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper), g' q = g q + n) →
      ∃ k, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' q = f q + k)
    (o₀ o : TamedOrientations D) (o₀' : TamedOrientations D') :
    ∃ o' : TamedOrientations D', ∀ (x y : D'.Generator) (φ : Cls D.lower D.upper (e x) (e y))
      (ψ : Cls D'.lower D'.upper x y) (f : D.Surface → ℤ) (g : D'.Surface → ℤ) (ε : ℤˣ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g → R f g →
      HasSignRatio (x := e x) (y := e y) o₀ o φ ε →
        HasSignRatio (x := x) (y := y) o₀' o' ψ ε := by
  obtain ⟨χ, hχ, hχm, hχd⟩ := exists_tamedRatioCharacter o₀ o
  choose dom hdom using fun (x y : D'.Generator) (ψ : Cls D'.lower D'.upper x y) =>
    exists_isDomain ψ
  choose cls fn hfn hRfn using fun (x y : D'.Generator) (ψ : Cls D'.lower D'.upper x y) =>
    htot x y ψ (dom x y ψ) (hdom x y ψ)
  have hcongr : ∀ (x y : D.Generator) (φ φ' : Cls D.lower D.upper x y) f f' g g' (n : ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f' → R f g → R f' g' →
      (∀ q ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper), g' q = g q + n) → χ φ' = χ φ :=
    fun x y φ φ' f f' g g' n hf hf' hg hg' hn => by
      obtain ⟨k, hk⟩ := hR x y φ φ' f f' g g' n hf hf' hg hg' hn
      exact hχd φ φ' f f' k hf hf' hk
  refine ⟨twist o₀' (fun x y ψ => χ (x := e x) (y := e y) (cls x y ψ)) ?_ ?_, ?_⟩
  · intro x y z φ φ' ψ r r' T₀ T hr hr' hs hs' _ hT hψ
    have hψd := isDomain_add_of_isOver_glue x.2 y.2 z.2 hr hr' hs hs' hT hψ (hdom _ _ φ)
      (hdom _ _ φ')
    have hjd := isDomain_juxtapose (e x).2 (e y).2 (e z).2 (hfn _ _ φ) (hfn _ _ φ')
    show χ _ = χ _ * χ _
    rw [← hχm]
    exact hcongr _ _ _ _ _ _ _ _ 0 hjd (hfn _ _ ψ) (hadd _ _ _ _ (hRfn _ _ φ) (hRfn _ _ φ'))
      (hRfn _ _ ψ) fun q hq => by rw [add_zero]; exact (hdom _ _ ψ).eqOn hψd hq
  · intro x y φ φ' J r r' n M p v hr hr' hsum
    obtain ⟨k, hk⟩ := exists_eq_add_const_of_isSphereSum D'.isCurveFamily_lower
      D'.isCurveFamily_upper D'.crosses hr hr' hsum (hdom _ _ φ) (hdom _ _ φ')
    exact hcongr _ _ _ _ _ _ _ _ k (hfn _ _ φ) (hfn _ _ φ') (hRfn _ _ φ) (hRfn _ _ φ') hk
  intro x y φ ψ f g ε hf hg hfg hε J r hJ hr b hb
  show (χ (cls x y ψ) : ℤ) * _ = _
  rw [hcongr _ _ φ (cls x y ψ) f _ g _ 0 hf (hfn _ _ ψ) hfg (hRfn _ _ ψ)
      fun q hq => by rw [add_zero]; exact (hdom _ _ ψ).eqOn hg hq,
    hasSignRatio_tamed_unique (hχ _ _ φ) hε]

/-- **Systems carried forward along a map**: with one pair of systems, every system of `D` has a
partner on `D'` with the same ratios over classes with corresponding domains. -/
theorem exists_twist_forward {h : D.Surface → D'.Surface} {U : Set D.Surface}
    (hU : IsRegionMap h U) (e : D.Generator ≃ D'.Generator)
    (hback : ∀ (x y : D.Generator) (ψ : Cls D'.lower D'.upper (e x) (e y)) (g : D'.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g →
      ∃ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ) (n : ℤ),
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
          ∀ p ∈ U, g (h p) = f p + n)
    (o₀ : TamedOrientations D) (o₀' : TamedOrientations D') :
    ∃ m : TamedOrientations D → TamedOrientations D',
      ∀ (o : TamedOrientations D) (x y : D.Generator)
      (φ : Cls D.lower D.upper x y) (ψ : Cls D'.lower D'.upper (e x) (e y)) (f : D.Surface → ℤ)
      (g : D'.Surface → ℤ) (n : ℤ) (ε : ℤˣ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g →
      (∀ p ∈ U, g (h p) = f p + n) → HasSignRatio (x := x) (y := y) o₀ o φ ε →
        HasSignRatio (x := e x) (y := e y) o₀' (m o) ψ ε := by
  choose m hm using fun o => exists_twist_of_correspondence (⇑e.symm)
    (fun f g => ∃ n : ℤ, ∀ p ∈ U, g (h p) = f p + n)
    (fun x' y' ψ g hg => by
      obtain ⟨x, rfl⟩ := e.surjective x'
      obtain ⟨y, rfl⟩ := e.surjective y'
      rw [e.symm_apply_apply, e.symm_apply_apply]
      obtain ⟨φ, f, n, hf, hfg⟩ := hback x y ψ g hg
      exact ⟨φ, f, hf, n, hfg⟩)
    (fun f f' g g' ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨n + n', fun p hp => by
      simp only [Pi.add_apply, hn p hp, hn' p hp]; ring⟩)
    (fun x y φ φ' f f' g g' n hf hf' ⟨k, hk⟩ ⟨k', hk'⟩ hn => ⟨k + n - k', fun q hq => by
      obtain ⟨p, hp, hpq⟩ := hU.2.1 q hq
      rw [← hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
          (fun i => (D.isClosed_circles i).2) hq hpq,
        ← hf'.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
          (fun i => (D.isClosed_circles i).2) hq hpq]
      linarith [hn _ (hU.1 p hp).2, hk p hp, hk' p hp]⟩)
    o₀ o o₀'
  refine ⟨m, fun o x y φ ψ f g n ε hf hg hfg hε => ?_⟩
  have key := hm o (e x) (e y)
  rw [e.symm_apply_apply, e.symm_apply_apply] at key
  exact key φ ψ f g ε hf hg ⟨n, hfg⟩ hε

/-- **Systems carried backward along a map**: with one pair of systems, every system of `D'` has a
partner on `D` with the same ratios over classes with corresponding domains. -/
theorem exists_twist_backward {h : D.Surface → D'.Surface} {U : Set D.Surface}
    (hU : IsRegionMap h U) (e : D.Generator ≃ D'.Generator)
    (hforth : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∃ (ψ : Cls D'.lower D'.upper (e x) (e y)) (g : D'.Surface → ℤ) (n : ℤ),
        FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g ∧
          ∀ p ∈ U, g (h p) = f p + n)
    (o₀ : TamedOrientations D) (o₀' : TamedOrientations D') :
    ∃ m : TamedOrientations D' → TamedOrientations D,
      ∀ (o' : TamedOrientations D') (x y : D.Generator)
      (φ : Cls D.lower D.upper x y) (ψ : Cls D'.lower D'.upper (e x) (e y)) (f : D.Surface → ℤ)
      (g : D'.Surface → ℤ) (n : ℤ) (ε : ℤˣ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      FloerAnalysis.IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g →
      (∀ p ∈ U, g (h p) = f p + n) → HasSignRatio (x := e x) (y := e y) o₀' o' ψ ε →
        HasSignRatio (x := x) (y := y) o₀ (m o') φ ε := by
  choose m hm using fun o' => exists_twist_of_correspondence (⇑e)
    (fun g f => ∃ n : ℤ, ∀ p ∈ U, g (h p) = f p + n)
    (fun x y φ f hf => by
      obtain ⟨ψ, g, n, hg, hfg⟩ := hforth x y φ f hf
      exact ⟨ψ, g, hg, n, hfg⟩)
    (fun g g' f f' ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨n + n', fun p hp => by
      simp only [Pi.add_apply, hn p hp, hn' p hp]; ring⟩)
    (fun x y ψ ψ' g g' f f' n hg hg' ⟨k, hk⟩ ⟨k', hk'⟩ hn => ⟨k' + n - k, fun q hq => by
      obtain ⟨p, hp, hpq⟩ := hU.2.2 q hq
      rw [← hg.eq_of_mem_connectedComponentIn (fun i => (D'.isClosed_circles i).1)
          (fun i => (D'.isClosed_circles i).2) hq hpq,
        ← hg'.eq_of_mem_connectedComponentIn (fun i => (D'.isClosed_circles i).1)
          (fun i => (D'.isClosed_circles i).2) hq hpq]
      linarith [hn _ (hU.1 p hp).1, hk p hp, hk' p hp]⟩)
    o₀' o' o₀
  exact ⟨m, fun o' x y φ ψ f g n ε hf hg hfg hε =>
    hm o' x y ψ φ g f ε hg hf ⟨n, hfg⟩ hε⟩

end HeegaardFloer.SignedStages

end
