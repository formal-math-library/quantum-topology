/-
The conjugate of a curve bundle.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.EulerLaws
import Canon.Lemmas.GromovWitten.CurveBundle.VectorLimit
import Mathlib.Algebra.Star.Module

/-!
# The conjugate bundle

The conjugate of a curve bundle has the same fibres, on which a complex number acts as its conjugate
did.  It is isomorphic to the dual bundle, and so it has the same Euler class.

## Main definitions

* `GromovWitten.ConjugateSpace`: the conjugate of a complex vector space.
* `GromovWitten.CurveBundle.conj`: the conjugate of a curve bundle.

## Main results

* `GromovWitten.CurveBundle.tendsToVector_conj_iff`: its converging vectors.
* `GromovWitten.CurveBundle.eulerPolynomial_conj`: its Euler class.
-/

open Set Filter Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- The **conjugate** of a complex vector space: a complex number acts as its conjugate did. -/
def ConjugateSpace (M : Type*) : Type _ :=
  M

namespace ConjugateSpace

variable (M : Type*) [AddCommGroup M]

instance : AddCommGroup (ConjugateSpace M) :=
  inferInstanceAs (AddCommGroup M)

variable [Module ℂ M]

instance : Module ℂ (ConjugateSpace M) :=
  Module.compHom M (starRingEnd ℂ)

/-- The identity, as a conjugate linear map to the conjugate space. -/
def mk : M ≃ₗ⋆[ℂ] ConjugateSpace M where
  toFun := id
  map_add' _ _ := rfl
  map_smul' c v := congrArg (fun c : ℂ => (c • v : M)) (Complex.conj_conj c).symm
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl

end ConjugateSpace

namespace CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} (V : CurveBundle g n w)

/-- The **conjugate bundle**: a complex number acts on the fibres as its conjugate did. -/
def conj : CurveBundle g n w where
  fibre C := ConjugateSpace (V.fibre C)
  dilate C t := (ConjugateSpace.mk (V.fibre C)).toLinearMap.comp
    ((V.dilate C (starRingEnd ℂ t)).comp (ConjugateSpace.mk (V.fibre C)).symm.toLinearMap)
  map {C C'} e he := (ConjugateSpace.mk (V.fibre C)).symm.trans
    ((V.map e he).trans (ConjugateSpace.mk (V.fibre C')))
  map_trans := V.map_trans
  map_dilate e he t := V.map_dilate e he (starRingEnd ℂ t)
  domain := V.domain
  isOpen_domain := V.isOpen_domain
  zero_mem_domain := V.zero_mem_domain
  frame F hN a := (ConjugateSpace.mk _).symm.trans ((V.frame F hN a).trans (starLinearEquiv ℂ))
  frame_dilate F hN a t v i := by
    refine (congrArg (starRingEnd ℂ) (V.frame_dilate F hN a (starRingEnd ℂ t) v i)).trans ?_
    rw [map_mul, map_pow, Complex.conj_conj]
    rfl
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim y :=
    (continuous_star.tendsto _).comp
      (V.tendsto_frame F hN F' hN' a ha a' ha' p p' h h' hp hp' e he γ hγ hlim (star y))

/-- The identity, as a conjugate linear map to the conjugate bundle. -/
def toConj (C : StableNodalCurve g n) : V.fibre C ≃ₗ⋆[ℂ] V.conj.fibre C :=
  ConjugateSpace.mk (V.fibre C)

variable {V} {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
  {h : ∀ k, C.carrier → (D k).carrier}

theorem conj_map_toConj {C' : StableNodalCurve g n}
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier) (he : IsNodalIso C C' e) (v : V.fibre C) :
    V.conj.map e he (V.toConj C v) = V.toConj C' (V.map e he v) :=
  rfl

/-- The converging vectors of the conjugate bundle are those of the bundle. -/
theorem tendsToVector_conj_iff {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C} :
    V.conj.TendsToVector h (fun k => V.toConj _ (x k)) (V.toConj _ x₀) ↔
      V.TendsToVector h x x₀ := by
  have h1 {α : Type} {u : ℕ → α → ℂ} {u₀ : α → ℂ} :
      Tendsto (fun k => star (u k)) atTop (𝓝 (star u₀)) ↔ Tendsto u atTop (𝓝 u₀) :=
    ⟨fun h => by simpa using h.star, fun h => h.star⟩
  exact ⟨fun H E F hN a ha p h' H' φ hφ e he γ hγ hl =>
      h1.1 (H E F hN a ha p h' H' φ hφ e he γ hγ hl),
    fun H E F hN a ha p h' H' φ hφ e he γ hγ hl =>
      h1.2 (H E F hN a ha p h' H' φ hφ e he γ hγ hl)⟩

variable (V) in
/-- The identity of the total spaces. -/
def ofConjTotal : V.conj.Total → V.Total :=
  Total.map (fun C v => (V.toConj C).symm v) fun _ _ _ _ _ => rfl

theorem ofConjTotal_mk (v : V.conj.fibre C) :
    V.ofConjTotal (.mk v) = .mk ((V.toConj C).symm v) :=
  rfl

theorem continuous_ofConjTotal : Continuous V.ofConjTotal :=
  Total.continuous_map (fun _ _ => subset_rfl) fun F hN =>
    (continuous_star.comp continuous_snd).continuousOn.congr fun q _ =>
      (V.frame F hN q.1).apply_symm_apply (star q.2)

theorem proj_ofConjTotal (x : V.conj.Total) : (V.ofConjTotal x).proj = x.proj := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  rfl

theorem ofConjTotal_smul (t : ℂ) (x : V.conj.Total) :
    V.ofConjTotal (t • x) = starRingEnd ℂ t • V.ofConjTotal x := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  rfl

theorem ofConjTotal_mem_range_zeroSection {x : V.conj.Total} :
    V.ofConjTotal x ∈ range V.zeroSection ↔ x ∈ range V.conj.zeroSection := by
  obtain ⟨C, v, rfl⟩ := Total.exists_mk x
  rw [ofConjTotal_mk]
  exact Total.mk_mem_range_zeroSection.trans Total.mk_mem_range_zeroSection.symm

variable (V) in
/-- **The Euler class of the conjugate bundle** is that of the dual bundle. -/
theorem eulerPolynomial_conj [Fintype ι] (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) :
    V.conj.eulerPolynomial hw hg = V.dual.eulerPolynomial hw hg := by
  classical
  obtain ⟨c, hc, hs, h0⟩ := V.exists_conj_dual
  refine (eulerPolynomial_eq_of_map (V := V.conj) (V' := V.dual) hw hw hg
    (c.comp ⟨V.ofConjTotal, continuous_ofConjTotal⟩)
    (fun x => (hc (V.ofConjTotal x)).trans (proj_ofConjTotal x)) (fun t x => ?_) (fun x hx => ?_)
    rfl rfl).symm
  · refine (congrArg c (ofConjTotal_smul t x)).trans ((hs _ _).trans ?_)
    rw [Complex.conj_conj]
    rfl
  · obtain ⟨b, hb⟩ := hx
    have h1 : V.dual.zeroSection b = c (V.ofConjTotal x) := hb
    refine ofConjTotal_mem_range_zeroSection.1 ⟨_, (h0 (V.ofConjTotal x) ?_).symm⟩
    rw [← hc, ← h1]
    obtain ⟨C⟩ := b
    rfl

end CurveBundle

end GromovWitten
