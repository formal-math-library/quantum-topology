/-
Square roots of canonical bundles and volume forms.
-/
import Canon.FurtherTheory.LagrangianFloer.SpinLagrangian
import Canon.Lemmas.FurtherTheory.SkeinFloer.RootCover
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeForm

/-!
# Square roots of canonical bundles and volume forms

A continuous volume form on a complex manifold gives a square root of the canonical bundle, whose
line bundle is trivial.  In every square root the elements with this form as their square are a
double cover of the manifold.  Over a simply connected manifold every square root is of the first
form: it has a continuous section whose square is the given volume form.

## Main definitions

* `FurtherTheory.SkeinFloer.volumeRoot`: the square roots of volume forms.

## Main results

* `FurtherTheory.SkeinFloer.isDoubleCovering_square_eq`
* `FurtherTheory.SkeinFloer.exists_section_square_eq`
-/

open Bundle Topology Set Filter FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]
  [IsManifold 𝓘(ℂ, Coord n) ω L]

variable {η : ∀ x : L, TangentSpace 𝓘(ℂ, Coord n) x [⋀^Fin n]→L[ℂ] ℂ}

/-- The square root of the canonical bundle with a section whose square is a given volume form. -/
def volumeRoot (h : IsVolumeForm η) : CanonicalRoot n L where
  fibre := Bundle.Trivial L ℂ
  square x c := (show ℂ from c) ^ 2 • η x
  square_smul x c s := by
    show (c * s) ^ 2 • η x = _
    rw [mul_pow, mul_smul]
  square_ne_zero x s hs := smul_ne_zero (pow_ne_zero 2 hs) (h.ne_zero x)
  continuous_square := h.continuous_mul (continuous_pow 2)

/-- The squares of the elements of a square root are the multiples of a volume form by a continuous
quadratic function without zeros on the nonzero elements. -/
theorem exists_quadratic (h : IsVolumeForm η) (S : CanonicalRoot n L) :
    ∃ q : TotalSpace ℂ S.fibre → ℂ, Continuous q ∧
      (∀ (p : TotalSpace ℂ S.fibre) (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) p.proj),
        S.square p.proj p.snd v = q p * η p.proj v) ∧
      (∀ x (c : ℂ) (w : S.fibre x), q ⟨x, c • w⟩ = c ^ 2 * q ⟨x, w⟩) ∧
      ∀ x (w : S.fibre x), w ≠ 0 → q ⟨x, w⟩ ≠ 0 := by
  let q : TotalSpace ℂ S.fibre → ℂ := fun p =>
    S.square p.proj p.snd (Pi.basisFun ℂ (Fin n)) / η p.proj (Pi.basisFun ℂ (Fin n))
  have hη : ∀ x, η x (Pi.basisFun ℂ (Fin n)) ≠ 0 := fun x =>
    alternating_basis_ne_zero (h.ne_zero x) _
  -- the quotient can be computed with any frame
  have hq : ∀ (p : TotalSpace ℂ S.fibre) (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) p.proj),
      S.square p.proj p.snd v = q p * η p.proj v := fun p v => by
    rw [div_mul_eq_mul_div, eq_div_iff (hη _)]
    exact alternating_mul_comm (S.square p.proj p.snd) (η p.proj) v _
  have hc : Continuous q := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    let e := trivializationAt (Coord n) (TangentSpace 𝓘(ℂ, Coord n) : L → Type _) p₀.proj
    have he : p₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₀.proj
    let v : ∀ x : L, Fin n → TangentSpace 𝓘(ℂ, Coord n) x := fun x i => e.symm x (Pi.single i 1)
    have hp : Continuous fun p : TotalSpace ℂ S.fibre => p.proj := FiberBundle.continuous_proj ℂ _
    have hv : ContinuousAt (fun (p : TotalSpace ℂ S.fibre) i =>
        (⟨p.proj, v p.proj i⟩ : TangentBundle 𝓘(ℂ, Coord n) L)) p₀ :=
      continuousAt_pi.2 fun i => (e.continuousOn_symm.continuousAt
        (x := (p₀.proj, (Pi.single i 1 : Coord n)))
        ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨he, trivial⟩)).comp
        (f := fun p : TotalSpace ℂ S.fibre => (p.proj, (Pi.single i 1 : Coord n))) (by fun_prop)
    have hv0 : ∀ x ∈ e.baseSet, η x (v x) ≠ 0 := fun x hx => by
      let b : Module.Basis (Fin n) ℂ (Coord n) := (Pi.basisFun ℂ (Fin n)).map
        (e.continuousLinearEquivAt ℂ x hx).symm.toLinearEquiv
      have hb : ⇑b = v x := funext fun i => ((Pi.basisFun ℂ (Fin n)).map_apply _ i).trans
        (congrArg (e.continuousLinearEquivAt ℂ x hx).symm (Pi.basisFun_apply ℂ _ i))
      exact hb ▸ alternating_basis_ne_zero (h.ne_zero x) b
    have hS : ContinuousAt (fun p : TotalSpace ℂ S.fibre => S.square p.proj p.snd (v p.proj)) p₀ :=
      S.continuous_square.continuousAt.comp (f := fun p : TotalSpace ℂ S.fibre =>
        (⟨(p, fun i => ⟨p.proj, v p.proj i⟩), fun _ => rfl⟩ : {p : TotalSpace ℂ S.fibre ×
          (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj}))
        (IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_id.prodMk hv))
    have hE : ContinuousAt (fun p : TotalSpace ℂ S.fibre => η p.proj (v p.proj)) p₀ :=
      h.continuous.continuousAt.comp (f := fun p : TotalSpace ℂ S.fibre =>
        (⟨(p.proj, fun i => ⟨p.proj, v p.proj i⟩), fun _ => rfl⟩ : {p : L ×
          (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1}))
        (IsInducing.subtypeVal.continuousAt_iff.2 (hp.continuousAt.prodMk hv))
    refine (hS.div hE (hv0 _ he)).congr ?_
    filter_upwards [(e.open_baseSet.preimage hp).mem_nhds he] with p hpe
    show S.square p.proj p.snd (v p.proj) / η p.proj (v p.proj) = q p
    rw [hq p (v p.proj), mul_div_cancel_right₀ _ (hv0 _ hpe)]
  exact ⟨q, hc, hq, fun x c w => by
    show S.square x (c • w) _ / _ = c ^ 2 * (S.square x w _ / _)
    rw [S.square_smul]
    exact mul_div_assoc _ _ _, fun x w hw =>
      div_ne_zero (alternating_basis_ne_zero (S.square_ne_zero x w hw) _) (hη x)⟩

/-- **Double covers**: the elements of a square root with a given volume form as their square are a
double cover. -/
theorem isDoubleCovering_square_eq (h : IsVolumeForm η) (S : CanonicalRoot n L) :
    IsDoubleCovering fun w : {w : TotalSpace ℂ S.fibre // S.square w.proj w.snd = η w.proj} =>
      w.1.proj := by
  obtain ⟨q, hc, hq, hsq, h0⟩ := exists_quadratic h S
  have e : (fun w : TotalSpace ℂ S.fibre => S.square w.proj w.snd = η w.proj) = fun w => q w = 1 :=
    funext fun w => propext ⟨fun hw => by
      have h1 := hq w (Pi.basisFun ℂ (Fin n))
      rw [hw] at h1
      exact mul_right_cancel₀ (alternating_basis_ne_zero (h.ne_zero w.proj) _)
        (h1.symm.trans (one_mul _).symm), fun hw => ContinuousAlternatingMap.ext fun v => by
          rw [hq w v, hw, one_mul]⟩
  have key : ∀ P : TotalSpace ℂ S.fibre → Prop, P = (fun w => q w = 1) →
      IsDoubleCovering fun w : {w : TotalSpace ℂ S.fibre // P w} => w.1.proj := by
    rintro _ rfl
    exact isDoubleCovering_quadratic (.refl ℂ ℂ) hc hsq h0
  exact key _ e

/-- **Square roots over simply connected manifolds** have sections with given square. -/
theorem exists_section_square_eq [SimplyConnectedSpace L] [LocallyPathConnectedSpace L]
    (h : IsVolumeForm η) (S : CanonicalRoot n L) : ∃ s : ∀ x, S.fibre x,
      (Continuous fun x => TotalSpace.mk' ℂ x (s x)) ∧ ∀ x, S.square x (s x) = η x := by
  obtain ⟨q, hc, hq, hsq, h0⟩ := exists_quadratic h S
  obtain ⟨s, hs, hs1⟩ := exists_section_quadratic (.refl ℂ ℂ) hc hsq h0
  refine ⟨s, hs, fun x => ContinuousAlternatingMap.ext fun v => ?_⟩
  rw [hq ⟨x, s x⟩ v, hs1, one_mul]

end FurtherTheory.SkeinFloer

end
