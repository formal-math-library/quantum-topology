/-
Strips of an open book are slid along loops to the strips of another one.
-/
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSlide
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonInPage
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripMatch
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.StripOrientation
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Strips are slid along loops

The strips of two open books cross the same loops of a common part of their pages, but at different
places.  An isotopy inside the pages of the one book slides its strips along the loops to those of
the other one: the crossings are slid first, then the strips are matched near them.

## Main results

* `FurtherProofs.ContactClass.exists_isotopy_slide_strip`: one loop.
* `FurtherProofs.ContactClass.IsStripBook.exists_isotopy_strip_eq`: all loops.
-/

section Family

open scoped Manifold Topology ContDiff
open Module

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A map does not carry an orientation and its opposite to the same one. -/
private theorem not_carriesOrientation_neg {a : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {b : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (h : CarriesOrientation (E := E) (E' := E') a b L)
    (h' : CarriesOrientation (E := E) (E' := E') (-a) b L) : False := by
  have key : ∀ C : E ≃ₗ[ℝ] E', _root_.Orientation.reindex ℝ E' (finCongr C.finrank_eq)
      (_root_.Orientation.map _ C (-a)) = -_root_.Orientation.reindex ℝ E' (finCongr C.finrank_eq)
      (_root_.Orientation.map _ C a) := fun C => by
    rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg]
  obtain ⟨A, hA, hAo⟩ := h
  obtain ⟨B, hB, hBo⟩ := h'
  have hBA : B = A := LinearEquiv.ext fun v => (hB v).trans (hA v).symm
  subst hBA
  exact Module.Ray.ne_neg_self b (hBo.symm.trans ((key _).trans (congrArg Neg.neg hAo)))

/-- For a family of maps `f t` which is jointly `C¹`, carrying an orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
private theorem eventually_carriesOrientation [FiniteDimensional ℝ E]
    {a : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : CarriesOrientation (E := E) (E' := E') a (o'.toFun (f t₀ x₀))
      (mfderiv I I' (f t₀) x₀ : E →L[ℝ] E')) :
    ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') a (o'.toFun (f t x₀))
      (mfderiv I I' (f t) x₀ : E →L[ℝ] E') := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') a
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- Carrying an orientation at a fixed point does not depend on the parameter of a family. -/
private theorem carriesOrientation_of_family [FiniteDimensional ℝ E]
    {a : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : CarriesOrientation (E := E) (E' := E') a (o'.toFun (f t₀ x₀))
      (mfderiv I I' (f t₀) x₀ : E →L[ℝ] E')) (t : ℝ) :
    CarriesOrientation (E := E) (E' := E') a (o'.toFun (f t x₀))
      (mfderiv I I' (f t) x₀ : E →L[ℝ] E') := by
  have hneg : ∀ (C : E ≃ₗ[ℝ] E') (b : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))),
      _root_.Orientation.reindex ℝ E' (finCongr C.finrank_eq) (_root_.Orientation.map _ C a) = -b →
      _root_.Orientation.reindex ℝ E' (finCongr C.finrank_eq)
        (_root_.Orientation.map _ C (-a)) = b := fun C b h => by
    rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg, h]
    exact neg_neg b
  have hS : ∀ c : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      IsOpen {t : ℝ | CarriesOrientation (E := E) (E' := E') c (o'.toFun (f t x₀))
        (mfderiv I I' (f t) x₀ : E →L[ℝ] E')} := fun c =>
    isOpen_iff_mem_nhds.2 fun t ht => eventually_carriesOrientation (hf t) ht
  have hc : {t : ℝ | CarriesOrientation (E := E) (E' := E') a (o'.toFun (f t x₀))
        (mfderiv I I' (f t) x₀ : E →L[ℝ] E')}ᶜ =
      {t : ℝ | CarriesOrientation (E := E) (E' := E') (-a) (o'.toFun (f t x₀))
        (mfderiv I I' (f t) x₀ : E →L[ℝ] E')} :=
    Set.ext fun t => ⟨fun ht => by
      obtain ⟨A, hA, hAo⟩ := (carriesOrientation_or_neg (E := E) (E' := E') (w := a)
        (w' := o'.toFun (f t x₀)) (L := (mfderiv I I' (f t) x₀ : E →L[ℝ] E'))
        (hL := hbij t)).resolve_left ht
      exact ⟨A, hA, hneg A (o'.toFun (f t x₀)) hAo⟩,
      fun ht h => not_carriesOrientation_neg (E := E) (E' := E') (a := a)
        (b := o'.toFun (f t x₀)) (L := (mfderiv I I' (f t) x₀ : E →L[ℝ] E')) h ht⟩
  have hclosed := isOpen_compl_iff.1 (hc ▸ hS (-a))
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hS a⟩ ⟨t₀, h₀⟩) t

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ :=
  carriesOrientation_of_family (E := E) (E' := E') (a := o.toFun x₀) (o' := o') hf hbij h₀ t

end Manifold

end Family

open Set Function Filter Topology ContactClass FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

section Triple

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {x : M}

/-- Maps that preserve orientation carry positive triples to positive ones. -/
theorem IsPositiveTriple.mfderiv {f : M → M} (hf : o.PreservesAt o f x)
    {u v w : TangentSpace (𝓡 3) x} (h : IsPositiveTriple o x u v w) :
    IsPositiveTriple o (f x) (mfderiv (𝓡 3) (𝓡 3) f x u) (mfderiv (𝓡 3) (𝓡 3) f x v)
      (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨b, hb, hpos⟩ := h
  obtain ⟨b', hb'⟩ := exists_positiveBasis o (f x)
  have h1 := (Manifold.reindex_map_orientation_eq_iff finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin A.finrank_eq b b' A).1 (by rw [hb', ← hAo, hb]; rfl)
  refine ⟨b', hb', lt_of_lt_of_eq ((det_map_pos_iff h1 ![u, v, w]).2 hpos)
    (congrArg b'.det (funext fun i => ?_))⟩
  fin_cases i <;> exact hA _

/-- The sign of a triple whose first two vectors are changed in their plane. -/
theorem IsPositiveTriple.pos_of_smul {u v w : TangentSpace (𝓡 3) x} (h : IsPositiveTriple o x u v w)
    {a b c : ℝ} (hb : 0 < b) (h' : IsPositiveTriple o x (a • u + c • v) (b • v) w) : 0 < a := by
  obtain ⟨e, he, hpos⟩ := h
  rw [isPositiveTriple_iff he] at h'
  have h1 : e.det ![a • u + c • v, b • v, w] = a * (b * e.det ![u, v, w]) := by
    simp only [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
    simp
    ring
  rw [h1] at h'
  exact pos_of_mul_pos_left h' (mul_pos hb hpos).le

end Triple

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of a curve in a strip. -/
theorem mfderiv_comp_curve {F : ℝ × ℝ → M} {p w : ℝ × ℝ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p) {κ : ℝ → ℝ × ℝ} (hκ : HasDerivAt κ w 0)
    (h0 : κ 0 = p) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (F ∘ κ) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p w := by
  subst h0
  have h := hF.hasMFDerivAt.comp 0 hκ.hasFDerivAt.hasMFDerivAt
  exact (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (κ 0)) (one_smul ℝ w))

/-- **One loop.**  A strip of a page that crosses a curve is carried along the curve to another
strip that crosses it, in the same direction, by an isotopy that keeps the pages and the curve. -/
theorem exists_isotopy_slide_strip {B : Set M} (hB : IsClosed B) {π : M → ℂ}
    (hsm : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hγ' : ∀ u, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ) ≠ 0) (hpage : ∀ u, π (γ u) = -1 ∧ γ u ∉ B)
    (hinj : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, γ u = γ v → u = v) {F f : ℝ × ℝ → M}
    (hF : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p) ∧ π (F p) = -1 ∧ F p ∉ B)
    (hf : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p) ∧ π (f p) = -1 ∧ f p ∉ B)
    -- both strips are positive
    (hFo : ∃ v : TangentSpace (𝓡 3) (F (1 / 2, 0)),
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (F (1 / 2, 0)) v) = -Complex.I ∧
        IsPositiveTriple o (F (1 / 2, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F (1 / 2, 0) ((0 : ℝ), (1 : ℝ))) v)
    (hfo : ∀ v : TangentSpace (𝓡 3) (f (1 / 2, 0)),
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (f (1 / 2, 0)) v) = -Complex.I →
        IsPositiveTriple o (f (1 / 2, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (1 / 2, 0) ((1 : ℝ), (0 : ℝ)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f (1 / 2, 0) ((0 : ℝ), (1 : ℝ))) v)
    -- the crossings
    {a b c : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hc : 0 < c)
    (hFγ : ∀ᶠ u in 𝓝 (0 : ℝ), γ (a + u) = F (1 / 2, c * u)) {θ : ℝ → ℝ}
    (hθ : ContDiffAt ℝ ∞ θ b) (hθ0 : θ b = 0) (hθ' : 0 < deriv θ b)
    (hfγ : ∀ᶠ u in 𝓝 b, γ u = f (1 / 2, θ u)) {N : Set M} (hN : IsOpen N)
    (hγN : ∀ u ∈ uIcc a b, γ u ∈ N) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N, ψ t x = x) ∧ (∀ t, ∀ x ∈ B, ψ t x = x) ∧
      (∀ t, ∀ x ∉ B, ψ t x ∉ B ∧ π (ψ t x) = π x) ∧ ψ 1 '' (γ '' Icc 0 1) = γ '' Icc 0 1 ∧
      ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F p) = f p := by
  set p₀ : ℝ × ℝ := (1 / 2, 0)
  have hF0 : F p₀ = γ a := by
    have h1 := hFγ.self_of_nhds
    rwa [mul_zero, add_zero, eq_comm] at h1
  have hf0 : f p₀ = γ b := by
    have h1 := hfγ.self_of_nhds
    rwa [hθ0, eq_comm] at h1
  obtain ⟨φ, hφi, hφN, hφB, hφπ, hφΓ, hφγ⟩ := exists_isotopy_slide hB hsm hγ hγ' hpage hinj ha hb
    hN hγN
  obtain ⟨hφ, hφ0, -⟩ := id hφi
  have hφd : ∀ t x, Bijective (mfderiv (𝓡 3) (𝓡 3) (φ t) x) := fun t x =>
    ((φ t).mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hφo : o.PreservesAt o (φ 1) (F p₀) := Manifold.Orientation.PreservesAt.of_family
    (f := fun t x => φ t x) (t₀ := 0) (fun t => (hφ.of_le (by simp)).contMDiffAt)
    (fun t => hφd t _) (by
      rw [hφ0]
      exact Manifold.Orientation.preservesAt_id o _) 1
  let F' : ℝ × ℝ → M := fun p => φ 1 (F p)
  have hF' : ∀ᶠ p in 𝓝 p₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F' p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F' p) ∧ π (F' p) = -1 ∧ F' p ∉ B := by
    filter_upwards [hF] with p hp
    refine ⟨(φ 1).contMDiff.contMDiffAt.comp p hp.1, ?_, (hφπ 1 _ hp.2.2.2).2.trans hp.2.2.1,
      (hφπ 1 _ hp.2.2.2).1⟩
    have h1 := mfderiv_comp (g := φ 1) (f := F) p ((φ 1).contMDiff.mdifferentiableAt (by simp))
      (hp.1.mdifferentiableAt (by simp))
    exact (congrArg DFunLike.coe h1).symm ▸ (hφd 1 _).injective.comp hp.2.1
  -- the middle lines
  let β : ℝ → ℝ := fun u => θ (b + u / c)
  have hβ0 : β 0 = 0 := by simp [β, hθ0]
  have hβ : HasDerivAt β (deriv θ b / c) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => b + u / c) (1 / c) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const c).const_add b
    have h2 : HasDerivAt θ (deriv θ b) (b + 0 / c) := by
      rw [zero_div, add_zero]
      exact (hθ.differentiableAt (by simp)).hasDerivAt
    exact (h2.comp 0 h1).congr_deriv (mul_one_div _ _)
  have hline : ∀ᶠ u : ℝ in 𝓝 0, F' (1 / 2, u) = f (1 / 2, β u) := by
    have h1 : Tendsto (fun u : ℝ => u / c) (𝓝 0) (𝓝 0) :=
      (continuous_id.div_const c).tendsto' 0 0 (zero_div c)
    have h2 : Tendsto (fun u : ℝ => b + u) (𝓝 0) (𝓝 b) :=
      (continuous_const.add continuous_id).tendsto' 0 b (add_zero b)
    filter_upwards [h1.eventually hFγ, h1.eventually hφγ, (h2.comp h1).eventually hfγ]
      with u h3 h4 h5
    rw [mul_div_cancel₀ _ hc.ne'] at h3
    exact (congrArg (φ 1) h3.symm).trans (h4.trans h5)
  have hF'0 : F' p₀ = f p₀ := by
    have h := hline.self_of_nhds
    rwa [hβ0] at h
  -- the directions
  have hdir : ∃ a' c' : ℝ, 0 < a' ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F' p₀ ((1 : ℝ), (0 : ℝ)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p₀ (a', c') := by
    obtain ⟨hf1, hf2, hf3, hf4⟩ := hf.self_of_nhds
    obtain ⟨hF1, hF2, hF3, hF4⟩ := hF'.self_of_nhds
    obtain ⟨hF1', -, hF3', hF4'⟩ := hF.self_of_nhds
    obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      A = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p₀ := ⟨_, rfl⟩
    obtain ⟨A', hA'⟩ : ∃ A' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      A' = mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F' p₀ := ⟨_, rfl⟩
    obtain ⟨D, hD⟩ : ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ,
      D = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (f p₀) := ⟨_, rfl⟩
    have hDA : D ∘L A = 0 := by
      have h1 : π ∘ f =ᶠ[𝓝 p₀] fun _ => (-1 : ℂ) := hf.mono fun p hp => hp.2.2.1
      have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ))
      rw [mfderiv_const, mfderiv_comp p₀ ((hsm _ hf4).1.mdifferentiableAt (by simp))
        (hf1.mdifferentiableAt (by simp))] at h2
      rw [hD, hA]
      exact h2
    have hDA' : D ∘L A' = 0 := by
      have h1 : π ∘ F' =ᶠ[𝓝 p₀] fun _ => (-1 : ℂ) := hF'.mono fun p hp => hp.2.2.1
      have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℂ))
      rw [mfderiv_const, mfderiv_comp p₀ ((hsm _ hF4).1.mdifferentiableAt (by simp))
        (hF1.mdifferentiableAt (by simp)), hF'0] at h2
      rw [hD, hA']
      exact h2
    obtain ⟨u, hu⟩ := exists_eq_of_comp_eq_zero (hA ▸ hf2) (hD ▸ (hsm _ hf4).2.2) hDA
      (v := A' (1, 0)) (DFunLike.congr_fun hDA' (1, 0))
    have hA2 : A' (0, 1) = (deriv θ b / c) • A (0, 1) := by
      have h1 : HasDerivAt (fun u : ℝ => ((1 / 2 : ℝ), u)) ((0 : ℝ), (1 : ℝ)) 0 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have h2 : HasDerivAt (fun u : ℝ => ((1 / 2 : ℝ), β u)) ((0 : ℝ), deriv θ b / c) 0 :=
        (hasDerivAt_const _ _).prodMk hβ
      have h3 := mfderiv_comp_curve (hF1.mdifferentiableAt (by simp)) h1 rfl
      have h4 := mfderiv_comp_curve (hf1.mdifferentiableAt (by simp)) h2 (Prod.ext rfl hβ0)
      rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, hA, hA']
      have h5 : F' ∘ (fun u : ℝ => ((1 / 2 : ℝ), u)) =ᶠ[𝓝 0] f ∘ fun u => ((1 / 2 : ℝ), β u) :=
        hline
      exact h3.symm.trans ((DFunLike.congr_fun h5.mfderiv_eq (1 : ℝ)).trans h4)
    obtain ⟨v₀, hv₀, hpos⟩ := hFo
    obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v = mfderiv (𝓡 3) (𝓡 3) (φ 1) (F p₀) v₀ :=
      ⟨_, rfl⟩
    have hφF : ∀ w : ℝ × ℝ, A' w = mfderiv (𝓡 3) (𝓡 3) (φ 1) (F p₀)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p₀ w) := fun w => by
      rw [hA']
      exact mfderiv_comp_apply (g := φ 1) (f := F) p₀ ((φ 1).contMDiff.mdifferentiableAt (by simp))
        (hF1'.mdifferentiableAt (by simp)) w
    have hat : ∀ x, x = f p₀ → ∀ u v w : EuclideanSpace ℝ (Fin 3), IsPositiveTriple o x u v w →
        IsPositiveTriple o (f p₀) u v w := by
      rintro _ rfl u v w h
      exact h
    have hpos' := hat _ hF'0 (A' (1, 0)) (A' (0, 1)) v (by
      rw [hφF, hφF, hv]
      exact hpos.mfderiv hφo)
    have hDv : D v = -Complex.I := by
      have h1 : π ∘ φ 1 =ᶠ[𝓝 (F p₀)] π := by
        filter_upwards [hB.isOpen_compl.mem_nhds hF4'] with y hy using (hφπ 1 y hy).2
      have h2 := mfderiv_comp_apply (g := π) (f := φ 1) (F p₀)
        ((hsm _ hF4).1.mdifferentiableAt (by simp)) ((φ 1).contMDiff.mdifferentiableAt (by simp)) v₀
      have h3 : ∀ x, x = f p₀ → (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) =
          D := by
        rintro _ rfl
        exact hD.symm
      rw [h1.mfderiv_eq] at h2
      rw [← h3 _ hF'0, hv]
      exact h2.symm.trans hv₀
    rw [hA2, ← hu] at hpos'
    have hAu : A u = u.1 • A (1, 0) + u.2 • A (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hAu] at hpos'
    rw [hA] at hpos'
    refine ⟨u.1, u.2, (hfo v (hD ▸ hDv)).pos_of_smul (div_pos hθ' hc) hpos', ?_⟩
    rw [← hA, ← hA']
    exact hu.symm
  -- near the crossing the curve is the middle line
  have hθs : HasStrictDerivAt θ (deriv θ b) b := hθ.hasStrictDerivAt (by simp)
  have hθm := hθs.map_nhds_eq hθ'.ne'
  rw [hθ0] at hθm
  have hΓ : ∃ r > 0, (∀ u ∈ Ioo (-r) r, f (1 / 2, u) ∈ γ '' Icc 0 1) ∧
      ∀ ε > 0, ∀ᶠ x in 𝓝 (f (1 / 2, 0)), x ∈ γ '' Icc 0 1 →
        ∃ u ∈ Ioo (-ε) ε, f (1 / 2, u) = x := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), f (1 / 2, u) ∈ γ '' Icc 0 1 := by
      rw [← hθm, eventually_map]
      filter_upwards [hfγ, Icc_mem_nhds hb.1 hb.2] with u hu hu' using ⟨u, hu', hu⟩
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨r, hr, fun u hu => h2 u (by simpa using abs_lt.2 hu), fun ε hε => ?_⟩
    have h3 : ∀ᶠ u in 𝓝 b, θ u ∈ Ioo (-ε) ε := hθ.continuousAt.eventually
      (Ioo_mem_nhds (by simpa [hθ0] using hε) (by simpa [hθ0] using hε))
    obtain ⟨S, hS, hSo, hbS⟩ := mem_nhds_iff.1 (hfγ.and h3)
    have h4 : f (1 / 2, 0) ∈ (γ '' (Icc 0 1 \ S))ᶜ := by
      rintro ⟨u, ⟨hu, huS⟩, hub⟩
      exact huS (hinj b hb u hu (hf0.symm.trans hub.symm) ▸ hbS)
    filter_upwards [((isCompact_Icc.diff hSo).image
      hγ.continuous).isClosed.isOpen_compl.mem_nhds h4] with x hx
    rintro ⟨u, hu, rfl⟩
    have huS : u ∈ S := by_contra fun h => hx ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨θ u, (hS huS).2, (hS huS).1.symm⟩
  obtain ⟨ξ, ⟨hξ, hξ0, -⟩, hξN, hξB, hξπ, hξΓ, hξf⟩ := exists_isotopy_strip_eq hB hsm (κ := Unit)
    (F := fun _ => F') (f := fun _ => f) (fun _ => hF') (fun _ => hf)
    (fun i j _ => Subsingleton.elim i j) (fun _ => div_pos hθ' hc) (fun _ => hβ) (fun _ => hβ0)
    (fun _ => hline) (fun _ => hdir) (fun _ => hΓ) hN fun _ => hf0 ▸ hγN b right_mem_uIcc
  refine ⟨fun t => (φ t).trans (ξ t), ⟨hξ.comp (contMDiff_fst.prodMk hφ), ?_, univ,
    isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
    fun t x hx => ?_, ?_, hξf ()⟩
  · show (φ 0).trans (ξ 0) = _
    rw [hφ0, hξ0]
    rfl
  · simp [hφN t x hx, hξN t x hx]
  · simp [hφB t x hx, hξB t x hx]
  · obtain ⟨h1, h2⟩ := hφπ t x hx
    obtain ⟨h3, h4⟩ := hξπ t _ h1
    exact ⟨h3, h4.trans h2⟩
  · show (ξ 1 ∘ φ 1) '' _ = _
    rw [image_comp, hφΓ, hξΓ]

/-- **Strips are slid along the loops.**  Loops dual to the strips `F'` of a second open book lie on
the page of a first one, with the same angle near them, and each crosses one of its strips forward,
at any time.  Then an isotopy inside the pages of the second book, which keeps the loops and the
basepoint, carries its strips to those of the first book near the crossings. -/
theorem IsStripBook.exists_isotopy_strip_eq {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n}
    {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ δ' : ℝ}
    {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M} (hB : IsStripBook o T ρ δ F)
    (hB' : IsStripBook o T' ρ' δ' F') {w : M} {g : Fin d' → ℝ → M} (hg : IsDualLoops ρ' L' F' w g)
    (hρ : ∀ᶠ x in 𝓝ˢ (⋃ i, g i '' Icc 0 1), x ∉ (⋃ i, range (L i)) ∧ ρ x = ρ' x)
    {j : Fin d' → Fin d}
    (hcross : ∀ i, ∃ u₀ ∈ Ioo (0 : ℝ) 1, ∃ θ : ℝ → ℝ, (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ θ u) ∧
      θ u₀ = 0 ∧ 0 < deriv θ u₀ ∧ ∀ᶠ u in 𝓝 u₀, g i u = F (j i) (1 / 2, θ u)) :
    ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ψ t w = w) ∧ (∀ t, ∀ x ∈ ⋃ i, range (L' i), ψ t x = x) ∧
      (∀ t, ∀ x ∉ ⋃ i, range (L' i), ψ t x ∉ (⋃ i, range (L' i)) ∧ ρ' (ψ t x) = ρ' x) ∧
      (∀ i, ψ 1 '' (g i '' Icc 0 1) = g i '' Icc 0 1) ∧
      ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F' i p) = F (j i) p := by
  choose b hb θ hθ hθ0 hθ' hgθ using hcross
  have hL' : IsClosed (⋃ i, range (L' i)) := L'.isClosed_carrier
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have huI : ∀ i, uIcc (1 / 2) (b i) ⊆ Ioo 0 1 := fun i => ordConnected_Ioo.uIcc_subset hhalf (hb i)
  have hfb : ∀ i, F (j i) (1 / 2, 0) = g i (b i) := fun i => by
    have h1 := (hgθ i).self_of_nhds
    rwa [hθ0, eq_comm] at h1
  have hF'0 : ∀ i, F' i (1 / 2, 0) = g i (1 / 2) := fun i => by
    obtain ⟨c, -, h1⟩ := hg.exists_crossing i
    have h2 := h1.self_of_nhds
    rwa [mul_zero, add_zero, eq_comm] at h2
  have hbox : ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 :=
    prod_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  -- neighbourhoods of the ways, off the other loops
  have hN : ∀ i, ∃ N : Set M, IsOpen N ∧ g i '' uIcc (1 / 2) (b i) ⊆ N ∧ w ∉ N ∧
      ∀ k ≠ i, ∀ u ∈ Icc (0 : ℝ) 1, g k u ∉ closure N := fun i => by
    have h0 : IsClosed (⋃ k ∈ ({i} : Set (Fin d'))ᶜ, g k '' Icc 0 1) :=
      (toFinite _).isClosed_biUnion fun k _ =>
        (isCompact_Icc.image (hg.contMDiff k).continuous).isClosed
    obtain ⟨N, hN, hCN, hNc⟩ := normal_exists_closure_subset (isCompact_uIcc.image
      (hg.contMDiff i).continuous).isClosed ((isClosed_singleton (x := w)).union h0).isOpen_compl
      (s := g i '' uIcc (1 / 2) (b i)) (by
        rintro _ ⟨u, hu, rfl⟩ (h1 | h1)
        · have h2 := (hg.eq_of_eq i i u (huI i hu) 0 (by simp) (h1.trans (hg.apply_zero i).symm)).2
          exact (huI i hu).1.ne' h2
        · obtain ⟨k, hk, v, hv, hvu⟩ := mem_iUnion₂.1 h1
          exact hk (hg.eq_of_eq i k u (huI i hu) v hv hvu.symm).1.symm)
    exact ⟨N, hN, hCN, fun h => hNc (subset_closure h) (.inl rfl), fun k hk u hu h =>
      hNc h (.inr (mem_iUnion₂.2 ⟨k, hk, u, hu, rfl⟩))⟩
  choose N hN hgN hwN hNk using hN
  have hFs : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F i) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i) p) ∧ ρ (F i p) = -1 := fun i => by
    filter_upwards [hbox] with p hp
    exact ⟨(hB.isStripSystem.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp),
      hB.isStripSystem.mfderiv_injective i p hp,
      (hB.isStripSystem.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩).1⟩
  have hF's : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F' i) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F' i) p) ∧ ρ' (F' i p) = -1 ∧
        F' i p ∉ ⋃ i, range (L' i) := fun i => by
    filter_upwards [hbox] with p hp
    exact ⟨(hB'.isStripSystem.contMDiffOn i).contMDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp), hB'.isStripSystem.mfderiv_injective i p hp,
      hB'.isStripSystem.mem_page i p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩⟩
  have hρb : ∀ i, ρ =ᶠ[𝓝 (g i (b i))] ρ' := fun i => by
    have h1 : g i (b i) ∈ ⋃ i, g i '' Icc 0 1 :=
      mem_iUnion.2 ⟨i, b i, Ioo_subset_Icc_self (hb i), rfl⟩
    exact (hρ.filter_mono (nhds_le_nhdsSet h1)).mono fun x hx => hx.2
  have hI : ∀ p z : ℂ, p = -1 → z = -Complex.I → 0 < (conj p * z).im := by
    rintro _ _ rfl rfl
    simp
  -- one loop
  have key : ∀ i, ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∉ N i, ψ t x = x) ∧ (∀ t, ∀ x ∈ ⋃ i, range (L' i), ψ t x = x) ∧
      (∀ t, ∀ x ∉ ⋃ i, range (L' i), ψ t x ∉ (⋃ i, range (L' i)) ∧ ρ' (ψ t x) = ρ' x) ∧
      ψ 1 '' (g i '' Icc 0 1) = g i '' Icc 0 1 ∧
      ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F' i p) = F (j i) p := fun i => by
    obtain ⟨c, hc, hgc⟩ := hg.exists_crossing i
    refine exists_isotopy_slide_strip (o := o) hL' hB'.isOpenBook.1 (hg.contMDiff i)
      (hg.mfderiv_ne_zero i) (hg.mem_page i) (fun u hu v hv h => (hg.eq_of_eq i i u hu v hv h).2)
      ?_ ?_ ?_ ?_ hhalf (hb i) hc hgc (hθ i).self_of_nhds (hθ0 i) (hθ' i) (hgθ i) (hN i)
      fun u hu => hgN i (mem_image_of_mem _ hu)
    · exact hF's i
    · have hc := (hFs (j i)).self_of_nhds.1.continuousAt.tendsto
      rw [hfb] at hc
      filter_upwards [hFs (j i), hc.eventually (hρb i),
        hc.eventually_mem (hL'.isOpen_compl.mem_nhds (hg.mem_page i (b i)).2)] with p hp hp1 hp2
      exact ⟨hp.1, hp.2.1, hp1.symm.trans hp.2.2, hp2⟩
    · obtain ⟨v, -, -, hv⟩ := exists_turningField hB'.isOpenBook.1 hB'.apply_tube
      have h1 := (hF's i).self_of_nhds
      have h2 := hv _ h1.2.2.2
      rw [h1.2.2.1, mul_neg_one] at h2
      exact ⟨v _, h2, hB'.isPositiveTriple i hbox.self_of_nhds (hI _ _ h1.2.2.1 h2)⟩
    · intro v hv
      have h1 : ρ =ᶠ[𝓝 (F (j i) (1 / 2, 0))] ρ' := hfb i ▸ hρb i
      exact hB.isPositiveTriple (j i) hbox.self_of_nhds (hI _ _ (hFs (j i)).self_of_nhds.2.2
        ((DFunLike.congr_fun h1.mfderiv_eq v).trans hv))
  suffices h : ∀ s : Finset (Fin d'), ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t x, (∀ k ∈ s, x ∉ N k) → ψ t x = x) ∧
      (∀ t, ∀ x ∈ ⋃ i, range (L' i), ψ t x = x) ∧
      (∀ t, ∀ x ∉ ⋃ i, range (L' i), ψ t x ∉ (⋃ i, range (L' i)) ∧ ρ' (ψ t x) = ρ' x) ∧
      (∀ i, ψ 1 '' (g i '' Icc 0 1) = g i '' Icc 0 1) ∧
      ∀ i ∈ s, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), ψ 1 (F' i p) = F (j i) p by
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := h Finset.univ
    exact ⟨ψ, h1, fun t => h2 t w fun k _ => hwN k, h3, h4, h5, fun i => h6 i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => Diffeomorph.refl _ M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty,
      fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ hx => ⟨hx, rfl⟩,
      fun i => image_id _, fun k hk => by simp at hk⟩
  | insert i s his ih =>
    obtain ⟨ψ, ⟨hψ, hψ0, -⟩, hψN, hψB, hψπ, hψg, hψf⟩ := ih
    obtain ⟨φ, ⟨hφ, hφ0, -⟩, hφN, hφB, hφπ, hφg, hφf⟩ := key i
    refine ⟨fun t => (ψ t).trans (φ t), ⟨hφ.comp (contMDiff_fst.prodMk hψ), ?_, univ,
      isCompact_univ, fun t x hx => absurd trivial hx⟩, fun t x hx => ?_, fun t x hx => ?_,
      fun t x hx => ?_, fun k => ?_, fun k hk => ?_⟩
    · show (ψ 0).trans (φ 0) = _
      rw [hψ0, hφ0]
      rfl
    · simp [hψN t x fun k hk => hx k (Finset.mem_insert_of_mem hk),
        hφN t x (hx i (Finset.mem_insert_self i s))]
    · simp [hψB t x hx, hφB t x hx]
    · obtain ⟨h1, h2⟩ := hψπ t x hx
      obtain ⟨h3, h4⟩ := hφπ t _ h1
      exact ⟨h3, h4.trans h2⟩
    · show (φ 1 ∘ ψ 1) '' _ = _
      rw [image_comp, hψg]
      by_cases hk : k = i
      · rw [hk, hφg]
      · refine (image_congr ?_).trans (image_id _)
        rintro _ ⟨u, hu, rfl⟩
        exact hφN 1 _ fun h => hNk i k hk u hu (subset_closure h)
    · show ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), φ 1 (ψ 1 (F' k p)) = F (j k) p
      rcases Finset.mem_insert.1 hk with rfl | hks
      · have hc := (hF's k).self_of_nhds.1.continuousAt.tendsto
        rw [hF'0] at hc
        filter_upwards [hφf, (Filter.eventually_all_finset s).2 fun l hl =>
          hc.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds (hNk l k
            (ne_of_mem_of_not_mem hl his).symm _ (Ioo_subset_Icc_self hhalf)))] with p hp hpN
        rwa [hψN 1 _ fun l hl h => hpN l hl (subset_closure h)]
      · have hc := (hFs (j k)).self_of_nhds.1.continuousAt.tendsto
        rw [hfb] at hc
        filter_upwards [hψf k hks, hc.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds
          (hNk i k (ne_of_mem_of_not_mem hks his) _ (Ioo_subset_Icc_self (hb k))))] with p hp hpN
        rw [hp, hφN 1 _ fun h => hpN (subset_closure h)]

end FurtherProofs.ContactClass
