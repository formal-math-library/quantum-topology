import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedValue
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuperLine
import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusMaps

/-!
# Values of field theories at tori

Concordant field theories twisted by the constant twist have the same value at a torus with periodic
spin structure and a constant map to the target.  The reason is that the torus has odd translations:
over `ℝ^{1|1}` with the coordinates `x` and `ξ`, the value at the torus with the map `x + ξθ` to the
line does not change when `θ` is translated.

## Main results

* `FurtherTheory.SuperTorus.eq_of_isConcordant`: concordant theories have the same value.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open CSManifold

theorem EuclideanFamily.Isometry.onGlobal_proj {S' S : CSManifold} {f : Hom S' S}
    {Y' : EuclideanFamily S'} {Y : EuclideanFamily S} (φ : EuclideanFamily.Isometry f Y' Y)
    (b : S.functions ⊤) : φ.map.onGlobal (Y.proj.onGlobal b) = Y'.proj.onGlobal (f.onGlobal b) := by
  rw [← Hom.onGlobal_comp, φ.proj_comp, Hom.onGlobal_comp]

/-- Even functions with real values are smooth maps to the line. -/
theorem exists_smoothMap {M : CSManifold.{0}} {a : M.functions ⊤}
    (ha : (M.functions ⊤).parity a = a) (hv : ∀ x, ∃ t : ℝ, M.HasValue a x t) :
    ∃ u : M.SmoothMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (⊤ : Opens (EuclideanSpace ℝ (Fin 1))),
      u.pullback (realCoord 0) = a := by
  obtain ⟨h, ⟨hh, -⟩, -⟩ := existsUnique_hom (p := 1) (q := 0) (W := ⊤) M (fun _ => a) Fin.elim0
    (fun _ => ha) (fun j => j.elim0) fun x => by
      obtain ⟨t, ht⟩ := hv x
      exact ⟨EuclideanSpace.single 0 t, trivial, fun i => by
        rw [Subsingleton.elim i 0]
        simpa using ht⟩
  obtain ⟨e, he⟩ := exists_smoothMap_equiv M (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
  exact ⟨e.symm h, by rw [← he, e.apply_symm_apply, hh]⟩

namespace SuperTorus

variable {w : ℂ} (hw : 0 < w.im) {p q p' q' : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {V' : Opens (EuclideanSpace ℝ (Fin p'))}

variable (q V) in
/-- The tori with the lattice spanned by `1` and `w` and periodic spin structure. -/
abbrev periodicTorus : EuclideanFamily (superDomain p q V) :=
  family (τ := fun _ => w) contDiffOn_const (fun _ => hw) 1

/-- The translation of `θ` by an odd function. -/
def oddTranslation (f : Hom (superDomain p' q' V') (superDomain p q V))
    {η : (superDomain p' q' V').functions ⊤}
    (hη : ((superDomain p' q' V').functions ⊤).parity η = -η) :
    EuclideanFamily.Isometry f (periodicTorus hw q' V') (periodicTorus hw q V) :=
  translate (latticePoint_const_comp w f) (a := .odd η hη) fun k => by
    rw [sign_one]
    exact one_zsmul η

/-- The function `b + ξ θ` on the tori. -/
def linear (b ξ : (superDomain p q V).functions ⊤) :
    (periodicTorus hw q V).total.functions ⊤ :=
  (periodicTorus hw q V).proj.onGlobal b + (periodicTorus hw q V).proj.onGlobal ξ * theta _ _

theorem onGlobal_linear (f : Hom (superDomain p' q' V') (superDomain p q V))
    {η : (superDomain p' q' V').functions ⊤}
    (hη : ((superDomain p' q' V').functions ⊤).parity η = -η)
    (b ξ : (superDomain p q V).functions ⊤) :
    (oddTranslation hw f hη).map.onGlobal (linear hw b ξ) =
      linear hw (f.onGlobal b + f.onGlobal ξ * η) (f.onGlobal ξ) := by
  have h := (oddTranslation hw f hη).onGlobal_proj
  have h' := onGlobal_theta (h0 := fun _ => hw) (h0' := fun _ => hw) (latticePoint_const_comp w f)
    (a := .odd η hη) fun k => by
      rw [sign_one]
      exact one_zsmul η
  refine (map_add _ _ _).trans ?_
  refine (congrArg₂ (· + ·) (h b) ((map_mul _ _ _).trans (congrArg₂ (· * ·) (h ξ) h'))).trans ?_
  refine Eq.trans ?_ (congrArg (· + _) ((map_add _ _ _).trans (congrArg _ (map_mul _ _ _))).symm)
  rw [mul_add, add_assoc]
  rfl

/-- The function `b + ξ θ` gives a smooth map to the line if `b` is even and real and `ξ` is odd. -/
theorem exists_linear {b ξ : (superDomain p q V).functions ⊤}
    (hb : ((superDomain p q V).functions ⊤).parity b = b)
    (hξ : ((superDomain p q V).functions ⊤).parity ξ = -ξ)
    (hv : ∀ x, ∃ t : ℝ, (superDomain p q V).HasValue b x t) :
    ∃ u : (periodicTorus hw q V).total.SmoothMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (⊤ : Opens (EuclideanSpace ℝ (Fin 1))), u.pullback (realCoord 0) = linear hw b ξ := by
  have hb' := ((periodicTorus hw q V).proj.onGlobal.map_parity b).symm
  have hξ' := ((periodicTorus hw q V).proj.onGlobal.map_parity ξ).symm
  rw [hb] at hb'
  rw [hξ, map_neg] at hξ'
  refine exists_smoothMap ?_ fun y => ?_
  · refine (map_add _ _ _).trans (congrArg₂ (· + ·) hb' ((map_mul _ _ _).trans ?_))
    rw [hξ', parity_theta, neg_mul_neg]
  · obtain ⟨t, ht⟩ := hv ((periodicTorus hw q V).proj y)
    have h := (ht.onGlobal (periodicTorus hw q V).proj).add (U := ⊤) trivial
      (hasValue_mul_of_odd (U := ⊤) trivial hξ' (theta _ _))
    rw [add_zero] at h
    exact ⟨t, h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [K.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold K ∞ Z] [T2Space Z]
  [SecondCountableTopology Z]

/-- A field theory over the line has the same value at a torus for all constant maps to the line. -/
theorem exists_value {g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)),
      (⊤ : Opens (EuclideanSpace ℝ (Fin 1))); K, Z⟯}
    (Φ : FieldTheory (constantTwist.{0} K Z) _ _ g) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ c : ℂ, ∀ t, Φ.IsClosedValue (periodicTorus hw 0 W) (isProperMap_proj _ _ _)
      (.const _ _ t) (algebraMap ℂ _ c) := by
  obtain ⟨u, hu⟩ := exists_linear (q := 1) hw (parity_evenCoord (0 : Fin 1)) (parity_oddCoord 0)
    fun x => ⟨_, hasValue_evenCoord x 0⟩
  obtain ⟨r, hr, -⟩ := Φ.existsUnique_closedValue (periodicTorus hw 1 ⊤) (isProperMap_proj _ _ _) u
  have h0 : ∀ {S : CSManifold}, (S.functions ⊤).parity 0 = -0 := (map_zero _).trans neg_zero.symm
  have key : ∀ g g' : Hom (superLine 2) (superLine 1), g.onGlobal (evenCoord 0) = evenCoord 0 →
      g.onGlobal (oddCoord 0) = oddCoord 0 →
      g'.onGlobal (evenCoord 0) = evenCoord 0 + oddCoord 0 * oddCoord 1 →
      g'.onGlobal (oddCoord 0) = oddCoord 0 → g.onGlobal r = g'.onGlobal r := by
    intro g g' h₁ h₂ h₃ h₄
    let φ := oddTranslation hw g h0
    let ψ := oddTranslation hw g' (η := -oddCoord 1) (by rw [map_neg, parity_oddCoord])
    have h : u.comp ψ.map = u.comp φ.map := SmoothMap.ext_realCoord fun i => by
      rw [Subsingleton.elim i 0]
      refine (congrArg ψ.map.onGlobal hu).trans ((onGlobal_linear hw g' _ _ _).trans (Eq.trans ?_
        ((congrArg φ.map.onGlobal hu).trans (onGlobal_linear hw g _ _ _)).symm))
      rw [h₁, h₂, h₃, h₄, mul_zero, add_zero, mul_neg, add_neg_cancel_right]
    exact (Φ.existsUnique_closedValue (periodicTorus hw 2 ⊤) (isProperMap_proj _ _ _)
      (u.comp φ.map)).unique (hr.map φ (bijOn_translate _ _) rfl) (hr.map ψ (bijOn_translate _ _) h)
  obtain ⟨c, hc⟩ := exists_onGlobal_eq (partialDeriv_body_eq_zero key) (W := W)
  refine ⟨c, fun t => ?_⟩
  obtain ⟨i, ⟨h₁, h₂⟩, -⟩ := existsUnique_hom (p := 1) (q := 1) (W := ⊤) (superDomain p 0 W)
    (fun j => algebraMap ℂ _ ((t.1 j : ℝ) : ℂ)) (fun _ => 0)
    (fun _ => AlgEquiv.commutes _ _) (fun _ => h0) fun _ => ⟨t.1, t.2, fun _ =>
      hasValue_algebraMap _ (U := ⊤) trivial _⟩
  let χ := oddTranslation hw i h0
  have h : u.comp χ.map = .const _ _ t := SmoothMap.ext_realCoord fun j => by
    rw [Subsingleton.elim j 0]
    refine (congrArg χ.map.onGlobal hu).trans ((onGlobal_linear hw i _ _ _).trans ?_)
    rw [h₁, h₂, mul_zero, add_zero, linear, map_zero, zero_mul, add_zero]
    exact AlgHom.commutes _ _
  have := hr.map (hM' := isProperMap_proj _ _ _) χ (bijOn_translate _ _) h
  rwa [hc] at this

/-- **Invariance under concordance**: concordant field theories twisted by the constant twist have
the same value at a torus with periodic spin structure and a constant map to the target. -/
theorem eq_of_isConcordant {Φ Ψ : FieldTheory (constantTwist.{0} 𝓘(ℝ, Unit) Unit) I X}
    (h : Φ.IsConcordant Ψ) (x : X)
    {W : Opens (EuclideanSpace ℝ (Fin p))} {r r' : (superDomain p 0 W).functions ⊤}
    (hr : Φ.IsClosedValue (periodicTorus hw 0 W) (isProperMap_proj _ _ _) (.const _ _ x) r)
    (hr' : Ψ.IsClosedValue (periodicTorus hw 0 W) (isProperMap_proj _ _ _) (.const _ _ x) r') :
    r = r' := by
  obtain ⟨Θ, ⟨e⟩, ⟨e'⟩⟩ := h
  let path : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 1)), (⊤ : Opens (EuclideanSpace ℝ (Fin 1)));
      I.prod 𝓘(ℝ), X × ℝ⟯ :=
    ⟨fun t => (x, realCoord 0 t), contMDiff_const.prodMk (realCoord 0).contMDiff⟩
  obtain ⟨c, hc⟩ := exists_value hw (Θ.pullback path) W
  have key : ∀ t : ℝ, Θ.IsClosedValue (periodicTorus hw 0 W) (isProperMap_proj _ _ _)
      (.const _ _ (x, t)) (algebraMap ℂ _ c) := fun t => by
    have ht : path ⟨EuclideanSpace.single 0 t, trivial⟩ = (x, t) :=
      Prod.ext rfl (show (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) 0 = t by simp)
    exact ht ▸ hc ⟨EuclideanSpace.single 0 t, trivial⟩
  have h₁ : (Θ.pullback (FieldTheory.bandInclusion I X ⟨Ioi 1, isOpen_Ioi⟩)).IsClosedValue
      (periodicTorus hw 0 W) (isProperMap_proj _ _ _)
      (.const _ _ (x, ⟨2, show (1 : ℝ) < 2 by norm_num⟩)) (algebraMap ℂ _ c) := key 2
  have h₂ : (Θ.pullback (FieldTheory.bandInclusion I X ⟨Iio (-1), isOpen_Iio⟩)).IsClosedValue
      (periodicTorus hw 0 W) (isProperMap_proj _ _ _)
      (.const _ _ (x, ⟨-2, show (-2 : ℝ) < -1 by norm_num⟩)) (algebraMap ℂ _ c) := key (-2)
  exact ((Φ.existsUnique_closedValue _ _ _).unique hr (h₁.iso e)).trans
    ((Ψ.existsUnique_closedValue _ _ _).unique hr' (h₂.iso e')).symm

end SuperTorus

end FurtherTheory

end
