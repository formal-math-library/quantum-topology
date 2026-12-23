/-
Extension of scalars for the framed HOMFLYPT skein.
-/
import Canon.Homfly.FramedSkeinAlgebra

/-!
# Extension of scalars for the framed HOMFLYPT skein

A ring homomorphism `f : A →+* B` carries the framed HOMFLYPT skein with parameters in `A` to the
one with the parameters' images in `B`, every link to itself.  The second skein is the first with
its scalars extended along `f`, and for a thickened surface the map is multiplicative.

## Main results

* `FurtherTheory.FramedSkein.extendScalars`: the semilinear map.
* `FurtherTheory.FramedSkein.existsUnique_extendScalars`: its universal property.
* `FurtherTheory.FramedSkein.extendScalars_mul`: it is multiplicative.
-/

noncomputable section

namespace FurtherTheory.FramedSkein

open scoped Manifold ContDiff
open Homfly Skein

variable {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The semilinear map between formal combinations of links which applies `f` to the
coefficients. -/
def mapCoefficients : (OrientedLinkClass I M →₀ A) →ₛₗ[f] (OrientedLinkClass I M →₀ B) where
  __ := Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
  map_smul' r x := Finsupp.ext fun c => map_mul f r (x c)

/-- The value of `mapCoefficients` on a multiple of one link. -/
theorem mapCoefficients_single (c : OrientedLinkClass I M) (r : A) :
    mapCoefficients f (Finsupp.single c r) = Finsupp.single c (f r) :=
  Finsupp.mapRange_single (hf := map_zero f)

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M) (a z δ : A)

/-- The semilinear map from the framed skein with parameters `a`, `z`, `δ` to the one with
parameters `f a`, `f z`, `f δ` which sends every link to itself. -/
def extendScalars : FramedSkein o a z δ →ₛₗ[f] FramedSkein o (f a) (f z) (f δ) :=
  Submodule.liftQ _ ((Submodule.mkQ _).comp (mapCoefficients f)) <| Submodule.span_le.2 <| by
    rintro x ((⟨n, m, bp, bm, bz, hp, hm, hz, h, rfl⟩ | ⟨n, b, k, c, hb, hc, h, rfl⟩) |
      ⟨n, b, φ, hb, hb', hφ, hd, rfl⟩)
    · refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inl
        ⟨n, m, bp, bm, bz, hp, hm, hz, h, ?_⟩)))
      simp [mapCoefficients_single]
    · refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inl (Or.inr
        ⟨n, b, k, c, hb, hc, h, ?_⟩)))
      simp [mapCoefficients_single]
    · refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr
        ⟨n, b, φ, hb, hb', hφ, hd, ?_⟩))
      simp [mapCoefficients_single]

/-- Extension of scalars sends the class of a link to the class of that link. -/
theorem extendScalars_mk {n : ℕ} (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b) :
    extendScalars f o a z δ (FramedSkein.mk o a z δ b hb) = FramedSkein.mk o _ _ _ b hb :=
  (Submodule.liftQ_apply _ _ _).trans (congrArg Submodule.Quotient.mk
    ((mapCoefficients_single f _ _).trans (congrArg _ (map_one f))))

variable {f o a z δ}

/-- Two semilinear maps on the skein which agree on the classes of links are equal. -/
theorem semilinear_ext {P : Type*} [AddCommGroup P] [Module B P]
    {g g' : FramedSkein o a z δ →ₛₗ[f] P}
    (h : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      g (FramedSkein.mk o a z δ b hb) = g' (FramedSkein.mk o a z δ b hb)) : g = g' :=
  let _ : Module A P := Module.compHom P f
  let linear (k : FramedSkein o a z δ →ₛₗ[f] P) : FramedSkein o a z δ →ₗ[A] P :=
    { toFun := k, map_add' := map_add k, map_smul' := map_smulₛₗ k }
  LinearMap.ext fun x =>
    LinearMap.congr_fun (FramedSkein.hom_ext (f := linear g) (g := linear g') h) x

/-- The skein over `B` is the skein over `A` with its scalars extended: a semilinear map on the
latter is a linear map on the former in exactly one way. -/
theorem existsUnique_extendScalars {P : Type*} [AddCommGroup P] [Module B P]
    (g : FramedSkein o a z δ →ₛₗ[f] P) :
    ∃! G : FramedSkein o (f a) (f z) (f δ) →ₗ[B] P, ∀ x, G (extendScalars f o a z δ x) = g x := by
  let G : FramedSkein o (f a) (f z) (f δ) →ₗ[B] P :=
    FramedSkein.lift (fun c => g (Submodule.Quotient.mk (Finsupp.single c 1)))
      (fun n m bp bm bz hp hm hz h => (map_sub g _ _).symm.trans
        ((congrArg g (FramedSkein.mk_triple hp hm hz h)).trans (map_smulₛₗ g z _)))
      (fun n b k c hb hc h => (congrArg g (FramedSkein.mk_twist hb hc h)).trans (map_smulₛₗ g a _))
      fun n b φ hb hb' hφ hd =>
        (congrArg g (FramedSkein.mk_circle hb hb' hφ hd)).trans (map_smulₛₗ g δ _)
  have hG : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : IsBandFamily I b),
      G (FramedSkein.mk o _ _ _ b hb) = g (FramedSkein.mk o a z δ b hb) := fun n b hb =>
    FramedSkein.lift_mk _ _ _ _ b hb
  refine ⟨G, LinearMap.congr_fun (f := G.comp (extendScalars f o a z δ)) (semilinear_ext
    fun n b hb => (congrArg G (extendScalars_mk f o a z δ b hb)).trans (hG n b hb)),
    fun G' h => FramedSkein.hom_ext fun n b hb => ?_⟩
  rw [hG, ← extendScalars_mk f o a z δ b hb, h]

end Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F) (a z δ : A)

/-- On the skein algebra of a surface extension of scalars is multiplicative. -/
theorem extendScalars_mul (x y : FramedSkein (thickenedOrientation o) a z δ) :
    extendScalars f _ a z δ (FramedSkeinAlgebra.mul o a z δ x y) =
      FramedSkeinAlgebra.mul o _ _ _ (extendScalars f _ a z δ x) (extendScalars f _ a z δ y) := by
  have key : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
      (extendScalars f (thickenedOrientation o) a z δ).comp
          (FramedSkeinAlgebra.mul o a z δ (FramedSkein.mk _ a z δ b hb)) =
        (FramedSkeinAlgebra.mul o _ _ _ (FramedSkein.mk _ _ _ _ b hb)).comp
          (extendScalars f _ a z δ) := fun n b hb => semilinear_ext fun m c hc => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, FramedSkeinAlgebra.mul_mk, extendScalars_mk,
      extendScalars_mk, FramedSkeinAlgebra.mul_mk]
  refine LinearMap.congr_fun
    (f := (extendScalars f (thickenedOrientation o) a z δ).comp
      ((FramedSkeinAlgebra.mul o a z δ).flip y))
    (g := ((FramedSkeinAlgebra.mul o _ _ _).flip (extendScalars f _ a z δ y)).comp
      (extendScalars f _ a z δ)) (semilinear_ext fun n b hb => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply,
    extendScalars_mk]
  exact LinearMap.congr_fun (key n b hb) y

variable {a z δ} in
/-- Extension of scalars for the skein algebra of a surface, the parameters over `B` being given
under names of their own: every link goes to itself, products go to products, and a semilinear map
on the algebra over `A` is a linear map on the algebra over `B` in exactly one way. -/
theorem exists_extendScalars {a' z' δ' : B} (ha : a' = f a) (hz : z' = f z) (hδ : δ' = f δ) :
    ∃ e : FramedSkeinAlgebra o a z δ →ₛₗ[f] FramedSkeinAlgebra o a' z' δ',
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b),
        e (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _ b hb) ∧
      (∀ x y, e (x * y) = e x * e y) ∧
      ∀ (P : Type) [AddCommGroup P] [Module B P] (g : FramedSkeinAlgebra o a z δ →ₛₗ[f] P),
        ∃! G : FramedSkeinAlgebra o a' z' δ' →ₗ[B] P, ∀ x, G (e x) = g x := by
  subst ha hz hδ
  exact ⟨extendScalars f _ a z δ, fun n b hb => extendScalars_mk f _ a z δ b hb,
    extendScalars_mul f o a z δ, fun P _ _ g => existsUnique_extendScalars g⟩

end FurtherTheory.FramedSkein

end
