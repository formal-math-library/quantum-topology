import Canon.Lemmas.FurtherTheory.StolzTeichner.Coordinates
import Canon.Lemmas.FurtherTheory.StolzTeichner.Characters
import Canon.Lemmas.FurtherTheory.StolzTeichner.Complexify

/-!
# Smooth maps from supermanifolds to manifolds

A smooth map from a supermanifold with complex functions to a manifold has an underlying map of
points, and the smooth maps to an open set of `ℝ^p` are the morphisms to this open set as a
supermanifold.

## Main results

* `FurtherTheory.CSManifold.SmoothMap.existsUnique_point`: the underlying map.
* `FurtherTheory.CSManifold.exists_smoothMap_equiv`: the maps to an open set of `ℝ^p`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

namespace CSManifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- A smooth map to a manifold has an underlying map of points. -/
theorem SmoothMap.existsUnique_point {S : CSManifold.{u}} (f : SmoothMap S I X) (x : S.space) :
    ∃! y : X, ∀ g, S.HasValue (f.pullback g) x ((g y : ℝ) : ℂ) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  obtain ⟨t, ht⟩ := S.locallyTrivial x
  have := Manifold.existsUnique_eq_eval (I := I) (X := X)
    (((ExteriorAlgebra.algebraMapInv.comp (t.eval (U := ⊤) ht trivial)).restrictScalars ℝ).comp
      f.pullback)
  simp only [hasValue_iff (U := ⊤) t ht trivial]
  exact this

end

variable {p : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}

/-- Homomorphisms from the smooth functions to an exterior algebra which lie over a point and agree
on the coordinates are equal. -/
theorem algHom_ext_coordinate {n : ℕ} {Ψ Ψ' : smoothFunctions W →ₐ[ℂ] ExteriorAlgebra ℂ (Fin n → ℂ)}
    (c : W) (hc : ∀ i, ExteriorAlgebra.algebraMapInv (Ψ (coordinate i)) = ((c.1 i : ℝ) : ℂ))
    (h : ∀ i, Ψ (coordinate i) = Ψ' (coordinate i)) : Ψ = Ψ' := by
  have key := fun F : smoothFunctions W →ₐ[ℂ] ExteriorAlgebra ℂ (Fin n → ℂ) =>
    exists_algHom_extend (q := 0) F ((Algebra.ofId ℂ _).comp ExteriorAlgebra.algebraMapInv)
      fun f w => (Algebra.commutes (ExteriorAlgebra.algebraMapInv w) (F f)).symm
  choose Φ hΦ _ using key
  have := algHom_ext_coords (Ψ := Φ Ψ) (Ψ' := Φ Ψ') c (fun i => by rw [hΦ, hc])
    (fun i => by rw [hΦ, hΦ, h]) fun j => j.elim0
  exact AlgHom.ext fun f => by rw [← hΦ Ψ, this, hΦ]

/-- The coordinates as real functions. -/
def realCoord (i : Fin p) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => x.1 i, (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_subtype_val⟩

/-- Real functions as complex functions. -/
def ofRealFunctions :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] smoothFunctions W where
  toFun f := ⟨fun x => (f x : ℝ), Complex.ofRealCLM.contMDiff.comp f.contMDiff⟩
  map_one' := Subtype.ext (funext fun _ => Complex.ofReal_one)
  map_mul' _ _ := Subtype.ext (funext fun _ => Complex.ofReal_mul _ _)
  map_zero' := Subtype.ext (funext fun _ => Complex.ofReal_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => Complex.ofReal_add _ _)
  commutes' _ := rfl

variable {S : CSManifold.{0}}

/-- Smooth maps to an open set which pull the coordinates back to the same functions are equal. -/
theorem SmoothMap.ext_realCoord {f g : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W}
    (h : ∀ i, f.pullback (realCoord i) = g.pullback (realCoord i)) : f = g := by
  refine SmoothMap.ext (AlgHom.ext fun a => S.ext_eval fun t x hx hxU => ?_)
  let φ := fun f : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W =>
    complexify (D := smoothFunctions W) (e := id) (fun _ h => h)
      (((t.eval hx hxU).restrictScalars ℝ).comp f.pullback)
  have hφ : ∀ f a, φ f (ofRealFunctions a) = t.eval hx hxU (f.pullback a) := fun f a =>
    complexify_apply _ _ fun _ => rfl
  obtain ⟨y, hy, -⟩ := f.existsUnique_point x
  have e : φ f = φ g := algHom_ext_coordinate y (fun i => (congrArg _ (hφ f (realCoord i))).trans
    ((hasValue_iff t hx hxU).1 (hy (realCoord i)))) fun i => (hφ f (realCoord i)).trans
      ((congrArg (t.eval hx hxU) (h i)).trans (hφ g (realCoord i)).symm)
  rw [← hφ, ← hφ, e]

theorem openImage_top_le : Supermanifold.openImage (⊤ : Opens W) ≤ W := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- Real functions on an open set as functions on the supermanifold. -/
def realFunctions (p : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] (superDomain p 0 W).functions ⊤ :=
  let F := (ofSmooth 0).comp (compSmooth (fun y => (⟨y.1, openImage_top_le y.2⟩ : W))
    contMDiff_subtype_val)
  { toFun := fun f => F (ofRealFunctions f)
    map_one' := by rw [map_one, map_one]; rfl
    map_mul' := fun f g => by rw [map_mul, map_mul]; rfl
    map_zero' := by rw [map_zero, map_zero]; rfl
    map_add' := fun f g => by rw [map_add, map_add]; rfl
    commutes' := fun _ => rfl }

theorem parity_realFunctions (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), W; 𝓘(ℝ), ℝ⟯) :
    ((superDomain p 0 W).functions ⊤).parity (realFunctions p W f) = realFunctions p W f :=
  Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)

/-- The smooth maps to an open set of `ℝ^p` are the morphisms to the open set as a supermanifold. -/
theorem exists_smoothMap_equiv (S : CSManifold.{0}) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ e : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W ≃ Hom S (superDomain p 0 W),
      ∀ f i, (e f).onGlobal (evenCoord i) = f.pullback (realCoord i) := by
  have key : ∀ f : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W, ∃! h : Hom S (superDomain p 0 W),
      ∀ i, h.onGlobal (evenCoord i) = f.pullback (realCoord i) := fun f => by
    have := existsUnique_hom S (W := W) (fun i => f.pullback (realCoord i)) Fin.elim0
      (fun i => f.parity_pullback _) (fun j => j.elim0) fun x => by
      obtain ⟨y, hy, -⟩ := f.existsUnique_point x
      exact ⟨y.1, y.2, fun i => hy (realCoord i)⟩
    simpa only [IsEmpty.forall_iff, and_true] using this
  choose e he hu using key
  refine ⟨Equiv.ofBijective e ⟨fun f g hfg => SmoothMap.ext_realCoord fun i => ?_, fun h => ?_⟩, he⟩
  · rw [← he, hfg, he]
  · let f : SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) W :=
      { pullback := (h.onGlobal.toAlgHom.restrictScalars ℝ).comp (realFunctions p W)
        parity_pullback := fun a => (h.onGlobal.map_parity _).symm.trans
          (congrArg h.onGlobal.toAlgHom (parity_realFunctions a)) }
    exact ⟨f, (hu f h fun i => rfl).symm⟩

end CSManifold

end FurtherTheory
