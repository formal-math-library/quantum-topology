import Canon.Lemmas.FurtherNotions.Chromatographic.Braid
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.DiagramPages

/-!
# The Frobenius map of a diagram is diagonalisable

The Frobenius map of the space of the diagram of a closed braid acts on the hypercohomology of the
weight pieces by diagonalisable operators.

## Main result

* `FurtherNotions.WebsterWilliamson.isDiagonalisable_diagram`
-/

open CategoryTheory Polynomial TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions

section Operator

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian

variable {V W : Endofunctor.Coalgebra (𝟭 (ModuleCat.{0} ℂ))}

/-- An operator that is isomorphic to a diagonalisable one is diagonalisable. -/
theorem IsDiagonalisable.of_iso (h : IsDiagonalisable V) (e : V ≅ W) : IsDiagonalisable W :=
  h.imp fun _ ↦ aeval_eq_zero_of_injective e.inv.f.hom
    (((Endofunctor.Coalgebra.forget _).mapIso e).toLinearEquiv.symm.injective)
    (LinearMap.ext fun x ↦ (ConcreteCategory.congr_hom e.inv.h x).symm)

/-- A multiple of a diagonalisable operator is diagonalisable. -/
theorem IsDiagonalisable.scale (h : IsDiagonalisable V) (c : ℂˣ) :
    IsDiagonalisable ((WebsterWilliamson.scale (𝟭 _) c).obj V) := by
  obtain ⟨s, hs⟩ := h
  have h₁ : aeval ((c : ℂ) • operator V) (∏ α ∈ s.image ((c : ℂ) * ·), (X - C α)) = 0 := by
    have h₂ (α : ℂ) : (X - C (c * α)).comp (C (c : ℂ) * X) = C (c : ℂ) * (X - C α) := by
      simp [mul_sub]
    have h₃ : (c : ℂ) • operator V = aeval (operator V) (C (c : ℂ) * X) := by
      rw [aeval_mul, aeval_C, aeval_X, Algebra.smul_def]
    rw [h₃, ← aeval_comp, Finset.prod_image fun _ _ _ _ h ↦ mul_left_cancel₀ c.ne_zero h,
      Polynomial.prod_comp]
    simp_rw [h₂]
    rw [Finset.prod_mul_distrib, aeval_mul, hs, mul_zero]
  exact ⟨_, h₁⟩

end Operator

namespace WebsterWilliamson

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard sheafLinear

/-- If the operators on the weight pieces of the constant sheaf are diagonalisable, then so are
those of the constant sheaf, shifted and twisted. -/
theorem isDiagonalisable_twistedConstant {X : TopCat.{0}} {φ : X ⟶ X}
    {L : List (InvariantClosed φ × Bool)}
    (h : ∀ q p, IsDiagonalisable ((hypercohomology φ q).obj (((localComplex L).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))).X p))) (m q p : ℤ) :
    IsDiagonalisable ((hypercohomology φ q).obj
      ((chromatographicComplex L (twistedConstant φ m)).1.X p)) := by
  obtain ⟨c, -, ⟨e⟩⟩ := exists_twistedConstant_iso φ m
  obtain ⟨k⟩ := nonempty_localComplex_twist_iso c m L
  exact (((h (q + m) p).scale c).of_iso ((twistHypercohomologyIso c m q).symm.app _)).of_iso
    ((hypercohomology φ q).mapIso ((HomologicalComplex.eval _ _ p).mapIso
      ((k.app _).symm ≪≫ (localComplex L).mapIso e.symm)))

variable {X Y I : TopCat.{0}} {φ : X ⟶ X} {ψ : Y ⟶ Y} {h : X ⟶ I} {b : I ⟶ Y} {f : X ⟶ Y}

/-- The operators on the weight pieces are diagonalisable if those of the direct image are. -/
theorem isDiagonalisable_of_directPlus [T2Space I] (w : h ≫ b = f) (hf : φ ≫ f = f ≫ ψ)
    (hl : PreservesLocal ℂ h) (hh : IsIso (directImageAdjunction ℂ h).unit) (hb : IsClosedMap b)
    (hc : ∀ y, IsCompact (b ⁻¹' {y})) {L : List (InvariantClosed ψ × Bool)} {q p : ℤ}
    (hd : IsDiagonalisable ((hypercohomology ψ q).obj (((localComplex L).obj ((directPlus f hf).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ)))).X p))) :
    IsDiagonalisable ((hypercohomology φ q).obj
      (((localComplex (L.map fun Z ↦ (preimageClosed f hf Z.1, Z.2))).obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj (constant φ))).X p)) := by
  subst w
  obtain ⟨e⟩ := nonempty_localComplex_iso hf hl hh hb hc L essImage_constant
  exact hd.of_iso ((hypercohomology ψ q).mapIso ((HomologicalComplex.eval _ _ p).mapIso e) ≪≫
    (hypercohomologyDirectImageIso (h ≫ b) hf q).app _)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- **The Frobenius map of a diagram is diagonalisable** on the hypercohomology of the weight
pieces. -/
theorem isDiagonalisable_diagram (m q p : ℤ) :
    IsDiagonalisable ((hypercohomology (TopCat.ofHom DiagramSpace.frobenius) q).obj
      ((chromatographicComplex (List.ofFn fun a : Fin w.length ↦
        (⟨DiagramSpace.wall a, DiagramSpace.preimage_wall a⟩, (w.get a).2))
          (twistedConstant _ m)).1.X p)) := by
  refine isDiagonalisable_twistedConstant (fun q p ↦ ?_) m q p
  let L : List (InvariantClosed (TopCat.ofHom (OpenBraid.frobenius (w := w))) × Bool) :=
    List.ofFn fun a ↦ (⟨OpenBraid.wall a, OpenBraid.preimage_wall a⟩, (w.get a).2)
  have h₁ := isDiagonalisable_of_directPlus
    (TopCat.hom_ext (ContinuousMap.ext (ClosedBraid.base_isometries w))) (frobenius_comp_cut w)
    (isFibrewiseRetract_isometries w).preservesLocal (ClosedBraid.isIso_unit_isometries w ℂ)
    (b := TopCat.ofHom LineIsometries.base) LineIsometries.isClosedMap_base
    (LineIsometries.isFreeQuotient_base (X := TopCat.of (OpenBraid w)) _ _).isCompact_fibre
    (isDiagonalisable_closure (L := L) (List.map_ofFn ..) (frobenius_comp_cut w) q p)
  have hu := DiagramSpace.isIso_unit_toClosedBraid (w := w) ℂ
  obtain ⟨e⟩ := nonempty_directPlus_constant_iso _ (frobenius_comp_toClosedBraid w) hu
  have h₂ := isDiagonalisable_of_directPlus (Category.comp_id _) (frobenius_comp_toClosedBraid w)
    (isFibrewiseRetract_toClosedBraid w).preservesLocal hu IsClosedMap.id
    (fun _ ↦ isCompact_singleton) (h₁.of_iso ((hypercohomology _ q).mapIso
      ((HomologicalComplex.eval _ _ p).mapIso ((localComplex _).mapIso e.symm))))
  convert h₂
  rw [List.map_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun a ↦ Prod.ext (Subtype.ext (Closeds.ext (Set.ext fun y ↦
    mem_wall_iff))) rfl)

end WebsterWilliamson

end FurtherNotions
