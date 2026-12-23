import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.GenericCoordinates
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage

/-!
# Smooth closed subschemes of smooth affine schemes

The ideals of an algebra `B` are the equations of closed subschemes of its spectrum. Let the
spectrum of `B` and a closed subscheme be smooth. Then the latter has smooth coordinates near each
of its points, and finitely many open subschemes with such coordinates cover it.

## Main definitions and results

* `RefinedNotions.idealEquations I`: the equations of the closed subscheme.
* `RefinedNotions.exists_smoothCoordinates_cover`: the smooth coordinates.
-/

open WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology

noncomputable section

namespace RefinedNotions

variable {k : Type} [Field k] {B : Type} [CommRing B] [Algebra k B]

/-- The equations of the closed subscheme that an ideal gives. -/
def idealEquations (I : Ideal B) : Equations (affineStack k B) where
  ideal {A} _ _ (f : B →ₐ[k] A) := I.map f
  map_ideal g (f : B →ₐ[k] _) := Ideal.map_mapₐ f g
  ideal_smul_le _ _ := le_rfl

instance (A : Type) [CommRing A] [Algebra k A] : Subsingleton ((affineStack k B).Group A) :=
  inferInstanceAs (Subsingleton PUnit)

/-- A point of an affine scheme with values in an algebra is a map of algebras. -/
theorem bijective_mapPoint_id (A : Type) [CommRing A] [Algebra k A] :
    Function.Bijective fun f : B →ₐ[k] A ↦ mapPoint (S := affineStack k B) f (AlgHom.id k B) :=
  Function.bijective_id

/-- **A smooth closed subscheme of a smooth affine scheme has smooth coordinates near each of its
points.** -/
theorem exists_smoothCoordinates_cover [Fintype k] [Algebra.Smooth k B] {I : Ideal B}
    [Algebra.FormallySmooth k (B ⧸ I)] (F : Type) [Field F] [Algebra k F]
    [Algebra.IsAlgebraic k F] : ∃ L : List (OpenPart (affineStack k B)),
      (∀ P : GeometricPoint (affineStack k B) F,
        P.point ∈ (idealEquations I).openPart.1 F ∨ ∃ V ∈ L, P.point ∈ V.1 F) ∧
      ∀ V ∈ L, ∃ (r : ℕ) (c : Fin r → SemiInvariant (affineStack k B)),
        (∀ (A : Type) [CommRing A] [Algebra k A] (x : (affineStack k B).Points A), x ∈ V.1 A →
          (idealEquations I).ideal x = Ideal.span (Set.range fun i ↦ (c i).value x)) ∧
        ∀ p : Chart (affineStack k B) F, p.point ∈ V.1 p.ring → ∀ i, IsSmoothCoordinate F
          (Ideal.Quotient.mk (p.locusIdeal (c '' Set.Iio i)) ((c i).value p.point)) := by
  classical
  choose s hs using exists_semiInvariant (k := k) (S := affineStack k B) (y := AlgHom.id k B)
    fun A _ _ ↦ bijective_mapPoint_id A
  replace hs (b : B) (A : Type) [CommRing A] [Algebra k A] (f : B →ₐ[k] A) :
    (s b).value (S := affineStack k B) f = f b := hs b A f
  let G : Set B := {g | ∃ (r : ℕ) (c : Fin r → B) (D : Fin r → Derivation k B B),
    (∀ i, c i ∈ I) ∧ (Matrix.of fun i j ↦ D j (c i)).det ∣ g ∧
      ∀ a ∈ I, g * a ∈ Ideal.span (Set.range c)}
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hG : I ⊔ Ideal.span G = ⊤ := by
    by_contra h
    obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal _ h
    have := hP.isPrime
    obtain ⟨r, c, D, g, hg, h⟩ := exists_derivation_det_dvd (k := k) (le_sup_left.trans hIP)
    exact hg (hIP (Ideal.mem_sup_right (Ideal.subset_span ⟨r, c, D, h⟩)))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hG)
  obtain ⟨T, hT, hb⟩ := Submodule.mem_span_finite_of_mem_span hb
  refine ⟨T.toList.map fun g ↦ (s g).openPart, fun P ↦ or_iff_not_imp_left.2 fun hP ↦ ?_,
    fun V hV ↦ ?_⟩
  · let f : B →ₐ[k] F := P.point
    have hI : I.map f = ⊥ := (Ideal.eq_bot_or_top _).resolve_right hP
    obtain ⟨g, hg, hgf⟩ : ∃ g ∈ T, f g ≠ 0 := by
      by_contra! h
      have hb' : b ∈ RingHom.ker f := Ideal.span_le.2 (fun g hg ↦ h g hg) hb
      have ha' : f a = 0 := (Submodule.mem_bot F).1 (hI ▸ Ideal.mem_map_of_mem f ha)
      exact one_ne_zero ((map_one f).symm.trans (by rw [← hab, map_add, ha', hb', add_zero]))
    refine ⟨_, List.mem_map_of_mem (Finset.mem_toList.2 hg), ?_⟩
    exact (congrArg IsUnit (hs g F f)).mpr (IsUnit.mk0 _ hgf)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hV
    obtain ⟨r, c, D, hc, hdet, hgI⟩ := hT (Finset.mem_toList.1 hg)
    refine ⟨r, fun i ↦ s (c i), fun A _ _ x hx ↦ ?_, fun p hp i ↦ ?_⟩
    · let f : B →ₐ[k] A := x
      have hf : IsUnit (f g) := hs g A f ▸ hx
      have h : (Set.range fun i ↦ (s (c i)).value x) = f '' Set.range c :=
        (congrArg Set.range (funext fun i ↦ hs (c i) A f)).trans (Set.range_comp f c)
      have h' : I.map f = (Ideal.span (Set.range c)).map f := by
        refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
          (Ideal.map_mono (Ideal.span_le.2 (Set.range_subset_iff.2 hc)))
        rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hf, ← map_mul]
        exact Ideal.mem_map_of_mem f (hgI a ha)
      rw [h, ← Ideal.map_span]
      exact h'
    · let f : B →ₐ[k] p.ring := p.point
      let : Algebra B p.ring := f.toAlgebra
      have : IsScalarTower k B p.ring := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
      have := formallySmooth_of_isSmooth (S := affineStack k B) (y := AlgHom.id k B)
        (fun A _ _ ↦ bijective_mapPoint_id A) (R := p.ring) p.isSmooth
      exact p.isSmoothCoordinate_of_isUnit_det (c := c) (fun i ↦ hs (c i) p.ring f) (D := D)
        (isUnit_of_dvd_unit (map_dvd f hdet) (hs g p.ring f ▸ hp)) i

end RefinedNotions
