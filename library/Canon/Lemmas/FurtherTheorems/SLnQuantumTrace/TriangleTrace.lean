/-
The quantum trace of ideal triangles exists and is unique.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Triangle
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Factor
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.DisjointCorners
import Canon.Lemmas.QuantumTrace.SLn.TriangleFamily
import Canon.QuantumTrace.SLn.Trace.Triangle.Frame

/-!
# Existence and uniqueness of the quantum trace of ideal triangles

On a surface that is cut into ideal triangles none of whose sides are glued, there is exactly one
algebra homomorphism from the reduced `SLₙ` skein algebra to the balanced Fock–Goncharov algebra
that sends the quantum torus frame of each triangle to the monomials of the matrix `K`.

## Main results

* `FurtherTheorems.SLnQuantumTrace.hasArcValues_of_frame`: the values on the arcs around the corners.
* `FurtherTheorems.SLnQuantumTrace.existsUnique_triangleTrace`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open Function Surface Skein FurtherNotions.TriangleTrace

namespace FurtherTheorems.SLnQuantumTrace

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) D} {n : ℕ} {F E : Type*}
  {R : Type*} [CommRing R] {τ : IdealTriangulation D F E}

/-- The class of a bad arc vanishes in the reduced skein algebra. -/
theorem ofStated_mk_eq_zero {v : Rˣ} {W : FramedWeb (𝓡∂ 2) D n} (hW : IsBadArc o W) :
    ReducedSLnSkein.ofStated n o R v (StatedSLnSkein.mk o R v W) = 0 :=
  (RingCon.eq _).2 ((TwoSidedIdeal.mem_iff _ _).1 (TwoSidedIdeal.subset_span ⟨W, hW, rfl⟩))

/-- The arcs around a corner whose states increase vanish in the reduced skein algebra. -/
theorem ofStated_arcs_eq_zero (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (v : Rˣ) (a : Fin 3)
    {s t : Fin n} (h : s < t) :
    ReducedSLnSkein.ofStated n o R v (forwardArc hτ hinj f v a s t) = 0 ∧
      ReducedSLnSkein.ofStated n o R v (reverseArc hτ hinj f v a s t) = 0 := by
  obtain ⟨W, W', hW, hs, hW', hs'⟩ := exists_isCornerArc_of_injective hτ hinj f a s t
  rw [← mk_eq_forwardArc hτ hinj hs, ← mk_eq_reverseArc hτ hinj hs']
  exact ⟨ofStated_mk_eq_zero ⟨s, t, h, hW⟩, ofStated_mk_eq_zero ⟨s, t, h, hW'⟩⟩

variable [Fintype F]

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] [Fintype F] in
/-- The function given by one face on the small vertices of all faces. -/
theorem triangleExponent_smallVertex (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {f g : F} (k : SmallVertex n → ℤ) (b : SmallVertex n) [Decidable (f = g)] :
    triangleExponent τ f k (τ.smallVertex g b) = if f = g then k b else 0 := by
  classical
  simp only [triangleExponent, τ.smallVertex_eq_iff_of_injective hinj]
  split_ifs with h
  · simp [h]
  · simp [h]

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] [Fintype F] in
/-- A balanced function of the small vertices of one face is balanced. -/
theorem triangleExponent_mem_balancedExponents
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) {k : SmallVertex n → ℤ}
    (hk : k ∈ triangleBalancedExponents n) : triangleExponent τ f k ∈ balancedExponents τ n := by
  classical
  intro g
  simp only [triangleExponent_smallVertex hinj]
  split_ifs
  exacts [hk, zero_mem _]

omit [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] in
/-- The entries of the quantum transport matrices are balanced. -/
theorem cornerValues_mem_balanced (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) (w : Rˣ)
    (f : F) (a : Fin 3) (s t : Fin n) : slnCornerValue w τ f a s t ∈ balanced w τ n ∧
      slnReverseCornerValue w τ f a s t ∈ balanced w τ n := by
  have hcoord : (fun b : SmallVertex n => ((b.1 a : ℕ) : ℤ)) ∈ triangleBalancedExponents n :=
    AddSubgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hmul : ∀ k : SmallVertex n → ℤ, (∀ b, (n : ℤ) ∣ k b) → k ∈ triangleBalancedExponents n :=
    fun k hk => AddSubgroup.subset_closure (.inr hk)
  constructor
  · unfold slnCornerValue
    split_ifs
    · refine sum_mem fun p _ => QuantumTorus.e_mem_latticeSubalgebra
        (triangleExponent_mem_balancedExponents hinj f (sub_mem (hmul _ fun b => ?_) hcoord))
      split_ifs <;> simp
    · exact zero_mem _
  · unfold slnReverseCornerValue
    split_ifs
    · refine sum_mem fun p _ => QuantumTorus.e_mem_latticeSubalgebra
        (triangleExponent_mem_balancedExponents hinj f ?_)
      simp only [sub_sub_eq_add_sub, add_sub_right_comm _ _ (n : ℤ)]
      refine add_mem (hmul _ fun b => ?_) hcoord
      split_ifs <;> simp
    · exact zero_mem _

/-- **The values on the arcs.**  A homomorphism with the values of the quantum trace on the quantum
torus frame sends the arcs around the corners to the entries of the quantum transport matrices. -/
theorem hasArcValues_of_frame (hn : 2 ≤ n) {w : Rˣ} (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    {ψ : ReducedSLnSkein n o R (w ^ n) →ₐ[R] balanced w τ n}
    (hψ : ∀ (f : F) (a : Fin 3) (v : SmallVertex n),
        (ψ (frame hτ hinj f w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) (sum_coordinates a v)) :
          FockGoncharovTorus R w τ n) = QuantumTorus.e w (τ.nForm n)
            (triangleExponent τ f (matrixK fun m => v.1 m))) (f : F) :
    IsSLnTriangleMap.HasArcValues w τ f
      ((balanced w τ n).val.comp (ψ.comp (ReducedSLnSkein.ofStated n o R (w ^ n)))) := by
  have hbad : TwoSidedIdeal.span {x : StatedSLnSkein n o R (w ^ n) |
      ∃ (a : Fin 3) (s t : Fin n), s < t ∧ (x = forwardArc hτ hinj f _ a s t ∨
        x = reverseArc hτ hinj f _ a s t)} ≤
      TwoSidedIdeal.ker (ReducedSLnSkein.ofStated n o R (w ^ n)) := by
    refine TwoSidedIdeal.span_le.2 fun y hy => (TwoSidedIdeal.mem_ker _).2 ?_
    obtain ⟨a, s, t, hst, rfl | rfl⟩ := hy
    · exact (ofStated_arcs_eq_zero hτ hinj f _ a hst).1
    · exact (ofStated_arcs_eq_zero hτ hinj f _ a hst).2
  have key := apply_arcs_of_frame (hτ := hτ) (hinj := hinj) (f := f)
    (φ := (balanced w τ n).val.comp (ψ.comp (ReducedSLnSkein.ofStated n o R (w ^ n))))
    (ψ := (balanced w τ n).val.comp (ψ.comp (RingCon.liftₐ _
      (ReducedSLnSkein.ofStated n o R (w ^ n)) fun x y hxy => sub_eq_zero.1
        ((map_sub _ x y).symm.trans ((TwoSidedIdeal.mem_ker _).1
          (hbad ((TwoSidedIdeal.rel_iff _ x y).1 hxy)))))))
    hn rfl fun a v hv hlt => hψ f a
      ⟨fun m => ⟨v m, hlt m⟩, by fin_cases a <;> simp at hv ⊢ <;> omega⟩
  exact ⟨hinj, fun a s t W => ⟨
    fun hW => by rw [mk_eq_forwardArc hτ hinj hW, (key a s t).1],
    fun hW => by rw [mk_eq_reverseArc hτ hinj hW, (key a s t).2]⟩⟩

/-- **The quantum trace of ideal triangles exists and is unique.** -/
theorem existsUnique_triangleTrace (hn : 2 ≤ n) (w : Rˣ) (hτ : τ.IsSmooth (𝓡∂ 2) o)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    ∃! ψ : ReducedSLnSkein n o R (w ^ n) →ₐ[R] balanced w τ n,
      ∀ (f : F) (a : Fin 3) (v : SmallVertex n),
        (ψ (frame hτ hinj f w a (v.1 a) (v.1 (a + 2)) (v.1 (a + 1)) (sum_coordinates a v)) :
          FockGoncharovTorus R w τ n) = QuantumTorus.e w (τ.nForm n)
            (triangleExponent τ f (matrixK fun m => v.1 m)) := by
  obtain ⟨T, hT⟩ := SLnTriangle.exists_forall_isSLnTriangleMap (R := R) hn w D o F E τ hτ
  have hval := fun f => (FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 (hT hinj f)).2
  -- the bad arcs go to zero
  obtain ⟨φ, hφ⟩ := SLnInjective.exists_reduced_lift T fun W ⟨s, t, hst, hW⟩ => by
    obtain ⟨f, a, h | h⟩ := exists_isSimpleArc_of_isCornerArc hτ hinj hW
    exacts [(((hval f).2 a s t W).1 h).trans (if_neg hst.not_ge),
      (((hval f).2 a s t W).2 h).trans (if_neg hst.not_ge)]
  -- the values are balanced
  have hbal : ∀ x, φ x ∈ balanced w τ n := fun y => by
    obtain ⟨x, rfl⟩ := RingCon.mkₐ_surjective (α := R) _ y
    have hle : Algebra.adjoin R (FurtherTheory.CornerGeneration.cornerArcs n o (w ^ n) τ) ≤
        (balanced w τ n).comap T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, k, l, s, t, W, hkl, hW, rfl⟩
      obtain rfl | rfl :=
        (by decide : ∀ k l : Fin 3, k ≠ l → l = k + 2 ∨ k = l + 2) k l hkl
      · exact (Subalgebra.mem_comap _ _ _).2
          (((hval f).2 k s t W).1 hW ▸ (cornerValues_mem_balanced hinj w f k s t).1)
      · exact (Subalgebra.mem_comap _ _ _).2
          (((hval f).2 l t s W).2 hW ▸ (cornerValues_mem_balanced hinj w f l t s).2)
    rw [FurtherTheory.CornerGeneration.adjoin_cornerArcs_eq_top hn w hτ hinj] at hle
    exact (hφ x).symm ▸ hle trivial
  refine ⟨φ.codRestrict _ hbal, fun f a v => (hφ _).trans ?_, fun ψ hψ => ?_⟩
  · obtain ⟨_, ψ, rfl, hψ⟩ := (isTriangleTrace_iff (hτ := hτ)).2 (hval f)
    exact hψ a (fun m => v.1 m) (sum_coordinates a v)
  · have h := FurtherTheory.CornerGeneration.eq_of_isSLnTriangleMap hn hτ hinj
      (fun f => FurtherNotions.SLnTriangleMap.iff_hasArcValues.2
        ⟨hτ, hasArcValues_of_frame hn hτ hinj hψ f⟩) (hT hinj)
    refine AlgHom.ext fun y => Subtype.ext ?_
    obtain ⟨x, rfl⟩ := RingCon.mkₐ_surjective (α := R) _ y
    exact (DFunLike.congr_fun h x).trans (hφ x).symm

end FurtherTheorems.SLnQuantumTrace
