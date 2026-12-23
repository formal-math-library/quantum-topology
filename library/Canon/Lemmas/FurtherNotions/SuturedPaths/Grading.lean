/-
The relative grading of the sutured Floer groups of a diagram.
-/
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Sutured.Floer
import Mathlib.Algebra.DirectSum.Module

/-!
# The relative grading

When `n` divides the Maslov index of every class from a generator of one `Spin^c` structure to
itself, these generators have degrees modulo `n` whose differences are the indices of the classes.
A counted class lowers the degree by one, so the homology is the direct sum of the classes of
cycles of one degree (Juhász, *Holomorphic discs and sutured manifolds*, p.18).

## Main results

* `FurtherNotions.SuturedPaths.exists_degree`: the degrees of the generators.
* `FurtherNotions.SuturedPaths.isInternal_degreePart`: the parts of the homology.
* `FurtherNotions.SuturedPaths.isInternal_degreePart_spinc`: the relative grading of a summand.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer FloerAnalysis Sutured

noncomputable section

namespace FurtherNotions.SuturedPaths

/-- The classes of the cycles of degree `k`, for a degree `gr` of the basis elements. -/
def degreePart {ι R : Type*} (d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)) (gr : ι → R) (k : R) :
    Submodule ℤ (↥(LinearMap.ker d) ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) :=
  ((Finsupp.supported ℤ ℤ {x | gr x = k}).submoduleOf (LinearMap.ker d)).map (Submodule.mkQ _)

/-- **A differential that lowers a degree by one has graded homology**: it is the direct sum of
the classes of cycles of one degree. -/
theorem isInternal_degreePart {ι R : Type*} [Finite ι] [AddCommGroupWithOne R] [DecidableEq R]
    {gr : ι → R} {d : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)}
    (hd : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → gr x = gr y + 1) :
    DirectSum.IsInternal (degreePart d gr) := by
  classical
  have := Fintype.ofFinite ι
  -- the part of a chain of one degree
  let π : R → (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ) := fun k =>
    (Finsupp.filterAddHom fun x => gr x = k).toIntLinearMap
  have hπ : ∀ k v x, π k v x = if gr x = k then v x else 0 := fun k v x =>
    Finsupp.filter_apply _ _ _
  have hcomm : ∀ k v, d (π k v) = π (k - 1) (d v) := fun k v => by
    suffices h : d ∘ₗ π k = π (k - 1) ∘ₗ d from LinearMap.congr_fun h v
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    show d (π k (Finsupp.single x 1)) y = π (k - 1) (d (Finsupp.single x 1)) y
    rw [hπ]
    by_cases hx : gr x = k
    · rw [show π k (Finsupp.single x 1) = _ from Finsupp.filter_single_of_pos _ hx]
      split_ifs with hy
      · rfl
      · by_contra h0
        exact hy (eq_sub_of_add_eq ((hd x y h0).symm.trans hx))
    · rw [show π k (Finsupp.single x 1) = _ from Finsupp.filter_single_of_neg _ hx, map_zero]
      split_ifs with hy
      · by_contra h0
        exact hx ((hd x y (Ne.symm h0)).trans (by rw [hy, sub_add_cancel]))
      · rfl
  set S := (LinearMap.range d).submoduleOf (LinearMap.ker d)
  let p : R → ↥(LinearMap.ker d) →ₗ[ℤ] ↥(LinearMap.ker d) := fun k => (π k).restrict fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hcomm, hv, map_zero]
  let P : R → (↥(LinearMap.ker d) ⧸ S) →ₗ[ℤ] (↥(LinearMap.ker d) ⧸ S) := fun k =>
    S.mapQ S (p k) fun v ⟨b, hb⟩ => ⟨π (k + 1) b, by
      rw [hcomm, add_sub_cancel_right, hb]
      rfl⟩
  have hPP : ∀ j k h, P j (P k h) = if j = k then P k h else 0 := fun j k h => by
    obtain ⟨v, rfl⟩ := S.mkQ_surjective h
    show S.mkQ (p j (p k v)) = if j = k then S.mkQ (p k v) else 0
    have : p j (p k v) = if j = k then p k v else 0 := by
      refine Subtype.ext (Finsupp.ext fun x => ?_)
      show π j (π k v.1) x = _
      rw [hπ, hπ]
      split_ifs with h1 h2 h3 h3 h3
      · show _ = π k v.1 x
        rw [hπ, if_pos h2]
      · exact absurd (h1.symm.trans h2) h3
      · show _ = π k v.1 x
        rw [hπ, if_neg h2]
      · rfl
      · show _ = π k v.1 x
        rw [hπ, if_neg (fun h => h1 (h.trans h3.symm))]
      · rfl
    rw [this]
    split_ifs <;> simp
  have key : ∀ (x : ⨁ k, ↥(LinearMap.range (P k))) (j : R),
      P j (DirectSum.coeAddMonoidHom (fun k => LinearMap.range (P k)) x) = x j := fun x j => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k a =>
      obtain ⟨_, h, rfl⟩ := a
      rw [DirectSum.coeAddMonoidHom_of, hPP]
      split_ifs with hjk
      · subst hjk
        rw [DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hjk]
        rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
  have hP : degreePart d gr = fun k => LinearMap.range (P k) := by
    refine funext fun k => le_antisymm ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨S.mkQ c, congrArg S.mkQ (Subtype.ext (Finsupp.ext fun x => ?_))⟩
      refine (hπ k c.1 x).trans ?_
      split_ifs with h
      · rfl
      · exact (Finsupp.notMem_support_iff.1 fun h0 => h (hc h0)).symm
    · rintro _ ⟨h, rfl⟩
      obtain ⟨v, rfl⟩ := S.mkQ_surjective h
      exact ⟨p k v, fun x hx => by_contra fun h =>
        Finsupp.mem_support_iff.1 hx ((hπ k v.1 x).trans (if_neg h)), rfl⟩
  suffices h : DirectSum.IsInternal fun k => LinearMap.range (P k) by rwa [hP]
  refine ⟨fun x y hxy => ?_, fun h => ?_⟩
  · exact DFinsupp.ext fun j => Subtype.ext (by rw [← key, ← key, hxy])
  · obtain ⟨v, rfl⟩ := S.mkQ_surjective h
    refine ⟨∑ k ∈ Finset.univ.image gr, DirectSum.of (fun k => ↥(LinearMap.range (P k))) k
      ⟨P k (S.mkQ v), _, rfl⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    show ∑ k ∈ Finset.univ.image gr, S.mkQ (p k v) = S.mkQ v
    rw [← map_sum]
    refine congrArg _ (Subtype.ext (Finsupp.ext fun x => ?_))
    rw [AddSubmonoidClass.coe_finsetSum, Finsupp.finsetSum_apply]
    refine (Finset.sum_eq_single_of_mem (gr x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      fun k _ hk => ?_).trans ?_
    · exact (hπ k v.1 x).trans (if_neg hk.symm)
    · exact (hπ (gr x) v.1 x).trans (if_pos rfl)

/-- **Degrees of the generators.**  When `n` divides the Maslov indices of the classes from a point
of `G` to itself, the points have degrees modulo `n` whose differences on `G` are the indices. -/
theorem exists_degree {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    (G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))) (n : ℕ)
    (hn : ∀ x ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b))
      (x : SymmetricProductSpace S d) x) (μ : ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ → (n : ℤ) ∣ μ) :
    ∃ gr : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ZMod n, ∀ x ∈ G,
      ∀ (y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)))
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
        (μ : ℤ), HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) φ μ →
          gr x - gr y = μ := by
  let Cls := fun x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) =>
    WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y
  let Q : Setoid ↥(torus (range ∘ a) ∩ torus (range ∘ b)) :=
    { r := fun x y => Nonempty (Cls x y)
      iseqv := ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(exists_inverse_class ha hb hab x.2 y.2 φ).choose⟩,
        fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩ }
  have hex : ∀ x, ∃ (f : Cls x (Quotient.out (s := Q) (Quotient.mk Q x))) (m : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) f m := fun x => by
    obtain ⟨f⟩ := Q.symm (Quotient.mk_out (s := Q) x)
    exact ⟨f, (DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab f).exists⟩
  choose f m hm using hex
  refine ⟨fun x => m x, fun x hx y φ μ hμ => ?_⟩
  have hq : Quotient.mk Q x = Quotient.mk Q y := Quotient.sound ⟨φ⟩
  have key : ∀ {r r'} (_ : r = r') (g : Cls x r) (g' : Cls y r') (k k' : ℤ),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) g k →
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b) g' k' →
        (n : ℤ) ∣ μ + k' - k := by
    rintro r _ rfl g g' k k' hk hk'
    obtain ⟨ψ, -, -, -, hψ⟩ := exists_inverse_class ha hb hab x.2 r.2 g
    exact hn x hx _ _ ((isMaslovIndex_juxtapose ha hb hab x.2 r.2 x.2
      ((isMaslovIndex_juxtapose ha hb hab x.2 y.2 r.2 hμ hk' _).2 rfl) (hψ k hk) _).2
        (sub_eq_add_neg _ _))
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2
    (key (congrArg (Quotient.out (s := Q)) hq) (f x) (f y) _ _ (hm x) (hm y))
  push_cast at h
  linear_combination -h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- **The relative grading of a summand.**  When the index of every class of discs from a generator
with structure `s` is the difference of the degrees of its ends, the group of `s` is the direct sum
of the classes of cycles of one degree. -/
theorem isInternal_degreePart_spinc (or : T.Orientations) {s : γ.Spinc} {n : ℕ}
    {gr : D.Generator → ZMod n}
    (hgr : ∀ x, D.IsGeneratorSpinc x s → ∀ (y : D.Generator) (φ : WhitneyClass
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) (μ : ℤ),
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ →
          gr x - gr y = μ) (J : T.Path) :
    DirectSum.IsInternal (degreePart (or.signedDifferential J.1 D.IsCounted
      {x | D.IsGeneratorSpinc x s}) fun x => gr x) := by
  have := FarFloer.Sutured.finite_generator (D := D)
  have := Fintype.ofFinite ↥{x : D.Generator | D.IsGeneratorSpinc x s}
  refine isInternal_degreePart fun x y h => ?_
  rw [CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, one_smul,
    FarFloer.finsum_single_apply] at h
  obtain ⟨φ, hφ⟩ : ∃ φ, D.IsCounted x.1 y φ := by
    by_contra! h0
    exact h (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (h0 φ))
  rw [← sub_eq_iff_eq_add', hgr x x.2 y φ 1 ((hφ.1 1).2 rfl), Int.cast_one]

end FurtherNotions.SuturedPaths
