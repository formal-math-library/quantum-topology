/-
Approximation of loops by points over a dense ring.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Cartan
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation

/-!
# Approximation of loops

Conjugation by a loop carries root elements with a parameter near zero to arcs.  So loops that are
products of root elements are approximated by points over a ring whose elements approximate Laurent
series, at finitely many discs at once.

## Main results

* `HopfAlgebra.CellDatum.exists_conj_approximation`: approximation of products of root elements.
* `HopfAlgebra.CellDatum.exists_approximation`: **approximation of loops** of a simply connected
  group.
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- Values of a polynomial at series without polar part have bounded poles. -/
theorem exists_eval_mem_degreeGE (p : Polynomial (LaurentSeries k)) :
    ∃ m : ℤ, ∀ r ∈ degreeGE (k := k) 0, p.eval r ∈ degreeGE (k := k) m := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨min m n, fun r hr => ?_⟩
    rw [Polynomial.eval_add]
    exact add_mem (degreeGE_anti (min_le_left _ _) (hm r hr))
      (degreeGE_anti (min_le_right _ _) (hn r hr))
  | monomial n c =>
    refine ⟨c.order, fun r hr => ?_⟩
    rw [Polynomial.eval_monomial]
    simpa using mul_mem_degreeGE (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
      (pow_mem_degreeGE hr n)

/-- A polynomial without polar part at zero has none near zero. -/
theorem exists_eval_mem_degreeGE_zero {p : Polynomial (LaurentSeries k)}
    (hp : p.eval 0 ∈ degreeGE (k := k) 0) :
    ∃ n : ℤ, ∀ r ∈ degreeGE (k := k) n, p.eval r ∈ degreeGE (k := k) 0 := by
  obtain ⟨m, hm⟩ := exists_eval_mem_degreeGE p.divX
  refine ⟨max 0 (-m), fun r hr => ?_⟩
  rw [← p.divX_mul_X_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.coeff_zero_eq_eval_zero]
  exact add_mem (degreeGE_anti (by omega)
    (mul_mem_degreeGE (hm r (degreeGE_anti (le_max_left _ _) hr)) hr)) hp

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- A loop conjugates root elements with a parameter near zero to arcs. -/
theorem exists_conj_x_mem_range [Algebra.FiniteType k H] (u : LoopGroup k H k) (i : ι) :
    ∃ n : ℤ, ∀ r ∈ degreeGE (k := k) n,
      u⁻¹ * D.x i r * u ∈ (ArcGroup.toLoopGroup k H k).range := by
  let c : LaurentSeries k →ₐ[k] Polynomial (LaurentSeries k) := IsScalarTower.toAlgHom _ _ _
  let p := pointsMap k H c u⁻¹ * D.x i Polynomial.X * pointsMap k H c u
  have hp : ∀ r : LaurentSeries k, u⁻¹ * D.x i r * u =
      pointsMap k H ((Polynomial.aeval r).restrictScalars k) p := fun r => by
    have hc (g : Points k H (LaurentSeries k)) :
        pointsMap k H ((Polynomial.aeval r).restrictScalars k) (pointsMap k H c g) = g := by
      rw [pointsMap_pointsMap, show ((Polynomial.aeval r).restrictScalars k).comp c = .id k _ from
        AlgHom.ext fun a => Polynomial.aeval_C r a]
      rfl
    simp only [p, map_mul, map_x, hc]
    simp
  have hp' : ∀ (r : LaurentSeries k) a, (u⁻¹ * D.x i r * u).toAlgHom a = (p.toAlgHom a).eval r :=
    fun r a => by rw [hp, Points.toAlgHom_pointsMap]; rfl
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  choose n hn using fun a => exists_eval_mem_degreeGE_zero (p := p.toAlgHom a) (by
    rw [← hp', x_zero, mul_one, inv_mul_cancel, Points.toAlgHom_one_apply]
    exact algebraMap_mem_degreeGE _)
  obtain ⟨m, hm⟩ := (s.image n).exists_le
  refine ⟨m, fun r hr => mem_range_of_forall_degreeGE fun a => ?_⟩
  have ha : a ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rw [hp']
    exact hn a r (degreeGE_anti (hm _ (Finset.mem_image_of_mem n ha)) hr)
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact algebraMap_mem_degreeGE c
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem_degreeGE ha hb

/-- **Approximation of products of root elements**: up to arcs, and up to conjugation by fixed
loops, products of root elements at finitely many discs come from one over a ring that is dense in
the Laurent series at these discs. -/
theorem exists_conj_approximation [Algebra.FiniteType k H] {A S : Type u} [CommRing A] [Algebra k A]
    [Finite S] (φ : S → (A →ₐ[k] LaurentSeries k))
    (hφ : ∀ (f : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ v, φ v a - f v ∈ LaurentSeries.degreeGE n)
    {h : S → LoopGroup k H k} (hh : ∀ v, h v ∈ D.elementary (LaurentSeries k))
    (u : S → LoopGroup k H k) : ∃ γ ∈ D.elementary A, ∀ v,
      (u v)⁻¹ * (h v)⁻¹ * pointsMap k H (φ v) γ * u v ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  let L : Subgroup (S → LoopGroup k H k) :=
    { carrier := {h | ∀ u : S → LoopGroup k H k, ∃ γ ∈ D.elementary A, ∀ v,
        (u v)⁻¹ * (h v)⁻¹ * pointsMap k H (φ v) γ * u v ∈ (ArcGroup.toLoopGroup k H k).range}
      one_mem' := fun u => ⟨1, one_mem _, fun v => by simp⟩
      mul_mem' := fun {h h'} hh hh' u => by
        obtain ⟨γ, hγ, h1⟩ := hh (h' * u)
        obtain ⟨γ', hγ', h2⟩ := hh' u
        refine ⟨γ * γ', mul_mem hγ hγ', fun v => ?_⟩
        convert mul_mem (h1 v) (h2 v) using 1
        simp [mul_assoc]
      inv_mem' := fun {h} hh u => by
        obtain ⟨γ, hγ, h1⟩ := hh (h⁻¹ * u)
        refine ⟨γ⁻¹, inv_mem hγ, fun v => ?_⟩
        convert inv_mem (h1 v) using 1
        simp [mul_assoc] }
  have hx : ∀ (i : ι) (f : S → LaurentSeries k), (fun v => D.x i (f v)) ∈ L := fun i f u => by
    choose n hn using fun v => D.exists_conj_x_mem_range (u v) i
    obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
    obtain ⟨a, ha⟩ := hφ f m
    refine ⟨D.x i a, D.x_mem_elementary i a, fun v => ?_⟩
    convert hn v _ (degreeGE_anti (hm ⟨v, rfl⟩) (ha v)) using 1
    rw [D.map_x, sub_eq_neg_add, x_add, ← x_inv]
    simp only [mul_assoc]
  have hs : ∀ v i r, (Pi.mulSingle v (D.x i r) : S → LoopGroup k H k) ∈ L := fun v i r => by
    convert hx i (Pi.single v r) using 1
    refine funext fun w => ?_
    obtain rfl | hw := eq_or_ne w v
    · rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hw, Pi.single_eq_of_ne hw]
      exact (D.x_zero i).symm
  refine Subgroup.pi_mem_of_mulSingle_mem (H := L) h (fun v => ?_) u
  have : D.elementary (LaurentSeries k) ≤ L.comap (MonoidHom.mulSingle _ v) :=
    (Subgroup.closure_le _).2 (by rintro _ ⟨i, r, rfl⟩; exact hs v i r)
  exact this (hh v)

/-- **Approximation of loops**: up to arcs, loops at finitely many discs come from a product of root
elements over a ring that is dense in the Laurent series at these discs. -/
theorem exists_approximation [Infinite k] [Algebra.FiniteType k H] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {A S : Type u} [CommRing A] [Algebra k A] [Finite S] (φ : S → (A →ₐ[k] LaurentSeries k))
    (hφ : ∀ (f : S → LaurentSeries k) (n : ℤ), ∃ a, ∀ v, φ v a - f v ∈ LaurentSeries.degreeGE n)
    (g : S → LoopGroup k H k) :
    ∃ γ ∈ D.elementary A, ∀ v,
      g v * pointsMap k H (φ v) γ ∈ (ArcGroup.toLoopGroup k H k).range := by
  obtain ⟨γ, hγ, h⟩ := D.exists_conj_approximation φ hφ (h := g⁻¹)
    (fun v => D.elementary_eq_top hD (LaurentSeries k) ▸ Subgroup.mem_top _) 1
  exact ⟨γ, hγ, fun v => by simpa using h v⟩

end HopfAlgebra.CellDatum

end
