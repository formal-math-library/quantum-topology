/-
One null homotopy for the associativity of the counts of triangles in all multiplicities.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.BoundedLevels
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.SURG.Plus.WeightedRectangles
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The associator of the counts of triangles

Each bound on the rectangles needs its own family over rectangles, and each multiplicity at the
basepoint is governed by the large bounds.  Modulo two the counts of bounded rectangles have a limit
along an ultrafilter.  It satisfies the equation of associativity in every multiplicity, between all
corners with an antichain of rectangle domains, and it is zero where no non-negative class has index
minus one (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.16).

## Main definitions

* `Associativity.IsAssociator`: the equation in all multiplicities.

## Main results

* `Associativity.exists_isAssociator`: regular families have an associator.
-/

open Filter Set HeegaardFloer FloerAnalysis
open FloerAnalysis.FlavourLevels (convolve)
open scoped ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Associativity

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}

/-- The coefficients `H` are supported on non-negative classes of rectangles of index minus one and
satisfy, with the counts of discs and triangles, the equation of associativity in all multiplicities
between corners with an antichain of rectangle domains. -/
structure IsAssociator (m : Fin D.k) (J : Fin N → Fin N → D.PathOn) (K₁ K₂ K₃ K₄ : D.FamilyOn)
    (H : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ → ZMod 2) :
    Prop where
  /-- A coefficient that is not zero has a class. -/
  exists_class : ∀ x y z v n, H x y z v n ≠ 0 → ∃ R : D.RectClass x y z v,
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R (-1) ∧
      HasRectangleWinding (D.w m) R n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, HasRectangleWinding q R k → 0 ≤ k
  /-- The equation of associativity. -/
  assoc : ∀ x y z v, HasRectangleAntichain x y z v → ∀ n,
    convolve (fun x (p : D.Generator i l) => triangles m K₁ x y p)
        (fun p v => triangles m K₂ p z v) x v n +
      convolve (fun y (q : D.Generator j o) => triangles m K₃ y z q)
        (fun q v => triangles m K₄ x q v) y v n +
      convolve (discs m (J i j)) (fun x' v => H x' y z v) x v n +
      convolve (discs m (J j l)) (fun y' v => H x y' z v) y v n +
      convolve (discs m (J l o)) (fun z' v => H x y z' v) z v n +
      convolve (fun x v' => H x y z v') (discs m (J i o)) x v n = 0

/-- **Regular families have an associator**, on every diagram with one basepoint. -/
theorem exists_isAssociator (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k) {J : Fin N → Fin N → D.PathOn}
    (hpath : ∀ a b (h : a < b), Δ.IsRegularPath p a b h.ne (J a b))
    (hij : i < j) (hjl : j < l) (hlo : l < o) {K₁ K₂ K₃ K₄ : D.FamilyOn}
    (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
    (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄) :
    ∃ H : D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ → ZMod 2,
      IsAssociator m J K₁ K₂ K₃ K₄ H := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := (D.pair i j hij.ne).finite_generator
  have := (D.pair j l hjl.ne).finite_generator
  have := (D.pair l o hlo.ne).finite_generator
  have := (D.pair i o ((hij.trans hjl).trans hlo).ne).finite_generator
  choose Jr hJr using exists_hasBoundedRectangles Δ hp hp' m hpath hij hjl hlo hK₁ hK₂ hK₃ hK₄
  let h : ℕ → D.Generator i j → D.Generator j l → D.Generator l o → D.Generator i o → ℤ → ZMod 2 :=
    fun β => boundedRectangles Δ β m (Jr β)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : ∀ x y z v n, ∃ a, ∀ᶠ β in U, h β x y z v n = a := fun x y z v n => by
    obtain ⟨a, ha⟩ := Ultrafilter.eq_pure_of_finite (U.map fun β => h β x y z v n)
    exact ⟨a, show {a} ∈ U.map fun β => h β x y z v n by rw [ha]; exact rfl⟩
  choose H hH using hlim
  refine ⟨H, fun x y z v n hne => ?_, fun x y z v hanti n => ?_⟩
  · obtain ⟨β, hβ⟩ := (hH x y z v n).exists
    rw [← hβ] at hne
    obtain ⟨t⟩ := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => hne (by
      show ((Nat.card _ : ℕ) : ZMod 2) = 0
      rw [h0, Nat.cast_zero]))).1
    exact ⟨t.1.1.1.1, t.1.1.1.2, t.2, (hJr β).nonneg x y z v t.1.1⟩
  · obtain ⟨M, hM⟩ := exists_forall_convolve_assoc Δ hp hp' hk m hpath hij hjl hlo hK₁ hK₂ hK₃ hK₄
      hanti n
    have hge : ∀ᶠ β : ℕ in U, M ≤ β := Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
      (eventually_ge_atTop M)
    have hall : ∀ᶠ β : ℕ in U, ∀ x y z v, ∀ k ∈ Finset.Icc 0 n, h β x y z v k = H x y z v k :=
      eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun z =>
        eventually_all.2 fun v => (Finset.Icc 0 n).eventually_all.2 fun k _ => hH x y z v k
    obtain ⟨β, hβ, he⟩ := (hge.and hall).exists
    refine Eq.trans ?_ (hM β hβ (Jr β) (hJr β))
    have hc : ∀ {k}, k ∈ Finset.Icc 0 n → n - k ∈ Finset.Icc 0 n := fun hk => by
      rw [Finset.mem_Icc] at hk ⊢
      omega
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ ?_) ?_) ?_) ?_ <;>
      refine finsum_congr fun p => Finset.sum_congr rfl fun k hk => ?_
    · exact congrArg _ (he p y z v _ (hc hk)).symm
    · exact congrArg _ (he x p z v _ (hc hk)).symm
    · exact congrArg _ (he x y p v _ (hc hk)).symm
    · exact congrArg (· * _) (he x y z p _ hk).symm

end FurtherTheory.FloerNaturality.Associativity
