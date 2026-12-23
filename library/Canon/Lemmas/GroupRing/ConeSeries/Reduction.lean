/-
Canonical push-forwards along integral classes by reduction to smaller objects.
-/
import Canon.Lemmas.GroupRing.ConeSeries.LocalSeries

/-!
# Push-forwards by reduction

Let objects of a given size carry persistent families of series, as in `LocalSeries`.  Suppose
that on an object of size zero two data of one integral class have the same push-forward along
it, and that for an integral class of data on a larger object the class factors through a
smaller object, to whose series the push-forward of a datum is related by a fixed operation.
Then on every object the push-forward along an integral class only depends on the class, so the
series itself only depends on the class.

For manifolds bounded by tori the reduction is the filling of a torus along the slope which the
class kills, and the objects of size zero are the closed manifolds.

## Main results

* `GroupRing.mapSeries_constr_eq_of_reduction`: the push-forward only depends on the class.
* `GroupRing.series_eq_of_reduction`: the series only depends on the class.
-/

open Filter Topology Module

namespace GroupRing

variable {P : Type*} {L : P → Type*} [∀ p, AddCommGroup (L p)] {ι : P → Type*}
  [∀ p, Fintype (ι p)] (b : ∀ p, Basis (ι p) ℤ (L p)) {D : P → Type*} {R : Type*}
  [AddCommMonoid R] {cl : ∀ p, D p → ι p → ℝ} {f : ∀ p, D p → L p → R}

/-- The fibres of an integral class in a series with finitely many terms below each level are
finite, if the real level is a positive multiple of the class. -/
theorem finite_fibre_constr {p : P} {d : D p}
    (hfin : ∀ K, {h | f p d h ≠ 0 ∧ (b p).constr ℤ (cl p d) h ≤ K}.Finite) {n : ι p → ℤ} {c : ℝ}
    (hd : cl p d = c • fun i => (n i : ℝ)) (v : ℤ) :
    (Function.support (f p d) ∩ (fun a => (b p).constr ℤ n a) ⁻¹' {v}).Finite := by
  refine (hfin (c * v)).subset fun a ha => ⟨ha.1, le_of_eq ?_⟩
  have hv : (b p).constr ℤ n a = v := ha.2
  rw [hd, ← hv]
  simp [Basis.constr_apply_fintype, Basis.equivFun_apply, Finset.mul_sum, mul_left_comm]

variable (size : P → ℕ)
  (hfin : ∀ p d K, {h | f p d h ≠ 0 ∧ (b p).constr ℤ (cl p d) h ≤ K}.Finite)
  (hpersist : ∀ p d K, ∀ᶠ x in 𝓝 (cl p d), ∃ d', cl p d' = x ∧ ∀ h, (b p).constr ℤ x h ≤ K →
    f p d' h = if (b p).constr ℤ (cl p d) h ≤ K + 1 then f p d h else 0)
  (hbase : ∀ p, size p = 0 → ∀ (n : ι p → ℤ) (c : ℝ) d d', 0 < c →
    cl p d = c • (fun i => (n i : ℝ)) → cl p d' = cl p d →
      mapSeries ((b p).constr ℤ n) (f p d) = mapSeries ((b p).constr ℤ n) (f p d'))
  (hred : ∀ p, size p ≠ 0 → ∀ (n : ι p → ℤ) (c : ℝ) d, 0 < c →
    cl p d = c • (fun i => (n i : ℝ)) →
      ∃ (q : P) (π : L p →+ L q) (m : ι q → ℤ) (G : (L q → R) → L q → R), size q < size p ∧
        (∀ a, (b q).constr ℤ m (π a) = (b p).constr ℤ n a) ∧
        ∀ d', cl p d' = cl p d → ∃ e, cl q e = c • (fun i => (m i : ℝ)) ∧
          mapSeries π (f p d') = G (f q e))

include hfin hpersist hbase hred in
/-- **The push-forward along an integral class only depends on the class.** -/
theorem mapSeries_constr_eq_of_reduction (p : P) (n : ι p → ℤ) (c : ℝ) (d d' : D p) (hc : 0 < c)
    (hd : cl p d = c • fun i => (n i : ℝ)) (hd' : cl p d' = cl p d) :
    mapSeries ((b p).constr ℤ n) (f p d) = mapSeries ((b p).constr ℤ n) (f p d') := by
  induction hk : size p using Nat.strong_induction_on generalizing p c with
  | _ k ih =>
  subst hk
  by_cases h0 : size p = 0
  · exact hbase p h0 n c d d' hc hd hd'
  obtain ⟨q, π, m, G, hq, hπ, hG⟩ := hred p h0 n c d hc hd
  obtain ⟨e, he, hfe⟩ := hG d rfl
  obtain ⟨e', he', hfe'⟩ := hG d' hd'
  have hee : f q e = f q e' := series_eq_of_class_eq (b q) (hfin q) (hpersist q)
    (fun n' c' x y hc' hx hy => ih _ hq q n' c' x y hc' hx hy rfl) (he.trans he'.symm)
  have hpush : ∀ x : D p, cl p x = cl p d →
      mapSeries ((b p).constr ℤ n) (f p x) =
        mapSeries ((b q).constr ℤ m) (mapSeries π (f p x)) := fun x hx => by
    have hcomp : (fun a => (b q).constr ℤ m (π a)) = (b p).constr ℤ n := funext hπ
    rw [mapSeries_comp (π := π) (ρ := (b q).constr ℤ m) fun v => by
      simpa only [hπ] using finite_fibre_constr b (hfin p x) (hx.trans hd) v, hcomp]
  rw [hpush d rfl, hpush d' hd', hfe, hfe', hee]

include hfin hpersist hbase hred in
/-- **The series only depends on the class.** -/
theorem series_eq_of_reduction {p : P} {d d' : D p} (h : cl p d = cl p d') : f p d = f p d' :=
  series_eq_of_class_eq (b p) (hfin p) (hpersist p)
    (fun n c x y hc hx hy =>
      mapSeries_constr_eq_of_reduction b size hfin hpersist hbase hred p n c x y hc hx hy) h

end GroupRing
