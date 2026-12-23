/-
Admissible colourings in a cohomology class.
-/
import Canon.Lemmas.SpineCalculus.PathCocycle
import Canon.RelativeModular.SmallSet
import Canon.RelativeModular.Spherical.StateSum
import Mathlib.Logic.Relation

/-!
# Admissible colourings in a class

A colouring changed by the coboundary of a potential is admissible when finitely many edges, each
with two different ends, avoid translates of the small set. Potentials with this property exist,
one value at a time (as Geer, Patureau-Mirand and Turaev choose them, here for finitely many
triangulations at once), and two of them are joined by changes at single points that stay
admissible (their induction on the points where two potentials differ).

## Main results

* `SpineCalculus.exists_toClass_eq_forall_isAdmissible`: one cocycle of a given class colours
  finitely many H-triangulations admissibly.
* `SpineCalculus.exists_isAdmissible_represents`: every class is represented by an admissible
  colouring.
* `SpineCalculus.reflTransGen_isAdmissible`: two admissible colourings of one class are joined by
  admissible changes at single points.
-/

open QuantumHyperbolic (corner edgePath)
open TuraevViro RelativeModular
open scoped Pointwise

namespace SpineCalculus

section Potential

variable {G : Type*} [AddCommGroup G] {X : Set G} (hX : IsSmallSymmetric X)

include hX

/-- Finitely many translates of a small set leave a degree free. -/
theorem exists_forall_sub_notMem {S : Set G} (hS : S.Finite) : ∃ x : G, ∀ s ∈ S, x - s ∉ X := by
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hX.2 hS.toFinset)
  exact ⟨x, fun s hs h => hx (Set.mem_biUnion (hS.mem_toFinset.2 hs) ⟨x - s, h, by simp⟩)⟩

variable {V E : Type*} [Finite E] (src tgt : E → V) (g : E → G) (hne : ∀ e, src e ≠ tgt e)

include hne

open Classical in
/-- At one point finitely many potentials can be given a common new value such that every edge
there avoids the small set. -/
theorem exists_update_forall_notMem {κ : Type*} [Finite κ] (c : κ → V → G) (v : V) :
    ∃ x : G, ∀ i e, src e = v ∨ tgt e = v →
      g e + (Function.update (c i) v x (tgt e) - Function.update (c i) v x (src e)) ∉ X := by
  obtain ⟨x, hx⟩ := exists_forall_sub_notMem hX
    ((Set.finite_range fun p : κ × E => c p.1 (src p.2) - g p.2).union
      (Set.finite_range fun p : κ × E => g p.2 + c p.1 (tgt p.2)))
  refine ⟨x, fun i e he => ?_⟩
  rcases he with rfl | rfl
  · rw [Function.update_of_ne (hne e).symm, Function.update_self]
    intro h
    have h' := hx _ (Or.inr ⟨(i, e), rfl⟩)
    refine h' ?_
    rw [← hX.1, Set.mem_neg, neg_sub]
    simpa [add_sub_assoc] using h
  · rw [Function.update_of_ne (hne e), Function.update_self]
    intro h
    refine hx _ (Or.inl ⟨(i, e), rfl⟩) ?_
    rwa [sub_sub_eq_add_sub, add_sub_right_comm, add_comm]

/-- Some potential makes all of finitely many edges avoid the small set. -/
theorem exists_potential_forall_notMem :
    ∃ c : V → G, ∀ e, g e + (c (tgt e) - c (src e)) ∉ X := by
  classical
  suffices h : ∀ S : Finset V, ∃ c : V → G, ∀ e, src e ∈ S → tgt e ∈ S →
      g e + (c (tgt e) - c (src e)) ∉ X by
    obtain ⟨c, hc⟩ := h ((Set.finite_range src).union (Set.finite_range tgt)).toFinset
    exact ⟨c, fun e => hc e (by simp) (by simp)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun e he => absurd he (Finset.notMem_empty _)⟩
  | insert v S _ ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨x, hx⟩ := exists_update_forall_notMem hX src tgt g hne (fun _ : Unit => c) v
    refine ⟨Function.update c v x, fun e hs ht => ?_⟩
    by_cases he : src e = v ∨ tgt e = v
    · exact hx () e he
    · rw [not_or] at he
      rw [Function.update_of_ne he.1, Function.update_of_ne he.2]
      exact hc e ((Finset.mem_insert.1 hs).resolve_left he.1)
        ((Finset.mem_insert.1 ht).resolve_left he.2)

open Classical in
/-- Two potentials that avoid the small set and agree outside a finite set are joined by changes
at single points which avoid it. -/
theorem reflTransGen_update_of_forall_notMem (S : Finset V) {c c' : V → G}
    (hc : ∀ e, g e + (c (tgt e) - c (src e)) ∉ X)
    (hc' : ∀ e, g e + (c' (tgt e) - c' (src e)) ∉ X) (hS : ∀ v ∉ S, c v = c' v) :
    Relation.ReflTransGen (fun a b : V → G => (∀ e, g e + (a (tgt e) - a (src e)) ∉ X) ∧
      (∀ e, g e + (b (tgt e) - b (src e)) ∉ X) ∧ ∃ v x, b = Function.update a v x) c c' := by
  induction S using Finset.induction_on generalizing c c' with
  | empty =>
    obtain rfl : c = c' := funext fun v => hS v (Finset.notMem_empty v)
    exact .refl
  | insert v S _ ih =>
    obtain ⟨x, hx⟩ := exists_update_forall_notMem hX src tgt g hne
      (fun i : Bool => if i then c else c') v
    have hu : ∀ i : Bool, ∀ e, g e + (Function.update (if i then c else c') v x (tgt e) -
        Function.update (if i then c else c') v x (src e)) ∉ X := fun i e => by
      by_cases he : src e = v ∨ tgt e = v
      · exact hx i e he
      · rw [not_or] at he
        rw [Function.update_of_ne he.1, Function.update_of_ne he.2]
        cases i
        exacts [hc' e, hc e]
    have h := ih (hu true) (hu false) fun w hw => by
      by_cases hwv : w = v
      · simp [hwv]
      · simpa [hwv] using hS w (by simp [hw, hwv])
    refine (Relation.ReflTransGen.head ⟨hc, hu true, v, x, rfl⟩ h).tail
      ⟨hu false, hc', v, c' v, ?_⟩
    simp

end Potential

section Colouring

variable {M : Type*} [TopologicalSpace M] {G : Type*} [AddCommGroup G] {X : Set G}
  (hX : IsSmallSymmetric X)

include hX

/-- A cocycle can be changed by a coboundary so that it colours finitely many H-triangulations
admissibly. -/
theorem exists_gauge_forall_isAdmissible {ι : Type*} [Finite ι] {L : ι → Set M}
    (H : ∀ i, HTriangulation M (L i)) (ψ : PathCocycle M G) :
    ∃ c : M → G, ∀ i, (cocycleColouring (H i) (ψ.gauge c)).IsAdmissible X := by
  obtain ⟨c, hc⟩ := exists_potential_forall_notMem hX
    (E := Σ i, (H i).tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2})
    (fun e => corner (H e.1).tri (H e.1).quasiRegular.1 e.2.1 e.2.2.1.1)
    (fun e => corner (H e.1).tri (H e.1).quasiRegular.1 e.2.1 e.2.2.1.2)
    (fun e => (cocycleColouring (H e.1) ψ).value e.2.1 e.2.2.1.1 e.2.2.1.2)
    fun e => (cornerPoint_injective (H e.1).quasiRegular _).ne e.2.2.2
  exact ⟨c, fun i t a b hab => hc ⟨i, t, ⟨(a, b), hab⟩⟩⟩

/-- Every class has a cocycle that colours finitely many H-triangulations admissibly. -/
theorem exists_toClass_eq_forall_isAdmissible {ι : Type*} [Finite ι] {L : ι → Set M}
    (H : ∀ i, HTriangulation M (L i)) (φ : FirstCohomologyClass M G) :
    ∃ ψ : PathCocycle M G, ψ.toClass = φ ∧ ∀ i, (cocycleColouring (H i) ψ).IsAdmissible X := by
  obtain ⟨ψ, rfl⟩ := PathCocycle.exists_toClass_eq φ
  obtain ⟨c, hc⟩ := exists_gauge_forall_isAdmissible hX H ψ
  exact ⟨ψ.gauge c, ψ.toClass_gauge c, hc⟩

/-- **Every class is represented by an admissible colouring**, on every H-triangulation. -/
theorem exists_isAdmissible_represents {L : Set M} (H : HTriangulation M L)
    (φ : FirstCohomologyClass M G) :
    ∃ Φ : H.Colouring G, Φ.IsAdmissible X ∧ Φ.Represents φ :=
  have ⟨_, hψ, h⟩ := exists_toClass_eq_forall_isAdmissible hX (fun _ : Unit => H) φ
  ⟨_, h (), cocycleColouring_represents H hψ⟩

open Classical in
/-- Two admissible colourings of one class are joined by admissible colourings that change by the
coboundary of a single point at each step. -/
theorem reflTransGen_isAdmissible {L : Set M} {H : HTriangulation M L}
    {φ : FirstCohomologyClass M G} {Φ Φ' : H.Colouring G} (hΦ : Φ.IsAdmissible X)
    (hΦ' : Φ'.IsAdmissible X) (h : Φ.Represents φ) (h' : Φ'.Represents φ) :
    Relation.ReflTransGen (fun Φ₁ Φ₂ : H.Colouring G => Φ₁.IsAdmissible X ∧
      Φ₂.IsAdmissible X ∧ ∃ (v : M) (x : G), ∀ t a b, Φ₂.value t a b = Φ₁.value t a b +
        ((Pi.single v x : M → G) (corner H.tri H.quasiRegular.1 t b) -
          (Pi.single v x : M → G) (corner H.tri H.quasiRegular.1 t a))) Φ Φ' := by
  obtain ⟨ψ, rfl, rfl⟩ := exists_cocycleColouring_eq h
  obtain ⟨c, rfl⟩ := exists_gauge_cocycleColouring_eq h'
  -- only the values of the potential at the vertices matter
  let S : Finset M := Finset.univ.image
    fun p : H.tri.Tet × Fin 4 => corner H.tri H.quasiRegular.1 p.1 p.2
  let c₀ : M → G := fun w => if w ∈ S then c w else 0
  have hc₀ : cocycleColouring H (ψ.gauge c₀) = cocycleColouring H (ψ.gauge c) :=
    colouring_ext fun t a b => by
      simp only [cocycleColouring_gauge_value, c₀, S,
        if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ (t, a))),
        if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ (t, b)))]
  have hz : cocycleColouring H (ψ.gauge 0) = cocycleColouring H ψ :=
    colouring_ext fun t a b => by simp [cocycleColouring_gauge_value]
  rw [← hc₀] at hΦ' ⊢
  rw [← hz] at hΦ ⊢
  have key := reflTransGen_update_of_forall_notMem hX
    (E := H.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2})
    (fun e => corner H.tri H.quasiRegular.1 e.1 e.2.1.1)
    (fun e => corner H.tri H.quasiRegular.1 e.1 e.2.1.2)
    (fun e => (cocycleColouring H ψ).value e.1 e.2.1.1 e.2.1.2)
    (fun e => (cornerPoint_injective H.quasiRegular _).ne e.2.2) S (c := 0) (c' := c₀)
    (fun e => hΦ e.1 _ _ e.2.2) (fun e => hΦ' e.1 _ _ e.2.2)
    fun v hv => by simp [c₀, hv]
  refine Relation.ReflTransGen.lift (fun c => cocycleColouring H (ψ.gauge c))
    (fun a b hab => ⟨fun t p q hpq => hab.1 (t, ⟨(p, q), hpq⟩),
      fun t p q hpq => hab.2.1 (t, ⟨(p, q), hpq⟩), ?_⟩) _ _ key
  obtain ⟨v, x, rfl⟩ := hab.2.2
  refine ⟨v, x - a v, fun t p q => ?_⟩
  have hw : ∀ w, Function.update a v x w = a w + (Pi.single v (x - a v) : M → G) w := fun w => by
    by_cases hwv : w = v
    · subst hwv; simp
    · simp [hwv]
  simp only [cocycleColouring_gauge_value, hw]
  abel

end Colouring

end SpineCalculus
