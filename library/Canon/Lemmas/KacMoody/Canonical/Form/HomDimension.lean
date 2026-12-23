/-
The graded dimension of Hom spaces modulo bubbles, as a pairing of split Grothendieck groups.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.KacMoody.Canonical.SortEvaluation
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.LaurentSeries

/-!
# Graded dimensions of Hom spaces modulo bubbles

In a graded bicategory linear over a field `k`, let `H^n(f, g)` be the 2-morphisms `f ⟶ g` of
degree `n` modulo those divisible by an endomorphism of positive degree of the identity of the
source. Homogeneous 2-morphisms act on these spaces on both sides. When they are finite
dimensional and vanish in low degrees, the traces of idempotents of degree zero give a biadditive
pairing of the split Grothendieck groups with values in `k((q))`: the coefficient of `q ^ n` at
the classes of `(f{s}, e)` and `(g{t}, e')` is the dimension of `e H^(n + s - t)(f, g) e'`.

* `CategoryTheory.Bicategory.Grading.HBar`, `CategoryTheory.Bicategory.Grading.sandwich`.
* `CategoryTheory.Bicategory.Grading.trace_sandwich`: the trace of an idempotent is a dimension.
* `CategoryTheory.Bicategory.Grading.homPairing`: the pairing, with its coefficients at the
  classes of shifted idempotents, `coeff_homPairing_classOfShiftedIdem`.
-/

universe w v u

namespace CategoryTheory.Bicategory.Grading

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

section Spaces

variable (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
  x ∈ deg f g n → r • x ∈ deg f g n)
variable {a b : B}

/-- The 2-morphisms of degree `n` as a subspace. -/
def degSubspace (f g : a ⟶ b) (n : ℤ) : Submodule k (f ⟶ g) where
  toAddSubmonoid := (deg f g n).toAddSubmonoid
  smul_mem' r _ hx := hdeg r hx

/-- The 2-morphisms of degree `n` divisible by bubbles, inside those of degree `n`. -/
def divSubspace (f g : a ⟶ b) (n : ℤ) : Submodule k (degSubspace hdeg f g n) :=
  Submodule.comap (degSubspace hdeg f g n).subtype
    { toAddSubmonoid := (divisible f g 1 n).toAddSubmonoid
      smul_mem' := fun r _ hx => smul_mem_divisible hdeg r hx }

/-- The 2-morphisms of degree `n` modulo those divisible by bubbles. -/
abbrev HBar (f g : a ⟶ b) (n : ℤ) : Type _ :=
  degSubspace hdeg f g n ⧸ divSubspace hdeg f g n

/-- The class of a 2-morphism of degree `n`. -/
def hBarMk {f g : a ⟶ b} {n : ℤ} (x : f ⟶ g) (hx : x ∈ deg f g n) : HBar hdeg f g n :=
  Submodule.Quotient.mk ⟨x, hx⟩

theorem hBarMk_eq_zero_iff {f g : a ⟶ b} {n : ℤ} (x : f ⟶ g) (hx : x ∈ deg f g n) :
    hBarMk hdeg x hx = 0 ↔ x ∈ divisible f g 1 n :=
  by
    unfold hBarMk
    rw [Submodule.Quotient.mk_eq_zero]
    rfl

theorem hBarMk_congr {f g : a ⟶ b} {n : ℤ} {x y : f ⟶ g} (h : x = y) (hx : x ∈ deg f g n)
    (hy : y ∈ deg f g n) : hBarMk hdeg x hx = hBarMk hdeg y hy := by
  subst h
  rfl

theorem hBarMk_add {f g : a ⟶ b} {n : ℤ} (x y : f ⟶ g) (hx : x ∈ deg f g n)
    (hy : y ∈ deg f g n) :
    hBarMk hdeg (x + y) (add_mem hx hy) = hBarMk hdeg x hx + hBarMk hdeg y hy :=
  by
    unfold hBarMk
    rw [← Submodule.Quotient.mk_add]
    rfl

/-- Composition with homogeneous 2-morphisms on both sides, modulo bubbles. -/
noncomputable def sandwich {f' f g g' : a ⟶ b} (η : f' ⟶ f) (θ : g ⟶ g') {p q : ℤ} (m m' : ℤ)
    (hη : η ∈ deg f' f p) (hθ : θ ∈ deg g g' q) (hm : p + (m + q) = m') :
    HBar hdeg f g m →ₗ[k] HBar hdeg f' g' m' :=
  Submodule.mapQ _ _
    { toFun := fun x => ⟨η ≫ x.1 ≫ θ, show η ≫ x.1 ≫ θ ∈ degSubspace hdeg f' g' m' from
        mem_of_eq hm (comp_mem hη (comp_mem x.2 hθ))⟩
      map_add' := fun x y => Subtype.ext (by
        show η ≫ (x.1 + y.1) ≫ θ = η ≫ x.1 ≫ θ + η ≫ y.1 ≫ θ
        rw [Preadditive.add_comp, Preadditive.comp_add])
      map_smul' := fun r x => Subtype.ext (by
        show η ≫ (r • x.1) ≫ θ = r • (η ≫ x.1 ≫ θ)
        rw [Linear.smul_comp, Linear.comp_smul]) }
    fun x hx => show η ≫ x.1 ≫ θ ∈ divisible f' g' 1 m' from
      comp_left_mem_divisible hη (comp_right_mem_divisible hx hθ rfl) hm

theorem sandwich_hBarMk {f' f g g' : a ⟶ b} (η : f' ⟶ f) (θ : g ⟶ g') {p q : ℤ} (m m' : ℤ)
    (hη : η ∈ deg f' f p) (hθ : θ ∈ deg g g' q) (hm : p + (m + q) = m') {x : f ⟶ g}
    (hx : x ∈ deg f g m) :
    sandwich hdeg η θ m m' hη hθ hm (hBarMk hdeg x hx) =
      hBarMk hdeg (η ≫ x ≫ θ) (mem_of_eq hm (comp_mem hη (comp_mem hx hθ))) :=
  by
    unfold sandwich hBarMk
    exact Submodule.mapQ_apply _ _ _ _

theorem hBar_ext {f g : a ⟶ b} {n : ℤ} {N : Type*} [AddCommGroup N] [Module k N]
    {F G : HBar hdeg f g n →ₗ[k] N}
    (h : ∀ x, ∀ hx : x ∈ deg f g n, F (hBarMk hdeg x hx) = G (hBarMk hdeg x hx)) : F = G :=
  LinearMap.ext fun z => Submodule.Quotient.induction_on _ z fun x => h x.1 x.2

theorem sandwich_comp {f'' f' f g g' g'' : a ⟶ b} (η : f' ⟶ f) (θ : g ⟶ g') (η' : f'' ⟶ f')
    (θ' : g' ⟶ g'') {p q p' q' : ℤ} (m m' m'' : ℤ) (hη : η ∈ deg f' f p)
    (hθ : θ ∈ deg g g' q) (hm : p + (m + q) = m') (hη' : η' ∈ deg f'' f' p')
    (hθ' : θ' ∈ deg g' g'' q') (hm' : p' + (m' + q') = m'') :
    sandwich hdeg η' θ' m' m'' hη' hθ' hm' ∘ₗ sandwich hdeg η θ m m' hη hθ hm =
      sandwich hdeg (η' ≫ η) (θ ≫ θ') m m'' (comp_mem hη' hη) (comp_mem hθ hθ')
        (by rw [← hm', ← hm]; ring) := by
  refine hBar_ext hdeg fun x hx => ?_
  rw [LinearMap.comp_apply, sandwich_hBarMk, sandwich_hBarMk, sandwich_hBarMk]
  exact hBarMk_congr hdeg (by simp only [Category.assoc]) _ _

theorem sandwich_add_left {f' f g g' : a ⟶ b} (η η₂ : f' ⟶ f) (θ : g ⟶ g') {p q : ℤ} (m m' : ℤ)
    (hη : η ∈ deg f' f p) (hη₂ : η₂ ∈ deg f' f p) (hθ : θ ∈ deg g g' q)
    (hm : p + (m + q) = m') :
    sandwich hdeg (η + η₂) θ m m' (add_mem hη hη₂) hθ hm =
      sandwich hdeg η θ m m' hη hθ hm + sandwich hdeg η₂ θ m m' hη₂ hθ hm :=
  hBar_ext hdeg fun x hx => by
    rw [LinearMap.add_apply, sandwich_hBarMk, sandwich_hBarMk, sandwich_hBarMk, ← hBarMk_add]
    exact hBarMk_congr hdeg (Preadditive.add_comp _ _ _ _ _ _) _ _

theorem sandwich_add_right {f' f g g' : a ⟶ b} (η : f' ⟶ f) (θ θ₂ : g ⟶ g') {p q : ℤ} (m m' : ℤ)
    (hη : η ∈ deg f' f p) (hθ : θ ∈ deg g g' q) (hθ₂ : θ₂ ∈ deg g g' q)
    (hm : p + (m + q) = m') :
    sandwich hdeg η (θ + θ₂) m m' hη (add_mem hθ hθ₂) hm =
      sandwich hdeg η θ m m' hη hθ hm + sandwich hdeg η θ₂ m m' hη hθ₂ hm :=
  hBar_ext hdeg fun x hx => by
    rw [LinearMap.add_apply, sandwich_hBarMk, sandwich_hBarMk, sandwich_hBarMk, ← hBarMk_add]
    exact hBarMk_congr hdeg (by rw [Preadditive.comp_add, Preadditive.comp_add]) _ _

variable (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), FiniteDimensional k (HBar hdeg f g n))
  (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, deg f g n = ⊥)

include hfin in
/-- The trace of the action of idempotents is the dimension of what they cut out. -/
theorem trace_sandwich {f g : a ⟶ b} {e : f ⟶ f} {e' : g ⟶ g} (n : ℤ) (he : e ∈ deg f f 0)
    (he' : e' ∈ deg g g 0) (hi : e ≫ e = e) (hi' : e' ≫ e' = e') :
    LinearMap.trace k _ (sandwich hdeg e e' n n he he' (by ring)) =
      (Module.finrank k (LinearMap.range (sandwich hdeg e e' n n he he' (by ring))) : k) := by
  have := hfin f g n
  refine LinearMap.IsProj.trace ⟨fun x => LinearMap.mem_range_self _ x, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← LinearMap.comp_apply, sandwich_comp]
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    refine ((sandwich_hBarMk hdeg (e ≫ e) (e' ≫ e') n n _ _ _ x.2).trans ?_).trans
      (sandwich_hBarMk hdeg e e' n n he he' (by ring) x.2).symm
    exact hBarMk_congr hdeg (by rw [hi, hi']) _ _

include hbdd in
theorem exists_forall_subsingleton_hBar (f g : a ⟶ b) :
    ∃ N : ℤ, ∀ n < N, Subsingleton (HBar hdeg f g n) := by
  obtain ⟨N, hN⟩ := hbdd f g
  refine ⟨N, fun n hn => subsingleton_of_forall_eq 0 fun z => ?_⟩
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    have hx : x.1 = 0 := by
      have h := x.2
      change x.1 ∈ deg f g n at h
      rwa [hN n hn, AddSubgroup.mem_bot] at h
    rw [show x = 0 from Subtype.ext hx]
    exact Submodule.Quotient.mk_zero _

end Spaces

section Pairing

variable (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
  x ∈ deg f g n → r • x ∈ deg f g n)
  (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), FiniteDimensional k (HBar hdeg f g n))
  (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, deg f g n = ⊥)
  {a b : Shifted B}

/-- The coefficient of the pairing at endomorphisms of two shifted 1-morphisms: the trace of
their action on the 2-morphisms between them, modulo bubbles. -/
noncomputable def traceSeries (x y : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y) : LaurentSeries k :=
  HahnSeries.ofSuppBddBelow
    (fun n => LinearMap.trace k _ (sandwich hdeg η.1 ξ.1 (n + x.2 - y.2) (n + x.2 - y.2) η.2 ξ.2
      (by ring)))
    (by
      obtain ⟨N, hN⟩ := exists_forall_subsingleton_hBar hdeg hbdd x.1 y.1
      refine ⟨N - x.2 + y.2, fun n hn => ?_⟩
      by_contra hlt
      have := hN (n + x.2 - y.2) (by omega)
      refine hn ?_
      show LinearMap.trace k _ _ = 0
      rw [Subsingleton.elim (sandwich hdeg η.1 ξ.1 (n + x.2 - y.2) (n + x.2 - y.2) η.2 ξ.2
        (by ring)) 0, map_zero])

theorem coeff_traceSeries (x y : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y) (n : ℤ) :
    (traceSeries hdeg hbdd x y η ξ).coeff n =
      LinearMap.trace k _ (sandwich hdeg η.1 ξ.1 (n + x.2 - y.2) (n + x.2 - y.2) η.2 ξ.2
        (by ring)) :=
  rfl

/-- The traces as a biadditive map. -/
noncomputable def traceSeriesHom (x y : a ⟶ b) : (x ⟶ x) →+ (y ⟶ y) →+ LaurentSeries k :=
  AddMonoidHom.mk' (fun η => AddMonoidHom.mk' (fun ξ => traceSeries hdeg hbdd x y η ξ)
      fun ξ ξ' => HahnSeries.ext (funext fun n => by
        rw [HahnSeries.coeff_add, coeff_traceSeries, coeff_traceSeries, coeff_traceSeries,
          ← map_add, ← sandwich_add_right]
        rfl))
    fun η η' => AddMonoidHom.ext fun ξ => HahnSeries.ext (funext fun n => by
      show (traceSeries hdeg hbdd x y (η + η') ξ).coeff n =
        (traceSeries hdeg hbdd x y η ξ + traceSeries hdeg hbdd x y η' ξ).coeff n
      rw [HahnSeries.coeff_add, coeff_traceSeries, coeff_traceSeries, coeff_traceSeries,
        ← map_add, ← sandwich_add_left]
      rfl)

include hfin in
theorem traceSeries_comm_left {x x' : a ⟶ b} (y : a ⟶ b) (η : x ⟶ x') (θ : x' ⟶ x)
    (ξ : y ⟶ y) :
    traceSeries hdeg hbdd x y (η ≫ θ) ξ = traceSeries hdeg hbdd x' y (θ ≫ η) ξ := by
  refine HahnSeries.ext (funext fun n => ?_)
  have hval : ∀ {u u' u'' : a ⟶ b} (s : u ⟶ u') (s' : u' ⟶ u''), (s ≫ s').1 = s.1 ≫ s'.1 :=
    fun _ _ => rfl
  have := hfin x.1 y.1 (n + x.2 - y.2)
  have := hfin x'.1 y.1 (n + x'.2 - y.2)
  let A : HBar hdeg x'.1 y.1 (n + x'.2 - y.2) →ₗ[k] HBar hdeg x.1 y.1 (n + x.2 - y.2) :=
    sandwich hdeg η.1 (𝟙 y.1) _ _ η.2 (id_mem y.1) (by ring)
  let A' : HBar hdeg x.1 y.1 (n + x.2 - y.2) →ₗ[k] HBar hdeg x'.1 y.1 (n + x'.2 - y.2) :=
    sandwich hdeg θ.1 ξ.1 _ _ θ.2 ξ.2 (by ring)
  have h1 : A ∘ₗ A' = sandwich hdeg (η ≫ θ).1 ξ.1 (n + x.2 - y.2) (n + x.2 - y.2) (η ≫ θ).2 ξ.2
      (by ring) := by
    refine hBar_ext hdeg fun z hz => ?_
    simp only [A, A', LinearMap.comp_apply, sandwich_hBarMk]
    refine hBarMk_congr hdeg ?_ _ _
    simp only [Category.assoc, Category.comp_id, hval]
  have h2 : A' ∘ₗ A = sandwich hdeg (θ ≫ η).1 ξ.1 (n + x'.2 - y.2) (n + x'.2 - y.2) (θ ≫ η).2
      ξ.2 (by ring) := by
    refine hBar_ext hdeg fun z hz => ?_
    simp only [A, A', LinearMap.comp_apply, sandwich_hBarMk]
    refine hBarMk_congr hdeg ?_ _ _
    simp only [Category.assoc, Category.comp_id, hval]
  rw [coeff_traceSeries, coeff_traceSeries, ← h1, ← h2]
  exact LinearMap.trace_comp_comm' A' A

include hfin in
theorem traceSeries_comm_right {y y' : a ⟶ b} (x : a ⟶ b) (η : x ⟶ x) (ξ : y ⟶ y')
    (ζ : y' ⟶ y) :
    traceSeries hdeg hbdd x y η (ξ ≫ ζ) = traceSeries hdeg hbdd x y' η (ζ ≫ ξ) := by
  refine HahnSeries.ext (funext fun n => ?_)
  have hval : ∀ {u u' u'' : a ⟶ b} (s : u ⟶ u') (s' : u' ⟶ u''), (s ≫ s').1 = s.1 ≫ s'.1 :=
    fun _ _ => rfl
  have := hfin x.1 y.1 (n + x.2 - y.2)
  have := hfin x.1 y'.1 (n + x.2 - y'.2)
  let A : HBar hdeg x.1 y.1 (n + x.2 - y.2) →ₗ[k] HBar hdeg x.1 y'.1 (n + x.2 - y'.2) :=
    sandwich hdeg η.1 ξ.1 _ _ η.2 ξ.2 (by ring)
  let A' : HBar hdeg x.1 y'.1 (n + x.2 - y'.2) →ₗ[k] HBar hdeg x.1 y.1 (n + x.2 - y.2) :=
    sandwich hdeg (𝟙 x.1) ζ.1 _ _ (id_mem x.1) ζ.2 (by ring)
  have h1 : A' ∘ₗ A = sandwich hdeg η.1 (ξ ≫ ζ).1 (n + x.2 - y.2) (n + x.2 - y.2) η.2 (ξ ≫ ζ).2
      (by ring) := by
    refine hBar_ext hdeg fun z hz => ?_
    simp only [A, A', LinearMap.comp_apply, sandwich_hBarMk]
    refine hBarMk_congr hdeg ?_ _ _
    simp only [Category.assoc, Category.id_comp, hval]
  have h2 : A ∘ₗ A' = sandwich hdeg η.1 (ζ ≫ ξ).1 (n + x.2 - y'.2) (n + x.2 - y'.2) η.2
      (ζ ≫ ξ).2 (by ring) := by
    refine hBar_ext hdeg fun z hz => ?_
    simp only [A, A', LinearMap.comp_apply, sandwich_hBarMk]
    refine hBarMk_congr hdeg ?_ _ _
    simp only [Category.assoc, Category.id_comp, hval]
  rw [coeff_traceSeries, coeff_traceSeries, ← h1, ← h2]
  exact LinearMap.trace_comp_comm' A A'

open KTheory Idempotents in
/-- An endomorphism of a shifted 1-morphism paired with the split Grothendieck group. -/
noncomputable def traceClassHom (x : a ⟶ b) :
    (x ⟶ x) →+ SplitK0 (Karoubi (Mat_ (a ⟶ b))) →+ LaurentSeries k :=
  AddMonoidHom.mk'
    (fun η => SplitK0.matTraceHom (fun y => traceSeriesHom hdeg hbdd x y η)
      fun ξ ζ => traceSeries_comm_right hdeg hfin hbdd x η ξ ζ)
    fun η η' => SplitK0.hom_ext fun P => by
      rw [AddMonoidHom.add_apply]
      erw [SplitK0.matTraceHom_of, SplitK0.matTraceHom_of, SplitK0.matTraceHom_of]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ =>
        DFunLike.congr_fun (map_add (traceSeriesHom hdeg hbdd x (P.X.X i)) η η') (P.p i i)

open KTheory Idempotents in
theorem traceClassHom_of (x : a ⟶ b) (η : x ⟶ x) (Q : Karoubi (Mat_ (a ⟶ b))) :
    traceClassHom hdeg hfin hbdd x η (SplitK0.of Q) =
      ∑ j, traceSeries hdeg hbdd x (Q.X.X j) η (Q.p j j) :=
  SplitK0.matTraceHom_of (fun y => traceSeriesHom hdeg hbdd x y η)
    (fun ξ ζ => traceSeries_comm_right hdeg hfin hbdd x η ξ ζ) Q

open KTheory in
theorem traceClassHom_comm {x x' : a ⟶ b} (η : x ⟶ x') (θ : x' ⟶ x) :
    traceClassHom hdeg hfin hbdd x (η ≫ θ) = traceClassHom hdeg hfin hbdd x' (θ ≫ η) :=
  SplitK0.hom_ext fun Q => by
    rw [traceClassHom_of, traceClassHom_of]
    exact Finset.sum_congr rfl fun j _ =>
      traceSeries_comm_left hdeg hfin hbdd (Q.X.X j) η θ (Q.p j j)

open KTheory Idempotents in
/-- The pairing of split Grothendieck groups given by the graded dimensions of Hom spaces modulo
bubbles. -/
noncomputable def homPairing :
    SplitK0 (Karoubi (Mat_ (a ⟶ b))) →+ SplitK0 (Karoubi (Mat_ (a ⟶ b))) →+ LaurentSeries k :=
  SplitK0.matTraceHom (traceClassHom hdeg hfin hbdd)
    fun η θ => traceClassHom_comm hdeg hfin hbdd η θ

open KTheory Idempotents in
theorem homPairing_of_of (P Q : Karoubi (Mat_ (a ⟶ b))) :
    homPairing hdeg hfin hbdd (SplitK0.of P) (SplitK0.of Q) =
      ∑ i, ∑ j, traceSeries hdeg hbdd (P.X.X i) (Q.X.X j) (P.p i i) (Q.p j j) := by
  have h1 := SplitK0.matTraceHom_of (traceClassHom hdeg hfin hbdd (a := a) (b := b))
    (fun η θ => traceClassHom_comm hdeg hfin hbdd η θ) P
  have h2 := DFunLike.congr_fun h1 (SplitK0.of Q)
  unfold homPairing
  rw [h2, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => traceClassHom_of hdeg hfin hbdd _ _ Q

open SplitGrothendieck in
/-- The coefficient of the pairing at the classes of two shifted idempotents is the dimension of
what they cut out of the 2-morphisms modulo bubbles. -/
theorem coeff_homPairing_classOfShiftedIdem {f g : a.as ⟶ b.as} (s t : ℤ) {e : f ⟶ f}
    {e' : g ⟶ g} (hi : e ≫ e = e) (he : e ∈ deg f f 0) (hi' : e' ≫ e' = e')
    (he' : e' ∈ deg g g 0) (n : ℤ) :
    (homPairing hdeg hfin hbdd (classOfShiftedIdem f s e hi he)
        (classOfShiftedIdem g t e' hi' he')).coeff n =
      (Module.finrank k (LinearMap.range
        (sandwich hdeg e e' (n + s - t) (n + s - t) he he' (by ring))) : k) := by
  refine Eq.trans ?_ (trace_sandwich hdeg hfin (n + s - t) he he' hi hi')
  refine (congrArg (fun z : LaurentSeries k => z.coeff n)
    (homPairing_of_of hdeg hfin hbdd
      (karOfIdem (Shifted.Hom.mk f s : a ⟶ b)
        ⟨e, mem_of_eq (sub_self s).symm he⟩ (Subtype.ext hi))
      (karOfIdem (Shifted.Hom.mk g t : a ⟶ b)
        ⟨e', mem_of_eq (sub_self t).symm he'⟩ (Subtype.ext hi')))).trans ?_
  show (∑ _i : PUnit.{1}, ∑ _j : PUnit.{1}, traceSeries hdeg hbdd (Shifted.Hom.mk f s : a ⟶ b)
    (Shifted.Hom.mk g t : a ⟶ b) ⟨e, mem_of_eq (sub_self s).symm he⟩
    ⟨e', mem_of_eq (sub_self t).symm he'⟩).coeff n = _
  rw [Fintype.sum_unique, Fintype.sum_unique]
  rfl

end Pairing

end CategoryTheory.Bicategory.Grading
