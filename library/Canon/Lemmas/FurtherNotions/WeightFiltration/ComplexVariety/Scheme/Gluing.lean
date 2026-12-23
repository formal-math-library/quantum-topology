/-
The diagram of the spectra of the rings of regular functions of a complex variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.ChartFunctions
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Spectra of rings of regular functions

On the part of an affine chart where a regular function is not zero the regular functions are
fractions.  So the spectra of the rings of regular functions of the affine parts of a complex variety
can be glued to a scheme.

## Main definitions

* `FurtherNotions.ComplexVariety.functions X U`: the ring of regular functions on a set of points.
* `FurtherNotions.ComplexVariety.AffinePart X`: the sets that have an affine chart.
* `FurtherNotions.ComplexVariety.specDiagram X`: the spectra of the rings of regular functions.

## Main results

* `FurtherNotions.ComplexVariety.isLocalization_restrict`: regular functions are fractions.
-/

open MvPolynomial Set Topology

namespace FurtherNotions

variable {M : Type} [TopologicalSpace M]

namespace ComplexVariety

variable (X : ComplexVariety M)

theorem exists_isRegularChart (x : M) :
    ∃ (U : Set M) (n : ℕ) (f : M → Fin n → ℂ), x ∈ U ∧ IsRegularChart X.IsRegularAt U f :=
  exists_isRegularChart_of_cover X.exists_regularCover x

/-- The **ring of regular functions** on a set of points. -/
def functions (U : Set M) : Subalgebra ℂ (U → ℂ) where
  carrier := {z | ∃ w : M → ℂ, (∀ x ∈ U, X.IsRegularAt w x) ∧ ∀ x : U, z x = w x}
  add_mem' := by
    rintro z z' ⟨w, hw, hz⟩ ⟨w', hw', hz'⟩
    refine ⟨fun y => w y + w' y, fun x hx => ?_, fun x => congrArg₂ (· + ·) (hz x) (hz' x)⟩
    obtain ⟨_, _, _, hx', h⟩ := X.exists_isRegularChart x
    exact h.regular_add hx' (hw x hx) (hw' x hx)
  mul_mem' := by
    rintro z z' ⟨w, hw, hz⟩ ⟨w', hw', hz'⟩
    refine ⟨fun y => w y * w' y, fun x hx => ?_, fun x => congrArg₂ (· * ·) (hz x) (hz' x)⟩
    obtain ⟨_, _, _, hx', h⟩ := X.exists_isRegularChart x
    exact h.regular_mul hx' (hw x hx) (hw' x hx)
  algebraMap_mem' c := ⟨fun _ => c, fun x _ => by
    obtain ⟨_, _, _, hx', h⟩ := X.exists_isRegularChart x
    simpa using h.isRegularAt_eval hx' (C c), fun _ => rfl⟩

/-- A function that is regular at the points of a set, as a regular function on the set. -/
def toFunctions {U : Set M} (w : M → ℂ) (hw : ∀ x ∈ U, X.IsRegularAt w x) : X.functions U :=
  ⟨fun x => w x, w, hw, fun _ => rfl⟩

/-- The restriction of regular functions. -/
def restrict {U V : Set M} (h : U ⊆ V) : X.functions V →ₐ[ℂ] X.functions U where
  toFun z := ⟨fun x => z.1 ⟨x, h x.2⟩, by
    obtain ⟨w, hw, hz⟩ := z.2
    exact ⟨w, fun x hx => hw x (h hx), fun x => hz _⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {X}

/-- The regular functions on the part of a chart where a function is not zero are fractions. -/
theorem isLocalization_restrict {U V : Set M} {n : ℕ} {f : M → Fin n → ℂ}
    (hf : IsRegularChart X.IsRegularAt V f) {g : M → ℂ} (hg : ∀ x ∈ V, X.IsRegularAt g x)
    (hU : U = {x ∈ V | g x ≠ 0}) :
    letI := (X.restrict (hU.le.trans (sep_subset _ _))).toRingHom.toAlgebra
    IsLocalization.Away (X.toFunctions g hg) (X.functions U) := by
  let := (X.restrict (hU.le.trans (sep_subset _ _))).toRingHom.toAlgebra
  obtain ⟨G, hG⟩ := hf.exists_eq_eval hg
  subst hU
  refine IsLocalization.Away.mk _ ?_ (fun a => ?_) fun a b hab => ⟨1, ?_⟩
  · refine IsUnit.of_mul_eq_one (X.toFunctions (fun x => (g x)⁻¹) fun x hx => ?_)
      (Subtype.ext (funext fun x => mul_inv_cancel₀ x.2.2))
    refine (hf.2.2.2 x hx.1 _).2 ⟨G, G ^ 2, ?_, fun y hy => ?_⟩
    · rw [map_pow, ← hG x hx.1]
      exact pow_ne_zero _ hx.2
    · rw [map_pow, ← hG y hy]
      by_cases h0 : g y = 0
      · simp [h0]
      · field_simp
  · obtain ⟨w, hw, ha⟩ := a.2
    obtain ⟨m, P, hP⟩ := hf.exists_pow_mul_eq_eval (G := G) (z := w)
      fun x hx h0 => hw x ⟨hx, by rwa [hG x hx]⟩
    refine ⟨m, X.toFunctions (fun x => eval (f x) P) fun x hx => hf.isRegularAt_eval hx P,
      Subtype.ext (funext fun x => ?_)⟩
    have h1 := hP x x.2.1 (by rw [← hG x x.2.1]; exact x.2.2)
    rw [← hG x x.2.1] at h1
    refine Eq.trans ?_ h1
    exact (mul_comm _ _).trans (congrArg (g x ^ m * ·) (ha x))
  · refine Subtype.ext (funext fun x => ?_)
    by_cases h0 : g x = 0
    · show g x ^ 1 * a.1 x = g x ^ 1 * b.1 x
      rw [h0, pow_one, zero_mul, zero_mul]
    · exact congrArg (g x ^ 1 * ·) (congrFun (congrArg Subtype.val hab) ⟨x, x.2, h0⟩)

variable (X) in
/-- An **affine part** of a variety: a set that has an affine chart. -/
structure AffinePart : Type where
  /-- The points of the part. -/
  carrier : Set M
  exists_chart : ∃ (n : ℕ) (f : M → Fin n → ℂ), IsRegularChart X.IsRegularAt carrier f

/-- The affine parts are ordered by being the set where a regular function is not zero. -/
instance : Preorder X.AffinePart where
  le U V := ∃ g : M → ℂ, (∀ x ∈ V.1, X.IsRegularAt g x) ∧ U.1 = {x ∈ V.1 | g x ≠ 0}
  le_refl U := by
    obtain ⟨n, f, hf⟩ := U.2
    exact ⟨fun _ => 1, fun x hx => by simpa using hf.isRegularAt_eval hx 1, by simp⟩
  le_trans U V W := by
    rintro ⟨g, hg, hU⟩ ⟨k, hk, hV⟩
    obtain ⟨n, f, hf⟩ := W.2
    obtain ⟨K, hK⟩ := hf.exists_eq_eval hk
    obtain ⟨m, P, hP⟩ := hf.exists_pow_mul_eq_eval (G := K) (z := g)
      fun x hx h0 => hg x (hV.ge ⟨hx, by rwa [hK x hx]⟩)
    refine ⟨fun x => eval (f x) (K * P), fun x hx => hf.isRegularAt_eval hx _, ?_⟩
    rw [hU, hV]
    ext x
    simp only [mem_ofPred_eq, map_mul, and_assoc]
    refine and_congr_right fun hx => ?_
    rw [hK x hx, mul_ne_zero_iff]
    refine and_congr_right fun h0 => ?_
    rw [← hP x hx h0, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ h0)]

theorem AffinePart.subset {U V : X.AffinePart} (h : U ≤ V) : U.1 ⊆ V.1 := by
  obtain ⟨g, -, h⟩ := h
  exact h.le.trans (sep_subset _ _)

open CategoryTheory AlgebraicGeometry

variable (X) in
/-- The spectra of the rings of functions of the affine parts. -/
noncomputable def specDiagram : X.AffinePart ⥤ Scheme.{0} where
  obj U := Spec (.of (X.functions U.1))
  map f := Spec.map (CommRingCat.ofHom (X.restrict (AffinePart.subset (leOfHom f))).toRingHom)
  map_id _ := Spec.map_id _
  map_comp f g := Spec.map_comp
    (CommRingCat.ofHom (X.restrict (AffinePart.subset (leOfHom g))).toRingHom)
    (CommRingCat.ofHom (X.restrict (AffinePart.subset (leOfHom f))).toRingHom)

instance {U V : X.AffinePart} (f : U ⟶ V) : IsOpenImmersion ((specDiagram X).map f) := by
  obtain ⟨g, hg, hU⟩ := leOfHom f
  obtain ⟨n, f', hf⟩ := V.2
  have := isLocalization_restrict hf hg hU
  let := (X.restrict (AffinePart.subset (leOfHom f))).toRingHom.toAlgebra
  exact IsOpenImmersion.of_isLocalization (S := X.functions U.1) (X.toFunctions g hg)

/-- The part of an affine part where a regular function is not zero. -/
def AffinePart.sep (U : X.AffinePart) {g : M → ℂ} (hg : ∀ x ∈ U.1, X.IsRegularAt g x) :
    X.AffinePart :=
  ⟨{x ∈ U.1 | g x ≠ 0}, by
    obtain ⟨n, f, hf⟩ := U.2
    obtain ⟨G, hG⟩ := hf.exists_eq_eval hg
    rw [show {x ∈ U.1 | g x ≠ 0} = {x ∈ U.1 | eval (f x) G ≠ 0} from
      Set.ext fun x => and_congr_right fun hx => by rw [hG x hx]]
    exact hf.exists_isRegularChart_sep G⟩

instance : (specDiagram X ⋙ Scheme.forget).IsLocallyDirected where
  cond {U V W} i j p q hpq := by
    obtain ⟨g, hg, hU⟩ := leOfHom i
    obtain ⟨k, hk, hV⟩ := leOfHom j
    have hkU : ∀ x ∈ U.1, X.IsRegularAt k x := fun x hx => hk x (hU.le hx).1
    have hgV : ∀ x ∈ V.1, X.IsRegularAt g x := fun x hx => hg x (hV.le hx).1
    let T := U.sep hkU
    have hTU : T ≤ U := ⟨k, hkU, rfl⟩
    have hTV : T ≤ V := ⟨g, hgV, by
      ext x
      show (x ∈ U.1 ∧ k x ≠ 0) ↔ x ∈ V.1 ∧ g x ≠ 0
      rw [hU, hV]
      exact and_right_comm⟩
    have h1 : (p : PrimeSpectrum (X.functions U.1)) ∈
        PrimeSpectrum.basicOpen (X.toFunctions k hkU) := by
      intro h0
      have h2 : X.toFunctions k hk ∈
          ((specDiagram X).map i p : PrimeSpectrum (X.functions W.1)).asIdeal := h0
      have h3 : X.toFunctions k hk ∈
          ((specDiagram X).map j q : PrimeSpectrum (X.functions W.1)).asIdeal :=
        (show (specDiagram X).map i p = (specDiagram X).map j q from hpq) ▸ h2
      obtain ⟨n, f, hf⟩ := W.2
      have := isLocalization_restrict hf hk hV
      let := (X.restrict (AffinePart.subset (leOfHom j))).toRingHom.toAlgebra
      exact (q : PrimeSpectrum (X.functions V.1)).2.ne_top (Ideal.eq_top_of_isUnit_mem _ h3
        (IsLocalization.Away.algebraMap_isUnit (S := X.functions V.1) (X.toFunctions k hk)))
    obtain ⟨n, f, hf⟩ := U.2
    have := isLocalization_restrict hf hkU (U := T.1) rfl
    let := (X.restrict (AffinePart.subset hTU)).toRingHom.toAlgebra
    obtain ⟨t, ht⟩ := (PrimeSpectrum.localization_away_comap_range (X.functions T.1)
      (X.toFunctions k hkU)).ge h1
    let t' : (specDiagram X).obj T := t
    have ht' : (specDiagram X).map (homOfLE hTU) t' = p := ht
    refine ⟨T, homOfLE hTU, homOfLE hTV, t', ht', ?_⟩
    apply ((specDiagram X).map j).isOpenEmbedding.injective
    refine Eq.trans ?_ (show (specDiagram X).map i p = (specDiagram X).map j q from hpq)
    rw [← ht']
    show (specDiagram X).map j ((specDiagram X).map (homOfLE hTV) t') = _
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      Subsingleton.elim (homOfLE hTV ≫ j) (homOfLE hTU ≫ i)]

end ComplexVariety

end FurtherNotions
