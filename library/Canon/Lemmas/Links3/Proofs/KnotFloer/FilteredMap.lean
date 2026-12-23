import Canon.Lemmas.KnotFloer.SurgeryFormula.RegionMaps
import Canon.Topology.Knot.Khovanov.LeeSpectralSequence

/-!
# Filtered maps of knot complexes

A knot complex over `F₂[U]` has a Maslov grading and an Alexander level. Its elements of one Maslov
grading form a vector space over the field with two elements, and these spaces form a cochain
complex, filtered by the Alexander level. A chain map of knot complexes moves the Maslov grading by
`c` and does not raise the Alexander level exactly when it induces an official filtered map of
degree zero of these complexes.

## Main definitions

* `Published3.Links.KnotFloer.maslovComplex`: the complex of the elements of one Maslov grading.
* `Published3.Links.KnotFloer.alexanderFiltration`: its filtration by the Alexander level.

## Main results

* `Published3.Links.KnotFloer.isFilteredMap_iff`: all maps over `F₂[U]`.
* `Published3.Links.KnotFloer.isFilteredMap_iff_exists_hom`: chain maps.
-/

open Finsupp CategoryTheory KnotFloer KnotFloer.SurgeryFormula

noncomputable section

namespace Published3.Links.KnotFloer

/-- The coefficient ring `F₂[U]`. -/
private abbrev R : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {G G' : Type}

/-- The elements all of whose terms `U ^ m · y` satisfy a condition. -/
def termsIn (P : G → (Fin 1 →₀ ℕ) → Prop) : Submodule (ZMod 2) (G →₀ R) where
  carrier := {v | ∀ y, ∀ m ∈ (v y).support, P y m}
  add_mem' {v w} hv hw y m hm := by
    classical
    exact (Finset.mem_union.1 (MvPolynomial.support_add hm)).elim (hv y m) (hw y m)
  zero_mem' := by simp
  smul_mem' r v hv y m hm := hv y m (MvPolynomial.support_smul hm)

/-- A map over `F₂[U]` takes terms of one kind to terms of another when it does so on the
generators. -/
theorem map_mem_termsIn {P : G → (Fin 1 →₀ ℕ) → Prop} {P' : G' → (Fin 1 →₀ ℕ) → Prop}
    {f : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (h : ∀ x n, P x n → ∀ y, ∀ m ∈ (f (single x 1) y).support, P' y (n + m)) {v : G →₀ R}
    (hv : v ∈ termsIn P) : f v ∈ termsIn P' := by
  classical
  have hf : f v = v.sum fun x p => p • f (single x 1) := by
    conv_lhs => rw [← v.sum_single, map_finsuppSum]
    exact Finsupp.sum_congr fun x _ => by rw [← map_smul, smul_single_one]
  rw [hf]
  refine Submodule.sum_mem _ fun x _ y k hk => ?_
  obtain ⟨n, hn, m, hm, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hk)
  exact h x n (hv x n hn) y m hm

/-- A generator has one term. -/
theorem single_mem_termsIn {P : G → (Fin 1 →₀ ℕ) → Prop} {x : G} (h : P x 0) :
    (single x 1 : G →₀ R) ∈ termsIn P := by
  classical
  intro y m hm
  rcases eq_or_ne x y with rfl | hne
  · rw [single_eq_same, MvPolynomial.support_one, Finset.mem_singleton] at hm
    exact hm ▸ h
  · simp [single_eq_of_ne' hne] at hm

/-- The elements of Maslov grading `d`. -/
def maslovPart (C : KnotComplex G) (d : ℤ) : Submodule (ZMod 2) (G →₀ R) :=
  termsIn fun y m => C.maslov y - 2 * (m 0 : ℤ) = d

/-- The elements of Alexander level at most `a`. -/
def alexanderPart (C : KnotComplex G) (a : ℤ) : Submodule (ZMod 2) (G →₀ R) :=
  termsIn fun y m => C.alexander y - (m 0 : ℤ) ≤ a

variable {C : KnotComplex G} {C' : KnotComplex G'} {c : ℤ} {f : (G →₀ R) →ₗ[R] (G' →₀ R)}

/-- A filtered map moves the Maslov grading. -/
theorem map_mem_maslovPart (hf : IsFilteredMap C C' c f) {d e : ℤ} (he : d + c = e)
    {v : G →₀ R} (hv : v ∈ maslovPart C d) : f v ∈ maslovPart C' e :=
  map_mem_termsIn (fun x n hn y m hm => by
    have := (hf x y m hm).1
    simp only [Finsupp.add_apply, Nat.cast_add]
    omega) hv

/-- A filtered map does not raise the Alexander level. -/
theorem map_mem_alexanderPart (hf : IsFilteredMap C C' c f) {a : ℤ} {v : G →₀ R}
    (hv : v ∈ alexanderPart C a) : f v ∈ alexanderPart C' a :=
  map_mem_termsIn (fun x n hn y m hm => by
    have := (hf x y m hm).2
    simp only [Finsupp.add_apply, Nat.cast_add]
    omega) hv

/-- **Maps over `F₂[U]`.** A map moves the Maslov grading by `c` and does not raise the Alexander
level exactly when it moves the elements of one grading to elements of one grading and is officially
filtered of degree zero for the decreasing filtrations by the negative of the Alexander level. -/
theorem isFilteredMap_iff : IsFilteredMap C C' c f ↔
    (∀ d, ∀ v ∈ maslovPart C d, f v ∈ maslovPart C' (d + c)) ∧
      (f.restrictScalars (ZMod 2)).IsFilteredOfDegree (fun i => alexanderPart C (-i))
        (fun i => alexanderPart C' (-i)) 0 := by
  refine ⟨fun hf => ⟨fun d v hv => map_mem_maslovPart hf rfl hv, fun i => ?_⟩, fun h x y m hm => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [add_zero]
    exact map_mem_alexanderPart hf hv
  · refine ⟨h.1 _ _ (single_mem_termsIn (by simp)) y m hm, ?_⟩
    have h2 := h.2 (-C.alexander x) ⟨single x 1, single_mem_termsIn (by simp), rfl⟩ y m hm
    simpa using h2

variable (C) in
/-- The differential lowers the Maslov grading by one. -/
theorem differential_mem_maslovPart {n m : ℤ} (h : n + 1 = m) (v : G →₀ R)
    (hv : v ∈ maslovPart C (c - n)) :
    C.differential.restrictScalars (ZMod 2) v ∈ maslovPart C (c - m) :=
  map_mem_maslovPart (isFilteredMap_differential C) (by omega) hv

/-- The cochain complex of vector spaces over the field with two elements whose elements of degree
`n` are the elements of the knot complex of Maslov grading `c - n`. -/
def maslovComplex (C : KnotComplex G) (c : ℤ) : CochainComplex (ModuleCat (ZMod 2)) ℤ where
  X n := ModuleCat.of (ZMod 2) (maslovPart C (c - n))
  d n m := if h : n + 1 = m then ModuleCat.ofHom
    ((C.differential.restrictScalars (ZMod 2)).restrict (differential_mem_maslovPart C h)) else 0
  shape n m h := dif_neg h
  d_comp_d' n m k h h' := by
    rw [dif_pos (show n + 1 = m from h), dif_pos (show m + 1 = k from h')]
    exact ModuleCat.hom_ext (LinearMap.ext fun v =>
      Subtype.ext (LinearMap.congr_fun C.differential_sq v.1))

/-- The filtration by the Alexander level: the elements of level at most `-i`. -/
def alexanderFiltration (C : KnotComplex G) (c i n : ℤ) :
    Submodule (ZMod 2) ((maslovComplex C c).X n) :=
  (alexanderPart C (-i)).comap (maslovPart C (c - n)).subtype

/-- **Chain maps.** A chain map over `F₂[U]` moves the Maslov grading by `c` and does not raise the
Alexander level exactly when it induces a map of the complexes of vector spaces that is officially
filtered of degree zero. -/
theorem isFilteredMap_iff_exists_hom (hf : f ∘ₗ C.differential = C'.differential ∘ₗ f) :
    IsFilteredMap C C' c f ↔ ∃ g : maslovComplex C 0 ⟶ maslovComplex C' c,
      (∀ n (v : maslovPart C (0 - n)), ((g.f n).hom v : maslovPart C' (c - n)).1 = f v.1) ∧
        g.IsFilteredOfDegree (alexanderFiltration C 0) (alexanderFiltration C' c) 0 := by
  refine ⟨fun h => ⟨{ f := fun n => ModuleCat.ofHom ((f.restrictScalars (ZMod 2)).restrict
      fun v hv => map_mem_maslovPart h (by omega) hv), comm' := fun n m hnm => ?_ },
      fun n v => rfl, fun i n v hv => ?_⟩, fun ⟨g, hg, h⟩ => ?_⟩
  · have hnm : n + 1 = m := hnm
    simp only [maslovComplex, dif_pos hnm]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hf v.1).symm)
  · have := map_mem_alexanderPart h hv
    rw [add_zero]
    exact this
  · intro x y m hm
    have hx : (single x 1 : G →₀ R) ∈ maslovPart C (0 - -C.maslov x) :=
      single_mem_termsIn (by simp)
    have h1 : f (single x 1) ∈ maslovPart C' (c - -C.maslov x) :=
      hg _ ⟨_, hx⟩ ▸ ((g.f (-C.maslov x)).hom ⟨_, hx⟩ : maslovPart C' (c - -C.maslov x)).2
    have h2 : f (single x 1) ∈ alexanderPart C' (-(-C.alexander x + 0)) :=
      hg _ ⟨_, hx⟩ ▸ h (-C.alexander x) (-C.maslov x) ⟨_, hx⟩ (single_mem_termsIn (by simp))
    have h1 := h1 y m hm
    have h2 := h2 y m hm
    omega

end Published3.Links.KnotFloer
