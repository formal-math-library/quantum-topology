import Canon.Lemmas.Homology.PageComparison
import Mathlib.Algebra.DirectSum.Module

/-!
# Bigraded filtered complexes in the form of Rasmussen's spectral sequence

Rasmussen's complex `C(n, D)` is one vector space with an endomorphism and, for every
homological degree `i` and quantum degree `j`, a decreasing filtration `F i j p` of the piece of
bidegree `(i, j)`. This file collects such data in a structure, with maps and isomorphisms, and
proves the general facts that compare the spectral sequences of two of them.

## Main definitions

* `KhovanovRozansky.Rasmussen.BFC`: a space with an endomorphism and subspaces `F i j p`;
  `BFC.Hom`, `BFC.Iso`: maps and isomorphisms.
* `BFC.page`, `BFC.Hom.pageMap`, `BFC.Hom.IsPageIso`: the terms `E_r^p` at a bidegree, the
  induced maps, and the property of being bijective on the page `r`.
* `BFC.E2Equiv`: the relation of being joined by a zigzag of maps that are isomorphisms on the
  page `2`; `BFC.PagesEquivFrom`: the pages are isomorphic from a given page on.

## Main statements

* `BFC.Iso.pagesEquivFrom`, `BFC.Iso.nonempty_homology_equiv`: an isomorphism gives isomorphic
  pages and isomorphic homology.
* `BFC.Hom.isPageIso_of_le`: a map that is an isomorphism on one page is one on all later pages.
* `BFC.E2Equiv.pagesEquivFrom`: the comparison theorem, for zigzags.
-/

namespace KhovanovRozansky.Rasmussen

/-- A bigraded filtered complex in the form of the statement: a space, an endomorphism and
subspaces `F i j p` (homological degree, quantum degree, filtration degree). -/
structure BFC (k : Type) [CommRing k] where
  /-- The underlying module. -/
  V : Type
  /-- The additive group structure of the underlying module. -/
  [addCommGroup : AddCommGroup V]
  /-- The module structure over the ground ring. -/
  [module : Module k V]
  /-- The differential. -/
  D : V →ₗ[k] V
  /-- The filtration of the piece of bidegree `(i, j)`. -/
  F : ℤ → ℤ → ℤ → Submodule k V

namespace BFC

variable {k : Type} [CommRing k]

instance (A : BFC k) : AddCommGroup A.V := A.addCommGroup

instance (A : BFC k) : Module k A.V := A.module

/-- A map of bigraded filtered complexes. -/
structure Hom (A B : BFC k) where
  /-- The underlying linear map. -/
  f : A.V →ₗ[k] B.V
  comm : f ∘ₗ A.D = B.D ∘ₗ f
  le : ∀ i j p, A.F i j p ≤ (B.F i j p).comap f

/-- An isomorphism of bigraded filtered complexes: the filtrations correspond. -/
structure Iso (A B : BFC k) where
  /-- The underlying linear equivalence. -/
  e : A.V ≃ₗ[k] B.V
  comm : e.toLinearMap ∘ₗ A.D = B.D ∘ₗ e.toLinearMap
  map_eq : ∀ i j p, (A.F i j p).map e.toLinearMap = B.F i j p

/-- The term `E_r^p` of a bigraded filtered complex at the bidegree `(i, j)`, as in the
statement. -/
abbrev page (A : BFC k) (r i j p : ℤ) : Type :=
  FilteredComplex.page A.D A.D (A.F (i - 1) j) (A.F i j) (A.F (i + 1) j) r p

/-- A map of bigraded filtered complexes maps the cycles `Z_r^p` into the cycles. -/
theorem Hom.map_cycles {A B : BFC k} (φ : Hom A B) (r i j p : ℤ) :
    FilteredComplex.cycles A.D (A.F i j) (A.F (i + 1) j) r p ≤
      (FilteredComplex.cycles B.D (B.F i j) (B.F (i + 1) j) r p).comap φ.f :=
  fun _ hz => FilteredComplex.map_mem_cycles φ.comm (fun q => φ.le _ j q) (fun q => φ.le _ j q) hz

/-- A map of bigraded filtered complexes maps the denominator of `E_r^p` into the
denominator. -/
theorem Hom.map_boundaries {A B : BFC k} (φ : Hom A B) (r i j p : ℤ) :
    FilteredComplex.boundaries A.D A.D (A.F (i - 1) j) (A.F i j) (A.F (i + 1) j) r p ≤
      (FilteredComplex.boundaries B.D B.D (B.F (i - 1) j) (B.F i j) (B.F (i + 1) j) r p).comap
        φ.f :=
  fun _ hz => FilteredComplex.map_mem_boundaries φ.comm φ.comm (fun q => φ.le _ j q)
    (fun q => φ.le _ j q) (fun q => φ.le _ j q) hz

/-- The map induced on the terms `E_r^p`. -/
def Hom.pageMap {A B : BFC k} (φ : Hom A B) (r i j p : ℤ) :
    A.page r i j p →ₗ[k] B.page r i j p :=
  Submodule.mapQ _ _ (φ.f.restrict (φ.map_cycles r i j p)) fun _ hz =>
    φ.map_boundaries r i j p hz

/-- A map of bigraded filtered complexes is an isomorphism on the page `r`. -/
def Hom.IsPageIso {A B : BFC k} (φ : Hom A B) (r : ℤ) : Prop :=
  ∀ i j p, Function.Bijective (φ.pageMap r i j p)

/-- The laws of a filtered complex: the differential squares to zero, the filtrations decrease
and the differential maps `F i j p` into `F (i + 1) j p`. -/
def IsComplex (A : BFC k) : Prop :=
  A.D ∘ₗ A.D = 0 ∧ (∀ i j p, A.F i j (p + 1) ≤ A.F i j p) ∧
    ∀ i j p, A.F i j p ≤ (A.F (i + 1) j p).comap A.D

/-- The homology in bidegree `(i, j)`, in the form of `Rasmussen.homology`. -/
abbrev homology (A : BFC k) (i j : ℤ) : Type :=
  ↥((⨆ p : ℤ, A.F i j p) ⊓ LinearMap.ker A.D) ⧸
    ((⨆ p : ℤ, A.F (i - 1) j p).map A.D).submoduleOf ((⨆ p : ℤ, A.F i j p) ⊓ LinearMap.ker A.D)

/-- Two bigraded filtered complexes are joined by a zigzag of maps of filtered complexes that
are isomorphisms on the page `2`. -/
inductive E2Equiv : BFC k → BFC k → Prop
  | refl (A : BFC k) : E2Equiv A A
  | hom {A B : BFC k} (φ : Hom A B) (hA : A.IsComplex) (hB : B.IsComplex)
      (h : φ.IsPageIso 2) : E2Equiv A B
  | symm {A B : BFC k} : E2Equiv A B → E2Equiv B A
  | trans {A B C : BFC k} : E2Equiv A B → E2Equiv B C → E2Equiv A C

/-- The pages of two bigraded filtered complexes are isomorphic from the page `r₀` on, in the
form of the last clause of the statement. -/
def PagesEquivFrom (A B : BFC k) (r₀ : ℤ) : Prop :=
  ∀ r : ℤ, r₀ ≤ r → ∀ i j : ℤ,
    Nonempty ((DirectSum ℤ fun p => A.page r i j p) ≃ₗ[k] DirectSum ℤ fun p => B.page r i j p)

/-- The map induced on the terms `E_r^p` is the map between the terms of the spectral sequences
of the two filtered differential modules. -/
theorem Hom.pageMap_eq {A B : BFC k} (φ : Hom A B) (r i j p : ℤ) :
    φ.pageMap r i j p = FilteredComplex.pageMap A.D A.D B.D B.D (A.F (i - 1) j) (A.F i j)
      (A.F (i + 1) j) (B.F (i - 1) j) (B.F i j) (B.F (i + 1) j) φ.f φ.f φ.f φ.comm φ.comm
      (fun q => φ.le _ j q) (fun q => φ.le _ j q) (fun q => φ.le _ j q) r p := rfl

/-- A map of filtered complexes that is an isomorphism on the page `r` is an isomorphism on every
later page. -/
theorem Hom.isPageIso_of_le {A B : BFC k} (φ : Hom A B) (hA : A.IsComplex) (hB : B.IsComplex)
    {r : ℤ} (h : φ.IsPageIso r) {s : ℤ} (hs : r ≤ s) : φ.IsPageIso s := by
  intro i j p
  rw [Hom.pageMap_eq]
  exact FilteredComplex.pageMap_bijective_of_le A.D B.D (fun i => A.F i j) (fun i => B.F i j) φ.f
    hA.1 hB.1 φ.comm (fun i => antitone_int_of_succ_le fun p => hA.2.1 i j p)
    (fun i => antitone_int_of_succ_le fun p => hB.2.1 i j p) (fun i q => φ.le i j q) r
    (fun i p => h i j p) s hs i p

/-- A map of filtered complexes that is an isomorphism on the page `r` gives isomorphic pages. -/
theorem Hom.IsPageIso.nonempty_directSum_page_equiv {A B : BFC k} {φ : Hom A B} {r : ℤ}
    (h : φ.IsPageIso r) (i j : ℤ) :
    Nonempty ((DirectSum ℤ fun p => A.page r i j p) ≃ₗ[k] DirectSum ℤ fun p => B.page r i j p) :=
  ⟨DFinsupp.mapRange.linearEquiv fun p => LinearEquiv.ofBijective (φ.pageMap r i j p) (h i j p)⟩

/-- The map of bigraded filtered complexes underlying an isomorphism. -/
def Iso.toHom {A B : BFC k} (e : Iso A B) : Hom A B where
  f := e.e.toLinearMap
  comm := e.comm
  le i j p := by
    rw [← e.map_eq i j p]
    exact Submodule.le_comap_map _ _

/-- The inverse of an isomorphism of bigraded filtered complexes. -/
def Iso.symm {A B : BFC k} (e : Iso A B) : Iso B A where
  e := e.e.symm
  comm := by
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun e.comm (e.e.symm x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
    rw [← h, LinearEquiv.symm_apply_apply]
  map_eq i j p := by
    rw [← e.map_eq i j p, ← Submodule.map_comp]
    simp

/-- An isomorphism of bigraded filtered complexes is an isomorphism on every page. -/
theorem Iso.isPageIso {A B : BFC k} (e : Iso A B) (r : ℤ) : e.toHom.IsPageIso r := by
  intro i j p
  rw [Hom.pageMap_eq]
  refine ⟨?_, ?_⟩
  · rw [FilteredComplex.pageMap_injective_iff]
    intro y _ hy
    have h := e.symm.toHom.map_boundaries r i j p hy
    simpa [Iso.toHom, Iso.symm] using h
  · rw [FilteredComplex.pageMap_surjective_iff]
    intro y' hy'
    refine ⟨e.e.symm y', e.symm.toHom.map_cycles r i j p hy', ?_⟩
    simp [Iso.toHom]

/-- An isomorphism of bigraded filtered complexes gives isomorphic pages, from any
page on. -/
theorem Iso.pagesEquivFrom {A B : BFC k} (e : Iso A B) (r₀ : ℤ) : PagesEquivFrom A B r₀ :=
  fun r _ i j => (e.isPageIso r).nonempty_directSum_page_equiv i j

/-- An isomorphism of bigraded filtered complexes gives isomorphic homology. -/
theorem Iso.nonempty_homology_equiv {A B : BFC k} (e : Iso A B) (i j : ℤ) :
    Nonempty (A.homology i j ≃ₗ[k] B.homology i j) := by
  have hker : (LinearMap.ker A.D).map e.e.toLinearMap = LinearMap.ker B.D := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h := LinearMap.congr_fun e.comm a
      simp only [LinearMap.comp_apply] at h
      refine LinearMap.mem_ker.mpr ?_
      rw [← h, LinearMap.mem_ker.mp ha, map_zero]
    · intro hx
      refine ⟨e.e.symm x, LinearMap.mem_ker.mpr ?_, by simp⟩
      have h := LinearMap.congr_fun e.symm.comm x
      simp only [LinearMap.comp_apply] at h
      exact h.symm.trans (by rw [LinearMap.mem_ker.mp hx, map_zero])
  have hsup : ∀ i, (⨆ p : ℤ, A.F i j p).map e.e.toLinearMap = ⨆ p : ℤ, B.F i j p := by
    intro i
    rw [Submodule.map_iSup]
    exact iSup_congr fun p => e.map_eq i j p
  have hcyc : ((⨆ p : ℤ, A.F i j p) ⊓ LinearMap.ker A.D).map e.e.toLinearMap =
      (⨆ p : ℤ, B.F i j p) ⊓ LinearMap.ker B.D := by
    rw [Submodule.map_inf _ e.e.injective, hsup, hker]
  have hbd : ((⨆ p : ℤ, A.F (i - 1) j p).map A.D).map e.e.toLinearMap =
      (⨆ p : ℤ, B.F (i - 1) j p).map B.D := by
    rw [← Submodule.map_comp, e.comm, Submodule.map_comp, hsup]
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofSubmodules e.e _ _ hcyc) ?_⟩
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨a, ha⟩, ha', h⟩
    have hx' : e.e a = x := congrArg Subtype.val h
    change x ∈ (⨆ p : ℤ, B.F (i - 1) j p).map B.D
    rw [← hbd, ← hx']
    exact Submodule.mem_map_of_mem ha'
  · intro hx'
    change x ∈ (⨆ p : ℤ, B.F (i - 1) j p).map B.D at hx'
    rw [← hbd] at hx'
    obtain ⟨a, ha, rfl⟩ := hx'
    have ha' : a ∈ (⨆ p : ℤ, A.F i j p) ⊓ LinearMap.ker A.D := by
      rw [← hcyc] at hx
      obtain ⟨a', ha', h⟩ := hx
      rw [e.e.injective h] at ha'
      exact ha'
    exact ⟨⟨a, ha'⟩, ha, rfl⟩

/-- **The comparison theorem.** Two bigraded filtered complexes joined by a zigzag of maps that
are isomorphisms on the page `2` have isomorphic pages from the second on. -/
theorem E2Equiv.pagesEquivFrom {A B : BFC k} (h : E2Equiv A B) : PagesEquivFrom A B 2 := by
  induction h with
  | refl A => exact fun r _ i j => ⟨LinearEquiv.refl _ _⟩
  | hom φ hA hB h =>
    exact fun r hr i j => (φ.isPageIso_of_le hA hB h hr).nonempty_directSum_page_equiv i j
  | symm _ ih => exact fun r hr i j => ⟨(ih r hr i j).some.symm⟩
  | trans _ _ ih₁ ih₂ => exact fun r hr i j => ⟨(ih₁ r hr i j).some.trans (ih₂ r hr i j).some⟩

end BFC

end KhovanovRozansky.Rasmussen
