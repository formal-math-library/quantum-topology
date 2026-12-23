/-
Counts of triangles between sets of generators are products.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.LowTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.ChangedCorner
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.ProductHomotopies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct

/-!
# Counts of triangles as products

Between sets of generators with antichains of domains the counts of triangles of regular families
are products for the differentials of the three pairs, homotopic for any two families with the same
paths at the vertices.

## Main definitions

* `FurtherProofs.FloerNaturality.IsDiscSetting`: a set of generators.
* `FurtherProofs.FloerNaturality.IsProductSetting`: the sets of generators at three corners.
* `FurtherProofs.FloerNaturality.trianglePaths`: three paths at the vertices.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.productBoundary_eq_zero`: the product.
* `FurtherProofs.FloerNaturality.IsTriangleCount.exists_homotopy`: two families.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles HasFlavour)
open FurtherTheory.TriangleEdges (convolve_triangleLevelCount)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed
  restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The set of generators is closed under classes of discs, with an antichain of domains, a strong
one for a flavour with negative levels. -/
structure IsDiscSetting (E : PointedDiagram) (f : Flavour) (S : Set E.Generator) : Prop where
  /-- The set is closed. -/
  closed : IsClassClosed E S
  /-- The domains of discs. -/
  antichain : HasDomainAntichain E S
  /-- The domains of discs for a flavour with negative levels. -/
  strong : (-1 : ℤ) ∈ f.levels → HasStrongDomainAntichain E S

/-- There are antichains of domains for the discs and triangles between the sets of generators at
the three corners.  For a flavour with negative levels the non-negative classes of triangles of one
index have finitely many multiplicities. -/
structure IsProductSetting (D : MultiDiagram N) (m : Fin D.k) (f₁ f₂ f : Flavour)
    (S₁ : Set (D.Generator i j)) (S₂ : Set (D.Generator j l)) (S₃ : Set (D.Generator i l)) :
    Prop where
  /-- The families are different. -/
  ne : i ≠ j ∧ j ≠ l ∧ i ≠ l
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The discs at the first vertex. -/
  fst : IsDiscSetting (D.pair i j ne.1) f₁ S₁
  /-- The discs at the second vertex. -/
  snd : IsDiscSetting (D.pair j l ne.2.1) f₂ S₂
  /-- The discs at the top vertex. -/
  top : IsDiscSetting (D.pair i l ne.2.2) f S₃
  /-- The domains of triangles. -/
  triangles : ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃, HasTriangleAntichain ∅ x y v
  /-- The multiplicities of triangles. -/
  finite : (-1 : ℤ) ∈ f.levels → ∀ μ, ∀ x ∈ S₁, ∀ y ∈ S₂, ∀ v ∈ S₃, {n | ∃ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
    IsTriangleMultiplicity (D.w m) ψ n ∧
    ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}.Finite

/-- The paths `P`, `Q` and `R` at the vertices of a triangle with the families `i`, `j` and `l`. -/
def trianglePaths (i l : Fin N) (P Q R : D.PathOn) : Fin N → Fin N → D.PathOn :=
  fun a b => if a = i then if b = l then R else P else Q

theorem trianglePaths_fst (P Q R : D.PathOn) (hjl : j ≠ l) : trianglePaths i l P Q R i j = P := by
  simp [trianglePaths, hjl]

theorem trianglePaths_snd (P Q R : D.PathOn) (hij : i ≠ j) : trianglePaths i l P Q R j l = Q := by
  simp [trianglePaths, hij.symm]

@[simp]
theorem trianglePaths_top (P Q R : D.PathOn) : trianglePaths i l P Q R i l = R := by
  simp [trianglePaths]

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin D.k} {f₁ f₂ f : Flavour}
  {J : Fin N → Fin N → D.PathOn} {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)}
  {S₃ : Set (D.Generator i l)}
  {c c' : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
  (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)

include H

/-- The counts act in the flavour. -/
theorem IsTriangleCount.hasProductFlavour (hc : IsTriangleCount Δ p m J S₁ S₂ S₃ c) :
    HasProductFlavour f fun (x : S₁) (y : S₂) (v : S₃) => c x y v := by
  have key : ∀ (x : S₁) (y : S₂) (v : S₃) n, c x y v n ≠ 0 → ∃ ψ : D.TriClass x.1 y.1 v.1,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k := by
    intro x y v n hne
    obtain ⟨K, ⟨-, T, -, hK⟩, he⟩ := hc n.toNat
    rw [← he x x.2 y y.2 v v.2 n (Int.self_le_toNat n)] at hne
    exact exists_class_of_triangles_ne_zero hK hne
  refine ⟨fun q v n hn => ?_, fun hm q v => (H.finite hm 0 q.1 q.1.2 q.2 q.2.2 v v.2).subset
    fun n hn => key q.1 q.2 v n hn⟩
  by_contra hne
  obtain ⟨ψ, -, hψ, h0⟩ := key q.1 q.2 v n hne
  exact hn.not_ge (h0 _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) n hψ)

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hJij : Δ.IsRegularPath p i j H.ne.1 (J i j))
  (hJjl : Δ.IsRegularPath p j l H.ne.2.1 (J j l)) (hJil : Δ.IsRegularPath p i l H.ne.2.2 (J i l))

include hp hp' hJij hJjl hJil

/-- **Counts of triangles are a product** for the counts of discs at the vertices. -/
theorem IsTriangleCount.productBoundary_eq_zero (hc : IsTriangleCount Δ p m J S₁ S₂ S₃ c) (x : S₁)
    (y : S₂) (v : S₃) (n : ℤ) :
    productBoundary (restrictCoeff (discs m (J i j)) S₁ S₁) (restrictCoeff (discs m (J j l)) S₂ S₂)
      (restrictCoeff (discs m (J i l)) S₃ S₃) (fun (x : S₁) (y : S₂) (v : S₃) => c x y v) x y v n =
        0 := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  obtain ⟨K, hK, he⟩ := hc n.toNat
  have h := convolve_triangleLevelCount Δ hij hjl hil hp hp' hJij hJjl hJil hK H.one m
    (FurtherTheory.TriangleLevels.levelEndsAt_of_antichain Δ hij hjl hil hp hp' hJij hJjl hJil hK
      H.one m H.fst.antichain H.fst.closed H.snd.antichain H.snd.closed H.top.antichain H.top.closed
      H.triangles x.2 y.2 v.2) n
  refine (productBoundary_restrict (respectsBlock_discs hij H.fst.closed m (J i j))
    (respectsBlock_discs hjl H.snd.closed m (J j l))
    (respectsBlock_discs hil H.top.closed m (J i l)) (fun x hx y hy v hv k hk =>
      he x hx y hy v hv k (hk.trans (Int.self_le_toNat n))) x y v).trans ?_
  exact (congrArg (· + _) h).trans (CharTwo.add_self_eq_zero _)

/-- **Counts of triangles are homotopic products** when the paths at the vertices are the same. -/
theorem IsTriangleCount.exists_homotopy (hc : IsTriangleCount Δ p m J S₁ S₂ S₃ c)
    (hc' : IsTriangleCount Δ p m J S₁ S₂ S₃ c') :
    ∃ h : S₁ → S₂ → S₃ → ℤ → ZMod 2, HasProductFlavour f h ∧ ∀ (x : S₁) (y : S₂) (v : S₃) n,
      c x y v n + c' x y v n + productBoundary (restrictCoeff (discs m (J i j)) S₁ S₁)
        (restrictCoeff (discs m (J j l)) S₂ S₂) (restrictCoeff (discs m (J i l)) S₃ S₃) h x y v n =
          0 := by
  obtain ⟨hij, hjl, hil⟩ := H.ne
  obtain ⟨h, hh⟩ := hc.exists_isNullHomotopy hc' hp hp' H.one hij hjl hil hJij hJjl hJil
    H.fst.antichain H.fst.closed H.snd.antichain H.snd.closed H.top.antichain H.top.closed
    H.triangles
  refine ⟨fun x y v => h x y v, ⟨fun q v n hn => ?_, fun hm q v => (H.finite hm (-1) q.1 q.1.2 q.2
    q.2.2 v v.2).subset fun n hn => hh.exists_class q.1.1 q.2.1 v.1 n hn⟩, fun x y v n => ?_⟩
  · by_contra hne
    obtain ⟨ψ, -, hψ, h0⟩ := hh.exists_class q.1.1 q.2.1 v.1 n hne
    exact hn.not_ge (h0 _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) n hψ)
  · rw [productBoundary_restrict (respectsBlock_discs hij H.fst.closed m _)
      (respectsBlock_discs hjl H.snd.closed m _) (respectsBlock_discs hil H.top.closed m _)
      (fun _ _ _ _ _ _ _ _ => rfl), add_comm]
    exact hh.equation x x.2 y y.2 v v.2 n

end FurtherProofs.FloerNaturality
