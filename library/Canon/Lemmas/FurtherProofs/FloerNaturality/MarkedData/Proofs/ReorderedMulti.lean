/-
A multi-diagram with its families numbered anew and their circles in another order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CircleOrder
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families

/-!
# Reordered multi-diagrams

Families of circles on the surface of a multi-diagram that are its families, with the circles in
another order and other parametrisations, form a multi-diagram with the same data.  Regular paths,
regular families over the triangle and top generators are the same, and so are the products with a
top generator in a corner.

## Main definitions

* `FurtherProofs.FloerNaturality.AreFamilies.reorderedData`: the data.
* `FurtherProofs.FloerNaturality.AreFamilies.reorderedPoint`: the generators.

## Main results

* `FurtherProofs.FloerNaturality.AreFamilies.isRegularPath_reorderedData`: regular paths.
* `FurtherProofs.FloerNaturality.AreFamilies.isUpperMap_reorderedData`,
  `FurtherProofs.FloerNaturality.AreFamilies.isLowerMap_reorderedData`: the triangle maps.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.BorderedUniqueness
open FurtherTheory.FloerNaturality.Associativity (triangles rightProduct leftProduct)
open FloerAnalysis.FlavourLevels (restrictCoeff)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N N₁ : ℕ} {M : MultiDiagram N₁} {a b : Fin N₁} {hab : a ≠ b}
  {c : Fin N → Fin M.d → Circle → M.Surface} (h : AreFamilies (M.pair a b hab) c)
  {ι : Fin N → Fin N₁} (hι : Surjective ι) {π : Fin N → Equiv.Perm (Fin M.d)}
  (hπ : ∀ i k, range (c i k) = range (M.curve (ι i) (π i k)))

/-- The data of a multi-diagram for its families in another order. -/
def AreFamilies.reorderedData (Δ : MultiAnalyticData M) : MultiAnalyticData h.multi where
  marked := Δ.marked
  nearDiagonal := Δ.nearDiagonal
  metric := Δ.metric
  exists_isNearlySymmetric := Δ.exists_isNearlySymmetric.imp fun _ hJ i j =>
    isNearlySymmetric_of_perm (hπ i) (hπ j) (hJ (ι i) (ι j))
  meetsEveryRegion := by
    have hU : ⋃ i, ⋃ k, range (c i k) = ⋃ i, ⋃ k, range (M.curve i k) := by
      simp only [hπ]
      rw [← hι.iUnion_comp fun i => ⋃ k, range (M.curve i k)]
      exact iUnion_congr fun i => (π i).surjective.iUnion_comp fun k => range (M.curve (ι i) k)
    show ∀ q ∉ ⋃ i, ⋃ k, range (c i k), ∃ z ∈ Δ.marked,
      z ∈ connectedComponentIn (⋃ i, ⋃ k, range (c i k))ᶜ q
    rw [hU]
    exact Δ.meetsEveryRegion
  w_mem := Δ.w_mem
  disjoint_closure i := by
    rw [show torus (range ∘ c i) = torus (range ∘ M.curve (ι i)) from torus_eq_of_perm (hπ i)]
    exact Δ.disjoint_closure (ι i)

/-- The generators are the same. -/
def AreFamilies.reorderedPoint (i j : Fin N) :
    M.Generator (ι i) (ι j) ≃ h.multi.Generator i j :=
  Equiv.setCongr (congrArg₂ (· ∩ ·) (torus_eq_of_perm (hπ i)).symm (torus_eq_of_perm (hπ j)).symm)

variable {Δ : MultiAnalyticData M} {p : ℝ≥0∞} [Fact (1 ≤ p)] {i j l : Fin N}

/-- Regular discs are regular for the circles in another order. -/
theorem AreFamilies.hasRegularDiscs_reorderedData {hij : i ≠ j} {hij' : ι i ≠ ι j} {P : M.PathOn}
    (hP : Δ.HasRegularDiscs p (ι i) (ι j) hij' P) :
    (h.reorderedData hι hπ Δ).HasRegularDiscs p i j hij P := by
  have hT : ∀ i, torus (range ∘ c i) = torus (range ∘ M.curve (ι i)) := fun i =>
    torus_eq_of_perm (hπ i)
  intro hP' x y u hu hne
  have hx : ∀ x ∈ torus (range ∘ c i) ∩ torus (range ∘ c j),
      x ∈ torus (range ∘ M.curve (ι i)) ∩ torus (range ∘ M.curve (ι j)) := fun x hx => by
    rwa [← hT, ← hT]
  refine isRegularDisc_congr (hT i).symm (hT j).symm (hP hP' ⟨x.1, hx x.1 x.2⟩ ⟨y.1, hx y.1 y.2⟩ u
    ⟨?_, hu.2⟩ hne)
  show IsWhitneyDisk (torus (range ∘ M.curve (ι i))) (torus (range ∘ M.curve (ι j))) x.1 y.1 u
  rw [← hT, ← hT]
  exact hu.1

/-- **Regular paths are regular for the circles in another order.** -/
theorem AreFamilies.isRegularPath_reorderedData {hij : i ≠ j} {hij' : ι i ≠ ι j} {P : M.PathOn}
    (hP : Δ.IsRegularPath p (ι i) (ι j) hij' P) :
    (h.reorderedData hι hπ Δ).IsRegularPath p i j hij P :=
  ⟨hP.path, h.hasRegularDiscs_reorderedData hι hπ hP.regular,
    h.hasRegularDiscs_reorderedData hι hπ hP.regular_reverse⟩

variable {J : Fin N₁ → Fin N₁ → M.PathOn} {K : M.FamilyOn}

/-- Regular families over the triangle are regular for the circles in another order. -/
theorem AreFamilies.isRegularFamily_reorderedData
    (hK : Δ.IsRegularFamily p J (ι i) (ι j) (ι l) K) :
    (h.reorderedData hι hπ Δ).IsRegularFamily p (fun a b => J (ι a) (ι b)) i j l K :=
  ⟨hasRegularTriangles_of_perm (hπ i) (hπ j) (hπ l) hK.1, hK.2.imp fun _ hT =>
    ⟨hT.1, isTriangleFamily_of_perm (hπ i) (hπ j) (hπ l) hT.2⟩⟩

/-- The numbers of triangles are the same. -/
theorem AreFamilies.triangles_reorderedPoint (m : Fin M.k) (K : M.FamilyOn)
    (x : M.Generator (ι i) (ι j)) (y : M.Generator (ι j) (ι l)) (v : M.Generator (ι i) (ι l))
    (n : ℤ) : triangles (D := h.multi) m K (h.reorderedPoint hπ i j x) (h.reorderedPoint hπ j l y)
      (h.reorderedPoint hπ i l v) n = triangles m K x y v n :=
  triangleLevelCount_of_perm (hπ i) (hπ j) (hπ l) (M.w m) K x.1 y.1 v.1 n

/-- Products with a chain at the second vertex are the same. -/
theorem AreFamilies.rightProduct_reorderedPoint (m : Fin M.k)
    (θ : M.Generator (ι j) (ι l) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (x : M.Generator (ι i) (ι j))
    (v : M.Generator (ι i) (ι l)) (n : ℤ) :
    rightProduct (D := h.multi) m K (relabel (ZMod 2) _ (h.reorderedPoint hπ j l) θ)
      (h.reorderedPoint hπ i j x) (h.reorderedPoint hπ i l v) n = rightProduct m K θ x v n :=
  (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
    (Finsupp.sum_congr fun y _ => congrArg (_ * ·)
      (h.triangles_reorderedPoint hπ m K x y.1 v _))

/-- Products with a chain at the first vertex are the same. -/
theorem AreFamilies.leftProduct_reorderedPoint (m : Fin M.k)
    (θ : M.Generator (ι i) (ι j) × ↥(Iic (0 : ℤ)) →₀ ZMod 2) (y : M.Generator (ι j) (ι l))
    (v : M.Generator (ι i) (ι l)) (n : ℤ) :
    leftProduct (D := h.multi) m K (relabel (ZMod 2) _ (h.reorderedPoint hπ i j) θ)
      (h.reorderedPoint hπ j l y) (h.reorderedPoint hπ i l v) n = leftProduct m K θ y v n :=
  (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
    (Finsupp.sum_congr fun x _ => congrArg (_ * ·)
      (h.triangles_reorderedPoint hπ m K x.1 y v _))

variable [Fact (1 ≤ (3 : ℝ≥0∞))] (hij : i ≠ j) (hjl : j ≠ l) {m : Fin M.k} (f : Flavour)
  (hK : Δ.IsRegularFamily 3 J (ι i) (ι j) (ι l) K)

include hij hjl hK

/-- **A regular family and a top generator at the second vertex** give a triangle map for the
circles in another order. -/
theorem AreFamilies.isUpperMap_reorderedData {hjl' : ι j ≠ ι l}
    {θ : M.Generator (ι j) (ι l) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ M.curve (ι j)) (range ∘ M.curve (ι l)) (M.w m) (J (ι j) (ι l)) θ)
    (hQ : Δ.IsRegularPath 3 (ι j) (ι l) hjl' (J (ι j) (ι l))) {S₁ : Set (h.multi.Generator i j)}
    {S₃ : Set (h.multi.Generator i l)} :
    IsUpperMap (h.reorderedData hι hπ Δ) m f hjl (J (ι i) (ι j)) (J (ι i) (ι l)) (levelMap
      (restrictCoeff (rightProduct (D := h.multi) m K
        (relabel (ZMod 2) _ (h.reorderedPoint hπ j l) θ)) S₁ S₃) f.levels) :=
  have ht : IsTopGenerator (range ∘ h.multi.curve j) (range ∘ h.multi.curve l) (h.multi.w m)
      (J (ι j) (ι l)) (relabel (ZMod 2) _ (h.reorderedPoint hπ j l) θ) :=
    isTopGenerator_of_perm (hπ j) (hπ l) (h.reorderedPoint hπ j l) (fun _ => rfl) hθ
  isUpperMap_rightProduct (D := h.multi) (m := m) (f := f) (S₁ := S₁) (S₃ := S₃) hij hjl
    (J := fun a b => J (ι a) (ι b)) (h.isRegularFamily_reorderedData hι hπ hK) ht
    (h.isRegularPath_reorderedData hι hπ hQ)

/-- **A regular family and a top generator at the first vertex** give a triangle map for the circles
in another order. -/
theorem AreFamilies.isLowerMap_reorderedData {hij' : ι i ≠ ι j}
    {θ : M.Generator (ι i) (ι j) × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ M.curve (ι i)) (range ∘ M.curve (ι j)) (M.w m) (J (ι i) (ι j)) θ)
    (hP : Δ.IsRegularPath 3 (ι i) (ι j) hij' (J (ι i) (ι j))) {S₂ : Set (h.multi.Generator j l)}
    {S₃ : Set (h.multi.Generator i l)} :
    IsLowerMap (h.reorderedData hι hπ Δ) m f hij (J (ι j) (ι l)) (J (ι i) (ι l)) (levelMap
      (restrictCoeff (leftProduct (D := h.multi) m K
        (relabel (ZMod 2) _ (h.reorderedPoint hπ i j) θ)) S₂ S₃) f.levels) :=
  have ht : IsTopGenerator (range ∘ h.multi.curve i) (range ∘ h.multi.curve j) (h.multi.w m)
      (J (ι i) (ι j)) (relabel (ZMod 2) _ (h.reorderedPoint hπ i j) θ) :=
    isTopGenerator_of_perm (hπ i) (hπ j) (h.reorderedPoint hπ i j) (fun _ => rfl) hθ
  isLowerMap_leftProduct (D := h.multi) (m := m) (f := f) (S₂ := S₂) (S₃ := S₃) hij hjl
    (J := fun a b => J (ι a) (ι b)) (h.isRegularFamily_reorderedData hι hπ hK) ht
    (h.isRegularPath_reorderedData hι hπ hP)

end FurtherProofs.FloerNaturality
