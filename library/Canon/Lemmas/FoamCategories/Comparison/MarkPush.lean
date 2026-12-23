/-
Factors of webs whose marks are identified.
-/
import Canon.Lemmas.FoamCategories.Comparison.FactorMap

/-!
# Identifying marks

A map of marks that keeps colours renames the variables.  It carries the factor of a web at given
marks to the factor at their images.

* `FoamCat.ColouredKR.pushHom`: the renaming.
* `FoamCat.ColouredKR.Corners.push`, `FoamCat.ColouredKR.Arc.push`: crossings and arcs at the
  images.
* `FoamCat.ColouredKR.Arc.factor_map`, `FoamCat.ColouredKR.Factor.ofCrossing_map`: their factors.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k : Type} [CommRing k] {B P Q : Type} {col : B → ℕ} {colP : P → ℕ} {colQ : Q → ℕ}
  (π : P → Q) (hπ : ∀ p, colQ (π p) = colP p)

/-- The variable at the image of a mark. -/
def pushVar (v : Σ p, Fin (colP p)) : Σ q, Fin (colQ q) :=
  ⟨π v.1, Fin.cast (hπ v.1).symm v.2⟩

variable (k) in
/-- The renaming of the variables along a map of marks. -/
noncomputable def pushHom :
    MvPolynomial (Σ p, Fin (colP p)) k →ₐ[k] MvPolynomial (Σ q, Fin (colQ q)) k :=
  rename (pushVar π hπ)

/-- Renaming keeps degrees. -/
theorem isWeightedHomogeneous_pushHom {p : MvPolynomial (Σ p, Fin (colP p)) k} {j : ℤ}
    (hp : IsWeightedHomogeneous MarkedWeb.varDegree p j) :
    IsWeightedHomogeneous MarkedWeb.varDegree (pushHom k π hπ p) j := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ p d hd
  rw [← hp hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun v _ => rfl

/-- The boundary at the images of the marks. -/
theorem boundaryAt_push (φ : B → P) (hφ : ∀ b, colP (φ b) = col b)
    (p : MvPolynomial (Σ b, Fin (col b)) k) :
    boundaryAt k (π ∘ φ) (fun b => (hπ _).trans (hφ b)) p =
      pushHom k π hπ (boundaryAt k φ hφ p) := by
  rw [boundaryAt, boundaryAt, pushHom, rename_rename]
  rfl

/-- The expansion at the images of the marks. -/
theorem expand_push (W : MarkedWeb B col) (φ : B → P) (hφ : ∀ b, colP (φ b) = col b)
    (x : W.Space k) :
    expand W (π ∘ φ) (fun b => (hπ _).trans (hφ b)) x =
      (expand W φ hφ x).mapRange (pushHom k π hπ) (map_zero _) := by
  classical
  rw [expand, expand, Finsupp.sum, Finsupp.sum]
  refine Eq.trans ?_
    (map_sum (Finsupp.mapRange.addMonoidHom (AddMonoidHomClass.toAddMonoidHom (pushHom k π hπ)))
      _ _).symm
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finsupp.mapRange.addMonoidHom_apply, ← Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
  exact congrArg (Finsupp.mapDomain _) (Finsupp.ext fun μ => boundaryAt_push π hπ φ hφ _)

/-- The factor of a web at the images of the marks. -/
theorem Factor.ofWeb_map (N : ℕ) (W : MarkedWeb B col) (φ : B → P)
    (hφ : ∀ b, colP (φ b) = col b) :
    (Factor.ofWeb k N W φ hφ).map (pushHom k π hπ).toRingHom =
      Factor.ofWeb k N W (π ∘ φ) fun b => (hπ _).trans (hφ b) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun g => ?_))
  exact Prod.ext rfl (Prod.ext (expand_push π hπ W φ hφ _).symm
    (Finsupp.mapRange_zero (hf := map_zero _)))

/-- An arc at the images of its marks. -/
def Arc.push (A : Arc colP) : Arc colQ :=
  ⟨(π A.1.1, π A.1.2), by rw [hπ, hπ]; exact A.2⟩

/-- The factor of an arc at the images of its marks. -/
theorem Arc.factor_map (N : ℕ) (A : Arc colP) :
    (A.factor k N).map (pushHom k π hπ).toRingHom = (A.push π hπ).factor k N := by
  rw [Arc.factor, Factor.ofWeb_map, Arc.factor]
  have key : ∀ {c c' : ℕ}, c = c' → ∀ (φ φ' : Fin 2 → Q) (h : ∀ b, colQ (φ b) = c)
      (h' : ∀ b, colQ (φ' b) = c'), φ = φ' →
      Factor.ofWeb k N (arcWeb c) φ h = Factor.ofWeb k N (arcWeb c') φ' h' := by
    rintro c _ rfl φ _ h h' rfl
    rfl
  exact key (hπ A.1.1).symm _ _ _ _ (funext fun b => by fin_cases b <;> rfl)

/-- A crossing at the images of its marks. -/
def Corners.push (C : Corners colP) : Corners colQ :=
  ⟨C.1, C.2.1, C.2.2.1, π ∘ C.2.2.2.1, fun j => (hπ _).trans (C.2.2.2.2 j)⟩

/-- The factor of a crossing at the images of its marks. -/
theorem Factor.ofCrossing_map (N a b : ℕ) (positive : Bool)
    (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (φ : Fin 4 → P) (hφ : ∀ i, colP (φ i) = cornerColour a b i) :
    (Factor.ofCrossing N a b positive χ φ hφ).map (pushHom k π hπ).toRingHom =
      Factor.ofCrossing N a b positive χ (π ∘ φ) fun i => (hπ _).trans (hφ i) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun g => Prod.ext rfl (Prod.ext ?_ ?_)))
  · simp only [Factor.map, Factor.ofCrossing, Factor.d]
    rw [expand_push, Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
    rfl
  · simp only [Factor.map, Factor.ofCrossing, Factor.δ]
    refine (map_sum (Finsupp.mapRange.addMonoidHom
      (AddMonoidHomClass.toAddMonoidHom (pushHom k π hπ).toRingHom)) _ _).trans ?_
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [apply_ite (Finsupp.mapRange.addMonoidHom _), map_zero]
    refine if_congr Iff.rfl ?_ rfl
    rw [expand_push, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)]
    rfl

end FoamCat.ColouredKR
