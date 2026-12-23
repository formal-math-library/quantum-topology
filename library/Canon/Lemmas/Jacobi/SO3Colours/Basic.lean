/-
The weight system of the cross product with a representation at every site.
-/
import Canon.Lemmas.Jacobi.TensorColours.Basic

/-!
# The weight system of the cross product with one representation for every component

Three matrices at every site whose commutators are given by the alternating tensor give a linear
functional on the diagrams on intervals and circles: the state sum of the tensor times, for every
site, the trace of the product of the matrices met along it.  On chord diagrams on circles it is
the sum over the states of the products of the traces along the circles, so it respects the
four-term relations.

## Main definitions

* `Jacobi.IsSpinFamily X`: the commutators are those of the cross product.
* `Jacobi.colouredWeight`: the functional on diagrams on intervals and circles.
* `Jacobi.colouredChordWeight`: the functional on chord diagrams on circles.

## Main results

* `Jacobi.colouredChordWeight_of`: the state sum on a Gauss code.
-/

noncomputable section

namespace Jacobi

open Finset ChordDiagram

variable {K : Type*} [CommRing K] {S : Type} [Fintype S] {d : S → ℕ}

/-- The commutators of the three matrices at every site are given by the alternating tensor. -/
def IsSpinFamily (X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K) : Prop :=
  ∀ s a b, ∑ e, epsilon K e b a • X s e = X s a * X s b - X s b * X s a

/-- The factor of a site: the trace of the product of the matrices met along it. -/
def traceFactor (X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K) (s : S)
    (l : List (Fin 3)) : K :=
  Matrix.trace (l.map (X s)).prod

variable {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K}

omit [Fintype S] in
/-- The factor of a site on an interval or a circle respects the placement of the legs. -/
theorem traceFactor_sameLegs {κ : S → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (s : S) (l l' : List (Fin 3))
    (h : (κ s).SameLegs l l') : traceFactor X s l = traceFactor X s l' :=
  tensorTrace_sameLegs (J := fun s => Fin (d s)) hκ s l l' h

omit [Fintype S] in
/-- The factor of a site turns the exchange of two neighbours into the contraction with the
alternating tensor. -/
theorem IsSpinFamily.traceFactor_stu (hX : IsSpinFamily X) (s : S) (m₁ m₂ : List (Fin 3))
    (a b : Fin 3) :
    ∑ e, epsilon K e b a * traceFactor X s (m₁ ++ e :: m₂) =
      traceFactor X s (m₁ ++ a :: b :: m₂) - traceFactor X s (m₁ ++ b :: a :: m₂) :=
  IsTensorFamily.tensorTrace_stu (J := fun s => Fin (d s)) hX s m₁ m₂ a b

variable (hX : IsSpinFamily X)

/-- The weight system with the matrices `X` on diagrams on intervals and circles. -/
def colouredWeight (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) : TangleSpace K κ →ₗ[K] K :=
  TangleSpace.so3Lift K κ (traceFactor X)
    (fun s => by rcases hκ s with h | h <;> simp [h]) (traceFactor_sameLegs hκ)
    (fun s _ => hX.traceFactor_stu s)

/-- The value of the weight system on the class of a diagram. -/
theorem colouredWeight_of (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram S) :
    colouredWeight hX κ hκ (TangleSpace.of K κ D) = D.so3Sum (traceFactor X) :=
  TangleSpace.so3Lift_of K κ _ _ _ _ D

section Chord

variable {p : ℕ} {d : Fin p → ℕ} {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K}

/-- The matrices of a state along the words: the letter `a` gives `X c (σ a)`. -/
def stateMatrices (X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K) (w : Fin p → List ℕ)
    {s : Finset ℕ} (σ : s → Fin 3) (c : Fin p) : List (Matrix (Fin (d c)) (Fin (d c)) K) :=
  (w c).map fun a => if h : a ∈ s then X c (σ ⟨a, h⟩) else 1

variable (hX : IsSpinFamily X)

/-- The weight system on circles. -/
abbrev circleWeight : TangleSpace K (fun _ : Fin p => SiteKind.circle) →ₗ[K] K :=
  colouredWeight hX _ fun _ => Or.inr rfl

/-- The value of the weight system on a Gauss code. -/
def codeWeight (w : Fin p → List ℕ) : K :=
  if h : IsCode w then circleWeight hX (TangleSpace.of K _ (codeTangle w h)) else 0

/-- The value on a Gauss code does not see rotations and renamings. -/
theorem lift_codeWeight_mk {w : Fin p → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).lift (codeWeight hX) =
      circleWeight hX (TangleSpace.of K _ (codeTangle w hw)) := by
  rw [OnCircles.lift_mk _ (fun w r hw => ?_) (fun w g hw hg => ?_) hw, codeWeight, dif_pos hw]
  · have hv : IsCode fun c => ((w c).rotate (r c)).map id := by simpa using hw.rotate r
    have h := of_codeTangle_rotate_map K hw r id hv
    simp only [codeWeight, dif_pos hw, dif_pos (hw.rotate r), ← h]
    simp only [List.map_id]
  · have hv : IsCode fun c => ((w c).rotate 0).map g := by simpa using hw.map g hg
    have h := of_codeTangle_rotate_map K hw (fun _ => 0) g hv
    simp only [codeWeight, dif_pos hw, dif_pos (hw.map g hg), ← h]
    simp only [List.rotate_zero]

/-- The weight system with the matrices `X c` on the circle `c`, on chord diagrams on circles. -/
def colouredChordWeight : ChordDiagram.Space K p →ₗ[K] K :=
  Submodule.liftQ (fourTerm K p)
    (Finsupp.linearCombination K fun D : OnCircles p => D.lift (codeWeight hX))
    (Submodule.span_le.2 <| by
      rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul, lift_codeWeight_mk]
      rw [← map_sub, ← map_add, ← map_sub,
        of_codeTangle_fourTerm K w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne, map_zero])

/-- The state sum may be taken over the states of the set of letters. -/
theorem so3Sum_codeTangle {w : Fin p → List ℕ} (hw : IsCode w) {s : Finset ℕ}
    (hs : (flat w).toFinset = s) :
    (codeTangle w hw).so3Sum (traceFactor X) =
      ∑ σ : s → Fin 3, ∏ c, Matrix.trace (stateMatrices X w σ c).prod :=
  tensorSum_codeTangle (J := fun s => Fin (d s)) (X := X) (f := epsilon K) hw hs

/-- The value of the weight system on the class of a Gauss code is its state sum. -/
theorem colouredChordWeight_of {w : Fin p → List ℕ} (hw : IsCode w) {s : Finset ℕ}
    (hs : (flat w).toFinset = s) :
    colouredChordWeight hX (ChordDiagram.Space.of K (OnCircles.mk w hw)) =
      ∑ σ : s → Fin 3, ∏ c, Matrix.trace (stateMatrices X w σ c).prod := by
  refine (Finsupp.linearCombination_single K 1 (OnCircles.mk w hw)).trans ?_
  rw [one_smul, lift_codeWeight_mk, colouredWeight_of, so3Sum_codeTangle hw hs]

end Chord

end Jacobi

end
