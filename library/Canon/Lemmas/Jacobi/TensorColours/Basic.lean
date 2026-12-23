/-
The weight system of a structure tensor with a representation at every site.
-/
import Canon.Lemmas.Jacobi.SO3Weight
import Canon.Lemmas.Jacobi.CodeDiagram.FourTerm
import Canon.Lemmas.ChordDiagram.Product

/-!
# The weight system of a structure tensor with one representation for every component

A tensor with three indices in a finite set that is alternating and satisfies the Jacobi identity
gives a state sum to every diagram on a skeleton, with a factor for every site. With matrices at
every site whose commutators are given by the tensor it is a linear functional on the diagrams on
intervals and circles, and on chord diagrams on circles it is the sum over the states of the
products of the traces along the circles.

## Main definitions

* `Jacobi.IsTensorFamily f X`, `Jacobi.tensorWeight`, `Jacobi.tensorChordWeight`

## Main results

* `Jacobi.tensorChordWeight_of`
-/

noncomputable section

namespace Jacobi

open Equiv Finset ChordDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [CommRing K] {S : Type} [Fintype S] {J : S → Type*} [∀ s, Fintype (J s)]
  [∀ s, DecidableEq (J s)]

/-- The commutators of the matrices at every site are given by the tensor. -/
def IsTensorFamily (f : ι → ι → ι → K) (X : ∀ s, ι → Matrix (J s) (J s) K) : Prop :=
  ∀ s a b, ∑ e, f e b a • X s e = X s a * X s b - X s b * X s a

/-- The factor of a site: the trace of the product of the matrices met along it. -/
def tensorTrace (X : ∀ s, ι → Matrix (J s) (J s) K) (s : S)
    (l : List ι) : K :=
  Matrix.trace (l.map (X s)).prod

variable {f : ι → ι → ι → K} {X : ∀ s, ι → Matrix (J s) (J s) K}

omit [Fintype S] [Fintype ι] [DecidableEq ι] in
/-- The factor of a site on an interval or a circle respects the placement of the legs. -/
theorem tensorTrace_sameLegs {κ : S → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (s : S) (l l' : List ι)
    (h : (κ s).SameLegs l l') : tensorTrace X s l = tensorTrace X s l' := by
  rcases hκ s with hs | hs <;> rw [hs] at h
  · exact congrArg _ (show l = l' from h)
  · obtain ⟨k, rfl⟩ := (show l.IsRotated l' from h)
    rw [tensorTrace, tensorTrace, List.map_rotate, trace_prod_rotate]

omit [Fintype S] [DecidableEq ι] in
/-- The factor of a site turns the exchange of two neighbours into the contraction with the
structure tensor. -/
theorem IsTensorFamily.tensorTrace_stu (hX : IsTensorFamily f X) (s : S) (m₁ m₂ : List ι)
    (a b : ι) :
    ∑ e, f e b a * tensorTrace X s (m₁ ++ e :: m₂) =
      tensorTrace X s (m₁ ++ a :: b :: m₂) - tensorTrace X s (m₁ ++ b :: a :: m₂) := by
  simp only [tensorTrace, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  rw [← Matrix.trace_sub, ← mul_sub, ← mul_assoc (X s a), ← mul_assoc (X s b), ← sub_mul,
    ← hX s a b, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable (hf : IsStructureTensor f) (hX : IsTensorFamily f X)

/-- The weight system with the matrices `X` on diagrams on intervals and circles. -/
def tensorWeight (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) : TangleSpace K κ →ₗ[K] K :=
  TangleSpace.tensorLift K κ hf (tensorTrace X)
    (fun s => by rcases hκ s with h | h <;> simp [h]) (tensorTrace_sameLegs hκ)
    (fun s _ => hX.tensorTrace_stu s)

/-- The value of the weight system on the class of a diagram. -/
theorem tensorWeight_of (κ : S → SiteKind)
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram S) :
    tensorWeight hf hX κ hκ (TangleSpace.of K κ D) = D.tensorSum f (tensorTrace X) :=
  TangleSpace.tensorLift_of K κ hf _ _ _ _ D

section Chord

variable {p : ℕ} {J : Fin p → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  {X : ∀ s, ι → Matrix (J s) (J s) K}

/-- The matrices of a state along the words: the letter `a` gives `X c (σ a)`. -/
def stateFamily (X : ∀ s, ι → Matrix (J s) (J s) K) (w : Fin p → List ℕ)
    {s : Finset ℕ} (σ : s → ι) (c : Fin p) : List (Matrix (J c) (J c) K) :=
  (w c).map fun a => if h : a ∈ s then X c (σ ⟨a, h⟩) else 1

variable (hf : IsStructureTensor f) (hX : IsTensorFamily f X)

/-- The weight system on circles. -/
abbrev tensorCircleWeight : TangleSpace K (fun _ : Fin p => SiteKind.circle) →ₗ[K] K :=
  tensorWeight hf hX _ fun _ => Or.inr rfl

/-- The value of the weight system on a Gauss code. -/
def tensorCodeWeight (w : Fin p → List ℕ) : K :=
  if h : IsCode w then tensorCircleWeight hf hX (TangleSpace.of K _ (codeTangle w h)) else 0

/-- The value on a Gauss code does not see rotations and renamings. -/
theorem lift_tensorCodeWeight_mk {w : Fin p → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).lift (tensorCodeWeight hf hX) =
      tensorCircleWeight hf hX (TangleSpace.of K _ (codeTangle w hw)) := by
  rw [OnCircles.lift_mk _ (fun w r hw => ?_) (fun w g hw hg => ?_) hw, tensorCodeWeight, dif_pos hw]
  · have hv : IsCode fun c => ((w c).rotate (r c)).map id := by simpa using hw.rotate r
    have h := of_codeTangle_rotate_map K hw r id hv
    simp only [tensorCodeWeight, dif_pos hw, dif_pos (hw.rotate r), ← h]
    simp only [List.map_id]
  · have hv : IsCode fun c => ((w c).rotate 0).map g := by simpa using hw.map g hg
    have h := of_codeTangle_rotate_map K hw (fun _ => 0) g hv
    simp only [tensorCodeWeight, dif_pos hw, dif_pos (hw.map g hg), ← h]
    simp only [List.rotate_zero]

/-- The weight system with the matrices `X c` on the circle `c`, on chord diagrams on circles. -/
def tensorChordWeight : ChordDiagram.Space K p →ₗ[K] K :=
  Submodule.liftQ (fourTerm K p)
    (Finsupp.linearCombination K fun D : OnCircles p => D.lift (tensorCodeWeight hf hX))
    (Submodule.span_le.2 <| by
      rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
        Finsupp.linearCombination_single, one_smul, lift_tensorCodeWeight_mk]
      rw [← map_sub, ← map_add, ← map_sub,
        of_codeTangle_fourTerm K w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne, map_zero])

/-- The state sum may be taken over the states of the set of letters. -/
theorem tensorSum_codeTangle {w : Fin p → List ℕ} (hw : IsCode w) {s : Finset ℕ}
    (hs : (flat w).toFinset = s) :
    (codeTangle w hw).tensorSum f (tensorTrace X) =
      ∑ σ : s → ι, ∏ c, Matrix.trace (stateFamily X w σ c).prod := by
  classical
  have hmem : ∀ q : Σ c : Fin p, Fin (w c).length, placeLetter w q ∈ s := fun q => by
    rw [← hs, List.mem_toFinset, mem_flat]
    exact ⟨q.1, List.get_mem _ _⟩
  let q₀ : HalfEdge (codeTangle w hw).V (codeTangle w hw).L → s := fun x =>
    x.elim (fun v => v.1.elim0) fun q => ⟨placeLetter w q, hmem q⟩
  have hsurj : Function.Surjective q₀ := by
    rintro ⟨a, ha⟩
    rw [← hs, List.mem_toFinset, mem_flat] at ha
    obtain ⟨c, hc⟩ := ha
    obtain ⟨i, hi⟩ := List.get_of_mem hc
    exact ⟨Sum.inr (⟨c, i⟩ : Σ c : Fin p, Fin (w c).length), Subtype.ext hi⟩
  have hiff : ∀ x y, q₀ x = q₀ y ↔ y = x ∨ y = (codeTangle w hw).graph.pair x := by
    rintro (v | q) y
    · exact v.1.elim0
    rcases y with u | r
    · exact u.1.elim0
    constructor
    · intro h
      rcases eq_or_ne r q with hqr | hqr
      · exact Or.inl (congrArg Sum.inr hqr)
      · exact Or.inr (congrArg Sum.inr
          ((codePartner_spec hw q r).2 ⟨hqr, (congrArg Subtype.val h).symm⟩).symm)
    · rintro (h | h)
      · obtain rfl := Sum.inr_injective h
        rfl
      · obtain rfl : r = codePartner w q := Sum.inr_injective h
        exact Subtype.ext ((codePartner_spec hw q _).1 rfl).2.symm
  rw [TangleDiagram.tensorSum_eq_sum_comp f (tensorTrace X) (codeTangle w hw) q₀ hsurj hiff]
  refine sum_congr rfl fun σ _ => ?_
  rw [show Diagram.vertexProd f (σ ∘ q₀) = 1 from
    Finset.prod_empty, one_mul]
  refine prod_congr rfl fun c _ => ?_
  rw [tensorTrace]
  refine congrArg _ (congrArg List.prod ?_)
  change ((codePlaces w c).map _).map (X c) = _
  unfold stateFamily
  conv_rhs => rw [← map_placeLetter_codePlaces w c]
  refine List.map_map.trans (Eq.trans ?_ List.map_map.symm)
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, dif_pos (hmem q)]
  rfl

/-- The value of the weight system on the class of a Gauss code is its state sum. -/
theorem tensorChordWeight_of {w : Fin p → List ℕ} (hw : IsCode w) {s : Finset ℕ}
    (hs : (flat w).toFinset = s) :
    tensorChordWeight hf hX (ChordDiagram.Space.of K (OnCircles.mk w hw)) =
      ∑ σ : s → ι, ∏ c, Matrix.trace (stateFamily X w σ c).prod := by
  refine (Finsupp.linearCombination_single K 1 (OnCircles.mk w hw)).trans ?_
  rw [one_smul, lift_tensorCodeWeight_mk, tensorWeight_of, tensorSum_codeTangle hw hs]

end Chord


end Jacobi

end
