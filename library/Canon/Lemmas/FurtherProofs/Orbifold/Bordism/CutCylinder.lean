/-
Cylinders over orbifolds which are cut in two.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Homology
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Order
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ChainMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Composite
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Reindex

/-!
# Cut cylinders

The numbers of a bordism with one incoming and one outgoing end are the matrix of a chain map.  If a
cylinder is cut into two bordisms, then the second one is onto in homology.

## Main definition

* `FurtherProofs.Orbifold.Entries.matrix`: the matrix of a map between the chains of two slices.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsComposite.exists_surjective`: **cut cylinders**.
-/

open Function GaugeAnalysis.CubePages Manifold Matrix SingularInstanton
open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube (ofMatrix)

namespace FloerSlice

variable {N K : FloerSlice}

/-- If the product of two maps is the identity in homology, up to signs which depend on the degree,
then the second map is onto. -/
theorem surjective_inducedHom {A : Matrix N.Generator K.Generator ℤ}
    {B : Matrix K.Generator N.Generator ℤ} {h : Matrix N.Generator N.Generator ℤ}
    (hA : N.differential * A = A * K.differential) (hB : K.differential * B = B * N.differential)
    {e : ℤˣ} {τ : ZMod 2 → ℤˣ} (hτ : ∀ x y, τ (N.degree x) * (A * B) x y =
      (e • 1 + (N.differential * h + h * N.differential)) x y) :
    Surjective (inducedHom K.boundary N.boundary (ofMatrix B)) := fun s => by
  obtain ⟨z, rfl⟩ := classOf_surjective _ s
  let z' : N.Chain := Finsupp.equivFunOnFinite.symm fun x => τ (N.degree x) * z.1 x
  have hz : z.1 ᵥ* N.differential = 0 := by
    rw [← coe_ofMatrix]
    exact congrArg _ z.2
  have hz' : N.boundary z' = 0 := DFunLike.coe_injective <| by
    rw [boundary, coe_ofMatrix]
    ext y
    have h1 (x : N.Generator) : z' x * N.differential x y =
        τ (N.degree y - 1) * (z.1 x * N.differential x y) := by
      by_cases h2 : N.differential x y = 0
      · simp [h2]
      · rw [degree_of_differential_ne_zero h2, add_sub_cancel_right, ← mul_assoc]
        rfl
    simp only [vecMul, dotProduct, h1, ← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (congrFun hz y)
  have hA' := isChainHom_ofMatrix hA
  have hB' := isChainHom_ofMatrix hB
  have h2 : z' ᵥ* (A * B) = (e : ℤ) • ⇑z.1 + (z.1 ᵥ* h) ᵥ* N.differential := by
    have h3 : z' ᵥ* (A * B) =
        z.1 ᵥ* (e • 1 + (N.differential * h + h * N.differential)) := by
      ext y
      simp only [vecMul, dotProduct, ← hτ, ← mul_assoc]
      exact Finset.sum_congr rfl fun x _ => by
        rw [mul_comm (z.1 x)]
        rfl
    rw [h3, vecMul_add, vecMul_add, ← vecMul_vecMul, hz, zero_vecMul, zero_add, vecMul_vecMul,
      Units.smul_def, vecMul_smul, vecMul_one]
  have h4 : (e : ℤ) * e = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine ⟨(e : ℤ) • classOf _ ⟨_, hA'.map_cycle_mem ⟨z', hz'⟩⟩, ?_⟩
  rw [map_zsmul, inducedHom_classOf hB', ← map_zsmul, ← sub_eq_zero, ← map_sub,
    classOf_eq_zero_iff]
  refine ⟨(e : ℤ) • ofMatrix h z.1, DFunLike.coe_injective ?_⟩
  rw [map_zsmul]
  show (e : ℤ) • ⇑(ofMatrix N.differential (ofMatrix h z.1)) =
    (e : ℤ) • ⇑(ofMatrix B (ofMatrix A z')) - ⇑z.1
  rw [coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, coe_ofMatrix, vecMul_vecMul z', h2, smul_add,
    smul_smul, h4, one_smul, add_sub_cancel_left]

end FloerSlice

namespace Entries

variable {ι κ : Type} [Unique ι] [Unique κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}

/-- The matrix of a map from the chains of one slice to those of another one. -/
def matrix (c : Entries N N') : Matrix (N default).Generator (N' default).Generator ℤ :=
  fun x y => c (uniqueElim x) (uniqueElim y)

theorem matrix_default (c : Entries N N') (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) :
    c.matrix (x default) (y default) = c x y :=
  congrArg₂ c ((Equiv.piUnique _).symm_apply_apply x) ((Equiv.piUnique _).symm_apply_apply y)

variable (r : ι → ℕ) (r' : κ → ℕ)

theorem matrix_differentialRight [Fintype ι] [DecidableEq ι] (c : Entries N N') :
    (c.differentialRight r).matrix = (N default).differential * c.matrix := by
  ext x y
  rw [matrix, differentialRight]
  have h1 : Finset.univ.filter (fun j : ι => r default < r j) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ => (Unique.eq_default j ▸ lt_irrefl _)
  rw [signedSum, Fintype.sum_unique, h1, Finset.sum_empty, degreeSign, if_pos rfl, one_mul,
    uniqueElim_default, mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← c.matrix_default, update_self, uniqueElim_default]

theorem matrix_differentialLeft [Fintype κ] [DecidableEq κ] (c : Entries N N') :
    (c.differentialLeft r').matrix = c.matrix * (N' default).differential := by
  ext x y
  rw [matrix, differentialLeft]
  have h1 : Finset.univ.filter (fun j : κ => r' default < r' j) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ => (Unique.eq_default j ▸ lt_irrefl _)
  rw [signedSum, Fintype.sum_unique, h1, Finset.sum_empty, degreeSign, if_pos rfl, one_mul,
    uniqueElim_default, mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← c.matrix_default, update_self, uniqueElim_default, transpose_apply, mul_comm]

theorem IsHomotopic.exists_matrix [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r r'}
    {c c' : Entries N N'} (h : IsHomotopic r r' c c') :
    ∃ (e : ℤˣ) (b : Matrix (N default).Generator (N' default).Generator ℤ), c'.matrix =
      e • c.matrix + ((N default).differential * b + b * (N' default).differential) := by
  obtain ⟨e, b, hb⟩ := h
  refine ⟨e, b.matrix, ?_⟩
  rw [← matrix_differentialRight r, ← matrix_differentialLeft r', ← sub_eq_iff_eq_add']
  exact congrArg matrix hb.symm

end Entries

local instance {α β : Type} [Unique α] [IsEmpty β] : Unique (α ⊕ β) where
  default := .inl default
  uniq := by
    rintro (a | b)
    · rw [Unique.eq_default a]
    · exact isEmptyElim b

local instance {α β : Type} [IsEmpty α] [Unique β] : Unique (α ⊕ β) where
  default := .inr default
  uniq := by
    rintro (a | b)
    · exact isEmptyElim a
    · rw [Unique.eq_default b]

theorem degrees_eq {ι : Type} [Unique ι] {N : ι → FloerSlice} (x : ∀ i, (N i).Generator) :
    degrees x = fun _ => (N default).degree (x default) :=
  funext (Unique.forall_iff.2 rfl)

theorem Bordism.IsCount.exists_degree_matrix {ι κ : Type} [Unique ι] [Unique κ] [Fintype ι]
    [Fintype κ] {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'} {r r' c}
    (h : X.IsCount r r' c) : ∃ s : ZMod 2, ∀ x y, Entries.matrix c x y ≠ 0 →
      (N' default).degree y = (N default).degree x + s := by
  obtain ⟨s, hs⟩ := h.exists_degree
  refine ⟨s, fun x y hxy => ?_⟩
  have h1 := hs _ _ hxy
  rwa [degrees_eq, degrees_eq, Fintype.sum_unique, Fintype.sum_unique, uniqueElim_default,
    uniqueElim_default] at h1

theorem Bordism.IsCount.matrix_mul {ι κ : Type} [Unique ι] [Unique κ] [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {r r'} {c : Entries N N'} (h : X.IsCount r r' c) :
    (N default).differential * c.matrix = c.matrix * (N' default).differential := by
  rw [← Entries.matrix_differentialRight r, h.differentialRight_eq,
    Entries.matrix_differentialLeft]

namespace Bordism

variable {N K : FloerSlice}
  {X : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => N)}
  {L : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => K)}
  {R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim (fun _ : Unit => N) noSlice)}

/-- **Cut cylinders**: the second part is onto in homology. -/
theorem IsComposite.exists_surjective {left right c c'} (h : X.IsComposite L R left right c c')
    {Y : Bordism (fun _ : Unit => N) fun _ : Unit => N} (hY : Y.IsCylinder) {j U}
    (hj : (X.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm :
      Bordism (fun _ : Unit => N) fun _ : Unit => N).IsIsomorphism Y j U) :
    ∃ f : K.homology →+ N.homology, Surjective f := by
  have : Nonempty L.Space := ⟨L.incoming (.inl ()) (0, Classical.arbitrary N.Space)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr ()) (0, Classical.arbitrary K.Space)⟩
  obtain ⟨a, ha⟩ := L.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨b, hb⟩ := R.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨n, σ, -, hn, hX⟩ := h.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _) (fun k => k.elim) (fun k => k.elim)
    (fun _ _ h => absurd h (lt_irrefl _)) ha hb
  obtain ⟨s, hs⟩ := ha.exists_degree_matrix
  obtain ⟨t, ht⟩ := hb.exists_degree_matrix
  obtain ⟨y, hy⟩ := Y.exists_isCount (r := fun _ => 0) (r' := fun _ => 0)
    (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨(x : Entries (fun _ : Unit => N) fun _ : Unit => N), hx⟩ := (X.reindex
    (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm).exists_isCount
      (r := fun _ => 0) (r' := fun _ => 0) (injective_of_subsingleton _)
        (injective_of_subsingleton _)
  obtain ⟨e₁, (b₁ : Matrix N.Generator N.Generator ℤ), (h1 : y.matrix = e₁ • _ +
    (N.differential * b₁ + b₁ * N.differential))⟩ := (hY.isHomotopic hy).exists_matrix
  obtain ⟨e₂, (b₂ : Matrix N.Generator N.Generator ℤ), (h2 : y.matrix = e₂ • x.matrix +
    (N.differential * b₂ + b₂ * N.differential))⟩ := (hj.isHomotopic hx hy).exists_matrix
  obtain ⟨e₃, (b₃ : Matrix N.Generator N.Generator ℤ), h3⟩ := (X.isIsomorphism_refl.isHomotopic
    (IsCount.of_reindex (r := fun _ => 0) (r' := fun _ => 0) hx) hX).exists_matrix
  refine ⟨_, FloerSlice.surjective_inducedHom (e := e₃ * (e₂ * e₁))
    (τ := fun p => σ (fun _ => p) fun _ => p + s + t) (h := b₃ + (e₃ * e₂) • (b₁ - b₂))
    ha.matrix_mul hb.matrix_mul fun u v =>
      (?_ : _ = _).trans (congrFun (congrFun (h3.trans ?_) u) v)⟩
  · let A : Matrix N.Generator K.Generator ℤ := Entries.matrix a
    let B : Matrix K.Generator N.Generator ℤ := Entries.matrix b
    have h4 : σ (fun _ => N.degree u) (fun _ => N.degree u + s + t) * (A * B) u v =
        σ (fun _ => N.degree u) (fun _ => N.degree v) * (A * B) u v := by
      by_cases h5 : (A * B) u v = 0
      · rw [h5, mul_zero, mul_zero]
      · obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h5
        have h6 : K.degree w = N.degree u + s := hs u w (left_ne_zero_of_mul hw)
        have h7 : N.degree v = K.degree w + t := ht w v (right_ne_zero_of_mul hw)
        rw [h7, h6]
    have h5 : (A * B) u v = ∑ w : Unit → K.Generator, A u (w ()) * B (w ()) v :=
      (Fintype.sum_equiv (Equiv.funUnique Unit K.Generator) _ _ fun _ => rfl).symm
    have h6 (f g) : a f g = A (f (.inl ())) (g (.inr ())) := (Entries.matrix_default a f g).symm
    have h7 (f g) : b f g = B (f (.inr ())) (g (.inl ())) := (Entries.matrix_default b f g).symm
    rw [h4, h5]
    show _ = (n : ℤ) * (σ (degrees _) (degrees _) : ℤ) * ∑ w : Unit → K.Generator, a _ _ * b _ _
    simp only [h6, h7, degrees_eq, hn, Nat.cast_one, one_mul]
    rfl
  · have h4 : x.matrix = e₂ • (y.matrix - (N.differential * b₂ + b₂ * N.differential)) := by
      rw [h2, add_sub_cancel_right, smul_smul, Int.units_mul_self, one_smul]
    refine (congrArg (fun M : Matrix N.Generator N.Generator ℤ => e₃ • M +
      (N.differential * b₃ + b₃ * N.differential)) h4).trans ?_
    have h5 : Entries.matrix (N := fun _ : Unit => N) (N' := fun _ : Unit => N) (fun x y =>
        (1 : Matrix N.Generator N.Generator ℤ) (x ()) (y ())) = 1 := rfl
    rw [h1, h5]
    simp only [smul_add, smul_sub, smul_smul, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc]
    abel

end Bordism

end FurtherProofs.Orbifold
