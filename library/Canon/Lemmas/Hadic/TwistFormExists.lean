/-
Existence of clasp forms and twist forms from dual forms.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.Slice
import Canon.Lemmas.Hadic.TensorBasis

/-!
# Existence of clasp forms and twist forms

Let the clasp element be presented by two families `c'`, `c''` of a subalgebra `B` of `A`, and
suppose that there are linear forms `φ i` on `A` with `φ i (c''(j)) = δ_ij X ^ d(i)`.  Then every
element of the closure of `B` has coordinates in `c''`, linear in the element, and there is one
bilinear form that is the clasp form of every presentation of the clasp element.  So each sign has
one twist form, the same for every presentation.

## Main results

* `Hadic.IsClaspForm.existsUnique_hasSum`: a clasp form makes coordinates on the closure unique.
* `Hadic.IsClaspPresentation.exists_isClaspForm_forall`: one clasp form for all presentations.
* `Hadic.IsClaspPresentation.exists_twistForms`: one twist form of each sign for all
  presentations, with its values on `c'`.
-/

open PowerSeries TensorProduct

namespace Hadic

variable {k : Type*} [CommRing k]

/-- The pairing of a family of power series with the coordinates in a topological basis. -/
theorem IsTopologicalBasis.exists_pairing {V ι : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {e : ι → V} (he : IsTopologicalBasis k e) (a : ι → k⟦X⟧) :
    ∃ l : V →ₗ[k⟦X⟧] k⟦X⟧, ∀ y, HasSum k (fun i => a i * he.coord y i) (l y) := by
  have hex : ∀ y, ∃ s : k⟦X⟧, HasSum k (fun i => a i * he.coord y i) s := fun y => by
    have h := ((he.isZeroConvergent_coord y).smul_right k a).exists_hasSum k
    simpa only [smul_eq_mul, mul_comm] using h
  choose l hl using hex
  refine ⟨⟨⟨l, fun y z => ?_⟩, fun c y => ?_⟩, hl⟩
  · refine (hl (y + z)).unique k ?_
    have h := (hl y).add k (hl z)
    simp only [Pi.add_def] at h
    simpa only [map_add, Pi.add_apply, mul_add] using h
  · refine (hl (c • y)).unique k ?_
    have h := (hl y).smul k c
    simp only [Pi.smul_def, smul_eq_mul] at h
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, RingHom.id_apply] using h

/-- For two families with a clasp form, every element of the closure is a combination of the second
family in exactly one way: its value at `c'(j)` is the coefficient of `c''(j)`. -/
theorem IsClaspForm.existsUnique_hasSum {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    {B : Subalgebra k⟦X⟧ A} {ι : Type*} {c' c'' : ι → B}
    {L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧}
    (hL : IsClaspForm k B c' c'' L) (x : closure k (Subalgebra.toSubmodule B)) :
    ∃! a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) (x : A) := by
  classical
  have key : ∀ a : ι → k⟦X⟧, HasSum k (fun i => a i • (c'' i : A)) (x : A) →
      ∀ j, L x (c' j) = a j := fun a ha j => by
    have hs : ∀ i ∉ ({j} : Finset ι), Pi.single (M := fun _ => k⟦X⟧) j 1 i = 0 := fun i hi =>
      Pi.single_eq_of_ne (by simpa using hi) _
    have h1 := hasSum_of_eq_zero k (x := fun i => Pi.single (M := fun _ => k⟦X⟧) j 1 i • c' i) {j}
      fun i hi => by rw [hs i hi, zero_smul]
    have h2 := hasSum_of_eq_zero k (x := fun i => a i * Pi.single (M := fun _ => k⟦X⟧) j 1 i) {j}
      fun i hi => by rw [hs i hi, mul_zero]
    rw [Finset.sum_singleton, Pi.single_eq_same, one_smul] at h1
    rw [Finset.sum_singleton, Pi.single_eq_same, mul_one] at h2
    exact (hL.hasSum_apply x a (c' j) _ ha (isZeroConvergent_of_eq_zero k {j} hs) h1).unique k h2
  obtain ⟨a, ha⟩ := hL.exists_hasSum x
  exact ⟨a, ha, fun b hb => funext fun j => (key b hb j).symm.trans (key a ha j)⟩

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {B : Subalgebra k⟦X⟧ A}
  {ι : Type*} [DecidableEq ι] {c' c'' : ι → B} {φ : ι → A →ₗ[k⟦X⟧] k⟦X⟧} {d : ι → ℕ}

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The forms read a coefficient of a combination of the second family. -/
theorem apply_eq_of_hasSum (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0)
    {a : ι → k⟦X⟧} {x : A} (hx : HasSum k (fun j => a j • (c'' j : A)) x) (i : ι) :
    φ i x = X ^ d i * a i := by
  have h1 := hx.map k (φ i)
  have h2 := hasSum_of_eq_zero k (x := fun j => φ i (a j • (c'' j : A))) {i} fun j hj => by
    rw [map_smul, hφ, if_neg (Ne.symm (by simpa using hj)), smul_zero]
  rw [h1.unique k h2]
  simp [hφ, mul_comm]

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- The value of a form at an element of the closure is divisible by the power of its index. -/
theorem IsClaspPresentation.exists_coordinate (hc : IsClaspPresentation k S R B c' c'')
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) {x : A}
    (hx : x ∈ closure k (Subalgebra.toSubmodule B)) (i : ι) :
    ∃ a : k⟦X⟧, φ i x = X ^ d i * a := by
  obtain ⟨w, hw, y, hy⟩ := hx (d i)
  have hb := (hc.isTopologicalBasis_right.hasSum_coord ⟨w, hw⟩).map k B.val.toLinearMap
  simp only [map_smul] at hb
  have h1 : φ i w = X ^ d i * hc.isTopologicalBasis_right.coord ⟨w, hw⟩ i :=
    apply_eq_of_hasSum hφ hb i
  refine ⟨φ i y + hc.isTopologicalBasis_right.coord ⟨w, hw⟩ i, ?_⟩
  rw [mul_add, ← h1, ← sub_eq_iff_eq_add, ← map_sub, hy, map_smul, smul_eq_mul]

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- An element of the closure is the combination of the second family with its coordinates. -/
theorem IsClaspPresentation.hasSum_of_coordinates (hc : IsClaspPresentation k S R B c' c'')
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) {x : A}
    (hx : x ∈ closure k (Subalgebra.toSubmodule B)) {a : ι → k⟦X⟧}
    (ha : ∀ i, φ i x = X ^ d i * a i) : HasSum k (fun i => a i • (c'' i : A)) x := by
  intro n
  obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_right n
  obtain ⟨w, hw, y, hy⟩ := hx (n + F.sup d)
  set b : ι → k⟦X⟧ := hc.isTopologicalBasis_right.coord ⟨w, hw⟩
  have hb : HasSum k (fun i => b i • (c'' i : A)) w := by
    have h := (hc.isTopologicalBasis_right.hasSum_coord ⟨w, hw⟩).map k B.val.toLinearMap
    simp only [map_smul] at h
    exact h
  obtain ⟨F', hF'⟩ := hb n
  refine ⟨F ∪ F', fun G hG => ?_⟩
  obtain ⟨z, hz⟩ := hF' G (Finset.subset_union_right.trans hG)
  have hterm : ∀ i ∈ G, ∃ u : A, (a i - b i) • (c'' i : A) = (X ^ n : k⟦X⟧) • u := by
    intro i _
    by_cases hi : i ∈ F
    · have hdi : d i ≤ F.sup d := Finset.le_sup hi
      have he : a i - b i = X ^ (n + F.sup d - d i) * φ i y := by
        refine X_pow_mul_cancel (k := d i) ?_
        rw [mul_sub, ← ha i, ← apply_eq_of_hasSum hφ hb i, ← map_sub, hy, map_smul, smul_eq_mul,
          ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hdi.trans le_add_self)]
      refine ⟨(X ^ (F.sup d - d i) * φ i y) • (c'' i : A), ?_⟩
      rw [he, smul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_assoc hdi]
    · obtain ⟨u, hu⟩ := hF i hi
      exact ⟨(a i - b i) • u, by rw [hu, smul_comm]⟩
  obtain ⟨u, hu⟩ := exists_sum_eq_smul k G hterm
  refine ⟨(X ^ F.sup d : k⟦X⟧) • y + z - u, ?_⟩
  rw [smul_sub, smul_add, ← hu, ← hz, smul_smul, ← pow_add, ← hy]
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- Elements of the closure have coordinates in the second family, linear in the element. -/
theorem IsClaspPresentation.exists_coordinates (hc : IsClaspPresentation k S R B c' c'')
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) :
    ∃ α : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] ι → k⟦X⟧,
      ∀ x : closure k (Subalgebra.toSubmodule B),
      (∀ i, φ i (x : A) = X ^ d i * α x i) ∧
        HasSum k (fun i => α x i • (c'' i : A)) (x : A) := by
  choose α hα using fun x : closure k (Subalgebra.toSubmodule B) =>
    fun i => hc.exists_coordinate hφ x.2 i
  have hadd : ∀ x y, α (x + y) = α x + α y := fun x y => funext fun i => by
    refine X_pow_mul_cancel (k := d i) ?_
    rw [← hα, Pi.add_apply, mul_add, ← hα, ← hα, Submodule.coe_add, map_add]
  have hsmul : ∀ (c : k⟦X⟧) x, α (c • x) = c • α x := fun c x => funext fun i => by
    refine X_pow_mul_cancel (k := d i) ?_
    rw [← hα, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← hα, Submodule.coe_smul, map_smul,
      smul_eq_mul]
  exact ⟨{ toFun := α, map_add' := hadd, map_smul' := hsmul },
    fun x => ⟨hα x, hc.hasSum_of_coordinates hφ x.2 (hα x)⟩⟩

omit [DecidableEq ι] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- A presentation of the clasp element lifts to `B ⊗̂ A`. -/
theorem IsClaspPresentation.exists_lift (hc : IsClaspPresentation k S R B c' c'') :
    ∃ z : completedTensor k B A,
      completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id) z =
          claspElement k S R ∧
        HasSum k (fun i => tmul k (c' i) (c'' i : A)) z := by
  have h0 : IsZeroConvergent k fun i => tmul k (c' i) (c'' i : A) := by
    refine (isZeroConvergent_iff k).2 fun n => ?_
    obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hc.isZeroConvergent_right n
    refine ⟨F, fun i hi => ?_⟩
    obtain ⟨u, hu⟩ := hF i hi
    exact ⟨tmul k (c' i) u, by rw [hu, tmul_smul]⟩
  obtain ⟨z, hz⟩ := h0.exists_hasSum k
  refine ⟨z, ?_, hz⟩
  let Φ : completedTensor k B A →ₗ[k⟦X⟧] completedTensor k A A :=
    completionLinearMap k (TensorProduct.map B.val.toLinearMap LinearMap.id)
  change Φ z = _
  have h1 := hz.map k Φ
  have e : (fun i => Φ (tmul k (c' i) (c'' i : A))) = fun i => tmul k (c' i : A) (c'' i : A) :=
    funext fun i => completionLinearMap_map_tmul k _ _ _ _
  rw [e] at h1
  exact h1.unique k hc.hasSum

omit [DecidableEq ι] in
/-- The left slices of the clasp element, read through a presentation. -/
theorem IsClaspPresentation.coe_eq_slice (hc : IsClaspPresentation k S R B c' c'')
    (ψ : A →ₗ[k⟦X⟧] k⟦X⟧) {u : B} (hu : HasSum k (fun i => ψ (c'' i) • c' i) u) :
    (u : A) = completedTensorSliceLeft ψ (claspElement k S R) := by
  have h1 := hu.map k B.val.toLinearMap
  have h2 := hc.hasSum.map k (completedTensorSliceLeft (A := A) ψ)
  simp only [completedTensorSliceLeft_tmul] at h2
  simp only [map_smul] at h1
  exact h1.unique k h2

omit [DecidableEq ι] in
/-- A form on the subalgebra which recovers an element from one presentation recovers it from
every presentation. -/
theorem IsClaspPresentation.hasSum_apply_smul_of_presentation {κ μ : Type*} {d' d'' : κ → B}
    (hc : IsClaspPresentation k S R B c' c'') (hd : IsClaspPresentation k S R B d' d'')
    {e : μ → A} (he : IsTopologicalBasis k e) (l : B →ₗ[k⟦X⟧] k⟦X⟧) {x : A}
    (hx : HasSum k (fun i => l (c' i) • (c'' i : A)) x) :
    HasSum k (fun j => l (d' j) • (d'' j : A)) x := by
  obtain ⟨z, hzc, hz⟩ := hc.exists_lift
  obtain ⟨z', hzd, hz'⟩ := hd.exists_lift
  have hzz : z = z' :=
    completionLinearMap_map_injective_of_isTopologicalBasis k
      hc.isTopologicalBasis_left he he he B.val.toLinearMap LinearMap.id
      Subtype.val_injective Function.injective_id (hzc.trans hzd.symm)
  have h1 := hz.map k (completedTensorSliceRight (B := A) l)
  have h2 := hz'.map k (completedTensorSliceRight (B := A) l)
  have e' : ∀ (b : B) (a : A), completedTensorSliceRight (B := A) l (tmul k b a) = l b • a :=
    fun b a => completedTensorSliceRight_tmul k l b a
  simp only [e'] at h1 h2
  rw [hzz] at h1
  rwa [h1.unique k hx] at h2

/-- The forms dual to the second family express `c'(i)` in another presentation. -/
theorem IsClaspPresentation.hasSum_coordinate_smul {κ : Type*} {d' d'' : κ → B}
    (hc : IsClaspPresentation k S R B c' c'') (hd : IsClaspPresentation k S R B d' d'')
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) (i : ι) {a : κ → k⟦X⟧}
    (ha : ∀ j, φ i (d'' j : A) = X ^ d i * a j) :
    IsZeroConvergent k a ∧ HasSum k (fun j => a j • d' j) (c' i) := by
  have := hc.isTopologicalBasis_left.isAdicComplete
  have hz : IsZeroConvergent k fun j => φ i (d'' j : A) := hd.isZeroConvergent_right.map k (φ i)
  have ha0 : IsZeroConvergent k a := by
    refine isZeroConvergent_of_X_pow_smul k (d i) ?_
    have e : (fun j => φ i (d'' j : A)) = (X ^ d i : k⟦X⟧) • a :=
      funext fun j => by rw [ha, Pi.smul_apply, smul_eq_mul]
    rwa [e] at hz
  refine ⟨ha0, ?_⟩
  obtain ⟨s, hs⟩ := (ha0.smul_right k d').exists_hasSum k
  have h1 : HasSum k (fun j => φ i (d'' j : A) • d' j) ((X ^ d i : k⟦X⟧) • s) := by
    have h := hs.smul k (X ^ d i : k⟦X⟧)
    have e : ((X ^ d i : k⟦X⟧) • fun j => a j • d' j) = fun j => φ i (d'' j : A) • d' j :=
      funext fun j => by rw [Pi.smul_apply, smul_smul, ha]
    rwa [e] at h
  have h2 := hasSum_of_eq_zero k (x := fun l => φ i (c'' l : A) • c' l) {i} fun l hl => by
    rw [hφ, if_neg (Ne.symm (by simpa using hl)), zero_smul]
  rw [Finset.sum_singleton, hφ, if_pos rfl] at h2
  have h3 : (X ^ d i : k⟦X⟧) • c' i = (X ^ d i : k⟦X⟧) • s :=
    Subtype.ext ((hc.coe_eq_slice (φ i) h2).trans (hd.coe_eq_slice (φ i) h1).symm)
  have h4 : s = c' i := sub_eq_zero.1 <|
    hc.isTopologicalBasis_left.eq_zero_of_X_pow_smul_eq_zero
      (n := d i) (by rw [smul_sub, h3, sub_self])
  rwa [h4] at hs

/-- The coefficients in the second family of a presentation are unique. -/
theorem IsClaspPresentation.eq_zero_of_hasSum_smul_eq_zero {κ : Type*} {d' d'' : κ → B}
    (hc : IsClaspPresentation k S R B c' c'') (hd : IsClaspPresentation k S R B d' d'')
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) {a : κ → k⟦X⟧}
    (h0 : HasSum k (fun j => a j • (d'' j : A)) 0) (j : κ) : a j = 0 := by
  classical
  obtain ⟨l, hl⟩ := hd.isTopologicalBasis_left.exists_pairing a
  have hlc : ∀ i, l (c' i) = 0 := by
    intro i
    choose b hb using fun j => hc.exists_coordinate hφ
      (x := (d'' j : A)) (fun n => ⟨(d'' j : A), (d'' j).2, 0, by simp⟩) i
    obtain ⟨hb0, hbs⟩ := hc.hasSum_coordinate_smul hd hφ i hb
    have h1 := (hl (c' i)).smul k (X ^ d i : k⟦X⟧)
    rw [hd.isTopologicalBasis_left.coord_eq hb0 hbs] at h1
    have h3 := h0.map k (φ i)
    rw [map_zero] at h3
    have e : (fun j => φ i (a j • (d'' j : A))) = (X ^ d i : k⟦X⟧) • fun j => a j * b j :=
      funext fun j => by
        rw [map_smul, hb, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    rw [e] at h3
    refine X_pow_mul_cancel (k := d i) ?_
    rw [mul_zero]
    exact h1.unique k h3
  have hl0 : l (d' j) = 0 := by
    have h := (hc.isTopologicalBasis_left.hasSum_coord (d' j)).map k l
    have e : (fun i => l (hc.isTopologicalBasis_left.coord (d' j) i • c' i)) = 0 :=
      funext fun i => by rw [map_smul, hlc, smul_zero, Pi.zero_apply]
    rw [e] at h
    exact h.unique k (hasSum_zero k)
  have h := hl (d' j)
  have h' := hasSum_of_eq_zero k
    (x := fun i => a i * hd.isTopologicalBasis_left.coord (d' j) i) {j} fun i hi => by
      rw [hd.isTopologicalBasis_left.coord_basis, Pi.single_eq_of_ne (by simpa using hi), mul_zero]
  have h'' := h.unique k h'
  rw [hl0, Finset.sum_singleton, hd.isTopologicalBasis_left.coord_basis, Pi.single_eq_same,
    mul_one] at h''
  exact h''.symm

/-- One bilinear form is the clasp form of every presentation of the clasp element. -/
theorem IsClaspPresentation.exists_isClaspForm_forall (hc : IsClaspPresentation k S R B c' c'')
    {μ : Type*} {e : μ → A} (he : IsTopologicalBasis k e)
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) :
    ∃ L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧,
      (∀ (x : closure k (Subalgebra.toSubmodule B)) (a : ι → k⟦X⟧),
        HasSum k (fun i => a i • (c'' i : A)) (x : A) → ∀ j, L x (c' j) = a j) ∧
      ∀ {κ : Type*} (d' d'' : κ → B), IsClaspPresentation k S R B d' d'' →
        IsClaspForm k B d' d'' L := by
  obtain ⟨α, hα⟩ := hc.exists_coordinates hφ
  choose P hP using hc.isTopologicalBasis_left.exists_pairing
  have hPu : ∀ (a : ι → k⟦X⟧) (y : B) {s : k⟦X⟧},
      HasSum k (fun i => a i * hc.isTopologicalBasis_left.coord y i) s → P a y = s :=
    fun a y s h => (hP a y).unique k h
  let L : closure k (Subalgebra.toSubmodule B) →ₗ[k⟦X⟧] B →ₗ[k⟦X⟧] k⟦X⟧ :=
    { toFun := fun x => P (α x)
      map_add' := fun x y => LinearMap.ext fun z => hPu _ _ (by
        simpa [Pi.add_def, add_mul] using (hP (α x) z).add k (hP (α y) z))
      map_smul' := fun c x => LinearMap.ext fun z => hPu _ _ (by
        simpa [Pi.smul_def, mul_assoc] using (hP (α x) z).smul k c) }
  have hL : ∀ (x : closure k (Subalgebra.toSubmodule B)) (a : ι → k⟦X⟧),
      HasSum k (fun i => a i • (c'' i : A)) (x : A) → ∀ j, L x (c' j) = a j := by
    intro x a ha j
    have hax : a j = α x j :=
      X_pow_mul_cancel ((apply_eq_of_hasSum hφ ha j).symm.trans ((hα x).1 j))
    rw [hax]
    refine hPu _ _ ?_
    have h := hasSum_of_eq_zero k
      (x := fun i => α x i * hc.isTopologicalBasis_left.coord (c' j) i) {j} fun i hi => by
        rw [hc.isTopologicalBasis_left.coord_basis, Pi.single_eq_of_ne (by simpa using hi),
          mul_zero]
    simpa [hc.isTopologicalBasis_left.coord_basis] using h
  refine ⟨L, hL, fun {κ} d' d'' hd => ⟨fun x a y b hx _ hy => ?_, fun x => ⟨_,
    hc.hasSum_apply_smul_of_presentation hd he (L x)
      (by simpa only [hL x _ (hα x).2] using (hα x).2)⟩⟩⟩
  have h1 : HasSum k (fun j => L x (d' j) • (d'' j : A)) (x : A) :=
    hc.hasSum_apply_smul_of_presentation hd he (L x)
      (by simpa only [hL x _ (hα x).2] using (hα x).2)
  have h0 : HasSum k (fun j => (L x (d' j) - a j) • (d'' j : A)) 0 := by
    have h := h1.sub k hx
    rw [sub_self] at h
    have e : ((fun j => L x (d' j) • (d'' j : A)) - fun j => a j • (d'' j : A)) =
        fun j => (L x (d' j) - a j) • (d'' j : A) := funext fun j => (sub_smul _ _ _).symm
    rwa [e] at h
  have huniq : ∀ j, L x (d' j) = a j := fun j =>
    sub_eq_zero.1 (hc.eq_zero_of_hasSum_smul_eq_zero hd hφ h0 j)
  have h := hy.map k (L x)
  have e : (fun j => L x (b j • d' j)) = fun j => a j * b j := funext fun j => by
    rw [map_smul, huniq, smul_eq_mul, mul_comm]
  rwa [e] at h

/-- One twist form of each sign serves every presentation of the clasp element; its value at
`c'(i)` is the coordinate of the twist element. -/
theorem IsClaspPresentation.exists_twistForms {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {g : A}
    (hB : IsCoreSubalgebra k Δ S R g B) (hc : IsClaspPresentation k S R B c' c'')
    {μ : Type*} {e : μ → A} (he : IsTopologicalBasis k e)
    (hφ : ∀ i j, φ i (c'' j : A) = if i = j then X ^ d i else 0) :
    ∃ T : ℤˣ → B →ₗ[k⟦X⟧] k⟦X⟧,
      (∀ {κ : Type*} (d' d'' : κ → B), IsClaspPresentation k S R B d' d'' →
        ∀ (ε : ℤˣ) (T' : B →ₗ[k⟦X⟧] k⟦X⟧), IsTwistForm k hB d' d'' ε T' ↔ T' = T ε) ∧
      ∀ (ε : ℤˣ) (a : ι → k⟦X⟧),
        HasSum k (fun i => a i • (c'' i : A)) (twistElement k S R g ε) →
        ∀ j, T ε (c' j) = a j := by
  obtain ⟨L, hL, hall⟩ := hc.exists_isClaspForm_forall he hφ
  refine ⟨fun ε => L ⟨_, hB.twistElement_mem_closure k ε⟩,
    fun {κ} d' d'' hd ε T' => ⟨?_, fun h => ⟨hd, (hall d' d'' hd).existsUnique_hasSum, L,
      hall d' d'' hd, h⟩⟩,
    fun ε a ha => hL ⟨_, hB.twistElement_mem_closure k ε⟩ a ha⟩
  rintro ⟨-, -, L', hL', rfl⟩
  refine LinearMap.ext fun y => ?_
  obtain ⟨e, he⟩ := hL'.exists_hasSum ⟨_, hB.twistElement_mem_closure k ε⟩
  have hy := hd.isTopologicalBasis_left.hasSum_coord y
  have hy0 := hd.isTopologicalBasis_left.isZeroConvergent_coord y
  exact (hL'.hasSum_apply _ e y _ he hy0 hy).unique k
    ((hall d' d'' hd).hasSum_apply _ e y _ he hy0 hy)

end Hadic
