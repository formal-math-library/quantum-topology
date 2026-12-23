/-
The action of a three-torus on instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Action
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureRank

/-!
# The action of a three-torus

The instanton homology of the product of a torus with the circle is the sum of two lines, for the
values `2` and `-2` of a point.  If it acts on the homology of a closed three-manifold and some
class acts as a number on each degree, then every class that is not zero acts injectively on the
part of the homology for one of these two values.

## Main results

* `FurtherProofs.SingularDetection.finrank_maxGenEigenspace_muPoint`: the two lines.
* `FurtherProofs.SingularDetection.exists_forall_eq_zero_of_value_family`: **the action** of
  several three-tori.
* `FurtherProofs.SingularDetection.exists_forall_eq_zero_of_value`: the case of one.
-/

open scoped Manifold ContDiff
open Function Module InstantonFloer.Admissible FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherProofs.SingularDetection

/-- The operator of a point on the product of a torus with the circle has the values `2` and `-2`
only, and its eigenspaces are lines. -/
theorem finrank_maxGenEigenspace_muPoint (L : Laws) {A : Marked} {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {θ : A.Y → ℂ}
    (hθ : IsOddSurface A.curve θ 1) (hS : IsProduct S θ) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) (p : ℂ) :
    finrank ℂ ↥(End.maxGenEigenspace d.muPoint p) ≤ 1 ∧
      (End.maxGenEigenspace d.muPoint p ≠ ⊥ → p = 2 ∨ p = -2) := by
  have := A.finiteDimensional_homology d
  have h1 {p : ℂ} (hp : End.maxGenEigenspace d.muPoint p ≠ ⊥) : p = 2 ∨ p = -2 := by
    by_cases h2 : p = 2
    · exact .inl h2
    · obtain ⟨z, hz⟩ := exists_jointEigenspace_ne_bot (L.commute_muPoint d hθ.toIsCircleMap) hp
      exact .inr (L.exists_eq_two_mul_I hθ d h2 hz).1
  refine ⟨?_, h1⟩
  have h2 : topEigenspace (d.muOfMap θ) d.muPoint (1 : ℕ) = End.maxGenEigenspace d.muPoint 2 := by
    rw [topEigenspace, Nat.cast_one, Int.cast_one, mul_one, sub_self]
    refine inf_eq_right.2 (maxGenEigenspace_le_of_forall (L.commute_muPoint d hθ.toIsCircleMap)
      fun w hw => ?_)
    obtain ⟨k, hk, rfl⟩ := L.exists_eq_two_mul hθ d hw
    obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
    simp
  by_cases h0 : End.maxGenEigenspace d.muPoint p = ⊥
  · exact (congrArg (fun T : Submodule ℂ _ => finrank ℂ ↥T) h0).trans_le (by simp)
  · have h3 := finrank_homology_eq L hθ d (h1 h0)
    have h4 := finrank_homology_eq L hθ d (.inl rfl)
    have h5 : finrank ℂ ↥(End.maxGenEigenspace d.muPoint 2) = 1 :=
      h2 ▸ L.finrank_topEigenspace one_pos hθ hS d
    omega

/-- A class of `A` and classes of `K`. -/
private def family {A K : FloerSlice} {ι : Type} (x : A.homology) (z : ι → K.homology)
    (i : Unit ⊕ ι) : (Sum.elim (fun _ => A) (fun _ => K) i).homology :=
  Sum.rec (fun _ => x) z i

variable {A K : FloerSlice} {ι : Type}

private theorem update_family_inl [DecidableEq ι] (x x' : A.homology) (z : ι → K.homology) :
    update (family x z) (.inl ()) x' = family x' z := by
  funext i
  rcases i with ⟨⟩ | i
  · exact update_self _ _ _
  · exact update_of_ne (by simp) _ _

private theorem update_family_inr [DecidableEq ι] (x : A.homology) (z : ι → K.homology) (a : ι)
    (y : K.homology) :
    update (family x z) (.inr a) y = family x (update z a y) := by
  funext i
  rcases i with ⟨⟩ | i
  · exact update_of_ne (by simp) _ _
  · by_cases h : i = a
    · subst h
      exact (update_self _ _ _).trans (update_self (β := fun _ => K.homology) _ _ _).symm
    · exact (update_of_ne (by simpa using h) _ _).trans (update_of_ne h _ _).symm

/-- In the values of a connected bordism the classes of one incoming end act on those of another. -/
private theorem exists_value_pairing [DecidableEq ι] (V : Values) [Finite ι] {κ : Type} [Finite κ]
    {N' : κ → FloerSlice} (R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : ι => K) N')
    [PreconnectedSpace R.Space] (a : ι) (z : ι → K.homology) (ξ : ∀ k, Dual ℂ (N' k).homology) :
    ∃ f : K.homology →ₗ[ℂ] A.homology →ₗ[ℂ] ℂ,
      (∀ v x, f (K.orientation.muPoint v) x = f v (A.orientation.muPoint x)) ∧
        ∀ v x, f v x = V.value R (family x (update z a v)) ξ := by
  classical
  let g (x : ∀ i, (Sum.elim (fun _ : Unit => A) (fun _ : ι => K) i).homology) : ℂ := V.value R x ξ
  have h1 (x x' : A.homology) (v : K.homology) :
      g (update (family x (update z a v)) (.inl ()) x') = g (family x' (update z a v)) :=
    congrArg g (update_family_inl _ _ _)
  have h2 (x : A.homology) (v : K.homology) :
      g (update (family x z) (.inr a) v) = g (family x (update z a v)) :=
    congrArg g (update_family_inr _ _ _ _)
  refine ⟨LinearMap.mk₂ ℂ (fun v x => g (family x (update z a v))) (fun v v' x => ?_)
    (fun c v x => ?_) (fun v x x' => ?_) fun c v x => ?_, fun v x => ?_, fun v x => rfl⟩
  · exact (h2 x (v + v')).symm.trans ((congrArg (· ξ)
      ((V.value R).map_update_add (family x z) (.inr a) v v')).trans
        (congrArg₂ (· + ·) (h2 x v) (h2 x v')))
  · exact (h2 x (c • v)).symm.trans ((congrArg (· ξ)
      ((V.value R).map_update_smul (family x z) (.inr a) c v)).trans (congrArg (c • ·) (h2 x v)))
  · exact (h1 x (x + x') v).symm.trans ((congrArg (· ξ)
      ((V.value R).map_update_add (family x (update z a v)) (.inl ()) x x')).trans
        (congrArg₂ (· + ·) (h1 x x v) (h1 x x' v)))
  · exact (h1 x (c • x) v).symm.trans ((congrArg (· ξ)
      ((V.value R).map_update_smul (family x (update z a v)) (.inl ()) c x)).trans
        (congrArg (c • ·) (h1 x x v)))
  · have hA : (R.incoming (.inl ())).target.Nonempty := by
      have y : A.Space := Classical.arbitrary _
      exact ⟨_, (R.incoming (.inl ())).map_source (x := (-1, y))
        ((R.source_incoming (.inl ())).ge (neg_one_lt_zero : (-1 : ℝ) < 0))⟩
    have hK : (R.incoming (.inr a)).target.Nonempty := by
      have y : K.Space := Classical.arbitrary _
      exact ⟨_, (R.incoming (.inr a)).map_source (x := (-1, y))
        ((R.source_incoming (.inr a)).ge (neg_one_lt_zero : (-1 : ℝ) < 0))⟩
    obtain ⟨y, hy⟩ := hA
    obtain ⟨y', hy'⟩ := hK
    have h3 := V.value_muPoint (X := R) (family x (update z a v)) ξ (.inl (.inr a)) (.inl (.inl ()))
      y' hy' y hy (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    have h4 : g (update (family x (update z a v)) (.inr a)
        (K.orientation.muPoint (update z a v a))) = g (family (A.orientation.muPoint x)
          (update z a v)) := h3.trans (h1 x _ v)
    rw [update_self] at h4
    exact (congrArg g ((update_family_inr _ _ _ _).trans
      (congrArg (family x) (update_idem _ _ _)))).symm.trans h4

/-- **The action of several three-tori.**  Let the bordism `R` from `A` and copies of the
three-torus `K` to `A` become the cylinder over `A` when its ends at the copies are closed.  Then
every class `y ≠ 0` of `K`, put at all copies, acts injectively on the part of the homology of `A`
for the value `2` of a point, or on that for `-2`. -/
theorem exists_forall_eq_zero_of_value_family (L : Laws) (V : Values) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {θ : K.Space → ℂ} (hθ : IsOddSurface K.marked.curve θ 1) (hS : IsProduct S θ) [Finite ι]
    [Nonempty ι] {C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : ι => K)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : ι => K)
      (Sum.elim (fun _ : Unit => A) noSlice)} [PreconnectedSpace R.Space]
    {X : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A)}
    {left right c c'} (h : X.IsComposite C R left right c c') (hX : V.IsPairing X)
    {y : K.homology} (hy : y ≠ 0) : ∃ p : ℂ, (p = 2 ∨ p = -2) ∧
      ∀ x ∈ End.maxGenEigenspace A.orientation.muPoint p,
        (∀ q ξ, FloerSlice.HasDualDegree ξ q →
          V.value R (Sum.rec (fun _ => x) fun _ => y) ξ = 0) → x = 0 := by
  classical
  have := Fintype.ofFinite ι
  have := K.marked.finiteDimensional_homology K.orientation
  obtain ⟨p, hp, r, hr⟩ := exists_forall_apply_eq_smul (P := A.orientation.muPoint) (W := ℂ)
    (fun p => (finrank_maxGenEigenspace_muPoint L hθ hS K.orientation p).1) hy
  refine ⟨p, (finrank_maxGenEigenspace_muPoint L hθ hS K.orientation p).2 hp,
    fun x hx hx0 => ?_⟩
  have h1 {q ξ} (hξ : FloerSlice.HasDualDegree ξ q) (s : Finset ι) : ∀ z : ι → K.homology,
      (∀ i ∉ s, z i = y) → V.value R (family x z) ξ = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro z hz
      obtain rfl : z = fun _ => y := funext fun i => hz i (Finset.notMem_empty i)
      exact hx0 q ξ hξ
    | insert a s ha ih =>
      intro z hz
      obtain ⟨f, hf, hfR⟩ := exists_value_pairing V R a z ξ
      have h2 := hr f hf (z a) x hx
      rw [hfR, hfR, update_eq_self, ih (update z a y) fun i hi => ?_, smul_zero] at h2
      · exact h2
      · by_cases hia : i = a
        · rw [hia, update_self]
        · rw [update_of_ne hia, hz i (by simp [hia, hi])]
  obtain ⟨t, ht⟩ := V.exists_degree R
  obtain ⟨y₀⟩ : Nonempty K.Space := inferInstance
  obtain ⟨a₀⟩ : Nonempty ι := inferInstance
  have : Nonempty C.Space := ⟨C.outgoing (.inr a₀) (0, y₀)⟩
  have : Nonempty R.Space := ⟨R.incoming (.inr a₀) (0, y₀)⟩
  obtain ⟨σ, -, key⟩ := V.value_composite h
  obtain ⟨β, _, b, d, hb, -⟩ := K.exists_basis
  obtain ⟨β', _, b', d', -, hb'⟩ := A.exists_basis
  obtain ⟨e, he, he'⟩ := hX
  have h2 (j : ZMod 2) (x' : A.homology) (hx' : x' ∈ A.part j)
      (h0 : ∀ (z : ι → β) q ξ, FloerSlice.HasDualDegree ξ q →
        V.value R (family x' fun i => b (z i)) ξ = 0) : x' = 0 := by
    refine b'.ext_elem fun i => (?_ : b'.coord i x' = _).trans (map_zero (b'.coord i)).symm
    have h3 := he' j (d' i) x' hx' (b'.coord i) (hb' i)
    refine (mul_eq_zero.1 (h3.symm.trans ?_)).resolve_left (he j (d' i))
    refine (key (β' := fun _ => Unit) (fun _ => b) (fun k => k.elim) (fun _ => d) (fun _ _ => 0)
      (fun _ => hb) (fun k => k.elim) _ _ (fun _ => j) (fun _ => d' i) ?_ ?_).trans
        (Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => mul_eq_zero_of_right _
          (h0 z (fun _ => d' i) _ ?_))
    · rintro (⟨⟨⟩⟩ | ⟨⟩)
      exact hx'
    · rintro (⟨⟨⟩⟩ | ⟨⟩)
      exact hb' i
    · rintro (⟨⟩ | ⟨⟨⟩⟩)
      exact hb' i
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := Submodule.mem_sup.1
    ((A.isCompl_part 0).sup_eq_top.ge (Submodule.mem_top (x := x)))
  have h4 (z : ι → β) {q ξ} (hξ : FloerSlice.HasDualDegree ξ q) :
      V.value R (family x₀ fun i => b (z i)) ξ = 0 ∧
        V.value R (family x₁ fun i => b (z i)) ξ = 0 := by
    have h5 : V.value R (family x₀ fun i => b (z i)) ξ + V.value R (family x₁ fun i => b (z i)) ξ =
        0 := by
      refine Eq.trans ?_ (h1 hξ Finset.univ (fun i => b (z i)) fun i hi =>
        absurd (Finset.mem_univ i) hi)
      rw [← update_family_inl x₀ x₀, ← update_family_inl x₀ x₁, ← update_family_inl x₀ (x₀ + x₁)]
      exact congrArg (· ξ) ((V.value R).map_update_add _ _ _ _).symm
    have h6 {j : ZMod 2} {x' : A.homology} (hx' : x' ∈ A.part j)
        (hx0 : V.value R (family x' fun i => b (z i)) ξ ≠ 0) : ∑ k, q k = j + ∑ i, d (z i) + t := by
      refine (ht _ ξ (Sum.elim (fun _ => j) fun i => d (z i)) q ?_ hξ hx0).trans ?_
      · rintro (⟨⟩ | i)
        exacts [hx', hb (z i)]
      · simp
    by_cases h7 : V.value R (family x₀ fun i => b (z i)) ξ = 0
    · exact ⟨h7, by rwa [h7, zero_add] at h5⟩
    · have h8 : V.value R (family x₁ fun i => b (z i)) ξ ≠ 0 := fun h =>
        h7 (by rwa [h, add_zero] at h5)
      have h9 := (h6 h₀ h7).symm.trans (h6 h₁ h8)
      simp at h9
  rw [h2 0 x₀ h₀ fun z q ξ hξ => (h4 z hξ).1, h2 1 x₁ h₁ fun z q ξ hξ => (h4 z hξ).2, zero_add]

/-- **The action of the three-torus.**  Let the bordism `R` from `A` and the three-torus `K` to `A`
become the cylinder over `A` when its end at `K` is closed.  Then every class `y ≠ 0` of `K` acts
injectively on the part of the homology of `A` for the value `2` of a point, or on that for `-2`. -/
theorem exists_forall_eq_zero_of_value (L : Laws) (V : Values) {A K : FloerSlice} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {θ : K.Space → ℂ} (hθ : IsOddSurface K.marked.curve θ 1) (hS : IsProduct S θ)
    {C : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K)}
    {R : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => K)
      (Sum.elim (fun _ : Unit => A) noSlice)} [PreconnectedSpace R.Space]
    {X : Bordism (Sum.elim noSlice fun _ : Unit => A) (Sum.elim noSlice fun _ : Unit => A)}
    {left right c c'} (h : X.IsComposite C R left right c c') (hX : V.IsPairing X)
    {y : K.homology} (hy : y ≠ 0) : ∃ p : ℂ, (p = 2 ∨ p = -2) ∧
      ∀ x ∈ End.maxGenEigenspace A.orientation.muPoint p,
        (∀ q ξ, FloerSlice.HasDualDegree ξ q → V.value R (FloerSlice.pair x y) ξ = 0) → x = 0 :=
  exists_forall_eq_zero_of_value_family L V hθ hS h hX hy

end FurtherProofs.SingularDetection
