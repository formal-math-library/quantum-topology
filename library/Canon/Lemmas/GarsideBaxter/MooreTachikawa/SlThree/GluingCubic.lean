/-
The cubics of the moment maps under gluing.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CompositeQuotient
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CubicMoment
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearIntegral

/-!
# Cubics of moment maps under gluing

A relation between the cubics of two free factors of a gluing holds in the glued algebras modulo
the moment ideal, and relations modulo moments of free factors descend to the gluing by averaging.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.cubicMoment_add_mem`: relations lift along a gluing.
* `GarsideBaxter.MooreTachikawa.SlThree.cubicMoment_eq_of_isGluingAlong`: they descend.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup RightComodule
open SlThree (Lie)

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {α β γ : Type} {X : HamiltonianAlgebra fun _ : α ↦ specialLinear 3}
  {Y : HamiltonianAlgebra fun _ : β ↦ specialLinear 3}
  {Z : HamiltonianAlgebra fun _ : γ ↦ specialLinear 3} {i : α} {j : β}
  {e : {a // a ≠ i} ⊕ {b // b ≠ j} ≃ γ}

/-- The functions invariant modulo the moment ideal of the gluing of `X` and `Y` along `i`, `j`. -/
abbrev gluingInvariants (X : HamiltonianAlgebra fun _ : α ↦ specialLinear 3)
    (Y : HamiltonianAlgebra fun _ : β ↦ specialLinear 3) (i : α) (j : β) :
    Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier) :=
  HamiltonianAlgebra.invariantsModulo (X.reindex (HamiltonianAlgebra.factorLast i)).split
    (Y.reindex ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast j))).split
    (HamiltonianAlgebra.momentIdeal (X.reindex (HamiltonianAlgebra.factorLast i)).split
      (Y.reindex ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast j))).split)

/-- Transporting an algebra to a split family of groups splits it. -/
private theorem cast_eq_split {ι κ : Type} {G : ComplexAlgebraicGroup}
    {A : HamiltonianAlgebra fun _ : ι ⊕ κ ↦ G}
    (h : (fun _ : ι ⊕ κ ↦ G) = Sum.elim (fun _ : ι ↦ G) fun _ : κ ↦ G) :
    (h ▸ A : HamiltonianAlgebra (Sum.elim (fun _ : ι ↦ G) fun _ : κ ↦ G)) = A.split := by
  have hs : HEq A A.split := by
    cases A
    unfold HamiltonianAlgebra.split
    congr 1 <;> first
      | exact h
      | exact heq_of_eq h
      | exact proof_irrel_heq _ _
      | exact HEq.rfl
      | exact Function.hfunext rfl fun x y hxy ↦ by
          obtain rfl := eq_of_heq hxy
          cases x <;> exact HEq.rfl
  have hc : ∀ {F : ι ⊕ κ → ComplexAlgebraicGroup} (h : (fun _ : ι ⊕ κ ↦ G) = F),
      HEq (h ▸ A : HamiltonianAlgebra F) A := by
    rintro _ rfl
    exact HEq.rfl
  exact eq_of_heq ((hc h).trans hs)

set_option maxHeartbeats 2000000 in
/-- A gluing is the composite of the algebras with their factors reordered. -/
private theorem isComposite_of_isGluingAlong {G : ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra fun _ : α ↦ G} {Y : HamiltonianAlgebra fun _ : β ↦ G}
    {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    (h : HamiltonianAlgebra.IsGluingAlong X Y Z i j e) :
    HamiltonianAlgebra.IsComposite (X.reindex (HamiltonianAlgebra.factorLast i)).split
      (Y.reindex ((Equiv.sumComm _ _).trans (HamiltonianAlgebra.factorLast j))).split
      (Z.reindex e).split := by
  obtain ⟨a, b, c, hX, hY, hZ, -, h⟩ := h
  obtain rfl : a = fun _ ↦ G := funext fun x ↦ (congrFun hX (.inl x)).symm
  obtain rfl : G = b := congrFun hX (.inr ())
  obtain rfl : c = fun _ ↦ G := funext fun x ↦ (congrFun hY (.inr x)).symm
  rw [← cast_eq_split (G := G) hX, ← cast_eq_split (G := G) hY, ← cast_eq_split (G := G) hZ]
  exact h not_false

/-- Opposite cubics of two free factors of a gluing are opposite modulo the moments of the glued
factor moved by any point of the other algebra. -/
theorem cubicMoment_add_mem (h : HamiltonianAlgebra.IsGluingAlong X Y Z i j e)
    {a b : {a // a ≠ i}}
    (hab : cubicMoment (Z.action (e (.inl a))).comoment +
      cubicMoment (Z.action (e (.inl b))).comoment = 0)
    (ψ : Y.carrier →ₐ[ℂ] ℂ) :
    cubicMoment (X.action a).comoment + cubicMoment (X.action b).comoment ∈
      Ideal.span (Set.range fun ξ ↦
        (X.action i).comoment ξ + algebraMap ℂ X.carrier (ψ ((Y.action j).comoment ξ))) := by
  obtain ⟨π, -, hker, -, -, -, hcom, -⟩ := isComposite_of_isGluingAlong h
  let inc : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier := Algebra.TensorProduct.includeLeft
  let π' : gluingInvariants X Y i j →ₐ[ℂ] Z.carrier := π
  let φ : {a // a ≠ i} → Lie →ₗ[ℂ] gluingInvariants X Y i j := fun c ↦
    (inc.toLinearMap ∘ₗ (X.action c).comoment).codRestrict
      (Subalgebra.toSubmodule (gluingInvariants X Y i j)) fun ξ ↦ by
        obtain ⟨r, hr, -⟩ := hcom c ξ
        exact (show inc ((X.action c).comoment ξ) = r.1 from hr.symm) ▸ r.2
  have hπ : ∀ c, π'.toLinearMap ∘ₗ φ c = (Z.action (e (.inl c))).comoment := fun c ↦
    LinearMap.ext fun ξ ↦ by
      obtain ⟨r, hr, hr'⟩ := hcom c ξ
      exact (congrArg π' (Subtype.ext hr.symm)).trans hr'
  have hz : π' (cubicMoment (φ a) + cubicMoment (φ b)) = 0 := by
    rw [map_add, map_cubicMoment, map_cubicMoment, hπ, hπ]
    exact hab
  let ev : X.carrier ⊗[ℂ] Y.carrier →ₐ[ℂ] X.carrier :=
    Algebra.TensorProduct.lift (AlgHom.id ℂ _) ((Algebra.ofId ℂ X.carrier).comp ψ)
      fun _ _ ↦ Commute.all _ _
  have hval : ∀ c, (ev.comp (gluingInvariants X Y i j).val).toLinearMap ∘ₗ φ c =
      (X.action c).comoment := fun c ↦ LinearMap.ext fun ξ ↦ by
    change ev ((X.action c).comoment ξ ⊗ₜ 1) = _
    simp [ev]
  have hev : ev ((cubicMoment (φ a) + cubicMoment (φ b) : _) : X.carrier ⊗[ℂ] Y.carrier) =
      cubicMoment (X.action a).comoment + cubicMoment (X.action b).comoment := by
    refine (map_add (ev.comp (gluingInvariants X Y i j).val) _ _).trans ?_
    rw [map_cubicMoment, map_cubicMoment, hval, hval]
  rw [← hev, ← Ideal.mem_comap]
  have hI : Ideal.span (Set.range fun p : Σ _ : Unit, Lie ↦
      (X.action i).comoment p.2 ⊗ₜ[ℂ] (1 : Y.carrier) +
        (1 : X.carrier) ⊗ₜ[ℂ] (Y.action j).comoment p.2) ≤
      (Ideal.span (Set.range fun ξ ↦ (X.action i).comoment ξ +
        algebraMap ℂ X.carrier (ψ ((Y.action j).comoment ξ)))).comap ev := by
    rw [Ideal.span_le]
    rintro _ ⟨⟨_, ξ⟩, rfl⟩
    refine Ideal.subset_span ⟨ξ, ?_⟩
    simp [ev, Algebra.ofId_apply]
  exact hI ((hker _).mp hz)

/-- If the difference of the cubics of two free factors of a gluing lies in the ideal of the
differences of their moments from the values at a point of the glued algebra, these values have
the same cubic. -/
theorem cubicMoment_eq_of_isGluingAlong (h : HamiltonianAlgebra.IsGluingAlong X Y Z i j e)
    {a b : {a // a ≠ i}} (χ : Z.carrier →ₐ[ℂ] ℂ)
    (hmem : cubicMoment (X.action a).comoment - cubicMoment (X.action b).comoment ∈
      Ideal.span
        ((Set.range fun ξ ↦ (X.action a).comoment ξ -
            algebraMap ℂ X.carrier (χ ((Z.action (e (.inl a))).comoment ξ))) ∪
          Set.range fun ξ ↦ (X.action b).comoment ξ -
            algebraMap ℂ X.carrier (χ ((Z.action (e (.inl b))).comoment ξ)))) :
    cubicMoment (χ.toLinearMap ∘ₗ (Z.action (e (.inl a))).comoment) =
      cubicMoment (χ.toLinearMap ∘ₗ (Z.action (e (.inl b))).comoment) := by
  obtain ⟨π, -, -, -, -, -, hcom, -⟩ := isComposite_of_isGluingAlong h
  have : Algebra.Smooth ℂ (specialLinear 3).functions := SpecialLinearFunctions.smooth
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 3
  let d := (X.action i).tensor (Y.action j)
  let S := d.isAlgebraCoaction.invariantSubalgebra
  let inc : X.carrier →ₐ[ℂ] X.carrier ⊗[ℂ] Y.carrier := Algebra.TensorProduct.includeLeft
  have hfix : ∀ (c : {a // a ≠ i}) ξ, inc ((X.action c).comoment ξ) ∈ S := fun c ξ ↦
    d.mem_invariants fun g ↦ by
      rw [HamiltonianAction.tensor_act]
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (X.act_comoment i c c.2.symm g ξ)
        (map_one ((Y.action j).act g))
  let φ : {a // a ≠ i} → Lie →ₗ[ℂ] S := fun c ↦
    (inc.toLinearMap ∘ₗ (X.action c).comoment).codRestrict (Subalgebra.toSubmodule S) (hfix c)
  let π' : gluingInvariants X Y i j →ₐ[ℂ] Z.carrier := π
  have hle : S ≤ gluingInvariants X Y i j := fun z hz k g ↦ by
      change Algebra.TensorProduct.map ((X.action i).act g) ((Y.action j).act g) z - z ∈ _
      rw [← HamiltonianAction.tensor_act, d.act_of_mem_invariants g hz, sub_self]
      exact Submodule.zero_mem _
  let σ : S →ₐ[ℂ] ℂ := χ.comp (π'.comp (Subalgebra.inclusion hle))
  have hσ : ∀ c, σ.toLinearMap ∘ₗ φ c = χ.toLinearMap ∘ₗ (Z.action (e (.inl c))).comoment :=
    fun c ↦ LinearMap.ext fun ξ ↦ by
      obtain ⟨r, hr, hr'⟩ := hcom c ξ
      exact congrArg χ ((congrArg π' (Subtype.ext hr.symm)).trans hr')
  set gens := (Set.range fun ξ ↦ (X.action a).comoment ξ -
      algebraMap ℂ X.carrier (χ ((Z.action (e (.inl a))).comoment ξ))) ∪
    Set.range fun ξ ↦ (X.action b).comoment ξ -
      algebraMap ℂ X.carrier (χ ((Z.action (e (.inl b))).comoment ξ))
  have hgen : ∀ x ∈ inc '' gens, ∃ hx : x ∈ S, σ ⟨x, hx⟩ = 0 := by
    have one : ∀ (c : {a // a ≠ i}) ξ, ∃ hx : inc ((X.action c).comoment ξ -
        algebraMap ℂ X.carrier (χ ((Z.action (e (.inl c))).comoment ξ))) ∈ S,
        σ ⟨_, hx⟩ = 0 := fun c ξ ↦ by
      let w : S := φ c ξ - algebraMap ℂ S (χ ((Z.action (e (.inl c))).comoment ξ))
      have hw : inc ((X.action c).comoment ξ -
          algebraMap ℂ X.carrier (χ ((Z.action (e (.inl c))).comoment ξ))) = w := by
        rw [map_sub, AlgHom.commutes]
        rfl
      refine ⟨hw ▸ w.2, (congrArg σ (Subtype.ext hw)).trans ?_⟩
      rw [map_sub, AlgHom.commutes]
      exact sub_eq_zero.2 (LinearMap.congr_fun (hσ c) ξ)
    rintro _ ⟨_, ⟨ξ, rfl⟩ | ⟨ξ, rfl⟩, rfl⟩
    · exact one a ξ
    · exact one b ξ
  let D : S := cubicMoment (φ a) - cubicMoment (φ b)
  have hD : (D : X.carrier ⊗[ℂ] Y.carrier) =
      inc (cubicMoment (X.action a).comoment - cubicMoment (X.action b).comoment) := by
    change S.val (cubicMoment (φ a) - cubicMoment (φ b)) = _
    rw [map_sub, map_sub, map_cubicMoment, map_cubicMoment, map_cubicMoment, map_cubicMoment]
    rfl
  have hspan := d.isAlgebraCoaction.mem_span_invariants hμ (fun x hx ↦ (hgen x hx).1) D.2 (by
    rw [hD, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem inc hmem)
  have hzero : ∀ x ∈ Submodule.span S (inc '' gens), ∃ hx : x ∈ S, σ ⟨x, hx⟩ = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => exact ⟨zero_mem _, map_zero σ⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hy, hy'⟩ := hy
      refine ⟨add_mem hx hy, (map_add σ ⟨x, hx⟩ ⟨y, hy⟩).trans ?_⟩
      rw [hx', hy', add_zero]
    | smul r x _ hx =>
      obtain ⟨hx, hx'⟩ := hx
      refine ⟨S.mul_mem r.2 hx, (map_mul σ r ⟨x, hx⟩).trans ?_⟩
      rw [hx', mul_zero]
  obtain ⟨_, h0⟩ := hzero _ hspan
  rw [← sub_eq_zero, ← hσ a, ← hσ b, ← map_cubicMoment, ← map_cubicMoment, ← map_sub]
  exact h0

end GarsideBaxter.MooreTachikawa.SlThree
