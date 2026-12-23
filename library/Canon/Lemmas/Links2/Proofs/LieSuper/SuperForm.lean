import Canon.Lemmas.LieSuper.Kac.OspWedge
import Canon.LieSuper.Form
import Canon.LieSuper.HomogeneousBasis

/-!
# Even supersymmetric forms and their Gram matrices

`LieSuper.IsSuperForm` is a condition on a matrix whose rows and columns are indexed by basis
vectors of given degrees.  It holds for the Gram matrix of a bilinear form in a homogeneous basis
of a Lie superalgebra exactly when the form is even and supersymmetric in the official sense.

## Main results

* `Published2.Links.SuperForm.isSuperForm_gram_iff`
-/

namespace Published2.Links.SuperForm

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {ι : Type*}
  {g : LieSuperalgebraB K L}

/-- In a module that is the direct sum of an even and an odd part, a homogeneous vector is a
combination of the vectors of its degree in every basis of homogeneous vectors. -/
theorem mem_span_of_mem_part {part : ZMod 2 → Submodule K L} (h : IsCompl (part 0) (part 1))
    {b : Module.Basis ι K L} {ε : ι → ZMod 2} (hb : ∀ a, b a ∈ part (ε a)) {i : ZMod 2} {x : L}
    (hx : x ∈ part i) : x ∈ Submodule.span K (b '' {a | ε a = i}) := by
  have hdeg : ∀ i j : ZMod 2, j ≠ i → j = i + 1 := by decide
  have hle : ∀ {s : Set ι} {j : ZMod 2}, (∀ a ∈ s, ε a = j) →
      Submodule.span K (b '' s) ≤ part j := fun {s j} hs => by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hs a ha ▸ hb a
  have hx' : x ∈ Submodule.span K (b '' ({a | ε a = i} ∪ {a | ε a = i}ᶜ)) := by
    rw [Set.union_compl_self, Set.image_univ, b.span_eq]
    exact Submodule.mem_top
  rw [Set.image_union, Submodule.span_union] at hx'
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
  have hz₁ : z ∈ part (i + 1) := hle (fun a ha => hdeg i _ ha) hz
  have hz₂ : z ∈ part i := by
    have := (part i).sub_mem hx (hle (fun _ ha => ha) hy)
    rwa [add_sub_cancel_left] at this
  have hz0 : z = 0 := by
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact Submodule.disjoint_def.1 h.disjoint z hz₂ hz₁
    · exact Submodule.disjoint_def.1 h.disjoint z hz₁ hz₂
  rwa [hz0, add_zero]

/-- Two bilinear forms that agree on the basis vectors of degrees `i` and `j` agree on all vectors
of these degrees. -/
theorem eq_of_forall_basis (b : g.HomogeneousBasis ι) {i j : ZMod 2} {B B' : L →ₗ[K] L →ₗ[K] K}
    (h : ∀ a c, b.degree a = i → b.degree c = j →
      B (b.basis a) (b.basis c) = B' (b.basis a) (b.basis c))
    {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) : B x y = B' x y := by
  refine LinearMap.eqOn_span (f := B.flip y) (g := B'.flip y) ?_
    (mem_span_of_mem_part g.isCompl b.mem_part hx)
  rintro _ ⟨a, ha, rfl⟩
  refine LinearMap.eqOn_span (f := B (b.basis a)) (g := B' (b.basis a)) ?_
    (mem_span_of_mem_part g.isCompl b.mem_part hy)
  rintro _ ⟨c, hc, rfl⟩
  exact h a c ha hc

/-- **Even supersymmetric forms agree**: in every homogeneous basis of a Lie superalgebra the Gram
matrix of a bilinear form satisfies `LieSuper.IsSuperForm` exactly when the form is even and
supersymmetric in the official sense. -/
theorem isSuperForm_gram_iff (b : g.HomogeneousBasis ι) (B : LinearMap.BilinForm K L) :
    LieSuper.IsSuperForm b.degree (Matrix.of fun a c => B (b.basis a) (b.basis c)) ↔
      g.IsEvenForm B ∧ g.IsSupersymmetricForm B := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => ⟨?_, ?_⟩, fun i j x y hx hy => ?_⟩
    · exact eq_of_forall_basis (B' := 0) b
        (fun a c ha hc => h.even a c (by rw [ha, hc]; exact zero_ne_one)) hx hy
    · exact eq_of_forall_basis (B' := 0) b
        (fun a c ha hc => h.even a c (by rw [ha, hc]; exact one_ne_zero)) hy hx
    · refine eq_of_forall_basis (B' := (-1 : K) ^ (i.val * j.val) • B.flip) b
        (fun a c ha hc => ?_) hx hy
      have := h.symm c a
      rw [hc, ha, LieSuper.exSign_comm] at this
      exact this
  · rintro ⟨he, hs⟩
    refine ⟨fun a c hac => ?_, fun a c => ?_⟩
    · have ha := b.mem_part a
      have hc := b.mem_part c
      rcases (by decide : ∀ i j : ZMod 2, i ≠ j → i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) _ _ hac with
        ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (he _ (h₁ ▸ ha) _ (h₂ ▸ hc)).1
      · exact (he _ (h₂ ▸ hc) _ (h₁ ▸ ha)).2
    · rw [LieSuper.exSign_comm]
      exact hs _ _ _ _ (b.mem_part c) (b.mem_part a)

/-- Every matrix and every family of degrees come from a bilinear form on a Lie superalgebra and a
homogeneous basis, so that `isSuperForm_gram_iff` says what `LieSuper.IsSuperForm` means in every
case. -/
theorem exists_gram_eq (ε : ι → ZMod 2) (G : Matrix ι ι K) :
    ∃ (g : LieSuperalgebraB K (ι →₀ K)) (b : g.HomogeneousBasis ι)
      (B : LinearMap.BilinForm K (ι →₀ K)),
      b.degree = ε ∧ Matrix.of (fun a c => B (b.basis a) (b.basis c)) = G := by
  let g : LieSuperalgebraB K (ι →₀ K) :=
    { part := fun i => Finsupp.supported K K {a | ε a = i}
      isCompl := by
        have h : {a | ε a = 1} = {a | ε a = 0}ᶜ := by
          ext a
          exact (by decide : ∀ i : ZMod 2, i = 1 ↔ i ≠ 0) (ε a)
        rw [h]
        exact ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.2 (by
          rw [← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ])⟩
      bracket := 0
      bracket_mem := fun _ _ _ _ _ _ => Submodule.zero_mem _
      bracket_skew := by simp
      jacobi := by simp }
  let e : Module.Basis ι K (ι →₀ K) := Finsupp.basisSingleOne
  refine ⟨g, ⟨e, ε, fun a => ?_⟩, e.constr K fun a => e.constr K fun c => G a c, rfl, ?_⟩
  · rw [Finsupp.coe_basisSingleOne]
    exact Finsupp.single_mem_supported K 1 rfl
  · ext a c
    simp [Module.Basis.constr_basis]

end Published2.Links.SuperForm
