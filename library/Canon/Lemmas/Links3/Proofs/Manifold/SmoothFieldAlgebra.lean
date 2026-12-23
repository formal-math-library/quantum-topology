import Canon.Lemmas.Links3.Proofs.Manifold.WedgeOfForms
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.Fields
import Canon.Published3.Manifold.DeRhamAlgebra

/-!
# Smooth families of fields of forms and the de Rham algebra

The proof of the Hodge-Riemann relations computes with families of smooth fields of forms on `ℂ^d`,
one in each chart, with a grading and the exterior derivative.  They are the families of elements of
the official de Rham algebra of `ℂ^d`.

## Main definitions and results

* `Published3.Links.SmoothFieldAlgebra.field`: the field of forms of an element of this algebra.
* `Published3.Links.SmoothFieldAlgebra.exists_algEquiv`: the isomorphism of algebras, which respects
  the degrees and the differentials.
-/

open HodgeRiemann
open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.SmoothFieldAlgebra

open CoordinateForms

variable {d : ℕ}

/-- Forms given by their coefficients are families of alternating forms, one in each degree. -/
def alternatingEquiv (d : ℕ) : Form d ≃ₗ[ℝ] ((q : ℕ) → (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) :=
  (Form.exteriorAlgEquiv d).symm.toLinearEquiv.trans
    (ExteriorAlgebra.formsEquiv (covector d) (coordBasis d))

/-- A form has degree `k` if and only if its alternating forms in all other degrees vanish. -/
theorem mem_gr_iff {f : Form d} {k : ℕ} :
    f ∈ Form.gr d k ↔ ∀ q, q ≠ k → alternating q f = 0 := by
  have key : ∀ g : Form d, (∀ q, q ≠ k → alternating q g = 0) → g ∈ Form.gr d k :=
    fun g hg s hs => (GluedAtlas.alternating_apply_card g s).symm.trans (by rw [hg _ hs]; rfl)
  refine ⟨fun hf q hq => ?_, key f⟩
  let g := (alternatingEquiv d).symm (Pi.single k (alternating k f))
  have hg : ∀ q, alternating q g = Pi.single (M := fun q => (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) k
      (alternating k f) q := fun q =>
    congrFun ((alternatingEquiv d).apply_symm_apply _) q
  have hgf : f = g := by
    refine Form.ext fun s => ?_
    by_cases hs : s.card = k
    · subst hs
      refine (GluedAtlas.alternating_apply_card f s).symm.trans
        (Eq.trans ?_ (GluedAtlas.alternating_apply_card g s))
      rw [hg, Pi.single_eq_same]
    · exact (hf s hs).trans (key g (fun q hq => by rw [hg, Pi.single_eq_of_ne hq]) s hs).symm
  rw [hgf, hg, Pi.single_eq_of_ne hq]

/-- Forms with the same alternating forms are equal. -/
theorem ext_alternating {f g : Form d} (h : ∀ q, alternating q f = alternating q g) : f = g :=
  (alternatingEquiv d).injective (funext h)

/-- Forms of the same degree with the same alternating form in this degree are equal. -/
theorem ext_of_mem_gr {f g : Form d} {k : ℕ} (hf : f ∈ Form.gr d k) (hg : g ∈ Form.gr d k)
    (h : alternating k f = alternating k g) : f = g :=
  ext_alternating fun q => by
    obtain rfl | hq := eq_or_ne q k
    · exact h
    · rw [mem_gr_iff.1 hf q hq, mem_gr_iff.1 hg q hq]

/-- The smooth forms on `ℂ^d` of all degrees. -/
abbrev Forms (d : ℕ) : Type := DeRhamForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)

/-- The part of degree `q` of a form, at a point. -/
def part (η : Forms d) (z : Fin d → ℂ) (q : ℕ) : (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ :=
  (η q).1 z

/-- Forms on `ℂ^d` with the same parts are equal. -/
theorem ext_part {η θ : Forms d} (h : ∀ z q, part η z q = part θ z q) : η = θ :=
  DFinsupp.ext fun q => Subtype.ext (funext fun z => h z q)

/-- The field of forms of an element of the de Rham algebra of `ℂ^d`: its alternating forms are the
parts of this element. -/
def field (d : ℕ) : Forms d →ₗ[ℝ] (Fin d → ℂ) → Form d where
  toFun η z := (alternatingEquiv d).symm (part η z)
  map_add' η θ := funext fun z => map_add (alternatingEquiv d).symm (part η z) (part θ z)
  map_smul' c η := funext fun z => map_smul (alternatingEquiv d).symm c (part η z)

/-- The alternating forms of the field of an element are its parts. -/
theorem alternating_field (η : Forms d) (z : Fin d → ℂ) (q : ℕ) :
    alternating q (field d η z) = part η z q :=
  congrFun ((alternatingEquiv d).apply_symm_apply _) q

/-- An element is determined by its field. -/
theorem field_injective : Function.Injective (field d) := fun η θ h =>
  ext_part fun z q => by rw [← alternating_field, ← alternating_field, h]

variable {p q : ℕ}

/-- A homogeneous form as an element of the algebra. -/
abbrev of (p : ℕ) : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p →ₗ[ℝ] Forms d :=
  DeRhamForms.of 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p

/-- The part of a homogeneous form in its degree. -/
theorem part_of (η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p) (z : Fin d → ℂ) :
    part (of p η) z p = η.1 z :=
  congrArg (fun η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p => η.1 z)
    (DeRhamForms.of_apply η)

/-- The field of a homogeneous element has its degree. -/
theorem field_of_mem_gr (η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p)
    (z : Fin d → ℂ) : field d (of p η) z ∈ Form.gr d p :=
  mem_gr_iff.2 fun q hq => by
    rw [alternating_field]
    exact congrArg (fun η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) q => η.1 z)
      (DirectSum.of_eq_of_ne (β := fun q => Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) q)
        p q η hq)

/-- The alternating form of the field of a homogeneous element in its degree. -/
theorem alternating_field_of (η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p)
    (z : Fin d → ℂ) : alternating p (field d (of p η) z) = η.1 z :=
  (alternating_field _ z p).trans (part_of η z)

/-- The field of the product of homogeneous elements. -/
theorem field_of_mul_of (η : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) p)
    (θ : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) q) :
    field d (of p η * of q θ) = field d (of p η) * field d (of q θ) := by
  refine (congrArg (field d) (DeRhamForms.of_mul_of η θ)).trans (funext fun z => ?_)
  refine ext_of_mem_gr (field_of_mem_gr _ z)
    (Form.mul_mem_gr (field_of_mem_gr η z) (field_of_mem_gr θ z)) ?_
  refine Eq.trans ?_ (GluedAtlas.alternating_mul (field_of_mem_gr η z) (field_of_mem_gr θ z)).symm
  rw [alternating_field_of, alternating_field_of η, alternating_field_of θ]
  rfl

/-- Products of fields are products of the elements. -/
theorem field_mul (η θ : Forms d) : field d (η * θ) = field d η * field d θ := by
  induction η using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add η η' h h' => rw [add_mul, map_add, map_add, h, h', add_mul]
  | of p η =>
    induction θ using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add θ θ' h h' => rw [mul_add, map_add, map_add, h, h', mul_add]
    | of q θ => exact field_of_mul_of η θ

/-- The unit has the constant field `1`. -/
theorem field_one : field d 1 = 1 := by
  funext z
  refine ext_of_mem_gr (k := 0) (field_of_mem_gr (DeRhamForms.unit _ _) z) Form.one_mem_gr ?_
  have h : alternating 0 (1 : Form d) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin d → ℂ) (Fin 0) 1 :=
    (congrArg (fun x => ExteriorAlgebra.toForms (covector d) x 0)
      (map_one (Form.exteriorAlgEquiv d).symm)).trans (ExteriorAlgebra.toForms_one_zero _)
  exact (alternating_field_of (DeRhamForms.unit _ _) z).trans h.symm

/-- The fields of elements of the algebra are smooth. -/
theorem contDiff_field (η : Forms d) : ContDiff ℝ ∞ (field d η) := by
  refine contDiff_pi.2 fun s => ?_
  have h1 := (Manifold.isSmoothForm_self_iff _).1 (η s.card).2
  have h2 : (fun z => field d η z s) = fun z =>
      part η z s.card (Form.coordVec ∘ Set.powersetCard.ofFinEmbEquiv.symm ⟨s, rfl⟩) :=
    funext fun z => by
      rw [← alternating_field]
      exact (GluedAtlas.alternating_apply_card _ s).symm
  rw [h2]
  exact (ContinuousAlternatingMap.apply ℝ (Fin d → ℂ) ℝ _).contDiff.comp h1

/-- The alternating forms of degree above the number of real coordinates vanish. -/
theorem alternating_eq_zero (f : Form d) (h : Fintype.card (Coord d) < q) :
    alternating q f = 0 := by
  rw [← Form.sum_smul_monomial f, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul, mem_gr_iff.1 (Form.monomial_mem_gr s) q ((s.card_le_univ.trans_lt h).ne'),
    smul_zero]

/-- Every smooth field of forms is that of an element of the algebra. -/
theorem exists_field_eq {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ ∞ f) :
    ∃ η : Forms d, field d η = f := by
  classical
  let a (q : ℕ) : Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) q :=
    ⟨fun z => alternating q (f z), (Manifold.isSmoothForm_self_iff _).2
      ((alternating q).toContinuousLinearMap.contDiff.comp hf)⟩
  let N := Finset.range (Fintype.card (Coord d) + 1)
  let η : Forms d := DirectSum.mk
    (fun q => Manifold.smoothForms 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ) q) N fun q => a q
  refine ⟨η, funext fun z => ext_alternating fun q => ?_⟩
  rw [alternating_field, part]
  by_cases hq : q ∈ N
  · have h : η q = a q := DirectSum.mk_apply_of_mem hq
    rw [h]
  · have h : η q = 0 := DirectSum.mk_apply_of_notMem hq
    rw [h, alternating_eq_zero (f z) (by simpa [N] using hq)]
    rfl

/-- The exterior derivative of the field of an element is the field of its differential. -/
theorem field_d (η : Forms d) :
    field d (DeRhamForms.d _ _ η) = Form.extD (field d η) := by
  have hd : ∀ (η : Forms d) z, DifferentiableAt ℝ (field d η) z := fun η z =>
    (contDiff_field η).contDiffAt.differentiableAt (by simp)
  induction η using DirectSum.induction_on with
  | zero =>
    funext z
    rw [map_zero, map_zero]
    simp [Form.extD]
  | add η θ h h' =>
    rw [map_add, map_add, map_add, h, h']
    exact (funext fun z => Form.extD_add (hd η z) (hd θ z)).symm
  | of p η =>
    refine (congrArg (field d) (DeRhamForms.d_of η)).trans (funext fun z => ?_)
    refine ext_of_mem_gr (field_of_mem_gr _ z)
      (Form.extD_mem_gr fun w => field_of_mem_gr η w) ?_
    refine (alternating_field_of _ z).trans (Eq.trans ?_
      (alternating_extD (fun _ : Unit => field d (of p η)) () z (hd _ z) p).symm)
    exact congrArg (fun κ : (z : Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin p]→L[ℝ] ℝ =>
      Manifold.extDeriv 𝓘(ℝ, Fin d → ℂ) κ z) (funext fun z => (alternating_field_of η z).symm)

/-- The field of an element has degree `k` if and only if the element has the official degree
`-k`. -/
theorem field_mem_gr_iff {η : Forms d} {k : ℕ} :
    (∀ z, field d η z ∈ Form.gr d k) ↔ η ∈ DeRhamForms.deg _ _ (-k : ℤ) := by
  simp only [mem_gr_iff, alternating_field]
  refine ⟨fun h q hq => Subtype.ext (funext fun z => h z q ?_), fun h z q hq => ?_⟩
  · simpa using hq
  · have h1 : η q = 0 := h q (by simpa using hq)
    rw [part, h1]
    rfl

/-- The algebra map that takes a family of elements of the algebra to the family of their fields. -/
def fieldAlgHom (ι : Type) (d : ℕ) : (ι → Forms d) →ₐ[ℝ] ChartAtlas.smoothForms ι d :=
  AlgHom.ofLinearMap
    { toFun := fun η => ⟨fun σ => field d (η σ), fun σ => contDiff_field (η σ)⟩
      map_add' := fun η θ => Subtype.ext (funext fun σ => map_add (field d) (η σ) (θ σ))
      map_smul' := fun c η => Subtype.ext (funext fun σ => map_smul (field d) c (η σ)) }
    (Subtype.ext (funext fun _ => field_one))
    fun η θ => Subtype.ext (funext fun σ => field_mul (η σ) (θ σ))

/-- **Smooth families of fields of forms are families of elements of the de Rham algebra** of `ℂ^d`.
The family of fields of a family of elements has degree `k` if and only if the elements have the
official degree `-k`, and its differential is the family of fields of the differentials of the
elements. -/
theorem exists_algEquiv (ι : Type) (d : ℕ) :
    ∃ e : (ι → (deRhamAlgebra 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).obj.carrier) ≃ₐ[ℝ]
        ChartAtlas.smoothForms ι d,
      (∀ η σ, (e η).1 σ = field d (η σ)) ∧
      (∀ η k, e η ∈ (ChartAtlas.smoothDifferential ι d).gr k ↔
        ∀ σ, η σ ∈ (deRhamAlgebra 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).obj.deg (-k)) ∧
      ∀ η, (ChartAtlas.smoothDifferential ι d).d (e η) =
        e fun σ => (deRhamAlgebra 𝓘(ℝ, Fin d → ℂ) (Fin d → ℂ)).obj.d (η σ) := by
  refine ⟨AlgEquiv.ofBijective (fieldAlgHom ι d) ⟨fun η θ h => funext fun σ => field_injective
    (congrFun (congrArg Subtype.val h) σ), fun f => ?_⟩, fun η σ => rfl, fun η k => ?_,
    fun η => Subtype.ext (funext fun σ => (field_d (η σ)).symm)⟩
  · choose η hη using fun σ => exists_field_eq (f.2 σ)
    exact ⟨η, Subtype.ext (funext hη)⟩
  · exact forall_congr' fun σ => field_mem_gr_iff

end Published3.Links.SmoothFieldAlgebra
