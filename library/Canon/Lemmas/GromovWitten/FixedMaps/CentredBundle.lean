/-
The torus bundle of the obstructions with given values at the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.LocusAlgebra
import Canon.Lemmas.GromovWitten.FixedMaps.MarkFibres

/-!
# The bundle of the obstructions with given values at the discs

Discs are joined to the domain `C` of a fixed stable map `f` to the resolved conifold `X`.  Let `E`
be the sheaf of the sections of `f^*TX` with values in a line of the normal bundle at the discs.  We
show that the spaces `H¹(C, E)` for all maps with a numbered graph form a torus bundle.

## Main result

* `GromovWitten.FixedMaps.exists_hasFibres_centredObstructions`
-/

open Filter Function Matrix Module Set Topology GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

/-- The dual of a direct sum of three spaces. -/
theorem exists_dual_equiv_prod {W₁ W₂ W₃ M : Type*} [AddCommMonoid W₁] [Module ℂ W₁]
    [AddCommMonoid W₂] [Module ℂ W₂] [AddCommMonoid W₃] [Module ℂ W₃] [AddCommMonoid M] [Module ℂ M]
    {f₁ : W₁ →ₗ[ℂ] M} {f₂ : W₂ →ₗ[ℂ] M} {f₃ : W₃ →ₗ[ℂ] M}
    (h : Bijective (f₁.coprod (f₂.coprod f₃))) :
    ∃ E : Dual ℂ M ≃ₗ[ℂ] Dual ℂ W₁ × Dual ℂ W₂ × Dual ℂ W₃,
      ∀ x, E x = (x ∘ₗ f₁, x ∘ₗ f₂, x ∘ₗ f₃) :=
  ⟨(LinearEquiv.ofBijective _ h).dualMap ≪≫ₗ (dualProdDualEquivDual ℂ W₁ (W₂ × W₃)).symm ≪≫ₗ
    (LinearEquiv.refl ℂ _).prodCongr (dualProdDualEquivDual ℂ W₂ W₃).symm, fun x => by
      refine Prod.ext (LinearMap.ext fun y => ?_) (Prod.ext (LinearMap.ext fun y => ?_)
        (LinearMap.ext fun y => ?_))
      all_goals simp [dualProdDualEquivDual]⟩

variable {g d h n : ℕ}

namespace StableMap

variable (F : StableMap g (h + n) d)

/-- The differentials with values in the dual of a line bundle in the normal bundle. -/
abbrev NormalForms : Type :=
  markForms F.curve.node F.toFun (-(-1)) (discMarks F)

/-- The differentials with the components `x θ` and `y θ` along the normal bundle, in the
coordinates of the discs. -/
def ofNormal (x y : ℂ) : F.NormalForms →ₗ[ℂ] F.DiscForms :=
  LinearMap.pi fun
    | 0 => 0
    | 1 => y • LinearMap.id
    | 2 => x • LinearMap.id

/-- A combination of the components of a differential along the normal bundle. -/
def toNormal (x y : ℂ) : F.DiscForms →ₗ[ℂ] F.NormalForms :=
  x • (LinearMap.id : F.NormalForms →ₗ[ℂ] _) ∘ₗ LinearMap.proj 2 +
    y • (LinearMap.id : F.NormalForms →ₗ[ℂ] _) ∘ₗ LinearMap.proj 1

/-- The differentials along the sphere. -/
def ofSphere : markForms F.curve.node F.toFun (-2) (discMarks F) →ₗ[ℂ] F.DiscForms :=
  LinearMap.pi fun
    | 0 => LinearMap.id
    | 1 => 0
    | 2 => 0

variable {F} {v : Fin 3 → ℂ}

theorem mem_centredForms_span (hv : v 2 = 0) {θ : F.DiscForms} : θ ∈ F.centredForms (ℂ ∙ v) ↔
    ∀ j : Fin h, markResidues _ _ _ _ (F.toNormal (v 0) (v 1) θ)
      ⟨F.curve.mark (j.castAdd n), mem_range_self j⟩ = 0 := by
  refine mem_centredForms.trans (forall_congr' fun j => Iff.trans ⟨fun h => h v
    (Submodule.mem_span_singleton_self v), fun h w hw => ?_⟩ (iff_of_eq (congrArg (· = 0) ?_)))
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [dotProduct_smul, h, smul_zero]
  · rw [dotProduct, Fin.sum_univ_three, hv, mul_zero, add_zero, toNormal, LinearMap.add_apply,
      map_add, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, mul_comm,
      mul_comm _ (v 1)]
    rfl

theorem toNormal_ofNormal (x y x' y' : ℂ) (θ : F.NormalForms) :
    F.toNormal x y (F.ofNormal x' y' θ) = (x * x' + y * y') • θ := by
  rw [add_smul, mul_smul, mul_smul]
  rfl

theorem toNormal_ofSphere (x y : ℂ) (θ) : F.toNormal x y (F.ofSphere θ) = 0 := by
  refine Eq.trans (b := x • (0 : F.NormalForms) + y • (0 : F.NormalForms)) rfl ?_
  rw [smul_zero, smul_zero, add_zero]

/-- A differential by a combination of its components along the normal bundle and the rest. -/
theorem ofNormal_add_ofNormal {x y r s : ℂ} (h : x * s - y * r = 1) (θ : F.DiscForms) :
    F.ofNormal s (-r) (F.toNormal x y θ) +
      (F.ofNormal (-y) x (F.toNormal r s θ) + F.ofSphere (θ 0)) = θ := by
  have h1 (a b : F.NormalForms) : s • (x • a + y • b) + (-y • (r • a + s • b) + 0) = a :=
    Eq.trans (b := (x * s - y * r) • a) (by module) (by rw [h, one_smul])
  have h2 (a b : F.NormalForms) : -r • (x • a + y • b) + (x • (r • a + s • b) + 0) = b :=
    Eq.trans (b := (x * s - y * r) • b) (by module) (by rw [h, one_smul])
  funext i
  fin_cases i
  · exact (zero_add _).trans (zero_add (θ 0))
  · exact h2 (θ 2) (θ 1)
  · exact h1 (θ 2) (θ 1)

end StableMap

variable {a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- Linear combinations of converging differentials converge. -/
theorem TendsToMarkForm.smul_add_smul {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}
    {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    {θ η : ∀ k, markForms (D k).map.curve.node (D k).map.toFun l (discMarks (D k).map)}
    {θ₀ η₀ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)}
    (hθ : TendsToMarkForm φ θ θ₀) (hη : TendsToMarkForm φ η η₀) (x y : ℂ) :
    TendsToMarkForm φ (fun k => x • θ k + y • η k) (x • θ₀ + y • η₀) where
  curve v hv := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, map_add,
      map_smul]
    exact ((hθ.curve v hv).smul tendsto_const_nhds).add
      ((hη.curve v hv).smul tendsto_const_nhds)
  cover i z hz := by
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, map_add,
      map_smul]
    exact ((hθ.cover i z hz).const_smul x).add ((hη.cover i z hz).const_smul y)

/-- The torus and the differentials along the normal bundle. -/
theorem AssembledMap.discAction_ofNormal (A : AssembledMap Γ m) {t w : ℂ} {α : Fin 3 → ℂ} {x y : ℂ}
    (hx : x * α 2 = x * w) (hy : y * α 1 = y * w) (θ : A.map.NormalForms) :
    A.discAction t α (A.map.ofNormal x y θ) =
      A.map.ofNormal x y (A.markAction t (-w) (-(-1)) θ) := by
  have h1 {x a : ℂ} (h : x * a = x * w) (θ : A.map.NormalForms) :
      A.markAction t (-a) (-(-1)) (x • θ) = x • A.markAction t (-w) (-(-1)) θ := by
    obtain rfl | hx := eq_or_ne x 0
    · rw [zero_smul, zero_smul, map_zero]
    · rw [map_smul, mul_left_cancel₀ hx h]
  funext i
  fin_cases i
  · exact map_zero (A.markAction t (-α 0) (-lineDegree 0))
  · exact h1 hy θ
  · exact h1 hx θ

theorem AssembledMap.discAction_ofSphere (A : AssembledMap Γ m) (t : ℂ) (α : Fin 3 → ℂ) (θ) :
    A.discAction t α (A.map.ofSphere θ) = A.map.ofSphere (A.markAction t (-α 0) (-2) θ) := by
  funext i
  fin_cases i
  · rfl
  · exact map_zero (A.markAction t (-α 1) (-lineDegree 1))
  · exact map_zero (A.markAction t (-α 2) (-lineDegree 2))

theorem AssembledMap.Iso.pullDiscForms_ofNormal {A A' : AssembledMap Γ m} (I : A.Iso A') (x y : ℂ)
    (θ : A'.map.NormalForms) : I.pullDiscForms (A'.map.ofNormal x y θ) =
      A.map.ofNormal x y (I.isIso.pullMarkForms (-(-1)) θ) := by
  funext i
  fin_cases i
  · exact map_zero (I.isIso.pullMarkForms (-lineDegree 0))
  · exact map_smul (I.isIso.pullMarkForms (-(-1))) y θ
  · exact map_smul (I.isIso.pullMarkForms (-(-1))) x θ

theorem AssembledMap.Iso.pullDiscForms_ofSphere {A A' : AssembledMap Γ m} (I : A.Iso A') (θ) :
    I.pullDiscForms (A'.map.ofSphere θ) = A.map.ofSphere (I.isIso.pullMarkForms (-2) θ) := by
  funext i
  fin_cases i
  · rfl
  · exact map_zero (I.isIso.pullMarkForms (-lineDegree 1))
  · exact map_zero (I.isIso.pullMarkForms (-lineDegree 2))

section

variable {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
  {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}

theorem TendsToMarkForm.zero (φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier) (l : ℤ) :
    TendsToMarkForm φ (fun k =>
      (0 : markForms (D k).map.curve.node (D k).map.toFun l (discMarks (D k).map)))
      (0 : markForms A.map.curve.node A.map.toFun l (discMarks A.map)) where
  curve v hv x hx z r ψ _ _ y _ := by
    simp only [Submodule.coe_zero, Pi.zero_apply, map_zero, tendsto_const_nhds]
  cover i z hz := by
    simp only [Submodule.coe_zero, Pi.zero_apply, map_zero, tendsto_const_nhds]

theorem TendsToMarkForm.smul {θ : ∀ k, (D k).map.NormalForms} {θ₀ : A.map.NormalForms}
    (H : TendsToMarkForm φ θ θ₀) (x : ℂ) : TendsToMarkForm φ (fun k => x • θ k) (x • θ₀) := by
  simpa only [zero_smul, add_zero] using H.smul_add_smul H x 0

theorem TendsToMarkForm.ofNormal {θ : ∀ k, (D k).map.NormalForms} {θ₀ : A.map.NormalForms}
    (H : TendsToMarkForm φ θ θ₀) (x y : ℂ) :
    TendsToDiscForm φ (fun k => (D k).map.ofNormal x y (θ k)) (A.map.ofNormal x y θ₀) :=
  fun
    | 0 => .zero φ _
    | 1 => H.smul y
    | 2 => H.smul x

theorem TendsToMarkForm.ofSphere
    {θ : ∀ k, markForms (D k).map.curve.node (D k).map.toFun (-2) (discMarks (D k).map)}
    {θ₀ : markForms A.map.curve.node A.map.toFun (-2) (discMarks A.map)}
    (H : TendsToMarkForm φ θ θ₀) :
    TendsToDiscForm φ (fun k => (D k).map.ofSphere (θ k)) (A.map.ofSphere θ₀) :=
  fun
    | 0 => H
    | 1 => .zero φ _
    | 2 => .zero φ _

theorem TendsToDiscForm.toNormal {θ : ∀ k, (D k).map.DiscForms} {θ₀ : A.map.DiscForms}
    (H : TendsToDiscForm φ θ θ₀) (x y : ℂ) :
    TendsToMarkForm φ (fun k => (D k).map.toNormal x y (θ k)) (A.map.toNormal x y θ₀) :=
  (H 2).smul_add_smul (H 1) x y

end

namespace AssembledMap

variable (A : AssembledMap Γ m) {v : Fin 3 → ℂ}

theorem mem_centredForms_span_iff (hv : v 2 = 0) {θ : A.map.DiscForms} :
    θ ∈ A.map.centredForms (ℂ ∙ v) ↔
      A.map.toNormal (v 0) (v 1) θ ∈ LinearMap.range (A.map.toDiscForms (-(-1))) :=
  (StableMap.mem_centredForms_span hv).trans A.map.mem_range_toDiscForms.symm

/-- The differentials with values in `f^*T^*X` whose residues at the discs vanish on a line in the
normal bundle are **direct sums** of three parts. -/
theorem exists_centredForms_coprod (hv : v 2 = 0) {r s : ℂ} (h : v 0 * s - v 1 * r = 1) :
    ∃ (f₁ : lineForms A.map.curve.node A.map.toFun (-(-1)) →ₗ[ℂ] A.map.centredForms (ℂ ∙ v))
      (f₂ : A.map.NormalForms →ₗ[ℂ] A.map.centredForms (ℂ ∙ v))
      (f₃ : markForms A.map.curve.node A.map.toFun (-2) (discMarks A.map) →ₗ[ℂ]
        A.map.centredForms (ℂ ∙ v)), Bijective (f₁.coprod (f₂.coprod f₃)) ∧
      (∀ θ, (f₁ θ).1 = A.map.ofNormal s (-r) (A.map.toDiscForms _ θ)) ∧
      (∀ θ, (f₂ θ).1 = A.map.ofNormal (-v 1) (v 0) θ) ∧ (∀ θ, (f₃ θ).1 = A.map.ofSphere θ) ∧
      ∀ θ, ∃ ρ, A.map.toDiscForms _ ρ = A.map.toNormal (v 0) (v 1) θ.1 ∧
        f₁ ρ + (f₂ (A.map.toNormal r s θ.1) + f₃ (θ.1 0)) = θ := by
  have h1 (θ : A.map.NormalForms) :
      A.map.toNormal (v 0) (v 1) (A.map.ofNormal s (-r) θ) = θ := by
    rw [StableMap.toNormal_ofNormal, mul_neg, ← sub_eq_add_neg, h, one_smul]
  have h2 (θ : A.map.NormalForms) :
      A.map.toNormal (v 0) (v 1) (A.map.ofNormal (-v 1) (v 0) θ) = 0 := by
    rw [StableMap.toNormal_ofNormal, mul_neg, mul_comm, neg_add_cancel, zero_smul]
  have h3 (θ : A.map.NormalForms) : A.map.toNormal r s (A.map.ofNormal s (-r) θ) = 0 := by
    rw [StableMap.toNormal_ofNormal, mul_neg, mul_comm, add_neg_cancel, zero_smul]
  have h4 (θ : A.map.NormalForms) : A.map.toNormal r s (A.map.ofNormal (-v 1) (v 0) θ) = θ := by
    rw [StableMap.toNormal_ofNormal, show r * -v 1 + s * v 0 = 1 by rw [← h]; ring, one_smul]
  let f₁ := (A.map.ofNormal s (-r) ∘ₗ A.map.toDiscForms _).codRestrict
    (A.map.centredForms (ℂ ∙ v)) fun θ => (A.mem_centredForms_span_iff hv).2 ⟨θ, (h1 _).symm⟩
  let f₂ := (A.map.ofNormal (-v 1) (v 0)).codRestrict (A.map.centredForms (ℂ ∙ v)) fun θ =>
    (A.mem_centredForms_span_iff hv).2 ⟨0, (map_zero _).trans (h2 θ).symm⟩
  let f₃ := A.map.ofSphere.codRestrict (A.map.centredForms (ℂ ∙ v)) fun θ =>
    (A.mem_centredForms_span_iff hv).2
      ⟨0, (map_zero _).trans (StableMap.toNormal_ofSphere _ _ θ).symm⟩
  have h5 (θ : A.map.centredForms (ℂ ∙ v)) :
      ∃ ρ, A.map.toDiscForms _ ρ = A.map.toNormal (v 0) (v 1) θ.1 ∧
        f₁ ρ + (f₂ (A.map.toNormal r s θ.1) + f₃ (θ.1 0)) = θ := by
    obtain ⟨ρ, hρ⟩ := (A.mem_centredForms_span_iff hv).1 θ.2
    refine ⟨ρ, hρ, Subtype.ext (Eq.trans ?_ (StableMap.ofNormal_add_ofNormal h θ.1))⟩
    rw [← hρ]
    rfl
  refine ⟨f₁, f₂, f₃, ⟨(injective_iff_map_eq_zero _).2 fun ⟨ρ, η, ζ⟩ h0 => ?_, fun θ => ?_⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, h5⟩
  · replace h0 : A.map.ofNormal s (-r) (A.map.toDiscForms _ ρ) +
        (A.map.ofNormal (-v 1) (v 0) η + A.map.ofSphere ζ) = 0 := congrArg Subtype.val h0
    have h5 := congrArg (A.map.toNormal (v 0) (v 1)) h0
    have h6 := congrArg (A.map.toNormal r s) h0
    rw [map_add, map_add, h1, h2, StableMap.toNormal_ofSphere, add_zero, add_zero, map_zero] at h5
    rw [map_add, map_add, h3, h4, StableMap.toNormal_ofSphere, zero_add, add_zero, map_zero] at h6
    obtain rfl := h6
    obtain rfl : ρ = 0 := A.map.toDiscForms_injective _ (h5.trans (map_zero _).symm)
    rw [map_zero, map_zero, map_zero, zero_add, zero_add] at h0
    exact congrArg (fun x => (0, 0, x)) (congrFun h0 0)
  · obtain ⟨ρ, -, hρ⟩ := h5 θ
    exact ⟨(ρ, _, _), hρ⟩

end AssembledMap

variable (Γ m) in
/-- The obstructions to deformations with values in a line `ℂ v` of the normal bundle at the discs
**form a torus bundle**.  It has real weights if the torus has real weights on the tangent space of
`X`. -/
theorem exists_hasFibres_centredObstructions {t w : ℂ} {α v : Fin 3 → ℂ} (hα : α 0 = t)
    (hv : v ≠ 0) (hv2 : v 2 = 0) (hw : ∀ i, α i.rev * v i = w * v i) (hV) :
    ∃ B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m),
      ((∀ i, (α i).im = 0) → ∀ i, (B.weight i).im = 0) ∧
        B.HasFibres (.centredObstructions Γ m t α (ℂ ∙ v) hV) := by
  have hw0 : α 2 * v 0 = w * v 0 := hw 0
  have hw1 : α 1 * v 1 = w * v 1 := hw 1
  obtain ⟨r, s, k, h, hr, hs, h0, h1⟩ : ∃ (r s : ℂ) (k : Fin 3), v 0 * s - v 1 * r = 1 ∧
      -r * α 1 = -r * w ∧ s * α 2 = s * w ∧ v 0 * α 1 = v 0 * α k ∧ -v 1 * α 2 = -v 1 * α k := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      exact ⟨-(v 1)⁻¹, 0, 2, by rw [mul_zero, mul_neg, mul_inv_cancel₀ h1]; ring,
        by rw [mul_right_cancel₀ h1 hw1], by rw [zero_mul, zero_mul],
        by rw [h0, zero_mul, zero_mul], rfl⟩
    · obtain rfl := mul_right_cancel₀ h0 hw0
      exact ⟨0, (v 0)⁻¹, 1, by rw [mul_inv_cancel₀ h0, mul_zero, sub_zero],
        by rw [neg_zero, zero_mul, zero_mul], rfl, rfl, by linear_combination hw1⟩
  choose f₁ f₂ f₃ hf h₁ h₂ h₃ hρ using fun A : AssembledMap Γ m =>
    A.exists_centredForms_coprod hv2 h
  choose E hE using fun A => exists_dual_equiv_prod (hf A)
  have hl : e = 0 ∨ (-1 : ℤ) < 0 := .inr (by decide)
  let F : NaturalRepresentation Γ m := (NaturalRepresentation.obstructions Γ m t w (-1)).prod
    ((NaturalRepresentation.markObstructions Γ m t (α k) (-1)).prod (.markObstructions Γ m t t 2))
  obtain ⟨B, hB, ε, e1, e2, e3⟩ : ∃ B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m),
      ((∀ i, (α i).im = 0) → ∀ i, (B.weight i).im = 0) ∧ B.HasFibres F := by
    refine ⟨_, ?_, (hasFibres_obstructionBundle Γ m hl t w).sum
      (((hasFibres_obstructionBundle Γ m hl t (α k)).markObstructions (.inr (by decide))).sum
        ((hasFibres_tangentObstruction Γ m t).markObstructions (.inr (by decide))))⟩
    intro hα'
    have ht : t.im = 0 := hα ▸ hα' 0
    have hw' : w.im = 0 := by
      obtain ⟨i, hi⟩ := ne_iff.1 hv
      exact mul_right_cancel₀ hi (hw i) ▸ hα' i.rev
    have h2 := im_weight_conifoldObstructions (Γ := Γ) (m := m) (α := ![t, w, α k]) ht
      (by intro i; fin_cases i; exacts [ht, hw', hα' k])
    rintro ⟨_ | _, i⟩
    · exact h2 ⟨true, false, i⟩
    obtain ⟨_ | _, _ | _, i⟩ := i
    exacts [h2 ⟨true, true, i⟩, hα' k, h2 ⟨false, i⟩, ht]
  refine ⟨B, hB, fun A => E A ≪≫ₗ ε A, fun A x => ?_, fun {A A'} I x => ?_,
    fun {A D φ} H x x₀ => ?_⟩
  · refine (congrArg (ε A) ((hE A _).trans (Eq.trans ?_
      (congrArg (F.action A) (hE A x)).symm))).trans (e1 A (E A x))
    change Dual ℂ (A.map.centredForms (ℂ ∙ v)) at x
    refine Prod.ext (LinearMap.ext fun θ => congrArg (-x ·) (Subtype.ext ?_))
      (Prod.ext (LinearMap.ext fun θ => congrArg (-x ·) (Subtype.ext ?_))
        (LinearMap.ext fun θ => congrArg (-x ·) (Subtype.ext ?_)))
    · refine (congrArg (A.discAction t α) (h₁ A θ)).trans
        ((A.discAction_ofNormal hs hr _).trans (Eq.trans ?_ (h₁ A _).symm))
      rw [A.markAction_toDiscForms]
    · exact (congrArg (A.discAction t α) (h₂ A θ)).trans
        ((A.discAction_ofNormal h1 h0 θ).trans (h₂ A _).symm)
    · refine (congrArg (A.discAction t α) (h₃ A θ)).trans
        ((A.discAction_ofSphere t α θ).trans (Eq.trans ?_ (h₃ A _).symm))
      rw [hα]
  · refine (congrArg (ε A') ((hE A' _).trans (Eq.trans ?_
      (congrArg (F.map I) (hE A x)).symm))).trans (e2 I (E A x))
    change Dual ℂ (A.map.centredForms (ℂ ∙ v)) at x
    refine Prod.ext (LinearMap.ext fun θ => congrArg x (Subtype.ext ?_))
      (Prod.ext (LinearMap.ext fun θ => congrArg x (Subtype.ext ?_))
        (LinearMap.ext fun θ => congrArg x (Subtype.ext ?_)))
    · refine (congrArg I.pullDiscForms (h₁ A' θ)).trans
        ((I.pullDiscForms_ofNormal _ _ _).trans (Eq.trans ?_ (h₁ A _).symm))
      rw [I.isIso.pullMarkForms_toDiscForms]
    · exact (congrArg I.pullDiscForms (h₂ A' θ)).trans
        ((I.pullDiscForms_ofNormal _ _ _).trans (h₂ A _).symm)
    · exact (congrArg I.pullDiscForms (h₃ A' θ)).trans
        ((I.pullDiscForms_ofSphere _).trans (h₃ A _).symm)
  · refine Iff.trans (Iff.trans ?_ (iff_of_eq (congrArg₂ (F.TendsTo φ)
      (funext fun k => (hE (D k) (x k)).symm) (hE A x₀).symm))) (e3 H _ _)
    refine ⟨fun hx => ⟨fun ψ hψ θ θ₀ hθ => ?_, fun ψ hψ θ θ₀ hθ => ?_, fun ψ hψ θ θ₀ hθ => ?_⟩,
      fun hx ψ hψ θ θ₀ hθ => ?_⟩
    · refine hx ψ hψ (fun k => f₁ _ (θ k)) (f₁ A θ₀) ?_
      simp only [h₁]
      exact ((tendsToMarkForm_toDiscForms_iff fun v _ => (H v).comp hψ).2 hθ).ofNormal _ _
    · refine hx ψ hψ (fun k => f₂ _ (θ k)) (f₂ A θ₀) ?_
      simp only [h₂]
      exact hθ.ofNormal _ _
    · refine hx ψ hψ (fun k => f₃ _ (θ k)) (f₃ A θ₀) ?_
      simp only [h₃]
      exact hθ.ofSphere
    · choose ρ hρ hρ' using hρ
      have h5 := hx.1 ψ hψ (fun k => ρ _ (θ k)) (ρ _ θ₀)
        ((tendsToMarkForm_toDiscForms_iff fun v _ => (H v).comp hψ).1 (by
          simp only [hρ]
          exact hθ.toNormal _ _))
      have h6 := h5.add ((hx.2.1 ψ hψ _ _ (hθ.toNormal r s)).add (hx.2.2 ψ hψ _ _ (hθ 0)))
      have h7 (A : AssembledMap Γ m) (x : Dual ℂ (A.map.centredForms (ℂ ∙ v))) (θ) :
          x (f₁ A (ρ A θ)) + (x (f₂ A (A.map.toNormal r s θ.1)) + x (f₃ A (θ.1 0))) = x θ :=
        ((congrArg (_ + ·) (x.map_add _ _).symm).trans (x.map_add _ _).symm).trans
          (congrArg x (hρ' A θ))
      exact (congrArg (Tendsto _ atTop <| 𝓝 ·) (h7 A x₀ θ₀)).mp
        (h6.congr fun k => h7 (D (ψ k)) (x (ψ k)) (θ k))

end GromovWitten.FixedMaps
