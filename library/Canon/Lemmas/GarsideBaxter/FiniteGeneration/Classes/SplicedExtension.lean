import Canon.Lemmas.RingTheory.CentralQuotientExt.Class

/-!
# Recognising the class of a central quotient in a spliced extension

Let `B = A/fA` with `f` central and regular and `X` a cyclic `B`-module.  For two short exact
sequences `0 → W → J₀ → Z → 0` and `0 → Z → J₁ → Y → 0` of `B`-modules, a lift `j` of the
image of the generator and an `A`-linear map `φ` from the kernel of `A → X` to `J₀` that lifts
`a ↦ a j`, the spliced class pulled back to `X` is the class of the quotient pushed out along
`g b ↦ b φ(f)`.

## Main statements

* `GarsideBaxter.FiniteGeneration.classTwo_comp_eq_spliced`: the comparison.
* `GarsideBaxter.FiniteGeneration.classTwo_comp_eq_spliced_of_module`: the same, from a module
  over `A` extending the trivial module by `J₀`.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace GarsideBaxter.FiniteGeneration

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A} (h : IsCentralQuotient π f)
  {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X) [Epi g]
  {W J₀ Z J₁ Y : ModuleCat.{u} B}
  {f₁ : W ⟶ J₀} {g₁ : J₀ ⟶ Z} {w₁ : f₁ ≫ g₁ = 0}
  {f₂ : Z ⟶ J₁} {g₂ : J₁ ⟶ Y} {w₂ : f₂ ≫ g₂ = 0}

/-- **The spliced class is the class of the quotient** pushed out along the value of the lift at
`f`. -/
theorem classTwo_comp_eq_spliced (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (u : X ⟶ Y) (j : J₁)
    (hj : g₂ j = u (g (1 : B)))
    (φ : h.coverKer g ⟶ (ModuleCat.restrictScalars π).obj J₀) (w : X ⟶ W)
    (hφ : ∀ x, f₂ (g₁ (φ x)) = π x.1 • j)
    (hw : f₁ (w (g (1 : B))) = φ ⟨f, h.mem_coverKer g⟩) :
    (h.classTwo g).comp (Ext.mk₀ w) (add_zero 2) =
      (Ext.mk₀ u).comp (h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)) (zero_add 2) := by
  have hinj : Function.Injective f₂ := (ModuleCat.mono_iff_injective f₂).1 h₂.mono_f
  have hex : ∀ b : LinearMap.ker g.hom, ∃ z : Z, f₂ z = b.1 • j := fun b => by
    refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₂.exact _).1 ?_
    show g₂ (b.1 • j) = 0
    rw [map_smul, hj, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      show g b.1 = 0 from b.2, map_zero]
  choose ζ hζ using hex
  let k : h.baseKer g ⟶ Z := ModuleCat.ofHom
    { toFun := ζ
      map_add' := fun a b => hinj (by
        rw [map_add, hζ, hζ, hζ, Submodule.coe_add, add_smul])
      map_smul' := fun a b => hinj (by
        rw [map_smul, hζ, hζ, RingHom.id_apply, Submodule.coe_smul, smul_eq_mul, mul_smul]) }
  have hk : ∀ b, f₂ (k b) = b.1 • j := hζ
  let φ₂ : g.hom.shortComplexKer ⟶ ShortComplex.mk f₂ g₂ w₂ :=
    { τ₁ := k
      τ₂ := ModuleCat.ofHom (LinearMap.toSpanSingleton B J₁ j)
      τ₃ := u
      comm₁₂ := by
        ext b
        exact hk b
      comm₂₃ := by
        ext
        show g₂ ((1 : B) • j) = u (g 1)
        rw [one_smul, hj] }
  let φ₁ : h.kerSequence g ⟶ ShortComplex.mk f₁ g₁ w₁ :=
    { τ₁ := w
      τ₂ := h.reduceDesc φ
      τ₃ := k
      comm₁₂ := by
        ext y
        obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective g).1 inferInstance y
        obtain ⟨a, rfl⟩ := h.surjective b
        show f₁ (w (g (π a))) = h.reduceDesc φ (h.inflate g (g (π a)))
        rw [IsCentralQuotient.inflate_apply, IsCentralQuotient.mulClass_map,
          IsCentralQuotient.reduceDesc_mkClass, map_smul]
        show _ = π a • (show J₀ from φ ⟨f, h.mem_coverKer g⟩)
        rw [← hw, ← map_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
      comm₂₃ := h.reduce_hom_ext fun x => hinj (by
        show f₂ (g₁ (h.reduceDesc φ (h.mkClass (h.coverKer g) x))) =
          f₂ (k (h.project g (h.mkClass (h.coverKer g) x)))
        rw [IsCentralQuotient.reduceDesc_mkClass, hφ, hk, IsCentralQuotient.project_apply]) }
  have e₂ := ShortComplex.ShortExact.extClass_naturality (h.shortExact_base g) h₂ φ₂
  have e₁ := ShortComplex.ShortExact.extClass_naturality (h.shortExact_kerSequence g) h₁ φ₁
  unfold IsCentralQuotient.classTwo
  refine (Ext.comp_assoc_of_third_deg_zero _ _ _ _).trans ?_
  refine (congrArg (fun t => Ext.comp (Y := h.baseKer g) (h.shortExact_base g).extClass t rfl)
    e₁).trans ?_
  refine ((Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega)).symm).trans ?_
  refine (congrArg (fun t => Ext.comp t h₁.extClass (rfl : 1 + 1 = 2)) e₂).trans ?_
  exact Ext.comp_assoc _ _ _ (zero_add 1) rfl (by omega)

/-- **The spliced class from an extension:** if `E` is an `A`-module containing `J₀`, with an
element `v` sent into `J₀` by the kernel of `A → X` and a map to `J₁` extending the differential
and sending `v` to the lift, then the spliced class is the class of the quotient pushed out along
the value `f v`. -/
theorem classTwo_comp_eq_spliced_of_module (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact) (u : X ⟶ Y) {E : ModuleCat.{u} A}
    (i : (ModuleCat.restrictScalars π).obj J₀ ⟶ E) (hi : Function.Injective i) (v : E)
    (hv : ∀ a : h.coverKer g, ∃ x, i x = a.1 • v)
    (Φ : E ⟶ (ModuleCat.restrictScalars π).obj J₁) (hΦ : ∀ x, Φ (i x) = f₂ (g₁ x))
    (hj : g₂ (Φ v) = u (g (1 : B))) (w : X ⟶ W)
    (hw : i (f₁ (w (g (1 : B)))) = f • v) :
    (h.classTwo g).comp (Ext.mk₀ w) (add_zero 2) =
      (Ext.mk₀ u).comp (h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)) (zero_add 2) := by
  choose φ hφ using hv
  let φ' : h.coverKer g ⟶ (ModuleCat.restrictScalars π).obj J₀ := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars π).obj J₀)
    { toFun := φ
      map_add' := fun a b => hi (by rw [map_add, hφ, hφ, hφ, Submodule.coe_add, add_smul])
      map_smul' := fun a b => hi (by
        rw [RingHom.id_apply, map_smul, hφ, hφ, Submodule.coe_smul, smul_eq_mul, mul_smul]) }
  refine classTwo_comp_eq_spliced h g h₁ h₂ u (Φ v) hj φ' w (fun x => ?_) (hi ?_)
  · show f₂ (g₁ (φ x)) = _
    rw [← hΦ, hφ, map_smul]
    rfl
  · show i (f₁ (w (g (1 : B)))) = i (φ _)
    rw [hw, hφ]

end GarsideBaxter.FiniteGeneration
