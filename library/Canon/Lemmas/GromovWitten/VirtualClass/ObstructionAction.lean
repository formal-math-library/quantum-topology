/-
The multiplicative group acts on the bundle of the spaces `H¹(C, f^* O(-1))`.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Obstruction
import Canon.Lemmas.GromovWitten.VirtualClass.SmallSpace

/-!
# The action on the bundle of the spaces `H¹(C, f^* O(-1))`

The multiplicative group turns the sphere and acts on the line bundle `O(-1)`, with a weight `w` on
the fibre over `0`.  So it acts on the vectors of `H¹(C, f^* O(-1))` for all stable maps `f`.

## Main definitions

* `GromovWitten.FixedMaps.dilateForms`: the differentials with values in a line bundle.
* `GromovWitten.FixedMaps.StableMap.dilateVector`: the vectors.
* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.dilate`: the total space.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreVector.dilate`: the action, read on domains marked by
  fibres.
-/

open Function Set RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

section Forms

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {φ ψ : Y → OnePoint ℂ} {l : ℤ} {t : ℂˣ}

/-- The frames have the same poles after the dilation `z ↦ t z`. -/
theorem dilation_smul_eq_framePole_iff {q : OnePoint ℂ} {b : Bool} :
    dilation t • q = framePole b ↔ q = framePole b := by
  refine (MulAction.injective (dilation t)).eq_iff' ?_
  cases b with
  | false => exact dilation_smul_infty t
  | true => exact (dilation_smul_coe t 0).trans (by rw [mul_zero]; rfl)

/-- The number by which `t` acts on a frame of `O(-l)`, if it acts on the fibre over `0` by
`t ^ w`. -/
def frameNumber (t : ℂˣ) (w l : ℤ) (b : Bool) : ℂˣ :=
  t ^ (if b then w + l else w)

/-- The differentials with values in `(t φ)^* O(l)` give such with values in `φ^* O(l)`. -/
theorem dilateForms_mem (w : ℤ) (h : ∀ y, ψ y = dilation t • φ y) {θ : Bool → atlas ℂ Y → ℂ → ℂ}
    (hθ : θ ∈ lineForms node ψ l) : (fun b => frameNumber t w l b • θ b) ∈ lineForms node φ l := by
  have hp : ∀ b y, ψ y = framePole b ↔ φ y = framePole b := fun b y => by
    rw [h, dilation_smul_eq_framePole_iff]
  have hr {b : Bool} {y : Y} {r : ℂ} (k : ℂ) (hr : HasSimpleResidue (θ b) y r) :
      HasSimpleResidue (k • θ b) y (k * r) :=
    (hr.const_mul k).congr fun z => mul_left_comm ..
  refine ⟨fun b => ?_, fun e z hz c hc hcz => ?_, fun b k hk => ?_⟩
  · have h1 : formPoles node ψ b = formPoles node φ b :=
      congrArg (branches node ∪ ·) (ext (hp b))
    change _ ∈ formsOn (formPoles node φ b)ᶜ
    exact h1 ▸ (formsOn _).smul_mem _ (hθ.1 b)
  · have h1 := hθ.2.1 e z hz (t * c) (mul_ne_zero t.ne_zero hc) <| by
      rw [h, hcz, dilation_smul_coe]
    change ((t ^ w : ℂˣ) : ℂ) * θ false e z = c ^ l * (((t ^ (w + l) : ℂˣ) : ℂ) * θ true e z)
    rw [h1, mul_zpow, zpow_add, Units.val_mul, ← Units.val_zpow_eq_zpow_val t l]
    ring
  · obtain ⟨r, h1, h2⟩ := hθ.2.2 b k (mt (hp b _).1 hk)
    exact ⟨_, hr _ h1, mul_neg _ r ▸ hr _ h2⟩

/-- **The differentials with values in `(t φ)^* O(l)`** as differentials with values in `φ^* O(l)`,
if `t` acts on the fibre of the dual bundle `O(-l)` over `0` by `t ^ w`. -/
def dilateForms (w : ℤ) (h : ∀ y, ψ y = dilation t • φ y) :
    lineForms node ψ l →ₗ[ℂ] lineForms node φ l where
  toFun θ := ⟨_, dilateForms_mem w h θ.2⟩
  map_add' θ θ' := Subtype.ext (funext fun b => smul_add _ (θ.1 b) (θ'.1 b))
  map_smul' c θ := Subtype.ext (funext fun b => smul_comm _ c (θ.1 b))

theorem coe_dilateForms (w : ℤ) (h : ∀ y, ψ y = dilation t • φ y) (θ : lineForms node ψ l)
    (b : Bool) : (dilateForms w h θ : Bool → atlas ℂ Y → ℂ → ℂ) b =
      frameNumber t w l b • (θ : Bool → atlas ℂ Y → ℂ → ℂ) b :=
  rfl

/-- The quotient by `z - z₀` of a differential that is carried over from the map `t φ`. -/
theorem divideForm_dilateForms (w : ℤ) (h : ∀ y, ψ y = dilation t • φ y) (z₀ : ℂ)
    (θ : lineForms node ψ 1) : divideForm φ z₀ (dilateForms w h θ) =
      ((t ^ (w + 1) : ℂˣ) : ℂ) • divideForm ψ (t * z₀) θ := by
  funext e z
  change (φ (e.1.symm z)).elim (((t ^ (w + 1) : ℂˣ) : ℂ) * θ.1 true e z)
      (fun c => ((t ^ w : ℂˣ) : ℂ) * θ.1 false e z / (c - z₀)) =
    ((t ^ (w + 1) : ℂˣ) : ℂ) * (ψ (e.1.symm z)).elim (θ.1 true e z)
      fun c => θ.1 false e z / (c - t * z₀)
  rw [h]
  induction φ (e.1.symm z) using OnePoint.rec with
  | infty => rw [dilation_smul_infty]; rfl
  | coe c =>
    rw [dilation_smul_coe]
    change ((t ^ w : ℂˣ) : ℂ) * θ.1 false e z / (c - z₀) =
      ((t ^ (w + 1) : ℂˣ) : ℂ) * (θ.1 false e z / (t * c - t * z₀))
    rw [zpow_add_one, Units.val_mul, ← mul_sub, mul_div_assoc, mul_assoc, ← mul_div_assoc (t : ℂ),
      mul_div_mul_left _ _ t.ne_zero]

end Forms

namespace StableMap

variable {ι : Type} {g n d : ℕ} {f : StableMap g n d}

/-- The vector `v` of `H¹(C, f^* O(-1))`, carried over to the map `t f`, if `t` acts on the fibre of
`O(-1)` over `0` by `t ^ w`. -/
def dilateVector (w : ℤ) (t : ℂˣ) (v : f.Obstruction) : (dilation t • f).Obstruction :=
  v ∘ₗ dilateForms w fun _ => rfl

/-- The value of a vector that is carried over to the map `t f`. -/
theorem dilateVector_apply {w : ℤ} {t : ℂˣ} {v : f.Obstruction}
    {θ : lineForms (dilation t • f).curve.node (dilation t • f).toFun 1}
    {θ' : lineForms f.curve.node f.toFun 1}
    (h : ∀ b, (θ' : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b =
      frameNumber t w 1 b • (θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) b) :
    dilateVector w t v θ = v θ' :=
  congrArg v (Subtype.ext (funext fun b => (h b).symm))

namespace ObstructionBundle

/-- The numbers act on the total space. -/
instance : MulAction ℂ (ObstructionBundle ι g n d) where
  smul a := Quotient.map (fun x => ⟨x.1, a • x.2⟩) fun _ _ ⟨e, he, h⟩ =>
    ⟨e, he, fun i θ => congrArg (a • ·) (h i θ)⟩
  one_smul := Quotient.ind fun x => congrArg (mk (f := x.1)) (one_smul ℂ x.2)
  mul_smul a b := Quotient.ind fun x => congrArg (mk (f := x.1)) (mul_smul a b x.2)

theorem smul_mk (a : ℂ) (v : ι → f.Obstruction) : a • mk v = mk (a • v) :=
  rfl

/-- **The multiplicative group acts on the total space**, with the weight `w i` on the fibre over
`0` of the copy `i` of `O(-1)`. -/
def dilate (w : ι → ℤ) (t : ℂˣ) : ObstructionBundle ι g n d → ObstructionBundle ι g n d :=
  Quotient.map (fun x => ⟨dilation t • x.1, fun i => dilateVector (w i) t (x.2 i)⟩)
    fun x _ ⟨e, he, h⟩ => ⟨e, ⟨he.1, he.2.1, fun z => congrArg (dilation t • ·) (he.2.2 z)⟩,
      fun i θ => (h i (dilateForms _ _ θ)).symm ▸ congrArg (x.2 i) (Subtype.ext (funext fun _ =>
        ((pullForm e.toEquiv).map_smul _ _).symm))⟩

theorem dilate_mk (w : ι → ℤ) (t : ℂˣ) (v : ι → f.Obstruction) :
    dilate w t (mk v) = mk fun i => dilateVector (w i) t (v i) :=
  rfl

theorem dilate_one (w : ι → ℤ) (x : ObstructionBundle ι g n d) : dilate w 1 x = x := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.mk_surjective x
  refine Quotient.sound ⟨biholRefl f.curve.carrier, ⟨(isIso_refl f).1, fun _ => rfl, fun z => ?_⟩,
    fun i θ => dilateVector_apply fun b => ?_⟩
  · exact ((congrArg (· • f.toFun z) (map_one dilation)).trans (one_smul _ _)).symm
  · rw [frameNumber, one_zpow, one_smul]
    exact (pullForm_id (θ.2.1 b)).symm

theorem dilate_mul (w : ι → ℤ) (s t : ℂˣ) (x : ObstructionBundle ι g n d) :
    dilate w (s * t) x = dilate w s (dilate w t x) := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.mk_surjective x
  refine Quotient.sound ⟨biholRefl f.curve.carrier, ⟨(isIso_refl f).1, fun _ => rfl, fun z => ?_⟩,
    fun i θ => dilateVector_apply fun b => ?_⟩
  · exact ((congrArg (· • f.toFun z) (map_mul dilation s t)).trans (mul_smul _ _ _)).symm
  · refine (smul_smul (frameNumber t (w i) 1 b) (frameNumber s (w i) 1 b) _).trans ?_
    rw [mul_comm, frameNumber, frameNumber, frameNumber, ← mul_zpow]
    exact congrArg _ (pullForm_id (θ.2.1 b)).symm

/-- The action is linear on the fibres. -/
theorem dilate_smul (w : ι → ℤ) (t : ℂˣ) (a : ℂ) (x : ObstructionBundle ι g n d) :
    dilate w t (a • x) = a • dilate w t x := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.mk_surjective x
  rfl

/-- The projection to the space of stable maps is equivariant. -/
theorem proj_dilate (w : ι → ℤ) (t : Unit → ℂˣ) (x : ObstructionBundle ι g n d) :
    proj (dilate w (t ()) x) = t • proj x := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.mk_surjective x
  rfl

theorem proj_smul (a : ℂ) (x : ObstructionBundle ι g n d) : proj (a • x) = proj x := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.mk_surjective x
  rfl

/-- The elements of the total space form a small type. -/
instance : Small.{0} (ObstructionBundle ι g n d) := by
  refine small_of_surjective (α := Σ x : Moduli g n d, ι → (Quotient.out x).Obstruction)
    (f := fun x => mk x.2) fun x => ?_
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨e, he⟩ := toModuli_eq_iff.1 (Quotient.out_eq f.toModuli)
  have h : mk v = mk fun i => v i ∘ₗ he.symm.pullForms 1 :=
    Quotient.sound ⟨biholSymm e, he.symm, fun _ _ => rfl⟩
  exact ⟨⟨f.toModuli, _⟩, h.symm⟩

end ObstructionBundle

variable {q : Fin 3 → OnePoint ℂ} {C : StableNodalCurve g (n + 3 * d)} {z₀ : ℂ}

/-- The domain of `t f`, marked by the fibres over the points `t q i`, is that of `f`, marked by the
fibres over the points `q i`. -/
theorem IsFibreIso.dilate {e : Biholomorph C.carrier f.curve.carrier} (he : f.IsFibreIso C q e)
    (t : ℂˣ) : (dilation t • f).IsFibreIso C (dilation t • q) e :=
  ⟨he.1, he.2, fun i => (preimage_gl_smul (dilation t) f (q i)).trans (he.3 i)⟩

/-- **The action, read on the domain marked by fibres**: the points `q i` are moved, and the linear
forms are multiplied by numbers. -/
theorem IsFibreVector.dilate {v : ι → f.Obstruction}
    {μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))}
    (hμ : IsFibreVector v q z₀ μ) (w : ι → ℤ) (t : ℂˣ) :
    IsFibreVector (fun i => dilateVector (w i) t (v i)) (dilation t • q) (t * z₀)
      fun i => ((t ^ (w i + 1) : ℂˣ) : ℂ) • μ i := by
  obtain ⟨h0, e, he, h⟩ := hμ
  refine ⟨(congrArg (dilation t • ·) h0).trans (dilation_smul_coe t z₀), e, he.dilate t,
    fun i θ η hη => ?_⟩
  have h1 := h i (dilateForms (w i) (fun _ => rfl) θ) (((t ^ (w i + 1) : ℂˣ) : ℂ) • η) <| by
    rw [Submodule.coe_smul, hη, divideForm_dilateForms, map_smul]
    rfl
  exact (map_smul _ _ _).symm.trans h1

end StableMap

end GromovWitten.FixedMaps
