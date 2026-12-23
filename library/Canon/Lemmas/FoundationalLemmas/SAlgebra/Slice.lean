import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadAlgebra
import Canon.Lemmas.FoundationalLemmas.SphereLSpectrum.Levels

/-!
# Slices of spectra over a sum of two copies of the universe

A spectrum over `U ⊕ U` and a finite-dimensional `V₁ ⊆ U` give the spectrum `V ↦ Z_{V ⊕ V₁}` over
`U`, with `a ∈ W - V` acting as `(a, 0)`. A map into it is what a product is at a fixed second
point.

## Main definitions

* `FoundationalLemmas.SAlgebra.slice`: the spectrum `V ↦ Z_{V ⊕ V₁}`.
* `FoundationalLemmas.SAlgebra.sliceMap`: its functoriality in `Z`.
* `FoundationalLemmas.SAlgebra.sliceShift`: the map `Z_{V ⊕ V₁} → Z_{V ⊕ V₁'}` of a point `b` of
  `V₁' - V₁`.
-/

universe u v

open CategoryTheory CoordinateFree OnePoint
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The sum of two copies of `U`. -/
abbrev Two (U : Type u) : Type u := PiLp 2 fun _ : Fin 2 => U

/-- The linear isometries `U ⊕ U → U`. -/
abbrev Iso2 (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] : Type u :=
  LinearIsometrySpace (Two U) U

/-- The level `V₀ ⊕ V₁`. -/
abbrev pair (V₀ V₁ : allLevels U) : allLevels (Two U) := IndexingSet.piLevel ![V₀, V₁]

/-- Membership of `V₀ ⊕ V₁`, in coordinates. -/
theorem mem_pair {V₀ V₁ : allLevels U} {z : Two U} :
    z ∈ (pair V₀ V₁).1 ↔ z 0 ∈ V₀.1 ∧ z 1 ∈ V₁.1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨(y 0).2, (y 1).2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Fin.cons ⟨z 0, h0⟩ (Fin.cons ⟨z 1, h1⟩ finZeroElim), ?_⟩
    ext i
    fin_cases i <;> rfl

/-- The levels `V₀ ⊕ V₁` grow with the summands. -/
theorem pair_mono {V₀ V₀' V₁ V₁' : allLevels U} (h₀ : V₀.1 ≤ V₀'.1) (h₁ : V₁.1 ≤ V₁'.1) :
    (pair V₀ V₁).1 ≤ (pair V₀' V₁').1 := fun _ hz =>
  mem_pair.2 ⟨h₀ (mem_pair.1 hz).1, h₁ (mem_pair.1 hz).2⟩

/-- A pair of vectors orthogonal to `V₀` and `V₁` is orthogonal to `V₀ ⊕ V₁`. -/
theorem toLp_mem_orthogonal_pair {V₀ V₁ : allLevels U} {a b : U} (ha : a ∈ V₀.1ᗮ)
    (hb : b ∈ V₁.1ᗮ) : toLp 2 ![a, b] ∈ (pair V₀ V₁).1ᗮ := by
  intro z hz
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℝ (z 0) a + inner ℝ (z 1) b = 0
  rw [ha _ (mem_pair.1 hz).1, hb _ (mem_pair.1 hz).2, add_zero]

/-- `(a, 0) ∈ (W ⊕ V₁) - (V ⊕ V₁)` for `a ∈ W - V`. -/
theorem left_mem {V W : allLevels U} (V₁ : allLevels U) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    toLp 2 ![(a : U), 0] ∈ (pair W V₁).1 ⊓ (pair V V₁).1ᗮ :=
  ⟨mem_pair.2 ⟨a.2.1, zero_mem _⟩, toLp_mem_orthogonal_pair a.2.2 (zero_mem _)⟩

/-- `(0, b) ∈ (V ⊕ V₁') - (V ⊕ V₁)` for `b ∈ V₁' - V₁`. -/
theorem right_mem (V : allLevels U) {V₁ V₁' : allLevels U} (b : ↥(V₁'.1 ⊓ V₁.1ᗮ)) :
    toLp 2 ![0, (b : U)] ∈ (pair V V₁').1 ⊓ (pair V V₁).1ᗮ :=
  ⟨mem_pair.2 ⟨zero_mem _, b.2.1⟩, toLp_mem_orthogonal_pair (zero_mem _) b.2.2⟩

/-- A difference of two levels `V ⊕ V₁` in the first summand is that of the summands. -/
def pairLeftEquiv (V W V₁ : allLevels U) :
    ↥(W.1 ⊓ V.1ᗮ) ≃ₜ ↥((pair W V₁).1 ⊓ (pair V V₁).1ᗮ) where
  toFun a := ⟨toLp 2 ![(a : U), 0], left_mem V₁ a⟩
  invFun z := ⟨(z : Two U) 0, (mem_pair.1 z.2.1).1, fun v hv => by
    have h := z.2.2 (toLp 2 ![v, 0]) (mem_pair.2 ⟨hv, zero_mem _⟩)
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa using h⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext <| by
    have h1 : (z : Two U) 1 = 0 := by
      have h := z.2.2 (toLp 2 ![0, (z : Two U) 1])
        (mem_pair.2 ⟨zero_mem _, (mem_pair.1 z.2.1).2⟩)
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h
      simpa using h
    ext i
    fin_cases i
    · rfl
    · exact h1.symm
  continuous_toFun := Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_const)) _
  continuous_invFun := Continuous.subtype_mk
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) _

/-- Two paths of structure maps with the same total vector agree. -/
theorem structureMap_square {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : IndexingSet E} (Z : Prespectrum.{u, v} A) {P Q Q' R : A} (hPQ : P.1 ≤ Q.1)
    (hQR : Q.1 ≤ R.1) (hPQ' : P.1 ≤ Q'.1) (hQR' : Q'.1 ≤ R.1) (z : Z.space P)
    (a : ↥(Q.1 ⊓ P.1ᗮ)) (b : ↥(R.1 ⊓ Q.1ᗮ)) (a' : ↥(Q'.1 ⊓ P.1ᗮ)) (b' : ↥(R.1 ⊓ Q'.1ᗮ))
    (e : (a : E) + b = (a' : E) + b') :
    Z.structureMap Q R hQR (Z.structureMap P Q hPQ (z, OnePoint.some a), OnePoint.some b) =
      Z.structureMap Q' R hQR'
        (Z.structureMap P Q' hPQ' (z, OnePoint.some a'), OnePoint.some b') := by
  rw [Z.structureMap_trans, Z.structureMap_trans]
  exact congrArg (fun c => Z.structureMap P R (hPQ.trans hQR) (z, OnePoint.some c)) (Subtype.ext e)

variable (Z : Spectrum.{u, v} (allLevels (Two U))) (V₁ : allLevels U)

/-- The prespectrum `V ↦ Z_{V ⊕ V₁}`. -/
def sliceObj : Prespectrum.{u, v} (allLevels U) where
  space V := Z.obj.space (pair V V₁)
  base V := Z.obj.base _
  structureMap V W h := (Z.obj.structureMap _ _ (pair_mono h le_rfl)).comp
    ((ContinuousMap.id _).prodMap
      ⟨(pairLeftEquiv V W V₁).onePointCongr, (pairLeftEquiv V W V₁).onePointCongr.continuous⟩)
  structureMap_base _ _ _ _ := Z.obj.structureMap_base _ _ _ _
  structureMap_infty _ _ _ x := Z.obj.structureMap_infty _ _ _ x
  structureMap_self V x := by
    refine Eq.trans ?_ (Z.obj.structureMap_self _ x)
    refine congrArg (fun c => Z.obj.structureMap _ _ _ (x, OnePoint.some c)) (Subtype.ext ?_)
    ext i
    fin_cases i <;> rfl
  structureMap_trans U₁ U₂ U₃ h₁₂ h₂₃ x a b := by
    refine (Z.obj.structureMap_trans _ _ _ _ _ x (pairLeftEquiv U₁ U₂ V₁ a)
      (pairLeftEquiv U₂ U₃ V₁ b)).trans ?_
    refine congrArg (fun c => Z.obj.structureMap _ _ _ (x, OnePoint.some c)) (Subtype.ext ?_)
    ext i
    fin_cases i
    · rfl
    · exact add_zero _

/-- The spectrum `V ↦ Z_{V ⊕ V₁}`. -/
def slice : Spectrum.{u, v} (allLevels U) :=
  ⟨sliceObj Z V₁, fun V W h => by
    let e := ((pairLeftEquiv V W V₁).onePointCongr.symm.arrowCongr
      (Homeomorph.refl (Z.obj.space (pair W V₁)))).subtype
      (p := fun f => f ∞ = Z.obj.base _) (q := fun f => f ∞ = Z.obj.base _) fun _ => Iff.rfl
    have key : (sliceObj Z V₁).adjointStructureMap V W h =
        e ∘ Z.obj.adjointStructureMap _ _ (pair_mono h le_rfl) := by
      funext y; apply Subtype.ext; ext a; rfl
    rw [key]
    exact e.isHomeomorph.comp (Z.property _ _ (pair_mono h le_rfl))⟩

variable {Z}

/-- A map of spectra over `U ⊕ U` gives one of the slices. -/
def sliceMap {Z' : Spectrum.{u, v} (allLevels (Two U))} (f : Z.obj ⟶ Z'.obj) :
    slice Z V₁ ⟶ slice Z' V₁ :=
  ObjectProperty.homMk ⟨fun V => f.map (pair V V₁), fun _ => f.map_base _,
    fun _ _ _ _ => f.map_structureMap _ _ _ _⟩

variable (Z) in
/-- `z ↦ z + (0, b)` for `b ∈ V₁' - V₁`, a map of slices. -/
def sliceShift {V₁' : allLevels U} (h : V₁.1 ≤ V₁'.1) (b : ↥(V₁'.1 ⊓ V₁.1ᗮ)) :
    slice Z V₁ ⟶ slice Z V₁' :=
  ObjectProperty.homMk
    { map := fun V => (Z.obj.structureMap _ _ (pair_mono le_rfl h)).comp
        ((ContinuousMap.id _).prodMk
          (.const _ (OnePoint.some ⟨toLp 2 ![0, (b : U)], right_mem V b⟩)))
      map_base := fun _ => Z.obj.structureMap_base _ _ _ _
      map_structureMap := fun V W hVW p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty =>
          exact (congrArg (fun y => Z.obj.structureMap _ _ (pair_mono le_rfl h)
              (y, OnePoint.some ⟨toLp 2 ![0, (b : U)], right_mem W b⟩))
            ((slice Z V₁).obj.structureMap_infty V W hVW x)).trans
            ((Z.obj.structureMap_base _ _ _ _).trans
              ((slice Z V₁').obj.structureMap_infty V W hVW _).symm)
        | coe a => exact structureMap_square Z.obj _ _ _ _ _ _ _ _ _ (add_comm _ _) }

end FoundationalLemmas.SAlgebra
