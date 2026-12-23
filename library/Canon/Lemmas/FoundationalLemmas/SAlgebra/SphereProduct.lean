import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereProductHom

/-!
# The product of the sphere `𝕃`-spectrum

Let `R` be an `𝕃`-spectrum whose underlying spectrum is a suspension spectrum of `S⁰` with unit
`η` on which `ℒ(1)` acts by `k (η v) = η (k v)`. The maps of spectra of `productHom` give maps
`R_V × R_{V'} → R_{g(V ⊕ V')}` for `g ∈ ℒ(2)` with the properties of the product of an S-algebra
but associativity and the right unit law, which follow from them.

## Main definitions

* `FoundationalLemmas.SAlgebra.sphereMul`: the product.

## Main results

* `sphereMul_base`, `sphereMul_structureMap`, `sphereMul_continuous`, `sphereMul_act`,
  `sphereMul_unit_left`: its laws.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open FoundationalLemmas.ThomBundle (Bundle)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {R : LSpectrum 𝕃}

/-- A level of a sum of two copies, in the summands. -/
theorem piLevel_eq_pair (V : Fin 2 → allLevels U) :
    IndexingSet.piLevel V = pair (V 0) (V 1) := by
  refine congrArg IndexingSet.piLevel (funext fun i => ?_)
  fin_cases i <;> rfl

/-- A bound of `g V` bounds `g(V₀ ⊕ V₁)`. -/
theorem map_pair_le (g : Iso2 U) {V : Fin 2 → allLevels U} {W : allLevels U}
    (hW : (imageLevel g V).1 ≤ W.1) :
    (mapIsometry g.toLinearIsometry (pair (V 0) (V 1))).1 ≤ W.1 :=
  piLevel_eq_pair V ▸ hW

/-- The normal space of `g V` is that of `g(V₀ ⊕ V₁)`. -/
theorem mem_orthogonal_map_pair (g : Iso2 U) (V : Fin 2 → allLevels U) (w : U) :
    w ∈ (imageLevel g V).1ᗮ ↔ w ∈ (mapIsometry g.toLinearIsometry (pair (V 0) (V 1))).1ᗮ :=
  iff_of_eq (congrArg (fun L => w ∈ (mapIsometry g.toLinearIsometry L).1ᗮ) (piLevel_eq_pair V))

variable (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) R.A.obj)
  (huniv : ∀ (Y : Spectrum.{u, u} (allLevels U))
    (f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj),
    ∃! φ : R.A ⟶ Y, ∀ V, (φ.hom.map V).comp (η.map V) = f.map V)

/-- The product `μ_g : R_V × R_{V'} → R_W`, `W = g(V ⊕ V')`. -/
def sphereMul (g : Iso2 U) (V : Fin 2 → allLevels U) (W : allLevels U)
    (hW : W.1 = (imageLevel g V).1) (x : ∀ i, R.A.obj.space (V i)) : R.A.obj.space W :=
  R.A.obj.structureMap _ W (map_pair_le g hW.ge)
    ((productHom η huniv g (x 1)).hom.map (V 0) (x 0), OnePoint.some 0)

/-- `μ_g` is based in each variable. -/
theorem sphereMul_base (g : Iso2 U) (V : Fin 2 → allLevels U) (W : allLevels U)
    (hW : W.1 = (imageLevel g V).1) (x : ∀ i, R.A.obj.space (V i)) (i : Fin 2)
    (hi : x i = R.A.obj.base (V i)) : sphereMul η huniv g V W hW x = R.A.obj.base W := by
  have key : (productHom η huniv g (x 1)).hom.map (V 0) (x 0) = R.A.obj.base _ := by
    revert hi
    fin_cases i
    · intro hi
      exact (congrArg ((productHom η huniv g (x 1)).hom.map (V 0)) hi).trans
        ((productHom η huniv g (x 1)).hom.map_base (V 0))
    · intro hi
      exact (congrArg (fun z => (productHom η huniv g z).hom.map (V 0) (x 0)) hi).trans
        (productHom_base η huniv g (V 0) (x 0))
  exact (congrArg (fun z => R.A.obj.structureMap _ W (map_pair_le g hW.ge) (z, OnePoint.some 0))
    key).trans (R.A.obj.structureMap_base _ _ _ _)

/-- `μ_g(x + a, y + b) = μ_g(x, y) + g(a, b)`. -/
theorem sphereMul_structureMap (g : Iso2 U) (V V' : Fin 2 → allLevels U)
    (hV : ∀ i, (V i).1 ≤ (V' i).1) (W W' : allLevels U) (hW : W.1 = (imageLevel g V).1)
    (hW' : W'.1 = (imageLevel g V').1) (hle : W.1 ≤ W'.1) (x : ∀ i, R.A.obj.space (V i))
    (a : ∀ i, ↥((V' i).1 ⊓ (V i).1ᗮ)) (b : ↥(W'.1 ⊓ W.1ᗮ))
    (hb : (b : U) = g (toLp 2 fun i => (a i : U))) :
    sphereMul η huniv g V' W' hW'
        (fun i => R.A.obj.structureMap _ _ (hV i) (x i, OnePoint.some (a i))) =
      R.A.obj.structureMap W W' hle (sphereMul η huniv g V W hW x, OnePoint.some b) := by
  change R.A.obj.structureMap _ W' (map_pair_le g hW'.ge)
    ((productHom η huniv g (R.A.obj.structureMap _ _ (hV 1) (x 1, OnePoint.some (a 1)))).hom.map
      (V' 0) (R.A.obj.structureMap _ _ (hV 0) (x 0, OnePoint.some (a 0))), OnePoint.some 0) =
    R.A.obj.structureMap W W' hle (R.A.obj.structureMap _ W (map_pair_le g hW.ge)
      ((productHom η huniv g (x 1)).hom.map (V 0) (x 0), OnePoint.some 0), OnePoint.some b)
  have h1 : (productHom η huniv g
        (R.A.obj.structureMap _ _ (hV 1) (x 1, OnePoint.some (a 1)))).hom.map (V' 0)
        (R.A.obj.structureMap _ _ (hV 0) (x 0, OnePoint.some (a 0))) = _ :=
    (productHom η huniv g _).hom.map_structureMap (V 0) (V' 0) (hV 0)
      (x 0, OnePoint.some (a 0))
  rw [h1, productHom_shift η huniv g (hV 1) (x 1) (a 1) (V 0) (x 0)]
  refine (congrArg (fun y => R.A.obj.structureMap _ W' (map_pair_le g hW'.ge) (y, OnePoint.some 0))
    (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _)).trans ?_
  refine (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _).symm)
  refine congrArg (fun c => R.A.obj.structureMap _ W' _ (_, OnePoint.some c)) (Subtype.ext ?_)
  change g (toLp 2 ![0, (a 1 : U)]) + g (toLp 2 ![(a 0 : U), 0]) + 0 = 0 + (b : U)
  rw [add_zero, zero_add, hb, ← map_add g.toLinearIsometry]
  congr 1
  ext i
  fin_cases i
  · exact zero_add (a 0 : U)
  · exact add_zero (a 1 : U)

/-- `μ` is continuous on the Thom spaces over compact sets of isometries, with parameters in a
compact space. -/
theorem sphereMul_continuous (K : Set (Iso2 U)) (hK : IsCompact K) (V : Fin 2 → allLevels U)
    (W : allLevels U) (hKW : ∀ g ∈ K, (imageLevel g V).1 ≤ W.1) (C : Type u) [TopologicalSpace C]
    [CompactSpace C] [T2Space C] (x : C(C, ∀ i, R.A.obj.space (V i))) :
    Continuous fun q : OnePoint {p : Iso2 U × W.1 // p.1 ∈ K ∧
        (p.2 : U) ∈ (imageLevel p.1 V).1ᗮ} × C =>
      q.1.elim (R.A.obj.base W) fun p => R.A.obj.structureMap (imageLevel p.1.1 V) W
        (hKW _ p.2.1) (sphereMul η huniv p.1.1 V _ rfl (x q.2),
          OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩) := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.1 hK
  have : T2Space (Iso2 U) := t2Space_isometries
  let ξ : C(↥K × C, Iso2 U) := ⟨fun t => t.1.1, continuous_subtype_val.comp continuous_fst⟩
  let y : C(↥K × C, R.A.obj.space (V 1)) :=
    ⟨fun t => x t.2 1, (continuous_apply 1).comp (x.continuous.comp continuous_snd)⟩
  have hspan : (ThomBundle.imageSpan ξ (pair (V 0) (V 1))).1 ≤ W.1 :=
    iSup_le fun t => map_pair_le _ (hKW _ t.1.2)
  let e : {p : Iso2 U × W.1 // p.1 ∈ K ∧ (p.2 : U) ∈ (imageLevel p.1 V).1ᗮ} × C ≃ₜ
      Bundle ξ (pair (V 0) (V 1)) W :=
    { toFun := fun p => ⟨((⟨p.1.1.1, p.1.2.1⟩, p.2), p.1.1.2),
        (mem_orthogonal_map_pair _ V _).1 p.1.2.2⟩
      invFun := fun z =>
        (⟨(z.1.1.1.1, z.1.2), z.1.1.1.2, (mem_orthogonal_map_pair _ V _).2 z.2⟩, z.1.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (((((continuous_fst.comp continuous_subtype_val).comp
        continuous_fst).subtype_mk _).prodMk continuous_snd).prodMk
          ((continuous_snd.comp continuous_subtype_val).comp continuous_fst)).subtype_mk _
      continuous_invFun := ((((continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst)).prodMk continuous_snd).comp
          continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)) }
  refine (continuous_eval.comp
    ((((continuous_subtype_val.comp (ThomSection.extend ξ R.A hspan).continuous).comp
      ((leftHom η huniv ξ y).hom.map (V 0)).continuous).comp
        ((continuous_apply (0 : Fin 2)).comp (x.continuous.comp continuous_snd))).prodMk
      ((OnePoint.join e).continuous.comp
        (continuous_fst.prodMk (OnePoint.continuous_coe.comp continuous_snd))))).congr ?_
  rintro ⟨q, c⟩
  induction q using OnePoint.rec with
  | infty => exact (ThomSection.extend ξ R.A hspan _).2
  | coe p =>
    refine (ThomSection.extend_apply ξ R.A hspan _ (e (p, c))).trans ?_
    refine (congrArg (fun z => R.A.obj.structureMap _ W _ (z, OnePoint.some _))
      (evalLevel_leftHom_apply η huniv ξ y _ (V 0) (x c 0))).trans ?_
    refine Eq.trans ?_ (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _).symm
    exact congrArg (fun z => R.A.obj.structureMap _ W _
      ((productHom η huniv p.1.1 (x c 1)).hom.map (V 0) (x c 0), OnePoint.some z))
      (Subtype.ext (zero_add (p.1.2 : U)).symm)

/-- `μ` is a map of `𝕃`-spectra: `k μ_g(x, y) = μ_{k ∘ g}(x, y)`. -/
theorem sphereMul_act
    (k : LinearIsometrySpace U U) (g : Iso2 U) (V : Fin 2 → allLevels U) (W : allLevels U)
    (hW : W.1 = (imageLevel g V).1)
    (hW' : (mapIsometry k.toLinearIsometry W).1 =
      (imageLevel (⟨k.toLinearIsometry.comp g.toLinearIsometry⟩ : Iso2 U) V).1)
    (x : ∀ i, R.A.obj.space (V i)) :
    LSpectrum.act R k W (sphereMul η huniv g V W hW x) =
      sphereMul η huniv ⟨k.toLinearIsometry.comp g.toLinearIsometry⟩ V
        (mapIsometry k.toLinearIsometry W) hW' x := by
  refine (act_structureMap_apply R k _ _ _ ⟨0, zero_mem _, zero_mem _⟩
    k.toLinearIsometry.map_zero.symm).trans ?_
  exact structureMap_congr_source (map_map_pair k g (V 0) (V 1)) _ _
    (productHom_act η huniv k g (x 1) (V 0) (x 0)) _ _ rfl

/-- The left unit law `μ_g(η v, y) = (g ∘ i₂) y + g(v, 0)`. -/
theorem sphereMul_unit_left (g : Iso2 U) (V₀ V₁ W : allLevels U)
    (hW : W.1 = (imageLevel g ![V₀, V₁]).1)
    (hle : (mapIsometry g.restrictSecond.toLinearIsometry V₁).1 ≤ W.1) (v : V₀.1)
    (y : R.A.obj.space V₁)
    (b : ↥(W.1 ⊓ (mapIsometry g.restrictSecond.toLinearIsometry V₁).1ᗮ))
    (hb : (b : U) = g (toLp 2 ![(v : U), 0])) :
    sphereMul η huniv g ![V₀, V₁] W hW
        (Fin.cons (η.map V₀ (OnePoint.some v, OnePoint.some 0)) (Fin.cons y finZeroElim)) =
      R.A.obj.structureMap _ W hle
        (LSpectrum.act R g.restrictSecond V₁ y, OnePoint.some b) := by
  refine (congrArg (fun z => R.A.obj.structureMap _ W (map_pair_le g hW.ge) (z, OnePoint.some 0))
    (productHom_unit η huniv g y V₀ v)).trans ?_
  refine (R.A.obj.structureMap_trans _ _ _ _ _ _ _ _).trans ?_
  exact congrArg (fun c => R.A.obj.structureMap _ W _ (_, OnePoint.some c))
    (Subtype.ext ((add_zero _).trans hb.symm))

end FoundationalLemmas.SAlgebra
