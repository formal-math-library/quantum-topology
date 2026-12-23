import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompose
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductCoordinates
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.ProductFlat

/-!
# The chart of a product of a morphism with a smooth scheme

On a product of affine opens with coordinates the functions are the pushout of those on the
factors, and the coordinates of both are coordinates. A chart of `f : X ⟶ Y` and coordinates on an
affine open of `Z` give a chart of `f × Z`, whose derivations along the fibres are those of the
chart of `f` on the functions of `X` and kill the functions of `Z`.

## Main results

* `LanglandsSatake.isPushout_prod_sections`: functions on a product of affine opens.
* `LanglandsSatake.prodFibreChart`: the chart of `f × Z`.
* `LanglandsSatake.ops_mul_fst_prodFibreChart`, `LanglandsSatake.commute_snd_ops_prodFibreChart`:
  its derivations against the functions of the factors.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  DerivedGeometry ClassicalLanglands ClassicalLanglands.SixOperations

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

section Sections

variable {k : Type u} [Field k] {X Z P : Over (Spec (CommRingCat.of k))} (p : P ⟶ X) (q : P ⟶ Z)

/-- The product of opens of the factors, for a product `P` of `X` and `Z`. -/
abbrev prodOpen (U : X.left.Opens) (W : Z.left.Opens) : P.left.Opens :=
  p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ W

variable {U : X.left.Opens} {W : Z.left.Opens}

/-- Functions of the first factor on a product of opens. -/
abbrev fstSection (U : X.left.Opens) (W : Z.left.Opens) :
    Γ(X.left, U) →ₐ[k] Γ(P.left, prodOpen p q U W) :=
  pullbackSections p inf_le_left

/-- Functions of the second factor on a product of opens. -/
abbrev sndSection (U : X.left.Opens) (W : Z.left.Opens) :
    Γ(Z.left, W) →ₐ[k] Γ(P.left, prodOpen p q U W) :=
  pullbackSections q inf_le_right

variable {p q} (H : IsPullback p.left q.left X.hom Z.hom)

include H in
/-- A product of affine opens is affine. -/
theorem isAffineOpen_prodOpen (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    IsAffineOpen (prodOpen p q U W) := by
  refine Scheme.Modules.isAffineOpen_preimage_inf_of_isPullback
    (g := Z.hom) (f := X.hom) H.flip U (fun W' hW' => ?_) W hW
  have : IsAffine (U : Scheme) := hU
  have : IsAffineHom (U.ι ≫ X.hom) := inferInstance
  have h := hW'.preimage (U.ι ≫ X.hom)
  rwa [Scheme.Hom.comp_preimage, ← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion U.ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] at h

include H in
/-- The functions on a product of affine opens are the pushout of those on the factors. -/
theorem isPushout_prod_sections (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    letI := pullAlgebra p (inf_le_left : prodOpen p q U W ≤ _)
    letI := pullAlgebra q (inf_le_right : prodOpen p q U W ≤ _)
    haveI := pullAlgebra_isScalarTower p (inf_le_left : prodOpen p q U W ≤ _)
    haveI := pullAlgebra_isScalarTower q (inf_le_right : prodOpen p q U W ≤ _)
    Algebra.IsPushout k Γ(X.left, U) Γ(Z.left, W) Γ(P.left, prodOpen p q U W) := by
  let := pullAlgebra p (inf_le_left : prodOpen p q U W ≤ _)
  let := pullAlgebra q (inf_le_right : prodOpen p q U W ≤ _)
  have := pullAlgebra_isScalarTower p (inf_le_left : prodOpen p q U W ≤ _)
  have := pullAlgebra_isScalarTower q (inf_le_right : prodOpen p q U W ≤ _)
  have hiso := isIso_pushoutSection_of_isAffineOpen H (US := ⊤) (UT := W) (UX := U)
    (UY := prodOpen p q U W) le_top le_top rfl (isAffineOpen_top _) hW hU
  have hpo := (isIso_pushoutSection_iff H le_top le_top (show prodOpen p q U W = _ from rfl)).1 hiso
  let e := (Scheme.ΓSpecIso (CommRingCat.of k)).symm
  exact CommRingCat.isPushout_iff_isPushout.1 <|
    hpo.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        ext x
        exact congrArg _ (e.inv_hom_id_apply x).symm)
      (by
        ext x
        exact congrArg _ (e.inv_hom_id_apply x).symm) rfl rfl

variable [Smooth Z.hom] (hU : IsAffineOpen U) (hW : IsAffineOpen W) {m n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin m)) (e : CoordinateSystem k Γ(Z.left, W) (Fin n))

include H hU hW in
/-- Coordinates of the factors are coordinates on a product of affine opens. -/
theorem exists_prodCoordinates :
    ∃ c' : CoordinateSystem k Γ(P.left, prodOpen p q U W) (Fin (m + n)),
      c'.coord = Fin.append (fun i => fstSection p q U W (c.coord i))
        fun j => sndSection p q U W (e.coord j) :=
  letI := pullAlgebra p (inf_le_left : prodOpen p q U W ≤ _)
  letI := pullAlgebra q (inf_le_right : prodOpen p q U W ≤ _)
  haveI := pullAlgebra_isScalarTower p (inf_le_left : prodOpen p q U W ≤ _)
  haveI := pullAlgebra_isScalarTower q (inf_le_right : prodOpen p q U W ≤ _)
  haveI := isPushout_prod_sections H hU hW
  haveI : Algebra.Smooth k Γ(Z.left, W) := smooth_sections (k := k) hW
  exists_productCoordinates c e

/-- The coordinates on a product of affine opens. -/
def prodCoordinates : CoordinateSystem k Γ(P.left, prodOpen p q U W) (Fin (m + n)) :=
  (exists_prodCoordinates H hU hW c e).choose

theorem prodCoordinates_coord : (prodCoordinates H hU hW c e).coord =
    Fin.append (fun i => fstSection p q U W (c.coord i)) fun j => sndSection p q U W (e.coord j) :=
  (exists_prodCoordinates H hU hW c e).choose_spec

/-- On functions of the first factor its derivations are those of the first factor. -/
theorem deriv_castAdd_prodCoordinates_fst (i : Fin m) (b : Γ(X.left, U)) :
    (prodCoordinates H hU hW c e).deriv (Fin.castAdd n i) (fstSection p q U W b) =
      fstSection p q U W (c.deriv i b) := by
  classical
  let := pullAlgebra p (inf_le_left : prodOpen p q U W ≤ _)
  have := pullAlgebra_isScalarTower p (inf_le_left : prodOpen p q U W ≤ _)
  refine Derivation.congr_fun (c.derivation_ext
    (d := ((prodCoordinates H hU hW c e).deriv (Fin.castAdd n i)).compAlgebraMap Γ(X.left, U))
    (e := (Algebra.linearMap Γ(X.left, U) _).compDer (c.deriv i)) fun j => ?_) b
  change (prodCoordinates H hU hW c e).deriv (Fin.castAdd n i) (fstSection p q U W (c.coord j)) =
    fstSection p q U W (c.deriv i (c.coord j))
  have h : fstSection p q U W (c.coord j) =
      (prodCoordinates H hU hW c e).coord (Fin.castAdd n j) := by
    rw [prodCoordinates_coord, Fin.append_left]
  rw [h, CoordinateSystem.deriv_coord, CoordinateSystem.deriv_coord, apply_ite (fstSection p q U W),
    map_one, map_zero]
  simp only [Fin.castAdd_inj]

/-- The derivations of the first factor kill the functions of the second. -/
theorem deriv_castAdd_prodCoordinates_snd (i : Fin m) (b : Γ(Z.left, W)) :
    (prodCoordinates H hU hW c e).deriv (Fin.castAdd n i) (sndSection p q U W b) = 0 := by
  classical
  let := pullAlgebra q (inf_le_right : prodOpen p q U W ≤ _)
  have := pullAlgebra_isScalarTower q (inf_le_right : prodOpen p q U W ≤ _)
  refine Derivation.congr_fun (e.derivation_ext
    (d := ((prodCoordinates H hU hW c e).deriv (Fin.castAdd n i)).compAlgebraMap Γ(Z.left, W))
    (e := 0) fun j => ?_) b
  change (prodCoordinates H hU hW c e).deriv (Fin.castAdd n i) (sndSection p q U W (e.coord j)) = 0
  have h : sndSection p q U W (e.coord j) =
      (prodCoordinates H hU hW c e).coord (Fin.natAdd m j) := by
    rw [prodCoordinates_coord, Fin.append_right]
  rw [h, CoordinateSystem.deriv_coord, if_neg]
  exact fun h => absurd (congrArg Fin.val h) (by simp; omega)

end Sections

section Composites

variable {k : Type u} [Field k] {P Q R T : Over (Spec (CommRingCat.of k))}

/-- Pulling back along a composite is pulling back twice. -/
theorem pullbackSections_eq_comp {p : P ⟶ T} {a : P ⟶ Q} {b : Q ⟶ T} (h : p = a ≫ b)
    {U : P.left.Opens} {V : Q.left.Opens} {S : T.left.Opens} (hp : U ≤ p.left ⁻¹ᵁ S)
    (ha : U ≤ a.left ⁻¹ᵁ V) (hb : V ≤ b.left ⁻¹ᵁ S) (x : Γ(T.left, S)) :
    pullbackSections p hp x = pullbackSections a ha (pullbackSections b hb x) := by
  subst h
  exact pullbackSections_comp ha hb hp x

/-- The two ways round a commuting square pull functions back alike. -/
theorem pullbackSections_swap {a : P ⟶ Q} {b : Q ⟶ T} {a' : P ⟶ R} {b' : R ⟶ T}
    (h : a ≫ b = a' ≫ b') {U : P.left.Opens} {V : Q.left.Opens} {V' : R.left.Opens}
    {S : T.left.Opens} (ha : U ≤ a.left ⁻¹ᵁ V) (hb : V ≤ b.left ⁻¹ᵁ S) (ha' : U ≤ a'.left ⁻¹ᵁ V')
    (hb' : V' ≤ b'.left ⁻¹ᵁ S) (x : Γ(T.left, S)) :
    pullbackSections a ha (pullbackSections b hb x) =
      pullbackSections a' ha' (pullbackSections b' hb' x) := by
  have hab : U ≤ (a ≫ b).left ⁻¹ᵁ S := fun y hy => hb (ha hy)
  exact (pullbackSections_comp ha hb hab x).symm.trans (pullbackSections_eq_comp h hab ha' hb' x)

end Composites

section Ops

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {d : ℕ} (c : FibreChart f d)

/-- A derivation along the fibres past a function. -/
theorem ops_mul_mulOn (l : Fin d) (a : Γ(X.left, c.source)) :
    c.ops l * (show (differentialOperatorSheaf X).obj.obj (op c.source) from mulOn X c.source a) =
      (show (differentialOperatorSheaf X).obj.obj (op c.source) from mulOn X c.source a) * c.ops l +
        (show (differentialOperatorSheaf X).obj.obj (op c.source) from
          mulOn X c.source (c.sourceCoord.deriv (Fin.natAdd c.dim l) a)) := by
  let Φ := differentialFrameOn X c.isAffineOpen_source c.sourceCoord
  have h : Φ.op (Fin.natAdd c.dim l) * Φ.coeff a = Φ.coeff a * Φ.op (Fin.natAdd c.dim l) +
      Φ.coeff (c.sourceCoord.deriv (Fin.natAdd c.dim l) a) :=
    Φ.op_coeff _ _
  rw [coe_differentialFrameOn_coeff X c.isAffineOpen_source c.sourceCoord,
    coe_differentialFrameOn_coeff X c.isAffineOpen_source c.sourceCoord] at h
  exact h

/-- A function killed by a derivation along the fibres commutes with it. -/
theorem commute_mulOn_ops_of_deriv_eq_zero (l : Fin d) (a : Γ(X.left, c.source))
    (ha : c.sourceCoord.deriv (Fin.natAdd c.dim l) a = 0) :
    Commute (show (differentialOperatorSheaf X).obj.obj (op c.source) from mulOn X c.source a)
      (c.ops l) := by
  have h := ops_mul_mulOn c l a
  rw [ha, map_zero] at h
  exact (h.trans (add_zero _)).symm

end Ops

/-- Moving the last summand in the middle. -/
def sumFinMiddle (a d n : ℕ) : Fin (a + d + n) ≃ Fin (a + n + d) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans
    (((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv)))

theorem sumFinMiddle_symm_natAdd (a d n : ℕ) (l : Fin d) :
    (sumFinMiddle a d n).symm (Fin.natAdd (a + n) l) = Fin.castAdd n (Fin.natAdd a l) := by
  simp [sumFinMiddle]

theorem sumFinMiddle_symm_castAdd_castAdd (a d n : ℕ) (i : Fin a) :
    (sumFinMiddle a d n).symm (Fin.castAdd d (Fin.castAdd n i)) =
      Fin.castAdd n (Fin.castAdd d i) := by
  simp [sumFinMiddle]

theorem sumFinMiddle_symm_castAdd_natAdd (a d n : ℕ) (j : Fin n) :
    (sumFinMiddle a d n).symm (Fin.castAdd d (Fin.natAdd a j)) = Fin.natAdd (a + d) j := by
  simp [sumFinMiddle]

section Chart

variable {k : Type u} [Field k] {X Y Z P Q : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {p : P ⟶ X} {q : P ⟶ Z} (H : IsPullback p.left q.left X.hom Z.hom) {pY : Q ⟶ Y} {qY : Q ⟶ Z}
  (HY : IsPullback pY.left qY.left Y.hom Z.hom) {F : P ⟶ Q} (hp : F ≫ pY = p ≫ f)
  (hq : F ≫ qY = q) {d n : ℕ} [Smooth Z.hom] (c : FibreChart f d) {W : Z.left.Opens}
  (hW : IsAffineOpen W) (e : CoordinateSystem k Γ(Z.left, W) (Fin n))

/-- The chart of `f × Z` from a chart of `f` and coordinates of `Z`. -/
def prodFibreChart : FibreChart F d where
  source := prodOpen p q c.source W
  target := prodOpen pY qY c.target W
  isAffineOpen_source := isAffineOpen_prodOpen H c.isAffineOpen_source hW
  isAffineOpen_target := isAffineOpen_prodOpen HY c.isAffineOpen_target hW
  source_le := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change (F ≫ pY).left x ∈ c.target
      rw [hp]
      exact c.source_le hx.1
    · change (F ≫ qY).left x ∈ W
      rw [hq]
      exact hx.2
  dim := c.dim + n
  targetCoord := prodCoordinates HY c.isAffineOpen_target hW c.targetCoord e
  sourceCoord := (prodCoordinates H c.isAffineOpen_source hW c.sourceCoord e).reindex
    (sumFinMiddle c.dim d n)
  coord_castAdd i := by
    rw [CoordinateSystem.reindex_coord, prodCoordinates_coord, prodCoordinates_coord]
    induction i using Fin.addCases with
    | left i =>
      rw [sumFinMiddle_symm_castAdd_castAdd, Fin.append_left, Fin.append_left, c.coord_castAdd]
      exact pullbackSections_swap hp.symm _ _ _ _ _
    | right j =>
      rw [sumFinMiddle_symm_castAdd_natAdd, Fin.append_right, Fin.append_right]
      exact pullbackSections_eq_comp hq.symm
        _ _ _ _

/-- Along the fibres the derivations of the product chart are those of the chart. -/
theorem deriv_natAdd_prodFibreChart_fst (l : Fin d) (b : Γ(X.left, c.source)) :
    (prodFibreChart H HY hp hq c hW e).sourceCoord.deriv
        (Fin.natAdd (prodFibreChart H HY hp hq c hW e).dim l)
        (fstSection p q c.source W b) =
      fstSection p q c.source W (c.sourceCoord.deriv (Fin.natAdd c.dim l) b) := by
  refine Eq.trans (Derivation.congr_fun (CoordinateSystem.deriv_reindex _ _ _) _) ?_
  change (prodCoordinates H c.isAffineOpen_source hW c.sourceCoord e).deriv
    ((sumFinMiddle c.dim d n).symm (Fin.natAdd (c.dim + n) l)) _ = _
  rw [sumFinMiddle_symm_natAdd, deriv_castAdd_prodCoordinates_fst]

/-- The derivations along the fibres of the product chart kill the functions of `Z`. -/
theorem deriv_natAdd_prodFibreChart_snd (l : Fin d) (b : Γ(Z.left, W)) :
    (prodFibreChart H HY hp hq c hW e).sourceCoord.deriv
        (Fin.natAdd (prodFibreChart H HY hp hq c hW e).dim l)
        (sndSection p q c.source W b) = 0 := by
  refine Eq.trans (Derivation.congr_fun (CoordinateSystem.deriv_reindex _ _ _) _) ?_
  change (prodCoordinates H c.isAffineOpen_source hW c.sourceCoord e).deriv
    ((sumFinMiddle c.dim d n).symm (Fin.natAdd (c.dim + n) l)) _ = _
  rw [sumFinMiddle_symm_natAdd]
  exact deriv_castAdd_prodCoordinates_snd H _ _ _ _ _ _

variable [CharZero k]

/-- The derivations along the fibres past a function of `X`. -/
theorem ops_mul_fst_prodFibreChart (l : Fin d) (b : Γ(X.left, c.source)) :
    (prodFibreChart H HY hp hq c hW e).ops l *
        (show (differentialOperatorSheaf P).obj.obj
            (op (prodFibreChart H HY hp hq c hW e).source) from
          mulOn P _ (fstSection p q c.source W b)) =
      (show (differentialOperatorSheaf P).obj.obj
            (op (prodFibreChart H HY hp hq c hW e).source) from
          mulOn P _ (fstSection p q c.source W b)) * (prodFibreChart H HY hp hq c hW e).ops l +
        (show (differentialOperatorSheaf P).obj.obj
            (op (prodFibreChart H HY hp hq c hW e).source) from
          mulOn P _
            (fstSection p q c.source W (c.sourceCoord.deriv (Fin.natAdd c.dim l) b))) := by
  rw [← deriv_natAdd_prodFibreChart_fst H HY hp hq c hW e l b]
  exact ops_mul_mulOn (prodFibreChart H HY hp hq c hW e) l _

/-- The derivations along the fibres commute with the functions of `Z`. -/
theorem commute_snd_ops_prodFibreChart (l : Fin d) (b : Γ(Z.left, W)) :
    Commute (show (differentialOperatorSheaf P).obj.obj
          (op (prodFibreChart H HY hp hq c hW e).source)
        from mulOn P _ (sndSection p q c.source W b)) ((prodFibreChart H HY hp hq c hW e).ops l) :=
  (commute_mulOn_ops_of_deriv_eq_zero (prodFibreChart H HY hp hq c hW e) l _
    (deriv_natAdd_prodFibreChart_snd H HY hp hq c hW e l b))

end Chart

end LanglandsSatake

end
