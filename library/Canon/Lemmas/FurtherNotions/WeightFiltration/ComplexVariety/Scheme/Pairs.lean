/-
Projective varieties are the complex points of reduced schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SmoothPairs
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.SpecPoints

/-!
# Projective varieties as schemes

A Zariski closed set of pairs of subspaces of `ℂ^n`, with its regular functions, is the complex
variety of the complex points of a reduced closed subscheme of the product of two Grassmannians.  In
the affine charts both have the entries of two matrices as coordinates.

## Main results

* `FurtherNotions.exists_isRegularChart_of_affineSpace`: affine charts of closed subschemes.
* `FurtherNotions.isHomeomorph_of_isRegularChart`: varieties with the same charts.
* `FurtherNotions.exists_homeomorph_reducedSubscheme`: projective varieties are the complex points of
  schemes.
-/

open CategoryTheory AlgebraicGeometry MvPolynomial StatementNotions.SchemePoints Topology
open FurtherTheory.AnalyticPoints (map evalHom_map le_preimage_top_of range_map_eq_pointsIn)

noncomputable section

namespace FurtherNotions

/-- Constants pull back to constants. -/
theorem constHom_pullback {K : Type} [Field K] {X Y : Over (Spec (CommRingCat.of K))} (f : X ⟶ Y)
    {U : Y.left.Opens} {V : X.left.Opens} (h : V ≤ f.left ⁻¹ᵁ U) :
    (f.left.appLE U V h).hom.comp (constHom U) = constHom V := by
  have e : Y.hom.appLE ⊤ U (le_preimage_top U) ≫ f.left.appLE U V h =
      X.hom.appLE ⊤ V (le_preimage_top V) := by
    rw [Scheme.Hom.appLE_comp_appLE]
    simp only [Over.w]
  rw [constHom, constHom, ← e]
  rfl

variable {P Y : Over (Spec (CommRingCat.of ℂ))} {σ : Type} {m : ℕ}

/-- **Affine charts of closed subschemes**: in a chart of the ambient scheme that is an affine
space, they are given by its coordinates. -/
theorem exists_isRegularChart_of_affineSpace (i : Y ⟶ P) [IsClosedImmersion i.left]
    (c : specAlgebra (MvPolynomial σ ℂ) ⟶ P) [IsOpenImmersion c.left]
    (φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial σ ℂ) (hφ : Function.Surjective φ) :
    ∃ f : analyticPoints Y → Fin m → ℂ,
      IsRegularChart IsSectionAt {p | map i p ∈ Set.range (map c)} f ∧
      ∀ p x, map i p = map c (specPoint (aeval x)) → f p = fun s => eval x (φ (X s)) := by
  let A := MvPolynomial σ ℂ
  let U : P.left.Opens := c.left ''ᵁ ⊤
  have hU : IsAffineOpen U := (isAffineOpen_top _).image_of_isOpenImmersion _
  have hcU : ⊤ ≤ c.left ⁻¹ᵁ U := (c.left.preimage_image_eq ⊤).ge
  let ρ : A →+* Γ(P.left, U) :=
    (c.left.appIso ⊤).inv.hom.comp (Scheme.ΓSpecIso (.of A)).inv.hom
  have hρ (a : A) : c.left.appLE U ⊤ hcU (ρ a) = (Scheme.ΓSpecIso (.of A)).inv a := by
    rw [← Scheme.Hom.appIso_hom']
    exact congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso (.of A)).inv a)) (c.left.appIso ⊤).inv_hom_id
  have hρ' : Function.Surjective ρ :=
    (c.left.appIso ⊤).commRingCatIsoToRingEquiv.symm.surjective.comp
      (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.symm.surjective
  have hc : Function.Injective (c.left.appLE U ⊤ hcU) := by
    rw [← Scheme.Hom.appIso_hom']
    exact (c.left.appIso ⊤).commRingCatIsoToRingEquiv.injective
  have hρC : ρ.comp (algebraMap ℂ A) = constHom U := RingHom.ext fun r => hc <| (hρ _).trans
    (DFunLike.congr_fun ((constHom_pullback c hcU).trans (constHom_specAlgebra A)) r).symm
  let V := i.left ⁻¹ᵁ U
  let π : MvPolynomial (Fin m) ℂ →+* Γ(Y.left, V) :=
    (i.left.app U).hom.comp (ρ.comp φ.toRingHom)
  have hπ : Function.Surjective π := (i.left.app_surjective U hU).comp (hρ'.comp hφ)
  have hC : π.comp C = constHom V := by
    rw [← constHom_pullback i le_rfl, ← hρC]
    refine RingHom.ext fun r => ?_
    show i.left.app U (ρ (φ (C r))) = i.left.appLE U V le_rfl (ρ (algebraMap ℂ A r))
    rw [Scheme.Hom.app_eq_appLE]
    exact congrArg (fun a => i.left.appLE U V le_rfl (ρ a)) (φ.commutes r)
  have hV : {p | map i p ∈ Set.range (map c)} = pointsIn V := by
    rw [range_map_eq_pointsIn, ← c.left.image_top_eq_opensRange]
    rfl
  classical
  refine ⟨fun p => if hp : p ∈ pointsIn V then coordinates π ⟨p, hp⟩ else 0, ?_, fun p x h => ?_⟩
  · rw [hV]
    exact isAffineChart_pointsIn (hU.preimage i.left) hπ hC fun y => dif_pos y.2
  · have hp : p ∈ pointsIn V := hV.le ⟨_, h.symm⟩
    refine (dif_pos hp).trans (funext fun s => ?_)
    let g := ρ (φ (X s))
    have h₁ : map c (specPoint (aeval x)) ∈ pointsIn U := h ▸ hp
    have h₂ : specPoint (aeval x) ∈ pointsIn (X := specAlgebra A) ⊤ := le_preimage_top_of _
    calc evalHom p hp (i.left.app U g) = evalHom (map i p) hp g := (evalHom_map i p hp g).symm
      _ = evalHom (map c (specPoint (aeval x))) h₁ g := by simp only [h]
      _ = evalHom (specPoint (aeval x)) h₂ (c.left.appLE U ⊤ hcU g) :=
        (evalHom_map c _ h₁ g).trans (evalHom_res hcU _ h₂ _).symm
      _ = eval x (φ (X s)) := by
        rw [hρ, evalHom_specPoint, aeval_eq_eval]

section Charts

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- A map is continuous if it is so in the coordinates of charts. -/
theorem continuous_of_coordinates {e : M → N} (h : ∀ x, ∃ (U : Set M) (V : Set N) (n : ℕ)
    (f : M → Fin n → ℂ) (g : N → Fin n → ℂ), x ∈ U ∧ IsOpen U ∧ Continuous (U.domRestrict f) ∧
      IsInducing (V.domRestrict g) ∧ ∀ y ∈ U, e y ∈ V ∧ g (e y) = f y) : Continuous e := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨U, V, n, f, g, hx, hU, hf, hg, he⟩ := h x
  have h₁ : Continuous fun y : U => (⟨e y, (he y y.2).1⟩ : V) :=
    hg.continuous_iff.2 (hf.congr fun y => (he y y.2).2.symm)
  have h₂ : Continuous (U.domRestrict e) := continuous_subtype_val.comp h₁
  exact (continuousOn_iff_continuous_domRestrict.2 h₂).continuousAt (hU.mem_nhds hx)

/-- **Varieties with the same charts** have the same classical topology and the same regular
functions. -/
theorem isHomeomorph_of_isRegularChart {R : (M → ℂ) → M → Prop} {R' : (N → ℂ) → N → Prop}
    {e : M → N} (he : Function.Bijective e) (h : ∀ x, ∃ (U : Set M) (V : Set N) (n : ℕ)
      (f : M → Fin n → ℂ) (g : N → Fin n → ℂ), x ∈ U ∧ IsRegularChart R U f ∧
        IsRegularChart R' V g ∧ (∀ y, e y ∈ V ↔ y ∈ U) ∧ ∀ y ∈ U, g (e y) = f y) :
    IsHomeomorph e ∧ ∀ z x, R' z (e x) ↔ R (z ∘ e) x := by
  let e' : M ≃ N := .ofBijective e he
  refine ⟨(Homeomorph.mk e' (continuous_of_coordinates fun x => ?_)
    (continuous_of_coordinates fun y => ?_)).isHomeomorph, fun z x => ?_⟩
  · obtain ⟨U, V, n, f, g, hx, hf, hg, hV, hgf⟩ := h x
    exact ⟨U, V, n, f, g, hx, hf.1, hf.2.1.continuous, hg.2.1.isInducing,
      fun y hy => ⟨(hV y).2 hy, hgf y hy⟩⟩
  · obtain ⟨x, rfl⟩ := he.2 y
    obtain ⟨U, V, n, f, g, hx, hf, hg, hV, hgf⟩ := h x
    refine ⟨V, U, n, g, f, (hV x).2 hx, hg.1, hg.2.1.continuous, hf.2.1.isInducing, fun y hy => ?_⟩
    obtain ⟨x, rfl⟩ := he.2 y
    have hx := (hV x).1 hy
    rw [show e'.invFun (e x) = x from e'.symm_apply_apply x]
    exact ⟨hx, (hgf x hx).symm⟩
  · obtain ⟨U, V, n, f, g, hx, hf, hg, hV, hgf⟩ := h x
    rw [hg.2.2.2 _ ((hV x).2 hx), hf.2.2.2 x hx, hgf x hx]
    refine exists_congr fun P => exists_congr fun Q => and_congr_right fun _ => ?_
    rw [he.2.forall]
    refine forall_congr' fun y => ⟨fun h hy => ?_, fun h hy => ?_⟩
    · rw [← hgf y hy]
      exact h ((hV y).2 hy)
    · rw [hgf y ((hV y).1 hy)]
      exact h ((hV y).1 hy)

end Charts

section Pairs

open Module Module.Grassmannian WeightFiltration
open _root_.Grassmannian (ChartVariables normalMatrix normalMatrix_apply pairChart)

attribute [local instance] Grassmannian.classicalTopology

variable {n a b : ℕ}

/-- The entries of a normal matrix are the coordinates of the subspace. -/
theorem normalCoord_of_isCoframe {I : Fin a → Fin n} (hI : Function.Injective I)
    {W : Grassmannian ℂ (Fin n → ℂ) a} {x : ChartVariables I → ℂ}
    (hW : W.IsCoframe (rowForm (normalRows I x))) :
    W ∈ normalSet (Pi.basisFun ℂ (Fin n)) I ∧
      ∀ s, normalCoord (Pi.basisFun ℂ (Fin n)) I W s = normalRows I x s.1 s.2 := by
  have h : rowForm (normalRows I x) =
      rowForms (Pi.basisFun ℂ (Fin n)) (Matrix.of (normalRows I x)) :=
    funext fun i => (Pi.basisFun ℂ (Fin n)).ext fun j => by
      rw [Basis.constr_basis, Pi.basisFun_apply]
      exact rowForm_single _ i j
  have hA : (Matrix.of (normalRows I x)).submatrix id I = 1 := by
    have h := congrArg (fun M => M.map (eval x))
      (_root_.Grassmannian.normalMatrix_submatrix (k := ℂ) hI)
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  rw [h] at hW
  refine ⟨⟨_, hW, (pluckerCoord_rowForms hA).trans_ne one_ne_zero⟩, fun s => ?_⟩
  rw [normalCoord_eq hW, pluckerCoord_rowForms_update hA, pluckerCoord_rowForms hA, div_one]
  rfl

/-- The subspaces in a chart have a normal matrix. -/
theorem exists_isCoframe_of_mem_normalSet {I : Fin a → Fin n} (hI : Function.Injective I)
    {W : Grassmannian ℂ (Fin n → ℂ) a} (hW : W ∈ normalSet (Pi.basisFun ℂ (Fin n)) I) :
    ∃ x, W.IsCoframe (rowForm (normalRows I x)) := by
  obtain ⟨φ, hφ, h⟩ := hW
  have hA : rowForm (fun i j => φ i (Pi.single j 1)) = φ :=
    funext fun i => LinearMap.pi_ext' fun j => LinearMap.ext_ring (rowForm_single _ i j)
  rw [← hA] at hφ h
  have h' : pluckerCoord (rowForm fun i j => φ i (Pi.single j 1)) (columnVectors I) ≠ 0 := by
    convert h using 2
    exact funext fun k => (Pi.basisFun_apply ℂ (Fin n) (I k)).symm
  exact ⟨_, (normalRows_chartCoords hI h').symm ▸ isCoframe_dualRows hφ h'⟩

instance : IsProper (pairScheme n a b).hom := by
  have : IsProper (grassmannianScheme ℂ (Fin n) a).hom :=
    _root_.Grassmannian.isProper_toBase ℂ (Fin n) a
  have : IsProper (grassmannianScheme ℂ (Fin n) b).hom :=
    _root_.Grassmannian.isProper_toBase ℂ (Fin n) b
  exact inferInstanceAs (IsProper (Limits.pullback.fst (grassmannianScheme ℂ (Fin n) a).hom
    (grassmannianScheme ℂ (Fin n) b).hom ≫ (grassmannianScheme ℂ (Fin n) a).hom))

instance (S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)) :
    IsProper (reducedSubscheme S).hom :=
  inferInstanceAs (IsProper ((pairIdeal S).subschemeι ≫ (pairScheme n a b).hom))

/-- The entries of the two normal matrices of a chart. -/
def pairEntries (I : Fin a → Fin n) (J : Fin b → Fin n) (s : (Fin a × Fin n) ⊕ (Fin b × Fin n)) :
    MvPolynomial (ChartVariables I ⊕ ChartVariables J) ℂ :=
  s.elim (fun s => rename Sum.inl (normalMatrix ℂ I s.1 s.2))
    fun s => rename Sum.inr (normalMatrix ℂ J s.1 s.2)

theorem aeval_pairEntries_surjective {m : ℕ} (I : Fin a → Fin n) (J : Fin b → Fin n)
    (e : Fin m ≃ (Fin a × Fin n) ⊕ (Fin b × Fin n)) :
    Function.Surjective (aeval (R := ℂ) fun s => pairEntries I J (e s)) := by
  let g (s : ChartVariables I ⊕ ChartVariables J) : MvPolynomial (Fin m) ℂ :=
    X (e.symm (s.map (fun p => (p.1, p.2.1)) fun p => (p.1, p.2.1)))
  have h : (aeval (R := ℂ) fun s => pairEntries I J (e s)).comp (aeval g) = AlgHom.id ℂ _ := by
    refine algHom_ext fun s => ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X, e.apply_symm_apply]
    match s with
    | .inl s => exact (congrArg _ (normalMatrix_apply s.1 s.2.2)).trans (rename_X _ _)
    | .inr s => exact (congrArg _ (normalMatrix_apply s.1 s.2.2)).trans (rename_X _ _)
  exact fun P => ⟨aeval g P, DFunLike.congr_fun h P⟩

variable {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- **Projective varieties are the complex points of schemes.**  A Zariski closed set `S` of pairs
of subspaces of `ℂ^n`, with its classical topology and its regular functions, is the complex variety
of the complex points of a reduced closed subscheme of the product of two Grassmannians. -/
theorem exists_homeomorph_reducedSubscheme (hS : IsZariskiClosedPair S) :
    ∃ e : S ≃ₜ analyticPoints (reducedSubscheme S),
      (∀ W, toHom (e W) ≫ (pairIdeal S).subschemeι = pairPoint W.1) ∧
      ∀ z W, (ComplexVariety.ofScheme (reducedSubscheme S)).IsRegularAt z (e W) ↔
        (ComplexVariety.ofPair hS).IsRegularAt (z ∘ e) W := by
  let B := Pi.basisFun ℂ (Fin n)
  let Y := reducedSubscheme S
  let P := pairScheme n a b
  let i : Y ⟶ P := Over.homMk (pairIdeal S).subschemeι rfl
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (pairIdeal S).subschemeι)
  have hp (W : S) : ∃ p : analyticPoints Y, toHom p ≫ i.left = pairPoint W.1 := by
    obtain ⟨y, hy⟩ := (exists_comp_eq_pairPoint_iff hS W.1).1 W.2
    refine ⟨⟨y, ?_⟩, hy⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P.hom) hy).trans ?_)
    exact (pairPoint_comp_hom W.1).trans (by simp)
  choose e he using hp
  let c {I : Fin a → Fin n} {J : Fin b → Fin n} (hI : Function.Injective I)
      (hJ : Function.Injective J) :
      specAlgebra (MvPolynomial (ChartVariables I ⊕ ChartVariables J) ℂ) ⟶ P :=
    Over.homMk (pairChart ℂ hI hJ) (_root_.Grassmannian.pairChart_toBase ℂ hI hJ)
  have hc {I : Fin a → Fin n} {J : Fin b → Fin n} (hI : Function.Injective I)
      (hJ : Function.Injective J) : IsOpenImmersion (c hI hJ).left :=
    inferInstanceAs (IsOpenImmersion (pairChart ℂ hI hJ))
  have hce {I : Fin a → Fin n} {J : Fin b → Fin n} (hI : Function.Injective I)
      (hJ : Function.Injective J) (W : S) {x}
      (h₁ : W.1.1.IsCoframe (rowForm (normalRows I (x ∘ Sum.inl))))
      (h₂ : W.1.2.IsCoframe (rowForm (normalRows J (x ∘ Sum.inr)))) :
      map i (e W) = map (c hI hJ) (specPoint (aeval x)) :=
    toHom_injective ((he W).trans (pairPoint_eq_comp_pairChart hI hJ h₁ h₂))
  -- the points of a chart are pairs of subspaces
  have hx {I : Fin a → Fin n} {J : Fin b → Fin n} (hI : Function.Injective I)
      (hJ : Function.Injective J) {p : analyticPoints Y}
      (hp : map i p ∈ Set.range (map (c hI hJ))) :
      ∃ (W : S) (x : ChartVariables I ⊕ ChartVariables J → ℂ), e W = p ∧
        W.1.1.IsCoframe (rowForm (normalRows I (x ∘ Sum.inl))) ∧
        W.1.2.IsCoframe (rowForm (normalRows J (x ∘ Sum.inr))) := by
    obtain ⟨q, hq⟩ := hp
    obtain ⟨φ, rfl⟩ := specPoint_surjective q
    obtain ⟨x, rfl⟩ : ∃ x, φ = aeval x :=
      ⟨fun s => φ (X s), algHom_ext fun s => (aeval_X (fun s => φ (X s)) s).symm⟩
    obtain ⟨W₁, h₁⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
      (pluckerCoord_normalRows hI (x ∘ Sum.inl))
    obtain ⟨W₂, h₂⟩ := FurtherTheory.exists_isCoframe_of_pluckerCoord_ne_zero
      (pluckerCoord_normalRows hJ (x ∘ Sum.inr))
    have h : toHom p ≫ i.left = pairPoint (W₁, W₂) :=
      (congrArg toHom hq).symm.trans (pairPoint_eq_comp_pairChart hI hJ (W := (W₁, W₂)) h₁ h₂).symm
    refine ⟨⟨(W₁, W₂), (exists_comp_eq_pairPoint_iff hS _).2 ⟨_, h⟩⟩, x, toHom_injective ?_, h₁, h₂⟩
    exact (cancel_mono i.left).1 ((he _).trans h.symm)
  have hcover (p : analyticPoints Y) : ∃ (I : Fin a → Fin n) (J : Fin b → Fin n)
      (hI : Function.Injective I) (hJ : Function.Injective J),
        map i p ∈ Set.range (map (c hI hJ)) := by
    obtain ⟨I, J, hI, hJ, h⟩ :=
      _root_.Grassmannian.exists_mem_range_pairChart ℂ (basePoint (map i p))
    exact ⟨I, J, hI, hJ, (range_map_eq_pointsIn (c hI hJ)).ge (mem_pointsIn_iff.2 h)⟩
  have hbij : Function.Bijective e := by
    refine ⟨fun W W' h => Subtype.ext (pairPoint_injective ?_), fun p => ?_⟩
    · rw [← he, ← he, h]
    · obtain ⟨I, J, hI, hJ, hp⟩ := hcover p
      obtain ⟨W, x, hW, -⟩ := hx hI hJ hp
      exact ⟨W, hW⟩
  obtain ⟨h, h'⟩ := isHomeomorph_of_isRegularChart (R := FurtherNotions.IsRegularAt) (R' := IsSectionAt)
    hbij fun W => by
      obtain ⟨I, J, hI, hJ, hW⟩ := hcover (e W)
      let E := (Fin a × Fin n) ⊕ (Fin b × Fin n)
      obtain ⟨g, hg, hgx⟩ := exists_isRegularChart_of_affineSpace i (c hI hJ) _
        (aeval_pairEntries_surjective I J (Fintype.equivFin E).symm)
      have hmem (W : S) : e W ∈ {p | map i p ∈ Set.range (map (c hI hJ))} ↔
          W ∈ pairNormalSet B I J S := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨W', x, hW', h₁, h₂⟩ := hx hI hJ h
          rw [← hbij.1 hW']
          exact ⟨(normalCoord_of_isCoframe hI h₁).1, (normalCoord_of_isCoframe hJ h₂).1⟩
        · obtain ⟨x, h₁⟩ := exists_isCoframe_of_mem_normalSet hI h.1
          obtain ⟨y, h₂⟩ := exists_isCoframe_of_mem_normalSet hJ h.2
          exact ⟨_, (hce hI hJ W (x := Sum.elim x y) h₁ h₂).symm⟩
      refine ⟨pairNormalSet B I J S, _, _, _, g, (hmem W).1 hW,
        isAffineChart_comp_equiv (Fintype.equivFin E).symm (isOpen_pairNormalSet B I J)
          (isEmbedding_pairNormalCoord B I J) (isAlgebraicSet_pairNormalCoord B I J hS)
          fun _ hx => isRegularAt_iff_pairNormalCoord hx, hg, hmem, fun W' hW' => ?_⟩
      obtain ⟨x, h₁⟩ := exists_isCoframe_of_mem_normalSet hI hW'.1
      obtain ⟨y, h₂⟩ := exists_isCoframe_of_mem_normalSet hJ hW'.2
      refine (hgx _ _ (hce hI hJ W' (x := Sum.elim x y) h₁ h₂)).trans (funext fun s => ?_)
      rw [aeval_X, Function.comp_apply]
      match (Fintype.equivFin E).symm s with
      | .inl s => exact (eval_rename _ _ _).trans ((normalCoord_of_isCoframe hI h₁).2 s).symm
      | .inr s => exact (eval_rename _ _ _).trans ((normalCoord_of_isCoframe hJ h₂).2 s).symm
  refine ⟨h.homeomorph, he, fun z W => ?_⟩
  rw [isRegularAt_ofPair]
  exact isRegularAt_ofScheme.trans (h' z W)

end Pairs

end FurtherNotions
