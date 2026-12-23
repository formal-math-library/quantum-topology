import Canon.Lemmas.FurtherTheory.StolzTeichner.GlobalFunctions
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothMaps

/-!
# Manifolds as supermanifolds

A Hausdorff, second countable manifold `X` with its smooth complex functions is a supermanifold of
odd dimension zero.  The smooth maps to `X` are the morphisms to this supermanifold.

## Main definitions

* `FurtherTheory.CSManifold.ofManifold p X`: the supermanifold.

## Main results

* `FurtherTheory.CSManifold.Hom.bijective_toSmoothMap`: the maps to it.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open Supermanifold (chartPreimage)

variable {p : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin p)) X]
  {U V : Opens X}

variable (p U) in
/-- The smooth complex functions on an open set of a manifold. -/
def complexFunctions : Subalgebra ℂ (U → ℂ) where
  carrier := {f | ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ f}
  mul_mem' hf hg :=
    ContDiff.comp_contMDiff (g := fun z : ℂ × ℂ => z.1 * z.2) contDiff_mul (hf.prodMk_space hg)
  add_mem' hf hg := hf.add hg
  algebraMap_mem' _ := contMDiff_const

open Classical in
/-- The extension of a function on an open set by zero. -/
def extendByZero (f : U → ℂ) (x : X) : ℂ :=
  if h : x ∈ U then f ⟨x, h⟩ else 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin p)) X] in
theorem extendByZero_apply (f : U → ℂ) {x : X} (hx : x ∈ U) : extendByZero f x = f ⟨x, hx⟩ :=
  dif_pos hx

theorem mem_complexFunctions_iff {f : U → ℂ} : f ∈ complexFunctions p U ↔ ∀ x ∈ U,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ (extendByZero f) x := by
  have h : f = fun y : U => extendByZero f y := funext fun y => (extendByZero_apply f y.2).symm
  refine ⟨fun hf x hx => (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).1 (h ▸ hf _), fun hf => ?_⟩
  rw [h]
  exact fun x => contMDiffAt_subtype_iff.2 (hf x.1 x.2)

theorem contMDiff_top {f : (⊤ : Opens X) → ℂ} (hf : f ∈ complexFunctions p (⊤ : Opens X)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ fun x : X => f ⟨x, trivial⟩ := fun x =>
  (mem_complexFunctions_iff.1 hf x trivial).congr_of_eventuallyEq
    (.of_forall fun y => (extendByZero_apply f (x := y) trivial).symm)

variable (p U) in
/-- The functions of a manifold, all of them even. -/
def manifoldAlgebra : ComplexSuperalgebra.{u} where
  carrier := complexFunctions p U
  parity := .refl
  parity_parity _ := rfl
  even_comm a b _ := mul_comm a b
  odd_comm a b _ := mul_comm a b
  coe_smul _ _ := rfl
  parity_smul _ _ := rfl

/-- Their restrictions. -/
def manifoldRestrict (h : U ≤ V) :
    ComplexSuperalgebra.Hom (manifoldAlgebra p V) (manifoldAlgebra p U) where
  toAlgHom :=
    { toFun := fun f => ⟨fun x => f.1 (Opens.inclusion h x), f.2.comp (contMDiff_inclusion h)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_parity _ := rfl

theorem manifold_glue {ι : Type u} (U : ι → Opens X) (s : ∀ i, manifoldAlgebra p (U i))
    (hs : ∀ i j, manifoldRestrict (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
      manifoldRestrict (inf_le_right : U i ⊓ U j ≤ U j) (s j)) :
    ∃! a : manifoldAlgebra p (iSup U), ∀ i, manifoldRestrict (le_iSup U i) a = s i := by
  choose c hc using fun x : ↥(iSup U) => Opens.mem_iSup.1 x.2
  have hag : ∀ (x : ↥(iSup U)) i (hi : x.1 ∈ U i), (s (c x)).1 ⟨x.1, hc x⟩ = (s i).1 ⟨x.1, hi⟩ :=
    fun x i hi => congrFun (congrArg Subtype.val (hs (c x) i)) ⟨x.1, hc x, hi⟩
  have ha : (fun x => (s (c x)).1 ⟨x.1, hc x⟩) ∈ complexFunctions p (iSup U) :=
    mem_complexFunctions_iff.2 fun x hx =>
      (mem_complexFunctions_iff.1 (s (c ⟨x, hx⟩)).2 x (hc ⟨x, hx⟩)).congr_of_eventuallyEq <| by
        filter_upwards [(U (c ⟨x, hx⟩)).2.mem_nhds (hc ⟨x, hx⟩)] with y hy
        rw [extendByZero_apply _ (le_iSup U _ hy), extendByZero_apply _ hy]
        exact hag ⟨y, le_iSup U _ hy⟩ _ hy
  exact ⟨⟨_, ha⟩, fun i => Subtype.ext (funext fun x => hag ⟨x.1, le_iSup U i x.2⟩ i x.2),
    fun b hb => Subtype.ext (funext fun x =>
      congrFun (congrArg Subtype.val (hb (c x))) ⟨x.1, hc x⟩)⟩

section Chart

variable (p) (x : X)

/-- The domain of a chart. -/
def chartSource : Opens X :=
  ⟨(chartAt (EuclideanSpace ℝ (Fin p)) x).source, (chartAt _ x).open_source⟩

theorem mem_chartSource : x ∈ chartSource p x :=
  mem_chart_source _ x

/-- The image of a chart. -/
def chartTarget : Opens (EuclideanSpace ℝ (Fin p)) :=
  ⟨(chartAt (EuclideanSpace ℝ (Fin p)) x).target, (chartAt _ x).open_target⟩

/-- A chart, as a homeomorphism between open sets. -/
def openChart : chartSource p x ≃ₜ chartTarget p x :=
  (chartAt (EuclideanSpace ℝ (Fin p)) x).toHomeomorphSourceTarget

variable {p x} {V : Opens (EuclideanSpace ℝ (Fin p))}

theorem symm_mem_chartPreimage (hV : V ≤ chartTarget p x) {z : EuclideanSpace ℝ (Fin p)}
    (hz : z ∈ V) : (chartAt (EuclideanSpace ℝ (Fin p)) x).symm z ∈
      chartPreimage (openChart p x) V :=
  ⟨(openChart p x).symm ⟨z, hV hz⟩, by simpa using hz, rfl⟩

theorem mem_of_mem_chartPreimage {y : X} (hy : y ∈ chartPreimage (openChart p x) V) :
    y ∈ chartSource p x ∧ chartAt (EuclideanSpace ℝ (Fin p)) x y ∈ V := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z.2, hz⟩

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X]

/-- The functions over a chart as functions of the coordinates. -/
def toCoords (hV : V ≤ chartTarget p x) :
    complexFunctions p (chartPreimage (openChart p x) V) ≃ₐ[ℂ] smoothFunctions V where
  toFun f := ⟨fun z => f.1 ⟨_, symm_mem_chartPreimage hV z.2⟩, fun z => by
    have h := (mem_complexFunctions_iff.1 f.2 _ (symm_mem_chartPreimage hV z.2)).comp z.1
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (x := x)).contMDiffAt
        ((chartTarget p x).2.mem_nhds (hV z.2)))
    exact ((contMDiffAt_subtype_iff (U := V)).2 h).congr_of_eventuallyEq
      (.of_forall fun y => (extendByZero_apply f.1 (symm_mem_chartPreimage hV y.2)).symm)⟩
  invFun f := ⟨fun y => f.1 ⟨_, (mem_of_mem_chartPreimage y.2).2⟩, fun y => by
    have hy := mem_of_mem_chartPreimage y.2
    have h := (contDiffAt_extendZero f ⟨_, hy.2⟩).contMDiffAt.comp y.1
      ((contMDiffOn_chart (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin p))) (x := x)).contMDiffAt
        ((chartSource p x).2.mem_nhds hy.1))
    refine ((contMDiffAt_subtype_iff (U := chartPreimage (openChart p x) V)).2
      h).congr_of_eventuallyEq (.of_forall fun z => ?_)
    exact (extendZero_apply f.1 ⟨_, (mem_of_mem_chartPreimage z.2).2⟩).symm⟩
  left_inv f := Subtype.ext (funext fun y => congrArg f.1 (Subtype.ext
    ((chartAt (EuclideanSpace ℝ (Fin p)) x).left_inv (mem_of_mem_chartPreimage y.2).1)))
  right_inv f := Subtype.ext (funext fun z => congrArg f.1 (Subtype.ext
    ((chartAt (EuclideanSpace ℝ (Fin p)) x).right_inv (hV z.2))))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Chart

/-- The smooth functions as functions of a superdomain without odd coordinates. -/
def ofSmoothEquiv (V : Opens (EuclideanSpace ℝ (Fin p))) :
    smoothFunctions V ≃ₐ[ℂ] grassmannFunctions p 0 V :=
  .ofBijective (ofSmooth 0) <| by
    refine ⟨fun f g h => Subtype.ext (funext fun z => ?_),
      fun f => ⟨applyForm ExteriorAlgebra.algebraMapInv.toLinearMap f, ?_⟩⟩
    · exact (ExteriorAlgebra.algebraMap_leftInverse (Fin 0 → ℂ)).injective
        (congrFun (congrArg Subtype.val h) z)
    · exact Subtype.ext (funext fun z => DFunLike.congr_fun
        (f := (Algebra.ofId ℂ _).comp ExteriorAlgebra.algebraMapInv) (g := AlgHom.id ℂ _)
        (ExteriorAlgebra.hom_ext (Subsingleton.elim _ _)) (f.1 z))

namespace CSManifold

variable [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞ X]

variable (p) in
/-- A chart as a trivialisation. -/
def chartTrivialization (x : X) :
    SuperTrivialization (manifoldAlgebra (X := X) p) manifoldRestrict p 0 where
  domain := chartSource (X := X) p x
  image := chartTarget p x
  chart := openChart p x
  triv V hV := (toCoords (X := X) (x := x) hV).trans (ofSmoothEquiv V)
  triv_parity _ _ _ _ := (AlgHom.commutes CliffordAlgebra.involute _).symm
  triv_restrict _ _ _ _ _ _ := rfl

variable [T2Space X] [SecondCountableTopology X]

variable (p X) in
/-- A manifold as a supermanifold of odd dimension zero. -/
def ofManifold : CSManifold.{u} where
  space := X
  functions := manifoldAlgebra p
  restrict := manifoldRestrict
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue := manifold_glue
  t2Space := inferInstanceAs (T2Space X)
  secondCountable := inferInstanceAs (SecondCountableTopology X)
  evenDim := p
  oddDim := 0
  locallyTrivial x := ⟨chartTrivialization p x, mem_chartSource (X := X) p x⟩

/-- The value of a function on a manifold is its value as a function on the supermanifold. -/
theorem hasValue_ofManifold_iff {x : X} (hx : x ∈ U) {a : complexFunctions p U} {c : ℂ} :
    (ofManifold p X).HasValue (U := U) a x c ↔ a.1 ⟨x, hx⟩ = c := by
  refine (hasValue_iff (M := ofManifold p X) (chartTrivialization (X := X) p x)
    (mem_chartSource p x) hx).trans (Eq.congr_left ?_)
  refine (ExteriorAlgebra.algebraMap_leftInverse (Fin 0 → ℂ) _).trans (congrArg a.1
    (Subtype.ext ((chartAt (EuclideanSpace ℝ (Fin p)) x).left_inv (mem_chart_source _ x))))

variable (p X) in
/-- The smooth real functions on a manifold as functions on the supermanifold. -/
def ofRealHom : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin p)), X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ]
    (ofManifold p X).functions ⊤ where
  toFun a := (⟨fun x => (a x.1 : ℝ),
    Complex.ofRealCLM.contMDiff.comp (a.contMDiff.comp contMDiff_subtype_val)⟩ :
      complexFunctions p (⊤ : Opens X))
  map_one' := Subtype.ext (funext fun _ => Complex.ofReal_one)
  map_mul' _ _ := Subtype.ext (funext fun _ => Complex.ofReal_mul _ _)
  map_zero' := Subtype.ext (funext fun _ => Complex.ofReal_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => Complex.ofReal_add _ _)
  commutes' _ := rfl

variable {S : CSManifold.{u}}

/-- The smooth map to a manifold of a morphism to it as a supermanifold. -/
def Hom.toSmoothMap (h : Hom S (ofManifold p X)) :
    SmoothMap S 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) X where
  pullback := (h.onGlobal.toAlgHom.restrictScalars ℝ).comp (ofRealHom p X)
  parity_pullback a := (h.onGlobal.map_parity (ofRealHom p X a)).symm

/-- The smooth maps to a manifold are the morphisms to it as a supermanifold. -/
theorem Hom.bijective_toSmoothMap :
    Function.Bijective (toSmoothMap : Hom S (ofManifold p X) → _) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin p)) X
  have hs : ∀ f ∈ complexFunctions p (⊤ : Opens X),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ fun x : X => f ⟨x, trivial⟩ :=
    fun _ hf => contMDiff_top hf
  refine ⟨fun h h' e => ext_onGlobal fun a => ?_, fun f => ?_⟩
  · let R := fun L : ℂ →L[ℝ] ℝ => ofRealHom p X (realPart hs L a)
    have ha : a = R Complex.reCLM + Complex.I • R Complex.imCLM :=
      Subtype.ext (funext fun x => ((congrArg _ (mul_comm _ _)).trans (Complex.re_add_im _)).symm)
    have key : ∀ h : Hom S (ofManifold p X), h.onGlobal a =
        complexify hs (toSmoothMap h).pullback a := fun h => by
      conv_lhs => rw [ha, map_add, map_smul]
      rfl
    rw [key, key, e]
  · let F := complexify hs f.pullback
    choose φ hφ _ using f.existsUnique_point
    have hF : ∀ a : complexFunctions p (⊤ : Opens X), (S.functions ⊤).parity (F a) = F a :=
      fun a => by
        change (S.functions ⊤).parity (f.pullback _ + Complex.I • f.pullback _) = _
        rw [map_add, (S.functions ⊤).parity_smul, f.parity_pullback, f.parity_pullback]
        rfl
    have hv : ∀ (a : complexFunctions p (⊤ : Opens X)) x, S.HasValue (F a) x (a.1 ⟨φ x, trivial⟩) :=
      fun a x => by
        obtain ⟨t, ht⟩ := S.locallyTrivial x
        have h := fun g => (hasValue_iff (U := ⊤) t ht trivial).1 (hφ x g)
        refine (hasValue_iff (U := ⊤) t ht trivial).2 ?_
        change ExteriorAlgebra.algebraMapInv
          (t.eval _ _ (f.pullback _ + Complex.I • f.pullback _)) = _
        rw [map_add, map_add, map_smul, map_smul, h, h, smul_eq_mul, mul_comm]
        exact Complex.re_add_im _
    obtain ⟨h, -, hh⟩ := exists_onGlobal_eq (M := S) (N := ofManifold p X)
      ⟨F, fun a => (hF a).symm⟩ φ fun a x c hc =>
        (hasValue_ofManifold_iff (U := ⊤) trivial).1 hc ▸ hv a x
    exact ⟨h, SmoothMap.ext (AlgHom.ext fun a => (hh (ofRealHom p X a)).trans
      (complexify_apply _ _ fun _ => rfl))⟩

end CSManifold

end FurtherTheory

end
