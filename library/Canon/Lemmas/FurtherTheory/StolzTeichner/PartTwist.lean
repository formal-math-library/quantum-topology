import Canon.Lemmas.FurtherTheory.StolzTeichner.BordismOver
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClopenPart
import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantTwist
import Canon.Lemmas.FurtherTheory.StolzTeichner.CutFunctions

/-!
# The twist of a closed and open part of a manifold

For a closed and open part `P` of a manifold `X` there is the twist over `X` that is constant on the
bordisms in `P` and zero on those with a point outside.

## Main definitions

* `FurtherTheory.partTwist I P`: the twist.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open ModuleSheaf Bordism Bordism.Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]
  {S' S : CSManifold.{u}} {f : CSManifold.Hom S' S} {A₀' A₁' : Collar.Over I X S'}
  {A₀ A₁ A₂ C₀ C₁ D₀ D₁ : Collar.Over I X S} {B' : Bordism.Over A₀' A₁'} {B₁ : Bordism.Over A₀ A₁}
  {B₂ : Bordism.Over A₁ A₂} {B : Bordism.Over A₀ A₂} {C : Bordism.Over C₀ C₁}
  {D : Bordism.Over D₀ D₁} (P : Clopens X)

/-- The parameters over which the core of a bordism lies in `P`. -/
def Bordism.Over.within (B : Bordism.Over A₀ A₁) : Clopens S.space where
  carrier := ((fun x : B.toBordism.core => B.toBordism.surface.proj x) ''
    {x | x.1 ∈ (B.toTarget.preimage P)ᶜ})ᶜ
  isClopen' := by
    have h := (B.toTarget.preimage P)ᶜ.isClopen.preimage
      (continuous_subtype_val (p := (· ∈ B.toBordism.core)))
    exact ⟨(B.toBordism.isOpenMap_core _ h.2).isClosed_compl,
      (B.toBordism.isProperMap_core.isClosedMap _ h.1).isOpen_compl⟩

variable {P}

theorem Bordism.Over.mem_within {B : Bordism.Over A₀ A₁} {s : S.space} : s ∈ B.within P ↔
    ∀ x : B.toBordism.core, B.toBordism.surface.proj x = s → x.1 ∈ B.toTarget.preimage P :=
  ⟨fun h x e => not_not.1 fun hx => h ⟨x, hx, e⟩, fun h ⟨x, hx, e⟩ => hx (h x e)⟩

theorem Bordism.Over.Map.mem_within {B : Bordism.Over A₀ A₁} (φ : Map f B' B) (s : S'.space) :
    s ∈ B'.within P ↔ f s ∈ B.within P := by
  rw [Over.mem_within, Over.mem_within]
  refine ⟨fun h y e => ?_, fun h x e => (φ.isOver.mem_preimage x).1
    (h _ ((φ.toMap.proj_toFun x).trans (congrArg f e)))⟩
  obtain ⟨x, hx, rfl⟩ := (φ.isFibrewise.2.2 s).surjOn e
  exact (φ.isOver.mem_preimage x).2 (h x hx)

theorem Bordism.Over.within_glue (g : Gluing B₁ B₂ B) :
    B.within P = B₂.within P ⊓ B₁.within P := by
  ext s
  change s ∈ B.within P ↔ s ∈ B₂.within P ∧ s ∈ B₁.within P
  have h₁ := g.isGluing.1.1.proj_toFun
  have h₂ := g.isGluing.1.2.proj_toFun
  rw [mem_within, mem_within, mem_within]
  refine ⟨fun h => ⟨fun x e => (g.isOver_second.mem_preimage x).1 (h _ ((h₂ x).trans e)),
    fun x e => (g.isOver_first.mem_preimage x).1 (h _ ((h₁ x).trans e))⟩,
      fun h => g.isGluing.2.2.2.forall.2 ?_⟩
  rintro (x | x) e
  exacts [(g.isOver_first.mem_preimage x.1).2 (h.2 x ((h₁ x).symm.trans e)),
    (g.isOver_second.mem_preimage x).2 (h.1 x ((h₂ x).symm.trans e))]

theorem Bordism.Over.within_union {B : Bordism.Over A₀ A₁} (w : Union B C D) :
    D.within P = B.within P ⊓ C.within P := by
  ext s
  change s ∈ D.within P ↔ s ∈ B.within P ∧ s ∈ C.within P
  have h₁ := w.left.proj_toFun
  have h₂ := w.right.proj_toFun
  rw [mem_within, mem_within, mem_within]
  refine ⟨fun h => ⟨fun x e => (w.isOver_left.mem_preimage x).1 (h _ ((h₁ x).trans e)),
    fun x e => (w.isOver_right.mem_preimage x).1 (h _ ((h₂ x).trans e))⟩,
      fun h => w.isUnion.2.2.2.forall.2 ?_⟩
  rintro (x | x) e
  exacts [(w.isOver_left.mem_preimage x).2 (h.1 x ((h₁ x).symm.trans e)),
    (w.isOver_right.mem_preimage x).2 (h.2 x ((h₂ x).symm.trans e))]

theorem Bordism.Over.within_refl_eq_top {A : Collar.Over I X S} (h : IsEmpty A.1.core.space) :
    (refl A).within P = ⊤ :=
  top_unique fun _ _ => mem_within.2 fun x => (h.false ((core_refl A.1).subset x.2).choose).elim

theorem Bordism.Over.within_const {Y : Collar S} {x : X} (hx : x ∈ P) :
    (refl (⟨Y, .const _ I x⟩ : Collar.Over I X S)).within P = ⊤ :=
  top_unique fun _ _ => mem_within.2 fun _ _ => CSManifold.SmoothMap.mem_preimage_const.2 hx

/-- No core lies in the empty part. -/
theorem Bordism.Over.within_bot {B : Bordism.Over A₀ A₁}
    (h : ∀ s, ∃ x : B.toBordism.core, B.toBordism.surface.proj x = s) : B.within ⊥ = ⊥ :=
  eq_bot_iff.2 fun s hs =>
    let ⟨x, hx⟩ := h s
    CSManifold.SmoothMap.notMem_preimage_bot (mem_within.1 hs x hx)

theorem glue_val (g : Gluing B₁ B₂ B) {U : Opens S.space}
    (x : (cutFunctions (B₂.within P)).sections U) (y : (cutFunctions (B₁.within P)).sections U) :
    ((cutProduct (B₂.within P) (B₁.within P) (B.within P)).app U x y).1 =
      (mulBilinear S).app U x.1 y.1 :=
  cutProduct_val (within_glue g).ge x y

theorem union_val {B : Bordism.Over A₀ A₁} (w : Union B C D) {U : Opens S.space}
    (x : (cutFunctions (B.within P)).sections U) (y : (cutFunctions (C.within P)).sections U) :
    ((cutProduct (B.within P) (C.within P) (D.within P)).app U x y).1 =
      (mulBilinear S).app U x.1 y.1 :=
  cutProduct_val (within_union w).ge x y

theorem isFreeOn_cutOne {K : Clopens S.space} (hK : K = ⊤) :
    (cutFunctions K).IsFreeOn (cutOne K) := fun U => by
  let := S.functionsTopology U
  have e : ∀ a : S.functions U, a * S.restrict le_top (indicator K ⊤) = a := fun a => by
    rw [restrict_indicator, indicator_of_le (hK ▸ le_top), mul_one]
  let φ : S.functions U ≃ (cutFunctions K).sections U :=
    ⟨fun a => a • (cutFunctions K).restrict le_top (cutOne K), Subtype.val, fun a => e a,
      fun x => Subtype.ext (e x.1)⟩
  exact (Homeomorph.mk φ (((cutFunctions K).continuous_smul U).comp
    (continuous_id.prodMk continuous_const)) continuous_subtype_val).isHomeomorph

variable (I P) in
/-- The twist of a closed and open part of a manifold. -/
def partTwist : Twist.{0} I X where
  obj B := cutFunctions (B.within P)
  map {_ _ f} _ _ _ _ _ _ φ := (pullbackMap f).cut φ.mem_within
  isPullback_map {_ _ f} _ _ _ _ _ _ φ := (isPullback_pullbackMap f).cut φ.mem_within
  map_id _ _ _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl
  map_flip _ _ _ _ := rfl
  glue {S} _ _ _ B₁ B₂ B _ := cutProduct (B₂.within P) (B₁.within P) (B.within P)
  isTensorOver_glue {S} _ _ _ B₁ B₂ B g r l _ _ := by
    refine ⟨fun U x a y => Subtype.ext ?_, fun W b _ => ?_⟩
    · rw [glue_val g, glue_val r, glue_val g, glue_val l]
      exact mul_assoc (G := S.functions U) _ _ _
    · rw [within_glue g]
      exact (isTensor_mulBilinear S).cut _ _ W b
  glue_assoc {S} _ _ _ _ _ _ _ _ _ _ g₁₂ g g₂₃ g' _ _ _ U x y z := Subtype.ext <| by
    rw [glue_val g, glue_val g₁₂, glue_val g', glue_val g₂₃]
    exact (mul_assoc (G := S.functions U) _ _ _).symm
  map_glue {_ S f} _ _ _ _ _ _ _ _ _ _ _ _ g' g _ _ _ _ _ U x y := Subtype.ext <| by
    refine (congrArg ((pullbackMap f).app U) (glue_val g x y)).trans
      (Eq.trans ?_ (glue_val g' _ _).symm)
    exact map_mul (f.pullback U).toAlgHom _ _
  one A := cutOne _
  map_one {_ _ f} _ _ φ := Subtype.ext (pullback_indicator f φ.mem_within ⊤)
  one_glue {S} _ _ B g _ U x := Subtype.ext <| by
    refine (glue_val g _ _).trans (Eq.trans ?_ (indicator_mul_val
      ((within_glue g).trans_le inf_le_left) x))
    exact congrArg ((mulBilinear S).app U · x.1) (restrict_indicator _ le_top)
  glue_one {S} _ _ B g _ U x := Subtype.ext <| by
    refine (glue_val g _ _).trans (Eq.trans ?_ (mul_indicator_val
      ((within_glue g).trans_le inf_le_right) x))
    exact congrArg ((mulBilinear S).app U x.1 ·) (restrict_indicator _ le_top)
  union {S} _ _ _ _ _ _ B C D _ := cutProduct (B.within P) (C.within P) (D.within P)
  isTensor_union {S} _ _ _ _ _ _ _ _ _ w := by
    rw [within_union w]
    exact (isTensor_mulBilinear S).cut _ _
  union_comm {S} _ _ _ _ _ _ _ _ _ w w' _ _ U x y p q hx hy := Subtype.ext <| by
    refine (union_val w x y).trans (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (p * q) • ·)
      (union_val w' y x).symm))
    exact mul_comm_of_parity (S.functions U).toSuperCommAlgebra (congrArg Subtype.val hx)
      (congrArg Subtype.val hy)
  union_assoc {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w₁₂ w w₂₃ w' _ _ _ U x y z :=
    Subtype.ext <| by
      rw [union_val w, union_val w₁₂, union_val w', union_val w₂₃]
      exact mul_assoc (G := S.functions U) _ _ _
  map_union {_ S f} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w' w _ _ _ _ _ U x y :=
    Subtype.ext <| by
      refine (congrArg ((pullbackMap f).app U) (union_val w x y)).trans
        (Eq.trans ?_ (union_val w' _ _).symm)
      exact map_mul (f.pullback U).toAlgHom _ _
  glue_union {S} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g g' k w₁ w₂ w _ _ _ _ U _ _ _ _ p q hp
      hq := Subtype.ext <| by
    refine (glue_val k _ _).trans (Eq.trans ?_ (congrArg ((-1 : ℤ) ^ (p * q) • ·)
      (union_val w _ _).symm))
    rw [union_val w₂, union_val w₁, glue_val g, glue_val g']
    exact mul_mul_mul_comm_of_parity (S.functions U).toSuperCommAlgebra
      (congrArg Subtype.val hp) (congrArg Subtype.val hq)
  isFreeOn_one A h := isFreeOn_cutOne (within_refl_eq_top h)
  one_union {S} A _ _ _ _ _ _ w _ h _ U x := Subtype.ext <| by
    refine (union_val w _ _).trans (Eq.trans ?_ (indicator_mul_val
      (le_top.trans (within_refl_eq_top h (P := P)).ge) x))
    exact congrArg ((mulBilinear S).app U · x.1) (restrict_indicator _ le_top)

end FurtherTheory
