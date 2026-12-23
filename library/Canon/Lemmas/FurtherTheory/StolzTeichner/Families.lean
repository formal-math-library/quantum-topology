import Canon.Lemmas.FurtherTheory.StolzTeichner.UnitFamily

/-!
# Families of topological vector spaces

## Main definitions

* `FurtherTheory.ModuleSheaf.reversed V`: the family with the opposite grading.
* `FurtherTheory.ModuleSheaf.directImage f V`: the direct image of a family along a morphism.
* `FurtherTheory.ModuleSheaf.smulBilinear V`: multiplication of sections by functions.

## Main results

* `FurtherTheory.ModuleSheaf.BaseChange.IsPullback.exists_inverse`,
  `FurtherTheory.ModuleSheaf.Bilinear.IsTensor.exists_inverse`: pullbacks and tensor products are
  unique.
* `FurtherTheory.ModuleSheaf.isTensor_smulBilinear`: the functions are a unit.
-/

open TopologicalSpace Set

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace FurtherTheory

theorem CSManifold.continuousSMul_functions {S : CSManifold.{u}} (U : Opens S.space) :
    @ContinuousSMul ℂ (S.functions U) _ _ (S.functionsTopology U) := by
  rw [functionsTopology_eq]
  exact continuousSMul_iInf fun i => continuousSMul_induced (jet U i)

namespace ModuleSheaf

open CSManifold

variable {S T : CSManifold.{u}}

/-- Multiplication of sections by complex numbers is continuous. -/
instance (V : ModuleSheaf S) (U : Opens S.space) : ContinuousSMul ℂ (V.sections U) where
  continuous_smul := by
    let := S.functionsTopology U
    have := continuousSMul_functions U
    refine ((V.continuous_smul U).comp
      ((continuous_fst.smul (continuous_const (y := (1 : S.functions U)))).prodMk
        continuous_snd)).congr fun p => ?_
    exact (smul_assoc p.1 (1 : S.functions U) p.2).trans (congrArg _ (one_smul _ p.2))

/-- Sections that agree on a cover are equal. -/
theorem ext_restrict (V : ModuleSheaf S) {ι : Type u} {U : ι → Opens S.space}
    {y y' : V.sections (iSup U)}
    (h : ∀ i, V.restrict (le_iSup U i) y = V.restrict (le_iSup U i) y') : y = y' := by
  obtain ⟨c, -, hc⟩ := V.glue U (fun i => V.restrict (le_iSup U i) y) fun i j => by
    rw [V.restrict_restrict, V.restrict_restrict]
  exact (hc y fun _ => rfl).trans (hc y' fun i => (h i).symm).symm

/-- Restrictions are continuous. -/
theorem continuous_restrict (V : ModuleSheaf S) {U U' : Opens S.space} (h : U ≤ U') :
    Continuous (V.restrict h) := by
  let W : ULift.{u} Bool → Opens S.space := fun i => cond i.down U U'
  have hW : iSup W = U' := le_antisymm
    (iSup_le fun i => by rcases i with ⟨_ | _⟩; exacts [le_rfl, h]) (le_iSup W ⟨false⟩)
  suffices ∀ O (hO : iSup W = O) (h : U ≤ O), Continuous (V.restrict h) from this U' hW h
  rintro _ rfl h
  exact (continuous_apply (⟨true⟩ : ULift.{u} Bool)).comp (V.isInducing_restrict W).continuous

/-- The identity as a map of families over the identity. -/
def BaseChange.id (V : ModuleSheaf S) : BaseChange (.id S) V V where
  app U := AddMonoidHom.id (V.sections U)
  continuous _ := continuous_id
  natural _ _ := rfl
  app_smul _ _ _ := rfl
  app_parity _ _ := rfl

/-- A map of families over a morphism composed with a map into its source. -/
def BaseChange.precomp {f : CSManifold.Hom T S} {V V' : ModuleSheaf S}
    {W : ModuleSheaf T}
    (φ : BaseChange f V W) (L : Hom (.id S) V' V) : BaseChange f V' W where
  app U := (φ.app U).comp (L.app U)
  continuous U := (φ.continuous U).comp (L.continuous U)
  natural h x := (congrArg (φ.app _) (L.natural h x)).trans (φ.natural h _)
  app_smul U a x := (congrArg (φ.app U) (L.app_smul U a x)).trans (φ.app_smul U a _)
  app_parity U x := (congrArg (φ.app U) (L.app_parity U x)).trans (φ.app_parity U _)

/-- A map of families over a morphism composed with a map out of its target. -/
def BaseChange.postcomp {f : CSManifold.Hom T S} {V : ModuleSheaf S} {W W' : ModuleSheaf T}
    (φ : BaseChange f V W) (L : Hom (.id T) W W') : BaseChange f V W' where
  app U := (L.app _).comp (φ.app U)
  continuous U := (L.continuous _).comp (φ.continuous U)
  natural h x := (congrArg (L.app _) (φ.natural h x)).trans (L.natural _ _)
  app_smul U a x := (congrArg (L.app _) (φ.app_smul U a x)).trans (L.app_smul _ _ _)
  app_parity U x := (congrArg (L.app _) (φ.app_parity U x)).trans (L.app_parity _ _)

/-- Two pullbacks of a family are isomorphic. -/
theorem BaseChange.IsPullback.exists_inverse {f : CSManifold.Hom T S} {V : ModuleSheaf S}
    {W W' : ModuleSheaf T} {φ : BaseChange f V W} {φ' : BaseChange f V W'} (h : φ.IsPullback)
    (h' : φ'.IsPullback) : ∃ (L : Hom (.id T) W W') (L' : Hom (.id T) W' W),
      (∀ U x, L.app _ (φ.app U x) = φ'.app U x) ∧ L'.comp L = Hom.id W ∧ L.comp L' = Hom.id W' := by
  obtain ⟨L, hL, -⟩ := h W' φ'
  obtain ⟨L', hL', -⟩ := h' W φ
  exact ⟨L, L', hL, (h W φ).unique
      (fun U x => (congrArg (L'.app _) (hL U x)).trans (hL' U x)) fun _ _ => rfl,
    (h' W' φ').unique (fun U x => (congrArg (L.app _) (hL' U x)).trans (hL U x)) fun _ _ => rfl⟩

/-- Two tensor products of families are isomorphic. -/
theorem Bilinear.IsTensor.exists_inverse {V V' W W' : ModuleSheaf S} {m : Bilinear V V' W}
    {m' : Bilinear V V' W'} (h : m.IsTensor) (h' : m'.IsTensor) :
    ∃ (L : Hom (.id S) W W') (L' : Hom (.id S) W' W),
      (∀ U x y, L.app U (m.app U x y) = m'.app U x y) ∧
      L'.comp L = Hom.id W ∧ L.comp L' = Hom.id W' := by
  obtain ⟨L, hL, -⟩ := h W' m'
  obtain ⟨L', hL', -⟩ := h' W m
  exact ⟨L, L', hL, (h W m).unique
      (fun U x y => (congrArg (L'.app _) (hL U x y)).trans (hL' U x y)) fun _ _ _ => rfl,
    (h' W' m').unique (fun U x y => (congrArg (L.app _) (hL' U x y)).trans (hL U x y))
      fun _ _ _ => rfl⟩

/-- The family with the opposite grading. -/
def reversed (V : ModuleSheaf S) : ModuleSheaf S :=
  { V with
    parity := fun U => -V.parity U
    parity_parity := fun U x => by
      change -V.parity U (-V.parity U x) = x
      rw [map_neg, neg_neg, V.parity_parity]
    parity_smul := fun U a x => by
      change -V.parity U (a • x) = _ • -V.parity U x
      rw [V.parity_smul, smul_neg]
    continuous_parity := fun U => (V.continuous_parity U).neg
    restrict_parity := fun {U U'} h x => by
      change V.restrict h (-V.parity U' x) = -V.parity U (V.restrict h x)
      rw [map_neg, V.restrict_parity] }

/-- The direct image of a family along a morphism: its sections on an open set are the sections of
the family on the preimage. -/
def directImage (f : CSManifold.Hom T S) (V : ModuleSheaf T) : ModuleSheaf S where
  sections U := V.sections (Opens.comap f.toContinuousMap U)
  module U := Module.compHom _ (f.pullback U).toAlgHom.toRingHom
  complexModule U := V.complexModule _
  isScalarTower U := by
    let : Module (S.functions U) (V.sections (Opens.comap f.toContinuousMap U)) :=
      Module.compHom _ (f.pullback U).toAlgHom.toRingHom
    exact ⟨fun c a x => (congrArg (· • x) (map_smul (f.pullback U).toAlgHom c a)).trans
      (smul_assoc c (f.pullback U a) x)⟩
  continuous_smul U := by
    let := S.functionsTopology U
    let := T.functionsTopology (Opens.comap f.toContinuousMap U)
    exact (V.continuous_smul _).comp
      (((continuous_pullback f U).comp continuous_fst).prodMk continuous_snd)
  parity U := V.parity _
  parity_parity U := V.parity_parity _
  parity_smul U a x := (V.parity_smul _ _ x).trans
    (congrArg (· • V.parity _ x) ((f.pullback U).map_parity a).symm)
  continuous_parity U := V.continuous_parity _
  restrict h := V.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap) h)
  restrict_refl U := V.restrict_refl _
  restrict_restrict _ _ := V.restrict_restrict _ _
  restrict_smul h a x := (V.restrict_smul _ _ x).trans
    (congrArg (· • V.restrict _ x) (f.pullback_restrict h a).symm)
  restrict_parity _ := V.restrict_parity _
  glue {ι} U x hx := by
    suffices ∀ O (hO : iSup (fun i => Opens.comap f.toContinuousMap (U i)) = O)
        (h : ∀ i, Opens.comap f.toContinuousMap (U i) ≤ O),
        ∃! y : V.sections O, ∀ i, V.restrict (h i) y = x i from this _ (map_iSup _ U).symm _
    rintro _ rfl h
    exact V.glue _ x hx
  isInducing_restrict {ι} U := by
    suffices ∀ O (hO : iSup (fun i => Opens.comap f.toContinuousMap (U i)) = O)
        (h : ∀ i, Opens.comap f.toContinuousMap (U i) ≤ O),
        Topology.IsInducing fun (y : V.sections O) i => V.restrict (h i) y from
      this _ (map_iSup _ U).symm _
    rintro _ rfl h
    exact V.isInducing_restrict _

/-- Multiplication of sections by functions. -/
def smulBilinear (V : ModuleSheaf S) : Bilinear (functionsSheaf S) V V where
  app U := (Algebra.lsmul ℂ (A := S.functions U) ℂ (V.sections U)).toLinearMap
  continuous := V.continuous_smul
  natural h a x := (V.restrict_smul h a x).symm
  app_smul_left U a b x := mul_smul a (show S.functions U from b) x
  app_smul_right_even U a b x h := by
    suffices ∀ b : S.functions U, b • a • x = a • b • x from this b
    intro b
    rw [smul_smul, smul_smul, (S.functions U).even_comm a _ h]
  app_smul_right_odd U a b x h := by
    suffices ∀ b : S.functions U, b • a • x = a • (S.functions U).parity b • x from this b
    intro b
    rw [smul_smul, smul_smul, (S.functions U).odd_comm a _ h, (S.functions U).parity_parity]
  app_parity U a x := V.parity_smul U a x

/-- The functions are a unit for the tensor product. -/
theorem isTensor_smulBilinear (V : ModuleSheaf S) : (smulBilinear V).IsTensor := by
  intro W b
  have hlin : ∀ U (a : S.functions U) x,
      b.app U (1 : S.functions U) (a • x) = a • b.app U (1 : S.functions U) x := fun U a x => by
    obtain ⟨c, d, hc, hd, rfl⟩ := exists_even_add_odd _ a
    have hd' := (b.app_smul_right_odd U d _ x hd).trans
      (congrArg (fun e => d • b.app U e x) (map_one (S.functions U).parity))
    rw [add_smul, add_smul, map_add]
    exact congrArg₂ (· + ·) (b.app_smul_right_even U c _ x hc) hd'
  refine ⟨{
    app := fun U => (b.app U (1 : S.functions U)).toAddMonoidHom
    app_smul := hlin
    continuous := fun U => (b.continuous U).comp (continuous_const.prodMk continuous_id)
    natural := fun h x => (congrArg (fun e => b.app _ e _)
      (map_one (S.restrict h).toAlgHom).symm).trans (b.natural h _ x)
    app_parity := fun U x => ((b.app_parity U _ x).trans (congrArg (fun e => b.app U e _)
      (map_one (S.functions U).parity))).symm }, fun U a x => ?_, fun L hL => ?_⟩
  · exact ((hlin U a x).trans (b.app_smul_left U a _ x).symm).trans
      (congrArg (fun e => b.app U e x) (mul_one (show S.functions U from a)))
  · exact Hom.ext_app fun U x =>
      (congrArg (L.app U) (one_smul (S.functions U) x)).symm.trans (hL U (1 : S.functions U) x)

section

variable (V : ModuleSheaf S) (U : Opens S.space)

/-- The even part of a section. -/
def evenPart : V.sections U →ₗ[ℂ] V.sections U := (2⁻¹ : ℂ) • (LinearMap.id + V.parity U)

/-- The odd part of a section. -/
def oddPart : V.sections U →ₗ[ℂ] V.sections U := (2⁻¹ : ℂ) • (LinearMap.id - V.parity U)

theorem continuous_evenPart : Continuous (V.evenPart U) :=
  (continuous_id.add (V.continuous_parity U)).const_smul _

theorem continuous_oddPart : Continuous (V.oddPart U) :=
  (continuous_id.sub (V.continuous_parity U)).const_smul _

variable {V U}

theorem evenPart_add_oddPart (x : V.sections U) : V.evenPart U x + V.oddPart U x = x := by
  change (2⁻¹ : ℂ) • (x + V.parity U x) + (2⁻¹ : ℂ) • (x - V.parity U x) = x
  module

theorem evenPart_of_even {x : V.sections U} (h : V.parity U x = x) : V.evenPart U x = x := by
  change (2⁻¹ : ℂ) • (x + V.parity U x) = x
  rw [h]
  module

theorem oddPart_of_even {x : V.sections U} (h : V.parity U x = x) : V.oddPart U x = 0 := by
  change (2⁻¹ : ℂ) • (x - V.parity U x) = 0
  rw [h, sub_self, smul_zero]

theorem evenPart_of_odd {x : V.sections U} (h : V.parity U x = -x) : V.evenPart U x = 0 := by
  change (2⁻¹ : ℂ) • (x + V.parity U x) = 0
  rw [h, add_neg_cancel, smul_zero]

theorem oddPart_of_odd {x : V.sections U} (h : V.parity U x = -x) : V.oddPart U x = x := by
  change (2⁻¹ : ℂ) • (x - V.parity U x) = x
  rw [h]
  module

theorem parity_evenPart (x : V.sections U) : V.parity U (V.evenPart U x) = V.evenPart U x := by
  change V.parity U ((2⁻¹ : ℂ) • (x + V.parity U x)) = (2⁻¹ : ℂ) • (x + V.parity U x)
  rw [map_smul, map_add, V.parity_parity, add_comm]

theorem parity_oddPart (x : V.sections U) : V.parity U (V.oddPart U x) = -V.oddPart U x := by
  change V.parity U ((2⁻¹ : ℂ) • (x - V.parity U x)) = -((2⁻¹ : ℂ) • (x - V.parity U x))
  rw [map_smul, map_sub, V.parity_parity, ← smul_neg, neg_sub]

/-- Properties of sections can be checked on the even and the odd ones. -/
theorem induction_parity {p : V.sections U → Prop} (h₀ : ∀ x, V.parity U x = x → p x)
    (h₁ : ∀ x, V.parity U x = -x → p x) (h : ∀ x y, p x → p y → p (x + y)) (x : V.sections U) :
    p x :=
  evenPart_add_oddPart x ▸ h _ _ (h₀ _ (parity_evenPart x)) (h₁ _ (parity_oddPart x))

end

variable {V V' V₁ V₁' W W' : ModuleSheaf S}

namespace Bilinear

/-- A bilinear map composed with maps into its arguments. -/
def precomp (b : Bilinear V V' W) (L : Hom (.id S) V₁ V) (L' : Hom (.id S) V₁' V') :
    Bilinear V₁ V₁' W where
  app U :=
    (b.app U).compl₁₂ ((L.linearMap U).restrictScalars ℂ) ((L'.linearMap U).restrictScalars ℂ)
  continuous U := (b.continuous U).comp ((L.continuous U).prodMap (L'.continuous U))
  natural h x y := (congrArg₂ (b.app _ · ·) (L.natural h x) (L'.natural h y)).trans
    (b.natural h _ _)
  app_smul_left U a x _ := (congrArg (b.app U · _) (L.app_smul U a x)).trans
    (b.app_smul_left U a _ _)
  app_smul_right_even U a _ y h := (congrArg (b.app U _) (L'.app_smul U a y)).trans
    (b.app_smul_right_even U a _ _ h)
  app_smul_right_odd U a x y h := (congrArg (b.app U _) (L'.app_smul U a y)).trans
    ((b.app_smul_right_odd U a _ _ h).trans
      (congrArg (fun x => a • b.app U x _) (L.app_parity U x).symm))
  app_parity U x y := (b.app_parity U _ _).trans
    (congrArg₂ (fun x y => b.app U x y) (L.app_parity U x).symm (L'.app_parity U y).symm)

/-- A bilinear map composed with a map out of its target. -/
def postcomp (b : Bilinear V V' W) (L : Hom (.id S) W W') : Bilinear V V' W' where
  app U := (b.app U).compr₂ ((L.linearMap U).restrictScalars ℂ)
  continuous U := (L.continuous U).comp (b.continuous U)
  natural h x y := (congrArg (L.app _) (b.natural h x y)).trans (L.natural h _)
  app_smul_left U a x y := (congrArg (L.app U) (b.app_smul_left U a x y)).trans
    (L.app_smul U a _)
  app_smul_right_even U a x y h := (congrArg (L.app U) (b.app_smul_right_even U a x y h)).trans
    (L.app_smul U a _)
  app_smul_right_odd U a x y h := (congrArg (L.app U) (b.app_smul_right_odd U a x y h)).trans
    (L.app_smul U a _)
  app_parity U x y := (L.app_parity U _).symm.trans (congrArg (L.app U) (b.app_parity U x y))

/-- A bilinear map with exchanged arguments, where two odd arguments change the sign. -/
def swapApp (m : Bilinear V V' W) (U : Opens S.space) :
    V'.sections U →ₗ[ℂ] V.sections U →ₗ[ℂ] W.sections U :=
  (m.app U ∘ₗ V.evenPart U).flip + (m.app U ∘ₗ V.oddPart U).flip ∘ₗ V'.parity U

variable (m : Bilinear V V' W) {U : Opens S.space}

theorem swapApp_of_even {x : V.sections U} (h : V.parity U x = x) (y : V'.sections U) :
    m.swapApp U y x = m.app U x y := by
  change m.app U (V.evenPart U x) y + m.app U (V.oddPart U x) (V'.parity U y) = _
  rw [evenPart_of_even h, oddPart_of_even h, map_zero, LinearMap.zero_apply, add_zero]

theorem swapApp_of_odd {x : V.sections U} (h : V.parity U x = -x) (y : V'.sections U) :
    m.swapApp U y x = m.app U x (V'.parity U y) := by
  change m.app U (V.evenPart U x) y + m.app U (V.oddPart U x) (V'.parity U y) = _
  rw [evenPart_of_odd h, oddPart_of_odd h, map_zero, LinearMap.zero_apply, zero_add]

theorem swapApp_smul_left (a : S.functions U) (y : V'.sections U) (x : V.sections U) :
    m.swapApp U (a • y) x = a • m.swapApp U y x := by
  obtain ⟨c, d, hc, hd, rfl⟩ := exists_even_add_odd _ a
  rw [add_smul, add_smul, map_add, LinearMap.add_apply]
  induction x using induction_parity with
  | h₀ x hx =>
    rw [m.swapApp_of_even hx, m.swapApp_of_even hx, m.swapApp_of_even hx,
      m.app_smul_right_even U c x y hc, m.app_smul_right_odd U d x y hd, hx]
  | h₁ x hx =>
    rw [m.swapApp_of_odd hx, m.swapApp_of_odd hx, m.swapApp_of_odd hx, V'.parity_smul,
      V'.parity_smul, hc, hd, neg_smul, map_neg, m.app_smul_right_even U c x _ hc,
      m.app_smul_right_odd U d x _ hd, hx, map_neg, LinearMap.neg_apply, smul_neg, neg_neg]
  | h x x' hx hx' => rw [map_add, map_add, map_add, smul_add, smul_add, add_add_add_comm, hx, hx',
      add_add_add_comm]

/-- The bilinear map with exchanged arguments, where two odd arguments change the sign. -/
def swap (m : Bilinear V V' W) : Bilinear V' V W where
  app := m.swapApp
  continuous U := ((m.continuous U).comp (((V.continuous_evenPart U).comp continuous_snd).prodMk
    continuous_fst)).add ((m.continuous U).comp (((V.continuous_oddPart U).comp
      continuous_snd).prodMk ((V'.continuous_parity U).comp continuous_fst)))
  natural {U U'} h y x := by
    induction x using induction_parity with
    | h₀ x hx =>
      rw [m.swapApp_of_even hx, m.swapApp_of_even (by rw [← V.restrict_parity, hx]), m.natural]
    | h₁ x hx =>
      rw [m.swapApp_of_odd hx, m.swapApp_of_odd (by rw [← V.restrict_parity, hx, map_neg]),
        ← V'.restrict_parity, m.natural]
    | h x x' hx hx' => rw [map_add, map_add, map_add, map_add, hx, hx']
  app_smul_left U := m.swapApp_smul_left
  app_smul_right_even U a y x h := by
    induction x using induction_parity with
    | h₀ x hx =>
      rw [m.swapApp_of_even hx, m.swapApp_of_even (by rw [V.parity_smul, h, hx]), m.app_smul_left]
    | h₁ x hx =>
      rw [m.swapApp_of_odd hx, m.swapApp_of_odd (by rw [V.parity_smul, h, hx, smul_neg]),
        m.app_smul_left]
    | h x x' hx hx' => rw [smul_add, map_add, map_add, smul_add, hx, hx']
  app_smul_right_odd U a y x h := by
    induction x using induction_parity with
    | h₀ x hx =>
      rw [m.swapApp_of_even hx, m.swapApp_of_odd (by rw [V.parity_smul, h, hx, neg_smul]),
        m.app_smul_left]
    | h₁ x hx =>
      rw [m.swapApp_of_odd hx, m.swapApp_of_even (by rw [V.parity_smul, h, hx, neg_smul_neg]),
        m.app_smul_left, V'.parity_parity]
    | h x x' hx hx' => rw [smul_add, map_add, map_add, smul_add, hx, hx']
  app_parity U y x := by
    induction x using induction_parity with
    | h₀ x hx => rw [hx, m.swapApp_of_even hx, m.swapApp_of_even hx, m.app_parity, hx]
    | h₁ x hx => rw [hx, map_neg, m.swapApp_of_odd hx, m.swapApp_of_odd hx, m.app_parity, hx,
        map_neg, LinearMap.neg_apply]
    | h x x' hx hx' => rw [map_add, map_add, map_add, map_add, hx, hx']

/-- Exchanging the arguments twice gives the same bilinear map. -/
theorem swap_swap : m.swap.swap = m := by
  refine Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  change m.swap.swapApp U x y = _
  induction y using induction_parity with
  | h₀ y hy =>
    rw [m.swap.swapApp_of_even hy]
    change m.swapApp U y x = _
    induction x using induction_parity with
    | h₀ x hx => rw [m.swapApp_of_even hx]
    | h₁ x hx => rw [m.swapApp_of_odd hx, hy]
    | h x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, hx, hx']
  | h₁ y hy =>
    rw [m.swap.swapApp_of_odd hy]
    change m.swapApp U y (V.parity U x) = _
    induction x using induction_parity with
    | h₀ x hx => rw [hx, m.swapApp_of_even hx]
    | h₁ x hx => rw [hx, map_neg, m.swapApp_of_odd hx, hy, map_neg, neg_neg]
    | h x x' hx hx' => rw [map_add, map_add, map_add, LinearMap.add_apply, hx, hx']
  | h y y' hy hy' => rw [map_add, map_add, hy, hy']

theorem apply_swap (L : Hom (.id S) W W') (b : Bilinear V' V W')
    (hL : ∀ U x y, L.app U (m.app U x y) = b.swap.app U x y) (U) (y : V'.sections U)
    (x : V.sections U) : L.app U (m.swap.app U y x) = b.app U y x := by
  rw [← b.swap_swap]
  exact (map_add (L.app U) _ _).trans (congrArg₂ (· + ·) (hL U _ _) (hL U _ _))

/-- The tensor product is symmetric. -/
theorem IsTensor.swap {m : Bilinear V V' W} (h : m.IsTensor) : m.swap.IsTensor := by
  intro W' b
  obtain ⟨L, hL, hu⟩ := h W' b.swap
  refine ⟨L, m.apply_swap L b hL, fun L' hL' => hu L' fun U x y => ?_⟩
  have := m.swap.apply_swap L' b.swap (fun U y x => by rw [hL', b.swap_swap]) U x y
  rwa [m.swap_swap] at this

end Bilinear

end ModuleSheaf

end FurtherTheory

end
