import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Order
import Canon.Lemmas.ClassicalLanglands.CurveField.Residue.Theorem
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveComplement
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterUnique
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PointCharts

/-!
# The class of `dt / t`

Let `t` be a coordinate at a closed point of a curve. The form `dt / t` on the complement of the
point and a neighbourhood has the residue one. By the residue theorem its class in the first
cohomology of the canonical bundle does not depend on the point or on the coordinate.

## Main results

* `LanglandsStatement.exists_isLogDifferential`: the form at a closed point.
* `LanglandsStatement.IsLogDifferential.placeResidue_eq_one`: its residue.
* `LanglandsStatement.IsCechTrace.eq_mul_placeResidue`: traces are multiples of the residue.
* `LanglandsStatement.IsLogDifferential.trace_eq`: its class does not depend on the point.
* `LanglandsStatement.IsLogDifferential.exists_isCechTrace`: the trace that is one there.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField
open ClassicalLanglands.CurveBridge KaehlerDifferential
open AlgebraicGeometry.Scheme.Modules (sectionRes resRing HaveSameClass)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {x : C.left} {U V : C.left.Opens}
  {c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)}

/-- A function that generates the maximal ideal of a closed point has order one there. -/
private theorem ord_eq_one [AlgebraicGeometry.IsIntegral C.left] (hx : IsClosed ({x} : Set C.left))
    (hV : x ∈ V) {t : Γ(C.left, V)} (ht : Ideal.span {C.left.presheaf.germ V x hV t} =
      IsLocalRing.maximalIdeal (C.left.presheaf.stalk x)) :
    letI := functionFieldAlgebra C.hom
    haveI : Nonempty V := ⟨⟨x, hV⟩⟩
    ord (toPlace C.hom ⟨x, hx⟩) (C.left.germToFunctionField V t) = 1 := by
  let _ := functionFieldAlgebra C.hom
  have := isCurveField C.hom
  have : Nonempty V := ⟨⟨x, hV⟩⟩
  have := isDiscreteValuationRing_stalk C.hom hx
  let P := toPlace C.hom ⟨x, hx⟩
  obtain ⟨π, hπ₀, hπ⟩ := exists_ord_eq_one P
  obtain ⟨p, hp⟩ : π ∈ P.ring := mem_ring_of_ord_nonneg P (by omega)
  have hpu : ¬ IsUnit p := fun h ↦ by
    obtain ⟨q, hq⟩ := h.exists_right_inv
    have h1 : π⁻¹ ∈ P.ring := ⟨q, eq_inv_of_mul_eq_one_right <| by
      rw [← hp, ← map_one (algebraMap (C.left.presheaf.stalk x) C.left.functionField), ← hq,
        map_mul]⟩
    rw [mem_ring_iff P (inv_ne_zero hπ₀), ord_inv, hπ] at h1
    omega
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1
    (ht.ge ((IsLocalRing.mem_maximalIdeal p).2 hpu))
  have hs : algebraMap _ C.left.functionField (C.left.presheaf.germ V x hV t) =
      C.left.germToFunctionField V t := Scheme.algebraMap_germ_eq_germToFunctionField _ _ _
  have e : algebraMap _ C.left.functionField q * C.left.germToFunctionField V t = π := by
    rw [← hs, ← map_mul, hq]
    exact hp
  have ht₀ : C.left.germToFunctionField V t ≠ 0 := fun h ↦ hπ₀ (by rw [← e, h, mul_zero])
  have hq₀ : algebraMap _ C.left.functionField q ≠ 0 := fun h ↦ hπ₀ (by rw [← e, h, zero_mul])
  have h₁ : 0 ≤ ord P (algebraMap _ C.left.functionField q) := (mem_ring_iff P hq₀).1 ⟨q, rfl⟩
  have h₂ : 0 ≤ ord P (C.left.germToFunctionField V t) := (mem_ring_iff P ht₀).1 ⟨_, hs⟩
  have h₃ : ord P (C.left.germToFunctionField V t) ≠ 0 := fun h ↦ by
    have := (mem_basicOpen_iff_ord C.hom t ⟨x, hx⟩ hV).2 ⟨ht₀, h⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 (ht.le (Ideal.mem_span_singleton_self _))
      ((Scheme.mem_basicOpen C.left t x hV).1 this)
  have h₄ := congrArg (ord P) e
  rw [ord_mul P hq₀ ht₀, hπ] at h₄
  change ord P _ = 1
  omega

/-- There are charts with a form `dt / t` at every closed point. -/
theorem exists_isLogDifferential (hx : IsClosed ({x} : Set C.left)) :
    ∃ (U V : C.left.Opens) (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)),
      IsAffineOpen V ∧ IsLogDifferential x U V c := by
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨U, V, s, -, -, -, hV, -, hV', hUx, -, -, hs, ht, -⟩ :=
    SatakeTheory.CoarseFunctor.exists_poleCharts (X := C) ⟨x, hx⟩
  have hu : ∀ {W} (h : W ≤ V), W = C.left.basicOpen s → IsUnit (resRing h s) := by
    rintro _ h rfl
    exact C.left.toRingedSpace.isUnit_res_basicOpen s
  obtain ⟨u, hu⟩ := hu (inf_le_right : U ⊓ V ≤ V) hs.symm
  refine ⟨U, V, (↑u⁻¹ : Γ(C.left, U ⊓ V)) •
    sectionRes _ inf_le_right (Scheme.canonicalDifferential C.hom V s), hV', hUx, hV, s, ht, ?_⟩
  rw [← hu]
  exact (smul_smul (α := (Scheme.canonicalBundle C.hom).presheaf.obj (.op (U ⊓ V))) _ _ _).trans
    ((congrArg (· • _) u.mul_inv).trans (one_smul _ _))

variable (C) in
/-- There are charts with a form `dt / t`. -/
theorem exists_isLogDifferential_isAffineOpen :
    ∃ (x : C.left) (U V : C.left.Opens) (c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)),
      IsAffineOpen V ∧ IsLogDifferential x U V c := by
  have : CompactSpace C.left := QuasiCompact.compactSpace_of_compactSpace C.hom
  have : ConnectedSpace C.left := IsSmoothProjectiveCurve.connectedSpace C.hom
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := C.left)).exists_closed_singleton Set.univ_nonempty
  exact ⟨x, exists_isLogDifferential hx⟩

namespace IsLogDifferential

omit [IsAlgClosed k] in
/-- The point is closed. -/
theorem isClosed (h : IsLogDifferential x U V c) : IsClosed ({x} : Set C.left) := by
  rw [← isOpen_compl_iff, ← h.1]
  exact U.2

omit [IsAlgClosed k] in
/-- The two opens cover the curve. -/
theorem sup_eq_top (h : IsLogDifferential x U V c) : U ⊔ V = ⊤ :=
  top_unique fun y _ ↦ by
    by_cases hy : y = x
    · exact Or.inr (hy ▸ h.2.1)
    · exact Or.inl (h.1.ge hy)

/-- The complement of the point is affine. -/
theorem isAffineOpen (h : IsLogDifferential x U V c) : IsAffineOpen U := by
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨W, hW, -, hW'⟩ := LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton C.hom
    ⟨x, h.isClosed⟩
  exact SetLike.coe_injective (h.1.trans hW'.symm) ▸ hW

omit [IsAlgClosed k] in
/-- The neighbourhood of the point can be made smaller. -/
theorem res {W : C.left.Opens} (h : IsLogDifferential x U V c) (hx : x ∈ W) (hW : W ≤ V) :
    IsLogDifferential x U W (sectionRes _ (inf_le_inf_left U hW) c) := by
  obtain ⟨hU, hV, t, ht, e⟩ := h
  refine ⟨hU, hx, resRing hW t, ?_, ?_⟩
  · rw [← ht]
    exact congrArg (fun z ↦ Ideal.span {z}) (TopCat.Presheaf.germ_res_apply _ (homOfLE hW) _ hx t)
  · have e' := congrArg (sectionRes _ (inf_le_inf_left U hW)) e
    rw [Scheme.Modules.sectionRes_smul, Scheme.Modules.sectionRes_sectionRes] at e'
    have hd : Scheme.canonicalDifferential C.hom W (resRing hW t) =
        sectionRes _ hW (Scheme.canonicalDifferential C.hom V t) :=
      C.hom.relativeDifferentialsSheafDerivation.d_map (homOfLE hW).op t
    have hr {S T : C.left.Opens} (h : S ≤ T) (h' : T ≤ V) (a : Γ(C.left, V)) :
        resRing h (resRing h' a) = resRing (h.trans h') a :=
      (ConcreteCategory.congr_hom
        (C.left.presheaf.map_comp (homOfLE h').op (homOfLE h).op) a).symm
    rw [hr] at e' ⊢
    rw [hd, Scheme.Modules.sectionRes_sectionRes]
    exact e'

/-- The complement of the point meets the neighbourhood. -/
theorem nonempty [AlgebraicGeometry.IsIntegral C.left] (h : IsLogDifferential x U V c) :
    Nonempty (U ⊓ V : C.left.Opens) := by
  obtain ⟨W, -, hW, hW'⟩ := LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton C.hom
    ⟨x, h.isClosed⟩
  obtain rfl : U = W := SetLike.coe_injective (h.1.trans hW'.symm)
  have hgen {W : C.left.Opens} (h : Nonempty W) : genericPoint C.left ∈ W :=
    ((genericPoint_spec C.left).mem_open_set_iff W.2).2 (by simpa using h.elim fun w ↦ ⟨w.1, w.2⟩)
  exact ⟨⟨genericPoint C.left, hgen hW, hgen ⟨⟨x, h.2.1⟩⟩⟩⟩

/-- **The form `dt / t` has the residue one.** -/
theorem placeResidue_eq_one [AlgebraicGeometry.IsIntegral C.left]
    (h : IsLogDifferential x U V c) :
    letI := functionFieldAlgebra C.hom
    haveI := isCurveField C.hom
    haveI := h.nonempty
    placeResidue (toPlace C.hom ⟨x, h.isClosed⟩) (omegaFibre C.hom (toFibre _ _ c)) = 1 := by
  let _ := functionFieldAlgebra C.hom
  have := isCurveField C.hom
  have := h.nonempty
  have hc := h.isClosed
  obtain ⟨h, hx, t, ht, e⟩ := h
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have h₁ := ord_eq_one hc hx ht
  have ht₀ : C.left.germToFunctionField V t ≠ 0 := fun h0 ↦ by simp [h0] at h₁
  have e' := congrArg (fun z ↦ omegaFibre C.hom (toFibre _ _ z)) e
  rw [toFibre_smul, map_smul] at e'
  have e₁ := (congrArg (omegaFibre C.hom) (toFibre_res (inf_le_right : U ⊓ V ≤ V) _)).trans
    (omegaFibre_toFibre_canonicalDifferential C.hom V t)
  have e₂ : C.left.germToFunctionField (U ⊓ V) (C.left.presheaf.map (homOfLE inf_le_right).op t) =
      C.left.germToFunctionField V t := TopCat.Presheaf.germ_res_apply _ _ _ _ _
  rw [← placeResidue_inv_smul_D _ h₁]
  refine congrArg _ (eq_inv_smul_iff₀ ht₀ |>.2 ?_)
  exact (congrArg (· • _) e₂.symm).trans (e'.trans e₁)

end IsLogDifferential

section Residues

variable [CharZero k]

omit [CharZero k] in
/-- Sections of the canonical bundle are regular forms. -/
private theorem toFibre_mem_regularForms [AlgebraicGeometry.IsIntegral C.left] [Nonempty U]
    (p : Γ(Scheme.canonicalBundle C.hom, U)) {y : closedPoints C.left} (hy : y.1 ∈ U) :
    letI := functionFieldAlgebra C.hom
    haveI := isCurveField C.hom
    omegaFibre C.hom (toFibre _ U p) ∈ regularForms (toPlace C.hom y) :=
  (mem_lattice_canonicalBundle_iff C.hom _ _).1
    ((mem_lattice_toPlace C.hom).2 (toFibre_mem_stalkSubgroup p hy))

/-- A form with poles at two points at most has opposite residues there, and no residue if the
points are equal. -/
private theorem placeResidue_add_eq_zero [AlgebraicGeometry.IsIntegral C.left] [Nonempty U]
    (p : Γ(Scheme.canonicalBundle C.hom, U)) {y z : closedPoints C.left}
    (h : ∀ w : closedPoints C.left, w ≠ y → w ≠ z → w.1 ∈ U) :
    letI := functionFieldAlgebra C.hom
    haveI := isCurveField C.hom
    (y ≠ z → placeResidue (toPlace C.hom y) (omegaFibre C.hom (toFibre _ U p)) +
      placeResidue (toPlace C.hom z) (omegaFibre C.hom (toFibre _ U p)) = 0) ∧
    (y = z → placeResidue (toPlace C.hom y) (omegaFibre C.hom (toFibre _ U p)) = 0) := by
  let _ := functionFieldAlgebra C.hom
  have := isCurveField C.hom
  classical
  have h0 {Q : Place k C.left.functionField} (hy : Q ≠ toPlace C.hom y)
      (hz : Q ≠ toPlace C.hom z) : placeResidue Q (omegaFibre C.hom (toFibre _ U p)) = 0 := by
    obtain ⟨r, rfl⟩ := toPlace_surjective C.hom Q
    exact placeResidue_eq_zero (toFibre_mem_regularForms p
      (h r (fun e ↦ hy (congrArg _ e)) fun e ↦ hz (congrArg _ e)))
  have hsum := finsum_placeResidue_eq_zero (k := k) (omegaFibre C.hom (toFibre _ U p))
  rw [finsum_eq_sum_of_support_subset (s := {toPlace C.hom y, toPlace C.hom z}) _ fun Q hQ ↦ by
    by_contra hQ'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hQ'
    exact hQ (h0 hQ'.1 hQ'.2)] at hsum
  constructor
  · intro hyz
    rwa [Finset.sum_pair fun e ↦ hyz (toPlace_injective C.hom e)] at hsum
  · rintro rfl
    simpa using hsum

variable {x' : C.left} {U' V' : C.left.Opens} {c' : Γ(Scheme.canonicalBundle C.hom, U' ⊓ V')}

/-- The class of `dt / t` has the residue one on every other pair of charts. -/
private theorem placeResidue_of_haveSameClass [AlgebraicGeometry.IsIntegral C.left]
    [Nonempty (U' ⊓ V' : C.left.Opens)] (h : IsLogDifferential x U V c)
    (h' : IsLogDifferential x' U' V' c') {d : Γ(Scheme.canonicalBundle C.hom, U' ⊓ V')}
    (hd : HaveSameClass c d) :
    letI := functionFieldAlgebra C.hom
    haveI := isCurveField C.hom
    placeResidue (toPlace C.hom ⟨x', h'.isClosed⟩) (omegaFibre C.hom (toFibre _ _ d)) = 1 := by
  let _ := functionFieldAlgebra C.hom
  have := isCurveField C.hom
  have hc := h.placeResidue_eq_one
  have hU := h.1
  have hx := h.2.1
  have hU' := h'.1
  have hx' := h'.2.1
  have hn {W : C.left.Opens} (h : genericPoint C.left ∈ W) : Nonempty W := ⟨⟨_, h⟩⟩
  have hg : genericPoint C.left ∈ U ⊓ V := genericPoint_mem (h := h.nonempty) _
  have hg' : genericPoint C.left ∈ U' ⊓ V' := genericPoint_mem _
  have i₁ := hn hg
  have i₂ : Nonempty (U' ⊓ U : C.left.Opens) := hn ⟨hg'.1, hg.1⟩
  have i₃ : Nonempty (U' ⊓ V : C.left.Opens) := hn ⟨hg'.1, hg.2⟩
  have i₄ : Nonempty (V' ⊓ U : C.left.Opens) := hn ⟨hg'.2, hg.1⟩
  have i₅ : Nonempty (V' ⊓ V : C.left.Opens) := hn ⟨hg'.2, hg.2⟩
  have i₆ : Nonempty (U' ⊓ (U ⊓ V) : C.left.Opens) := hn ⟨hg'.1, hg⟩
  have i₇ : Nonempty (U' ⊓ V' ⊓ U : C.left.Opens) := hn ⟨hg', hg.1⟩
  have i₈ : Nonempty (U' ⊓ V' ⊓ V : C.left.Opens) := hn ⟨hg', hg.2⟩
  obtain ⟨p₀, p₁, q₀, q₁, e₁, -, e₃, e₄⟩ := hd
  let ρ {W : C.left.Opens} [Nonempty W] (s : Γ(Scheme.canonicalBundle C.hom, W)) :=
    omegaFibre C.hom (toFibre _ W s)
  have key {W W' T S : C.left.Opens} [Nonempty W] [Nonempty W'] [Nonempty T] [Nonempty S]
      {a : S ≤ W} {b : S ≤ W'} {l : S ≤ T} {p : Γ(Scheme.canonicalBundle C.hom, W)}
      {q : Γ(Scheme.canonicalBundle C.hom, W')} {r : Γ(Scheme.canonicalBundle C.hom, T)}
      (e : sectionRes _ a p - sectionRes _ b q = sectionRes _ l r) : ρ p - ρ q = ρ r := by
    have := congrArg (fun z ↦ omegaFibre C.hom (toFibre _ S z)) e
    rw [map_sub, map_sub] at this
    exact (congrArg₂ (fun y z ↦ omegaFibre C.hom y - omegaFibre C.hom z) (toFibre_res a p)
      (toFibre_res b q)).symm.trans (this.trans (congrArg (omegaFibre C.hom) (toFibre_res l r)))
  have k₁ := key e₁
  have k₃ := key e₃
  have k₄ := key e₄
  have hreg {W : C.left.Opens} [Nonempty W] (p : Γ(Scheme.canonicalBundle C.hom, W))
      {y : closedPoints C.left} (hy : y.1 ∈ W) : placeResidue (toPlace C.hom y) (ρ p) = 0 :=
    placeResidue_eq_zero (toFibre_mem_regularForms p hy)
  have hU₀ {w : C.left} : w ∈ U ↔ w ≠ x := Set.ext_iff.1 hU w
  have hU₁ {w : C.left} : w ∈ U' ↔ w ≠ x' := Set.ext_iff.1 hU' w
  have hp := placeResidue_add_eq_zero p₀ (y := ⟨x, h.isClosed⟩) (z := ⟨x', h'.isClosed⟩)
    fun w h₁ h₂ ↦ ⟨hU₁.2 fun e ↦ h₂ (Subtype.ext e), hU₀.2 fun e ↦ h₁ (Subtype.ext e)⟩
  change placeResidue _ (ρ d) = 1
  change placeResidue _ (ρ c) = 1 at hc
  rcases eq_or_ne x x' with rfl | hne
  · have h₀ : placeResidue _ (ρ p₀) = 0 := hp.2 rfl
    rw [← k₄, map_sub, hreg q₁ ⟨hx', hx⟩, sub_zero, ← sub_add_cancel (ρ p₁) (ρ p₀), k₁, map_add,
      hc, h₀, add_zero]
  · have h₀ := hp.1 fun e ↦ hne (congrArg Subtype.val e)
    have h₁ := congrArg (placeResidue (toPlace C.hom ⟨x, h.isClosed⟩)) k₁
    rw [map_sub, hreg p₁ ⟨hU₁.2 hne, hx⟩, hc] at h₁
    rw [← k₃, map_sub, hreg q₀ ⟨hx', hU₀.2 hne.symm⟩, sub_zero]
    change placeResidue _ (ρ p₀) + placeResidue _ (ρ p₀) = 0 at h₀
    linear_combination h₀ + h₁

/-- **On the charts of a point a trace is a multiple of the residue.** -/
theorem IsCechTrace.eq_mul_placeResidue [AlgebraicGeometry.IsIntegral C.left]
    [Nonempty (U ⊓ V : C.left.Opens)] {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k}
    (ht : IsCechTrace U V t) (h : IsLogDifferential x U V c)
    (w : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) :
    letI := functionFieldAlgebra C.hom
    haveI := isCurveField C.hom
    t w = t c *
      placeResidue (toPlace C.hom ⟨x, h.isClosed⟩) (omegaFibre C.hom (toFibre _ _ w)) := by
  let _ := functionFieldAlgebra C.hom
  have := isCurveField C.hom
  have hc := h.placeResidue_eq_one
  have hg : genericPoint C.left ∈ U ⊓ V := genericPoint_mem _
  have i₁ : Nonempty U := ⟨⟨_, hg.1⟩⟩
  have i₂ : Nonempty V := ⟨⟨_, hg.2⟩⟩
  have h₀ (z : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)) (hz : t z = 0) :
      placeResidue (toPlace C.hom ⟨x, h.isClosed⟩) (omegaFibre C.hom (toFibre _ _ z)) = 0 := by
    obtain ⟨p, q, rfl⟩ := (ht.eq_zero_iff z).1 hz
    have hU₀ {w : C.left} : w ∈ U ↔ w ≠ x := Set.ext_iff.1 h.1 w
    have hp := (placeResidue_add_eq_zero p (y := ⟨x, h.isClosed⟩) fun w h₁ _ ↦
      hU₀.2 fun e ↦ h₁ (Subtype.ext e)).2 rfl
    rw [map_sub, map_sub, map_sub]
    refine (congrArg₂ (· - ·) ?_ ?_).trans (sub_zero 0)
    · exact (congrArg (fun z ↦ placeResidue _ (omegaFibre C.hom z))
        (toFibre_res inf_le_left p)).trans hp
    · exact (congrArg (fun z ↦ placeResidue _ (omegaFibre C.hom z))
        (toFibre_res inf_le_right q)).trans
          (placeResidue_eq_zero (toFibre_mem_regularForms q h.2.1))
  have hc₀ : t c ≠ 0 := fun e ↦ zero_ne_one ((h₀ c e).symm.trans hc)
  have hs (b : k) : omegaFibre C.hom (toFibre _ _ ((show Γ(C.left, U ⊓ V) from
      algebraMap k (overSections C.hom (U ⊓ V)) b) • c)) =
        b • omegaFibre C.hom (toFibre _ _ c) := by
    rw [toFibre_smul, _root_.map_smul, ← algebraMap_smul C.left.functionField b]
    exact congrArg (· • _) (germToFunctionField_constants C.hom _ b)
  have h₁ := h₀ (w - (show Γ(C.left, U ⊓ V) from
    algebraMap k (overSections C.hom (U ⊓ V)) (t w * (t c)⁻¹)) • c) (by
      refine (eq_sub_of_add_eq ((ht.map_add _ _).symm.trans
        (congrArg t (sub_add_cancel _ _)))).trans ?_
      rw [ht.map_smul, inv_mul_cancel_right₀ hc₀, sub_self])
  rw [map_sub, map_sub, hs, map_sub, _root_.map_smul, hc, smul_eq_mul, mul_one, sub_eq_zero] at h₁
  rw [h₁, mul_comm, inv_mul_cancel_right₀ hc₀]

/-- Traces do not vanish at `dt / t`. -/
theorem IsCechTrace.ne_zero {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k}
    (ht : IsCechTrace U V t) (h : IsLogDifferential x U V c) : t c ≠ 0 := fun h0 ↦ by
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  have := h.nonempty
  obtain ⟨z, hz⟩ := ht.surjective 1
  rw [ht.eq_mul_placeResidue h, h0, zero_mul] at hz
  exact zero_ne_one hz

/-- **A trace has the same value at `dt / t` on the charts of every point.** -/
theorem IsLogDifferential.trace_eq (h : IsLogDifferential x U V c)
    (h' : IsLogDifferential x' U' V' c') {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k}
    {t' : Γ(Scheme.canonicalBundle C.hom, U' ⊓ V') → k} (ht : IsCechTrace U V t)
    (ht' : IsCechTrace U' V' t') (hl : ∀ d d', HaveSameClass d d' → t' d' = t d) :
    t' c' = t c := by
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  have := h'.nonempty
  have := (Scheme.isVectorBundle_canonicalBundle C.hom).isQuasicoherent
  obtain ⟨d, hd, -⟩ := Scheme.Modules.exists_haveSameClass ht.sup_eq_top ht'.isAffineOpen₀
    ht'.isAffineOpen₁ ht'.sup_eq_top c
  rw [← hl c d hd, ht'.eq_mul_placeResidue h' d, placeResidue_of_haveSameClass h h' hd, mul_one]

/-- The trace with the value one at `dt / t`. -/
theorem IsLogDifferential.exists_isCechTrace (h : IsLogDifferential x U V c) (hV : IsAffineOpen V) :
    ∃ t, IsCechTrace (C := C) U V t ∧ t c = 1 := by
  obtain ⟨t, ht⟩ := LanglandsStatement.exists_isCechTrace (C := C) h.isAffineOpen hV h.sup_eq_top
  have hc := ht.ne_zero h
  refine ⟨fun z ↦ (t c)⁻¹ * t z, ⟨h.isAffineOpen, hV, h.sup_eq_top, fun y z ↦ ?_, fun b z ↦ ?_,
    fun y ↦ ?_, fun z ↦ ?_⟩, inv_mul_cancel₀ hc⟩
  · rw [ht.map_add, mul_add]
  · rw [ht.map_smul, mul_left_comm]
  · obtain ⟨z, hz⟩ := ht.surjective (t c * y)
    exact ⟨z, (congrArg _ hz).trans (inv_mul_cancel_left₀ hc y)⟩
  · rw [← ht.eq_zero_iff, mul_eq_zero, or_iff_right (inv_ne_zero hc)]

end Residues

end LanglandsStatement

end
