import Canon.DefectTQFT.TrivialRT.PointStates
import Canon.DefectTQFT.TrivialRT.SphericalDatum
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumLabels
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Strands

/-!
# Point defects for the labels of one simple object

Where surfaces carry the algebra `k`, lines a space of dimension one and all weights are one, the
value of a bordism is a power of the coordinate of the unit.

## Main results

* `FurtherTheory.EulerRT.HasUnitLabels.value_apply`: this value.
* `FurtherTheory.EulerRT.exists_pointDefect_datumSphere`: point defects around the points of the
  orbifold datum of one simple object.
-/

universe u v₁ u₁

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

variable (k) in
/-- The surface label of one simple object, with the weights one. -/
abbrev unitSurface : SurfaceLabel k := sphericalSurface (1 : Fin 1 → kˣ) 1

variable (k) in
/-- The coordinate of the unit of its algebra. -/
def unitCoord : k := (unitSurface k).coord 0 1

section Surface

variable {σ : SurfaceLabel k} (hσ : σ = unitSurface k)

include hσ

theorem rank_unitSurface : σ.rank = 1 := by
  subst hσ
  exact Module.finrank_fin_fun k

theorem vec_unitSurface : unitCoord k ≠ 0 ∧ σ.vec 0 = (unitCoord k)⁻¹ • 1 := by
  subst hσ
  have h := (unitSurface k).sum_coord_smul_vec 1
  rw [rank_unitSurface rfl, sum_range_one] at h
  have h0 : unitCoord k ≠ 0 := fun h0 => by
    rw [show (unitSurface k).coord 0 1 = 0 from h0, zero_smul] at h
    exact zero_ne_one (congrFun h 0)
  exact ⟨h0, (eq_inv_smul_iff₀ h0).2 h⟩

theorem copairingVec_unitSurface : σ.copairingVec 0 = unitCoord k • 1 := by
  subst hσ
  have h1 : Pi.single 0 1 = (1 : Fin 1 → k) := funext fun i => by
    rw [Subsingleton.elim i 0]
    simp
  have h : (unitSurface k).frobenius.copairing = 1 ⊗ₜ 1 :=
    (Fin.sum_univ_one fun i : Fin 1 => Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)).trans
      (by rw [h1]; rfl)
  rw [SurfaceAlgebra.copairingVec, h]
  simp [unitCoord]

theorem coord_copairingVec_unitSurface : σ.coord 0 (σ.copairingVec 0) = unitCoord k ^ 2 := by
  rw [copairingVec_unitSurface hσ, map_smul, smul_eq_mul, sq]
  subst hσ
  rfl

theorem counit_unitSurface {x : σ.carrier} (hx : x = 1) (p : Prop) [Decidable p] :
    σ.frobenius.counit (x * (if p then (List.ofFn fun _ : Fin 3 => σ.vec 0).reverse
      else List.ofFn fun _ : Fin 3 => σ.vec 0).prod) = (unitCoord k)⁻¹ ^ 3 := by
  have h1 : σ.frobenius.counit 1 = 1 := by
    subst hσ
    change (∑ i : Fin 1, (LinearMap.proj i : (Fin 1 → k) →ₗ[k] k)) 1 = 1
    simp
  rw [hx, List.ofFn_const, List.reverse_replicate, ite_self, List.prod_replicate,
    (vec_unitSurface hσ).2, smul_pow, one_pow, one_mul, map_smul, h1, smul_eq_mul, mul_one]

end Surface

/-- A line with one-dimensional space whose sheets carry this surface label. -/
structure IsUnitLine (l : LineMultimodule k) : Prop where
  rank_eq : l.rank = 1
  surface_eq i : (l.sheet i).surface = unitSurface k
  rotation_eq r h : l.rotation r h = .refl k _

theorem IsUnitLine.coord_rotation {l : LineMultimodule k} (hl : IsUnitLine l) (r h) :
    l.coord 0 (l.rotation r h ((List.ofFn fun i => l.act i
      ((l.sheet i).surface.copairingVec 0)).prod (l.vec 0))) = unitCoord k ^ l.size := by
  have h' : (fun i => l.act i ((l.sheet i).surface.copairingVec 0)) = fun _ => unitCoord k • 1 :=
    funext fun i => by rw [copairingVec_unitSurface (hl.surface_eq i), map_smul, l.act_one]
  have h0 : 0 < l.rank := hl.rank_eq ▸ one_pos
  rw [h', List.ofFn_const, List.prod_replicate, smul_pow, one_pow, hl.rotation_eq]
  refine (map_smul _ _ _).trans ?_
  rw [smul_eq_mul, LineMultimodule.coord, LineMultimodule.vec, dif_pos h0, dif_pos h0]
  simp

theorem finprod_const {ι : Type*} [Finite ι] (c : k) : ∏ᶠ _ : ι, c = c ^ Nat.card ι := by
  have := Fintype.ofFinite ι
  rw [finprod_eq_prod_of_fintype, prod_const, card_univ, Nat.card_eq_fintype_card]

variable {P : Type (u + 1)} {c : ℕ} {l : LineMultimodule k}

/-- The labels are the region of weight one, the surface of one object and the line `l`. -/
def HasUnitLabels (l : LineMultimodule k) (K : StratifiedComplex (trivialRTLabels k P) c) : Prop :=
  ∀ s x, K.label s = some x → x = regionLabel 1 ∨ x = ⟨2, unitSurface k⟩ ∨ x = ⟨1, l⟩

section Labels

variable {K : StratifiedComplex (trivialRTLabels k P) c} (h : HasUnitLabels l K)

include h

theorem HasUnitLabels.region_eq {s : Finset ℕ} {φ : kˣ} (hs : K.label s = some (regionLabel φ)) :
    φ = 1 := by
  rcases h _ _ hs with h | h | h
  · exact ULift.up_injective (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  · cases h
  · cases h

theorem HasUnitLabels.surface_eq (t : SurfaceCell K) : t.label = unitSurface k := by
  rcases h _ _ t.label_eq with h | h | h
  · cases h
  · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · cases h

theorem HasUnitLabels.line_eq (e : LineCell K) : e.label = l := by
  rcases h _ _ e.label_eq with h | h | h
  · cases h
  · cases h
  · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2

theorem HasUnitLabels.of_iso {K' : StratifiedComplex (trivialRTLabels k P) c} (e : Iso K' K) :
    HasUnitLabels l K' := fun _ _ hx =>
  let ⟨t, ht⟩ := e.exists_label_eq hx
  h t _ ht

end Labels

theorem insertion_eq_one {K : StratifiedComplex (trivialRTLabels k P) 0} (E : Set (Finset ℕ))
    {t : SurfaceCell K} (ht : t.label = unitSurface k) : (insertion E t : t.label.carrier) = 1 := by
  have h {σ : SurfaceLabel k} (hσ : σ = unitSurface k) : σ.euler = 1 := by
    subst hσ
    rfl
  rw [insertion, h ht, one_zpow]
  split_ifs <;> rfl

section End

variable {M : StratifiedComplex (trivialRTLabels k P) 1} (hM : HasUnitLabels l M)
  (hl : IsUnitLine l)

include hM hl

theorem HasUnitLabels.val_eq_zero (a : EndColouring M) :
    (∀ s, (a.1 s : ℕ) = 0) ∧ ∀ p, (a.2 p : ℕ) = 0 :=
  ⟨fun s => Nat.lt_one_iff.1 ((a.1 s).2.trans_eq (rank_unitSurface (hM.surface_eq s))),
    fun p => Nat.lt_one_iff.1 ((a.2 p).2.trans_eq (hM.line_eq p ▸ hl.rank_eq))⟩

/-- An end with these labels has one basis index. -/
theorem HasUnitLabels.nonempty_unique : Nonempty (Unique (EndColouring M)) :=
  ⟨⟨⟨fun s => ⟨0, (rank_unitSurface (hM.surface_eq s)).symm ▸ one_pos⟩,
    fun p => ⟨0, (hM.line_eq p ▸ hl.rank_eq : p.label.rank = 1).symm ▸ one_pos⟩⟩,
    fun a => Prod.ext (funext fun s => Fin.ext ((hM.val_eq_zero hl a).1 s))
      (funext fun p => Fin.ext ((hM.val_eq_zero hl a).2 p))⟩⟩

end End

section Value

variable {K : StratifiedComplex (trivialRTLabels k P) 0}
  {M N : StratifiedComplex (trivialRTLabels k P) 1} {f g : ℕ → ℕ} {μ : EndFraming M}
  {ν : EndFraming N}

theorem HasUnitLabels.contraction_eq (h : HasUnitLabels l K) (hM : HasUnitLabels l M)
    (hN : HasUnitLabels l N) (hl : IsUnitLine l) (d : Framing K f g μ ν) (F : EndColouring M → k)
    (a : EndColouring M) (b : EndColouring N) :
    value.contraction d F b = (unitCoord k)⁻¹ ^ (3 * Nat.card (SurfaceCell K)) *
      unitCoord k ^ (2 * Nat.card (StrandPair K)) *
      unitCoord k ^ (2 * Nat.card {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1}) *
      unitCoord k ^ (∑ᶠ e : LineCell K, e.label.size) * F a := by
  have hσ (t : SurfaceCell K) : t.label.rank = 1 := rank_unitSurface (h.surface_eq t)
  have hL (e : LineCell K) : e.label.rank = 1 := h.line_eq e ▸ hl.rank_eq
  have h0 {n : ℕ} (hn : n = 1) (i j : Fin n) : i = j := by
    subst hn
    exact Subsingleton.elim i j
  obtain ⟨_⟩ := hM.nonempty_unique hl
  have := finite_endColouring M
  let _ := Fintype.ofFinite (EndColouring M)
  let c : Colouring K f g a b := ⟨(fun q => ⟨0, (hσ q.1).symm ▸ one_pos⟩,
    fun e _ => ⟨0, (hL e).symm ▸ one_pos⟩), fun s _ _ => ((hM.val_eq_zero hl a).1 s).symm,
    fun _ _ p _ => ((hM.val_eq_zero hl a).2 p).symm,
    fun _ _ p _ => ((hN.val_eq_zero hl b).2 p).symm, fun _ _ _ _ _ => rfl⟩
  refine (Finset.sum_eq_single a (fun a' _ h => absurd (Subsingleton.elim a' a) h)
    fun h => absurd (Finset.mem_univ a) h).trans (congrArg (· * F a) ?_)
  refine (congrArg₂ (· * ·) (finprod_eq_one_of_forall_eq_one fun s => ?_) (finsum_eq_single _ c
    fun c' h => absurd (Subtype.ext (Prod.ext (funext fun q => h0 (hσ q.1) _ _)
      (funext₂ fun e s => h0 (hL e) _ _))) h)).trans ((one_mul _).trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_) ?_))
  · exact (congrArg (fun u : kˣ => ((u ^ _ : kˣ) : k)) (h.region_eq s.2)).trans
      (by rw [one_zpow, Units.val_one])
  · refine (finprod_congr fun t => ?_).trans ((finprod_const _).trans (pow_mul _ _ _).symm)
    exact counit_unitSurface (h.surface_eq t) (insertion_eq_one _ (h.surface_eq t)) _
  · refine (finprod_congr fun q => ?_).trans ((finprod_const _).trans (pow_mul _ _ _).symm)
    exact coord_copairingVec_unitSurface (h.surface_eq _)
  · refine (finprod_congr fun q => ?_).trans ((finprod_const _).trans (pow_mul _ _ _).symm)
    exact (congrArg (fun i => q.1.2.1.label.coord i (q.1.2.1.label.copairingVec 0))
      ((hN.val_eq_zero hl b).1 q.1.1)).trans (coord_copairingVec_unitSurface (h.surface_eq _))
  · have := Fintype.ofFinite (LineCell K)
    refine (finprod_congr fun e => ?_).trans ((finprod_eq_prod_of_fintype _).trans
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ (finsum_eq_sum_of_fintype _).symm)))
    exact (h.line_eq e ▸ hl : IsUnitLine e.label).coord_rotation _ _

end Value

section Bordism

variable {M N T : DefectObj (eulerRTData k)}

/-- The value of a bordism with these labels is a power of the coordinate of the unit. -/
theorem HasUnitLabels.value_apply {W : DefectBordism M N} (h : HasUnitLabels l W.complex)
    (hl : IsUnitLine l) {μ : EndFraming M.complex} {ν : EndFraming N.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν) (F : EndColouring M.complex → k)
    (a : EndColouring M.complex) (b : EndColouring N.complex) :
    unitCoord k ^ Nat.card (SurfaceCell M.complex) * value d F b =
      unitCoord k ^ Nat.card (SurfaceCell N.complex) * F a := by
  have hK := (Prebordism.isDecorated_toPrebordism W).hasFacets
  have hM : HasUnitLabels l M.complex := fun s x hx =>
    h _ x ((W.label_in s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have hN : HasUnitLabels l N.complex := fun s x hx =>
    h _ x ((W.label_out s (mem_faces.2 (Option.isSome_of_eq_some hx))).trans hx)
  have h0 : unitCoord k ≠ 0 := (vec_unitSurface (k := k) rfl).1
  have key {t p m n l o : ℕ} (h : 3 * t = l + ((p + p) + (m + n))) (h' : o = n) (y : k) :
      unitCoord k ^ m * ((unitCoord k)⁻¹ ^ (3 * t) * unitCoord k ^ (2 * p) *
        unitCoord k ^ (2 * o) * unitCoord k ^ l * y) = unitCoord k ^ n * y := by
    rw [h, h', inv_pow]
    field_simp
    ring
  exact (congrArg _ (h.contraction_eq hM hN hl d F a b)).trans (key
    (card_surfaceCell hK W.injOn_in W.injOn_out W.label_in W.label_out W.disjoint_ends d.1)
    (card_endStrand W.injOn_out W.label_out hK fun s hs => .inr ⟨s, hs, rfl⟩) _)

/-- On a sphere with these labels every number is the state of a point defect. -/
theorem HasUnitLabels.exists_pointDefect (hT : HasUnitLabels l T.complex) (hl : IsUnitLine l)
    (h : IsDefectSphere (eulerRTData k).adjacency (i := 0) T.complex) (y : k) :
    ∃ (x : PointDefect k) (hx : .mk T.complex = x.sphere), ∀ μ a, x.state T hx μ a = y := by
  let z (S : DefectObj (eulerRTData k)) : k := unitCoord k ^ Nat.card (SurfaceCell S.complex)
  have hz (S) : z S ≠ 0 := pow_ne_zero _ (vec_unitSurface (k := k) rfl).1
  refine ⟨⟨.mk T.complex, ⟨_, rfl, h⟩, fun S _ _ _ => (z T)⁻¹ * y * z S,
    fun {S' S} hS' hS {μ ν} W d hW => funext fun b => ?_⟩, rfl, fun μ a => ?_⟩
  · have hS' : HasUnitLabels l S'.complex := hT.of_iso (class_mk_eq_mk_iff.1 hS').some
    have hS : HasUnitLabels l S.complex := hT.of_iso (class_mk_eq_mk_iff.1 hS).some
    have hC : HasUnitLabels l (Prebordism.cylinder S).complex := fun _ x hx =>
      hS _ x (label_prism hx).2
    obtain ⟨-, e, -⟩ := hW
    obtain ⟨_⟩ := hS'.nonempty_unique hl
    refine mul_left_cancel₀ (hz S') (((hC.of_iso e).value_apply hl d _ default b).trans ?_)
    exact (mul_left_comm _ _ _).trans ((congrArg _ (mul_comm _ _)).trans (mul_left_comm _ _ _))
  · exact (mul_right_comm _ _ _).trans (by rw [inv_mul_cancel₀ (hz T), one_mul])

end Bordism

section Datum

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (S : Fin 1 → C) [Unique (TriangleColour k S)]

theorem isUnitLine_sphericalLine : IsUnitLine (sphericalLine (k := k) S 1 1) where
  rank_eq := (Module.finrank_fintype_fun_eq_card k).trans Fintype.card_unique
  surface_eq _ := rfl
  rotation_eq _ _ := rfl

/-- The sphere around a point of the datum of one simple object, with the weights one: every
function that does not depend on the framing is the state of a point defect. -/
theorem exists_pointDefect_datumSphere (ε : ℤˣ) : ∃ T : DefectObj (eulerRTData k),
    T.complex = (if ε = 1 then id else .reverse)
      (tetrahedronSphere (ULift.up 1) (unitSurface k) (sphericalLine S 1 1)) ∧
    ∀ F : EndFraming T.complex → EndColouring T.complex → k, (∀ μ ν a, F μ a = F ν a) →
      ∃ (x : PointDefect k) (hx : .mk T.complex = x.sphere), ∀ μ a, x.state T hx μ a = F μ a := by
  let K := DatumSphere.datumSphere (k := k) S 1 1
  have hl := isUnitLine_sphericalLine (k := k) S
  have h : IsDefectSphere (eulerRTData k).adjacency (i := 0) K ∧
      HasUnitLabels (sphericalLine S 1 1) K := by
    refine ⟨DatumSphere.isDefectSphere_datumSphere S 1 1, fun s x hx => ?_⟩
    change tetrahedronLabel _ _ _ s = some x at hx
    unfold tetrahedronLabel at hx
    split_ifs at hx
    exacts [.inl (Option.some.inj hx).symm, .inr (.inl (Option.some.inj hx).symm),
      .inr (.inr (Option.some.inj hx).symm)]
  replace h : IsDefectSphere (eulerRTData k).adjacency (i := 0)
      ((if ε = 1 then id else .reverse) K) ∧ HasUnitLabels (sphericalLine S 1 1)
        ((if ε = 1 then id else .reverse) K) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [h, ⟨h.1.reverse, h.2⟩]
  let T : DefectObj (eulerRTData k) := ⟨_, h.1.1⟩
  refine ⟨T, rfl, fun F hF => ?_⟩
  have key := h.2.exists_pointDefect (T := T) hl h.1
  obtain ⟨hu⟩ : Nonempty (Unique (EndColouring T.complex)) := h.2.nonempty_unique hl
  obtain _ | ⟨⟨ν⟩⟩ := isEmpty_or_nonempty (EndFraming T.complex)
  · obtain ⟨x, hx, -⟩ := key 0
    exact ⟨x, hx, isEmptyElim⟩
  · obtain ⟨x, hx, hy⟩ := key (F ν default)
    exact ⟨x, hx, fun μ a => (hy μ a).trans ((hF ν μ _).trans
      (congrArg (F μ) (Subsingleton.elim _ a)))⟩

end Datum

end FurtherTheory.EulerRT
