/-
Framings of linear maps by operators between Banach spaces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingExistence
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Borders and operators of Banach spaces

A linear map `D` on a space of good sections, for example a differential operator, is framed by a
border: by further vectors and functions with which the extended equation has unique solutions.  The
functions may be evaluations at points, which are not continuous on the natural Banach spaces.  We
compare such borders with operators between Banach spaces `E` and `F` whose solutions with good
right-hand sides are good: a framing corresponds to an invertible operator with as many further
unknowns and equations, and determinants that compare two framings have the relative sign of the
operators.

## Main definitions

* `FurtherProofs.InstantonKnot.WeakSpaces U E F`: Banach spaces that hold the good sections `U`.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises D L`: the operator `L` realises the map `D`.
* `FurtherProofs.InstantonKnot.WeakSpaces.Reads L ψ Q M S`: the operator `S` reads a border.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.Reads.isUniquelySolvable`,
  `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_reads`: framings and operators.
* `FurtherProofs.InstantonKnot.WeakSpaces.Reads.sign_det_eq_relSign`: the relative sign.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_isFraming`: framings exist if `L` is
  Fredholm.
-/

open Set Filter Topology Module
open SingularInstanton (Border)
open SingularInstanton.Border (IsUniquelySolvable extend)

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP
open ContinuousLinearMap (IsFredholm)

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Banach spaces `E` and `F`, the first of weak solutions in the second, into which the good
sections `U` are embedded densely. -/
structure WeakSpaces (U : Submodule ℝ X) (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The element of `F` given by a good section. -/
  value : U →ₗ[ℝ] F
  /-- The inclusion of `E`. -/
  incl : E →L[ℝ] F
  value_injective : Function.Injective value
  incl_injective : Function.Injective incl
  denseRange_value : DenseRange value

variable {U : Submodule ℝ X}

namespace WeakSpaces

variable (P : WeakSpaces U E F)

/-- The operator `L` has, for good right-hand sides, the solutions of the map `D`. -/
structure Realises (D : X → X) (L : E →L[ℝ] F) : Prop where
  isLinearMap : IsLinearMap ℝ fun u : U => D u
  exists_weak (u f : U) (h : D u = f) : ∃ x, P.incl x = P.value u ∧ L x = P.value f
  exists_good (x : E) (f : U) (h : L x = P.value f) : ∃ u : U, P.incl x = P.value u ∧ D u = f

/-- The elements of `E` which are good sections. -/
def good : Submodule ℝ E := (LinearMap.range P.value).comap P.incl.toLinearMap

/-- The section given by an element of `E`. -/
def toSection : P.good →ₗ[ℝ] U :=
  (LinearEquiv.ofInjective P.value P.value_injective).symm.toLinearMap ∘ₗ
    P.incl.toLinearMap.restrict fun _ h => h

variable {P}

theorem value_toSection (x : P.good) : P.value (P.toSection x) = P.incl x :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective P.value P.value_injective).apply_symm_apply
      (P.incl.toLinearMap.restrict (p := P.good) (q := LinearMap.range P.value) (fun _ h => h) x))

theorem toSection_eq {x : E} {u : U} (h : P.incl x = P.value u) :
    P.toSection ⟨x, u, h.symm⟩ = u :=
  P.value_injective ((value_toSection _).trans h)

variable {D : X → X} {L : E →L[ℝ] F} {μ ν : ℕ} {ψ : Fin μ → X} {Q : X → Fin ν → ℝ}
  {M : Matrix (Fin ν) (Fin μ) ℝ} {S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)}

theorem Realises.eq_iff (h : P.Realises D L) {x : E} {u : U} (hx : P.incl x = P.value u) (f : U) :
    D u = f ↔ L x = P.value f := by
  constructor
  · intro hf
    obtain ⟨x', hx', h'⟩ := h.exists_weak u f hf
    rwa [P.incl_injective (hx'.trans hx.symm)] at h'
  · intro hf
    obtain ⟨u', hu', h'⟩ := h.exists_good x f hf
    rwa [P.value_injective (hu'.symm.trans hx)] at h'

variable (P) in
/-- The first component of the operator `S` is `L` with the good vectors `ψ`. -/
structure HasVectors (L : E →L[ℝ] F) (ψ : Fin μ → X)
    (S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)) : Prop where
  mem (j : Fin μ) : ψ j ∈ U
  fst_eq (x : E) (p : Fin μ → ℝ) : (S (x, p)).1 = L x + ∑ j, p j • P.value ⟨ψ j, mem j⟩

variable (P) in
/-- The operator `S` reads the vectors `ψ`, the functions `Q` and the matrix `M`: it is invertible
and has these vectors, and on the solutions without right-hand side the functions are its last
components up to a linear map of positive determinant. -/
structure Reads (L : E →L[ℝ] F) (ψ : Fin μ → X) (Q : X → Fin ν → ℝ)
    (M : Matrix (Fin ν) (Fin μ) ℝ) (S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)) : Prop
    extends P.HasVectors L ψ S where
  isInvertible : S.IsInvertible
  exists_lastMap : ∃ A : (Fin ν → ℝ) →L[ℝ] Fin ν → ℝ, 0 < A.det ∧
    ∀ (z : E × (Fin μ → ℝ)) (u : U) (y : Fin ν → ℝ), P.incl z.1 = P.value u → S z = (0, y) →
      Q u + M.mulVec z.2 = A y

theorem HasVectors.fst_eq_iff (hS : P.HasVectors L ψ S) (h : P.Realises D L) {x : E} {u : U}
    (hx : P.incl x = P.value u) (p : Fin μ → ℝ) (f : U) :
    D u + ∑ j, p j • ψ j = f ↔ (S (x, p)).1 = P.value f := by
  have h1 : P.value (f - ∑ j, p j • ⟨ψ j, hS.mem j⟩) =
      P.value f - ∑ j, p j • P.value ⟨ψ j, hS.mem j⟩ := by
    simp only [map_sub, map_sum, map_smul]
  have h2 : ((f - ∑ j, p j • ⟨ψ j, hS.mem j⟩ : U) : X) = f - ∑ j, p j • ψ j := by simp
  rw [hS.fst_eq, ← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq, ← h1, ← h2, h.eq_iff hx]

theorem HasVectors.exists_good (hS : P.HasVectors L ψ S) (h : P.Realises D L) {x : E}
    {p : Fin μ → ℝ} {f : U} (hf : (S (x, p)).1 = P.value f) :
    ∃ u : U, P.incl x = P.value u ∧ D u + ∑ j, p j • ψ j = f := by
  have h1 : P.value (f - ∑ j, p j • ⟨ψ j, hS.mem j⟩) =
      P.value f - ∑ j, p j • P.value ⟨ψ j, hS.mem j⟩ := by
    simp only [map_sub, map_sum, map_smul]
  obtain ⟨u, hu, -⟩ := h.exists_good x (f - ∑ j, p j • ⟨ψ j, hS.mem j⟩) (by
    rw [h1, ← hf, hS.fst_eq, add_sub_cancel_right])
  exact ⟨u, hu, (hS.fst_eq_iff h hu p f).2 hf⟩

theorem HasVectors.exists_weak (hS : P.HasVectors L ψ S) (h : P.Realises D L) {u f : U}
    {p : Fin μ → ℝ} (hf : D u + ∑ j, p j • ψ j = f) :
    ∃ x, P.incl x = P.value u ∧ (S (x, p)).1 = P.value f := by
  obtain ⟨x, hx, -⟩ := h.exists_weak u (f - ∑ j, p j • ⟨ψ j, hS.mem j⟩) (by
    rw [eq_sub_of_add_eq hf]
    simp)
  exact ⟨x, hx, (hS.fst_eq_iff h hx p f).1 hf⟩

theorem isLinearMap_extend (hD : IsLinearMap ℝ fun u : U => D u)
    (hQ : IsLinearMap ℝ fun u : U => Q u) :
    IsLinearMap ℝ fun z : U × (Fin μ → ℝ) => extend D ψ Q M ((z.1 : X), z.2) where
  map_add z w := by
    have h1 : D ((z.1 + w.1 : U) : X) = D z.1 + D w.1 := hD.map_add z.1 w.1
    have h2 : Q ((z.1 + w.1 : U) : X) = Q z.1 + Q w.1 := hQ.map_add z.1 w.1
    simp only [extend, Prod.fst_add, Prod.snd_add, h1, h2, Pi.add_apply, add_smul,
      Finset.sum_add_distrib, Matrix.mulVec_add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)
  map_smul c z := by
    have h1 : D ((c • z.1 : U) : X) = c • D z.1 := hD.map_smul c z.1
    have h2 : Q ((c • z.1 : U) : X) = c • Q z.1 := hQ.map_smul c z.1
    simp only [extend, Prod.smul_fst, Prod.smul_snd, h1, h2, Pi.smul_apply, smul_assoc,
      ← Finset.smul_sum, Matrix.mulVec_smul, ← smul_add]
    rfl

/-- The functions of a border depend on solutions linearly through the last components of an
operator. -/
theorem HasVectors.exists_lastMap (hS : P.HasVectors L ψ S) (h : P.Realises D L)
    (hi : S.IsInvertible) (hQ : IsLinearMap ℝ fun u : U => Q u) (M : Matrix (Fin ν) (Fin μ) ℝ) :
    ∃ A : (Fin ν → ℝ) →L[ℝ] Fin ν → ℝ, ∀ (z : E × (Fin μ → ℝ)) (u : U) (y : Fin ν → ℝ),
      P.incl z.1 = P.value u → S z = (0, y) → Q u + M.mulVec z.2 = A y := by
  let l : (Fin ν → ℝ) →ₗ[ℝ] E × (Fin μ → ℝ) := S.inverse.toLinearMap ∘ₗ LinearMap.inr ℝ F _
  have hl : ∀ y, S (l y) = (0, y) := fun y => hi.self_apply_inverse (0, y)
  have hgood : ∀ y, (LinearMap.fst ℝ E (Fin μ → ℝ) ∘ₗ l) y ∈ P.good := fun y => by
    obtain ⟨u, hu, -⟩ := hS.exists_good h (x := (l y).1) (p := (l y).2) (f := 0)
      ((congrArg Prod.fst (hl y)).trans (map_zero _).symm)
    exact ⟨u, hu.symm⟩
  refine ⟨LinearMap.toContinuousLinearMap (IsLinearMap.mk' _ hQ ∘ₗ P.toSection ∘ₗ
    (LinearMap.fst ℝ E (Fin μ → ℝ) ∘ₗ l).codRestrict _ hgood +
      M.mulVecLin ∘ₗ LinearMap.snd ℝ E (Fin μ → ℝ) ∘ₗ l), fun z u y hu hz => ?_⟩
  obtain rfl : l y = z := hi.injective ((hl y).trans hz.symm)
  have h1 : P.toSection ⟨(l y).1, hgood y⟩ = u := toSection_eq hu
  exact (congrArg (fun v : U => Q v + M.mulVec (l y).2) h1).symm

/-- The equations extended by a border have unique solutions if an operator reads it. -/
theorem Reads.isUniquelySolvable (hS : P.Reads L ψ Q M S) (h : P.Realises D L)
    (hQ : IsLinearMap ℝ fun u : U => Q u) : IsUniquelySolvable D U U ψ Q M := by
  obtain ⟨A, hA, hAQ⟩ := hS.exists_lastMap
  let B := A.toContinuousLinearEquivOfDetNeZero hA.ne'
  have hlin := isLinearMap_extend (ψ := ψ) (M := M) h.isLinearMap hQ
  have hinj : ∀ z : U × (Fin μ → ℝ), extend D ψ Q M ((z.1 : X), z.2) = 0 → z = 0 := fun z hz => by
    obtain ⟨x, hx, hx'⟩ := hS.exists_weak h (u := z.1) (f := 0) (congrArg Prod.fst hz)
    have h1 : S (x, z.2) = (0, (S (x, z.2)).2) := Prod.ext (hx'.trans (map_zero _)) rfl
    have h2 : B (S (x, z.2)).2 = 0 := (hAQ (x, z.2) z.1 _ hx h1).symm.trans (congrArg Prod.snd hz)
    rw [B.map_eq_zero_iff.1 h2] at h1
    obtain ⟨rfl, h3⟩ := Prod.mk_eq_zero.1 (hS.isInvertible.injective (h1.trans (map_zero S).symm))
    exact Prod.ext (P.value_injective (hx.symm.trans ((map_zero _).trans (map_zero _).symm))) h3
  refine ⟨hS.mem, hQ, fun f hf y => ?_⟩
  obtain ⟨x, hx⟩ := hS.isInvertible.surjective (P.value ⟨f, hf⟩, 0)
  obtain ⟨u, hu, hu'⟩ := hS.exists_good h (x := x.1) (p := x.2) (congrArg Prod.fst hx)
  obtain ⟨k, hk⟩ := hS.isInvertible.surjective (0, B.symm (y - (Q u + M.mulVec x.2)))
  obtain ⟨v, hv, hv'⟩ := hS.exists_good h (x := k.1) (p := k.2) (f := 0)
    ((congrArg Prod.fst hk).trans (map_zero _).symm)
  have h1 : extend D ψ Q M (((u + v : U) : X), x.2 + k.2) = (f, y) := by
    refine (hlin.map_add (u, x.2) (v, k.2)).trans (Prod.ext ?_ ?_)
    · exact (congrArg₂ (· + ·) hu' hv').trans (add_zero f)
    · have h2 : Q v + M.mulVec k.2 = y - (Q u + M.mulVec x.2) :=
        (hAQ k v _ hv hk).trans (B.apply_symm_apply _)
      exact (congrArg (Q u + M.mulVec x.2 + ·) h2).trans (add_sub_cancel _ _)
  refine ⟨(((u + v : U) : X), x.2 + k.2), ⟨(u + v).2, h1⟩, ?_⟩
  rintro ⟨w, r⟩ ⟨hw, hwr⟩
  have h2 := sub_eq_zero.1 (hinj ((⟨w, hw⟩, r) - (u + v, x.2 + k.2)) ((hlin.map_sub _ _).trans
    (sub_eq_zero.2 (hwr.trans h1.symm))))
  exact congrArg (fun z : U × (Fin μ → ℝ) => ((z.1 : X), z.2)) h2

/-- Operators whose last components are the functions of a border on given solutions. -/
theorem Realises.exists_exact (h : P.Realises D L) [FiniteDimensional ℝ L.ker]
    (hψ : ∀ j, ψ j ∈ U) (hQ : IsLinearMap ℝ fun u : U => Q u) (M : Matrix (Fin ν) (Fin μ) ℝ)
    (V : Submodule ℝ U) [FiniteDimensional ℝ V] :
    ∃ S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ),
      (∀ x p, (S (x, p)).1 = L x + ∑ j, p j • P.value ⟨ψ j, hψ j⟩) ∧
        ∀ (x : E) (u f : U) (p : Fin μ → ℝ), P.incl x = P.value u → f ∈ V → D u = f →
          (S (x, p)).2 = Q u + M.mulVec p := by
  set K : Submodule ℝ E := (V.map P.value).comap L.toLinearMap with hK
  have hgood : ∀ x ∈ K, x ∈ P.good := by
    rintro x ⟨f, -, hf⟩
    obtain ⟨u, hu, -⟩ := h.exists_good x f hf.symm
    exact ⟨u, hu.symm⟩
  have hfin : FiniteDimensional ℝ K := inferInstance
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) K
  let l : K →ₗ[ℝ] Fin ν → ℝ := IsLinearMap.mk' _ hQ ∘ₗ P.toSection ∘ₗ Submodule.inclusion hgood
  let l' : E →L[ℝ] Fin ν → ℝ := LinearMap.toContinuousLinearMap l ∘L π
  refine ⟨FloerAnalysis.Orientation.bordered L (fun j => P.value ⟨ψ j, hψ j⟩)
    (fun i => .proj i ∘L l') M, fun x p => by simp [FloerAnalysis.Orientation.bordered_apply],
    fun x u f p hx hf hu => ?_⟩
  have hxK : x ∈ K := ⟨f, hf, ((h.eq_iff hx f).1 hu).symm⟩
  rw [FloerAnalysis.Orientation.bordered_apply]
  refine congrArg (· + M.mulVec p) ?_
  change l (π x) = Q u
  rw [show π x = ⟨x, hxK⟩ from hπ ⟨x, hxK⟩]
  exact congrArg (fun v : U => Q v) (toSection_eq hx)

/-- The relative sign of operators which only differ in last components. -/
theorem relSign_eq_sign_det {G W : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S S' : G →L[ℝ] F × W}
    (hS : S.IsInvertible) (hS' : S'.IsInvertible) (h1 : ∀ x, (S' x).1 = (S x).1) {C : W →L[ℝ] W}
    (hC : ∀ x y, S x = (0, y) → (S' x).2 = C y) : relSign S S' = SignType.sign C.det := by
  let A : G →ₗ[ℝ] W := LinearMap.snd ℝ F W ∘ₗ (S' - S).toLinearMap
  let B : W →ₗ[ℝ] G := S.inverse.toLinearMap ∘ₗ LinearMap.inr ℝ F W
  have hBA : (S.inverse ∘L (S' - S)).toLinearMap = B ∘ₗ A := LinearMap.ext fun x =>
    congrArg S.inverse (Prod.ext ((congrArg (· - (S x).1) (h1 x)).trans (sub_self _)) rfl)
  have hr : S.inverse ∘L (S' - S) ∈ finiteRank G G := by
    rw [mem_finiteRank_iff, hBA]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range A B)
  have hAB : LinearMap.id + A ∘ₗ B = C.toLinearMap := LinearMap.ext fun y => by
    have h2 : S (B y) = (0, y) := hS.self_apply_inverse (0, y)
    have h3 : A (B y) = (S' (B y)).2 - (S (B y)).2 := rfl
    rw [LinearMap.add_apply, LinearMap.comp_apply, h3, hC _ _ h2, h2]
    exact add_sub_cancel y (C y)
  rw [relSign, signOneAdd_of_finiteRank hr (isInvertible_id_add hS hS'), hBA, detOneAdd_comp, hAB,
    ContinuousLinearMap.det]

/-- Borders with unique solutions are read by operators whose last components are the functions of
the border, also for further right-hand sides. -/
theorem Realises.exists_reads [CompleteSpace E] [CompleteSpace F] (h : P.Realises D L)
    (hL : IsFredholm L) (hb : IsUniquelySolvable D U U ψ Q M) (V : Submodule ℝ U)
    [FiniteDimensional ℝ V] (hV : ∀ j, ⟨ψ j, hb.mem j⟩ ∈ V) :
    ∃ S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ), P.Reads L ψ Q M S ∧
      ∀ (x : E) (u f : U) (p : Fin μ → ℝ), P.incl x = P.value u → f ∈ V → D u = f →
        (S (x, p)).2 = Q u + M.mulVec p := by
  have := hL.finite_ker
  obtain ⟨S, h1, h2⟩ := h.exists_exact hb.mem hb.isLinearMap M V
  have hS : P.HasVectors L ψ S := ⟨hb.mem, h1⟩
  have hlast : ∀ (z : E × (Fin μ → ℝ)) (u : U), P.incl z.1 = P.value u → (S z).1 = 0 →
      (S z).2 = Q u + M.mulVec z.2 := fun z u hu hz =>
    h2 z.1 u (-∑ j, z.2 j • ⟨ψ j, hb.mem j⟩) z.2 hu
      (neg_mem (sum_mem fun j _ => V.smul_mem _ (hV j))) (by
        rw [eq_neg_of_add_eq_zero_left
          ((hS.fst_eq_iff h (x := z.1) hu z.2 0).2 (hz.trans (map_zero _).symm))]
        simp)
  have hinj : Function.Injective S := (injective_iff_map_eq_zero _).2 fun z hz => by
    obtain ⟨u, hu, hu'⟩ := hS.exists_good h (x := z.1) (p := z.2) (f := 0)
      ((congrArg Prod.fst hz).trans (map_zero _).symm)
    have h3 : Q u + M.mulVec z.2 = 0 :=
      (hlast z u hu (congrArg Prod.fst hz)).symm.trans (congrArg Prod.snd hz)
    have h4 := (hb.existsUnique 0 U.zero_mem 0).unique (y₁ := ((u : X), z.2)) (y₂ := (0, 0))
      ⟨u.2, Prod.ext hu' h3⟩
      ⟨U.zero_mem, (isLinearMap_extend h.isLinearMap hb.isLinearMap).map_zero⟩
    obtain ⟨h5, h6⟩ := Prod.mk_inj.1 h4
    rw [show u = 0 from Subtype.ext h5, map_zero] at hu
    exact Prod.ext (P.incl_injective (hu.trans (map_zero _).symm)) h6
  have hclosed : IsClosed ((ContinuousLinearMap.fst ℝ F (Fin ν → ℝ) ∘L S).range : Set F) := by
    have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
    have : IsClosed (L.range : Set F) := hL.isClosed_range
    have h1 : L.range ≤ (ContinuousLinearMap.fst ℝ F (Fin ν → ℝ) ∘L S).range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), (hS.fst_eq x 0).trans (by simp)⟩
    have h2 := Submodule.comap_map_mkQ L.range (ContinuousLinearMap.fst ℝ F (Fin ν → ℝ) ∘L S).range
    rw [sup_eq_right.2 h1] at h2
    have h3 : IsClosed ((Submodule.map L.range.mkQ
        (ContinuousLinearMap.fst ℝ F (Fin ν → ℝ) ∘L S).range : Submodule ℝ (F ⧸ L.range)) :
          Set (F ⧸ L.range)) := Submodule.closed_of_finiteDimensional _
    rw [← h2]
    exact h3.preimage (continuous_quot_mk : Continuous L.range.mkQ)
  have hsurj : Function.Surjective S := fun w => by
    obtain ⟨x, hx⟩ : ∃ x, (S x).1 = w.1 := by
      refine (hclosed.closure_subset_iff.2 ?_) (P.denseRange_value w.1)
      rintro _ ⟨f, rfl⟩
      obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, -⟩ := hb.existsUnique f f.2 0
      obtain ⟨x, -, hx'⟩ := hS.exists_weak h (u := ⟨u, hu⟩) (congrArg Prod.fst hup)
      exact ⟨(x, p), hx'⟩
    obtain ⟨⟨u, p⟩, ⟨hu, hup⟩, -⟩ := hb.existsUnique 0 U.zero_mem (w.2 - (S x).2)
    obtain ⟨y, hy, hy'⟩ := hS.exists_weak h (u := ⟨u, hu⟩) (f := 0) (congrArg Prod.fst hup)
    have h3 := hlast (y, p) ⟨u, hu⟩ hy (hy'.trans (map_zero _))
    refine ⟨x + (y, p), Prod.ext ?_ ?_⟩
    · rw [map_add, Prod.fst_add, hy', map_zero, add_zero, hx]
    · rw [map_add, Prod.snd_add, h3]
      exact (congrArg ((S x).2 + ·) (congrArg Prod.snd hup)).trans (add_sub_cancel _ _)
  refine ⟨S, ⟨hS, ⟨.ofBijective S (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩, .id ℝ _, ?_, fun z u y hu hz => ?_⟩, h2⟩
  · simp [ContinuousLinearMap.det]
  · exact (hlast z u hu (congrArg Prod.fst hz)).symm.trans (congrArg Prod.snd hz)

variable {ψ' : Fin μ → X} {Q' : X → Fin ν → ℝ} {M' : Matrix (Fin ν) (Fin μ) ℝ}
  {S' : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)}

/-- Operators with vectors differ by an operator of finite rank. -/
theorem HasVectors.sub_mem (hS : P.HasVectors L ψ S) (hS' : P.HasVectors L ψ' S') :
    S' - S ∈ approximable (E × (Fin μ → ℝ)) (F × (Fin ν → ℝ)) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  have h1 : .fst ℝ F (Fin ν → ℝ) ∘L (S' - S) = (.fst ℝ F (Fin ν → ℝ) ∘L (S' - S) ∘L
      .inr ℝ E (Fin μ → ℝ)) ∘L .snd ℝ E (Fin μ → ℝ) := ContinuousLinearMap.ext fun x => by
    change (S' (x.1, x.2)).1 - (S (x.1, x.2)).1 = (S' (0, x.2)).1 - (S (0, x.2)).1
    rw [hS.fst_eq, hS'.fst_eq, hS.fst_eq, hS'.fst_eq]
    simp
  rw [h1]
  exact mem_approximable_comp (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) _

/-- Operators which read one border have relative sign `1`. -/
theorem Reads.relSign_eq_one (h : P.Realises D L) (hS : P.Reads L ψ Q M S)
    (hS' : P.Reads L ψ Q M S') : relSign S S' = 1 := by
  obtain ⟨A, hA, hAQ⟩ := hS.exists_lastMap
  obtain ⟨A', hA', hAQ'⟩ := hS'.exists_lastMap
  have h1 : ∀ x, (S' x).1 = (S x).1 := fun x =>
    (hS'.fst_eq x.1 x.2).trans (hS.fst_eq x.1 x.2).symm
  let C : (Fin ν → ℝ) →L[ℝ] Fin ν → ℝ :=
    .snd ℝ F (Fin ν → ℝ) ∘L S' ∘L S.inverse ∘L .inr ℝ F (Fin ν → ℝ)
  have hC : ∀ x y, S x = (0, y) → (S' x).2 = C y := fun x y hx => by
    change _ = (S' (S.inverse (0, y))).2
    rw [← hx, hS.isInvertible.inverse_apply_self]
  have h2 : A = A' ∘L C := ContinuousLinearMap.ext fun y => by
    obtain ⟨x, hx⟩ := hS.isInvertible.surjective (0, y)
    obtain ⟨u, hu, -⟩ := hS.exists_good h (x := x.1) (p := x.2) (f := 0)
      ((congrArg Prod.fst hx).trans (map_zero _).symm)
    have h3 : (S x).1 = 0 := congrArg Prod.fst hx
    exact (hAQ x u y hu hx).symm.trans (hAQ' x u (C y) hu
      (Prod.ext ((h1 x).trans h3) (hC x y hx)))
  have h3 : A.det = A'.det * C.det := by
    rw [h2]
    exact LinearMap.det_comp _ _
  rw [relSign_eq_sign_det hS.isInvertible hS'.isInvertible h1 hC,
    sign_pos (pos_of_mul_pos_right (h3 ▸ hA) hA'.le)]
  rfl

open SingularInstanton.Border (solve compMatrix) in
private theorem relSign_eq_of_exact (h : P.Realises D L) (hS : P.Reads L ψ Q M S)
    (hS' : P.Reads L ψ' Q' M' S') (hb : IsUniquelySolvable D U U ψ' Q' M') {V : Submodule ℝ U}
    (hV : ∀ j, ⟨ψ j, hS.mem j⟩ ∈ V) (hV' : ∀ j, ⟨ψ' j, hS'.mem j⟩ ∈ V)
    (he : ∀ (x : E) (u f : U) (p : Fin μ → ℝ), P.incl x = P.value u → f ∈ V → D u = f →
      (S (x, p)).2 = Q u + M.mulVec p)
    (he' : ∀ (x : E) (u f : U) (p : Fin μ → ℝ), P.incl x = P.value u → f ∈ V → D u = f →
      (S' (x, p)).2 = Q' u + M'.mulVec p) :
    (SignType.sign (compMatrix D U ψ ψ' Q Q' M M').det : ℤ) = relSign S' S := by
  let A : E × (Fin μ → ℝ) →ₗ[ℝ] (Fin μ → ℝ) × (Fin ν → ℝ) :=
    (LinearMap.snd ℝ E (Fin μ → ℝ)).prod (LinearMap.snd ℝ F (Fin ν → ℝ) ∘ₗ (S - S').toLinearMap)
  let B : (Fin μ → ℝ) × (Fin ν → ℝ) →ₗ[ℝ] F × (Fin ν → ℝ) :=
    (LinearMap.fst ℝ F (Fin ν → ℝ) ∘ₗ (S - S').toLinearMap ∘ₗ LinearMap.inr ℝ E (Fin μ → ℝ)).prodMap
      LinearMap.id
  let C : (Fin μ → ℝ) × (Fin ν → ℝ) →ₗ[ℝ] E × (Fin μ → ℝ) := S'.inverse.toLinearMap ∘ₗ B
  have hAB : ∀ x, S x - S' x = B (A x) := fun x => by
    refine Prod.ext ?_ rfl
    change (S x).1 - (S' x).1 = (S (0, x.2)).1 - (S' (0, x.2)).1
    rw [hS.fst_eq x.1, hS'.fst_eq x.1, hS.fst_eq, hS'.fst_eq]
    simp
  have hCA : (S'.inverse ∘L (S - S')).toLinearMap = C ∘ₗ A := LinearMap.ext fun x =>
    congrArg S'.inverse (hAB x)
  have hr : S'.inverse ∘L (S - S') ∈ finiteRank (E × (Fin μ → ℝ)) (E × (Fin μ → ℝ)) := by
    rw [mem_finiteRank_iff, hCA]
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range A C)
  rw [relSign, signOneAdd_of_finiteRank hr
      (isInvertible_id_add hS'.isInvertible hS.isInvertible), hCA, detOneAdd_comp,
    ← LinearMap.det_toMatrix ((Pi.basisFun ℝ (Fin μ)).prod (Pi.basisFun ℝ (Fin ν)))]
  congr 3
  ext l k
  obtain ⟨f, y, hf, hcol, hB⟩ : ∃ (f : U) (y : Fin ν → ℝ), f ∈ V ∧
      Sum.elim (fun j => (ψ j - ψ' j, (0 : Fin ν → ℝ)))
        (fun i => ((0 : X), Pi.single i (1 : ℝ))) k = ((f : X), y) ∧
      B (((Pi.basisFun ℝ (Fin μ)).prod (Pi.basisFun ℝ (Fin ν))) k) = (P.value f, y) := by
    rcases k with j | i
    · refine ⟨⟨ψ j, hS.mem j⟩ - ⟨ψ' j, hS'.mem j⟩, 0, sub_mem (hV j) (hV' j), rfl, ?_⟩
      refine Prod.ext ?_ (by simp [B])
      change (S (0, _)).1 - (S' (0, _)).1 = _
      rw [hS.fst_eq, hS'.fst_eq]
      simp [Pi.single_apply]
    · refine ⟨0, Pi.single i 1, zero_mem V, rfl, ?_⟩
      simp [B, Prod.mk_zero_zero]
  set z := C (((Pi.basisFun ℝ (Fin μ)).prod (Pi.basisFun ℝ (Fin ν))) k) with hz
  have hSz : S' z = (P.value f, y) := by
    rw [hz, ← hB]
    exact hS'.isInvertible.self_apply_inverse _
  obtain ⟨u, hu, hu'⟩ := hS'.exists_good h (x := z.1) (p := z.2) (congrArg Prod.fst hSz)
  have hg : D u = (f - ∑ j, z.2 j • ⟨ψ' j, hS'.mem j⟩ : U) := by
    rw [eq_sub_of_add_eq hu']
    simp
  have hgV : f - ∑ j, z.2 j • ⟨ψ' j, hS'.mem j⟩ ∈ V :=
    sub_mem hf (sum_mem fun j _ => V.smul_mem _ (hV' j))
  have h1 := he z.1 u _ z.2 hu hgV hg
  have h2 := he' z.1 u _ z.2 hu hgV hg
  have hsol : solve D U ψ' Q' M' ((f : X), y) = ((u : X), z.2) :=
    SingularInstanton.Border.solve_eq (hb.existsUnique f f.2 y) ⟨u.2, Prod.ext hu'
      (h2.symm.trans (congrArg Prod.snd hSz))⟩
  have hA : A z = (z.2, Q u - Q' u + (M - M').mulVec z.2) := Prod.ext rfl (by
    change (S z).2 - (S' z).2 = _
    rw [show S z = S (z.1, z.2) from rfl, h1, show S' z = S' (z.1, z.2) from rfl, h2,
      Matrix.sub_mulVec, add_sub_add_comm])
  rw [compMatrix, Matrix.of_apply, hcol, hsol, LinearMap.toMatrix_apply, LinearMap.add_apply,
    LinearMap.comp_apply, ← hz, hA, LinearMap.id_apply, map_add, Finsupp.add_apply,
    Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  rcases l with l | l <;> simp [eq_comm]

open SingularInstanton.Border (compMatrix) in
/-- **The relative sign of borders** with the same numbers of vectors and functions is the one of
the operators. -/
theorem Reads.sign_det_eq_relSign [CompleteSpace E] [CompleteSpace F] (h : P.Realises D L)
    (hL : IsFredholm L) (hS : P.Reads L ψ Q M S) (hS' : P.Reads L ψ' Q' M' S')
    (hb : IsUniquelySolvable D U U ψ Q M) (hb' : IsUniquelySolvable D U U ψ' Q' M') :
    (SignType.sign (compMatrix D U ψ ψ' Q Q' M M').det : ℤ) = relSign S S' := by
  let V : Submodule ℝ U := Submodule.span ℝ (range (fun j => (⟨ψ j, hb.mem j⟩ : U)) ∪
    range fun j => (⟨ψ' j, hb'.mem j⟩ : U))
  have : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((finite_range _).union (finite_range _))
  have hV : ∀ j, ⟨ψ j, hb.mem j⟩ ∈ V := fun j => Submodule.subset_span (.inl ⟨j, rfl⟩)
  have hV' : ∀ j, ⟨ψ' j, hb'.mem j⟩ ∈ V := fun j => Submodule.subset_span (.inr ⟨j, rfl⟩)
  obtain ⟨T, h1, h2⟩ := h.exists_reads hL hb V hV
  obtain ⟨T', h1', h2'⟩ := h.exists_reads hL hb' V hV'
  rw [relSign_eq_of_exact h h1 h1' hb' hV hV' h2 h2', relSign_comm h1'.isInvertible h1.isInvertible
      (h1'.toHasVectors.sub_mem h1.toHasVectors),
    ← relSign_mul_relSign hS.isInvertible h1.isInvertible hS'.isInvertible
      (hS.toHasVectors.sub_mem h1.toHasVectors) (h1.toHasVectors.sub_mem hS'.toHasVectors),
    ← relSign_mul_relSign h1.isInvertible h1'.isInvertible hS'.isInvertible
      (h1.toHasVectors.sub_mem h1'.toHasVectors) (h1'.toHasVectors.sub_mem hS'.toHasVectors),
    hS.relSign_eq_one h h1, h1'.relSign_eq_one h hS', one_mul, mul_one]

/-- **Framings exist** if the operator is Fredholm and the test forms separate the sections. -/
theorem Realises.exists_isFraming (h : P.Realises D L) (hL : IsFredholm L) {Q₀ : Set (X → ℝ)}
    (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0) :
    ∃ b : Border X X, b.IsFraming D U U Q₀ := by
  set U' : Submodule ℝ X := (U.comap (h.isLinearMap.mk' _)).map U.subtype with hU'
  have hmem : ∀ u, u ∈ U' ↔ u ∈ U ∧ D u ∈ U := fun u =>
    ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩, fun hu => ⟨⟨u, hu.1⟩, hu.2, rfl⟩⟩
  have hle : ∀ u ∈ U', u ∈ U := fun u hu => ((hmem u).1 hu).1
  have hD : IsLinearMap ℝ fun u : U' => D u :=
    ⟨fun u v => h.isLinearMap.map_add ⟨u, hle u u.2⟩ ⟨v, hle v v.2⟩,
      fun c u => h.isLinearMap.map_smul c ⟨u, hle u u.2⟩⟩
  have hker : ∃ K : Submodule ℝ X, FiniteDimensional ℝ K ∧ ∀ u ∈ U', D u = 0 → u ∈ K := by
    have := hL.finite_ker
    have hg : L.ker ≤ P.good := fun x hx => by
      obtain ⟨u, hu, -⟩ := h.exists_good x 0 ((LinearMap.mem_ker.1 hx).trans (map_zero _).symm)
      exact ⟨u, hu.symm⟩
    refine ⟨LinearMap.range (U.subtype ∘ₗ P.toSection ∘ₗ Submodule.inclusion hg), inferInstance,
      fun u hu hu' => ?_⟩
    obtain ⟨x, hx, hx'⟩ := h.exists_weak ⟨u, hle u hu⟩ 0 hu'
    exact ⟨⟨x, hx'.trans (map_zero _)⟩, congrArg Subtype.val (toSection_eq hx)⟩
  have hcoker : ∃ V : Submodule ℝ X, FiniteDimensional ℝ V ∧ V ≤ U ∧
      ∀ f ∈ U, ∃ u ∈ U', f - D u ∈ V := by
    have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
    have : IsClosed (L.range : Set F) := hL.isClosed_range
    have hd : DenseRange (L.range.mkQ ∘ₗ P.value) :=
      (Submodule.Quotient.mk_surjective L.range).denseRange.comp P.denseRange_value
        continuous_quot_mk
    have hc := (LinearMap.range (L.range.mkQ ∘ₗ P.value)).closed_of_finiteDimensional
    have hs : LinearMap.range (L.range.mkQ ∘ₗ P.value) = ⊤ := eq_top_iff.2 fun z _ =>
      (hc.closure_subset_iff.2 le_rfl) (by simpa [LinearMap.coe_range] using hd z)
    obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective _ hs
    refine ⟨LinearMap.range (U.subtype ∘ₗ g), inferInstance, ?_, fun f hf => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact (g z).2
    · set v := g (L.range.mkQ (P.value ⟨f, hf⟩)) with hv
      have h1 : L.range.mkQ (P.value v) = L.range.mkQ (P.value ⟨f, hf⟩) := LinearMap.congr_fun hg _
      obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 h1.symm
      obtain ⟨u, -, hu⟩ := h.exists_good x (⟨f, hf⟩ - v) (by rw [map_sub]; exact hx)
      refine ⟨u, (hmem u).2 ⟨u.2, hu ▸ (⟨f, hf⟩ - v).2⟩, L.range.mkQ (P.value ⟨f, hf⟩), ?_⟩
      rw [hu]
      exact (sub_sub_cancel f (v : X)).symm
  obtain ⟨b, hb⟩ := FarTopology.InstantonClosed.Cylinder.exists_isFraming (U0 := U') (T0 := U)
    (Q0 := Q₀) hD (fun u hu => ((hmem u).1 hu).2) hker hcoker
    (fun q hq => ⟨fun u v => (hQ q hq).map_add ⟨u, hle u u.2⟩ ⟨v, hle v v.2⟩,
      fun c u => (hQ q hq).map_smul c ⟨u, hle u u.2⟩⟩) fun u hu => hsep u (hle u hu)
  refine ⟨b, hb.1, hb.2.1, fun u hu v hv => funext fun i => ?_, fun c u hu => funext fun i => ?_,
    fun f hf y => ?_⟩
  · exact (hQ _ (hb.2.1 i)).map_add ⟨u, hu⟩ ⟨v, hv⟩
  · exact (hQ _ (hb.2.1 i)).map_smul c ⟨u, hu⟩
  · obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := hb.2.2.2.2 f hf y
    refine ⟨x, ⟨hle _ hx, hx'⟩, fun z hz => hu z ⟨(hmem _).2 ⟨hz.1, ?_⟩, hz.2⟩⟩
    have h1 : D z.1 + ∑ j, z.2 j • b.ψ j = f := congrArg Prod.fst hz.2
    rw [eq_sub_of_add_eq h1]
    exact sub_mem hf (sum_mem fun j _ => U.smul_mem _ (hb.1 j))

end WeakSpaces

end FurtherProofs.InstantonKnot
