import Canon.Lemmas.FurtherTheory.StolzTeichner.DomainMap

/-!
# Morphisms into open pieces of the super Euclidean plane

The product of the superdomain `V^{p|q}` with the super Euclidean plane is the superdomain
`(V × ℂ)^{p+2|q+1}`, and so are its open subsets `D`.

## Main definitions

* `FurtherTheory.CSManifold.planeDomain q D`: the open piece over `D`.
* `FurtherTheory.CSManifold.planeProj q hD`: its projection to the parameters.
* `FurtherTheory.CSManifold.zCoord`, `zbarCoord`: its coordinates `z` and `z̄`.

## Main results

* `FurtherTheory.CSManifold.existsUnique_hom_planeDomain`: morphisms into an open piece.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

open Supermanifold (openImage)

section

variable {M : CSManifold.{u}}

theorem HasValue.add {U : Opens M.space} {a b : M.functions U} {x : M.space} (hx : x ∈ U) {c d : ℂ}
    (ha : M.HasValue a x c) (hb : M.HasValue b x d) : M.HasValue (a + b) x (c + d) := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx] at ha hb ⊢
  rw [map_add, map_add, ha, hb]

theorem HasValue.sub {U : Opens M.space} {a b : M.functions U} {x : M.space} (hx : x ∈ U) {c d : ℂ}
    (ha : M.HasValue a x c) (hb : M.HasValue b x d) : M.HasValue (a - b) x (c - d) := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx] at ha hb ⊢
  rw [map_sub, map_sub, ha, hb]

theorem HasValue.smul {U : Opens M.space} {a : M.functions U} {x : M.space} (hx : x ∈ U) {c : ℂ}
    (ha : M.HasValue a x c) (r : ℂ) : M.HasValue (r • a) x (r * c) := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx] at ha ⊢
  rw [map_smul, map_smul, ha, smul_eq_mul]

end

variable (p : ℕ)

/-- The points of `ℝ^(p+2)` as pairs of a point of `ℝ^p` and a complex number. -/
def splitPlane : EuclideanSpace ℝ (Fin (p + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin p) × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (WithLp.toLp 2 fun i => x (Fin.castAdd 2 i),
        ⟨x (Fin.natAdd p 0), x (Fin.natAdd p 1)⟩)
      invFun := fun y => WithLp.toLp 2 (Fin.append y.1 ![y.2.re, y.2.im])
      map_add' := fun x y => rfl
      map_smul' := fun c x => Prod.ext rfl (by apply Complex.ext <;> simp)
      left_inv := fun x => by
        ext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp
        · fin_cases j <;> simp
      right_inv := fun y => by
        ext <;> simp }

variable {p} {q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The open set of `ℝ^(p+2)` given by an open set of pairs. -/
def joinOpens (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) : Opens (EuclideanSpace ℝ (Fin (p + 2))) :=
  ⟨splitPlane p ⁻¹' D, D.2.preimage (splitPlane p).continuous⟩

theorem joinOpens_mono {U D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)} (h : U ≤ D) :
    joinOpens U ≤ joinOpens D :=
  fun _ hx => h hx

/-- The open piece of `ℝ^{p|q} × 𝔼^{2|1}` over the open set `D` of pairs. -/
abbrev planeDomain (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) : CSManifold.{0} :=
  superDomain (p + 2) (q + 1) (joinOpens D)

/-- The linear map that sends each odd coordinate to the one of the same number. -/
def oddInclusion (q : ℕ) : (Fin q → ℂ) →ₗ[ℂ] Fin (q + 1) → ℂ :=
  Fintype.linearCombination ℂ fun j => Pi.single j.castSucc 1

variable {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}

/-- The projection to the parameters. -/
def planeProj (q : ℕ) (hD : ∀ x ∈ D, x.1 ∈ V) : Hom (planeDomain q D) (superDomain p q V) :=
  domainMap (oddInclusion q) ⟨fun x => ⟨(splitPlane p x.1).1, hD _ x.2⟩, by fun_prop⟩
    ((splitPlane p).contDiff.fst.comp_contMDiff contMDiff_subtype_val)

theorem planeProj_evenCoord (hD : ∀ x ∈ D, x.1 ∈ V) (i : Fin p) :
    (planeProj q hD).onGlobal (evenCoord i) = evenCoord (i.castAdd 2) :=
  Subtype.ext (funext fun _ => AlgHom.commutes (ExteriorAlgebra.map _) _)

theorem planeProj_oddCoord (hD : ∀ x ∈ D, x.1 ∈ V) (j : Fin q) :
    (planeProj q hD).onGlobal (oddCoord j) = oddCoord j.castSucc :=
  Subtype.ext (funext fun _ => (ExteriorAlgebra.map_apply_ι _ _).trans
    (congrArg _ (by simp [oddInclusion, Fintype.linearCombination_apply_single])))

/-- The coordinate `z` of a plane domain. -/
def zCoord (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) : (planeDomain q D).functions ⊤ :=
  evenCoord (Fin.natAdd p 0) + Complex.I • evenCoord (Fin.natAdd p 1)

/-- The coordinate `z̄` of a plane domain. -/
def zbarCoord (q : ℕ) (D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)) : (planeDomain q D).functions ⊤ :=
  evenCoord (Fin.natAdd p 0) - Complex.I • evenCoord (Fin.natAdd p 1)

theorem evenCoord_re : (evenCoord (Fin.natAdd p 0) : (planeDomain q D).functions ⊤) =
    (2⁻¹ : ℂ) • (zCoord q D + zbarCoord q D) := by
  rw [zCoord, zbarCoord, add_add_sub_cancel, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

theorem evenCoord_im : (evenCoord (Fin.natAdd p 1) : (planeDomain q D).functions ⊤) =
    (2 * Complex.I)⁻¹ • (zCoord q D - zbarCoord q D) := by
  rw [zCoord, zbarCoord, add_sub_sub_cancel, ← two_smul ℂ, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]

variable {T : CSManifold.{0}}

/-- Morphisms into a plane domain are given by a morphism to the parameters and three functions, the
coordinates `z`, `z̄` and `θ`. -/
theorem existsUnique_hom_planeDomain (hD : ∀ x ∈ D, x.1 ∈ V) (f : Hom T (superDomain p q V))
    {z zbar θ : T.functions ⊤} (hz : (T.functions ⊤).parity z = z)
    (hzbar : (T.functions ⊤).parity zbar = zbar) (hθ : (T.functions ⊤).parity θ = -θ)
    (h : ∀ t, ∃ w, T.HasValue z t w ∧ T.HasValue zbar t (starRingEnd ℂ w) ∧ ((f t).1, w) ∈ D) :
    ∃! g : Hom T (planeDomain q D), (planeProj q hD).comp g = f ∧ g.onGlobal (zCoord q D) = z ∧
      g.onGlobal (zbarCoord q D) = zbar ∧ g.onGlobal (oddCoord (Fin.last q)) = θ := by
  let X : Fin (p + 2) → T.functions ⊤ := Fin.append (fun i => f.onGlobal (evenCoord i))
    ![(2⁻¹ : ℂ) • (z + zbar), (2 * Complex.I)⁻¹ • (z - zbar)]
  let Θ : Fin (q + 1) → T.functions ⊤ := Fin.snoc (fun j => f.onGlobal (oddCoord j)) θ
  have hX : ∀ i, (T.functions ⊤).parity (X i) = X i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [X, Fin.append_left]
      exact (f.onGlobal.map_parity _).symm.trans (congrArg _ (parity_evenCoord i))
    · simp only [X, Fin.append_right]
      fin_cases i
      · change (T.functions ⊤).parity ((2⁻¹ : ℂ) • (z + zbar)) = _
        rw [(T.functions ⊤).parity_smul, map_add, hz, hzbar]
        rfl
      · change (T.functions ⊤).parity ((2 * Complex.I)⁻¹ • (z - zbar)) = _
        rw [(T.functions ⊤).parity_smul, map_sub, hz, hzbar]
        rfl
  have hΘ : ∀ j, (T.functions ⊤).parity (Θ j) = -Θ j := fun j => by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Θ, Fin.snoc_last]
      exact hθ
    · simp only [Θ, Fin.snoc_castSucc]
      exact (f.onGlobal.map_parity _).symm.trans
        ((congrArg _ (parity_oddCoord j)).trans (map_neg _ _))
  have hW : ∀ t, ∃ b ∈ joinOpens D, ∀ i, T.HasValue (X i) t ((b i : ℝ) : ℂ) := fun t => by
    obtain ⟨w, hc, hc', hD'⟩ := h t
    refine ⟨(splitPlane p).symm ((f t).1, w), ?_, fun i => ?_⟩
    · change splitPlane p ((splitPlane p).symm _) ∈ D
      rwa [ContinuousLinearEquiv.apply_symm_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [X, Fin.append_left]
      exact (congrArg ((↑) : ℝ → ℂ) (Fin.append_left ((f t).1 : Fin p → ℝ) ![w.re, w.im] i)).symm ▸
        hasValue_onGlobal f i t
    · simp only [X, Fin.append_right]
      have key : ∀ j, (splitPlane p).symm ((f t).1, w) (Fin.natAdd p j) = ![w.re, w.im] j :=
        fun j => Fin.append_right ((f t).1 : Fin p → ℝ) ![w.re, w.im] j
      rw [key]
      revert i
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · change T.HasValue ((2⁻¹ : ℂ) • (z + zbar)) t (w.re : ℂ)
        rw [Complex.re_eq_add_conj, ← inv_mul_eq_div]
        exact (hc.add (U := ⊤) trivial hc').smul (U := ⊤) trivial _
      · change T.HasValue ((2 * Complex.I)⁻¹ • (z - zbar)) t (w.im : ℂ)
        rw [Complex.im_eq_sub_conj, ← inv_mul_eq_div]
        exact (hc.sub (U := ⊤) trivial hc').smul (U := ⊤) trivial _
  refine (existsUnique_congr fun g => ?_).1 (existsUnique_hom T X Θ hX hΘ hW)
  have hp : (planeProj q hD).comp g = f ↔ (∀ i : Fin p, g.onGlobal (evenCoord (i.castAdd 2)) =
      f.onGlobal (evenCoord i)) ∧ ∀ j : Fin q, g.onGlobal (oddCoord j.castSucc) =
        f.onGlobal (oddCoord j) := by
    constructor
    · rintro rfl
      exact ⟨fun i => by rw [Hom.onGlobal_comp, planeProj_evenCoord],
        fun j => by rw [Hom.onGlobal_comp, planeProj_oddCoord]⟩
    · rintro ⟨h₁, h₂⟩
      exact hom_ext (fun i => by rw [Hom.onGlobal_comp, planeProj_evenCoord, h₁])
        fun j => by rw [Hom.onGlobal_comp, planeProj_oddCoord, h₂]
  have hc : (g.onGlobal (evenCoord (Fin.natAdd p 0)) = (2⁻¹ : ℂ) • (z + zbar) ∧
      g.onGlobal (evenCoord (Fin.natAdd p 1)) = (2 * Complex.I)⁻¹ • (z - zbar)) ↔
        g.onGlobal (zCoord q D) = z ∧ g.onGlobal (zbarCoord q D) = zbar := by
    constructor
    · rintro ⟨h₁, h₂⟩
      have hI : Complex.I * (2 * Complex.I)⁻¹ = 2⁻¹ := by
        rw [mul_inv_rev, mul_inv_cancel_left₀ Complex.I_ne_zero]
      rw [zCoord, zbarCoord, map_add, map_sub, map_smul, h₁, h₂, smul_smul, hI]
      constructor <;> module
    · rintro ⟨h₁, h₂⟩
      rw [evenCoord_re, evenCoord_im, map_smul, map_smul, map_add, map_sub, h₁, h₂]
      exact ⟨rfl, rfl⟩
  rw [hp, Fin.forall_fin_add, Fin.forall_fin_two, Fin.forall_fin_succ']
  simp only [X, Θ, Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
  refine (and_congr_left' (and_congr_right' hc)).trans ?_
  tauto

theorem zCoord_apply (x : openImage (⊤ : Opens (joinOpens D))) :
    (zCoord q D).1 x = algebraMap ℂ _ (splitPlane p x.1).2 := by
  refine Eq.trans ?_ (congrArg (algebraMap ℂ (ExteriorAlgebra ℂ (Fin (q + 1) → ℂ)))
    (Complex.re_add_im (splitPlane p x.1).2))
  rw [map_add, mul_comm, ← smul_eq_mul, Algebra.algebraMap_eq_smul_one (_ • _), smul_assoc,
    ← Algebra.algebraMap_eq_smul_one]
  rfl

theorem zbarCoord_apply (x : openImage (⊤ : Opens (joinOpens D))) :
    (zbarCoord q D).1 x = algebraMap ℂ _ (starRingEnd ℂ (splitPlane p x.1).2) := by
  have h : starRingEnd ℂ (splitPlane p x.1).2 =
      ((splitPlane p x.1).2.re : ℂ) - Complex.I • ((splitPlane p x.1).2.im : ℂ) := by
    rw [smul_eq_mul, mul_comm]
    apply Complex.ext <;> simp
  rw [h, map_sub, Algebra.algebraMap_eq_smul_one (_ • _), smul_assoc,
    ← Algebra.algebraMap_eq_smul_one]
  rfl

end FurtherTheory.CSManifold

end
