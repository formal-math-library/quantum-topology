import Canon.Lemmas.FurtherTheory.StolzTeichner.Embedding

/-!
# Hyperplanes in superdomains

The hyperplane of a superdomain on which the last even coordinate vanishes is a superdomain.

## Main definitions

* `FurtherTheory.CSManifold.hyperplane q W`: the inclusion of the hyperplane.

## Main results

* `FurtherTheory.CSManifold.isEmbedding_hyperplane`: it is an embedding.
* `FurtherTheory.CSManifold.existsUnique_hyperplane`: the morphisms into the hyperplane.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CSManifold

open Supermanifold (openImage)

variable (p : ℕ)

/-- The inclusion of `ℝ^p` into `ℝ^(p+1)` as a hyperplane. -/
def snocZero : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (p + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x 0)
      map_add' := fun x y => by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c x => by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp }

/-- The projection of `ℝ^(p+1)` to `ℝ^p` that forgets the last coordinate. -/
def dropLast : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x i.castSucc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable {p}

theorem snocZero_castSucc (x : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    snocZero p x i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) 0 x i

theorem snocZero_last (x : EuclideanSpace ℝ (Fin p)) : snocZero p x (Fin.last p) = 0 :=
  Fin.snoc_last (α := fun _ => ℝ) 0 x

theorem dropLast_snocZero (x : EuclideanSpace ℝ (Fin p)) : dropLast p (snocZero p x) = x := by
  ext i
  exact snocZero_castSucc x i

theorem snocZero_dropLast {x : EuclideanSpace ℝ (Fin (p + 1))} (h : x (Fin.last p) = 0) :
    snocZero p (dropLast p x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snocZero_last, h]
  · exact snocZero_castSucc _ i

/-- The part of an open set on the hyperplane. -/
def hyperOpens (W : Opens (EuclideanSpace ℝ (Fin (p + 1)))) : Opens (EuclideanSpace ℝ (Fin p)) :=
  ⟨snocZero p ⁻¹' W, W.2.preimage (snocZero p).continuous⟩

variable (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin (p + 1))))

/-- The inclusion of the hyperplane of a superdomain on which the last even coordinate vanishes. -/
def hyperplane : Hom (superDomain p q (hyperOpens W)) (superDomain (p + 1) q W) :=
  domainMap .id ⟨fun x => ⟨snocZero p x.1, x.2⟩,
    ((snocZero p).continuous.comp continuous_subtype_val).subtype_mk _⟩
    ((snocZero p).contDiff.comp_contMDiff contMDiff_subtype_val)

variable {q W}

theorem hyperplane_oddCoord (j : Fin q) : (hyperplane q W).onGlobal (oddCoord j) = oddCoord j :=
  Subtype.ext (funext fun _ => ExteriorAlgebra.map_apply_ι _ _)

theorem hyperplane_castSucc (i : Fin p) :
    (hyperplane q W).onGlobal (evenCoord i.castSucc) = evenCoord i :=
  Subtype.ext (funext fun x => (AlgHom.commutes (ExteriorAlgebra.map _) _).trans
    (congrArg (fun r : ℝ => algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ)) r)
      (snocZero_castSucc x.1 i)))

theorem hyperplane_last : (hyperplane q W).onGlobal (evenCoord (Fin.last p)) = 0 :=
  Subtype.ext (funext fun x => (AlgHom.commutes (ExteriorAlgebra.map _) _).trans
    ((congrArg (fun r : ℝ => algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ)) r)
      (snocZero_last x.1)).trans (by rw [Complex.ofReal_zero, map_zero]; rfl)))

theorem range_hyperplane : range (hyperplane q W) = {x : W | x.1 (Fin.last p) = 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact snocZero_last y.1
  · intro h
    have e := snocZero_dropLast h
    exact ⟨⟨dropLast p x.1, (e.symm ▸ x.2 : snocZero p (dropLast p x.1) ∈ W)⟩, Subtype.ext e⟩

theorem isEmbedding_hyperplane : (hyperplane q W).IsEmbedding := by
  have h : Topology.IsEmbedding (snocZero p) := Function.LeftInverse.isEmbedding dropLast_snocZero
    (dropLast p).continuous (snocZero p).continuous
  refine ⟨.of_comp (hyperplane q W).toContinuousMap.continuous continuous_subtype_val
    (h.comp .subtypeVal), fun V b x hx => ?_⟩
  let W' : Opens W := ⟨{y | dropLast p y.1 ∈ openImage V},
    (openImage V).2.preimage ((dropLast p).continuous.comp continuous_subtype_val)⟩
  have hW' : ∀ y : hyperOpens W, hyperplane q W y ∈ W' ↔ y ∈ V := fun y => by
    refine (iff_of_eq (congrArg (· ∈ openImage V) (dropLast_snocZero y.1))).trans ⟨?_, fun h =>
      ⟨y, h, rfl⟩⟩
    rintro ⟨z, hz, e⟩
    obtain rfl := Subtype.ext e
    exact hz
  refine ⟨W', fun y hy => (hW' y).1 hy, compDomain .id (fun y : openImage W' =>
    ⟨dropLast p y.1, (mem_openImage y).2⟩) ((dropLast p).contDiff.comp_contMDiff
      contMDiff_subtype_val) b, (hW' x).2 hx, Subtype.ext (funext fun y => ?_)⟩
  have hid : ∀ a : ExteriorAlgebra ℂ (Fin q → ℂ), ExteriorAlgebra.map .id a = a :=
    DFunLike.congr_fun ExteriorAlgebra.map_id
  exact (hid _).trans ((hid _).trans (congrArg b.1 (Subtype.ext (dropLast_snocZero y.1))))

variable {T : CSManifold.{0}}

/-- The morphisms into the hyperplane are those for which the last even coordinate vanishes. -/
theorem existsUnique_hyperplane {f : Hom T (superDomain (p + 1) q W)}
    (hf : f.onGlobal (evenCoord (Fin.last p)) = 0) : ∃! h, (hyperplane q W).comp h = f := by
  have h0 : ∀ t, (f t).1 (Fin.last p) = 0 := fun t => by
    have h := hasValue_onGlobal f (Fin.last p) t
    obtain ⟨φ, hφ⟩ := T.exists_value (U := ⊤) (x := t) trivial
    rw [hf, hφ, map_zero] at h
    exact Complex.ofReal_eq_zero.1 h.symm
  obtain ⟨h, ⟨he, ho⟩, -⟩ := existsUnique_hom (W := hyperOpens W) T
    (fun i => f.onGlobal (evenCoord i.castSucc)) (fun j => f.onGlobal (oddCoord j))
    (fun i => by rw [← f.onGlobal.map_parity, parity_evenCoord])
    (fun j => by rw [← f.onGlobal.map_parity, parity_oddCoord, map_neg])
    fun t => ⟨dropLast p (f t).1, ((snocZero_dropLast (h0 t)).symm ▸ (f t).2 :
      snocZero p (dropLast p (f t).1) ∈ W), fun i => hasValue_onGlobal f i.castSucc t⟩
  have e : (hyperplane q W).comp h = f := by
    refine hom_ext (fun i => ?_) fun j => ?_
    · rw [Hom.onGlobal_comp]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [hyperplane_last, map_zero, hf]
      · rw [hyperplane_castSucc, he]
    · rw [Hom.onGlobal_comp, hyperplane_oddCoord, ho]
  exact ⟨h, e, fun h' e' => isEmbedding_hyperplane.comp_injective (e'.trans e.symm)⟩

end FurtherTheory.CSManifold

end
