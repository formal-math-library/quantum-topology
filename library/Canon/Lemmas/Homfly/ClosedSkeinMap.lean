/-
Change of the coefficients of the framed skein.
-/
import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Homfly.AnnulusClosureMap

/-!
# Change of coefficients in the framed skein of a surface

A homomorphism of commutative rings that carries the parameters `x`, `v`, `z` to `x'`, `v'`, `z'`
gives a semilinear map of the skeins that keeps the classes of framed links.  It commutes with
the maps given by embeddings, with the product of the skein of the annulus and with closures of
braids.

## Main definitions

* `Homfly.ClosedSkein.map`: the map of skeins.

## Main results

* `Homfly.ClosedSkein.map_pushMap`, `Homfly.Annulus.map_mul_skein`, `Homfly.Annulus.map_closureLin`.
-/

noncomputable section

namespace Homfly

open Set

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'} {x v : Rˣ} {z : R}
  {x' v' : R'ˣ} {z' : R'} {F F' : Set ℂ}

/-- The coefficientwise image of a combination, followed by the projection onto the skein. -/
def ClosedSkein.mapLin (σ : R →+* R') (F : Set ℂ) (x' v' : R'ˣ) (z' : R') :
    (Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →₀ R) →ₛₗ[σ] ClosedSkein F x' v' z' where
  toFun w := ClosedSkein.proj F x' v' z' (w.mapRange σ (map_zero σ))
  map_add' w w' := by rw [Finsupp.mapRange_add σ.map_add, map_add]
  map_smul' r w := by
    rw [← map_smul]
    congr 1
    ext q
    simp [Finsupp.mapRange_apply]

/-- The parameters go to the parameters. -/
structure ParamMap (σ : R →+* R') (x v : Rˣ) (z : R) (x' v' : R'ˣ) (z' : R') : Prop where
  /-- The image of `x`. -/
  map_x : σ x = x'
  /-- The image of `v`. -/
  map_v : σ v = v'
  /-- The image of `z`. -/
  map_z : σ z = z'

/-- The inverses of the parameters go to the inverses. -/
theorem ParamMap.map_inv_x (h : ParamMap σ x v z x' v' z') : σ ↑x⁻¹ = ↑x'⁻¹ := by
  rw [← (Units.ext h.map_x : Units.map (σ : R →* R') x = x')]
  rfl

/-- The inverse of `v` goes to the inverse. -/
theorem ParamMap.map_inv_v (h : ParamMap σ x v z x' v' z') : σ ↑v⁻¹ = ↑v'⁻¹ := by
  rw [← (Units.ext h.map_v : Units.map (σ : R →* R') v = v')]
  rfl

/-- The relators go to zero. -/
theorem ClosedSkein.span_le_ker_mapLin (h : ParamMap σ x v z x' v' z') :
    Submodule.span R
        (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z) ≤
      LinearMap.ker (ClosedSkein.mapLin σ F x' v' z') := by
  refine Submodule.span_le.2 fun w hw => ?_
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  refine (ClosedSkein.proj_eq_proj_iff.2 (Submodule.subset_span ?_ :
    w.mapRange σ (map_zero σ) - 0 ∈ _)).trans (map_zero _)
  rw [sub_zero]
  rcases hw with (⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩)
    | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩
  · refine Or.inl (Or.inl ⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, ?_⟩)
    simp only [Finsupp.mapRange_sub σ.map_sub, Finsupp.mapRange_single, h.map_inv_x, h.map_x,
      h.map_z]
  · refine Or.inl (Or.inr ⟨φ, T, T', h1, h2, h3, h4, ?_⟩)
    simp only [Finsupp.mapRange_sub σ.map_sub, Finsupp.mapRange_single, map_one, map_mul,
      h.map_x, h.map_inv_v]
  · refine Or.inr ⟨φ, T, T', h1, h2, h3, h4, ?_⟩
    simp only [Finsupp.mapRange_sub σ.map_sub, Finsupp.mapRange_single, map_sub, h.map_v,
      h.map_inv_v, h.map_z]

/-- **Change of coefficients.**  The semilinear map of skeins that keeps the classes of links. -/
def ClosedSkein.map (h : ParamMap σ x v z x' v' z') :
    ClosedSkein F x v z →ₛₗ[σ] ClosedSkein F x' v' z' :=
  Submodule.liftQ _ (ClosedSkein.mapLin σ F x' v' z') (ClosedSkein.span_le_ker_mapLin h)

/-- The map on the image of a combination. -/
theorem ClosedSkein.map_proj (h : ParamMap σ x v z x' v' z')
    (w : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →₀ R) :
    ClosedSkein.map h (ClosedSkein.proj F x v z w) =
      ClosedSkein.proj F x' v' z' (w.mapRange σ (map_zero σ)) :=
  rfl

/-- The class of a link goes to the class of the link. -/
theorem ClosedSkein.map_mk (h : ParamMap σ x v z x' v' z') (L : ClosedLink F) :
    ClosedSkein.map h (ClosedSkein.mk x v z L) = ClosedSkein.mk x' v' z' L := by
  show ClosedSkein.map h (ClosedSkein.proj F x v z (Finsupp.single (Quot.mk _ L) 1)) = _
  rw [ClosedSkein.map_proj, Finsupp.mapRange_single, map_one]
  rfl

/-- The map commutes with the map given by one embedding. -/
theorem ClosedSkein.map_pushMap (h : ParamMap σ x v z x' v' z')
    {E : Fin 1 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hE : IsEmbeddingFamily (fun _ => F) F' E) (a : ClosedSkein F x v z) :
    ClosedSkein.map h (ClosedSkein.pushMap hE x v z fun _ => a) =
      ClosedSkein.pushMap hE x' v' z' fun _ => ClosedSkein.map h a := by
  let P := (MultilinearMap.ofSubsingleton R _ _ (0 : Fin 1)).symm (ClosedSkein.pushMap hE x v z)
  let P' := (MultilinearMap.ofSubsingleton R' _ _ (0 : Fin 1)).symm
    (ClosedSkein.pushMap hE x' v' z')
  show ClosedSkein.map h (P a) = P' (ClosedSkein.map h a)
  induction a using ClosedSkein.induction_mk with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul r D =>
    rw [map_smul P, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, map_smul P', ClosedSkein.map_mk,
      show P (ClosedSkein.mk x v z D) = _ from ClosedSkein.pushMap_mk hE x v z fun _ => D,
      show P' (ClosedSkein.mk x' v' z' D) = _ from ClosedSkein.pushMap_mk hE x' v' z' fun _ => D,
      ClosedSkein.map_mk]

namespace Annulus

/-- The map is multiplicative. -/
theorem map_mul_skein (h : ParamMap σ x v z x' v' z') (a b : ClosedSkein region x v z) :
    ClosedSkein.map h (mul x v z a b) =
      mul x' v' z' (ClosedSkein.map h a) (ClosedSkein.map h b) := by
  induction a using ClosedSkein.induction_mk with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul r D =>
    induction b using ClosedSkein.induction_mk with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | smul r' E =>
      simp only [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, ClosedSkein.map_mk, mul_mk]

/-- The closure of a braid goes to the closure of the braid. -/
theorem map_braidClosure (h : ParamMap σ x v z x' v' z') {n : ℕ} (β : Braid.BraidGroup n) :
    ClosedSkein.map h (braidClosure x v z β) = braidClosure x' v' z' β := by
  rw [braidClosure, ClosedSkein.map_proj, Finsupp.mapRange_single, map_one]
  rfl

/-- The closure of a combination of braids goes to that of the image combination. -/
theorem map_closureLin (h : ParamMap σ x v z x' v' z') (n : ℕ)
    (a : MonoidAlgebra R (Braid.BraidGroup n)) :
    ClosedSkein.map h (closureLin x v z n a) =
      closureLin x' v' z' n (MonoidAlgebra.mapRingHom (Braid.BraidGroup n) σ a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g c =>
    simp only [MonoidAlgebra.mapRingHom_single, closureLin_single, LinearMap.map_smulₛₗ,
      map_braidClosure h]

end Annulus

end Homfly
