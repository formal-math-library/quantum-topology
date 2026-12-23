import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.Lemmas.Links3.Proofs.HigherBord.BundleMaps

/-!
# Framed families and bundle maps to `ℝ^n`

The proofs describe a framing of a family of manifolds by a basis of its vertical tangent spaces
that varies continuously, for families over any space of parameters. Officially a framing is a
bundle map from the vertical tangent bundle to `ℝ^n`, and the parameters form an extended simplex.
On a bordism over an extended simplex the framings of the proofs are those of the bundle maps, and
the official framed tuples are the framed families of the proofs whose underlying family is smooth.

## Main definitions

* `Published3.Links.FramedFamilies.ofBundleMap`: the framing of a bundle map.
* `Published3.Links.FramedFamilies.family`: the framed family of an official framed tuple.

## Main results

* `Published3.Links.FramedFamilies.bijective_ofBundleMap`: the framings are the bundle maps.
* `Published3.Links.FramedFamilies.simplices_eq`: the official framed tuples over a simplex.
* `Published3.Links.FramedFamilies.bijective_family`: they are the smooth framed families.
* `Published3.Links.FramedFamilies.family_map`: the change of parameters is the pullback.
-/

open Bundle CategoryTheory Set HigherBord Canon.Bordism CobordismProgram
open Published3.Links.BundleMaps (strSimplex graphInf_strSimplex apply_eq_of_mem)

noncomputable section

namespace Published3.Links.FramedFamilies

section Framings

variable {n r l : ℕ} {k : Fin n → ℕ} {σ : PBordSimplex r n n k l}

/-- A point of a bordism, as a point of `ℝ^∞ × ℝ^n × |Δ^l|_e`. -/
def point (x : σ.M) : paramBundle (Total.toInf '' σ.M) :=
  ⟨paramIncl r ((x.1.1, x.1.2.1), x.1.2.2), x.1, x.2, rfl⟩

/-- The point of a bordism under a point of `ℝ^∞ × ℝ^n × |Δ^l|_e`. -/
def under (p : paramBundle (Total.toInf '' σ.M)) : σ.M :=
  ⟨(fun i => p.1.1.1 i, p.1.1.2, p.1.2), by
    obtain ⟨q, hq⟩ := p
    obtain ⟨v, rfl⟩ := exists_paramIncl fun j hj => eq_zero_of_mem_paramBundle hq hj
    have hv : v ∈ paramIncl r ⁻¹' paramBundle (Total.toInf '' σ.M) := hq
    rw [paramIncl_preimage_paramBundle] at hv
    simpa [paramIncl, bundleSet] using hv⟩

/-- Going to `ℝ^∞` and back gives the same point. -/
theorem under_point (x : σ.M) : under (point x) = x :=
  Subtype.ext (by simp [under, point, paramIncl])

/-- Every point of a bordism in `ℝ^∞` comes from its coordinates. -/
theorem point_under (p : paramBundle (Total.toInf '' σ.M)) : point (under p) = p := by
  obtain ⟨x, rfl⟩ : ∃ x, point x = p := by
    obtain ⟨p, x, hx, h⟩ := p
    exact ⟨⟨x, hx⟩, Subtype.ext (Prod.ext (Prod.ext (congrArg Prod.fst h :)
      (congrArg (fun y : TotalInf n l => y.2.1) h :))
        (congrArg (fun y : TotalInf n l => y.2.2) h :))⟩
  rw [under_point]

/-- The point in `ℝ^∞` depends continuously on the coordinates. -/
theorem continuous_point : Continuous (point (σ := σ)) :=
  ((continuous_paramIncl r).comp (by fun_prop)).subtype_mk _

/-- The coordinates depend continuously on the point in `ℝ^∞`. -/
theorem continuous_under : Continuous (under (σ := σ)) :=
  (continuous_toTotal.comp continuous_subtype_val).subtype_mk _

/-- The vertical tangent spaces of a bordism, in `ℝ^∞ × ℝ^n`. -/
theorem paramTangent_point (x : σ.M) : paramTangent (paramBundle (Total.toInf '' σ.M)) (point x).1 =
    (verticalSpace σ.M x.1).map (inclLinear n r).toLinearMap := by
  rw [point, paramTangent_paramIncl fun _ hv _ hj => eq_zero_of_mem_paramBundle hv hj,
    paramIncl_preimage_paramBundle,
    span_tangentConeAt_eq_verticalSpace x.2 (σ.submersion _ x.2)]

/-- The framing of the proofs given by a bundle map from the vertical tangent bundle of a bordism
to `ℝ^n`: its vectors are those that the bundle map sends to the standard basis. -/
def ofBundleMap {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) :
    ParamFraming (paramBundle (Total.toInf '' σ.M)) where
  vec p j := inclLinear n r ((strSimplex σ hf).frame (under p) j)
  continuous_vec := continuous_pi fun j => (inclLinear n r).continuous.comp
    ((continuous_apply j).comp ((strSimplex σ hf).continuous_frame.comp continuous_under))
  linearIndependent p := ((strSimplex σ hf).linearIndependent_frame (under p)).map'
    (inclLinear n r).toLinearMap
    (LinearMap.ker_eq_bot.2 (Function.LeftInverse.injective projLinear_inclLinear))
  span_eq p := by
    have h : Submodule.span ℝ (range ((strSimplex σ hf).frame (under p))) =
      verticalSpace σ.M (under p).1 := (strSimplex σ hf).span_frame (under p)
    conv_rhs => rw [← point_under p, paramTangent_point, ← h, Submodule.map_span, ← range_comp]
    rfl

/-- The vectors of the framing of a bundle map, in the coordinates of the bordism. -/
theorem vec_ofBundleMap {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) (x : σ.M) (j : Fin n) :
    (ofBundleMap hf).vec (point x) j = inclLinear n r ((strSimplex σ hf).frame x j) :=
  congrArg (fun y => inclLinear n r ((strSimplex σ hf).frame y j)) (under_point x)

/-- The vectors of the framing of a bundle map are those that it sends to the standard basis. -/
theorem eq_vec_ofBundleMap_iff {f : verticalBundle σ.M → TotalSpace
      (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) (x : σ.M) (j : Fin n)
    (w : Canon.Bordism.Ambient n) :
    w = (ofBundleMap hf).vec (point x) j ↔ ((x.1.toInf, w), stdVector j) ∈ bundleGraph f := by
  rw [← graphInf_strSimplex σ hf, vec_ofBundleMap]
  exact ((strSimplex σ hf).mem_graphInf_stdVector_iff x).symm

/-- The framings of the proofs on a bordism come from bundle maps. -/
theorem exists_ofBundleMap_eq (φ : ParamFraming (paramBundle (Total.toInf '' σ.M))) :
    ∃ (f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))
      (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f), ofBundleMap hf = φ := by
  have hspan (x : σ.M) := (φ.span_eq (point x)).trans (paramTangent_point x)
  choose v hv hφ using fun (x : σ.M) (j : Fin n) =>
    (hspan x).le (Submodule.subset_span (mem_range_self j))
  have hcomp (x : σ.M) : inclLinear n r ∘ v x = φ.vec (point x) := funext (hφ x)
  have hind (x : σ.M) : LinearIndependent ℝ (v x) :=
    .of_comp (inclLinear n r).toLinearMap ((hcomp x).symm ▸ φ.linearIndependent (point x))
  have hv' (x : σ.M) : Submodule.span ℝ (range (v x)) = verticalSpace σ.M x.1 := by
    refine Submodule.map_injective_of_injective (f := (inclLinear n r).toLinearMap)
      (Function.LeftInverse.injective projLinear_inclLinear) ?_
    rw [Submodule.map_span, ← range_comp]
    exact (congrArg (fun u => Submodule.span ℝ (range u)) (hcomp x)).trans (hspan x)
  let B (x : σ.M) : Module.Basis (Fin n) ℝ (verticalSpace σ.M x.1) :=
    (Module.Basis.span (hind x)).map (LinearEquiv.ofEq _ _ (hv' x))
  have hB (x : σ.M) (j : Fin n) : (B x j : (Fin r → ℝ) × (Fin n → ℝ)) = v x j := by
    simp [B, Module.Basis.span_apply]
  have hvc : Continuous v := continuous_pi fun j =>
    ((projLinear n r).continuous.comp ((continuous_apply j).comp
      (φ.continuous_vec.comp continuous_point))).congr fun x =>
        (congrArg (projLinear n r) (hφ x j)).symm.trans (projLinear_inclLinear _)
  let f (q : verticalBundle σ.M) : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) :=
    ⟨PUnit.unit, WithLp.toLp 2 ((B ⟨q.1.1, q.2.1⟩).equivFun ⟨q.1.2, q.2.2⟩)⟩
  have hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f := by
    refine ⟨(Bundle.Trivial.homeomorphProd PUnit
      (EuclideanSpace ℝ (Fin n))).isInducing.continuous_iff.2 (continuous_const.prodMk
        ((PiLp.continuous_toLp 2 _).comp ?_)), fun x => ⟨PUnit.unit,
          (B x).equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm, fun _ => rfl⟩⟩
    refine continuous_coordinates (fun q : verticalBundle σ.M => v ⟨q.1.1, q.2.1⟩)
      (hvc.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
      (fun _ => hind _) (fun q => q.1.2) (continuous_snd.comp continuous_subtype_val) _
      fun q => ?_
    refine (Finset.sum_congr rfl fun j _ => ?_).trans ((map_sum (Submodule.subtype _) _ _).symm
      |>.trans (congrArg Subtype.val ((B ⟨q.1.1, q.2.1⟩).sum_equivFun ⟨q.1.2, q.2.2⟩)))
    rw [map_smul, Submodule.subtype_apply, hB]
  refine ⟨f, hf, ParamFraming.ext (funext₂ fun p j => ?_)⟩
  obtain ⟨x, rfl⟩ : ∃ x, point x = p := ⟨_, point_under p⟩
  refine ((eq_vec_ofBundleMap_iff hf x j _).2 ⟨⟨(x.1, v x j), x.2, hv x j⟩, ?_⟩).symm
  have h : (⟨v x j, hv x j⟩ : verticalSpace σ.M x.1) = B x j := Subtype.ext (hB x j).symm
  refine Prod.ext (Prod.ext rfl ((inclLinear_eq _).symm.trans (hφ x j))) ?_
  refine congrArg (TotalSpace.mk' _ _) ?_
  simp [h, Finsupp.single_eq_pi_single]

/-- **Framings.** On a bordism the framings of the proofs are those of the bundle maps from its
vertical tangent bundle to `ℝ^n`. -/
theorem bijective_ofBundleMap (σ : PBordSimplex r n n k l) : Function.Bijective
    fun f : {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) //
          IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f} => ofBundleMap f.2 := by
  refine ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ h => Subtype.ext (funext fun q => ?_), fun φ => ?_⟩
  · have hq : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), g q) ∈
        (strSimplex σ hg).graphInf := graphInf_strSimplex σ hg ▸ ⟨q, rfl⟩
    obtain ⟨x, hx, hw⟩ := StrSimplex.mem_graphInf_iff_sum_frame.1 hq
    refine apply_eq_of_mem q ?_
    rw [← graphInf_strSimplex σ hf]
    refine StrSimplex.mem_graphInf_iff_sum_frame.2 ⟨x, hx, hw.trans ?_⟩
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact (vec_ofBundleMap hg x j).symm.trans
      ((congrArg (fun φ => φ.vec (point x) j) h).symm.trans (vec_ofBundleMap hf x j))
  · obtain ⟨f, hf, rfl⟩ := exists_ofBundleMap_eq φ
    exact ⟨⟨f, hf⟩, rfl⟩

end Framings

section Families

variable {n : ℕ} {m : HigherCat.SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
  {L L' : SimplexCategoryᵒᵖ}

/-- **Framed tuples.** The simplices of the official space of framed tuples are the framed tuples
of the proofs. -/
theorem simplices_eq : (((PBordFrGamma n n).obj m).obj K).obj L =
    FramedTuple n m (fun i => (K.unop i).len) L.unop.len := rfl

/-- The framed family of the proofs given by an official framed tuple. -/
def family (p : (((PBordFrGamma n n).obj m).obj K).obj L) :
    {F : FramedParamFamily n m (fun i => (K.unop i).len) (ExtSimplex L.unop.len) // F.1.IsSmooth} :=
  ⟨FramedTuple.toFamily p, StableStrTuple.forget p, rfl⟩

/-- **Framed families.** The official framed tuples are the framed families of the proofs over an
extended simplex whose underlying family is smooth. -/
theorem bijective_family : Function.Bijective (family (m := m) (K := K) (L := L)) :=
  ⟨fun _ _ h => FramedTuple.toFamily_injective (congrArg Subtype.val h), fun F =>
    (FramedTuple.exists_toFamily_eq F.1 F.2).imp fun _ h => Subtype.ext h⟩

/-- **Change of parameters.** Officially it is the action of a map of simplices; it pulls back the
framed family of the proofs along the induced map of extended simplices. -/
theorem family_map (f : L ⟶ L') (p : (((PBordFrGamma n n).obj m).obj K).obj L) :
    (family ((((PBordFrGamma n n).obj m).obj K).map f p)).1 = (family p).1.pull
      ⟨ExtSimplex.map f.unop.toOrderHom, ExtSimplex.continuous_map _⟩ :=
  FramedTuple.toFamily_spatial p _

end Families

end Published3.Links.FramedFamilies
