import Canon.CobordismLow.Structured.Proofs.Continuous.ClassesLift
import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Links3.Proofs.Bordism.ContinuousBordisms

/-!
# Tangential structures and bundle maps

The proofs describe a tangential structure on a family of manifolds by the class, at each point, of
a pair of an orthonormal frame `u` of a vector bundle `E` and a basis `v` of the vertical tangent
space. The official notion is a bundle map from the vertical tangent bundle to `E`. A bundle map
gives the class of the pairs in which it sends `v` to `u`, on the part of the family over the
topological simplex, and over a point this is a bijection.

## Main definitions

* `Published3.Links.BundleMaps.ofBundleMap`: the tangential structure of a bundle map.

## Main results

* `Published3.Links.BundleMaps.cls_ofBundleMap_eq_iff`: its class at a point.
* `Published3.Links.BundleMaps.bijective_ofBundleMap`: over a point all structures arise once.
* `Published3.Links.BundleMaps.pull_ofBundleMap_eq_iff`: restriction along open pullbacks.
-/

open Bundle CategoryTheory Set HigherBord Canon.Bordism CobordismLow CobordismProgram
open scoped Simplicial

noncomputable section

namespace Published3.Links.BundleMaps

variable {n r l : ℕ} {k : Fin n → ℕ} {M : Set (Total r n l)}

/-- The part of a family of manifolds over the topological simplex, in `ℝ^∞`. -/
abbrev stdPart (M : Set (Total r n l)) : Set (Point n l) := restrictStd (Total.toInf '' M)

/-- The coordinates of a point of a family beyond those of the family vanish. -/
theorem eq_zero_of_mem (p : Point n l) (hp : p ∈ stdPart M) (j : ℕ) (hj : r ≤ j) :
    p.1.1 j = 0 := by
  obtain ⟨x, -, hx⟩ := hp
  rw [← congrFun (congrArg Prod.fst hx) j]
  exact dif_neg (not_lt.2 hj)

/-- The point of the family under a point of its part over the topological simplex. -/
def under (p : stdPart M) : M :=
  ⟨(fun i => p.1.1.1 i, p.1.1.2, stdToExt p.1.2), by
    obtain ⟨x, hx, h⟩ := p.2
    have hi : ∀ i : Fin r, x.1 i = p.1.1.1 i := fun i =>
      (dif_pos i.2).symm.trans (congrFun (congrArg Prod.fst h) (i : ℕ))
    have h' : x = (fun i : Fin r => p.1.1.1 i, p.1.1.2, stdToExt p.1.2) :=
      Prod.ext (funext hi) (congrArg Prod.snd h :)
    exact h' ▸ hx⟩

/-- The point under `p` is `p`, in `ℝ^∞`. -/
theorem toInf_under (p : stdPart M) :
    (under p).1.toInf = (p.1.1.1, p.1.1.2, stdToExt p.1.2) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases hj : j < r
  · exact dif_pos hj
  · exact (dif_neg hj).trans (eq_zero_of_mem _ p.2 j (not_lt.1 hj)).symm

/-- The point under `p` depends continuously on `p`. -/
theorem continuous_under : Continuous (under (M := M)) := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun p : stdPart M => p.1 := continuous_subtype_val
  exact (continuous_pi fun i : Fin r => (continuous_apply (i : ℕ)).comp h.fst.fst).prodMk
    (h.fst.snd.prodMk (continuous_stdToExt.comp h.snd))

/-- A value in the graph of a bundle map is the value of the bundle map. -/
theorem apply_eq_of_mem {B F : Type} {V : B → Type} {f : verticalBundle M → TotalSpace F V}
    (q : verticalBundle M) {z : TotalSpace F V}
    (h : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), z) ∈ bundleGraph f) : f q = z := by
  obtain ⟨q', h'⟩ := h
  obtain rfl : q' = q := Subtype.ext (Prod.ext
    (Total.toInf_injective (congrArg (fun z => z.1.1) h'))
    (Prod.ext (extendZero_injective r (congrArg (fun z => z.1.2.1) h'))
      (congrArg (fun z => z.1.2.2) h')))
  exact congrArg Prod.snd h'

/-- The vertical tangent spaces of the part over the topological simplex. -/
theorem verticalTangent_stdPart (hM : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M)
      (simplexProj r n l) (simplexDirection l) x.toAmbient) (p : stdPart M) :
    verticalTangent (stdPart M) p.1 =
      (verticalSpace M (under p).1).map (inclLinear n r).toLinearMap := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, rfl⟩ := exists_inclPoint (eq_zero_of_mem _ hp)
  rw [verticalTangent_inclPoint eq_zero_of_mem q, inclPoint_preimage_restrictStd,
    ← span_tangentConeAt_eq_verticalSpace (under _).2 (hM _ (under _).2)]
  congr 3
  exact Prod.ext (funext fun i => by simp [under, inclPoint]) rfl

variable {a b : SimplexCategory} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- A bordism with a bundle map is a structured simplex. -/
def strSimplex (σ : PBordSimplex r n n k l)
    {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) :
    StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l :=
  StrSimplex.ofContinuous σ (fun x => (hf.2 x).choose)
    (((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hf.1.comp
      (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const)
        fun x : σ.M => ⟨x.2, Submodule.zero_mem _⟩))).congr fun x =>
          congrArg TotalSpace.proj ((hf.2 x).choose_spec.choose_spec 0))
    (fun x => (hf.2 x).choose_spec.choose)
    (hf.1.congr fun q => (hf.2 ⟨q.1.1, q.2.1⟩).choose_spec.choose_spec ⟨q.1.2, q.2.2⟩)

/-- The graph of the structured simplex is that of the bundle map. -/
theorem graphInf_strSimplex (σ : PBordSimplex r n n k l)
    {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) :
    (strSimplex σ hf).graphInf = bundleGraph f := by
  refine congrArg range (funext fun q => Prod.ext rfl ?_)
  exact ((hf.2 ⟨q.1.1, q.2.1⟩).choose_spec.choose_spec ⟨q.1.2, q.2.2⟩).symm

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The classes of a structured simplex on its part over the topological simplex. -/
def ofStr (ρ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k a.len) :
    TangentialStructure (OrthonormalFrameB n E) (stdPart ρ.M) where
  cls p := strClass ρ (under p) (nonempty_fibreBasis _).some
  continuous_cls := (continuous_strClass (fun x => strClass ρ x (nonempty_fibreBasis _).some)
    fun x b => strClass_eq x _ b).comp continuous_under
  linearIndependent p u v h := by
    obtain ⟨b, -, rfl⟩ := exists_basis_of_strClass_eq h
    exact (linearIndependent_strVec _ b).1
  span_eq p u v h := by
    obtain ⟨b, -, rfl⟩ := exists_basis_of_strClass_eq h
    exact (linearIndependent_strVec _ b).2.trans (verticalTangent_stdPart ρ.submersion p).symm

/-- A structured simplex as a tuple with one entry. -/
def single (ρ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k l) :
    StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 k l :=
  ⟨(ρ.I, fun _ => ρ.graphInf), ⟨r, fun _ => ⟨ρ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The class at a point consists of the pairs of a frame and vectors that the structure sends to
the frame. -/
theorem cls_ofStr_eq_iff (ρ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k a.len)
    (p : stdPart ρ.M) (u : OrthonormalFrameB n E) (v : Fin n → Canon.Bordism.Ambient n) :
    (ofStr ρ).cls p = Quotient.mk _ (u, v) ↔ ∀ c : Fin n → ℝ,
      (((p.1.1.1, p.1.1.2, stdToExt p.1.2), ∑ j, c j • v j),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) u.proj (∑ j, c j • u.basis j)) ∈ ρ.graphInf := by
  refine ⟨fun h c => ?_, fun h => ?_⟩
  · obtain ⟨b, rfl, rfl⟩ := exists_basis_of_strClass_eq h
    refine mem_graphInf_iff.2 ⟨under p, (ρ.triv (under p)).symm (∑ j, c j • b j), ?_⟩
    rw [LinearEquiv.apply_symm_apply, sum_smul_strVec, toInf_under]
    rfl
  · obtain ⟨b, rfl, rfl⟩ := exists_basis_of_isRepAt (σ := ρ) (p := single ρ) (β := 0) rfl
      (x := under p) (q := (p.1.1, stdToExt p.1.2)) (toInf_under p) (u := u) (v := v) ⟨0, h⟩
    exact strClass_eq _ _ b

/-- The values of a structure are determined by any representative of its class. -/
theorem exists_combination (ρ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k a.len)
    {p : stdPart ρ.M} {w : Canon.Bordism.Ambient n} {z : TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hz : (((p.1.1.1, p.1.1.2, stdToExt p.1.2), w), z) ∈ ρ.graphInf)
    {u : OrthonormalFrameB n E} {v : Fin n → Canon.Bordism.Ambient n}
    (h : (ofStr ρ).cls p = Quotient.mk _ (u, v)) : ∃ c : Fin n → ℝ,
      w = ∑ j, c j • v j ∧ z = TotalSpace.mk' _ u.proj (∑ j, c j • u.basis j) := by
  obtain ⟨b, rfl, rfl⟩ := exists_basis_of_strClass_eq h
  obtain ⟨x, w₀, hx⟩ := mem_graphInf_iff.1 hz
  obtain rfl : under p = x := Subtype.ext (Total.toInf_injective
    ((toInf_under p).trans (congrArg (fun z => z.1.1) hx)))
  refine ⟨fun j => b.repr (ρ.triv _ w₀) j, ?_, ?_⟩
  · rw [sum_smul_strVec, b.sum_repr, LinearEquiv.symm_apply_apply]
    exact congrArg (fun z => z.1.2) hx
  · refine (congrArg Prod.snd hx).trans (congrArg (TotalSpace.mk' _ _) ?_)
    exact (b.sum_repr _).symm

/-- The tangential structure of the proofs given by a bundle map, on the part of a bordism over the
topological simplex. -/
def ofBundleMap (σ : PBordSimplex r n n k a.len)
    {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) :
    TangentialStructure (OrthonormalFrameB n E) (stdPart σ.M) :=
  ofStr (strSimplex σ hf)

/-- **The class at a point.** A pair of an orthonormal frame `u` of `E` and vectors `v` represents
the class of a bundle map at a point when the bundle map sends every combination of the vectors to
the combination of the frame with the same coefficients. -/
theorem cls_ofBundleMap_eq_iff {σ : PBordSimplex r n n k a.len}
    {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f) (p : stdPart σ.M)
    (u : OrthonormalFrameB n E) (v : Fin n → Canon.Bordism.Ambient n) :
    (ofBundleMap σ hf).cls p = Quotient.mk _ (u, v) ↔ ∀ c : Fin n → ℝ,
      (((p.1.1.1, p.1.1.2, stdToExt p.1.2), ∑ j, c j • v j),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) u.proj (∑ j, c j • u.basis j)) ∈
          bundleGraph f := by
  rw [← graphInf_strSimplex σ hf]
  exact cls_ofStr_eq_iff (strSimplex σ hf) p u v

/-- **Restriction.** Let `φ` be an open pullback from the part of one bordism over the topological
simplex to that of another. The tangential structure of a bundle map `f` restricts to that of a
bundle map `g` if and only if `g` is the composition of `f` with the pullback. -/
theorem pull_ofBundleMap_eq_iff {r' : ℕ} {k' : Fin n → ℕ} {σ : PBordSimplex r n n k b.len}
    {τ : PBordSimplex r' n n k' a.len} {φ : a ⟶ b}
    (h : IsOpenPullback φ (stdPart τ.M) (stdPart σ.M))
    {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f)
    {g : verticalBundle τ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hg : IsBundleMap (EuclideanSpace ℝ (Fin n)) τ.M g) :
    (tangentialStructure (OrthonormalFrameB n E)).pull h (ofBundleMap σ hf) = ofBundleMap τ hg ↔
      ∀ z ∈ bundleGraph g, z.1.1.2.2 ∈ range stdToExt →
        GraphInf.map φ.toOrderHom z ∈ bundleGraph f := by
  have hcls : ∀ p : stdPart τ.M, ∀ u v, (ofBundleMap σ hf).cls (h.toBase p) = Quotient.mk _ (u, v) ↔
      ∀ c : Fin n → ℝ, GraphInf.map φ.toOrderHom (((p.1.1.1, p.1.1.2, stdToExt p.1.2),
        ∑ j, c j • v j), TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) u.proj
          (∑ j, c j • u.basis j)) ∈ bundleGraph f := fun p u v => by
    rw [cls_ofBundleMap_eq_iff,
      show (h.toBase p).1.2 = Canon.TopologicalSimplex.map φ p.1.2 from rfl, stdToExt_map]
    rfl
  constructor
  · rintro heq z hz ⟨s, hs⟩
    obtain ⟨q, hq⟩ := id hz
    have hs' : z.1.1 = (z.1.1.1, z.1.1.2.1, stdToExt s) :=
      Prod.ext rfl (Prod.ext rfl hs.symm)
    let p : stdPart τ.M := ⟨((z.1.1.1, z.1.1.2.1), s), q.1.1, q.2.1,
      (congrArg (fun z => z.1.1) hq).trans hs'⟩
    obtain ⟨⟨u, v⟩, huv⟩ := Quotient.exists_rep ((ofBundleMap τ hg).cls p)
    have hz' : (((z.1.1.1, z.1.1.2.1, stdToExt s), z.1.2), z.2) ∈ (strSimplex τ hg).graphInf := by
      rw [graphInf_strSimplex, ← hs']
      exact hz
    obtain ⟨c, hw, hc⟩ := exists_combination (strSimplex τ hg) (p := p) hz' huv.symm
    have h1 := (hcls p u v).1 ((congrArg (fun t => t.cls p) heq).trans huv.symm) c
    rw [← hw, ← hc] at h1
    rw [show z = ((z.1.1, z.1.2), z.2) from rfl, hs']
    exact h1
  · intro hz
    refine TangentialStructure.ext (funext fun p => ?_)
    obtain ⟨⟨u, v⟩, huv⟩ := Quotient.exists_rep ((ofBundleMap τ hg).cls p)
    rw [← huv]
    exact (hcls p u v).2 fun c => hz _ ((cls_ofBundleMap_eq_iff hg p u v).1 huv.symm c) ⟨_, rfl⟩

/-- **Tangential structures.** Over a point the tangential structures of the proofs on a bordism,
for the orthonormal frames of `E`, are those of the bundle maps from its tangent bundle to `E`. -/
theorem bijective_ofBundleMap (σ : PBordSimplex r n n k 0) : Function.Bijective
    fun f : {f : verticalBundle σ.M → TotalSpace (EuclideanSpace ℝ (Fin n)) E //
        IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M f} =>
      (ofBundleMap σ f.2 :
        TangentialStructure (a := ⦋0⦌) (OrthonormalFrameB n E) (stdPart σ.M)) := by
  let t : Canon.TopologicalSimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let p : σ.M → stdPart σ.M := fun x => ⟨((extendZero r x.1.1, x.1.2.1), t), x.1, x.2,
    Prod.ext rfl (Prod.ext rfl (ContinuousBordisms.extSimplex_zero_eq _ _))⟩
  have hp : ∀ x, x.1.toInf = ((p x).1.1.1, (p x).1.1.2, stdToExt (p x).1.2) := fun x =>
    Prod.ext rfl (Prod.ext rfl (ContinuousBordisms.extSimplex_zero_eq _ _))
  refine ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ heq => Subtype.ext (funext fun q => ?_), fun τ => ?_⟩
  · let x : σ.M := ⟨q.1.1, q.2.1⟩
    obtain ⟨⟨u, v⟩, huv⟩ := Quotient.exists_rep ((ofBundleMap (a := ⦋0⦌) σ hf).cls (p x))
    have hq : ((((p x).1.1.1, (p x).1.1.2, stdToExt (p x).1.2),
        (extendZero r q.1.2.1, q.1.2.2)), f q) ∈ (strSimplex σ hf).graphInf := by
      rw [graphInf_strSimplex, ← hp]
      exact ⟨q, rfl⟩
    obtain ⟨c, hw, hc⟩ := exists_combination (a := ⦋0⦌) (strSimplex σ hf) (p := p x) hq huv.symm
    have h1 := (cls_ofBundleMap_eq_iff (a := ⦋0⦌) hg (p x) u v).1
      ((congrArg (fun t => t.cls (p x)) heq).symm.trans huv.symm) c
    rw [← hw, ← hc, ← hp] at h1
    exact (apply_eq_of_mem q h1).symm
  · have hpu : ∀ q, p (under q) = q := fun q => Subtype.ext (Prod.ext
      (Prod.ext (congrArg Prod.fst (toInf_under q) :) rfl)
      ((inferInstance : Subsingleton (stdSimplex ℝ (Fin 1))).elim _ _))
    have hup : ∀ x, under (p x) = x := fun x =>
      Subtype.ext (Total.toInf_injective ((toInf_under _).trans (hp x).symm))
    have hpc : Continuous p := by
      have h1 : Continuous fun x : σ.M => inclLinear n r (x.1.1, x.1.2.1) := by fun_prop
      exact ((h1.congr fun _ => inclLinear_eq _).prodMk continuous_const).subtype_mk _
    obtain ⟨base, hbase, triv, hcont, h⟩ := exists_structure_of_classes σ (fun x => τ.cls (p x))
      (τ.continuous_cls.comp hpc) fun x u v huv => ⟨τ.linearIndependent _ u v huv, by
        rw [τ.span_eq _ u v huv, verticalTangent_stdPart σ.submersion, hup]⟩
    let ρ := StrSimplex.ofContinuous σ base hbase triv hcont
    have hf : IsBundleMap (EuclideanSpace ℝ (Fin n)) σ.M ρ.total :=
      ⟨hcont, fun x => ⟨base x, triv x, fun _ => rfl⟩⟩
    refine ⟨⟨ρ.total, hf⟩, TangentialStructure.ext (funext fun q => ?_)⟩
    obtain ⟨⟨u, v⟩, huv⟩ := Quotient.exists_rep (τ.cls q)
    rw [← huv]
    refine (cls_ofBundleMap_eq_iff (a := ⦋0⦌) hf q u v).2 ?_
    refine (cls_ofStr_eq_iff (a := ⦋0⦌) ρ q u v).1 ((h (under q) _).trans ?_)
    rw [hpu, huv]

end Published3.Links.BundleMaps
