import Canon.Lemmas.Alexander.TorusBundleSpace
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Published.TorusBundle.FundamentalGroup

/-!
# The torus bundle of a monodromy of order six

The companion matrix `A` of `T ^ 2 - T + 1` has order six. The torus bundle over the circle with
this monodromy is described twice: as the quotient of `ℝ² × ℝ` by a semidirect product `ℤ² ⋊ ℤ`
that is built from a module over the Laurent polynomials, and as the member `M_A` of the family of
all torus bundles with monodromy in `SL(2, ℤ)`, with its group `ℤ² ⋊ ℤ`. The reflection of
`ℝ² × ℝ` in the origin identifies the two spaces; it is compatible with an isomorphism of the two
groups and with their isomorphisms to the fundamental groups.

## Main definitions and results

* `Published.Links.TorusBundleGroup.groupEquiv`: the isomorphism of the groups `ℤ² ⋊ ℤ`.
* `Published.Links.TorusBundleGroup.homeomorph`: the homeomorphism of the torus bundles.
* `Published.Links.TorusBundleGroup.fundamentalGroupEquiv_mapOfEq`: it carries the isomorphism from
  the fundamental group of the one space onto `ℤ² ⋊ ℤ` to that of the other.
-/

open LaurentPolynomial Matrix Topology
open scoped MatrixGroups

noncomputable section

namespace Published.Links.TorusBundleGroup

/-! ### The groups -/

/-- The companion matrix of `T ^ 2 - T + 1`, as an element of `SL(2, ℤ)`. -/
def monodromy : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by decide⟩

/-- The powers of the companion matrix are the same among the invertible matrices and in
`SL(2, ℤ)`. -/
theorem coe_monodromy_zpow (n : ℤ) :
    ((Alexander.TorusBundle.monodromy ^ n : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) :
      Matrix (Fin 2) (Fin 2) ℤ) = (monodromy ^ n : SL(2, ℤ)) := by
  have h : Alexander.TorusBundle.monodromy = SpecialLinearGroup.toGL monodromy := Units.ext rfl
  rw [h, ← map_zpow]
  rfl

/-- The isomorphism of the semidirect product `Alexander.TorusBundle.DeckGroup` with the semidirect
product `Published.TorusBundle.DeckGroup` of the same monodromy. -/
def groupEquiv :
    Alexander.TorusBundle.DeckGroup ≃* Published.TorusBundle.DeckGroup monodromy where
  toFun g := .mk (Alexander.TorusBundle.Lattice.vec g.left.toAdd) g.right.toAdd
  invFun g := ⟨.ofAdd (Alexander.TorusBundle.Lattice.vec.symm g.vec), .ofAdd g.deg⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := by
    refine Published.TorusBundle.DeckGroup.ext ?_ rfl
    rw [Published.TorusBundle.DeckGroup.vec_mul]
    change Alexander.TorusBundle.Lattice.vec (g.left.toAdd +
      (T g.right.toAdd : ℤ[T;T⁻¹]) • h.left.toAdd) = _
    rw [map_add, Alexander.TorusBundle.T_smul, Alexander.TorusBundle.vec_mulVecHom,
      coe_monodromy_zpow]
    rfl

/-- The isomorphism of the semidirect product `Alexander.TorusBundle.DeckGroup`, in which the
companion matrix acts on column vectors, with the semidirect product
`Published.TorusBundle.BundleGroup`, in which the transposed matrix acts on row vectors. -/
def bundleGroupEquiv : Alexander.TorusBundle.DeckGroup ≃*
    Published.TorusBundle.BundleGroup monodromy.transpose :=
  groupEquiv

/-- **`Alexander.TorusBundle.DeckGroup` agrees with `Published.TorusBundle.BundleGroup`.** The
isomorphism of the two groups `ℤ² ⋊ ℤ` of the companion matrix keeps the lattice vector and the
integer of which every element consists. -/
theorem bundleGroupEquiv_mk (v : Alexander.TorusBundle.Lattice) (n : ℤ) :
    bundleGroupEquiv ⟨.ofAdd v, .ofAdd n⟩ = .mk (Alexander.TorusBundle.Lattice.vec v) n :=
  rfl

/-! ### The spaces -/

/-- The reflection of `ℝ² × ℝ` in the origin carries the deck transformations of one group to those
of the other. -/
theorem groupEquiv_smul_neg (g : Alexander.TorusBundle.DeckGroup) (p : (Fin 2 → ℝ) × ℝ) :
    groupEquiv g • (-p) = -(g • p) := by
  rw [Published.TorusBundle.DeckGroup.smul_def, Alexander.TorusBundle.smul_def]
  have h : ((TorusBundle.realMatrix (monodromy ^ g.right.toAdd) : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = Alexander.TorusBundle.realMonodromy g.right.toAdd := by
    rw [Alexander.TorusBundle.realMonodromy, coe_monodromy_zpow]
    rfl
  refine Prod.ext ?_ ?_
  · change _ *ᵥ -p.1 - Alexander.TorusBundle.castVec g.left.toAdd = -(_ + _)
    rw [neg_add', ← mulVec_neg, ← h]
    rfl
  · exact (neg_add' _ _).symm

/-- The homeomorphism from the torus bundle `Alexander.TorusBundle.Space` to the torus bundle
`Manifold3.TorusBundle` of the same monodromy, induced by the reflection of `ℝ² × ℝ` in the
origin. -/
def homeomorph : Alexander.TorusBundle.Space ≃ₜ Manifold3.TorusBundle monodromy :=
  IsQuotientMap.homeomorphOfKerEq Alexander.TorusBundle.isQuotientCoveringMap_proj.toIsQuotientMap
    ((Published.TorusBundle.isQuotientCoveringMap_universalCover monodromy).toIsQuotientMap.comp
      (Homeomorph.neg ((Fin 2 → ℝ) × ℝ)).isQuotientMap)
    fun p q => by
      refine Alexander.TorusBundle.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.trans
        (Iff.trans ?_ (Published.TorusBundle.isQuotientCoveringMap_universalCover
          monodromy).apply_eq_iff_mem_orbit.symm)
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨groupEquiv g, groupEquiv_smul_neg g q⟩
      · rintro ⟨g, hg⟩
        obtain ⟨g, rfl⟩ := groupEquiv.surjective g
        exact ⟨g, neg_injective ((groupEquiv_smul_neg g q).symm.trans hg)⟩

/-- The homeomorphism carries the image of a point of `ℝ² × ℝ` to the image of the opposite
point. -/
theorem homeomorph_proj (p : (Fin 2 → ℝ) × ℝ) :
    homeomorph (Alexander.TorusBundle.proj p) =
      Published.TorusBundle.universalCover monodromy (-p) :=
  IsQuotientMap.homeomorphOfKerEq_apply _ _ _ p

/-- The homeomorphism carries the image of the origin to the image of the origin. -/
theorem homeomorph_proj_zero :
    homeomorph (Alexander.TorusBundle.proj 0) =
      Published.TorusBundle.universalCover monodromy 0 := by
  rw [homeomorph_proj, neg_zero]

/-! ### The fundamental groups -/

/-- A map of coverings that is compatible with the groups of the coverings is also compatible with
their homomorphisms from the fundamental groups. -/
theorem fundamentalGroupToMulOpposite_mapOfEq {E E' X X' G G' : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace X] [TopologicalSpace X'] [Group G] [Group G']
    [MulAction G E] [MulAction G' E'] {p : E → X} {q : E' → X'} (hp : IsQuotientCoveringMap p G)
    (hq : IsQuotientCoveringMap q G') {φ : G → G'} {F : C(E, E')} {f : C(X, X')}
    (hF : ∀ (g : G) (e : E), F (g • e) = φ g • F e) (hf : ∀ e, f (p e) = q (F e))
    {x : X} {x' : X'} (h : f x = x') {e : p ⁻¹' {x}} {e' : q ⁻¹' {x'}} (he : F e = e')
    (γ : FundamentalGroup X x) :
    hq.fundamentalGroupToMulOpposite e' (FundamentalGroup.mapOfEq f h γ) =
      .op (φ (hp.fundamentalGroupToMulOpposite e γ).unop) := by
  rw [hq.fundamentalGroupToMulOpposite_apply_eq_Iff, MulOpposite.unop_op, ← he, ← hF,
    hp.unop_fundamentalGroupToMulOpposite_smul]
  have hm : q (F (hp.isCoveringMap.monodromy γ e)) = x' := by
    rw [← hf, (hp.isCoveringMap.monodromy γ e).2, h]
  have key : ∀ {a b : E} (Γ : Path.Homotopic.Quotient a b) (ha : x = p a) (hb : x = p b) {a' : E'}
      (ha' : a' = F a) (h1 : q a' = x') (h2 : q (F b) = x'),
      ((Γ.map F).cast ha' rfl).map ⟨q, hq.continuous⟩ =
        Path.Homotopic.Quotient.cast
          (FundamentalGroup.mapOfEq f h ((Γ.map ⟨p, hp.continuous⟩).cast ha hb)) h1 h2 := by
    intro a b Γ ha hb a' ha' h1 h2
    rw [FundamentalGroup.mapOfEq_apply]
    obtain ⟨σ⟩ := Γ
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hf (σ t)).symm))
  refine congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq
    (ey := ⟨F (hp.isCoveringMap.monodromy γ e), hm⟩)
    (((hp.isCoveringMap.liftPathQuotient γ e).map F).cast he.symm rfl) ?_).symm
  refine (key _ e.2.symm (hp.isCoveringMap.monodromy γ e).2.symm he.symm e'.2 hm).trans
    (congrArg (fun δ => Path.Homotopic.Quotient.cast (FundamentalGroup.mapOfEq f h δ) e'.2 hm) ?_)
  rw [hp.isCoveringMap.map_liftPathQuotient]
  exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    (Path.Homotopic.Quotient.cast_rfl_rfl γ)

/-- **`Alexander.TorusBundle.fundamentalGroupEquiv` agrees with
`Published.TorusBundle.fundamentalGroupEquiv`.** The homeomorphism of the two torus bundles and the
isomorphism of the two groups `ℤ² ⋊ ℤ` carry the one isomorphism of the fundamental group with
`ℤ² ⋊ ℤ` to the other. -/
theorem fundamentalGroupEquiv_mapOfEq
    (γ : FundamentalGroup Alexander.TorusBundle.Space (Alexander.TorusBundle.proj 0)) :
    Published.TorusBundle.fundamentalGroupEquiv monodromy 0
        (FundamentalGroup.mapOfEq (homeomorph : C(_, _)) homeomorph_proj_zero γ) =
      groupEquiv (Alexander.TorusBundle.fundamentalGroupEquiv γ) := by
  have key := fundamentalGroupToMulOpposite_mapOfEq
    Alexander.TorusBundle.isQuotientCoveringMap_proj
    (Published.TorusBundle.isQuotientCoveringMap_universalCover monodromy)
    (F := (Homeomorph.neg ((Fin 2 → ℝ) × ℝ) : C(_, _))) (f := (homeomorph : C(_, _)))
    (fun g e => (groupEquiv_smul_neg g e).symm) homeomorph_proj homeomorph_proj_zero
    (e := ⟨0, rfl⟩) (e' := ⟨0, rfl⟩) neg_zero γ
  rw [Published.TorusBundle.fundamentalGroupEquiv, Alexander.TorusBundle.fundamentalGroupEquiv,
    MulEquiv.trans_apply, MulEquiv.trans_apply]
  exact (congrArg (MulEquiv.inv' _).symm key).trans (map_inv groupEquiv _).symm

end Published.Links.TorusBundleGroup
