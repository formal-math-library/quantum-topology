import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.SphereExtension
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.VertexLink
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.VertexStrips
import Canon.Lemmas.Topology.BallGluing

/-!
# Vertex surfaces exist

The link of a vertex of a cellulation is a sphere, and so is the boundary of the box. The
embedding of the mouths and strips of the link extends to a homeomorphism of the two spheres.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_isVertexSurface`: vertex surfaces exist.
-/

noncomputable section

namespace LatticeConjectures.Skein

open CombinatorialMapB Function Set Metric Topology SimplexGluing

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Finite V]
  {Γ : CombinatorialMapB D V E F} {P : Type*}

/-- The boundary of the box of a vertex body is a sphere. -/
theorem nonempty_homeomorph_bodyBox_sphere :
    Nonempty (↥(bodyBox \ bodyBoxOpen) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hint : interior bodyBox = bodyBoxOpen := by
    simp only [bodyBox, bodyBoxOpen, interior_prod_eq, interior_Icc]
  have hcpt : IsCompact bodyBox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hfr : frontier bodyBox = bodyBox \ bodyBoxOpen := by
    rw [frontier, hcpt.isClosed.closure_eq, hint]
  have hne : (0, 1 / 2, 0) ∈ interior bodyBox := by
    rw [hint]
    norm_num [bodyBoxOpen]
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := ℝ × ℝ × ℝ) (F := EuclideanSpace ℝ (Fin 3)) (by simp)
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))) hcpt ⟨_, hne⟩
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (isCompact_closedBall _ _)
    ⟨0, mem_interior_iff_mem_nhds.2 (closedBall_mem_nhds _ one_pos)⟩
  have hsphere : frontier (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := frontier_closedBall _ one_ne_zero
  have hmem : ∀ x : bodyBox, (x : ℝ × ℝ × ℝ) ∈ bodyBox \ bodyBoxOpen ↔
      (e x : EuclideanSpace ℝ (Fin 3)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun x => by
    rw [← hfr, ← hsphere]
    exact he x
  exact ⟨
    { toFun := fun x => ⟨(e ⟨x.1, x.2.1⟩).1, (hmem ⟨x.1, x.2.1⟩).1 x.2⟩
      invFun := fun y => ⟨(e.symm ⟨y.1, sphere_subset_closedBall y.2⟩).1,
        (hmem _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext <| by
        have := congrArg Subtype.val (e.symm_apply_apply ⟨x.1, x.2.1⟩)
        exact this
      right_inv := fun y => Subtype.ext <| by
        have := congrArg Subtype.val (e.apply_symm_apply ⟨y.1, sphere_subset_closedBall y.2⟩)
        exact this
      continuous_toFun := (continuous_subtype_val.comp (e.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _ }⟩

namespace ThickGraph

variable (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The embedding of the mouths and strips of the link of one vertex extends to the link. -/
theorem exists_homeomorph_class (h : ∀ d, L.HasPassage d)
    (K : Quotient (changeSetoid L.change {i | i ≠ 0})) :
    ∃ e : SimplexGluing.Space
        (classChange L.change {i | i ≠ 0} K Fin.succ PlaquetteCurves.succ_mem_ne_zero) ≃ₜ
        ↥(bodyBox \ bodyBoxOpen),
      ∀ (f : ClassFlag L.change {i | i ≠ 0} K) (u : stdSimplex ℝ (Fin 3)),
        1 / 2 ≤ u.1 0 ∨ u.1 2 ≤ u.1 1 →
        (e (SimplexGluing.mk _ f u) : ℝ × ℝ × ℝ) =
          G.linkPlace L (SimplexGluing.mk _ f.1 u) := by
  classical
  let := Fintype.ofFinite (ClassFlag L.change {i | i ≠ 0} K)
  obtain ⟨f₀, hf₀⟩ := Quotient.exists_rep K
  have : Nonempty (ClassFlag L.change {i | i ≠ 0} K) := ⟨⟨f₀, hf₀⟩⟩
  set c := classChange L.change {i | i ≠ 0} K Fin.succ PlaquetteCurves.succ_mem_ne_zero
  -- the link of the vertex in the links of all vertices
  let ι : SimplexGluing.Space c → L.LinkSpace :=
    Quot.lift (fun a => SimplexGluing.mk _ a.1.1 a.2) <| by
      rintro ⟨f, u⟩ ⟨g, u'⟩ ⟨i, rfl, rfl, hi⟩
      exact Quot.sound ⟨i, rfl, rfl, hi⟩
  have hι : Continuous ι := continuous_quot_lift _
    (continuous_sigma fun f => continuous_mk (fun i : Fin 3 => L.change i.succ) f.1)
  have hinj : Injective ι := by
    intro y y' he
    obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
    obtain ⟨g, u', rfl⟩ := exists_mk_eq _ y'
    obtain ⟨rfl, hfg⟩ := (mk_eq_iff (fun i : Fin 3 => L.change i.succ) f.1 g.1 u u').1 he
    refine (mk_eq_iff _ _ _ _ _).2 ⟨rfl, ?_⟩
    rw [changeSetoid_classChange_iff, ← changeSetoid_comp]
    exact hfg
  have hvert : ∀ y y', L.linkVertex (ι y) = L.linkVertex (ι y') := by
    intro y y'
    obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
    obtain ⟨g, u', rfl⟩ := exists_mk_eq _ y'
    exact changeSetoid_induction L.change (fun f : L.Flag => Γ.vert f.1.1.1)
      (fun i hi f => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        exact L.vert_change_succ j f) (Quotient.exact (f.2.trans g.2.symm))
  -- the embedding into the boundary of the box
  have hM : ∀ y ∈ mouthStrips c, ι y ∈ mouthStrips fun i : Fin 3 => L.change i.succ := by
    intro y hy
    obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
    exact hy
  let g : SimplexGluing.Space c → ↥(bodyBox \ bodyBoxOpen) := fun y =>
    if hy : G.linkPlace L (ι y) ∈ bodyBox \ bodyBoxOpen then ⟨_, hy⟩
    else ⟨(15 / 8, 0, 0), by norm_num [bodyBox, bodyBoxOpen]⟩
  have hg : ∀ y ∈ mouthStrips c, (g y : ℝ × ℝ × ℝ) = G.linkPlace L (ι y) := fun y hy => by
    simp only [g, dif_pos (linkPlace_mem (hM y hy))]
  have hgc : ContinuousOn g (mouthStrips c) := IsInducing.subtypeVal.continuousOn_iff.2
    ((continuousOn_linkPlace.comp hι.continuousOn hM).congr hg)
  have hgi : InjOn g (mouthStrips c) := fun y hy y' hy' he => hinj <|
    linkPlace_injOn (hM y hy) (hM y' hy') (hvert y y') (by rw [← hg y hy, ← hg y' hy', he])
  have hinv : ∀ i, Involutive (c i) := fun i f => Subtype.ext (L.involutive_change i.succ f.1)
  have hne : ∀ i f, c i f ≠ f := fun i f he => L.change_ne i.succ f.1 (congrArg Subtype.val he)
  have hconn : ∀ f g, changeSetoid c Set.univ f g :=
    FlagSurface.changeSetoid_classChange_univ Fin.succ
      PlaquetteCurves.image_succ_ne.2.2.2 K
  obtain ⟨e, he⟩ := SphereExtension.exists_homeomorph_eqOn
    (L.nonempty_homeomorph_vertexLink_sphere h K) nonempty_homeomorph_bodyBox_sphere
    isClosed_mouthStrips (isSimpleClosedCurve_rimCurve hinv hne) pairwise_disjoint_rimCurve
    frontier_mouthStrips (isConnected_interior_mouthStrips hconn) mouthStrips_subset_closure
    hgc hgi
  refine ⟨e, fun f u hu => ?_⟩
  rw [he hu, hg _ hu]
  rfl

/-- **Vertex surfaces exist**, with the strips on the visits of the curves. -/
theorem exists_isVertexSurface (h : ∀ d, L.HasPassage d) :
    ∃ H, G.IsVertexSurface L H ∧
      EqOn H (G.linkPlace L) (mouthStrips fun i : Fin 3 => L.change i.succ) := by
  classical
  choose e he using G.exists_homeomorph_class L h
  let H₀ : L.Flag → stdSimplex ℝ (Fin 3) → ℝ × ℝ × ℝ := fun f u =>
    e (Quotient.mk _ f) (SimplexGluing.mk _ ⟨f, rfl⟩ u)
  -- the value in any name of the class
  have key : ∀ (K : Quotient (changeSetoid L.change {i | i ≠ 0}))
      (a : ClassFlag L.change {i | i ≠ 0} K) (u : stdSimplex ℝ (Fin 3)),
      H₀ a.1 u = e K (SimplexGluing.mk _ a u) := by
    rintro K ⟨f, rfl⟩ u
    rfl
  let H : L.LinkSpace → ℝ × ℝ × ℝ := Quot.lift (fun a => H₀ a.1 a.2) <| by
    rintro ⟨f, u⟩ ⟨g, u'⟩ ⟨i, rfl, rfl, hi⟩
    refine Eq.trans ?_ (key _ (classChange L.change {i | i ≠ 0} (Quotient.mk _ f) Fin.succ
      PlaquetteCurves.succ_mem_ne_zero i ⟨f, rfl⟩) u).symm
    exact congrArg (fun y => ((e _ y : ↥(bodyBox \ bodyBoxOpen)) : ℝ × ℝ × ℝ))
      (Quot.sound ⟨i, rfl, rfl, hi⟩)
  have hlink := L.hasConnectedLinks h
  refine ⟨H, ⟨continuous_quot_lift _ (continuous_sigma fun f => continuous_subtype_val.comp
    ((e (Quotient.mk _ f)).continuous.comp (continuous_mk (classChange L.change {i | i ≠ 0}
      (Quotient.mk _ f) Fin.succ PlaquetteCurves.succ_mem_ne_zero) ⟨f, rfl⟩))),
    ?_, fun v => ?_,
    fun f u hu => (he _ _ u (Or.inl hu)).trans (linkPlace_mouth f u hu)⟩, fun y hy => ?_⟩
  · intro y y' hv hH
    obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
    obtain ⟨g, u', rfl⟩ := exists_mk_eq _ y'
    have hgf : Quotient.mk (changeSetoid L.change {i | i ≠ 0}) g = Quotient.mk _ f :=
      (Quotient.sound (hlink f g hv)).symm
    have hy := (e _).injective (Subtype.ext
      ((key _ ⟨f, rfl⟩ u).symm.trans (hH.trans (key _ ⟨g, hgf⟩ u'))))
    obtain ⟨rfl, hfg⟩ := (mk_eq_iff _ _ _ u u').1 hy
    refine (mk_eq_iff _ _ _ _ _).2 ⟨rfl, ?_⟩
    rw [changeSetoid_classChange_iff, ← changeSetoid_comp] at hfg
    exact hfg
  · refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨y, -, rfl⟩
      obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
      exact (e _ _).2
    · obtain ⟨t, ht⟩ := L.mid_ne_zero_of_hasPassage h (Γ.edge (G.base v))
      let f : L.Flag := (⟨⟨G.base v, false, t, ⟨0, Nat.pos_of_ne_zero ht⟩⟩, rfl⟩, true)
      obtain ⟨y, hy⟩ := (e (Quotient.mk _ f)).surjective ⟨q, hq⟩
      obtain ⟨g, u, rfl⟩ := exists_mk_eq _ y
      refine ⟨SimplexGluing.mk _ g.1 u, ?_, (key _ g u).trans (congrArg Subtype.val hy)⟩
      refine (changeSetoid_induction L.change (fun a : L.Flag => Γ.vert a.1.1.1)
        (fun i hi a => ?_) (Quotient.exact g.2)).trans (G.vert_base v)
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
      exact L.vert_change_succ j a
  · obtain ⟨f, u, rfl⟩ := exists_mk_eq _ y
    exact he _ _ u hy

end ThickGraph

end LatticeConjectures.Skein
